/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import HaxLean.Runtime
public import Transfer.Base.RelatedFun
public import Transfer.Congruence.ParamGuard

/-!
# Transfer squares of extracted structures

The hax emitter encodes a Rust structure `T` with fields `f₀, …, fₙ₋₁` as a right-nested
tuple `T_T`, with a constructor `def T (f₀ : τ₀) … : T_T := (f₀, …, fₙ₋₁)`, accessors
`def «T.fᵢ» (x : T_T) := x.2.….2.1` (also spelled `«.fᵢ»`, and `«T.0»` for a one-field
structure, whose tuple is the field itself), and field updates as compositions of
`Hax.struct_update_fst` and `Hax.struct_update_snd`. A model of `T` is a type `M` with an
encoding `M.enc : M → T_T` whose body is `T b₀ … bₙ₋₁`.

The command `hax_struct_squares T M` reads `T` and `M.enc` and adds, as squares of the
guarded descent `param_guard`:

* for each accessor of `T`, found by its body (a definition on `T_T` whose body is the
  projection path of one field) and not by its name, the instance
  `RelatedFun M.enc eᵢ pᵢ «T.fᵢ»`. Here `pᵢ m` is the longest projection chain on `m` that
  contains every occurrence of `m` in `bᵢ`, and `eᵢ` is `bᵢ` with `pᵢ m` abstracted, so that
  `bᵢ = eᵢ (pᵢ m)`. A field whose `bᵢ` does not mention `m` has no accessor square;
* the constructor rule `M.enc.related_ctor`: related fields give related values,
  `Related eᵢ (pᵢ t) xᵢ` for all `i` (`Related id bᵢ xᵢ` at a constant field) gives
  `Related M.enc t (T x₀ … xₙ₋₁)`, with `t = M.mk a₁ … aₖ` when `M` is a structure;
* for each field `i` whose `pᵢ` is a field `g` of the structure `M` that no other `bⱼ` reads,
  the update rule `M.enc.related_update_fᵢ`: from `Related M.enc t s` and
  `Related eᵢ a v`, the model update `{ t with g := a }` is related to the extracted update of
  field `i` of `s` by `v`.

The rules carry a trailing guard `True` and are registered as alternatives of
`transfer_guard_leaf`, each behind a check of the head of the extracted side.

## Main definitions

* `hax_struct_squares T M`: the command.
* `hax_struct_rule r h k`: the leaf tactic of the generated alternatives.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.HaxStructSquares

open Lean Meta Elab Command Transfer

/-- The field index that the projection path `steps` reads in a tuple of `n` fields, as the
    emitter writes it: `i` second projections then a first projection for `i < n - 1`,
    `n - 1` second projections for the last field, and the empty path when `n = 1`. The
    steps are listed from the tuple outwards; `true` is a first projection. -/
meta def fieldOfPath (steps : List Bool) (n : Nat) : Option Nat :=
  if n ≤ 1 then (if steps.isEmpty then some 0 else none)
  else
    let k := (steps.takeWhile (· == false)).length
    let rest := steps.drop k
    if rest == [true] && k < n - 1 then some k
    else if rest.isEmpty && k == n - 1 then some k
    else none

/-- The projection path of `e` on the variable `x`, from `x` outwards, when `e` is a chain of
    `Prod.fst` and `Prod.snd` on `x`. -/
meta partial def prodPath (x e : Expr) : Option (List Bool) :=
  if e == x then some []
  else
    match e with
    | .proj ``Prod 0 s => (prodPath x s).map (· ++ [true])
    | .proj ``Prod 1 s => (prodPath x s).map (· ++ [false])
    | _ =>
      if e.isAppOfArity ``Prod.fst 3 then (prodPath x e.appArg!).map (· ++ [true])
      else if e.isAppOfArity ``Prod.snd 3 then (prodPath x e.appArg!).map (· ++ [false])
      else none

/-- The components of the right-nested tuple `e` of `n` components. -/
meta def tupleComponents (e : Expr) : Nat → Option (List Expr)
  | 0 => none
  | 1 => some [e]
  | n + 1 =>
    if e.isAppOfArity ``Prod.mk 4 then
      (tupleComponents e.appArg! n).map (e.appFn!.appArg! :: ·)
    else none

/-- The chain of structure projections of `e` on the variable `m`, from `e` inwards to `m`,
    when `e` is such a chain. Class projections are not chain steps. -/
meta partial def projChain (m e : Expr) : MetaM (Option (List Expr)) := do
  if e == m then return some [e]
  let .const fn _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? fn | return none
  if info.fromClass then return none
  let args := e.getAppArgs
  unless args.size == info.numParams + 1 do return none
  return (← projChain m args.back!).map (e :: ·)

/-- The maximal projection chains on `m` in `e`, each from `m` outwards. -/
meta partial def maximalChains (m e : Expr) : MetaM (Array (List Expr)) := do
  if !e.containsFVar m.fvarId! then return #[]
  if let some c ← projChain m e then return #[c.reverse]
  match e with
  | .app f a => return (← maximalChains m f) ++ (← maximalChains m a)
  | .lam _ t b _ | .forallE _ t b _ =>
    return (← maximalChains m t) ++ (← maximalChains m b)
  | .letE _ t v b _ =>
    return (← maximalChains m t) ++ (← maximalChains m v) ++ (← maximalChains m b)
  | .mdata _ b => maximalChains m b
  | .proj _ _ b => maximalChains m b
  | _ => return #[]

/-- The longest common prefix of the lists `ls`. -/
meta def commonPrefix (ls : Array (List Expr)) : List Expr :=
  match ls.toList with
  | [] => []
  | l :: rest =>
    rest.foldl (fun acc c => (acc.zip c).takeWhile (fun p => p.1 == p.2) |>.map (·.1)) l

/-- Reduce structure projections of constructor applications in a projection chain. -/
meta partial def reduceCtorProj (e : Expr) : MetaM Expr := do
  let .const fn _ := e.getAppFn | return e
  let some info ← getProjectionFnInfo? fn | return e
  let args := e.getAppArgs
  unless args.size == info.numParams + 1 do return e
  let s ← reduceCtorProj args.back!
  if s.isAppOf info.ctorName && s.getAppNumArgs > info.numParams + info.i then
    return s.getArg! (info.numParams + info.i)
  return mkAppN e.getAppFn (args.pop.push s)

/-- The analysis of one field of the model encoding. -/
structure FieldSq where
  /-- The field name of the extracted structure, from the constructor's binder. -/
  name : Name
  /-- The type of the field in the extracted structure. -/
  ty : Expr
  /-- The field of the encoding, `bᵢ`, as a function of the model value. -/
  body : Expr
  /-- The projection chain `pᵢ` and the result encoding `eᵢ`; `none` at a constant field. -/
  sq : Option (Expr × Expr)
  /-- The model field that `pᵢ` is, when `pᵢ` is a field of the model structure. -/
  direct : Option Nat
  /-- The model fields that `bᵢ` reads (`none` when it reads the model value itself). -/
  reads : Option (List Nat)

/-- The default field analysis, for array reads. -/
meta instance : Inhabited FieldSq :=
  ⟨{ name := .anonymous, ty := default, body := default, sq := none, direct := none,
     reads := none }⟩

/-- Analyse the field `b` of the encoding over the model variable `m` of the structure with
    constructor `ctor?`. -/
meta def analyseField (m b : Expr) (ctor? : Option Name) (name : Name) (ty : Expr) :
    MetaM FieldSq := do
  let fn ← mkLambdaFVars #[m] b
  let chains ← maximalChains m b
  let firstField (c : List Expr) : MetaM (Option Nat) := do
    let some p := c[1]? | return none
    let .const pf _ := p.getAppFn | return none
    let some info ← getProjectionFnInfo? pf | return none
    if some info.ctorName == ctor? then return some info.i else return none
  let mut reads : Option (List Nat) := some []
  for c in chains do
    match ← firstField c, reads with
    | some j, some rs => reads := some (j :: rs)
    | _, _ => reads := none
  if chains.isEmpty then
    return { name, ty, body := fn, sq := none, direct := none, reads := some [] }
  let pre := commonPrefix chains
  let some p := pre.getLast? | throwError "hax_struct_squares: empty chain"
  let abst ← kabstract b p
  if abst.containsFVar m.fvarId! then
    throwError "hax_struct_squares: field {name} reads the model outside its projections"
  let enc := (Expr.lam `x (← inferType p) abst .default).eta
  let f ← if p == m then mkAppOptM ``id #[some (← inferType m)]
    else pure (← mkLambdaFVars #[m] p).eta
  let direct ← if pre.length == 2 then firstField pre else pure none
  return { name, ty, body := fn, sq := some (f, enc), direct, reads }

/-- Make the first `k` binders of the telescope `e` implicit. -/
meta def implicitBinders : Nat → Expr → Expr
  | k + 1, .forallE n t b _ => .forallE n t (implicitBinders k b) .implicit
  | _, e => e

/-- Add the theorem `name : type := value`, with a docstring, as an instance when `inst`. -/
meta def addSquare (name : Name) (type value : Expr) (doc : String) (inst : Bool) :
    MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  addDecl (.thmDecl { name, levelParams := [], type, value })
  addDocStringCore name doc
  if inst then addInstance name .global (eval_prio default)

/-- The extracted update of field `i` of `n` of `s` by `v`, as the emitter composes it. -/
meta def structUpdate (i n : Nat) (s v : Expr) : MetaM Expr := do
  let proj (k : Nat) : MetaM Expr := do
    let mut e := s
    for _ in [0:k] do e ← mkAppM ``Prod.snd #[e]
    return e
  if n ≤ 1 then return v
  let depth := if i + 1 == n then n - 2 else i
  let mut acc ← if i + 1 == n then mkAppM ``Hax.struct_update_snd #[← proj (n - 2), v]
    else mkAppM ``Hax.struct_update_fst #[← proj i, v]
  for d in (List.range depth).reverse do
    acc ← mkAppM ``Hax.struct_update_snd #[← proj d, acc]
  return acc

/-- The `Related.rel` equation of a proof `h : Related enc a b`. -/
meta def relOf (h : Expr) : MetaM Expr :=
  mkAppOptM ``Related.rel #[none, none, none, none, none, some h]

/-- Generate the squares of the extracted structure with constructor `T` against the model
    `M` with encoding `M.enc`. Returns the names added and the alternatives of
    `transfer_guard_leaf` to register, as `(rule, head, number of goals)`. -/
meta def generate (T M : Name) : MetaM (Array Name × Array (Name × Name × Nat)) := do
  let env ← getEnv
  let encName := M ++ `enc
  let tInfo ← getConstInfoDefn T
  let eInfo ← getConstInfoDefn encName
  unless tInfo.levelParams.isEmpty && eInfo.levelParams.isEmpty do
    throwError "hax_struct_squares: universe-polymorphic {T} or {encName}"
  -- The constructor: its fields, the tuple type, and the tuple body.
  let (names, tys, tT) ← lambdaTelescope tInfo.value fun xs body => do
    let n := xs.size
    if n == 0 then throwError "hax_struct_squares: {T} has no fields"
    let some cs := tupleComponents body n
      | throwError "hax_struct_squares: the body of {T} is not the tuple of its fields"
    unless cs == xs.toList do
      throwError "hax_struct_squares: the body of {T} is not the tuple of its fields"
    let tT ← forallTelescope tInfo.type fun ys r => do
      if r.hasAnyFVar (fun v => ys.any (·.fvarId! == v)) then
        throwError "hax_struct_squares: the type of {T} depends on its fields"
      return r
    let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName
    let tys ← xs.mapM inferType
    return (names, tys, tT)
  let n := names.size
  -- The accessors: definitions on `T_T` whose body is the path of one field.
  let cands : Array Name := match env.getModuleIdxFor? T with
    | some idx => env.header.moduleData[idx.toNat]!.constNames
    | none => env.constants.foldStage2 (fun acc nm _ => acc.push nm) #[]
  let mut accs : Array (Name × Nat) := #[]
  for c in cands do
    let some (.defnInfo d) := env.find? c | continue
    let .lam _ dom b _ := d.value | continue
    unless dom == tT && d.levelParams.isEmpty do continue
    let some steps := prodPath (.bvar 0) b | continue
    let some i := fieldOfPath steps n | continue
    accs := accs.push (c, i)
  accs := accs.qsort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1.toString < b.1.toString)
  -- The model encoding.
  let mStruct := isStructure env M
  let ctor? := if mStruct then some (getStructureCtor env M).name else none
  lambdaTelescope eInfo.value fun ms body => do
    let #[m] := ms | throwError "hax_struct_squares: {encName} is not a function of one argument"
    unless body.isAppOfArity T n do
      throwError "hax_struct_squares: the body of {encName} is not an application of {T}"
    let fields ← (Array.range n).mapM fun i =>
      analyseField m (body.getArg! i) ctor? names[i]! tys[i]!
    let menc := mkConst encName
    let mut added : Array Name := #[]
    let mut arms : Array (Name × Name × Nat) := #[]
    -- Accessor squares.
    for (acc, i) in accs do
      let fd := fields[i]!
      let some (f, e) := fd.sq | continue
      let g := mkConst acc
      let ty ← mkAppM ``RelatedFun #[menc, e, f, g]
      let comm ← mkLambdaFVars #[m] (← mkEqRefl (mkApp e (mkApp f m)))
      let val ← mkAppOptM ``RelatedFun.mk
        #[none, none, none, none, some menc, some e, some f, some g, some comm]
      let mut nm := encName.str s!"relatedFun_{fd.name}"
      if (← getEnv).contains nm then nm := encName.str s!"relatedFun_{fd.name}_{added.size}"
      addSquare nm ty val
        s!"The accessor `{acc}` of field `{fd.name}` is a square along `{encName}`." true
      added := added.push nm
    -- The constructor rule.
    let ctorRule ← do
      let withModel {β : Type} (k : Expr → Array Expr → MetaM β) : MetaM β := do
        match ctor? with
        | some c =>
          forallTelescope (← getConstInfoCtor c).type fun as _ => k (mkAppN (mkConst c) as) as
        | none => withLocalDeclD `t (← inferType m) fun t => k t #[t]
      withModel fun t as => do
        let xDecls := (Array.range n).map fun i =>
          ((names[i]!.appendAfter "'"), fun (_ : Array Expr) => pure tys[i]!)
        withLocalDeclsD xDecls fun xs => do
          let prems ← (Array.range n).mapM fun i => do
            let fd := fields[i]!
            match fd.sq with
            | some (f, e) =>
              let p ← reduceCtorProj (mkApp f t).headBeta
              mkAppM ``Related #[e, p, xs[i]!]
            | none =>
              let idTy ← mkAppOptM ``id #[some fd.ty]
              mkAppM ``Related #[idTy, fd.body.beta #[t], xs[i]!]
          let pdecls := prems.mapIdx fun i p => (Name.mkSimple s!"h{i}", fun (_ : Array Expr) =>
            pure p)
          withLocalDeclsD pdecls fun hs => withLocalDeclD `hg (mkConst ``True) fun hg => do
            let tx := mkAppN (mkConst T) xs
            let concl ← mkAppM ``Related #[menc, t, tx]
            let mut pf ← mkEqRefl (mkConst T)
            for h in hs do pf ← mkCongr pf (← relOf h)
            let val ← mkAppOptM ``Related.mk #[none, none, some menc, some t, some tx, some pf]
            let bs := as ++ xs
            let ty := implicitBinders bs.size (← mkForallFVars (bs ++ hs ++ #[hg]) concl)
            let nm := encName.str "related_ctor"
            addSquare nm ty (← mkLambdaFVars (bs ++ hs ++ #[hg]) val)
              s!"Related fields give related values: the constructor `{T}` along `{encName}`."
              false
            return (nm, n + 1)
    added := added.push ctorRule.1
    arms := arms.push (ctorRule.1, T, ctorRule.2)
    -- The update rules.
    if let some c := ctor? then
      let ci ← getConstInfoCtor c
      if ci.numParams == 0 && n ≥ 2 then
        let mFields := getStructureFields env M
        for i in [0:n] do
          let fd := fields[i]!
          let (some (_, e), some j) := (fd.sq, fd.direct) | continue
          let others := (List.range n).all fun k =>
            k == i || match fields[k]!.reads with
              | some rs => !rs.contains j
              | none => false
          unless others do continue
          let some (fj : Name) := mFields[j]? | continue
          let aTy ← forallTelescope ci.type fun as _ => do
            let ty ← inferType as[j]!
            if ty.hasAnyFVar (fun v => as.any (·.fvarId! == v)) then
              throwError "hax_struct_squares: dependent field {fj} of {M}"
            return ty
          let (nm, k) ← withLocalDeclD `t (← inferType m) fun t =>
            withLocalDeclD `s tT fun s => withLocalDeclD `a aTy fun a =>
            withLocalDeclD `v fd.ty fun v => do
              let hsTy ← mkAppM ``Related #[menc, t, s]
              let hvTy ← mkAppM ``Related #[e, a, v]
              withLocalDeclD `hs hsTy fun hs => withLocalDeclD `hv hvTy fun hv =>
              withLocalDeclD `hg (mkConst ``True) fun hg => do
                let mut flds : Array Expr := #[]
                for k in [0:mFields.size] do
                  flds := flds.push (← if k == j then pure a else mkProjection t mFields[k]!)
                let upd := mkAppN (mkConst c) flds
                let chain ← structUpdate i n s v
                let concl ← mkAppM ``Related #[menc, upd, chain]
                let F ← mkLambdaFVars #[s, v] chain
                let pf ← mkCongr (← mkCongrArg F (← relOf hs)) (← relOf hv)
                let val ← mkAppOptM ``Related.mk
                  #[none, none, some menc, some upd, some chain, some pf]
                let bs := #[t, s, a, v]
                let ty := implicitBinders 4 (← mkForallFVars (bs ++ #[hs, hv, hg]) concl)
                let nm := encName.str s!"related_update_{fd.name}"
                addSquare nm ty (← mkLambdaFVars (bs ++ #[hs, hv, hg]) val)
                  s!"The update of field `{fd.name}` of `{T}` is the update of field `{fj}` \
                    of `{M}` along `{encName}`." false
                return (nm, 3)
          added := added.push nm
          let hd := if i + 1 == n || i > 0 then ``Hax.struct_update_snd
            else ``Hax.struct_update_fst
          arms := arms.push (nm, hd, k)
    return (added, arms)

/-- `hax_struct_rule r h k` applies the rule `r` with `k` goals, `refine r ?_ … ?_`, to a goal
    `Related enc t t'` whose extracted side `t'` is an application of `h`. -/
elab "hax_struct_rule " r:ident h:ident k:num : tactic => do
  let g ← Tactic.getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let hd ← realizeGlobalConstNoOverloadWithInfo h
  unless tgt.isAppOfArity ``Related 5 && (tgt.getArg! 4).cleanupAnnotations.isAppOf hd do
    throwError "hax_struct_rule: the extracted side is not an application of {hd}"
  let qs ← (Array.range k.getNat).mapM fun _ => `(?_)
  Tactic.evalTactic (← `(tactic| refine $r $qs*))

/-- `hax_struct_squares T M` adds the transfer squares of the extracted structure with
    constructor `T` against the model `M` with encoding `M.enc`: an instance
    `RelatedFun M.enc eᵢ pᵢ acc` for each accessor `acc` of `T`, found by its body, the
    constructor rule `M.enc.related_ctor`, and the update rules `M.enc.related_update_fᵢ`,
    each rule registered as an alternative of `transfer_guard_leaf`. It reports the names it
    adds. -/
elab "hax_struct_squares " t:ident m:ident : command => do
  let T ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let M ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo m
  let (added, arms) ← liftTermElabM <| generate T M
  for (rule, hd, k) in arms do
    let src := s!"macro_rules | `(tactic| transfer_guard_leaf) => \
      `(tactic| hax_struct_rule {rule} {hd} {k})"
    match Parser.runParserCategory (← getEnv) `command src with
    | .ok stx => elabCommand stx
    | .error err => throwError "hax_struct_squares: {err}"
  logInfo m!"hax_struct_squares {T} {M}: {added.toList}"

end CatCrypt.HaxStructSquares
