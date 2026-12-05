/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Split
public import CatCryptCore.GameLang.Pass.InsertFind
public import CatCryptCore.GameLang.Hop
public import CatCryptCore.GameLang.SigMapPass

/-!
# `splitDraw`: a fresh tuple drawn as the tuple of fresh components

CryptoVerif's `random_split_n` at the draw sites of a variable: every draw `x <-R T` of the type
of tuples `T` of a split (`Lib.SplitSyms`) becomes the draws `x₀ <-R T₀; …; xₙ₋₁ <-R Tₙ₋₁` of
the components followed by `x <- tuple(x₀[ĩ], …, xₙ₋₁[ĩ])`, where `ĩ` are the current
replication indices (`Body.splitNode`, rewritten bottom-up by `Body.rw`). The draw sites may lie
under replications inside oracle bodies.

The pass `splitDraw Y x xs` reads the replication indices `cur` of the draw sites from the
package (`Pkg.drawIdx`: the indices of every declaration whose body draws `x`, which must all be
equal), and checks that the components `xs` are distinct, as many as the component types, not
mentioned by any body or guard of the package, and call-local in the result (`Pkg.locB`), and
that the result is well-formed.

**Soundness.** The runs of a body and of its image agree on the memory with `xs` erased, from
memories agreeing outside `xs` (`Body.agreeEraseOver_splitDraw`): at a draw site the draw of the
tuple is coupled with the draws of the components by the split (`SplitSyms.dist_split`), and the
components are read back at the current indices (`evalList_splitReads`). The comparison goes
through the game erasing `xs` at the end of each call (`Pkg.realizes_gameE`, `erase_sound`), so
the pass realizes the game at distance `0` (`splitDraw_sound`).

## Main definitions

* `Body.drawChain`, `splitReads`, `Body.splitNode`, `Body.splitDraw` — the rewrite of a body.
* `OSet.drawIdx`, `Pkg.drawIdx` — the replication indices of the declarations drawing `x`.
* `splitDrawWith`, `splitDraw` — the pass, on symbols and on a split of the library.

## Main results

* `run_drawChain` — the run of the draws of the components is a draw of `keyListDist`.
* `Body.agreeEraseOver_splitDraw` — a body and its image agree with the components erased.
* `splitDraw_sound` — the pass realizes the game at distance `0`.
* `splitDrawWith_mapSig`, `splitDraw_mapSig` — the pass along a signature map.

## References

* Blanchet, *A computationally sound mechanized prover for security protocols*, IEEE TDSC 2008
  (the equivalence `random_split_n` of the CryptoVerif library).

Search words: GameLang, splitter, random split, fresh tuple, tuple of fresh components,
replicated draw, game transformation, erasure.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The pass -/

/-- The draws `y₀ <-R t₀; y₁ <-R t₁; …` of the variables `ys` at the types `ts`, followed by
`k`. -/
def Body.drawChain (k : Body S Imp) : List Var → List S.Ty → Body S Imp
  | y :: ys, t :: ts => .sample y t (Body.drawChain k ys ts)
  | _, _ => k

/-- The reads `z[ĩ]` of the variables `xs` at the replication indices `cur`. -/
def splitReads (xs : List Var) (cur : List RepIdx) : List (Exp S) :=
  xs.map fun z => .var z (cur.map .idx)

/-- **The node map of `splitDraw`.** A draw `x <-R tupTy; k` becomes the draws of the components
`xs` at the types `ts` followed by `x <- f(xs[cur])`. -/
def Body.splitNode (tupTy : S.Ty) (ts : List S.Ty) (f : S.Fn) (x : Var) (xs : List Var)
    (cur : List RepIdx) : Body S Imp → Option (Body S Imp)
  | .sample y u k =>
    if y = x ∧ u = tupTy then
      some (Body.drawChain (.assign x (.app f (splitReads xs cur)) k) xs ts)
    else none
  | _ => none

/-- Every draw of `x` at the type of tuples split, bottom-up. -/
def Body.splitDraw (tupTy : S.Ty) (ts : List S.Ty) (f : S.Fn) (x : Var) (xs : List Var)
    (cur : List RepIdx) : Body S Imp → Body S Imp :=
  Body.rw (Body.splitNode tupTy ts f x xs cur)

/-- The replication indices of the declarations of an oracle set under the indices `cur` whose
body draws `x`. -/
def OSet.drawIdx (x : Var) (cur : List RepIdx) : OSet S Imp I → List (List RepIdx)
  | .nil => []
  | .par Q₁ Q₂ => OSet.drawIdx x cur Q₁ ++ OSet.drawIdx x cur Q₂
  | .repl i _ Q => OSet.drawIdx x (cur ++ [i]) Q
  | .decl _ _ b _ => if x ∈ b.samples then [cur] else []

/-- The replication indices of the declarations of a package whose body draws `x`: the initial
oracle set under no index, the oracle set of each site under the indices of the site. -/
def Pkg.drawIdx (x : Var) (P : Pkg S Imp I) : List (List RepIdx) :=
  P.oracles.drawIdx x [] ++ P.sites.flatMap fun e => match P.siteIdx e.1 with
    | some cur => e.2.drawIdx x cur
    | none => []

/-- **The split of the draws of `x`, on symbols.** Every draw `x <-R tupTy` becomes the draws of
the components `xs` at the types `ts` followed by `x <- f(xs[ĩ])`, when every declaration
drawing `x` is under the same replication indices, the components are distinct, as many as
the types, mentioned by no body and no guard, call-local in the result, and the result is
well-formed; `none` otherwise. -/
def splitDrawWith (tupTy : S.Ty) (ts : List S.Ty) (f : S.Fn) (x : Var) (xs : List Var)
    (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  match P.drawIdx x with
  | [] => none
  | cur :: rest =>
    if rest.all (· == cur) && decide xs.Nodup && xs.length == ts.length &&
        P.allDecl (fun _ b _ => xs.all fun z => !b.occurs z) && P.allDecl (guardOffX xs) &&
        (P.mapBody (Body.splitDraw tupTy ts f x xs cur)).wfB &&
        (P.mapBody (Body.splitDraw tupTy ts f x xs cur)).locB xs then
      some (P.mapBody (Body.splitDraw tupTy ts f x xs cur))
    else none

/-- **CryptoVerif's `random_split_n` at the draws of `x`.** Every draw `x <-R T` of the type of
tuples of the split `Y` becomes the draws of the components `xs` followed by
`x <- tuple(xs[ĩ])`. -/
def splitDraw (Y : Lib.SplitSyms S) (x : Var) (xs : List Var) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  splitDrawWith Y.tupTy Y.ts Y.tupleFn x xs P

/-! ## The indices of the draw sites -/

section DrawIdx

variable (ρ : ParamVal) (x : Var)

/-- The body of an instance of an oracle set that draws `x` is under replication indices listed
by `OSet.drawIdx`. -/
theorem OSet.drawIdx_inst? : ∀ (Q : OSet S Imp I) (ιo : IdxEnv) (o : I.Orc) (ĩ : List ℕ)
    (ι : IdxEnv) (xs : List (Var × S.Ty)) (b : Body S Imp),
    Q.inst? ρ ιo o ĩ = some (ι, xs, b) → x ∈ b.samples →
    ι.map Prod.fst ∈ Q.drawIdx x (ιo.map Prod.fst)
  | .nil, _, _, _, _, _, _, h, _ => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, ιo, o, ĩ, ι, xs, b, h, hx => by
    simp only [OSet.inst?] at h
    simp only [OSet.drawIdx, List.mem_append]
    cases h₁ : Q₁.inst? ρ ιo o ĩ with
    | some v =>
      rw [h₁, Option.some_or] at h
      cases h
      exact .inl (OSet.drawIdx_inst? Q₁ ιo o ĩ ι xs b h₁ hx)
    | none =>
      rw [h₁, Option.none_or] at h
      exact .inr (OSet.drawIdx_inst? Q₂ ιo o ĩ ι xs b h hx)
  | .repl i n Q, ιo, o, [], _, _, _, h, _ => by simp [OSet.inst?] at h
  | .repl i n Q, ιo, o, v :: ĩ, ι, xs, b, h, hx => by
    simp only [OSet.inst?] at h
    split_ifs at h
    have := OSet.drawIdx_inst? Q (ιo ++ [(i, v)]) o ĩ ι xs b h hx
    simpa [OSet.drawIdx] using this
  | .decl o' xs' b' g, ιo, o, ĩ, ι, xs, b, h, hx => by
    simp only [OSet.inst?] at h
    split_ifs at h
    cases h
    simp [OSet.drawIdx, hx]

/-- **The body of an instance drawing `x`** of a package, at a state satisfying the invariant
of the denotation, is under replication indices listed by `Pkg.drawIdx`. -/
theorem Pkg.drawIdx_inst? {P : Pkg S Imp I} {st : DenSt S} (hst : P.DenInv st) {o : I.Orc}
    {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) (hx : x ∈ b.samples) :
    ι.map Prod.fst ∈ P.drawIdx x := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav, Q, hQ, hinst⟩ := hf
  rcases sp with ⟨_ | n, pre⟩
  · obtain rfl := hst.initAvail _ _ hav
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact List.mem_append_left _ (OSet.drawIdx_inst? ρ x P.oracles [] o _ ι xs b hinst hx)
  · obtain ⟨c, hc, hcur, -⟩ := hst.site n pre ι0 hav
    simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have heq := List.find?_some he
    simp only [beq_iff_eq] at heq
    have hsi : P.siteIdx e.1 = some (ι0.map Prod.fst) := by
      rw [heq, ← Pkg.siteCtx_map_cur, hc, Option.map_some, hcur]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨e, List.mem_of_find?_eq_some he, ?_⟩)
    rw [hsi]
    exact OSet.drawIdx_inst? ρ x e.2 ι0 o _ ι xs b hinst hx

end DrawIdx

/-! ## The draws of the components -/

section Chain

variable {ρ : ParamVal} {τ : Type} {O : τ → Imp.Q → PMF (Imp.A × τ)}

/-- `keyListDist` depends on the types of the keys only. -/
theorem keyListDist_congr :
    ∀ (l l' : List (Var × S.Ty)), l.map Prod.snd = l'.map Prod.snd → keyListDist l = keyListDist l'
  | [], [], _ => rfl
  | (_, t) :: l, (_, t') :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [keyListDist, keyListDist_congr l l' h2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- **The run of the draws of the components** is a draw of `keyListDist` followed by the writes
of the drawn values. -/
theorem run_drawChain (ι : IdxEnv) (k : Body S Imp) :
    ∀ (ys : List Var) (ts : List S.Ty), ys.length = ts.length → ∀ (s : HSt S) (u : τ),
      OracleAdv.run O (Prog.run (memH ρ) ((Body.drawChain k ys ts).lower ρ ι) s) u =
        (keyListDist (ys.zip ts)).bind fun vs =>
          OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι) (s.1.write ι.vals (ys.zip vs), s.2)) u
  | [], [], _, s, u => by
    simp [Body.drawChain, keyListDist, Mem.write]
  | y :: ys, t :: ts, h, s, u => by
    have ih := run_drawChain ι k ys ts (by simpa using h)
    change (S.dist t).bind (fun v => OracleAdv.run O (Prog.run (memH ρ)
      ((Body.drawChain k ys ts).lower ρ ι) (s.1.write ι.vals [(y, ⟨t, v⟩)], s.2)) u) = _
    simp only [ih, List.zip_cons_cons, keyListDist, PMF.bind_bind, PMF.bind_map]
    rfl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h

/-- The replication indices `cur` as terms evaluate to their values. -/
theorem evalList_idx (e : ExpEnv S) :
    ∀ cur : List RepIdx, (Exp.evalList e (cur.map Exp.idx)).map S.valIdx = cur.map e.idx
  | [] => rfl
  | i :: cur => by
    simp [Exp.evalList, Exp.eval, evalList_idx e cur]

/-- Looking up the variables of `xs` in their pairing with `vs` gives `vs`. -/
theorem map_lookup_zip {α : Type} (g : Var → Option α) (d : α) :
    ∀ (xs : List Var) (vs : List α), xs.Nodup → xs.length = vs.length →
      xs.map (fun z => (match (xs.zip vs).lookup z with
        | some a => some a
        | none => g z).getD d) = vs
  | [], [], _, _ => rfl
  | a :: xs, v :: vs, hn, hl => by
    rw [List.nodup_cons] at hn
    have ih := map_lookup_zip g d xs vs hn.2 (by simpa using hl)
    simp only [List.zip_cons_cons, List.map_cons, List.lookup_cons, beq_self_eq_true]
    congr 1
    refine (List.map_congr_left fun z hz => ?_).trans ih
    have hza : (z == a) = false := by
      simp only [beq_eq_false_iff_ne]
      rintro rfl
      exact hn.1 hz
    simp [hza]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- **The components read back.** After the writes of `vs` to the distinct variables `xs` at the
current indices, the reads `splitReads xs cur` at indices naming the current ones give `vs`. -/
theorem evalList_splitReads (M : Mem S) (ι : IdxEnv) (cur : List RepIdx)
    (hcur : cur.map ι.get = ι.vals) (xs : List Var) (vs : List (Val S)) (hn : xs.Nodup)
    (hl : xs.length = vs.length) :
    Exp.evalList ((M.write ι.vals (xs.zip vs)).env ι) (splitReads xs cur) = vs := by
  have hw := fun z => Mem.write_zip_arr (S := S) id ι.vals z xs vs M hn
  simp only [List.map_id] at hw
  rw [Exp.evalList_eq_map]
  have hix : (Exp.evalList ((M.write ι.vals (xs.zip vs)).env ι) (cur.map Exp.idx)).map S.valIdx =
      ι.vals := by
    rw [evalList_idx]
    exact hcur
  rw [splitReads, List.map_map]
  change xs.map (fun z => ((M.write ι.vals (xs.zip vs)).arr z ((Exp.evalList
    ((M.write ι.vals (xs.zip vs)).env ι) (cur.map Exp.idx)).map S.valIdx)).getD S.dfltVal) = vs
  simp only [hix, hw]
  exact map_lookup_zip (fun z => M.arr z ι.vals) S.dfltVal xs vs hn hl

/-- **The draw of a tuple against the draws of its components.** A draw `x <-R tupTy; k` and the
draws of the components followed by `x <- f(xs[cur]); k'` agree on the memory with `xs` erased
when `k` and `k'` do, the split holds, and `cur` names the current indices. -/
theorem agreeEraseOver_splitNode {tupTy : S.Ty} {ts : List S.Ty} {f : S.Fn} {x : Var}
    {xs : List Var} {cur : List RepIdx} {ι : IdxEnv} {k k' : Body S Imp}
    (hd : (S.dist tupTy).map (fun v => (⟨tupTy, v⟩ : Val S)) =
      (keyListDist (Lib.splitKeys ts)).map (S.interp f))
    (hn : xs.Nodup) (hl : xs.length = ts.length) (hcur : cur.map ι.get = ι.vals)
    (hk : AgreeEraseOver ρ O xs (k.lower ρ ι) (k'.lower ρ ι)) :
    AgreeEraseOver ρ O xs ((Body.sample x tupTy k).lower ρ ι)
      ((Body.drawChain (.assign x (.app f (splitReads xs cur)) k') xs ts).lower ρ ι) := by
  intro sL sR ha he u
  have hkd : keyListDist (Lib.splitKeys ts) = keyListDist (xs.zip ts) :=
    keyListDist_congr _ _ (by simp [Lib.splitKeys, List.map_snd_zip, hl])
  have hL : OracleAdv.run O (Prog.run (memH ρ) ((Body.sample x tupTy k).lower ρ ι) sL) u =
      (keyListDist (xs.zip ts)).bind fun vs => OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι)
        (sL.1.write ι.vals [(x, S.interp f vs)], sL.2)) u := by
    change (S.dist tupTy).bind ((fun w : Val S => OracleAdv.run O (Prog.run (memH ρ)
      (k.lower ρ ι) (sL.1.write ι.vals [(x, w)], sL.2)) u) ∘ fun v => ⟨tupTy, v⟩) = _
    rw [← PMF.bind_map (S.dist tupTy) (fun v => (⟨tupTy, v⟩ : Val S)), hd, PMF.bind_map, hkd]
    rfl
  rw [hL, run_drawChain ι _ xs ts hl, PMF.map_bind, PMF.map_bind]
  refine pmf_bind_congr_on_support _ fun vs hvs => ?_
  have hlen := length_of_mem_support_keyListDist _ hvs
  simp only [List.length_zip, ← hl, min_self] at hlen
  change _ = PMF.map _ (OracleAdv.run O (Prog.run (memH ρ) (k'.lower ρ ι)
    ((sR.1.write ι.vals (xs.zip vs)).write ι.vals [(x, (Exp.evalList
      ((sR.1.write ι.vals (xs.zip vs)).env ι) [.app f (splitReads xs cur)]).headD S.dfltVal)],
      sR.2)) u)
  have hev : Exp.evalList ((sR.1.write ι.vals (xs.zip vs)).env ι) [.app f (splitReads xs cur)] =
      [S.interp f vs] := by
    simp only [Exp.evalList, Exp.eval, evalList_splitReads sR.1 ι cur hcur xs vs hn hlen.symm]
  rw [hev, List.headD_cons]
  have hfst : (xs.zip vs).map Prod.fst = xs := List.map_fst_zip (by omega)
  have ha' : Mem.AgreeOn (· ∉ xs) sL.1 (sR.1.write ι.vals (xs.zip vs)) :=
    ⟨fun y hy => by
      rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by rw [hfst]; exact hy)]
      exact ha.1 y hy, by simp [ha.2.1], by simp [ha.2.2]⟩
  exact hk (sL.1.write ι.vals [(x, S.interp f vs)], sL.2)
    ((sR.1.write ι.vals (xs.zip vs)).write ι.vals [(x, S.interp f vs)], sR.2)
    (ha'.write ι.vals [(x, S.interp f vs)]) he u

end Chain

/-! ## A body and its image -/

section Body

variable {ρ : ParamVal} {τ : Type} {O : τ → Imp.Q → PMF (Imp.A × τ)} {tupTy : S.Ty}
  {ts : List S.Ty} {f : S.Fn} {x : Var} {xs : List Var} {cur : List RepIdx}

mutual

/-- **A body and its image under `Body.splitDraw` agree on the memory with the components
erased** against every oracle, when the body does not mention the components, the split holds,
and `cur` names the current indices if the body draws `x`. -/
theorem Body.agreeEraseOver_splitDraw
    (hd : (S.dist tupTy).map (fun v => (⟨tupTy, v⟩ : Val S)) =
      (keyListDist (Lib.splitKeys ts)).map (S.interp f))
    (hn : xs.Nodup) (hl : xs.length = ts.length) (ι : IdxEnv) :
    ∀ b : Body S Imp, (∀ z ∈ xs, b.occurs z = false) →
      (x ∈ b.samples → cur.map ι.get = ι.vals) →
      AgreeEraseOver ρ O xs (b.lower ρ ι) ((b.splitDraw tupTy ts f x xs cur).lower ρ ι)
  | .ret ms s, h, _ => by
    have h' : ∀ z ∈ xs, Exp.occursList z ms = false := h
    exact agreeEraseOver_liftBind _ (readsIn_read_of h') fun _ => agreeEraseOver_pure _
  | .yield, _, _ => agreeEraseOver_pure _
  | .abort e, _, _ => agreeEraseOver_liftBind _ (by trivial) fun _ => agreeEraseOver_pure _
  | .sample y u k, h, hc => by
    have hk : ∀ z ∈ xs, k.occurs z = false := fun z hz => by
      have := h z hz
      simp only [Body.occurs, Bool.or_eq_false_iff] at this
      exact this.2
    have hck : x ∈ k.samples → cur.map ι.get = ι.vals := fun hx =>
      hc (by simp [Body.samples, hx])
    have ih := Body.agreeEraseOver_splitDraw hd hn hl ι k hk hck
    by_cases hyu : y = x ∧ u = tupTy
    · obtain ⟨rfl, rfl⟩ := hyu
      have hrw : (Body.sample y u k).splitDraw u ts f y xs cur =
          Body.drawChain (.assign y (.app f (splitReads xs cur))
            (k.splitDraw u ts f y xs cur)) xs ts := by
        simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
      rw [hrw]
      exact agreeEraseOver_splitNode hd hn hl (hc (by simp [Body.samples])) ih
    · have hrw : (Body.sample y u k).splitDraw tupTy ts f x xs cur =
          .sample y u (k.splitDraw tupTy ts f x xs cur) := by
        simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode, hyu]
      rw [hrw]
      exact agreeEraseOver_liftBind _ (by trivial) fun _ =>
        agreeEraseOver_liftBind _ (by trivial) fun _ => ih
  | .assign y m k, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.assign y m k).splitDraw tupTy ts f x xs cur =
        .assign y m (k.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun z hz => by
        simp [Exp.occursList, (h' z hz).1.2]) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_splitDraw hd hn hl ι k (fun z hz => (h' z hz).2)
          fun hx => hc (by simp [Body.samples, hx])
  | .letPat p m k₁ k₂, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.letPat p m k₁ k₂).splitDraw tupTy ts f x xs cur =
        .letPat p m (k₁.splitDraw tupTy ts f x xs cur) (k₂.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    refine agreeEraseOver_liftBind _ (readsIn_read_of fun z hz => by
      simp [Exp.occursList, (h' z hz).1.1.2]) fun _ =>
        agreeEraseOver_liftBind _ (by
          intro z hz hzX
          rw [(h' z hzX).1.1.1] at hz
          cases hz) fun r => ?_
    cases r with
    | some bs =>
      exact agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_splitDraw hd hn hl ι k₁ (fun z hz => (h' z hz).1.2)
          fun hx => hc (by simp [Body.samples, hx])
    | none =>
      exact Body.agreeEraseOver_splitDraw hd hn hl ι k₂ (fun z hz => (h' z hz).2)
        fun hx => hc (by simp [Body.samples, hx])
  | .setCell c m k, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.setCell c m k).splitDraw tupTy ts f x xs cur =
        .setCell c m (k.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun z hz => by
        simp [Exp.occursList, (h' z hz).1]) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_splitDraw hd hn hl ι k (fun z hz => (h' z hz).2)
          fun hx => hc (by simp [Body.samples, hx])
  | .ite c k₁ k₂, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.ite c k₁ k₂).splitDraw tupTy ts f x xs cur =
        .ite c (k₁.splitDraw tupTy ts f x xs cur) (k₂.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    refine agreeEraseOver_liftBind _ (readsIn_read_of fun z hz => by
        simp [Exp.occursList, (h' z hz).1.1]) fun vs => ?_
    split_ifs
    · exact Body.agreeEraseOver_splitDraw hd hn hl ι k₁ (fun z hz => (h' z hz).1.2)
        fun hx => hc (by simp [Body.samples, hx])
    · exact Body.agreeEraseOver_splitDraw hd hn hl ι k₂ (fun z hz => (h' z hz).2)
        fun hx => hc (by simp [Body.samples, hx])
  | .find bs k, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.find bs k).splitDraw tupTy ts f x xs cur =
        .find (Branches.rw (Body.splitNode tupTy ts f x xs cur) bs)
          (k.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    have hq : (CvOp.find bs.query ι : CvOp S Imp).ReadsIn (· ∉ xs) :=
      fun br hbr y hy hyX => by
        have h1 := Branches.occurs_of_mem_query _ br hbr y hy
        rw [(h' y hyX).1] at h1
        cases h1
    have e := Branches.query_rw (Body.splitNode tupTy ts f x xs cur) bs
    simp only [Body.lower]
    generalize (Branches.rw (Body.splitNode tupTy ts f x xs cur) bs).query = q at e ⊢
    subst e
    refine agreeEraseOver_liftBind _ hq fun r => ?_
    cases r with
    | some jv =>
      exact agreeEraseOver_write_eq (by rw [Branches.vars_rw])
        (Branches.agreeEraseOver_splitDraw hd hn hl ι bs jv.1 (fun z hz => (h' z hz).1)
          fun hx => hc (by simp [Body.samples, hx]))
    | none =>
      exact Body.agreeEraseOver_splitDraw hd hn hl ι k (fun z hz => (h' z hz).2)
        fun hx => hc (by simp [Body.samples, hx])
  | .event e ms k, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.event e ms k).splitDraw tupTy ts f x xs cur =
        .event e ms (k.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun z hz => (h' z hz).1) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_splitDraw hd hn hl ι k (fun z hz => (h' z hz).2)
          fun hx => hc (by simp [Body.samples, hx])
  | .insert t ms k, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.insert t ms k).splitDraw tupTy ts f x xs cur =
        .insert t ms (k.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun z hz => (h' z hz).1) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_splitDraw hd hn hl ι k (fun z hz => (h' z hz).2)
          fun hx => hc (by simp [Body.samples, hx])
  | .get t ps c k₁ k₂, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.get t ps c k₁ k₂).splitDraw tupTy ts f x xs cur =
        .get t ps c (k₁.splitDraw tupTy ts f x xs cur) (k₂.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    refine agreeEraseOver_liftBind _ (by
      intro z hz hzX
      simp [(h' z hzX).1.1.1, (h' z hzX).1.1.2] at hz) fun r => ?_
    cases r with
    | some bs =>
      exact agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_splitDraw hd hn hl ι k₁ (fun z hz => (h' z hz).1.2)
          fun hx => hc (by simp [Body.samples, hx])
    | none =>
      exact Body.agreeEraseOver_splitDraw hd hn hl ι k₂ (fun z hz => (h' z hz).2)
        fun hx => hc (by simp [Body.samples, hx])
  | .call ys q ms k, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.call ys q ms k).splitDraw tupTy ts f x xs cur =
        .call ys q ms (k.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun z hz => (h' z hz).1.2) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ =>
        agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_splitDraw hd hn hl ι k (fun z hz => (h' z hz).2)
          fun hx => hc (by simp [Body.samples, hx])
  | .hybrid i n b₁ b₀, h, hc => by
    have h' := fun z hz => h z hz
    simp only [Body.occurs, Bool.or_eq_false_iff] at h'
    have hrw : (Body.hybrid i n b₁ b₀).splitDraw tupTy ts f x xs cur =
        .hybrid i n (b₁.splitDraw tupTy ts f x xs cur) (b₀.splitDraw tupTy ts f x xs cur) := by
      simp [Body.splitDraw, Body.rw, tryNode, Body.splitNode]
    rw [hrw]
    simp only [Body.lower]
    split_ifs
    · exact Body.agreeEraseOver_splitDraw hd hn hl ι b₁ (fun z hz => (h' z hz).1)
        fun hx => hc (by simp [Body.samples, hx])
    · exact Body.agreeEraseOver_splitDraw hd hn hl ι b₀ (fun z hz => (h' z hz).2)
        fun hx => hc (by simp [Body.samples, hx])

/-- The branch bodies of branches and of their image under the node map of `splitDraw` agree on
the memory with the components erased. -/
theorem Branches.agreeEraseOver_splitDraw
    (hd : (S.dist tupTy).map (fun v => (⟨tupTy, v⟩ : Val S)) =
      (keyListDist (Lib.splitKeys ts)).map (S.interp f))
    (hn : xs.Nodup) (hl : xs.length = ts.length) (ι : IdxEnv) :
    ∀ (bs : Branches S Imp) (j : ℕ), (∀ z ∈ xs, Branches.occurs z bs = false) →
      (x ∈ Branches.samples bs → cur.map ι.get = ι.vals) →
      AgreeEraseOver ρ O xs (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.rw (Body.splitNode tupTy ts f x xs cur) bs) j)
  | .nil, _, _, _ => agreeEraseOver_pure _
  | .cons _ _ _ k _, 0, h, hc => Body.agreeEraseOver_splitDraw hd hn hl ι k (fun z hz => by
      have := h z hz
      simp only [Branches.occurs, Bool.or_eq_false_iff] at this
      exact this.1.2) fun hx => hc (by simp [Branches.samples, hx])
  | .cons _ _ _ _ rest, j + 1, h, hc => Branches.agreeEraseOver_splitDraw hd hn hl ι rest j
      (fun z hz => by
        have := h z hz
        simp only [Branches.occurs, Bool.or_eq_false_iff] at this
        exact this.2) fun hx => hc (by simp [Branches.samples, hx])

end

end Body

/-! ## Soundness -/

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The package `splitDrawWith` returns: the package with its bodies rewritten at the replication
indices `cur` of every declaration drawing `x`, with the checks of the pass. -/
theorem splitDrawWith_spec {tupTy : S.Ty} {ts : List S.Ty} {f : S.Fn} {x : Var}
    {xs : List Var} {P P' : Pkg S Imp I} (h : splitDrawWith tupTy ts f x xs P = some P') :
    ∃ cur, (∀ c ∈ P.drawIdx x, c = cur) ∧ xs.Nodup ∧ xs.length = ts.length ∧
      P.allDecl (fun _ b _ => xs.all fun z => !b.occurs z) = true ∧
      P.allDecl (guardOffX xs) = true ∧ P' = P.mapBody (Body.splitDraw tupTy ts f x xs cur) ∧
      P'.wfB = true ∧ P'.locB xs = true := by
  unfold splitDrawWith at h
  rcases hm : P.drawIdx x with _ | ⟨cur, rest⟩
  · rw [hm] at h
    cases h
  · rw [hm] at h
    simp only at h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨hr, hn⟩, hl⟩, ho⟩, hg⟩, hw⟩, hloc⟩ := hc
    refine ⟨cur, fun c hc => ?_, hn, hl, ?_, hg, rfl, hw, hloc⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · rfl
      · exact hr c hc
    · simpa only [List.all_eq_true] using ho

/-- **Soundness of `splitDrawWith`.** A well-formed game whose encoding gives every declaration
its arguments, and the game `splitDrawWith tupTy ts f x xs` returns, are indistinguishable with
bound `0`, when a fresh value of `tupTy` is distributed as `f` of fresh values of `ts`. -/
theorem splitDrawWith_sound {tupTy : S.Ty} {ts : List S.Ty} {f : S.Fn} {x : Var}
    {xs : List Var}
    (hd : (S.dist tupTy).map (fun v => (⟨tupTy, v⟩ : Val S)) =
      (keyListDist (Lib.splitKeys ts)).map (S.interp f))
    {G G' : Game S I} (hG : G.WF) (henc : enc.ArgsSized G)
    (h : splitDrawWith tupTy ts f x xs G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨cur, hcur, hn, hl, hocc, hg, rfl, hw, hloc⟩ := splitDrawWith_spec h
  have hImp := ImpSig.wellSized_empty (S := S)
  have h2 : Realizes (G.gameE ρ enc []).sys
      ((G.mapBody (Body.splitDraw tupTy ts f x xs cur)).gameE ρ enc xs).sys fun _ _ => 0 := by
    refine Pkg.realizes_gameE ρ enc G _ [] xs (Mem.erase xs) G.DenInv G.denInv_initSt
      (G.initMem_erase xs) (fun st _ => by rw [Mem.erase_nil, Mem.erase_idem])
      (fun st _ o ĩ vs => G.guardOk_erase ρ xs (fun av o ĩ ι g hgd c hc y hy => by
        obtain ⟨_, _, hdd⟩ := Pkg.allDecl_guard? ρ _ G hg hgd
        simp only [guardOffX, List.all_eq_true, Bool.not_eq_true'] at hdd
        exact hdd c hc y hy) _ _ o ĩ vs) ?_ ?_
    · intro st o i a r hst hr
      obtain ⟨r', hr', hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr2
      have := Pkg.den_body_inv ρ hG hImp henc hst o i a r' hr'
      simp only [Mem.erase_nil]
      exact this
    · intro st o i a ι args b hst hi
      obtain ⟨-, hnd, -, -⟩ := Pkg.inst?_entry ρ hG hst hi
      have hc : x ∈ b.samples → cur.map ι.get = ι.vals := fun hx => by
        rw [← hcur _ (Pkg.drawIdx_inst? ρ x hst hi hx)]
        exact IdxEnv.map_get ι hnd
      have hb : ∀ z ∈ xs, b.occurs z = false := by
        obtain ⟨g, hdc⟩ := Pkg.allDecl_inst? ρ _ G hocc hi
        simpa only [List.all_eq_true, Bool.not_eq_true'] using hdc
      have hbody := Body.agreeEraseOver_splitDraw (ρ := ρ) (O := noOracle Unit) hd hn hl ι b hb hc
      have hcall : AgreeEraseOver ρ (noOracle Unit) xs
          (G.callProg ρ st.started ι args (enc.arg o a) b)
          (G.callProg ρ st.started ι args (enc.arg o a)
            (b.splitDraw tupTy ts f x xs cur)) := by
        unfold Pkg.callProg
        cases st.started
        · exact agreeEraseOver_initFold
            (agreeEraseOver_liftBind (.write _ _) (by trivial) fun _ => hbody) _
        · exact agreeEraseOver_liftBind (.write _ _) (by trivial) fun _ => hbody
      have hF : (fun m : Mem S => (m.erase []).erase xs) = Mem.erase xs :=
        funext fun m => by rw [Mem.erase_nil]
      rw [hF]
      exact SimOver.sim ρ (hcall _ _ (Mem.agree_erase xs st.mem) rfl)
  have h3 := erase_sound ρ enc xs (Pkg.wfB_sound _ hw) (ExportEnc.argsSized_mapBody _ henc) hloc
    (by rw [Pkg.allDecl_guardOffX_mapBody]; exact hg)
  have h := ((G.realizes_game_gameE_nil ρ enc).trans h2).trans fun ζ => (h3 ζ).symm
  simpa using h

/-- **Soundness of `splitDraw`.** A well-formed game whose encoding gives every declaration its
arguments, and the game `splitDraw Y x xs` returns, are indistinguishable with bound `0`. -/
theorem splitDraw_sound (Y : Lib.SplitSyms S) {x : Var} {xs : List Var} {G G' : Game S I}
    (hG : G.WF) (henc : enc.ArgsSized G) (h : splitDraw Y x xs G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 :=
  splitDrawWith_sound ρ enc Y.dist_split hG henc h

end Sound

/-! ## Along a signature map -/

section Maps

variable {S' : CvSig} (m : CvSig.Map S S') {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')
  {I' : CvIface} (mo : I.Orc → I'.Orc)

/-- `Body.drawChain` along a signature map. -/
theorem Body.drawChain_mapSig (k : Body S Imp) :
    ∀ (ys : List Var) (ts : List S.Ty),
      (Body.drawChain k ys ts).mapSig m mi = Body.drawChain (k.mapSig m mi) ys (ts.map m.ty)
  | y :: ys, t :: ts => by
    simp only [Body.drawChain, Body.mapSig, List.map_cons, Body.drawChain_mapSig k ys ts]
  | [], _ => rfl
  | _ :: _, [] => rfl

/-- The reads of the components are their own image along a signature map. -/
theorem splitReads_mapSig (xs : List Var) (cur : List RepIdx) :
    Exp.mapSigList m (splitReads (S := S) xs cur) = splitReads xs cur := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [splitReads, List.map_cons, Exp.mapSigList, Exp.mapSig, Exp.mapSigList_idx] at ih ⊢
    rw [ih]

/-- The node map of `splitDraw` along a signature map. -/
theorem Body.splitNode_mapSig (tupTy : S.Ty) (ts : List S.Ty) (f : S.Fn) (x : Var)
    (xs : List Var) (cur : List RepIdx) (b : Body S Imp) :
    (b.mapSig m mi).splitNode (m.ty tupTy) (ts.map m.ty) (m.fn f) x xs cur =
      (b.splitNode tupTy ts f x xs cur).map (Body.mapSig m mi) := by
  cases b with
  | sample y u k =>
    simp only [Body.mapSig, Body.splitNode, m.ty_inj.eq_iff]
    split_ifs
    · simp [Body.drawChain_mapSig, Body.mapSig, Exp.mapSig, splitReads_mapSig]
    · rfl
  | _ => rfl

mutual

/-- The variables of the draws of a body along a signature map. -/
theorem Body.samples_mapSig : ∀ b : Body S Imp, (b.mapSig m mi).samples = b.samples
  | .ret .. | .yield | .abort _ => rfl
  | .sample _ _ k => by simp only [Body.mapSig, Body.samples, Body.samples_mapSig k]
  | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => by
    simp only [Body.mapSig, Body.samples, Body.samples_mapSig k]
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.samples, Body.samples_mapSig k₁, Body.samples_mapSig k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.samples, Branches.samples_mapSig bs, Body.samples_mapSig k]

/-- The variables of the draws of branches along a signature map. -/
theorem Branches.samples_mapSig :
    ∀ bs : Branches S Imp, Branches.samples (bs.mapSig m mi) = Branches.samples bs
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.samples, Body.samples_mapSig k,
      Branches.samples_mapSig rest]

end

/-- `OSet.drawIdx` along a signature map. -/
theorem OSet.drawIdx_mapSig (x : Var) :
    ∀ (cur : List RepIdx) (Q : OSet S Imp I), (Q.mapSig m mi mo).drawIdx x cur = Q.drawIdx x cur
  | _, .nil => rfl
  | _, .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.drawIdx, OSet.drawIdx_mapSig x _ Q₁, OSet.drawIdx_mapSig x _ Q₂]
  | _, .repl _ _ Q => by simp only [OSet.mapSig, OSet.drawIdx, OSet.drawIdx_mapSig x _ Q]
  | _, .decl _ _ b _ => by simp only [OSet.mapSig, OSet.drawIdx, Body.samples_mapSig]

/-- **The indices of the draw sites along a signature map.** -/
theorem Pkg.drawIdx_mapSig (x : Var) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).drawIdx x = P.drawIdx x := by
  simp only [Pkg.drawIdx, Pkg.siteIdx_mapSig]
  simp only [Pkg.mapSig, List.flatMap_map, OSet.drawIdx_mapSig]

/-- **`splitDrawWith` along a signature map.** -/
theorem splitDrawWith_mapSig (tupTy : S.Ty) (ts : List S.Ty) (f : S.Fn) (x : Var)
    (xs : List Var) (P : Pkg S Imp I) :
    splitDrawWith (m.ty tupTy) (ts.map m.ty) (m.fn f) x xs (P.mapSig m mi mo) =
      (splitDrawWith tupTy ts f x xs P).map (Pkg.mapSig m mi mo) := by
  have hT : ∀ cur, (P.mapSig m mi mo).mapBody
      (Body.splitDraw (m.ty tupTy) (ts.map m.ty) (m.fn f) x xs cur) =
        (P.mapBody (Body.splitDraw tupTy ts f x xs cur)).mapSig m mi mo := fun cur =>
    Pkg.mapBody_mapSig m mi mo _ _
      (Body.rw_mapSig m mi (Body.splitNode_mapSig m mi tupTy ts f x xs cur)) P
  have hO : (P.mapSig m mi mo).allDecl (fun _ b _ => xs.all fun z => !b.occurs z) =
      P.allDecl (fun _ b _ => xs.all fun z => !b.occurs z) :=
    Pkg.allDecl_mapSig m mi mo _ _ (fun _ _ _ => by simp only [Body.occurs_mapSig]) P
  have hG : (P.mapSig m mi mo).allDecl (guardOffX xs) = P.allDecl (guardOffX xs) :=
    Pkg.allDecl_mapSig m mi mo _ _ (fun _ _ g => by
      simp only [guardOffX, Exp.mapSigList_eq_map, List.all_map, Function.comp_def,
        Exp.occurs_mapSig]) P
  unfold splitDrawWith
  rw [Pkg.drawIdx_mapSig]
  cases P.drawIdx x with
  | nil => rfl
  | cons cur rest =>
    simp only [hT, hO, hG, Pkg.wfB_mapSig, Pkg.locB_mapSig, List.length_map]
    split_ifs <;> rfl

/-- **`splitDraw` along a signature map**, at splits whose symbols are mapped. -/
theorem splitDraw_mapSig (Y : Lib.SplitSyms S) (Y' : Lib.SplitSyms S')
    (hty : Y'.tupTy = m.ty Y.tupTy) (hts : Y'.ts = Y.ts.map m.ty) (hf : Y'.tupleFn = m.fn Y.tupleFn)
    (x : Var) (xs : List Var) (P : Pkg S Imp I) :
    splitDraw Y' x xs (P.mapSig m mi mo) = (splitDraw Y x xs P).map (Pkg.mapSig m mi mo) := by
  unfold splitDraw
  rw [hty, hts, hf]
  exact splitDrawWith_mapSig m mi mo _ _ _ x xs P

end Maps

end CatCrypt.GameLang
