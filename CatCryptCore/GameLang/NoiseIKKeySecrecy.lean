/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.PRFODH
public import CatCryptCore.GameLang.Seq
public import CatCryptCore.GameLang.SigMapWF

/-!
# Secrecy of the Noise IK session key in the game language

The session key of an honest Noise IK pair as a game of the game language, and its secrecy by
one checked `crypto` step at the PRF-ODH equivalence of `Lib/PRFODH.lean`. The key schedule is the
one of the Squirrel model of IK: with the static
exponents `sI`, `sR` and the ephemeral exponents `eI`, `eR`,

```
es = dh(sR, g^eI)   ss = dh(sR, g^sI)   k1 = kdf(ss, es)   se = dh(sI, g^eR)
k2 = prf(<k1, se>, g^(eI eR))
```

The game `ikG₀` draws the static exponents; its oracles reveal the four public values
(`pkI`, `pkR`, and the ephemeral shares `msg1`, `msg2`) and its test oracle `test` returns `k2`.
It is the context `ikCtx` with the real side of PRF-ODH plugged, whose exponents are the
ephemeral ones: `msg1` and `msg2` call `ga` and `gb`, and the test computes the label
`<k1, se>` from the shares and calls `gab` at it. The game `ikG₁` is the context with the ideal
side plugged: its test returns `emb(r)` for a key `r` drawn at the first activation and read by
no other oracle, a fresh random key. The `crypto` step goes from `ikG₀` to `ikG₁`
(`ikKey_crypto`), so the real game realizes the random-key game at the PRF-ODH advantage of the
reduction of the environment against the context (`ikKey_secret`); the context calls `gab` once,
so the bound of the step is that advantage (`ikCtx_callBound_gab`).

The signature `ikSig` has abstract carriers: the exponents `X`, group elements `P`, keys `K` and
labels `M`, with the public map `pub`, the shared value `dh`, the derivations `kdf` and `prf` and
the label `lab`. The syntax is carrier-free, so the checker runs at every carrier.

## Main results

* `ikSig`, `ikY` — the signature and its PRF-ODH symbols.
* `ikIface`, `ikEnc` — the interface of the game and its encodings.
* `ikCtx`, `ikG₀`, `ikG₁` — the context and the real and random-key games.
* `ikKey_crypto` — the `crypto` step at PRF-ODH from `ikG₀` to `ikG₁`.
* `ikSteps`, `ikKey_seq_run`, `ikKey_seq_secret` — the step as a game sequence accepted by the
  checker, and its soundness.
* `ikKey_secret` — the real game realizes the random-key game at the bound of the step.
* `ikCtx_callBound_gab` — the context calls `gab` once, so the bound of the step is the
  snPRF-ODH advantage of the reduction (`ikKey_secret`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.NoiseIK

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCrypt.GameLang.Lib
open scoped ENNReal

/-- Type codes of the IK game: Booleans, replication indices, exponents, group elements, keys
and labels. -/
inductive IkTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  /-- Exponents. -/
  | exp
  /-- Group elements. -/
  | grp
  /-- Keys. -/
  | key
  /-- Labels. -/
  | lbl
  deriving DecidableEq

/-- Function symbols of the IK game. -/
inductive IkFn
  /-- `pub(x) = g^x`. -/
  | pub
  /-- `odh(m, x, y) = prf(m, g^(xy))`. -/
  | odh
  /-- The embedding of a key. -/
  | emb
  /-- `dh(x, S) = S^x`. -/
  | dh
  /-- `kdf(a, b)`, the first key of the schedule. -/
  | kdf
  /-- `lab(k, S)`, the label `<k, S>`. -/
  | lab
  deriving DecidableEq

/-- The argument types of the symbols. -/
def ikDom : IkFn → List IkTy
  | .pub => [.exp]
  | .odh => [.lbl, .exp, .exp]
  | .emb => [.key]
  | .dh => [.exp, .grp]
  | .kdf => [.grp, .grp]
  | .lab => [.key, .grp]

/-- The result types of the symbols. -/
def ikCod : IkFn → IkTy
  | .pub => .grp
  | .odh => .key
  | .emb => .key
  | .dh => .grp
  | .kdf => .key
  | .lab => .lbl

variable (X P K M : Type) [DecidableEq X] [Inhabited X] [Fintype X] [Nonempty X]
  [DecidableEq P] [Inhabited P] [DecidableEq K] [Inhabited K] [Fintype K] [Nonempty K]
  [DecidableEq M] [Inhabited M]

/-- The carriers of the IK game. -/
abbrev ikCar : IkTy → Type
  | .bool => Bool
  | .idx => ℕ
  | .exp => X
  | .grp => P
  | .key => K
  | .lbl => M

/-- The carriers have decidable equality. -/
instance ikDec : ∀ t, DecidableEq (ikCar X P K M t)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .idx => inferInstanceAs (DecidableEq ℕ)
  | .exp => inferInstanceAs (DecidableEq X)
  | .grp => inferInstanceAs (DecidableEq P)
  | .key => inferInstanceAs (DecidableEq K)
  | .lbl => inferInstanceAs (DecidableEq M)

/-- The carriers are inhabited. -/
instance ikInh : ∀ t, Inhabited (ikCar X P K M t)
  | .bool => inferInstanceAs (Inhabited Bool)
  | .idx => inferInstanceAs (Inhabited ℕ)
  | .exp => inferInstanceAs (Inhabited X)
  | .grp => inferInstanceAs (Inhabited P)
  | .key => inferInstanceAs (Inhabited K)
  | .lbl => inferInstanceAs (Inhabited M)

/-- The default distributions: exponents and keys uniform, the others at their default. -/
noncomputable def ikDist : (t : IkTy) → PMF (ikCar X P K M t)
  | .exp => PMF.uniformFintype X
  | .key => PMF.uniformFintype K
  | _ => PMF.pure default

/-- The decoding of a value at a type, the default at another type. -/
def ikDecode (t : IkTy) : (Σ t, ikCar X P K M t) → ikCar X P K M t
  | ⟨t', v⟩ => if h : t' = t then h ▸ v else default

variable {X P K M}

omit [Fintype X] [Nonempty X] [DecidableEq P] [DecidableEq K] [Fintype K] [Nonempty K]
  [DecidableEq M] [DecidableEq X] in
/-- Decoding a value at its own type returns it. -/
@[simp] theorem ikDecode_mk (t : IkTy) (v : ikCar X P K M t) :
    ikDecode X P K M t ⟨t, v⟩ = v := by
  simp [ikDecode]

variable (pub : X → P) (dh : X → P → P) (kdf : P → P → K) (lab : K → P → M) (prf : M → P → K)

/-- The interpretation of the symbols on decoded arguments. -/
def ikInterp : IkFn → List (Σ t, ikCar X P K M t) → Σ t, ikCar X P K M t
  | .pub, [x] => ⟨.grp, pub (ikDecode X P K M .exp x)⟩
  | .odh, [m, x, y] => ⟨.key, prf (ikDecode X P K M .lbl m)
      (dh (ikDecode X P K M .exp x) (pub (ikDecode X P K M .exp y)))⟩
  | .emb, [r] => ⟨.key, ikDecode X P K M .key r⟩
  | .dh, [x, s] => ⟨.grp, dh (ikDecode X P K M .exp x) (ikDecode X P K M .grp s)⟩
  | .kdf, [a, b] => ⟨.key, kdf (ikDecode X P K M .grp a) (ikDecode X P K M .grp b)⟩
  | .lab, [k, s] => ⟨.lbl, lab (ikDecode X P K M .key k) (ikDecode X P K M .grp s)⟩
  | _, _ => ⟨.bool, false⟩

/-- **The signature of the IK game.** -/
noncomputable abbrev ikSig : CvSig where
  Ty := IkTy
  Car := ikCar X P K M
  decCar := ikDec X P K M
  inhCar := ikInh X P K M
  dist := ikDist X P K M
  Fn := IkFn
  dom := ikDom
  cod := ikCod
  interp := ikInterp pub dh kdf lab prf
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- The key derived from the ephemeral exponent `x`, the public value `S` and the label `m`:
`prf(m, S^x)`. -/
def ikOdh (x : X) (S : P) (m : M) : K := prf m (dh x S)

/-- **The PRF-ODH symbols of the IK signature.** -/
noncomputable def ikY : PrfOdhSyms (ikSig pub dh kdf lab prf) X P M K pub (ikOdh dh prf) where
  xTy := .exp
  xOf := ikDecode X P K M .exp
  dist_x := by simp only [ikDecode_mk]; exact PMF.map_id _
  kTy := .key
  kOf := ikDecode X P K M .key
  dist_k := by simp only [ikDecode_mk]; exact PMF.map_id _
  mOf := ikDecode X P K M .lbl
  pTy := .grp
  pVal p := ⟨.grp, p⟩
  kVal k := ⟨.key, k⟩
  pubFn := .pub
  odhFn := .odh
  embFn := .emb
  interp_pub _ := rfl
  interp_odh _ _ _ := rfl
  interp_emb _ := rfl

/-- The oracles of the IK game: the static public values, the two ephemeral shares and the
test of the session key. -/
inductive IkOrc
  /-- The initiator's static public value. -/
  | pkI
  /-- The responder's static public value. -/
  | pkR
  /-- The initiator's ephemeral share, the first message. -/
  | msg1
  /-- The responder's ephemeral share, the second message. -/
  | msg2
  /-- The test of the session key. -/
  | test
  deriving DecidableEq

/-- The oracles of the IK game are finitely many. -/
instance : Fintype IkOrc where
  elems := {.pkI, .pkR, .msg1, .msg2, .test}
  complete o := by cases o <;> simp

/-- The interface of the IK game: oracles without arguments and without replication, answering
group elements, and the test answering a key. -/
def ikIface (P K : Type) : CvIface where
  Orc := IkOrc
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg _ := Unit
  Res
    | .test => K
    | _ => P
  Ev := Unit
  decEv := inferInstance

/-- The oracle names of the IK interface are finite. -/
instance : Fintype (ikIface P K).Orc := inferInstanceAs (Fintype IkOrc)

/-- The encodings of the IK interface: no indices, no arguments, results decoded at their
types. -/
def ikEnc : ExportEnc (ikSig pub dh kdf lab prf) (ikIface P K) where
  idx _ _ := []
  arg _ _ := []
  res
    | .test, vs => ikDecode X P K M .key (vs.getD 0 ⟨.bool, false⟩)
    | .pkI, vs => ikDecode X P K M .grp (vs.getD 0 ⟨.bool, false⟩)
    | .pkR, vs => ikDecode X P K M .grp (vs.getD 0 ⟨.bool, false⟩)
    | .msg1, vs => ikDecode X P K M .grp (vs.getD 0 ⟨.bool, false⟩)
    | .msg2, vs => ikDecode X P K M .grp (vs.getD 0 ⟨.bool, false⟩)
  ev _ _ := ()

/-- The replication parameters of the operations of PRF-ODH. -/
def ikNq : DHVar → ParamId
  | .ga => 0
  | .gb => 1
  | .gab => 2

/-- The replication parameters of PRF-ODH are distinct. -/
theorem ikNq_inj : Function.Injective ikNq := by
  intro a b h
  cases a <;> cases b <;> simp_all [ikNq]

/-- **The PRF-ODH equivalence over the IK signature**, at the label type and with the empty
answer past the grade. -/
noncomputable abbrev ikE : CvEquiv (ikSig pub dh kdf lab prf) :=
  prfOdhLib (ikY pub dh kdf lab prf) IkTy.lbl ikNq ikNq_inj []

/-- Terms of the IK context. -/
abbrev IkExp := Exp (ikSig pub dh kdf lab prf)

/-- Bodies of the IK context. -/
abbrev IkBody := Body (ikSig pub dh kdf lab prf) (ikE pub dh kdf lab prf).imp

/-- The static exponents: `sI` is the variable `10`, `sR` the variable `11`. -/
def ikStatic : List (Var × IkTy) := [(10, .exp), (11, .exp)]

/-- `pkI() := return(pub(sI))`. -/
def ikPkI : IkBody pub dh kdf lab prf := .ret [.app IkFn.pub [.var 10 []]] 0

/-- `pkR() := return(pub(sR))`. -/
def ikPkR : IkBody pub dh kdf lab prf := .ret [.app IkFn.pub [.var 11 []]] 0

/-- `msg1() := e <- call ga(); return(e)`, the initiator's ephemeral share. -/
def ikMsg1 : IkBody pub dh kdf lab prf := .call [20] DHVar.ga [] (.ret [.var 20 []] 0)

/-- `msg2() := e <- call gb(); return(e)`, the responder's ephemeral share. -/
def ikMsg2 : IkBody pub dh kdf lab prf := .call [21] DHVar.gb [] (.ret [.var 21 []] 0)

/-- The test of the session key: the shares `a = g^eI` and `b = g^eR`, `es = dh(sR, a)`,
`ss = dh(sR, pub(sI))`, `k1 = kdf(ss, es)`, `se = dh(sI, b)`, and the key
`k2 <- call gab(lab(k1, se))`, returned. -/
def ikTest : IkBody pub dh kdf lab prf :=
  .call [30] DHVar.ga [] (.call [31] DHVar.gb []
    (.assign 32 (.app IkFn.dh [.var 11 [], .var 30 []])
      (.assign 33 (.app IkFn.dh [.var 11 [], .app IkFn.pub [.var 10 []]])
        (.assign 34 (.app IkFn.kdf [.var 33 [], .var 32 []])
          (.assign 35 (.app IkFn.dh [.var 10 [], .var 31 []])
            (.call [36] DHVar.gab [.app IkFn.lab [.var 34 [], .var 35 []]]
              (.ret [.var 36 []] 0)))))))

/-- **The context of the IK key**: the static exponents drawn at the first activation and the
five oracles in parallel, each available once. -/
def ikCtx : CryptoCtx (ikSig pub dh kdf lab prf) (ikE pub dh kdf lab prf) (ikIface P K) where
  init := ikStatic
  cells := []
  oracles := .par (.decl IkOrc.pkI [] (ikPkI pub dh kdf lab prf))
    (.par (.decl IkOrc.pkR [] (ikPkR pub dh kdf lab prf))
      (.par (.decl IkOrc.msg1 [] (ikMsg1 pub dh kdf lab prf))
        (.par (.decl IkOrc.msg2 [] (ikMsg2 pub dh kdf lab prf))
          (.decl IkOrc.test [] (ikTest pub dh kdf lab prf)))))
  sites := []

/-- **The real game**: the context with the real side of PRF-ODH plugged; its test returns the
session key `k2`. -/
noncomputable abbrev ikG₀ : Game (ikSig pub dh kdf lab prf) (ikIface P K) :=
  (ikCtx pub dh kdf lab prf).plugPkg ((ikE pub dh kdf lab prf).lhs 0)

/-- **The random-key game**: the context with the ideal side of PRF-ODH plugged; its test returns
a key drawn at the first activation and read by no other oracle. -/
noncomputable abbrev ikG₁ : Game (ikSig pub dh kdf lab prf) (ikIface P K) :=
  (ikCtx pub dh kdf lab prf).plugPkg ((ikE pub dh kdf lab prf).rhs 0)

/-- **The checker accepts the PRF-ODH step**: the `crypto` step at `ikE` with the context
`ikCtx` goes from the real game to the random-key game. -/
theorem ikKey_crypto :
    crypto (ikE pub dh kdf lab prf) (ikCtx pub dh kdf lab prf) (ikG₀ pub dh kdf lab prf) =
      some (ikG₁ pub dh kdf lab prf) := by
  have h₁ : (ikCtx pub dh kdf lab prf).plugPkgOk ((ikE pub dh kdf lab prf).lhs 0) = true := by
    rfl
  have h₂ : (ikCtx pub dh kdf lab prf).plugPkgOk ((ikE pub dh kdf lab prf).rhs 0) = true := by
    rfl
  have h₃ : (ikCtx pub dh kdf lab prf).plugSepOk ((ikE pub dh kdf lab prf).lhs 0) = true := by
    rfl
  have h₄ : (ikCtx pub dh kdf lab prf).plugSepOk ((ikE pub dh kdf lab prf).rhs 0) = true := by
    rfl
  have h₅ : ((ikE pub dh kdf lab prf).lhs 0).sideOk (ikE pub dh kdf lab prf).nq = true := by rfl
  have h₆ : ((ikE pub dh kdf lab prf).rhs 0).sideOk (ikE pub dh kdf lab prf).nq = true := by rfl
  have h₇ : (ikCtx pub dh kdf lab prf).siteCurOk = true := by rfl
  unfold crypto cryptoSides
  split_ifs with hc
  · rfl
  · exact absurd (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, rfl⟩) hc

/-- **The context calls `gab` once**: only the test calls it, once, at its single instance. -/
theorem ikCtx_callBound_gab (ρ : ParamVal) :
    (ikCtx pub dh kdf lab prf).callBound ρ (ikEnc pub dh kdf lab prf) DHVar.gab ≤ 1 := by
  exact le_of_eq rfl

/-- The grade of the IK context: one call of `gab`, and the call bound of the context at the
public values. -/
noncomputable def ikGrade (ρ : ParamVal) (o : DHVar) : ℕ :=
  if o = .gab then 1 else (ikCtx pub dh kdf lab prf).callBound ρ (ikEnc pub dh kdf lab prf) o

/-- **Secrecy of the IK session key.** The real game, whose test returns the session key `k2`
of the honest pair, realizes the random-key game, whose test returns a fresh key, with bound at
the environment `Z` the snPRF-ODH advantage of `snPrfOdhRed` of the reduction `prfOdhRed` of the
reduction of `Z` against the context. -/
theorem ikKey_secret (ρ : ParamVal) :
    Realizes ((ikG₀ pub dh kdf lab prf).game ρ (ikEnc pub dh kdf lab prf)).sys
      ((ikG₁ pub dh kdf lab prf).game ρ (ikEnc pub dh kdf lab prf)).sys fun _ Z =>
        snPrfOdhAdvantage pub (ikOdh dh prf) fun pu pv => snPrfOdhRed pu pv
          (prfOdhRed (ikY pub dh kdf lab prf)
            (((ikCtx pub dh kdf lab prf).den ρ (ikEnc pub dh kdf lab prf)).prot.reduction Z)) := by
  have hq : (ikCtx pub dh kdf lab prf).callBound ρ (ikEnc pub dh kdf lab prf) ≤
      ikGrade pub dh kdf lab prf ρ := fun o => by
    by_cases h : o = .gab
    · subst h; simpa [ikGrade] using ikCtx_callBound_gab pub dh kdf lab prf ρ
    · unfold ikGrade; split_ifs with h'
      exacts [absurd h' h, le_rfl]
  have h := crypto_sound_of_le ρ (ikEnc pub dh kdf lab prf) (ikKey_crypto pub dh kdf lab prf) hq
  have hb : ∀ B, (ikE pub dh kdf lab prf).bound (ikGrade pub dh kdf lab prf ρ) B =
      snPrfOdhAdvantage pub (ikOdh dh prf) fun pu pv => snPrfOdhRed pu pv
        (prfOdhRed (ikY pub dh kdf lab prf) B) := fun B => by
    have h1 : ikGrade pub dh kdf lab prf ρ DHVar.gab ≤ 1 := by unfold ikGrade; simp
    exact prfOdhLib_bound (ikY pub dh kdf lab prf) IkTy.lbl ikNq ikNq_inj [] _ h1 B
  exact Realizes.mono h fun _ Z => (hb _).le

/-- The IK signature at the one-point carriers, the instance at which the checks of the games are
evaluated. -/
noncomputable abbrev ikSig₁ : CvSig :=
  ikSig (X := Unit) (P := Unit) (K := Unit) (M := Unit) (fun _ => ()) (fun _ _ => ())
    (fun _ _ => ()) (fun _ _ => ()) (fun _ _ => ())

/-- The identity on type codes and function symbols, as a map of signatures from the IK
signature at the one-point carriers. -/
def ikSigMap : CvSig.Map ikSig₁ (ikSig pub dh kdf lab prf) where
  ty := id
  fn := id
  ev := id
  tbl := id
  ty_inj := Function.injective_id
  fn_inj := Function.injective_id
  dom_fn _ := (List.map_id _).symm
  cod_fn _ := rfl
  boolTy_eq := rfl
  idxTy_eq := rfl
  tblTy_tbl t := t.elim

/-- The map of the empty import signatures along `ikSigMap`. -/
def ikImpMap : ImpSig.Map (ikSigMap pub dh kdf lab prf) (ImpSig.empty ikSig₁)
    (ImpSig.empty (ikSig pub dh kdf lab prf)) where
  op q := q.elim
  argTy_op q := q.elim
  resTy_op q := q.elim

/-- **The well-formedness check of the random-key game**: its syntax is the image under
`ikSigMap` of the game at the one-point carriers (`Pkg.wfB_mapSig`), whose check the kernel
evaluates. -/
theorem ikG₁_wfB : (ikG₁ pub dh kdf lab prf).wfB = true := by
  have h : ikG₁ pub dh kdf lab prf = Pkg.mapSig (I' := ikIface P K) (ikSigMap pub dh kdf lab prf)
      (ikImpMap pub dh kdf lab prf) (fun o : IkOrc => o)
      (ikG₁ (X := Unit) (P := Unit) (K := Unit) (M := Unit) (fun _ => ()) (fun _ _ => ())
        (fun _ _ => ()) (fun _ _ => ()) (fun _ _ => ())) := rfl
  rw [h]
  exact (Pkg.wfB_mapSig ..).trans (by decide +kernel)

/-- **The well-formedness check of the real game**, likewise. -/
theorem ikG₀_wfB : (ikG₀ pub dh kdf lab prf).wfB = true := by
  have h : ikG₀ pub dh kdf lab prf = Pkg.mapSig (I' := ikIface P K) (ikSigMap pub dh kdf lab prf)
      (ikImpMap pub dh kdf lab prf) (fun o : IkOrc => o)
      (ikG₀ (X := Unit) (P := Unit) (K := Unit) (M := Unit) (fun _ => ()) (fun _ _ => ())
        (fun _ _ => ()) (fun _ _ => ()) (fun _ _ => ())) := rfl
  rw [h]
  exact (Pkg.wfB_mapSig ..).trans (by decide +kernel)

omit [DecidableEq P] [Inhabited P] [DecidableEq K] [Inhabited K] [Fintype K] [Nonempty K] in
/-- The oracles of the IK game are finitely many, as needed by the `crypto` step of the checker. -/
theorem ikOrc_finite : Finite (ikIface P K).Orc := inferInstanceAs (Finite IkOrc)

/-- **The game sequence of IK key secrecy**: the `crypto` step at PRF-ODH with the context
`ikCtx`. -/
noncomputable def ikSteps : List (Step (ikSig pub dh kdf lab prf) (ikIface P K)) :=
  [@Step.crypto _ _ Rule.Valid (ikE pub dh kdf lab prf) (ikCtx pub dh kdf lab prf) ikOrc_finite]

/-- **The checker accepts the sequence**: from the real game it returns the random-key game,
which passes the well-formedness check. -/
theorem ikKey_seq_run :
    Seq.run (ikSteps pub dh kdf lab prf) (ikG₀ pub dh kdf lab prf) =
      some (ikG₁ pub dh kdf lab prf) := by
  have hwf := ikG₁_wfB pub dh kdf lab prf
  simp only [ikSteps, Seq.run, Step.run, Step.pass, ikKey_crypto, Option.bind_some, hwf,
    ↓reduceIte]

/-- **Secrecy of the IK session key along the checked sequence**: the real game realizes the
random-key game at the bound of the sequence `ikSteps`. -/
theorem ikKey_seq_secret (ρ : ParamVal) :
    Realizes ((ikG₀ pub dh kdf lab prf).game ρ (ikEnc pub dh kdf lab prf)).sys
      ((ikG₁ pub dh kdf lab prf).game ρ (ikEnc pub dh kdf lab prf)).sys
      (Seq.bound ρ (ikEnc pub dh kdf lab prf) (ikSteps pub dh kdf lab prf)
        (ikG₀ pub dh kdf lab prf)) :=
  Seq.sound ρ (ikEnc pub dh kdf lab prf) (ikSteps pub dh kdf lab prf)
    (Pkg.wfB_sound _ (ikG₀_wfB pub dh kdf lab prf)) ⟨trivial, fun _ _ => trivial⟩ (ikKey_seq_run pub dh kdf lab prf)

end CatCrypt.GameLang.NoiseIK
