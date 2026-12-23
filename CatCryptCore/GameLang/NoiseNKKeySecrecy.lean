/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.NoiseIKKeySecrecy

/-!
# Secrecy of the Noise NK session key in the game language

The session key of an honest Noise NK pair (Perrin, *The Noise Protocol Framework*, rev. 34,
pattern `NK`: `<- s`, `-> e, es`, `<- e, ee`) as a game of the game language, and its secrecy by
one checked `crypto` step at the PRF-ODH equivalence of core `GameLang/Lib/PRFODH.lean`. The
initiator knows the responder's static public value `g^sR` beforehand; with the ephemeral
exponents `eI`, `eR` the key schedule is

```
es = dh(sR, g^eI)   k1 = kdf(es)   k2 = prf(lab(k1), g^(eI eR))
```

as in the Squirrel and CryptoVerif models of NK, where `k1` is the chaining key after `es` and
`k2` the key derived from it and the ephemeral-ephemeral value `ee`.

The game `nkG₀` draws the static exponent `sR`; its oracles reveal the public values (`pkR`, and
the ephemeral shares `msg1`, `msg2`); the return of `msg2` makes the test oracle `test`
available, which returns `k2`. It is the context `nkCtx` with the real side of PRF-ODH plugged,
whose exponents are the ephemeral ones: `msg1` and `msg2` call `ga` and `gb`, and the test
computes the label `lab(k1)` from the first share and calls `gab` at it. The game `nkG₁` is the
context with the ideal side plugged: its test returns `emb(r)` for a key `r` drawn at the first
activation and read by no other oracle. The `crypto` step goes from `nkG₀` to `nkG₁`
(`nkKey_crypto`), so the real game realizes the random-key game at the PRF-ODH advantage of the
reduction of the environment against the context (`nkKey_secret`); the context calls `gab` once
(`nkCtx_callBound_gab`).

## Main results

* `nkSig`, `nkY` — the signature and its PRF-ODH symbols.
* `nkIface`, `nkEnc` — the interface of the game and its encodings.
* `nkCtx`, `nkG₀`, `nkG₁` — the context and the real and random-key games.
* `nkKey_crypto` — the `crypto` step at PRF-ODH from `nkG₀` to `nkG₁`.
* `nkSteps`, `nkKey_seq_run`, `nkKey_seq_secret` — the step as a game sequence accepted by the
  checker, and its soundness.
* `nkKey_seq_bound` — the bound of the sequence is the snPRF-ODH advantage of the reduction.
* `nkKey_secret` — the real game realizes the random-key game at the snPRF-ODH advantage of the
  reduction.
* `nkCtx_callBound_gab` — the context calls `gab` once.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.NoiseNK

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCrypt.GameLang.Lib
open scoped ENNReal

/-- Type codes of the NK game: Booleans, replication indices, exponents, group elements, keys
and labels. -/
inductive NkTy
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

/-- Function symbols of the NK game. -/
inductive NkFn
  /-- `pub(x) = g^x`. -/
  | pub
  /-- `odh(m, x, y) = prf(m, g^(xy))`. -/
  | odh
  /-- The embedding of a key. -/
  | emb
  /-- `dh(x, S) = S^x`. -/
  | dh
  /-- `kdf(es)`, the chaining key after `es`. -/
  | kdf
  /-- `lab(k)`, the label of the chaining key. -/
  | lab
  deriving DecidableEq

/-- The argument types of the symbols. -/
def nkDom : NkFn → List NkTy
  | .pub => [.exp]
  | .odh => [.lbl, .exp, .exp]
  | .emb => [.key]
  | .dh => [.exp, .grp]
  | .kdf => [.grp]
  | .lab => [.key]

/-- The result types of the symbols. -/
def nkCod : NkFn → NkTy
  | .pub => .grp
  | .odh => .key
  | .emb => .key
  | .dh => .grp
  | .kdf => .key
  | .lab => .lbl

variable (X P K M : Type) [DecidableEq X] [Inhabited X] [Fintype X] [Nonempty X]
  [DecidableEq P] [Inhabited P] [DecidableEq K] [Inhabited K] [Fintype K] [Nonempty K]
  [DecidableEq M] [Inhabited M]

/-- The carriers of the NK game. -/
abbrev nkCar : NkTy → Type
  | .bool => Bool
  | .idx => ℕ
  | .exp => X
  | .grp => P
  | .key => K
  | .lbl => M

/-- The carriers have decidable equality. -/
instance nkDec : ∀ t, DecidableEq (nkCar X P K M t)
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .idx => inferInstanceAs (DecidableEq ℕ)
  | .exp => inferInstanceAs (DecidableEq X)
  | .grp => inferInstanceAs (DecidableEq P)
  | .key => inferInstanceAs (DecidableEq K)
  | .lbl => inferInstanceAs (DecidableEq M)

/-- The carriers are inhabited. -/
instance nkInh : ∀ t, Inhabited (nkCar X P K M t)
  | .bool => inferInstanceAs (Inhabited Bool)
  | .idx => inferInstanceAs (Inhabited ℕ)
  | .exp => inferInstanceAs (Inhabited X)
  | .grp => inferInstanceAs (Inhabited P)
  | .key => inferInstanceAs (Inhabited K)
  | .lbl => inferInstanceAs (Inhabited M)

/-- The default distributions: exponents and keys uniform, the others at their default. -/
noncomputable def nkDist : (t : NkTy) → PMF (nkCar X P K M t)
  | .exp => PMF.uniformFintype X
  | .key => PMF.uniformFintype K
  | _ => PMF.pure default

/-- The decoding of a value at a type, the default at another type. -/
def nkDecode (t : NkTy) : (Σ t, nkCar X P K M t) → nkCar X P K M t
  | ⟨t', v⟩ => if h : t' = t then h ▸ v else default

variable {X P K M}

omit [Fintype X] [Nonempty X] [DecidableEq P] [DecidableEq K] [Fintype K] [Nonempty K]
  [DecidableEq M] [DecidableEq X] in
/-- Decoding a value at its own type returns it. -/
@[simp] theorem nkDecode_mk (t : NkTy) (v : nkCar X P K M t) :
    nkDecode X P K M t ⟨t, v⟩ = v := by
  simp [nkDecode]

variable (pub : X → P) (dh : X → P → P) (kdf : P → K) (lab : K → M) (prf : M → P → K)

/-- The interpretation of the symbols on decoded arguments. -/
def nkInterp : NkFn → List (Σ t, nkCar X P K M t) → Σ t, nkCar X P K M t
  | .pub, [x] => ⟨.grp, pub (nkDecode X P K M .exp x)⟩
  | .odh, [m, x, y] => ⟨.key, prf (nkDecode X P K M .lbl m)
      (dh (nkDecode X P K M .exp x) (pub (nkDecode X P K M .exp y)))⟩
  | .emb, [r] => ⟨.key, nkDecode X P K M .key r⟩
  | .dh, [x, s] => ⟨.grp, dh (nkDecode X P K M .exp x) (nkDecode X P K M .grp s)⟩
  | .kdf, [a] => ⟨.key, kdf (nkDecode X P K M .grp a)⟩
  | .lab, [k] => ⟨.lbl, lab (nkDecode X P K M .key k)⟩
  | _, _ => ⟨.bool, false⟩

/-- **The signature of the NK game.** -/
noncomputable abbrev nkSig : CvSig where
  Ty := NkTy
  Car := nkCar X P K M
  decCar := nkDec X P K M
  inhCar := nkInh X P K M
  dist := nkDist X P K M
  Fn := NkFn
  dom := nkDom
  cod := nkCod
  interp := nkInterp pub dh kdf lab prf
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
def nkOdh (x : X) (S : P) (m : M) : K := prf m (dh x S)

/-- **The PRF-ODH symbols of the NK signature.** -/
noncomputable def nkY : PrfOdhSyms (nkSig pub dh kdf lab prf) X P M K pub (nkOdh dh prf) where
  xTy := .exp
  xOf := nkDecode X P K M .exp
  dist_x := by simp only [nkDecode_mk]; exact PMF.map_id _
  kTy := .key
  kOf := nkDecode X P K M .key
  dist_k := by simp only [nkDecode_mk]; exact PMF.map_id _
  mOf := nkDecode X P K M .lbl
  pTy := .grp
  pVal p := ⟨.grp, p⟩
  kVal k := ⟨.key, k⟩
  pubFn := .pub
  odhFn := .odh
  embFn := .emb
  interp_pub _ := rfl
  interp_odh _ _ _ := rfl
  interp_emb _ := rfl

/-- The oracles of the NK game: the responder's static public value, the two ephemeral shares
and the test of the session key. -/
inductive NkOrc
  /-- The responder's static public value. -/
  | pkR
  /-- The initiator's ephemeral share, the first message. -/
  | msg1
  /-- The responder's ephemeral share, the second message. -/
  | msg2
  /-- The test of the session key. -/
  | test
  deriving DecidableEq

/-- The oracles of the NK game are finitely many. -/
instance : Fintype NkOrc where
  elems := {.pkR, .msg1, .msg2, .test}
  complete o := by cases o <;> simp

/-- The interface of the NK game: oracles without arguments and without replication, answering
group elements, and the test answering a key. An `abbrev`, so that game-step goals in which
the constructors of `NkOrc` stand at `(nkIface P K).Orc` are type-correct at the default
transparency and `rw`/`simp` apply to them. -/
abbrev nkIface (P K : Type) : CvIface where
  Orc := NkOrc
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

/-- The oracle names of the NK interface are finite. -/
instance : Fintype (nkIface P K).Orc := inferInstanceAs (Fintype NkOrc)

/-- The encodings of the NK interface: no indices, no arguments, results decoded at their
types. -/
abbrev nkEnc : ExportEnc (nkSig pub dh kdf lab prf) (nkIface P K) where
  idx _ _ := []
  arg _ _ := []
  res
    | .test, vs => nkDecode X P K M .key (vs.getD 0 ⟨.bool, false⟩)
    | .pkR, vs => nkDecode X P K M .grp (vs.getD 0 ⟨.bool, false⟩)
    | .msg1, vs => nkDecode X P K M .grp (vs.getD 0 ⟨.bool, false⟩)
    | .msg2, vs => nkDecode X P K M .grp (vs.getD 0 ⟨.bool, false⟩)
  ev _ _ := ()

/-- The replication parameters of the operations of PRF-ODH. -/
def nkNq : DHVar → ParamId
  | .ga => 0
  | .gb => 1
  | .gab => 2

/-- The replication parameters of PRF-ODH are distinct. -/
theorem nkNq_inj : Function.Injective nkNq := by
  intro a b h
  cases a <;> cases b <;> simp_all [nkNq]

/-- **The PRF-ODH equivalence over the NK signature**, at the label type and with the empty
answer past the grade. -/
noncomputable abbrev nkE : CvEquiv (nkSig pub dh kdf lab prf) :=
  prfOdhLib (nkY pub dh kdf lab prf) NkTy.lbl nkNq nkNq_inj []

/-- Bodies of the NK context. -/
abbrev NkBody := Body (nkSig pub dh kdf lab prf) (nkE pub dh kdf lab prf).imp

/-- The static exponent `sR`, the variable `11`. -/
def nkStatic : List (Var × NkTy) := [(11, .exp)]

/-- `pkR() := return(pub(sR))`. -/
def nkPkR : NkBody pub dh kdf lab prf := .ret [.app NkFn.pub [.var 11 []]] 0

/-- `msg1() := e <- call ga(); return(e)`, the initiator's ephemeral share. -/
def nkMsg1 : NkBody pub dh kdf lab prf := .call [20] DHVar.ga [] (.ret [.var 20 []] 0)

/-- `msg2() := e <- call gb(); return(e)`, the responder's ephemeral share; its return makes the
test available (site `1`). -/
def nkMsg2 : NkBody pub dh kdf lab prf := .call [21] DHVar.gb [] (.ret [.var 21 []] 1)

/-- The test of the session key: the first share `a = g^eI`, `es = dh(sR, a)`, `k1 = kdf(es)`,
and the key `k2 <- call gab(lab(k1))`, returned. -/
def nkTest : NkBody pub dh kdf lab prf :=
  .call [30] DHVar.ga []
    (.assign 32 (.app NkFn.dh [.var 11 [], .var 30 []])
      (.assign 34 (.app NkFn.kdf [.var 32 []])
        (.call [36] DHVar.gab [.app NkFn.lab [.var 34 []]]
          (.ret [.var 36 []] 0))))

/-- **The context of the NK key**: the static exponent drawn at the first activation, the three
public oracles in parallel, each available once, and the test made available by the return of
`msg2`. -/
def nkCtx : CryptoCtx (nkSig pub dh kdf lab prf) (nkE pub dh kdf lab prf) (nkIface P K) where
  init := nkStatic
  cells := []
  oracles := .par (.decl NkOrc.pkR [] (nkPkR pub dh kdf lab prf))
    (.par (.decl NkOrc.msg1 [] (nkMsg1 pub dh kdf lab prf))
      (.decl NkOrc.msg2 [] (nkMsg2 pub dh kdf lab prf)))
  sites := [(1, .decl NkOrc.test [] (nkTest pub dh kdf lab prf))]

/-- **The real game**: the context with the real side of PRF-ODH plugged; its test returns the
session key `k2`. -/
noncomputable abbrev nkG₀ : Game (nkSig pub dh kdf lab prf) (nkIface P K) :=
  (nkCtx pub dh kdf lab prf).plugPkg ((nkE pub dh kdf lab prf).lhs 0)

/-- **The random-key game**: the context with the ideal side of PRF-ODH plugged; its test returns
a key drawn at the first activation and read by no other oracle. -/
noncomputable abbrev nkG₁ : Game (nkSig pub dh kdf lab prf) (nkIface P K) :=
  (nkCtx pub dh kdf lab prf).plugPkg ((nkE pub dh kdf lab prf).rhs 0)

/-- **The checker accepts the PRF-ODH step**: the `crypto` step at `nkE` with the context
`nkCtx` goes from the real game to the random-key game. -/
theorem nkKey_crypto :
    crypto (nkE pub dh kdf lab prf) (nkCtx pub dh kdf lab prf) (nkG₀ pub dh kdf lab prf) =
      some (nkG₁ pub dh kdf lab prf) := by
  have h₁ : (nkCtx pub dh kdf lab prf).plugPkgOk ((nkE pub dh kdf lab prf).lhs 0) = true := by
    rfl
  have h₂ : (nkCtx pub dh kdf lab prf).plugPkgOk ((nkE pub dh kdf lab prf).rhs 0) = true := by
    rfl
  have h₃ : (nkCtx pub dh kdf lab prf).plugSepOk ((nkE pub dh kdf lab prf).lhs 0) = true := by
    rfl
  have h₄ : (nkCtx pub dh kdf lab prf).plugSepOk ((nkE pub dh kdf lab prf).rhs 0) = true := by
    rfl
  have h₅ : ((nkE pub dh kdf lab prf).lhs 0).sideOk (nkE pub dh kdf lab prf).nq = true := by rfl
  have h₆ : ((nkE pub dh kdf lab prf).rhs 0).sideOk (nkE pub dh kdf lab prf).nq = true := by rfl
  have h₇ : (nkCtx pub dh kdf lab prf).siteCurOk = true := by rfl
  unfold crypto cryptoSides
  split_ifs with hc
  · rfl
  · exact absurd (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, rfl⟩) hc

/-- **The context calls `gab` once**: only the test calls it, once, at its single instance. -/
theorem nkCtx_callBound_gab (ρ : ParamVal) :
    (nkCtx pub dh kdf lab prf).callBound ρ (nkEnc pub dh kdf lab prf) DHVar.gab ≤ 1 := by
  exact le_of_eq rfl

/-- The grade of the NK context: one call of `gab`, and the call bound of the context at the
public values. -/
noncomputable def nkGrade (ρ : ParamVal) (o : DHVar) : ℕ :=
  if o = .gab then 1 else (nkCtx pub dh kdf lab prf).callBound ρ (nkEnc pub dh kdf lab prf) o

/-- **Secrecy of the NK session key.** The real game, whose test returns the session key `k2`
of the honest pair, realizes the random-key game, whose test returns a fresh key, with bound at
the environment `Z` the snPRF-ODH advantage of `snPrfOdhRed` of the reduction `prfOdhRed` of the
reduction of `Z` against the context. -/
theorem nkKey_secret (ρ : ParamVal) :
    Indist ((nkG₀ pub dh kdf lab prf).game ρ (nkEnc pub dh kdf lab prf)).sys
      ((nkG₁ pub dh kdf lab prf).game ρ (nkEnc pub dh kdf lab prf)).sys fun _ Z =>
        snPrfOdhAdvantage pub (nkOdh dh prf) fun pu pv => snPrfOdhRed pu pv
          (prfOdhRed (nkY pub dh kdf lab prf)
            (((nkCtx pub dh kdf lab prf).den ρ (nkEnc pub dh kdf lab prf)).prot.reduction Z)) := by
  have hq : (nkCtx pub dh kdf lab prf).callBound ρ (nkEnc pub dh kdf lab prf) ≤
      nkGrade pub dh kdf lab prf ρ := fun o => by
    by_cases h : o = .gab
    · subst h; simpa [nkGrade] using nkCtx_callBound_gab pub dh kdf lab prf ρ
    · unfold nkGrade; split_ifs with h'
      exacts [absurd h' h, le_rfl]
  have h := crypto_sound_of_le ρ (nkEnc pub dh kdf lab prf) (nkKey_crypto pub dh kdf lab prf) hq
  have hb : ∀ B, (nkE pub dh kdf lab prf).bound (nkGrade pub dh kdf lab prf ρ) B =
      snPrfOdhAdvantage pub (nkOdh dh prf) fun pu pv => snPrfOdhRed pu pv
        (prfOdhRed (nkY pub dh kdf lab prf) B) := fun B => by
    have h1 : nkGrade pub dh kdf lab prf ρ DHVar.gab ≤ 1 := by unfold nkGrade; simp
    exact prfOdhLib_bound (nkY pub dh kdf lab prf) NkTy.lbl nkNq nkNq_inj [] _ h1 B
  exact Realizes.mono h fun _ Z => (hb _).le

/-- The NK signature at the one-point carriers, the instance at which the checks of the games are
evaluated. -/
noncomputable abbrev nkSig₁ : CvSig :=
  nkSig (X := Unit) (P := Unit) (K := Unit) (M := Unit) (fun _ => ()) (fun _ _ => ())
    (fun _ => ()) (fun _ => ()) (fun _ _ => ())

/-- The identity on type codes and function symbols, as a map of signatures from the NK
signature at the one-point carriers. -/
def nkSigMap : CvSig.Map nkSig₁ (nkSig pub dh kdf lab prf) where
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

/-- The map of the empty import signatures along `nkSigMap`. -/
def nkImpMap : ImpSig.Map (nkSigMap pub dh kdf lab prf) (ImpSig.empty nkSig₁)
    (ImpSig.empty (nkSig pub dh kdf lab prf)) where
  op q := q.elim
  argTy_op q := q.elim
  resTy_op q := q.elim

/-- **The well-formedness check of the random-key game**: its syntax is the image under
`nkSigMap` of the game at the one-point carriers (`Pkg.wfB_mapSig`), whose check the kernel
evaluates. -/
theorem nkG₁_wfB : (nkG₁ pub dh kdf lab prf).wfB = true := by
  have h : nkG₁ pub dh kdf lab prf = Pkg.mapSig (I' := nkIface P K) (nkSigMap pub dh kdf lab prf)
      (nkImpMap pub dh kdf lab prf) (fun o : NkOrc => o)
      (nkG₁ (X := Unit) (P := Unit) (K := Unit) (M := Unit) (fun _ => ()) (fun _ _ => ())
        (fun _ => ()) (fun _ => ()) (fun _ _ => ())) := rfl
  rw [h]
  exact (Pkg.wfB_mapSig ..).trans (by decide +kernel)

/-- **The well-formedness check of the real game**, likewise. -/
theorem nkG₀_wfB : (nkG₀ pub dh kdf lab prf).wfB = true := by
  have h : nkG₀ pub dh kdf lab prf = Pkg.mapSig (I' := nkIface P K) (nkSigMap pub dh kdf lab prf)
      (nkImpMap pub dh kdf lab prf) (fun o : NkOrc => o)
      (nkG₀ (X := Unit) (P := Unit) (K := Unit) (M := Unit) (fun _ => ()) (fun _ _ => ())
        (fun _ => ()) (fun _ => ()) (fun _ _ => ())) := rfl
  rw [h]
  exact (Pkg.wfB_mapSig ..).trans (by decide +kernel)

omit [DecidableEq P] [Inhabited P] [DecidableEq K] [Inhabited K] [Fintype K] [Nonempty K] in
/-- The oracles of the NK game are finitely many, as needed by the `crypto` step of the checker. -/
theorem nkOrc_finite : Finite (nkIface P K).Orc := inferInstanceAs (Finite NkOrc)

/-- **The game sequence of NK key secrecy**: the `crypto` step at PRF-ODH with the context
`nkCtx`. -/
noncomputable def nkSteps : List (Step (nkSig pub dh kdf lab prf) (nkIface P K)) :=
  [@Step.crypto _ _ Rule.Valid (nkE pub dh kdf lab prf) (nkCtx pub dh kdf lab prf) nkOrc_finite]

/-- **The checker accepts the sequence**: from the real game it returns the random-key game,
which passes the well-formedness check. -/
theorem nkKey_seq_run :
    Seq.run (nkSteps pub dh kdf lab prf) (nkG₀ pub dh kdf lab prf) =
      some (nkG₁ pub dh kdf lab prf) := by
  have hwf := nkG₁_wfB pub dh kdf lab prf
  simp only [nkSteps, Seq.run, Step.run, Step.pass, nkKey_crypto, Option.bind_some, hwf,
    ↓reduceIte]

/-- **Secrecy of the NK session key along the checked sequence**: the real game realizes the
random-key game at the bound of the sequence `nkSteps`. -/
theorem nkKey_seq_secret (ρ : ParamVal) :
    Indist ((nkG₀ pub dh kdf lab prf).game ρ (nkEnc pub dh kdf lab prf)).sys
      ((nkG₁ pub dh kdf lab prf).game ρ (nkEnc pub dh kdf lab prf)).sys
      (Seq.bound ρ (nkEnc pub dh kdf lab prf) (nkSteps pub dh kdf lab prf)
        (nkG₀ pub dh kdf lab prf)) :=
  Seq.sound ρ (nkEnc pub dh kdf lab prf) (nkSteps pub dh kdf lab prf)
    (Pkg.wfB_sound _ (nkG₀_wfB pub dh kdf lab prf)) ⟨trivial, fun _ _ => trivial⟩
    (nkKey_seq_run pub dh kdf lab prf)

/-- **The bound of the sequence is the snPRF-ODH advantage of the reduction**: at the environment
`Z`, the bound of `nkSteps` is the snPRF-ODH advantage of `snPrfOdhRed` of `prfOdhRed` of the
reduction of `Z` against the context. -/
theorem nkKey_seq_bound (ρ : ParamVal) (ζ : Type)
    (Z : Env (Strat ζ (CvCall (nkIface P K)) (CvOut (nkIface P K))) ζ) :
    Seq.bound ρ (nkEnc pub dh kdf lab prf) (nkSteps pub dh kdf lab prf)
        (nkG₀ pub dh kdf lab prf) ζ Z =
      snPrfOdhAdvantage pub (nkOdh dh prf) fun pu pv => snPrfOdhRed pu pv
        (prfOdhRed (nkY pub dh kdf lab prf)
          (((nkCtx pub dh kdf lab prf).den ρ (nkEnc pub dh kdf lab prf)).prot.reduction Z)) := by
  have hwf := nkG₁_wfB pub dh kdf lab prf
  simp only [nkSteps, Seq.bound, Step.run, Step.pass, nkKey_crypto, Option.bind_some, hwf,
    ↓reduceIte, Step.bound, cryptoBound, add_zero]
  rw [Subsingleton.elim (Fintype.ofFinite (nkIface P K).Orc) instFintypeOrcNkIface]
  exact prfOdhLib_bound (nkY pub dh kdf lab prf) NkTy.lbl nkNq nkNq_inj [] _
    (nkCtx_callBound_gab pub dh kdf lab prf ρ) _

end CatCrypt.GameLang.NoiseNK
