/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SeqTyped

/-!
# Tests of rules sound at well-typed environments: the challenge rule of HPKE

A signature with the two symbols of the HPKE challenge: `mkChal(b, k, c)` packs a bit, a key and
a ciphertext into a challenge, and `encOk(a)` reads the bit of a challenge. On arguments of other
types the symbols return the default element of their result type. The rule
`encOk(mkChal(b, k, c)) → b` of the HPKE example
does not hold at every environment: where `b` reads a key, the left side is a Boolean and the
right side a key (`t_chal_not_sound`), so it cannot be a `Rule`. It holds at every instance
whose left side is well typed with defined reads at a well-typed environment
(`t_chal_soundTyped`).

## Main results

* `cSig`, `cTyped` — the challenge signature and its typed interpretation.
* `chalLhs`, `chalRhs` — the two sides of the challenge rule.
* `t_chal_not_sound` — the rule fails at an ill-typed environment.
* `chalLhs_inst` — the instance of the left side at a binding.
* `t_chal_soundTyped` — the rule is sound at well-typed instances.
* `t_chal_inst` — its instance at well-typed terms keeps values.
* `chalRuleT`, `chalRulesT`, `t_chal_step` — the challenge rule as a typed rule, and its rewrite.
* An example of `Seq.sound_typed` at a step list of a `simplify` at the typed challenge rule.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SeqTypedTest

/-- Type codes of the challenge signature. -/
inductive CTy
  /-- Bits. -/
  | bool
  /-- Keys. -/
  | key
  /-- Ciphertexts. -/
  | ct
  /-- Challenges. -/
  | chal
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Carriers of the challenge signature. -/
abbrev cCar : CTy → Type
  | .bool => Bool
  | .key => ℕ
  | .ct => ℕ
  | .chal => Bool × ℕ × ℕ
  | .idx => ℕ

instance (t : CTy) : DecidableEq (cCar t) := by cases t <;> exact inferInstance

instance (t : CTy) : Inhabited (cCar t) := by cases t <;> exact inferInstance

/-- Function symbols of the challenge signature. -/
inductive CFn
  /-- `mkChal(b, k, c)`. -/
  | mkChal
  /-- `encOk(a)`. -/
  | encOk
  deriving DecidableEq

/-- Argument types. -/
abbrev cDom : CFn → List CTy
  | .mkChal => [.bool, .key, .ct]
  | .encOk => [.chal]

/-- Result types. -/
abbrev cCod : CFn → CTy
  | .mkChal => .chal
  | .encOk => .bool

/-- The interpretation: packing and reading the bit of a challenge, the default element of the
result type on arguments of other types. -/
def cInterp : CFn → List ((t : CTy) × cCar t) → (t : CTy) × cCar t
  | .mkChal, [⟨.bool, b⟩, ⟨.key, k⟩, ⟨.ct, c⟩] => ⟨.chal, (b, k, c)⟩
  | .encOk, [⟨.chal, a⟩] => ⟨.bool, a.1⟩
  | f, _ => ⟨cCod f, default⟩

/-- **The challenge signature.** -/
noncomputable abbrev cSig : CvSig where
  Ty := CTy
  Car := cCar
  dist := fun _ => PMF.pure default
  Fn := CFn
  dom := cDom
  cod := cCod
  interp := cInterp
  boolTy := .bool
  ofBool := fun b => b
  idxTy := .idx
  ofIdx := fun n => n
  toIdx := fun n => n
  toIdx_ofIdx := fun _ => rfl
  EvName := Unit
  TblName := Empty
  tblTy := Empty.elim

/-- The typed interpretation of the challenge signature. -/
def cInterpT : (f : CFn) → HList cCar (cDom f) → cCar (cCod f)
  | .mkChal, .cons b (.cons k (.cons c .nil)) => (b, k, c)
  | .encOk, .cons a .nil => a.1

/-- **The typed interpretation** of the challenge signature. -/
noncomputable def cTyped : cSig.Typed where
  interpT := cInterpT
  interp_vals f xs := by
    cases f with
    | mkChal =>
      match xs with
      | .cons b (.cons k (.cons c .nil)) => rfl
    | encOk =>
      match xs with
      | .cons a .nil => rfl

/-- The left side of the challenge rule, `encOk(mkChal(b, k, c))` with `b = 0`, `k = 1`,
`c = 2`. -/
noncomputable def chalLhs : Exp cSig :=
  .app CFn.encOk [.app CFn.mkChal [.var 0 [], .var 1 [], .var 2 []]]

/-- The right side of the challenge rule, `b`. -/
noncomputable def chalRhs : Exp cSig := .var 0 []

/-- An environment where every array reads the key `5`. -/
noncomputable def keyEnv : ExpEnv cSig where
  read _ _ := ⟨CTy.key, (5 : ℕ)⟩
  defd _ _ := true
  idx _ := 0
  cell _ := ⟨CTy.bool, false⟩

/-- **The challenge rule fails at an ill-typed environment**: where `b` reads a key, the left side
is a Boolean and the right side the key. -/
theorem t_chal_not_sound : ¬ ∀ e : ExpEnv cSig, chalLhs.eval e = chalRhs.eval e := by
  intro h
  have h₁ := congrArg Sigma.fst (h keyEnv)
  have h₂ : (chalLhs.eval keyEnv).1 = CTy.bool := rfl
  have h₃ : (chalRhs.eval keyEnv).1 = CTy.key := rfl
  rw [h₂, h₃] at h₁
  exact absurd h₁ (by decide)

/-- The instance of the left side of the challenge rule at a binding. -/
theorem chalLhs_inst (θ : List (Var × Exp cSig)) :
    chalLhs.inst θ = .app CFn.encOk [.app CFn.mkChal [instσ θ 0 [], instσ θ 1 [], instσ θ 2 []]] :=
  rfl

/-- **The challenge rule is sound at well-typed instances.** -/
theorem t_chal_soundTyped : Rule.SoundTyped chalLhs chalRhs [] := by
  intro T e θ t he ht hd _
  rw [chalLhs_inst] at ht hd ⊢
  change Exp.HasTy T (instσ θ 0 []) t ∧ (instσ θ 0 []).Defd e ∧ _ = (instσ θ 0 []).eval e
  generalize instσ θ 0 [] = b at ht hd ⊢
  generalize instσ θ 1 [] = k at ht hd ⊢
  generalize instσ θ 2 [] = c at ht hd ⊢
  cases ht with
  | app hargs =>
    cases hargs with
    | cons hmk _ =>
      cases hmk with
      | app hvars =>
        cases hvars with
        | cons hb hrest =>
          cases hrest with
          | cons hk hrest =>
            cases hrest with
            | cons hc _ =>
              obtain ⟨⟨hdb, hdk, hdc, -⟩, -⟩ := hd
              refine ⟨hb, hdb, ?_⟩
              have h₀ := Exp.eval_hasTy cTyped he b _ hb hdb
              have h₁ := Exp.eval_hasTy cTyped he k _ hk hdk
              have h₂ := Exp.eval_hasTy cTyped he c _ hc hdc
              change cInterp CFn.encOk [cInterp CFn.mkChal [b.eval e, k.eval e, c.eval e]] =
                b.eval e
              generalize b.eval e = v₀ at h₀ ⊢
              generalize k.eval e = v₁ at h₁ ⊢
              generalize c.eval e = v₂ at h₂ ⊢
              obtain ⟨t₀, v₀⟩ := v₀
              obtain ⟨t₁, v₁⟩ := v₁
              obtain ⟨t₂, v₂⟩ := v₂
              simp only at h₀ h₁ h₂
              subst h₀ h₁ h₂
              rfl

/-- The types of the metavariables of the challenge rule. -/
def chalTys : TyEnv cSig := ⟨[(0, CTy.bool), (1, CTy.key), (2, CTy.ct)], []⟩

/-- **Test of `Rule.SoundTyped.eval_inst`.** The instance of the challenge rule at terms of the
types of its metavariables, with defined reads, keeps values at a well-typed environment. -/
theorem t_chal_inst {T : TyEnv cSig} {e : ExpEnv cSig} (he : e.WellTyped T)
    (θ : List (Var × Exp cSig))
    (hθ : ∀ x u, chalTys.var.lookup x = some u →
      ∃ m, θ.lookup x = some m ∧ Exp.HasTy T m u ∧ m.Defd e) :
    (chalLhs.inst θ).eval e = (chalRhs.inst θ).eval e := by
  obtain ⟨m₀, h₀, ht₀, hd₀⟩ := hθ 0 CTy.bool rfl
  obtain ⟨m₁, h₁, ht₁, hd₁⟩ := hθ 1 CTy.key rfl
  obtain ⟨m₂, h₂, ht₂, hd₂⟩ := hθ 2 CTy.ct rfl
  have hl : chalLhs.inst θ = .app CFn.encOk [.app CFn.mkChal [m₀, m₁, m₂]] := by
    rw [chalLhs_inst]
    simp only [instσ, h₀, h₁, h₂, Option.getD_some]
  refine t_chal_soundTyped.eval_inst he θ (t := CTy.bool) ?_ ?_ (fun _ h => by cases h)
  · rw [hl]
    exact .app (.cons (.app (.cons ht₀ (.cons ht₁ (.cons ht₂ .nil)))) .nil)
  · rw [hl]
    exact ⟨⟨hd₀, hd₁, hd₂, trivial⟩, trivial⟩

/-- **The challenge rule as a typed rule**: the structure of rules at the soundness at well-typed
environments, beside the rules sound at every environment. -/
noncomputable def chalRuleT : Rule cSig Rule.SoundTyped := ⟨chalLhs, chalRhs, [], t_chal_soundTyped⟩

/-- The typed rule set of the challenge rule. -/
noncomputable def chalRulesT : RuleSet cSig Rule.SoundTyped := ⟨[chalRuleT], [], fun _ h => by cases h⟩

/-- **The rewriting of `simplify` at a typed rule set**: the challenge rule rewrites
`encOk(mkChal(x[i], y[], z[]))` to `x[i]`. -/
theorem t_chal_step : chalRulesT.step []
    (.app CFn.encOk [.app CFn.mkChal [.var 5 [.idx 0], .var 6 [], .var 7 []]]) =
      some (.var 5 [.idx 0]) := by
  decide

open CatCrypt.Crypto.CryptoVerifLogic (CvIface) in
/-- **Test of `Seq.sound_typed`.** A step list of a `simplify` at the typed challenge rule is
sound under its hypotheses at typed rules, at the typed interpretation of the signature. -/
example {I : CvIface} (ρ : ParamVal) (enc : ExportEnc cSig I) {G G' : Game cSig I} (hG : G.WF)
    (hH : Seq.HypTyped ρ enc [.simplify chalRulesT {}] G)
    (h : Seq.run [.simplify chalRulesT {}] G = some G') :
    CatCrypt.Crypto.UCTransparent.Realizes (G.game ρ enc).sys (G'.game ρ enc).sys
      (Seq.bound ρ enc [.simplify chalRulesT {}] G) :=
  Seq.sound_typed ρ enc cTyped _ hG hH h

end CatCrypt.GameLang.SeqTypedTest
