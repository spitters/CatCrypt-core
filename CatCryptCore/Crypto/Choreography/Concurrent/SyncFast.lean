/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Sync

/-!
# The minimal synchronization pass on tabulated contexts

`syncMinN` carries its context as a function built by `SyncCtx.sync`, `SyncCtx.reset` and
`SyncCtx.meet`. Each `sync` reads the context it extends twice, and the formulas it builds
grow along the choreography, so evaluating the context of a long choreography costs time
exponential in the number of its messages.

`syncMinT` is the same pass on a table of the context over the pairs of a list of parties `U`,
each entry a formula in normal form (`PForm.norm`): the disjunction, over the sets of atoms at
which the formula is compromised, of the conjunction of the set. Two contexts that agree up to
the order `PForm.le` on the pairs of `U` give the same choreography and counter
(`syncMinT_spec`), when `U` contains the parties of the choreography. `syncMinFast` uses the
tabulated pass under that condition, and the compiled code computes `syncMin` by it
(`syncMin_eq_syncMinFast`, `@[csimp]`).

## Main definitions

* `PForm.norm`: the normal form of a formula.
* `SyncCtx.Eqv`: agreement of two contexts on the pairs of a list of parties.
* `SyncTbl`, `SyncTbl.ctx`, `SyncTbl.ofCtx`: tables of contexts.
* `syncMinT`, `syncMinFast`: the tabulated pass.

## Main results

* `PForm.compromised_norm`: the normal form is compromised exactly when the formula is.
* `syncPick_eqv`, `syncMinT_spec`: the passes agree on agreeing contexts.
* `syncMin_eq_syncMinFast`: the compiled code of `syncMin`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

variable {LL : LocalLang} {H K C : Type}

namespace PForm

/-- The conjunction of the atoms of a list, `bot` for the empty list. -/
def conjOf (A : List H) : PForm H := A.foldr (fun h f => .and (.atom h) f) .bot

/-- The disjunction of a list of formulas, `top` for the empty list. -/
def disjOf (fs : List (PForm H)) : PForm H := fs.foldr .or .top

/-- A conjunction of atoms is compromised when each of its atoms is corrupted. -/
theorem compromised_conjOf (S : H → Prop) (A : List H) :
    (conjOf A).compromised S ↔ ∀ h ∈ A, S h := by
  induction A with
  | nil => simp [conjOf, compromised]
  | cons h t ih => simp_all [conjOf, compromised]

/-- A disjunction is compromised when one of its formulas is. -/
theorem compromised_disjOf (S : H → Prop) (fs : List (PForm H)) :
    (disjOf fs).compromised S ↔ ∃ f ∈ fs, f.compromised S := by
  induction fs with
  | nil => simp [disjOf, compromised]
  | cons f t ih => simp_all [disjOf, compromised]

/-- A formula compromised at `S` is compromised at the atoms of the formula that satisfy
`S`. -/
theorem compromised_atoms {S : H → Prop} (p : PForm H) (h : p.compromised S) :
    p.compromised (fun x => x ∈ p.atoms ∧ S x) := by
  induction p with
  | atom x => exact ⟨by simp [atoms], h⟩
  | top => exact h
  | bot => exact h
  | and p q ihp ihq =>
    exact ⟨compromised_mono (fun x hx => ⟨by simp [atoms, hx.1], hx.2⟩) p (ihp h.1),
      compromised_mono (fun x hx => ⟨by simp [atoms, hx.1], hx.2⟩) q (ihq h.2)⟩
  | or p q ihp ihq =>
    rcases h with h | h
    · exact .inl (compromised_mono (fun x hx => ⟨by simp [atoms, hx.1], hx.2⟩) p (ihp h))
    · exact .inr (compromised_mono (fun x hx => ⟨by simp [atoms, hx.1], hx.2⟩) q (ihq h))

variable [DecidableEq H]

/-- The normal form of `p`: the disjunction, over the sub-lists `A` of the distinct atoms of
`p` at which `p` is compromised, of the conjunction of `A`. -/
def norm (p : PForm H) : PForm H :=
  disjOf (((subsetsOf p.atoms.dedup).filter fun A => p.compromisedB (· ∈ A)).map conjOf)

/-- The normal form is compromised exactly when the formula is. -/
theorem compromised_norm (S : H → Prop) (p : PForm H) :
    p.norm.compromised S ↔ p.compromised S := by
  classical
  simp only [norm, compromised_disjOf, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨f, ⟨A, ⟨-, hA⟩, rfl⟩, hf⟩
    rw [compromisedB_iff] at hA
    exact compromised_mono (fun x hx => (compromised_conjOf S A).1 hf x (by simpa using hx)) p hA
  · intro hp
    refine ⟨_, ⟨p.atoms.dedup.filter fun x => decide (S x),
      ⟨filter_mem_subsetsOf _ _, ?_⟩, rfl⟩, ?_⟩
    · rw [compromisedB_iff]
      exact compromised_mono (fun x hx => by simpa using hx) p (compromised_atoms p hp)
    · rw [compromised_conjOf]
      intro x hx
      simpa using (List.mem_filter.1 hx).2

/-- The normal form is below the formula. -/
theorem norm_le (p : PForm H) : p.norm.le p := fun S h => (compromised_norm S p).2 h

/-- The formula is below its normal form. -/
theorem le_norm (p : PForm H) : p.le p.norm := fun S h => (compromised_norm S p).1 h

end PForm

namespace SyncCtx

/-- Two contexts agree on the pairs of `U`, up to the order `PForm.le` in both directions. -/
def Eqv (U : List (Party H K)) (Δ Δ' : SyncCtx H K) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, (Δ a b).le (Δ' a b) ∧ (Δ' a b).le (Δ a b)

/-- Agreement is reflexive. -/
theorem Eqv.refl (U : List (Party H K)) (Δ : SyncCtx H K) : Eqv U Δ Δ :=
  fun _ _ _ _ => ⟨PForm.le_refl _, PForm.le_refl _⟩

/-- Agreement is transitive. -/
theorem Eqv.trans {U : List (Party H K)} {Δ₁ Δ₂ Δ₃ : SyncCtx H K} (h₁₂ : Eqv U Δ₁ Δ₂)
    (h₂₃ : Eqv U Δ₂ Δ₃) : Eqv U Δ₁ Δ₃ := fun a ha b hb =>
  ⟨PForm.le_trans (h₁₂ a ha b hb).1 (h₂₃ a ha b hb).1,
    PForm.le_trans (h₂₃ a ha b hb).2 (h₁₂ a ha b hb).2⟩

/-- `meet` maps agreeing contexts to agreeing contexts. -/
theorem meet_eqv {U : List (Party H K)} {Δ₁ Δ₁' Δ₂ Δ₂' : SyncCtx H K} (h₁ : Eqv U Δ₁ Δ₁')
    (h₂ : Eqv U Δ₂ Δ₂') : Eqv U (meet Δ₁ Δ₂) (meet Δ₁' Δ₂') := by
  intro a ha b hb
  exact ⟨fun S hS => hS.elim (fun x => .inl ((h₁ a ha b hb).1 S x))
      (fun x => .inr ((h₂ a ha b hb).1 S x)),
    fun S hS => hS.elim (fun x => .inl ((h₁ a ha b hb).2 S x))
      (fun x => .inr ((h₂ a ha b hb).2 S x))⟩

variable [DecidableEq H] [DecidableEq K] (P : PartyLabeling H K)

/-- `sync` from a party of `U` maps agreeing contexts to agreeing contexts. -/
theorem sync_eqv {U : List (Party H K)} {Δ Δ' : SyncCtx H K} (h : Eqv U Δ Δ')
    {h₁ : Party H K} (h₂ : Party H K) (hh₁ : h₁ ∈ U) :
    Eqv U (sync P Δ h₁ h₂) (sync P Δ' h₁ h₂) := by
  intro a ha b hb
  simp only [sync]
  split
  · subst b
    have e₂ := h a ha _ hb
    have e₁ := h a ha _ hh₁
    exact ⟨fun S hS => ⟨e₂.1 S hS.1, hS.2.elim (fun x => .inl (e₁.1 S x)) .inr⟩,
      fun S hS => ⟨e₂.2 S hS.1, hS.2.elim (fun x => .inl (e₁.2 S x)) .inr⟩⟩
  · exact h a ha b hb

/-- `reset` maps agreeing contexts to agreeing contexts. -/
theorem reset_eqv {U : List (Party H K)} {Δ Δ' : SyncCtx H K} (h : Eqv U Δ Δ')
    (p : Party H K) : Eqv U (reset P Δ p) (reset P Δ' p) := by
  intro a ha b hb
  simp only [reset]
  split
  · exact ⟨PForm.le_refl _, PForm.le_refl _⟩
  · exact h a ha b hb

end SyncCtx

variable [DecidableEq H] [DecidableEq K] (P : PartyLabeling H K)

/-- `syncPick` on agreeing contexts picks the same parties, and its contexts agree. -/
theorem syncPick_eqv {U : List (Party H K)} {h : Party H K} (hh : h ∈ U) :
    ∀ (hs : List (Party H K)) {Δ Δ' : SyncCtx H K}, (∀ x ∈ hs, x ∈ U) →
      SyncCtx.Eqv U Δ Δ' →
        (syncPick P h hs Δ).1 = (syncPick P h hs Δ').1 ∧
          SyncCtx.Eqv U (syncPick P h hs Δ).2 (syncPick P h hs Δ').2
  | [], _, _, _, he => ⟨rfl, he⟩
  | h' :: hs, Δ, Δ', hU, he => by
    have hh' : h' ∈ U := hU h' List.mem_cons_self
    have hU' : ∀ x ∈ hs, x ∈ U := fun x hx => hU x (List.mem_cons_of_mem _ hx)
    have hiff : (PForm.or (P.label h').integ (P.label h).integ).le (Δ h' h) ↔
        (PForm.or (P.label h').integ (P.label h).integ).le (Δ' h' h) :=
      ⟨fun x => PForm.le_trans x (he h' hh' h hh).1,
        fun x => PForm.le_trans x (he h' hh' h hh).2⟩
    by_cases hc : h' = h ∨ (PForm.or (P.label h').integ (P.label h).integ).le (Δ h' h)
    · have hc' : h' = h ∨ (PForm.or (P.label h').integ (P.label h).integ).le (Δ' h' h) :=
        hc.imp id hiff.1
      simp only [syncPick, hc, hc', ite_true]
      exact syncPick_eqv hh hs hU' he
    · have hc' : ¬ (h' = h ∨ (PForm.or (P.label h').integ (P.label h).integ).le (Δ' h' h)) :=
        fun x => hc (x.imp id hiff.2)
      simp only [syncPick, hc, hc', ite_false]
      have r := syncPick_eqv hh hs hU' (SyncCtx.sync_eqv P he h hh')
      exact ⟨by rw [r.1], r.2⟩

/-- A table of a context: formulas indexed by pairs of parties. -/
abbrev SyncTbl (H K : Type) : Type := List ((Party H K × Party H K) × PForm H)

/-- The context of a table: the entry of a pair, `top` for a pair without entry. -/
def SyncTbl.ctx (t : SyncTbl H K) : SyncCtx H K := fun a b => (t.lookup (a, b)).getD .top

/-- The table of a context on the pairs of `U`, each formula in normal form. -/
def SyncTbl.ofCtx (U : List (Party H K)) (Δ : SyncCtx H K) : SyncTbl H K :=
  U.flatMap fun a => U.map fun b => ((a, b), (Δ a b).norm)

/-- A list whose entries with key `k` all carry `v`, and which has one, looks up `v` at `k`. -/
theorem lookup_eq_of {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) (v : β)
    (hall : ∀ p ∈ l, p.1 = k → p.2 = v) (hex : ∃ p ∈ l, p.1 = k) : l.lookup k = some v := by
  induction l with
  | nil => simp at hex
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    by_cases hk : k = k'
    · subst hk
      simp only [List.lookup, beq_self_eq_true]
      exact congrArg some (hall (k, v') List.mem_cons_self rfl)
    · have hk' : (k == k') = false := by simpa using hk
      simp only [List.lookup, hk']
      apply ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))
      obtain ⟨q, hq, rfl⟩ := hex
      rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd rfl hk
      · exact ⟨q, hq, rfl⟩

/-- On the pairs of `U`, the table of `Δ` gives the normal form of `Δ`. -/
theorem SyncTbl.ctx_ofCtx_apply {U : List (Party H K)} (Δ : SyncCtx H K) {a b : Party H K}
    (ha : a ∈ U) (hb : b ∈ U) : (SyncTbl.ofCtx U Δ).ctx a b = (Δ a b).norm := by
  have hl : (SyncTbl.ofCtx U Δ).lookup (a, b) = some (Δ a b).norm := by
    apply lookup_eq_of
    · intro p hp hk
      simp only [SyncTbl.ofCtx, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨a', -, b', -, rfl⟩ := hp
      simp only [Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rfl
    · exact ⟨((a, b), (Δ a b).norm), by
        simp only [SyncTbl.ofCtx, List.mem_flatMap, List.mem_map]
        exact ⟨a, ha, b, hb, rfl⟩, rfl⟩
  simp [SyncTbl.ctx, hl]

/-- The context of the table of `Δ` agrees with `Δ` on `U`. -/
theorem SyncTbl.eqv_ofCtx (U : List (Party H K)) (Δ : SyncCtx H K) :
    SyncCtx.Eqv U (SyncTbl.ofCtx U Δ).ctx Δ := by
  intro a ha b hb
  rw [SyncTbl.ctx_ofCtx_apply Δ ha hb]
  exact ⟨PForm.norm_le _, PForm.le_norm _⟩

/-- The minimal synchronization pass `syncMinN` on tables of contexts over `U`: the context is
read from the table, and every context the pass continues with is tabulated (`SyncTbl.ofCtx`). -/
def syncMinT (U : List (Party H K)) (e₀ : Expr LL) (c : Party H K → Party H K → C) :
    CStmt LL H K C → SyncTbl H K → Var → CStmt LL H K C × SyncTbl H K × Var
  | .skip, t, z => (.skip, t, z)
  | .letAt p x l e s, t, z =>
      let r := syncMinT U e₀ c s t z
      (.letAt p x l e r.1, r.2)
  | .comm x l p q c' s, t, z =>
      let r := syncMinT U e₀ c s (SyncTbl.ofCtx U (SyncCtx.sync P t.ctx p q)) z
      (.comm x l p q c' r.1, r.2)
  | .input x l h s, t, z =>
      let r := syncMinT U e₀ c s (SyncTbl.ofCtx U (SyncCtx.reset P t.ctx (.host h))) z
      (.input x l h r.1, r.2)
  | .output x h s, t, z =>
      let m := syncPick P (.host h) U t.ctx
      let r := syncMinT U e₀ c s (SyncTbl.ofCtx U (SyncCtx.reset P m.2 (.host h)))
        (z + m.1.length)
      (syncMsgs P z e₀ c (.host h) m.1 (.output x h r.1), r.2)
  | .relabel p x l .declassify y s, t, z =>
      let m := syncPick P p U t.ctx
      let r := syncMinT U e₀ c s (SyncTbl.ofCtx U (SyncCtx.reset P m.2 p)) (z + m.1.length)
      (syncMsgs P z e₀ c p m.1 (.relabel p x l .declassify y r.1), r.2)
  | .relabel p x l .endorse y s, t, z =>
      let r := syncMinT U e₀ c s (SyncTbl.ofCtx U (SyncCtx.reset P t.ctx p)) z
      (.relabel p x l .endorse y r.1, r.2)
  | .ite p x s₁ s₂ s, t, z =>
      let r₁ := syncMinT U e₀ c s₁ t z
      let r₂ := syncMinT U e₀ c s₂ t r₁.2.2
      let r := syncMinT U e₀ c s
        (SyncTbl.ofCtx U (SyncCtx.meet r₁.2.1.ctx r₂.2.1.ctx)) r₂.2.2
      (.ite p x r₁.1 r₂.1 r.1, r.2)

/-- On a table whose context agrees with `Δ` on `U`, when `U` contains the parties of `s`,
`syncMinT` gives the choreography and the counter of `syncMinN`, and a table whose context
agrees with that of `syncMinN`. -/
theorem syncMinT_spec {U : List (Party H K)} (e₀ : Expr LL) (c : Party H K → Party H K → C)
    (s : CStmt LL H K C) :
    ∀ (t : SyncTbl H K) (Δ : SyncCtx H K) (z : Var), (∀ p ∈ s.parties, p ∈ U) →
      SyncCtx.Eqv U t.ctx Δ →
        (syncMinT P U e₀ c s t z).1 = (syncMinN P U e₀ c s Δ z).1 ∧
          (syncMinT P U e₀ c s t z).2.2 = (syncMinN P U e₀ c s Δ z).2.2 ∧
          SyncCtx.Eqv U (syncMinT P U e₀ c s t z).2.1.ctx (syncMinN P U e₀ c s Δ z).2.1 := by
  induction s with
  | skip => intro t Δ z _ he; exact ⟨rfl, rfl, he⟩
  | letAt p x l e s ih =>
    intro t Δ z hU he
    obtain ⟨h₁, h₂, h₃⟩ := ih t Δ z (fun q hq => hU q (by simp [CStmt.parties, hq])) he
    simp only [syncMinT, syncMinN]
    exact ⟨by rw [h₁], h₂, h₃⟩
  | comm x l p q c' s ih =>
    intro t Δ z hU he
    have hp : p ∈ U := hU p (by simp [CStmt.parties])
    obtain ⟨h₁, h₂, h₃⟩ := ih _ (SyncCtx.sync P Δ p q) z
      (fun r hr => hU r (by simp [CStmt.parties, hr]))
      ((SyncTbl.eqv_ofCtx U _).trans (SyncCtx.sync_eqv P he q hp))
    simp only [syncMinT, syncMinN]
    exact ⟨by rw [h₁], h₂, h₃⟩
  | input x l h s ih =>
    intro t Δ z hU he
    obtain ⟨h₁, h₂, h₃⟩ := ih _ (SyncCtx.reset P Δ (.host h)) z
      (fun r hr => hU r (by simp [CStmt.parties, hr]))
      ((SyncTbl.eqv_ofCtx U _).trans (SyncCtx.reset_eqv P he _))
    simp only [syncMinT, syncMinN]
    exact ⟨by rw [h₁], h₂, h₃⟩
  | output x h s ih =>
    intro t Δ z hU he
    have hh : Party.host h ∈ U := hU _ (by simp [CStmt.parties])
    obtain ⟨m₁, m₂⟩ := syncPick_eqv P hh U (fun x hx => hx) he
    obtain ⟨h₁, h₂, h₃⟩ := ih _ (SyncCtx.reset P (syncPick P (.host h) U Δ).2 (.host h))
      (z + (syncPick P (.host h) U t.ctx).1.length)
      (fun r hr => hU r (by simp [CStmt.parties, hr]))
      ((SyncTbl.eqv_ofCtx U _).trans (SyncCtx.reset_eqv P m₂ _))
    simp only [syncMinT, syncMinN]
    rw [← m₁]
    exact ⟨by rw [h₁], h₂, h₃⟩
  | relabel p x l k y s ih =>
    intro t Δ z hU he
    have hp : p ∈ U := hU _ (by simp [CStmt.parties])
    cases k with
    | declassify =>
      obtain ⟨m₁, m₂⟩ := syncPick_eqv P hp U (fun x hx => hx) he
      obtain ⟨h₁, h₂, h₃⟩ := ih _ (SyncCtx.reset P (syncPick P p U Δ).2 p)
        (z + (syncPick P p U t.ctx).1.length)
        (fun r hr => hU r (by simp [CStmt.parties, hr]))
        ((SyncTbl.eqv_ofCtx U _).trans (SyncCtx.reset_eqv P m₂ _))
      simp only [syncMinT, syncMinN]
      rw [← m₁]
      exact ⟨by rw [h₁], h₂, h₃⟩
    | endorse =>
      obtain ⟨h₁, h₂, h₃⟩ := ih _ (SyncCtx.reset P Δ p) z
        (fun r hr => hU r (by simp [CStmt.parties, hr]))
        ((SyncTbl.eqv_ofCtx U _).trans (SyncCtx.reset_eqv P he _))
      simp only [syncMinT, syncMinN]
      exact ⟨by rw [h₁], h₂, h₃⟩
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro t Δ z hU he
    obtain ⟨a₁, a₂, a₃⟩ := ih₁ t Δ z (fun r hr => hU r (by simp [CStmt.parties, hr])) he
    obtain ⟨b₁, b₂, b₃⟩ := ih₂ t Δ (syncMinT P U e₀ c s₁ t z).2.2
      (fun r hr => hU r (by simp [CStmt.parties, hr])) he
    obtain ⟨c₁, c₂, c₃⟩ := ih _
      (SyncCtx.meet (syncMinN P U e₀ c s₁ Δ z).2.1
        (syncMinN P U e₀ c s₂ Δ (syncMinT P U e₀ c s₁ t z).2.2).2.1)
      (syncMinT P U e₀ c s₂ t (syncMinT P U e₀ c s₁ t z).2.2).2.2
      (fun r hr => hU r (by simp [CStmt.parties, hr]))
      ((SyncTbl.eqv_ofCtx U _).trans (SyncCtx.meet_eqv a₃ b₃))
    simp only [syncMinT, syncMinN]
    rw [← a₂, ← b₂]
    exact ⟨by rw [a₁, b₁, c₁], c₂, c₃⟩

/-- The minimal synchronization pass computed on tables (`syncMinT`) when `U` contains the
parties of `s`, and by `syncMin` otherwise. -/
def syncMinFast (U : List (Party H K)) (z : Var) (e₀ : Expr LL)
    (c : Party H K → Party H K → C) (s : CStmt LL H K C) : CStmt LL H K C :=
  if s.parties.all (· ∈ U) then (syncMinT P U e₀ c s (SyncTbl.ofCtx U SyncCtx.top) z).1
  else syncMin P U z e₀ c s

/-- The compiled code computes `syncMin` by `syncMinFast`. -/
@[csimp] theorem syncMin_eq_syncMinFast : @syncMin = @syncMinFast := by
  funext LL H K C _ _ P U z e₀ c s
  unfold syncMinFast
  split
  · rename_i h
    have hU : ∀ p ∈ s.parties, p ∈ U := by simpa using h
    exact (syncMinT_spec P e₀ c s _ SyncCtx.top z hU (SyncTbl.eqv_ofCtx U _)).1.symm
  · rfl

end CatCrypt.SecureSynthesis
