/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.NodeHash
public import CatCryptCore.Crypto.KeySchedule.Modular

/-!
# The TLS 1.3 key schedule as a key-derivation graph

The key schedule of TLS 1.3 at one resumption level as an instance `tlsInst` of the generic
key-schedule game, from the parameters `TLS.KeySchedule.Par` of `KeySchedule/Source.lean`, and
Theorems C.1 and 4.5 of Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok, Kohlweiss, IACR ePrint
2021/467 ("BDEFKK"), on the generated game.

The collision terms are at the hash schemes `thScheme`, `xtrScheme` and `xpdScheme` of
`KeySchedule/Source.lean`; their collision finders are the generic finders `hashAdv` and
`collAdv`, projected to the extract and to the expand inputs.

## Main definitions

* `tlsGraph`, `tlsF`, `tlsInst` — the graph, the derivation functions and the instance.
* `tlsXtrAdv`, `tlsXpdAdv` — a collision finder of the derivation functions as a finder of the
  extract and of the expand functions.
* `tlsT45Tail`, `tlsT45Bound` — the bound of `tls_ks_t45`.

## Main results

* `tls_ks_modular` — Theorem C.1 of BDEFKK at one level on the generated game.
* `tls_ks_t45` — the bound in the shape of Theorem 4.5 of BDEFKK on the generated game.

The pseudorandomness hop of the generated second chain, `tls_prf_hop_le`, is in `NodeOpen.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.Assumptions (HashScheme CR_Search_Adversary CR_Search_Advantage)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KH KSF Par Lab LabOK rfcLab bertieLab labOK_rfc
  labOK_bertie SrcReps thScheme xtrScheme xpdScheme)
open scoped ENNReal

variable {SH SQ SA W A Hs Sec : Type}

/-- The names of TLS 1.3 are finitely many. -/
instance : Fintype KSName :=
  Fintype.ofList
    [.ES, .EEM, .CET, .Bind, .Binder, .HS, .SHT, .CHT, .HSalt, .AS, .RM, .CAT, .SAT, .EAM,
      .PSK, .ZeroSalt, .ESalt, .KEM, .ZeroIKM]
    (by intro n; cases n <;> simp)

/-! ## The instance -/

/-- The kinds of the names of TLS 1.3 (BDEFKK Fig. 10, Def. 4.2). -/
def tlsKind : KSName → NodeKind KSName
  | .PSK => .base
  | .ZeroSalt | .ZeroIKM => .const
  | .KEM => .source
  | .ES => .xtr .ZeroSalt .PSK .ikm
  | .HS => .xtr .ESalt .KEM .src
  | .AS => .xtr .HSalt .ZeroIKM .salt
  | .Binder => .mac .Bind
  | .EEM | .CET | .Bind | .ESalt => .xpd .ES
  | .CHT | .SHT | .HSalt => .xpd .HS
  | .CAT | .SAT | .EAM | .RM => .xpd .AS

/-- **The graph of TLS 1.3** at a label table and a set of output names. -/
def tlsGraph (lab : Lab) (O : KSName → Bool) : KDGraph KSName String where
  kind := tlsKind
  lab := lab
  out := O
  zeroH n :=
    match n with
    | .PSK | .ZeroSalt | .ZeroIKM => true
    | _ => false

/-- The derivation function under a key of each name of TLS 1.3. The inputs used under a name
(`KDGraph.dom`) are those of the first five cases. -/
def tlsF (F : KSF W A Hs Sec) : KSName → Sec → DIn String W Hs → Sec
  | .PSK, k, .xtr => F.xes k
  | .HSalt, k, .xtr => F.xas k
  | .ESalt, k, .dh w => F.xhs k w
  | .Bind, k, .mac d => F.mac k d
  | _, k, .xpd l d => F.xpd k l d
  | _, k, _ => k

/-- A handle of the graph of TLS 1.3 as a handle of `TLS.KeySchedule.KH`. -/
def ofGH : GH KSName SH A → KH SH A
  | .const .ZeroSalt => .zsalt
  | .const .ZeroIKM => .zikm
  | .const _ => .nopsk
  | .base _ i => .psk i
  | .src _ s => .src s
  | .xtr n h₁ h₂ => .xtr n (ofGH h₁) (ofGH h₂)
  | .xpd n h a => .xpd n (ofGH h) a

/-- **The TLS 1.3 key schedule as an instance**, from the parameters of
`TLS.KeySchedule.Par`: the order of the proof is the PSK, the early secret, the binder key, the
handshake secret, the handshake salt and the master secret. -/
def tlsInst (π : Par SH SQ SA W A Hs Sec) : KDInst KSName String SH SQ SA W A Hs Sec where
  G := tlsGraph π.lab π.O
  u := π.u
  f := tlsF π.F
  th := π.F.th
  zero := π.F.zero
  a0 := π.F.a0
  chk n h a := π.chk n (ofGH h) a
  src _ := π.src
  srcs := [.KEM]
  order := [.PSK, .ES, .Bind, .HS, .HSalt, .AS]

/-- The first chain of TLS 1.3: the configurations of the three hops of `firstHops`. -/
abbrev tlsSeq1 (π : Par SH SQ SA W A Hs Sec) : ℕ → Cfg KSName :=
  seqOf (tlsInst π).G (firstHops (tlsInst π)) (cfgReal (tlsInst π))

/-- The second chain of TLS 1.3: the configurations of the ten hops of `secondHops`. -/
abbrev tlsSeq2 (π : Par SH SQ SA W A Hs Sec) : ℕ → Cfg KSName :=
  seqOf (tlsInst π).G (secondHops (tlsInst π)) (cfgResalt (tlsInst π))

/-- The generated second chain of TLS 1.3 has ten hops: the source, the nodes of the PSK, the
early secret and the binder key, the handshake secret and its node, the nodes of the handshake
salt and the master secret, and the two pattern steps. -/
example (π : Par SH SQ SA W A Hs Sec) : (secondHops (tlsInst π)).length = 10 := rfl

/-- The children of the early secret are its four expanded names. -/
example (lab : Lab) (O : KSName → Bool) :
    (tlsGraph lab O).chld .ES .ESalt = true ∧ (tlsGraph lab O).chld .ES .Bind = true ∧
      (tlsGraph lab O).chld .ES .HS = false ∧ (tlsGraph lab O).chld .PSK .ES = true := by
  simp [KDGraph.chld, KDGraph.keyParent, tlsGraph, tlsKind]

variable [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

/-! ## Theorem C.1 -/

/-- **Theorem C.1 of BDEFKK at one resumption level for TLS 1.3, on the generated game.** For
every adversary `B` of the key-schedule game, the advantage between the real game and the ideal
game with the simulator `ksSim` is at most `ksBound`: the modular games of the first chain at
`hopRed` of `B`, and at `advI i B` the modular games of the second chain at `hopRed`, the first
of which is the hop of the source. -/
theorem tls_ks_modular (π : Par SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (gks (tlsInst π) (cfgReal (tlsInst π))) (gksIdeal (tlsInst π)) B ≤
      ksBound (tlsInst π) B :=
  ks_modular_gen (tlsInst π) B

/-! ## The collision finders at the extract and expand functions -/

/-- An input of a derivation of TLS 1.3 as an input of the extract functions. -/
def tlsXtrIn (F : KSF W A Hs Sec) : KSName × Sec × DIn String W Hs → Sec ⊕ (Sec × W) ⊕ Sec
  | (.ES, k, .xtr) => .inl k
  | (.HS, k, .dh w) => .inr (.inl (k, w))
  | (.AS, k, .xtr) => .inr (.inr k)
  | _ => .inl F.zero

/-- An input of a derivation of TLS 1.3 as an input of the expand functions. -/
def tlsXpdIn (F : KSF W A Hs Sec) :
    KSName × Sec × DIn String W Hs → (Sec × String × Hs) ⊕ (Sec × Hs)
  | (_, k, .xpd l d) => .inl (k, l, d)
  | (_, k, .mac d) => .inr (k, d)
  | _ => .inr (F.zero, F.th F.a0)

/-- The union bound for two Boolean observations of one distribution. -/
private theorem tls_map_true_le_add {X : Type} (p : PMF X) (f g₁ g₂ : X → Bool)
    (h : ∀ x ∈ p.support, f x = true → g₁ x = true ∨ g₂ x = true) :
    (p.map f) true ≤ (p.map g₁) true + (p.map g₂) true := by
  simp only [PMF.map_apply]
  rw [← tsum_add]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · have hs : x ∈ p.support := (PMF.mem_support_iff p x).2 hx
    by_cases hf : f x = true
    · rcases h x hs hf with h1 | h1 <;> simp [hf, h1]
    · simp only [Bool.not_eq_true] at hf
      simp [hf]

/-- The collision search advantage of a finder that ignores the key and outputs a lifted
distribution, at a scheme with one key `k₀`: the probability of a collision under `k₀`. -/
private theorem cr_liftPMF_eq (h : HashScheme) [Subsingleton h.Key] (k₀ : h.Key)
    (ν : PMF (h.Input × h.Input)) :
    CR_Search_Advantage h (fun _ => liftPMF ν) =
      (ν.map fun x => decide (h.hash k₀ x.1 = h.hash k₀ x.2 ∧ x.1 ≠ x.2)) true := by
  unfold CR_Search_Advantage CatCrypt.Crypto.Assumptions.CR_Search_Game
  have e : ∀ k : h.Key, (fun x : h.Input × h.Input => match x with
      | (x₁, x₂) => (SPComp.pure (decide (h.hash k x₁ = h.hash k x₂ ∧ x₁ ≠ x₂)) : SPComp Bool)) =
      fun x => SPComp.pure (decide (h.hash k₀ x.1 = h.hash k₀ x.2 ∧ x.1 ≠ x.2)) := by
    intro k
    rw [Subsingleton.elim k k₀]
  simp only [SPComp.monad_bind_eq, e, liftPMF_bind_pure, sample_eq_liftPMF, liftPMF_bind_liftPMF,
    prTrue_liftPMF, PMF.bind_const]

/-- **A collision of a lifted finder split into two schemes**: when every collision in the
support of `ν` is mapped by `g₁` or by `g₂` to a collision, the collision search advantage of
the lifted finder is at most the sum of those of its images. -/
private theorem cr_liftPMF_le_add (h h₁ h₂ : HashScheme) [Subsingleton h.Key]
    [Subsingleton h₁.Key] [Subsingleton h₂.Key] (k₀ : h.Key) (k₁ : h₁.Key) (k₂ : h₂.Key)
    (ν : PMF (h.Input × h.Input)) (g₁ : h.Input × h.Input → h₁.Input × h₁.Input)
    (g₂ : h.Input × h.Input → h₂.Input × h₂.Input)
    (hc : ∀ x ∈ ν.support, h.hash k₀ x.1 = h.hash k₀ x.2 ∧ x.1 ≠ x.2 →
      (h₁.hash k₁ (g₁ x).1 = h₁.hash k₁ (g₁ x).2 ∧ (g₁ x).1 ≠ (g₁ x).2) ∨
        (h₂.hash k₂ (g₂ x).1 = h₂.hash k₂ (g₂ x).2 ∧ (g₂ x).1 ≠ (g₂ x).2)) :
    CR_Search_Advantage h (fun _ => liftPMF ν) ≤
      CR_Search_Advantage h₁ (fun _ => SPComp.bind (liftPMF ν) fun x => SPComp.pure (g₁ x)) +
        CR_Search_Advantage h₂ (fun _ => SPComp.bind (liftPMF ν) fun x => SPComp.pure (g₂ x)) := by
  simp only [liftPMF_bind_pure]
  rw [cr_liftPMF_eq h k₀, cr_liftPMF_eq h₁ k₁, cr_liftPMF_eq h₂ k₂, PMF.map_comp, PMF.map_comp]
  refine tls_map_true_le_add _ _ _ _ fun x hx hw => ?_
  simp only [decide_eq_true_eq, Function.comp_apply] at hw ⊢
  exact hc x hx hw

/-- **A collision of a lifted finder as a collision of one scheme**. -/
private theorem cr_liftPMF_le (h h₁ : HashScheme) [Subsingleton h.Key]
    [Subsingleton h₁.Key] (k₀ : h.Key) (k₁ : h₁.Key)
    (ν : PMF (h.Input × h.Input)) (g₁ : h.Input × h.Input → h₁.Input × h₁.Input)
    (hc : ∀ x ∈ ν.support, h.hash k₀ x.1 = h.hash k₀ x.2 ∧ x.1 ≠ x.2 →
      h₁.hash k₁ (g₁ x).1 = h₁.hash k₁ (g₁ x).2 ∧ (g₁ x).1 ≠ (g₁ x).2) :
    CR_Search_Advantage h (fun _ => liftPMF ν) ≤
      CR_Search_Advantage h₁ (fun _ => SPComp.bind (liftPMF ν) fun x => SPComp.pure (g₁ x)) := by
  simp only [liftPMF_bind_pure]
  rw [cr_liftPMF_eq h k₀, cr_liftPMF_eq h₁ k₁, PMF.map_comp]
  refine map_true_le_of_support _ _ _ fun x hx hw => ?_
  simp only [decide_eq_true_eq, Function.comp_apply] at hw ⊢
  exact hc x hx hw

omit [DecidableEq SH] [DecidableEq A] in
/-- The two inputs output by `findPair` have one name when they differ. -/
private theorem tls_findPair_name (π : Par SH SQ SA W A Hs Sec) (T : KSName → Bool)
    (d0 : CollIn (tlsInst π) T) (l : List (CollIn (tlsInst π) T))
    (hne : (findPair (tlsInst π) T d0 l).1 ≠ (findPair (tlsInst π) T d0 l).2) :
    (findPair (tlsInst π) T d0 l).1.1.1 = (findPair (tlsInst π) T d0 l).2.1.1 := by
  revert hne
  unfold findPair
  split
  · rename_i p hp
    intro _
    have := List.find?_some hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  · intro h
    exact absurd rfl h

variable [Fintype Sec] [Nonempty Sec]

omit [DecidableEq SH] [DecidableEq A] in
/-- **Two different inputs of one name of TLS 1.3 with one value** are a collision of the
extract functions or of the expand functions. -/
private theorem tls_pair_coll (π : Par SH SQ SA W A Hs Sec) (T : KSName → Bool)
    (a b : CollIn (tlsInst π) T) (hn : a.1.1 = b.1.1) (hne : a ≠ b)
    (hv : (tlsInst π).fC a.1.1 a.1.2.1 a.1.2.2 = (tlsInst π).fC b.1.1 b.1.2.1 b.1.2.2) :
    ((xtrScheme π.F).hash () (tlsXtrIn π.F a.1) = (xtrScheme π.F).hash () (tlsXtrIn π.F b.1) ∧
        tlsXtrIn π.F a.1 ≠ tlsXtrIn π.F b.1) ∨
      ((xpdScheme π.F).hash () (tlsXpdIn π.F a.1) = (xpdScheme π.F).hash () (tlsXpdIn π.F b.1) ∧
        tlsXpdIn π.F a.1 ≠ tlsXpdIn π.F b.1) := by
  revert hn hne hv
  obtain ⟨⟨n, k, x⟩, -, hx⟩ := a
  obtain ⟨⟨n', k', x'⟩, -, hx'⟩ := b
  intro hn hne hv
  simp only at hn hv ⊢
  subst hn
  have hne' : ¬(k = k' ∧ x = x') := fun h => hne (by obtain ⟨rfl, rfl⟩ := h; rfl)
  dsimp only at hx hx'
  cases n <;> cases x <;> cases x' <;>
    simp only [KDGraph.inK, tlsInst, tlsGraph, tlsKind, Bool.false_eq_true] at hx hx' <;>
    simp_all [KDInst.fC, tlsInst, tlsGraph, tlsKind, KDGraph.keyName, tlsF, tlsXtrIn, tlsXpdIn]

omit [DecidableEq SH] [DecidableEq W] [DecidableEq A] in
/-- **Two different inputs of one expanded name of TLS 1.3 with one value** are a collision of
the expand functions. -/
private theorem tls_pair_coll_xpd (π : Par SH SQ SA W A Hs Sec) (T : KSName → Bool)
    (a b : CollIn (tlsInst π) T) (hn : a.1.1 = b.1.1) (hxp : (tlsInst π).G.isXpd a.1.1 = true)
    (hne : a ≠ b)
    (hv : (tlsInst π).fC a.1.1 a.1.2.1 a.1.2.2 = (tlsInst π).fC b.1.1 b.1.2.1 b.1.2.2) :
    (xpdScheme π.F).hash () (tlsXpdIn π.F a.1) = (xpdScheme π.F).hash () (tlsXpdIn π.F b.1) ∧
      tlsXpdIn π.F a.1 ≠ tlsXpdIn π.F b.1 := by
  revert hn hne hv hxp
  obtain ⟨⟨n, k, x⟩, -, hx⟩ := a
  obtain ⟨⟨n', k', x'⟩, -, hx'⟩ := b
  intro hn hxp hne hv
  simp only at hn hv hxp ⊢
  subst hn
  have hne' : ¬(k = k' ∧ x = x') := fun h => hne (by obtain ⟨rfl, rfl⟩ := h; rfl)
  dsimp only at hx hx'
  cases n <;> cases x <;> cases x' <;>
    simp only [KDGraph.inK, KDGraph.isXpd, tlsInst, tlsGraph, tlsKind,
      Bool.false_eq_true] at hx hx' hxp <;>
    simp_all [KDInst.fC, tlsInst, tlsGraph, tlsKind, KDGraph.keyName, tlsF, tlsXpdIn]

/-- **A collision finder of the derivation functions as a finder of the extract functions.** -/
noncomputable def tlsXtrAdv (π : Par SH SQ SA W A Hs Sec) (T : KSName → Bool)
    (Adv : CR_Search_Adversary (collScheme (tlsInst π) T)) :
    CR_Search_Adversary (xtrScheme π.F) := fun k =>
  SPComp.bind (Adv k) fun p => SPComp.pure (tlsXtrIn π.F p.1.1, tlsXtrIn π.F p.2.1)

/-- **A collision finder of the derivation functions as a finder of the expand functions.** -/
noncomputable def tlsXpdAdv (π : Par SH SQ SA W A Hs Sec) (T : KSName → Bool)
    (Adv : CR_Search_Adversary (collScheme (tlsInst π) T)) :
    CR_Search_Adversary (xpdScheme π.F) := fun k =>
  SPComp.bind (Adv k) fun p => SPComp.pure (tlsXpdIn π.F p.1.1, tlsXpdIn π.F p.2.1)

/-- **A collision of the derivation functions of TLS 1.3 found by `collAdv` is a collision of
the extract or of the expand functions.** `findPair` outputs two inputs of one name; an input of
an extracted name is mapped by `tlsXtrIn`, an input of an expanded name by `tlsXpdIn`,
injectively and with the value of `KDInst.fC`. -/
theorem tls_collAdv_le (π : Par SH SQ SA W A Hs Sec) (g : Cfg KSName) (T : KSName → Bool)
    (d0 : CollIn (tlsInst π) T)
    (rv : (i : KSName) → (((tlsInst π).src i).game false).State → SH → Option W)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    CR_Search_Advantage (collScheme (tlsInst π) T) (collAdv (tlsInst π) g T d0 rv B) ≤
      CR_Search_Advantage (xtrScheme π.F) (tlsXtrAdv π T (collAdv (tlsInst π) g T d0 rv B)) +
        CR_Search_Advantage (xpdScheme π.F)
          (tlsXpdAdv π T (collAdv (tlsInst π) g T d0 rv B)) := by
  refine cr_liftPMF_le_add (collScheme (tlsInst π) T) (xtrScheme π.F) (xpdScheme π.F) () () ()
    _ (fun p => (tlsXtrIn π.F p.1.1, tlsXtrIn π.F p.2.1))
    (fun p => (tlsXpdIn π.F p.1.1, tlsXpdIn π.F p.2.1)) fun x hx hw => ?_
  rw [PMF.support_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact tls_pair_coll π T _ _ (tls_findPair_name π T d0 _ hw.2) hw.2 hw.1

/-- **A collision of the derivation functions of expanded names of TLS 1.3 is a collision of
the expand functions**, as `tls_collAdv_le` without the extract case. -/
theorem tls_collAdv_xpd_le (π : Par SH SQ SA W A Hs Sec) (g : Cfg KSName) (T : KSName → Bool)
    (hT : ∀ n, T n = true → (tlsInst π).G.isXpd n = true) (d0 : CollIn (tlsInst π) T)
    (rv : (i : KSName) → (((tlsInst π).src i).game false).State → SH → Option W)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    CR_Search_Advantage (collScheme (tlsInst π) T) (collAdv (tlsInst π) g T d0 rv B) ≤
      CR_Search_Advantage (xpdScheme π.F)
        (tlsXpdAdv π T (collAdv (tlsInst π) g T d0 rv B)) := by
  refine cr_liftPMF_le (collScheme (tlsInst π) T) (xpdScheme π.F) () ()
    _ (fun p => (tlsXpdIn π.F p.1.1, tlsXpdIn π.F p.2.1)) fun x hx hw => ?_
  rw [PMF.support_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact tls_pair_coll_xpd π T _ _ (tls_findPair_name π T d0 _ hw.2)
    (hT _ (findPair (tlsInst π) T d0 _).1.2.1) hw.2 hw.1

/-! ## Theorem 4.5 -/

/-- The names of the collision scheme of hop 1 of the first chain: the derived names. -/
abbrev tlsT1 (π : Par SH SQ SA W A Hs Sec) : KSName → Bool := (tlsInst π).G.derived

/-- The names of the collision scheme of hop 2 of the first chain: the expanded names. -/
abbrev tlsT2 (π : Par SH SQ SA W A Hs Sec) : KSName → Bool := (tlsInst π).G.isXpd

/-- The default input of the collision finder of hop 1: the early secret of the zero key. -/
def tlsD1 (π : Par SH SQ SA W A Hs Sec) : CollIn (tlsInst π) (tlsT1 π) :=
  ⟨(.ES, π.F.zero, .xtr), ⟨rfl, rfl⟩⟩

/-- The default input of the collision finder of hop 2: the binder of the zero key. -/
def tlsD2 (π : Par SH SQ SA W A Hs Sec) : CollIn (tlsInst π) (tlsT2 π) :=
  ⟨(.Binder, π.F.zero, .mac (π.F.th π.F.a0)), ⟨rfl, rfl⟩⟩

/-- **The terms of the second phase** at an adversary: the advantage of `srcRed` between the
real and the ideal game of the source (hop 0 of the generated second chain), the hop terms of
the node hops 1 to 7, the probability of a win at the early salt in place of hop 8, and the hop
term of the output names. -/
noncomputable def tlsT45Tail (π : Par SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    ℝ≥0∞ :=
  KeyedGame.advantage (π.src.game false) (π.src.game true)
      (srcRed (tlsInst π) (cfgResalt (tlsInst π)) .KEM (hopRed (tlsInst π) noN B)) +
    (hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 1 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 2 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 3 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 4 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 5 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 6 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 7 B +
      winPr (tlsInst π) (tlsSeq2 π 8) noN (hopRed (tlsInst π) noN B) +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 9 B)

variable [Fintype Hs] [Nonempty Hs]

/-- **The bound of Theorem 4.5 at one level on the generated game**: the collision search
advantages of the hash, the extract and the expand functions at the adversary, and the maximum
over `advI i` of the terms of the second phase. -/
noncomputable def tlsT45Bound (π : Par SH SQ SA W A Hs Sec) (rp : SrcReps π.src π.F.xhs)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    ℝ≥0∞ :=
  (CR_Search_Advantage (thScheme π.F)
        (hashAdv (tlsInst π) (cfgReal (tlsInst π)) (hopRed (tlsInst π) noN B)) +
      (CR_Search_Advantage (xtrScheme π.F)
          (tlsXtrAdv π (tlsT1 π)
            (collAdv (tlsInst π) (tlsSeq1 π 1) (tlsT1 π) (tlsD1 π) (fun _ => rp.rval) B)) +
        CR_Search_Advantage (xpdScheme π.F)
          (tlsXpdAdv π (tlsT1 π)
            (collAdv (tlsInst π) (tlsSeq1 π 1) (tlsT1 π) (tlsD1 π) (fun _ => rp.rval) B))) +
      CR_Search_Advantage (xpdScheme π.F)
        (tlsXpdAdv π (tlsT2 π)
          (collAdv (tlsInst π) (tlsSeq1 π 2) (tlsT2 π) (tlsD2 π) (fun _ => rp.rval) B))) +
    max (tlsT45Tail π (advI false B)) (tlsT45Tail π (advI true B))

omit [Fintype Sec] [Nonempty Sec] in
/-- **The hash step of TLS 1.3** (BDEFKK Lemma D.2), hop 0 of the first chain. -/
theorem tls_hash_le (π : Par SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    hopTerm (tlsInst π) (tlsSeq1 π) (namesOf (tlsInst π).G (firstHops (tlsInst π))) 0 B ≤
      CR_Search_Advantage (thScheme π.F)
        (hashAdv (tlsInst π) (cfgReal (tlsInst π)) (hopRed (tlsInst π) noN B)) :=
  hash_node_le (tlsInst π) (cfgReal (tlsInst π)) (hopRed (tlsInst π) noN B)

omit [Fintype Hs] [Nonempty Hs] in
/-- **The step to pattern `D` at the extracted names of TLS 1.3** (BDEFKK Lemma D.3 with
Lemma A.1), hop 1 of the first chain: `coll_node_le` at `S` the extracted names and `T` the
derived names, whose parents outside `T` are the PSK (pattern `D`), the two constants and the
source, followed by `tls_collAdv_le`. -/
theorem tls_xtr_le (π : Par SH SQ SA W A Hs Sec) (rp : SrcReps π.src π.F.xhs)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    hopTerm (tlsInst π) (tlsSeq1 π) (namesOf (tlsInst π).G (firstHops (tlsInst π))) 1 B ≤
      CR_Search_Advantage (xtrScheme π.F)
          (tlsXtrAdv π (tlsT1 π)
            (collAdv (tlsInst π) (tlsSeq1 π 1) (tlsT1 π) (tlsD1 π) (fun _ => rp.rval) B)) +
        CR_Search_Advantage (xpdScheme π.F)
          (tlsXpdAdv π (tlsT1 π)
            (collAdv (tlsInst π) (tlsSeq1 π 1) (tlsT1 π) (tlsD1 π) (fun _ => rp.rval) B)) := by
  refine (coll_node_le (tlsInst π) (tlsSeq1 π 1) (tlsInst π).G.isXtr (tlsT1 π) (tlsD1 π)
    (fun _ => rp.rval) ?_ ?_ ?_ ?_ rfl (fun _ => rfl) (fun _ => rfl) ?_ B).trans
    (tls_collAdv_le π _ _ _ _ B)
  all_goals try
    (intro n; cases n <;> first
      | exact (fun h => absurd h Bool.false_ne_true)
      | exact (fun _ => ⟨rfl, rfl, rfl⟩)
      | exact (fun _ => rfl))
  · intro n p _ hp
    cases n <;> simp only [KDGraph.prnt, tlsInst, tlsGraph, tlsKind] at hp <;>
      (first | subst hp | (rcases hp with rfl | rfl)) <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
  · intro n s i _ hk
    cases n <;>
      simp only [tlsInst, tlsGraph, tlsKind, reduceCtorEq, NodeKind.xtr.injEq, and_false] at hk
    obtain ⟨rfl, rfl, -⟩ := hk
    exact ⟨rp, rfl⟩

omit [Fintype Hs] [Nonempty Hs] in
/-- **The step to pattern `D` at the expanded names of TLS 1.3** (BDEFKK Lemma D.3), hop 2 of
the first chain: `coll_node_le` at `S = T` the expanded names, whose parents outside `T` are the
three extracted names at pattern `D`, followed by `tls_collAdv_xpd_le`. -/
theorem tls_xpd_le (π : Par SH SQ SA W A Hs Sec) (rp : SrcReps π.src π.F.xhs)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    hopTerm (tlsInst π) (tlsSeq1 π) (namesOf (tlsInst π).G (firstHops (tlsInst π))) 2 B ≤
      CR_Search_Advantage (xpdScheme π.F)
        (tlsXpdAdv π (tlsT2 π)
          (collAdv (tlsInst π) (tlsSeq1 π 2) (tlsT2 π) (tlsD2 π) (fun _ => rp.rval) B)) := by
  refine (coll_node_le (tlsInst π) (tlsSeq1 π 2) (tlsInst π).G.isXpd (tlsT2 π) (tlsD2 π)
    (fun _ => rp.rval) (fun _ h => h) ?_ ?_ ?_ rfl (fun _ => rfl) (fun _ => rfl) ?_ B).trans
    (tls_collAdv_xpd_le π _ _ (fun _ h => h) _ _ B)
  all_goals try
    (intro n; cases n <;> first
      | exact (fun h => absurd h Bool.false_ne_true)
      | exact (fun _ => ⟨rfl, rfl, rfl⟩)
      | exact (fun _ => rfl))
  · intro n p _ hp
    cases n <;> simp only [KDGraph.prnt, tlsInst, tlsGraph, tlsKind] at hp <;>
      (first | subst hp | (rcases hp with rfl | rfl)) <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
  · intro n s i hn hk
    cases n <;> simp [tlsInst, tlsGraph, tlsKind] at hk
    exact absurd hn Bool.false_ne_true

omit [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs] in
/-- **The second phase of TLS 1.3 is bounded by the terms of `tlsT45Tail`.** Of the ten terms
of `tailBound`, hop 0 is the term of the source by `src_node_eq`, hop 8 is at most the
probability of a win by `pi_node_le` at the early salt, and the other hops are the terms
themselves. -/
theorem tls_tail_le (π : Par SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    tailBound (tlsInst π) B ≤ tlsT45Tail π B := by
  unfold tailBound tlsT45Tail
  have h10 : (secondHops (tlsInst π)).length = 10 := rfl
  have e0 : hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 0 B =
      KeyedGame.advantage (π.src.game false) (π.src.game true)
        (srcRed (tlsInst π) (cfgResalt (tlsInst π)) .KEM (hopRed (tlsInst π) noN B)) :=
    src_node_eq (tlsInst π) (cfgResalt (tlsInst π)) .KEM rfl _
  have e8 : hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 8 B ≤
      winPr (tlsInst π) (tlsSeq2 π 8) noN (hopRed (tlsInst π) noN B) :=
    pi_node_le (tlsInst π) (tlsSeq2 π 8) (tlsInst π).saltB
      (fun n => by
        cases n <;> first | exact (fun h => absurd h Bool.false_ne_true) | exact (fun _ => rfl)) _
  rw [h10]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [e0]
  simp only [add_assoc]
  gcongr

/-- **Theorem 4.5 of BDEFKK at one resumption level for TLS 1.3, on the generated game.** For
every adversary `B` of the key-schedule game, the advantage between the real game and the ideal
game with the simulator `ksSim` is at most `tlsT45Bound`: the collision search advantages of the
hash, the extract and the expand functions at explicit collision finders, and at `advI i B` the
term of the source, the hop terms of the node hops and of the output names, and the probability
of a win at the early salt. The source has one dishonest representative per value (`rp`). -/
theorem tls_ks_t45 (π : Par SH SQ SA W A Hs Sec) (rp : SrcReps π.src π.F.xhs)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (gks (tlsInst π) (cfgReal (tlsInst π))) (gksIdeal (tlsInst π)) B ≤
      tlsT45Bound π rp B := by
  refine (tls_ks_modular π B).trans ?_
  unfold ksBound tlsT45Bound
  refine add_le_add ?_ (max_le_max (tls_tail_le π _) (tls_tail_le π _))
  have h3 : (firstHops (tlsInst π)).length = 3 := rfl
  rw [h3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact add_le_add (add_le_add (tls_hash_le π B) (tls_xtr_le π rp B)) (tls_xpd_le π rp B)

/-! ## The pseudorandomness hops -/

omit [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
  [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs] in
/-- **The pseudorandomness nodes of TLS 1.3 are well formed** at their steps of the generated
second chain, for a label table that meets `LabOK` (`labOK_rfc` for RFC 8446, `labOK_bertie` for
Bertie) and keying names that are not outputs: the six parents by cases, the configuration of
each step by evaluation of `seqOf`. -/
theorem tls_prf_valid (π : Par SH SQ SA W A Hs Sec) (hlab : LabOK π.lab)
    (hO : ∀ p ∈ (tlsInst π).order, π.O p = false) (i : ℕ) (p : KSName)
    (hi : (secondHops (tlsInst π))[i]? = some (.prf p)) :
    PrfNodeValid (tlsInst π) (tlsSeq2 π i) p := by
  have hlt : i < 10 := (List.getElem?_eq_some_iff.1 hi).1
  have hns : ∀ n s j, (tlsInst π).G.kind n = .xtr s j .src → s = .ESalt := by
    intro n s j h
    cases n <;>
      simp only [tlsInst, tlsGraph, tlsKind, reduceCtorEq, NodeKind.xtr.injEq, and_false] at h
    exact h.1.symm
  have hxu : ∀ q n m, (tlsInst π).G.chld q n = true → (tlsInst π).G.chld q m = true →
      (tlsInst π).G.isXtr n = true → (tlsInst π).G.isXtr m = true → n = m := by
    intro q n m hn hm hxn hxm
    cases n <;> simp [KDGraph.isXtr, tlsInst, tlsGraph, tlsKind] at hxn <;>
      cases m <;> simp [KDGraph.isXtr, tlsInst, tlsGraph, tlsKind] at hxm <;>
      simp only [KDGraph.chld, KDGraph.keyParent, tlsInst, tlsGraph, tlsKind, decide_eq_true_eq,
        reduceCtorEq, Option.some.injEq] at hn hm <;>
      first | rfl | (subst hn; cases hm)
  have hmu : ∀ q n m, (tlsInst π).G.kind n = .mac q → (tlsInst π).G.kind m = .mac q → n = m := by
    intro q n m hn hm
    change tlsKind n = _ at hn
    change tlsKind m = _ at hm
    have h1 : n = .Binder := by cases n <;> simp [tlsKind] at hn ⊢
    have h2 : m = .Binder := by cases m <;> simp [tlsKind] at hm ⊢
    rw [h1, h2]
  have hlabi : ∀ q n m, (tlsInst π).G.kind n = .xpd q → (tlsInst π).G.kind m = .xpd q →
      (tlsInst π).G.lab n = (tlsInst π).G.lab m → n = m := by
    intro q n m hn hm hl
    change tlsKind n = _ at hn
    change tlsKind m = _ at hm
    refine hlab.2 n m q ?_ ?_ hl
    · cases n <;> simp only [tlsKind, TLS.KeySchedule.xpdPrnt, reduceCtorEq, NodeKind.xpd.injEq,
        Option.some.injEq] at hn ⊢ <;> exact hn
    · cases m <;> simp only [tlsKind, TLS.KeySchedule.xpdPrnt, reduceCtorEq, NodeKind.xpd.injEq,
        Option.some.injEq] at hm ⊢ <;> exact hm
  have hL : secondHops (tlsInst π) = [.src .KEM, .prf .PSK, .prf .ES, .prf .Bind, .dprf .HS,
      .prf .HS, .prf .HSalt, .prf .AS, .pat (tlsInst π).saltB .D, .pat (tlsInst π).G.out .F] :=
    rfl
  rw [hL] at hi
  interval_cases i <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Hop.prf.injEq, reduceCtorEq] at hi <;>
    subst hi <;>
    exact
      { notOut := hO _ (by simp [tlsInst])
        notSalt := fun n s j h e => by rw [hns n s j h] at e; cases e
        parentI := rfl
        parentPat := Or.inr rfl
        parentE := rfl
        childI := fun n => by cases n <;> first
          | exact (fun h => absurd h Bool.false_ne_true)
          | exact (fun _ => rfl)
        acyc := rfl
        xtrUniq := hxu _
        macUniq := hmu _
        labInj := hlabi _
        hash := fun _ _ _ => rfl }

end CatCrypt.Crypto.KeySchedule
