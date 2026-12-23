/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.RO
public import CatCryptCore.Squirrel.State.HistTransfer
public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Crypto.Assumptions.GapDH

/-!
# Gap Diffie-Hellman over a random-oracle table

The gap Diffie-Hellman rule for protocols with cells. The exponent names `a[ia]` and `b[ib]` of
a spot occur only in the public keys `g^a = fexp(a[ia])`, `g^b = fexp(b[ib])`, in the
Diffie-Hellman values `h(T, b[ib])` of a term `T` free of the exponents, and in the value
`h(g^b, a[ia])`, for the Diffie-Hellman symbols `h` of the spot. These values are not output:
a type discipline on the terms (`GdhTy`) lets them occur only in comparisons and in the keys of
a table cell, whose values stay free of them. This is the shape of the keys of a random-oracle
table (`SqProtoS.withRO`).

Under this condition the hash queries of the adversary contain `g^(ab)` at a selected component
only with the gap Diffie-Hellman advantage of an explicit reduction (`SqProtoS.gdhRedS`). The
reduction receives `X = g^a`, `Y = g^b` and the decision oracle, draws the other names, and runs
the environment against the protocol with every value `T^b` kept as the symbol of `T`, and
`(g^b)^a` as the symbol of `X`. Equality of messages with symbols is decided by the decision
oracle: a symbol `s` stands for `cdh s Y`. The first adversary query whose selected component
the oracle accepts as `cdh X Y` is the output.

## Main results

* `GdhSpot`, `GdhEnc` — the exponent names, the exponentiation and the Diffie-Hellman symbols;
  the encoding of group elements as data and their decoding.
* `GdhMsg`, `GdhMsg.real`, `GdhMsg.seq`, `GdhMsg.seq_eq` — messages with symbols, the message a
  symbolic message stands for, and the equality test of symbolic messages.
* `GdhTy`, `GdhTy.sem`, `STm.gdhTy` — the type discipline and the type of a term.
* `STm.gdhEval`, `STm.gdhEval_real` — symbolic evaluation, which computes the value of a typed
  term.
* `SqProtoS.GdhSep` — the position condition of the spot.
* `SqProtoS.cdhFml` — no adversary hash query before the switch `sw`, executed or not, has
  `g^(ab)` at the selected component.
* `SqProtoS.gdhRedS` — the reduction, a gap Diffie-Hellman adversary.
* `gdh_ruleS` — `SqHoldsHS P (P.cdhFml d adv sel sw)` with the bound
  `GapDH_Advantage G (P.gdhRedS d M adv sel Z)`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.Assumptions (GapDHDef GapDH_Adversary GapDH_Advantage GapDH_Game ddhOracle)
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-! ## The spot -/

/-- A gap Diffie-Hellman spot: the exponent names `a[ia]`, `b[ib]` of distinct symbols, the
exponentiation `fexp` of the generator, the Diffie-Hellman symbols `hexp`, read as `h(T, x) = T^x`
with the exponent as key, and the symbol `hdh` among them at which `g^(ab)` is read. -/
structure GdhSpot (N : NameSig) (F : FunSig N) where
  /-- Symbol of the first exponent. -/
  a : N.Sym
  /-- Symbol of the second exponent. -/
  b : N.Sym
  /-- Index of the first exponent. -/
  ia : N.Idx a
  /-- Index of the second exponent. -/
  ib : N.Idx b
  /-- The two symbols are distinct. -/
  ne : a ≠ b
  /-- Exponentiation of the generator. -/
  fexp : F.Fn
  /-- The Diffie-Hellman symbols. -/
  hexp : F.Hs → Bool
  /-- The symbol of `g^(ab)`. -/
  hdh : F.Hs
  /-- `hdh` is a Diffie-Hellman symbol. -/
  hexp_hdh : hexp hdh = true

namespace GdhSpot

variable (d : GdhSpot N F)

/-- Whether `s[i]` is one of the two exponent names. -/
def own (s : N.Sym) (i : N.Idx s) : Bool :=
  decide ((⟨s, i⟩ : (s : N.Sym) × N.Idx s) = ⟨d.a, d.ia⟩) ||
    decide ((⟨s, i⟩ : (s : N.Sym) × N.Idx s) = ⟨d.b, d.ib⟩)

/-- The value `g^(ab) = hdh(fexp(b[ib]), a[ia])` at the valuation `ν`. -/
noncomputable def dhVal (ν : NameVal N) : SqMsg F :=
  F.hash d.hdh (F.fn d.fexp (.name d.b (ν d.b d.ib))) (.name d.a (ν d.a d.ia))

end GdhSpot

/-- Group elements of type `W` as messages: the datum `enc w` of an element, and the element
`dec m` a message stands for. -/
structure GdhEnc (F : FunSig N) (W : Type) where
  /-- Encoding of a group element as a datum. -/
  enc : W → F.D
  /-- Decoding of a message as a group element. -/
  dec : SqMsg F → W

/-! ## Messages with symbols -/

/-- Messages whose data are data of `F` or symbols `s : W`; the symbol `s` stands for the
Diffie-Hellman value `cdh s Y`. -/
abbrev GdhMsg (F : FunSig N) (W : Type) := Msg N (F.D ⊕ W)

namespace GdhMsg

variable {W : Type}

/-- A message as a message without symbols. -/
def lift : SqMsg F → GdhMsg F W
  | .name s v => .name s v
  | .dat c => .dat (.inl c)
  | .bool b => .bool b
  | .pair x y => .pair (lift x) (lift y)
  | .empty => .empty

/-- The message with every symbol replaced by the empty message. -/
def cast : GdhMsg F W → SqMsg F
  | .name s v => .name s v
  | .dat (.inl c) => .dat c
  | .dat (.inr _) => .empty
  | .bool b => .bool b
  | .pair x y => .pair (cast x) (cast y)
  | .empty => .empty

/-- The message a symbolic message stands for: the symbol `s` is the datum `v s`. -/
def real (v : W → F.D) : GdhMsg F W → SqMsg F
  | .name s x => .name s x
  | .dat (.inl c) => .dat c
  | .dat (.inr s) => .dat (v s)
  | .bool b => .bool b
  | .pair x y => .pair (real v x) (real v y)
  | .empty => .empty

/-- Whether a symbolic message has no symbol. -/
def clean : GdhMsg F W → Bool
  | .name _ _ => true
  | .dat (.inl _) => true
  | .dat (.inr _) => false
  | .bool _ => true
  | .pair x y => clean x && clean y
  | .empty => true

/-- A lifted message stands for itself. -/
@[simp] theorem real_lift (v : W → F.D) (m : SqMsg F) : real v (lift m) = m := by
  induction m <;> simp_all [lift, real]

/-- Casting a lifted message gives the message. -/
@[simp] theorem cast_lift (m : SqMsg F) : cast (lift (W := W) m) = m := by
  induction m <;> simp_all [lift, cast]

/-- A lifted message has no symbol. -/
@[simp] theorem clean_lift (m : SqMsg F) : clean (lift (W := W) m) = true := by
  induction m <;> simp_all [lift, clean]

/-- A message without symbols stands for itself. -/
theorem real_of_clean (v : W → F.D) {m : GdhMsg F W} (h : clean m = true) :
    real v m = cast m := by
  induction m with
  | dat c => cases c <;> simp_all [real, cast, clean]
  | pair x y ihx ihy =>
    simp only [clean, Bool.and_eq_true] at h
    simp [real, cast, ihx h.1, ihy h.2]
  | _ => rfl

/-- The message of a first projection is the first projection of the message. -/
@[simp] theorem real_fst (v : W → F.D) (m : GdhMsg F W) : real v m.fst = (real v m).fst := by
  cases m with
  | dat c => cases c <;> rfl
  | _ => rfl

/-- The message of a second projection is the second projection of the message. -/
@[simp] theorem real_snd (v : W → F.D) (m : GdhMsg F W) : real v m.snd = (real v m).snd := by
  cases m with
  | dat c => cases c <;> rfl
  | _ => rfl

/-- A symbolic message and the message it stands for have the same truth value. -/
@[simp] theorem isTrue_real (v : W → F.D) (m : GdhMsg F W) : (real v m).isTrue = m.isTrue := by
  cases m with
  | dat c => cases c <;> rfl
  | _ => rfl

/-- The first projection of a message without symbol has no symbol. -/
theorem clean_fst {m : GdhMsg F W} (h : clean m = true) : clean m.fst = true := by
  cases m <;> simp_all [clean, Msg.fst]

/-- The second projection of a message without symbol has no symbol. -/
theorem clean_snd {m : GdhMsg F W} (h : clean m = true) : clean m.snd = true := by
  cases m <;> simp_all [clean, Msg.snd]

open Classical in
/-- Equality of symbolic messages, with the test `eqA` of two symbols and the test `eqD` of a
symbol and a datum. -/
noncomputable def seq (eqA : W → W → Bool) (eqD : W → F.D → Bool) :
    GdhMsg F W → GdhMsg F W → Bool
  | .name s x, m' => match m' with
    | .name s' x' => decide ((Msg.name s x : SqMsg F) = .name s' x')
    | _ => false
  | .dat (.inl c), m' => match m' with
    | .dat (.inl c') => decide (c = c')
    | .dat (.inr s') => eqD s' c
    | _ => false
  | .dat (.inr s), m' => match m' with
    | .dat (.inl c') => eqD s c'
    | .dat (.inr s') => eqA s s'
    | _ => false
  | .bool b, m' => match m' with
    | .bool b' => decide (b = b')
    | _ => false
  | .pair x y, m' => match m' with
    | .pair x' y' => seq eqA eqD x x' && seq eqA eqD y y'
    | _ => false
  | .empty, m' => match m' with
    | .empty => true
    | _ => false

open Classical in
/-- **The equality test.** When the tests of symbols decide the equality of the data the
symbols stand for, `seq` decides the equality of the messages symbolic messages stand for. -/
theorem seq_eq (v : W → F.D) (eqA : W → W → Bool) (eqD : W → F.D → Bool)
    (hA : ∀ s s', eqA s s' = decide (v s = v s')) (hD : ∀ s c, eqD s c = decide (v s = c)) :
    ∀ m m' : GdhMsg F W, seq eqA eqD m m' = decide (real v m = real v m') := by
  intro m
  induction m with
  | name s x => intro m'; cases m' with
    | dat c => cases c <;> simp [seq, real]
    | _ => simp [seq, real]
  | dat c =>
    intro m'
    cases c <;> cases m' with
    | dat c' => cases c' <;> simp [seq, real, hA, hD, eq_comm]
    | _ => simp [seq, real]
  | bool b => intro m'; cases m' with
    | dat c => cases c <;> simp [seq, real]
    | _ => simp [seq, real]
  | pair x y ihx ihy => intro m'; cases m' with
    | dat c => cases c <;> simp [seq, real]
    | pair x' y' => simp [seq, real, ihx, ihy]
    | _ => simp [seq, real]
  | empty => intro m'; cases m' with
    | dat c => cases c <;> simp [seq, real]
    | _ => simp [seq, real]

/-- Whether a symbolic message has the shape of a table whose values have no symbol: no symbol,
or a flag and a key-value entry without symbol in the flag and the value, before a table. -/
def entOk (e : GdhMsg F W) : Bool :=
  clean e || match e with
    | .pair _ v => clean v
    | _ => false

/-- Whether a symbolic message is a table whose flags and values have no symbol. -/
def tblOk : GdhMsg F W → Bool
  | .pair b (.pair e r) => clean (.pair b (.pair e r)) || (clean b && entOk e && tblOk r)
  | .pair b y => clean (.pair b y)
  | .name _ _ => true
  | .dat c => clean (.dat c)
  | .bool _ => true
  | .empty => true

/-- A message without symbol is a table in the sense of `tblOk`. -/
theorem tblOk_of_clean {m : GdhMsg F W} (h : clean m = true) : tblOk m = true := by
  rcases m with _ | _ | _ | ⟨b, y⟩ | _
  all_goals first
    | simp_all [tblOk]
    | (rcases y with _ | _ | _ | ⟨e, r⟩ | _ <;> simp_all [tblOk])

end GdhMsg

/-! ## The type discipline -/

/-- Types of symbolic messages: no symbol, anything, a table whose flags and values have no
symbol, and pairs. -/
inductive GdhTy
  /-- No symbol. -/
  | clean
  /-- Any message. -/
  | any
  /-- A table whose flags and values have no symbol. -/
  | tbl
  /-- A pair, or a message without symbol. -/
  | pr (τ σ : GdhTy)
  deriving DecidableEq

namespace GdhTy

variable {W : Type}

/-- The messages of a type. -/
def sem : GdhTy → GdhMsg F W → Prop
  | .clean, m => GdhMsg.clean m = true
  | .any, _ => True
  | .tbl, m => GdhMsg.tblOk m = true
  | .pr τ σ, m => GdhMsg.clean m = true ∨ ∃ x y, m = .pair x y ∧ τ.sem x ∧ σ.sem y

/-- Subtyping, sound for `sem`. -/
def le : GdhTy → GdhTy → Bool
  | .clean, _ => true
  | .any, σ => match σ with
    | .any => true
    | _ => false
  | .tbl, σ => match σ with
    | .tbl => true
    | .any => true
    | _ => false
  | .pr τ σ, ρ => match ρ with
    | .any => true
    | .pr τ' σ' => τ.le τ' && σ.le σ'
    | .tbl => τ.le .clean && σ.le (.pr (.pr .any .clean) .tbl)
    | .clean => false

/-- A common supertype of two types. -/
def join (τ σ : GdhTy) : GdhTy :=
  if τ.le σ then σ else if σ.le τ then τ else .any

/-- The type of a pair: `clean` for two clean components. -/
def mkPr (τ σ : GdhTy) : GdhTy :=
  if τ = .clean ∧ σ = .clean then .clean else .pr τ σ

/-- The type of a first projection. -/
def fstTy : GdhTy → GdhTy
  | .clean => .clean
  | .any => .any
  | .tbl => .clean
  | .pr τ _ => τ

/-- The type of a second projection. -/
def sndTy : GdhTy → GdhTy
  | .clean => .clean
  | .any => .any
  | .tbl => .pr (.pr .any .clean) .tbl
  | .pr _ σ => σ

/-- Every type contains the messages without symbol. -/
theorem sem_of_clean (τ : GdhTy) {m : GdhMsg F W} (h : GdhMsg.clean m = true) : τ.sem m := by
  cases τ with
  | clean => exact h
  | any => trivial
  | tbl => exact GdhMsg.tblOk_of_clean h
  | pr τ σ => exact Or.inl h

/-- Subtyping is sound: a subtype has fewer messages. -/
theorem sem_le : ∀ (τ σ : GdhTy), τ.le σ = true → ∀ m : GdhMsg F W, τ.sem m → σ.sem m := by
  intro τ
  induction τ with
  | clean => intro σ _ m h; exact sem_of_clean σ h
  | any => intro σ h m _; cases σ <;> simp_all [le, sem]
  | tbl => intro σ h m hm; cases σ <;> simp_all [le, sem]
  | pr τ σ ihτ ihσ =>
    intro ρ h m hm
    cases ρ with
    | clean => simp [le] at h
    | any => trivial
    | pr τ' σ' =>
      simp only [le, Bool.and_eq_true] at h
      rcases hm with hm | ⟨x, y, rfl, hx, hy⟩
      · exact Or.inl hm
      · exact Or.inr ⟨x, y, rfl, ihτ τ' h.1 x hx, ihσ σ' h.2 y hy⟩
    | tbl =>
      simp only [le, Bool.and_eq_true] at h
      rcases hm with hm | ⟨x, y, rfl, hx, hy⟩
      · exact GdhMsg.tblOk_of_clean hm
      · have hx' : GdhMsg.clean x = true := ihτ .clean h.1 x hx
        rcases ihσ _ h.2 y hy with hy' | ⟨e, r, rfl, he, hr⟩
        · exact GdhMsg.tblOk_of_clean (by simp [GdhMsg.clean, hx', hy'])
        · have he' : GdhMsg.entOk e = true := by
            rcases he with he | ⟨k, v, rfl, _, hv⟩
            · simp [GdhMsg.entOk, he]
            · simp only [GdhMsg.entOk, Bool.or_eq_true]
              exact Or.inr hv
          simp only [sem] at hr
          simp [sem, GdhMsg.tblOk, hx', he', hr]

/-- The join contains the messages of its first type. -/
theorem sem_join_left (τ σ : GdhTy) {m : GdhMsg F W} (h : τ.sem m) : (join τ σ).sem m := by
  unfold join
  split_ifs with h1 h2
  · exact sem_le τ σ h1 m h
  · exact h
  · trivial

/-- The join contains the messages of its second type. -/
theorem sem_join_right (τ σ : GdhTy) {m : GdhMsg F W} (h : σ.sem m) : (join τ σ).sem m := by
  unfold join
  split_ifs with h1 h2
  · exact h
  · exact sem_le σ τ h2 m h
  · trivial

/-- A pair of messages of two types has the type of the pair. -/
theorem sem_mkPr (τ σ : GdhTy) {x y : GdhMsg F W} (hx : τ.sem x) (hy : σ.sem y) :
    (mkPr τ σ).sem (.pair x y) := by
  unfold mkPr
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp_all [sem, GdhMsg.clean]
  · exact Or.inr ⟨x, y, rfl, hx, hy⟩

/-- The first projection of a message of a type has the first-projection type. -/
theorem sem_fstTy (τ : GdhTy) {m : GdhMsg F W} (h : τ.sem m) : τ.fstTy.sem m.fst := by
  cases τ with
  | clean => exact GdhMsg.clean_fst h
  | any => trivial
  | tbl =>
    simp only [sem, fstTy] at h ⊢
    rcases m with _ | _ | _ | ⟨b, y⟩ | _
    · rfl
    · rfl
    · rfl
    · rcases y with _ | _ | _ | ⟨e, r⟩ | _ <;> simp_all [GdhMsg.tblOk, GdhMsg.clean, Msg.fst]
      grind
    · rfl
  | pr τ σ =>
    rcases h with h | ⟨x, y, rfl, hx, _⟩
    · exact sem_of_clean _ (GdhMsg.clean_fst h)
    · exact hx

/-- The second projection of a message of a type has the second-projection type. -/
theorem sem_sndTy (τ : GdhTy) {m : GdhMsg F W} (h : τ.sem m) : τ.sndTy.sem m.snd := by
  cases τ with
  | clean => exact GdhMsg.clean_snd h
  | any => trivial
  | tbl =>
    simp only [sem, sndTy] at h ⊢
    rcases m with _ | _ | _ | ⟨b, y⟩ | _
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases y with _ | _ | _ | ⟨e, r⟩ | _
      · simp_all [GdhMsg.tblOk, GdhMsg.clean, Msg.snd]
      · simp_all [GdhMsg.tblOk, GdhMsg.clean, Msg.snd]
      · simp_all [GdhMsg.tblOk, GdhMsg.clean, Msg.snd]
      · simp only [GdhMsg.tblOk, GdhMsg.clean, Bool.or_eq_true, Bool.and_eq_true] at h
        simp only [Msg.snd]
        rcases h with ⟨_, he, hr⟩ | ⟨⟨_, he⟩, hr⟩
        · exact Or.inl (by simp [GdhMsg.clean, he, hr])
        · refine Or.inr ⟨e, r, rfl, ?_, hr⟩
          rcases e with _ | _ | _ | ⟨k, v⟩ | _ <;> simp_all [GdhMsg.entOk, GdhMsg.clean]
      · simp_all [GdhMsg.tblOk, GdhMsg.clean, Msg.snd]
    · exact Or.inl rfl
  | pr τ σ =>
    rcases h with h | ⟨x, y, rfl, _, hy⟩
    · exact sem_of_clean _ (GdhMsg.clean_snd h)
    · exact hy

end GdhTy

/-! ## Typing and symbolic evaluation of terms -/

namespace STm

variable {V W : Type} [DecidableEq F.Fn]

/-- Whether a term is `fexp(b[ib])`, the public key of the second exponent. -/
def isExpB (d : GdhSpot N F) : STm N F V → Bool
  | fn f t => decide (f = d.fexp) && t.isName d.b d.ib
  | _ => false

/-- A term passing `isExpB` is `fexp(b[ib])`. -/
theorem eq_of_isExpB {d : GdhSpot N F} {t : STm N F V} (h : t.isExpB d = true) :
    t = fn d.fexp (name d.b d.ib) := by
  cases t <;> simp only [isExpB, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_name_of_isName h]

/-- **The type of a term** in the context `Γ` of the variables, `none` when the term violates
the discipline: an exponent name occurs only in `fexp(a[ia])`, `fexp(b[ib])`, as the key of a
Diffie-Hellman value `h(T, b[ib])` of a clean term `T`, or in `h(fexp(b[ib]), a[ia])`; these
values have type `any`; function and other hash symbols apply to clean terms. -/
def gdhTy (d : GdhSpot N F) (Γ : V → GdhTy) : STm N F V → Option GdhTy
  | name s i => if d.own s i then none else some .clean
  | cst _ => some .clean
  | bool _ => some .clean
  | fn f t =>
    if f = d.fexp ∧ (t.isName d.a d.ia = true ∨ t.isName d.b d.ib = true) then some .clean
    else (t.gdhTy d Γ).bind fun τ => if τ = .clean then some .clean else none
  | hash h t k =>
    if d.hexp h = true ∧ k.isName d.b d.ib = true then
      (t.gdhTy d Γ).bind fun τ => if τ = .clean then some .any else none
    else if d.hexp h = true ∧ k.isName d.a d.ia = true ∧ t.isExpB d = true then some .any
    else (t.gdhTy d Γ).bind fun τ => (k.gdhTy d Γ).bind fun σ =>
      if τ = .clean ∧ σ = .clean then some .clean else none
  | pair t u => (t.gdhTy d Γ).bind fun τ => (u.gdhTy d Γ).map fun σ => GdhTy.mkPr τ σ
  | fst t => (t.gdhTy d Γ).map GdhTy.fstTy
  | snd t => (t.gdhTy d Γ).map GdhTy.sndTy
  | ite c t e => (c.gdhTy d Γ).bind fun _ => (t.gdhTy d Γ).bind fun τ =>
      (e.gdhTy d Γ).map fun σ => GdhTy.join τ σ
  | eq t u => (t.gdhTy d Γ).bind fun _ => (u.gdhTy d Γ).map fun _ => .clean
  | input => some .clean
  | var x => some (Γ x)

/-- **Symbolic evaluation** at the valuation `ν`, the input `inp` and the symbolic values `ρ` of
the variables, with the public keys `X`, `Y` and the equality test `eqM`: `fexp(a[ia])` is
`enc X`, `fexp(b[ib])` is `enc Y`, a Diffie-Hellman value `h(T, b[ib])` is the symbol of
`dec T`, and `h(fexp(b[ib]), a[ia])` is the symbol of `X`. -/
noncomputable def gdhEval (d : GdhSpot N F) (M : GdhEnc F W)
    (eqM : GdhMsg F W → GdhMsg F W → Bool) (X Y : W) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → GdhMsg F W) : STm N F V → GdhMsg F W
  | name s i => .name s (ν s i)
  | cst c => .dat (.inl c)
  | bool b => .bool b
  | fn f t =>
    if f = d.fexp ∧ t.isName d.a d.ia = true then .dat (.inl (M.enc X))
    else if f = d.fexp ∧ t.isName d.b d.ib = true then .dat (.inl (M.enc Y))
    else GdhMsg.lift (F.fn f (GdhMsg.cast (t.gdhEval d M eqM X Y ν inp ρ)))
  | hash h t k =>
    if d.hexp h = true ∧ k.isName d.b d.ib = true then
      .dat (.inr (M.dec (GdhMsg.cast (t.gdhEval d M eqM X Y ν inp ρ))))
    else if d.hexp h = true ∧ k.isName d.a d.ia = true ∧ t.isExpB d = true then .dat (.inr X)
    else GdhMsg.lift (F.hash h (GdhMsg.cast (t.gdhEval d M eqM X Y ν inp ρ))
      (GdhMsg.cast (k.gdhEval d M eqM X Y ν inp ρ)))
  | pair t u => .pair (t.gdhEval d M eqM X Y ν inp ρ) (u.gdhEval d M eqM X Y ν inp ρ)
  | fst t => (t.gdhEval d M eqM X Y ν inp ρ).fst
  | snd t => (t.gdhEval d M eqM X Y ν inp ρ).snd
  | ite c t e => if (c.gdhEval d M eqM X Y ν inp ρ).isTrue then t.gdhEval d M eqM X Y ν inp ρ
      else e.gdhEval d M eqM X Y ν inp ρ
  | eq t u => .bool (eqM (t.gdhEval d M eqM X Y ν inp ρ) (u.gdhEval d M eqM X Y ν inp ρ))
  | input => GdhMsg.lift inp
  | var x => ρ x

open Classical in
/-- **Symbolic evaluation computes the value.** Let `ν'` agree with `ν` off the exponent names,
let `X`, `Y` be encoded by the public keys at `ν`, let every Diffie-Hellman value `h(m, b)` at
`ν` be the datum `v (dec m)` and `h(g^b, a)` be `v X`, and let `eqM` decide the equality of the
messages that symbolic messages stand for through `v`. Then a typed term evaluates
symbolically at `ν'`, with symbolic variables of their types, to a message of its type that
stands for its value at `ν`. -/
theorem gdhEval_real (d : GdhSpot N F) (M : GdhEnc F W) (eqM : GdhMsg F W → GdhMsg F W → Bool)
    (X Y : W) (v : W → F.D) (ν ν' : NameVal N) (inp : SqMsg F) (Γ : V → GdhTy)
    (ρ : V → GdhMsg F W)
    (hν : ∀ s i, d.own s i = false → ν' s i = ν s i)
    (hX : F.fn d.fexp (.name d.a (ν d.a d.ia)) = .dat (M.enc X))
    (hY : F.fn d.fexp (.name d.b (ν d.b d.ib)) = .dat (M.enc Y))
    (hB : ∀ h, d.hexp h = true → ∀ m, F.hash h m (.name d.b (ν d.b d.ib)) = .dat (v (M.dec m)))
    (hA : ∀ h, d.hexp h = true →
      F.hash h (F.fn d.fexp (.name d.b (ν d.b d.ib))) (.name d.a (ν d.a d.ia)) = .dat (v X))
    (heq : ∀ m m', eqM m m' = decide (GdhMsg.real v m = GdhMsg.real v m'))
    (hρ : ∀ x, (Γ x).sem (ρ x)) :
    ∀ (t : STm N F V) (τ : GdhTy), t.gdhTy d Γ = some τ →
      GdhMsg.real v (t.gdhEval d M eqM X Y ν' inp ρ) =
          t.eval ν inp (fun x => GdhMsg.real v (ρ x)) ∧
        τ.sem (t.gdhEval d M eqM X Y ν' inp ρ) := by
  intro t
  induction t with
  | name s i =>
    intro τ h
    simp only [gdhTy] at h
    split_ifs at h with ho
    cases h
    simp only [Bool.not_eq_true] at ho
    exact ⟨by simp [gdhEval, eval, GdhMsg.real, hν s i ho], rfl⟩
  | cst c => intro τ h; cases h; exact ⟨rfl, rfl⟩
  | bool b => intro τ h; cases h; exact ⟨rfl, rfl⟩
  | input => intro τ h; cases h; exact ⟨by simp [gdhEval, eval], by simp [gdhEval, GdhTy.sem]⟩
  | var x => intro τ h; cases h; exact ⟨rfl, hρ x⟩
  | fn f t ih =>
    intro τ h
    simp only [gdhTy] at h
    by_cases h1 : f = d.fexp ∧ (t.isName d.a d.ia = true ∨ t.isName d.b d.ib = true)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h
      cases h
      obtain ⟨rfl, ha | hb⟩ := h1
      · obtain rfl := eq_name_of_isName ha
        exact ⟨by simp [gdhEval, eval, isName, GdhMsg.real, hX],
          by simp [gdhEval, isName, GdhTy.sem, GdhMsg.clean]⟩
      · obtain rfl := eq_name_of_isName hb
        have hne : ¬ ((⟨d.b, d.ib⟩ : (s : N.Sym) × N.Idx s) = ⟨d.a, d.ia⟩) :=
          fun e => d.ne (congrArg Sigma.fst e).symm
        exact ⟨by simp [gdhEval, eval, isName, GdhMsg.real, hY, hne],
          by simp [gdhEval, isName, hne, GdhTy.sem, GdhMsg.clean]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨τ₁, h₁, h₂⟩ := h
      split_ifs at h₂ with hc
      cases h₂
      subst hc
      obtain ⟨e₁, s₁⟩ := ih .clean h₁
      have hn1 : ¬ (f = d.fexp ∧ t.isName d.a d.ia = true) := fun h => h1 ⟨h.1, Or.inl h.2⟩
      have hn2 : ¬ (f = d.fexp ∧ t.isName d.b d.ib = true) := fun h => h1 ⟨h.1, Or.inr h.2⟩
      refine ⟨?_, ?_⟩
      · simp only [gdhEval, ite_eq_right_of_eq_false _ _ (eq_false hn1),
          ite_eq_right_of_eq_false _ _ (eq_false hn2), GdhMsg.real_lift, eval]
        rw [← GdhMsg.real_of_clean v s₁, e₁]
      · simp only [gdhEval, ite_eq_right_of_eq_false _ _ (eq_false hn1),
          ite_eq_right_of_eq_false _ _ (eq_false hn2)]
        exact GdhMsg.clean_lift _
  | hash h t k iht ihk =>
    intro τ hτ
    simp only [gdhTy] at hτ
    by_cases h1 : d.hexp h = true ∧ k.isName d.b d.ib = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hτ
      simp only [Option.bind_eq_some_iff] at hτ
      obtain ⟨τ₁, h₁, h₂⟩ := hτ
      split_ifs at h₂ with hc
      cases h₂
      subst hc
      obtain ⟨e₁, s₁⟩ := iht .clean h₁
      obtain rfl := eq_name_of_isName h1.2
      refine ⟨?_, trivial⟩
      simp only [gdhEval, ite_eq_left_of_eq_true _ _ (eq_true h1), GdhMsg.real, eval]
      rw [hB h h1.1, ← e₁, GdhMsg.real_of_clean v s₁]
    · by_cases h2 : d.hexp h = true ∧ k.isName d.a d.ia = true ∧ t.isExpB d = true
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_left_of_eq_true _ _ (eq_true h2)] at hτ
        cases hτ
        obtain ⟨hh, hk, ht⟩ := h2
        obtain rfl := eq_name_of_isName hk
        obtain rfl := eq_of_isExpB ht
        refine ⟨?_, trivial⟩
        have hne : ¬ ((⟨d.a, d.ia⟩ : (s : N.Sym) × N.Idx s) = ⟨d.b, d.ib⟩) :=
          fun e => d.ne (congrArg Sigma.fst e)
        simp [gdhEval, hh, isName, isExpB, hne, GdhMsg.real, eval, hA h hh]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2)] at hτ
        simp only [Option.bind_eq_some_iff] at hτ
        obtain ⟨τ₁, h₁, σ₁, h₂, h₃⟩ := hτ
        split_ifs at h₃ with hc
        cases h₃
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨e₁, s₁⟩ := iht .clean h₁
        obtain ⟨e₂, s₂⟩ := ihk .clean h₂
        refine ⟨?_, ?_⟩
        · simp only [gdhEval, ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2), GdhMsg.real_lift, eval]
          rw [← GdhMsg.real_of_clean v s₁, ← GdhMsg.real_of_clean v s₂, e₁, e₂]
        · simp only [gdhEval, ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2)]
          exact GdhMsg.clean_lift _
  | pair t u iht ihu =>
    intro τ h
    simp only [gdhTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨τ₁, h₁, σ₁, h₂, rfl⟩ := h
    obtain ⟨e₁, s₁⟩ := iht τ₁ h₁
    obtain ⟨e₂, s₂⟩ := ihu σ₁ h₂
    exact ⟨by simp [gdhEval, eval, GdhMsg.real, e₁, e₂], GdhTy.sem_mkPr _ _ s₁ s₂⟩
  | fst t ih =>
    intro τ h
    simp only [gdhTy, Option.map_eq_some_iff] at h
    obtain ⟨τ₁, h₁, rfl⟩ := h
    obtain ⟨e₁, s₁⟩ := ih τ₁ h₁
    exact ⟨by simp [gdhEval, eval, e₁], GdhTy.sem_fstTy _ s₁⟩
  | snd t ih =>
    intro τ h
    simp only [gdhTy, Option.map_eq_some_iff] at h
    obtain ⟨τ₁, h₁, rfl⟩ := h
    obtain ⟨e₁, s₁⟩ := ih τ₁ h₁
    exact ⟨by simp [gdhEval, eval, e₁], GdhTy.sem_sndTy _ s₁⟩
  | ite c t e ihc iht ihe =>
    intro τ h
    simp only [gdhTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨τc, hc, τ₁, h₁, σ₁, h₂, rfl⟩ := h
    obtain ⟨ec, -⟩ := ihc τc hc
    obtain ⟨e₁, s₁⟩ := iht τ₁ h₁
    obtain ⟨e₂, s₂⟩ := ihe σ₁ h₂
    have hct : (c.gdhEval d M eqM X Y ν' inp ρ).isTrue =
        (c.eval ν inp fun x => GdhMsg.real v (ρ x)).isTrue := by
      rw [← ec, GdhMsg.isTrue_real]
    by_cases hb : (c.eval ν inp fun x => GdhMsg.real v (ρ x)).isTrue = true
    · simp only [gdhEval, eval, hct, hb, ite_true]
      exact ⟨e₁, GdhTy.sem_join_left _ _ s₁⟩
    · simp only [Bool.not_eq_true] at hb
      simp only [gdhEval, eval, hct, hb, Bool.false_eq_true, ite_false]
      exact ⟨e₂, GdhTy.sem_join_right _ _ s₂⟩
  | eq t u iht ihu =>
    intro τ h
    simp only [gdhTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨τ₁, h₁, σ₁, h₂, rfl⟩ := h
    obtain ⟨e₁, -⟩ := iht τ₁ h₁
    obtain ⟨e₂, -⟩ := ihu σ₁ h₂
    exact ⟨by simp [gdhEval, eval, GdhMsg.real, heq, e₁, e₂], rfl⟩

end STm

/-! ## The simulation and the reduction -/

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {W : Type} [DecidableEq F.Fn]

/-- The typing context of the cells: the table cell `tbl` is a table, the other cells are
clean. -/
def gdhCtx (tbl : CRef C) (r : CRef C) : GdhTy := if r = tbl then .tbl else .clean

/-- **The position condition of a gap Diffie-Hellman spot.** The initial terms read neither
exponent name, the conditions and updates are typed, the outputs are clean, and every update has
a type below that of its cell: the Diffie-Hellman values occur only in comparisons and in keys of
the table `tbl`. -/
structure GdhSep (P : SqProtoS N F A C) (d : GdhSpot N F) (tbl : CRef C) : Prop where
  /-- The initial terms read no exponent name. -/
  init : ∀ r, (P.init r).occurs d.a d.ia = false ∧ (P.init r).occurs d.b d.ib = false
  /-- The conditions are typed. -/
  cond : ∀ a i, ∃ τ, (P.cond a i).gdhTy d (gdhCtx tbl) = some τ
  /-- The outputs are clean. -/
  out : ∀ a i, (P.out a i).gdhTy d (gdhCtx tbl) = some .clean
  /-- The updates have the types of their cells. -/
  upd : ∀ a i r u, P.upd a i r = some u →
    ∃ τ, u.gdhTy d (gdhCtx tbl) = some τ ∧ τ.le (gdhCtx tbl r) = true

/-- States of the simulation: the history, the symbolic store and the value found. -/
abbrev GdhSt (F : FunSig N) (A : ActSig) (C : CellSig) (W : Type) :=
  SqHist F A × (CRef C → Option (GdhMsg F W)) × Option W

/-- The symbolic value of the cell `r`: the assigned value, or the initial term at `ν`. -/
noncomputable def gdhCell (P : SqProtoS N F A C) (ν : NameVal N)
    (ws : CRef C → Option (GdhMsg F W)) (r : CRef C) : GdhMsg F W :=
  (ws r).getD (GdhMsg.lift ((P.init r).eval ν .empty Empty.elim))

open Classical in
/-- **One activation of the simulation**: `stepKS` with the terms evaluated symbolically, the
output read without symbols, and, at an enabled instance of an adversary query (`adv`), executed
or not, the value `hit (sel inp)` of the selected component of the input kept when no value was
found before. -/
noncomputable def gdhStep (P : SqProtoS N F A C) (d : GdhSpot N F) (M : GdhEnc F W)
    (eqM : GdhMsg F W → GdhMsg F W → Bool) (hit : SqMsg F → Option W)
    (adv : (a : A.Act) → A.Ix a → Bool) (sel : SqMsg F → SqMsg F) (X Y : W) (ν : NameVal N)
    (t : GdhSt F A C W) (e : SqEv F A) : GdhSt F A C W × SqOut F :=
  if P.Enabled t.1 e.act e.ix then
    if (histExec t.1 &&
        ((P.cond e.act e.ix).gdhEval d M eqM X Y ν e.inp (P.gdhCell ν t.2.1)).isTrue) = true then
      ((⟨e.act, e.ix, e.inp, true, GdhMsg.cast
          ((P.out e.act e.ix).gdhEval d M eqM X Y ν e.inp (P.gdhCell ν t.2.1))⟩ :: t.1,
        fun r => match P.upd e.act e.ix r with
          | some u => some (u.gdhEval d M eqM X Y ν e.inp (P.gdhCell ν t.2.1))
          | none => t.2.1 r,
        t.2.2.or (if adv e.act e.ix then hit (sel e.inp) else none)),
        (true, GdhMsg.cast ((P.out e.act e.ix).gdhEval d M eqM X Y ν e.inp (P.gdhCell ν t.2.1))))
    else ((⟨e.act, e.ix, e.inp, false, .empty⟩ :: t.1, t.2.1,
        t.2.2.or (if adv e.act e.ix then hit (sel e.inp) else none)), (false, .empty))
  else (t, (false, .empty))

/-- The system of the simulation at the valuation `ν`. -/
noncomputable def gdhSys (P : SqProtoS N F A C) (d : GdhSpot N F) (M : GdhEnc F W)
    (eqM : GdhMsg F W → GdhMsg F W → Bool) (hit : SqMsg F → Option W)
    (adv : (a : A.Act) → A.Ix a → Bool) (sel : SqMsg F → SqMsg F) (X Y : W) (ν : NameVal N) :
    Sys (GdhSt F A C W) (SqEv F A) (SqOut F) where
  init := ([], fun _ => none, none)
  step t e := SPComp.pure (P.gdhStep d M eqM hit adv sel X Y ν t e)

/-- Unfolding lemma of `gdhSys`: a step is the point mass at `gdhStep`. -/
@[simp] theorem gdhSys_step (P : SqProtoS N F A C) (d : GdhSpot N F) (M : GdhEnc F W)
    (eqM : GdhMsg F W → GdhMsg F W → Bool) (hit : SqMsg F → Option W)
    (adv : (a : A.Act) → A.Ix a → Bool) (sel : SqMsg F → SqMsg F) (X Y : W) (ν : NameVal N)
    (t : GdhSt F A C W) (e : SqEv F A) :
    (P.gdhSys d M eqM hit adv sel X Y ν).step t e =
      SPComp.pure (P.gdhStep d M eqM hit adv sel X Y ν t e) :=
  rfl

end SqProtoS

open Classical in
/-- The group element a message stands for when the decision oracle `O` accepts it as the
Diffie-Hellman value of `X` and `Y`. -/
noncomputable def gdhHit {W : Type} (M : GdhEnc F W) (O : W → W → W → Bool) (X Y : W) :
    SqMsg F → Option W
  | .dat c => if h : ∃ w, M.enc w = c ∧ O X Y w = true then some h.choose else none
  | _ => none

open Classical in
/-- The equality test of symbolic messages through the decision oracle `O`: two symbols are
equal when they are, a symbol `s` and a datum `c` when `c` encodes an element the oracle accepts
as the Diffie-Hellman value of `s` and `Y`. -/
noncomputable def gdhEq {W : Type} (M : GdhEnc F W) (O : W → W → W → Bool) (Y : W) :
    GdhMsg F W → GdhMsg F W → Bool :=
  GdhMsg.seq (fun s s' => decide (s = s')) fun s c => decide (∃ w, M.enc w = c ∧ O s Y w = true)

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {W : Type} [DecidableEq F.Fn]

open Classical in
/-- **The formula of the gap Diffie-Hellman rule.** No instance of an adversary query (`adv`)
before the switch `sw`, executed or not, has the selected component `sel inp` of its input equal
to `g^(ab)`. -/
noncomputable def cdhFml (_P : SqProtoS N F A C) (d : GdhSpot N F)
    (adv : (a : A.Act) → A.Ix a → Bool) (sel : SqMsg F → SqMsg F) (sw : SqHist F A → Bool)
    (ν : NameVal N) (pre : SqHist F A) (x : Entry A (SqMsg F)) : Bool :=
  !(adv x.act x.ix && !sw pre && decide (sel x.inp = d.dhVal ν))

/-- **The gap Diffie-Hellman reduction of the rule.** On the decision oracle `O` and the public
keys `X`, `Y`, it draws the names, runs the environment `Z` from its heap against the
simulation, and outputs the value found, or `X` when none was found. -/
noncomputable def gdhRedS [SampleableType W] (P : SqProtoS N F A C) (d : GdhSpot N F)
    (M : GdhEnc F W) (adv : (a : A.Act) → A.Ix a → Bool) (sel : SqMsg F → SqMsg F) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : GapDH_Adversary W :=
  fun O X Y _ => (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
    SPComp.bind (loop (P.gdhSys d M (gdhEq M O Y) (gdhHit M O X Y) adv sel X Y ν)
      (fun _ => false) Z.input Z.input.rounds (Z.input.init, ([], fun _ => none, none), false))
      fun c => SPComp.pure (c.2.1.2.2.getD X)) Z.heap

/-! ## Correctness of the simulation -/

/-- The symbolic store `ws` stands for the store `w` through `v`, and its values have the types
of their cells. -/
def GdhStore (v : W → F.D) (Γ : CRef C → GdhTy) (w : SqStore F C)
    (ws : CRef C → Option (GdhMsg F W)) : Prop :=
  ∀ r, w r = (ws r).map (GdhMsg.real v) ∧ ∀ m, ws r = some m → (Γ r).sem m

omit [DecidableEq F.Fn] in
/-- A name occurring in a term that reads neither exponent name is not an exponent name. -/
theorem own_eq_false_of_occurs (d : GdhSpot N F) {V : Type} {t : STm N F V}
    (ha : t.occurs d.a d.ia = false) (hb : t.occurs d.b d.ib = false) {s : N.Sym} {y : N.Idx s}
    (h : t.occurs s y = true) : d.own s y = false := by
  simp only [GdhSpot.own, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨STm.ne_of_occurs h ha, STm.ne_of_occurs h hb⟩

/-- The symbolic values of the cells stand for their values. -/
theorem gdhCell_real (P : SqProtoS N F A C) (d : GdhSpot N F) (tbl : CRef C)
    (hP : P.GdhSep d tbl) (v : W → F.D) (ν ν' : NameVal N)
    (hν : ∀ s i, d.own s i = false → ν' s i = ν s i) (w : SqStore F C)
    (ws : CRef C → Option (GdhMsg F W)) (hw : GdhStore v (gdhCtx tbl) w ws) (r : CRef C) :
    GdhMsg.real v (P.gdhCell ν' ws r) = P.cellVal ν w r ∧
      (gdhCtx tbl r).sem (P.gdhCell ν' ws r) := by
  obtain ⟨h1, h2⟩ := hw r
  simp only [gdhCell, cellVal, h1]
  cases hr : ws r with
  | some m => exact ⟨rfl, h2 m hr⟩
  | none =>
    refine ⟨?_, GdhTy.sem_of_clean _ (GdhMsg.clean_lift _)⟩
    simp only [Option.getD_none, Option.map_none, GdhMsg.real_lift]
    exact STm.eval_congr _ _ _ fun s y hy =>
      hν s y (own_eq_false_of_occurs d (hP.init r).1 (hP.init r).2 hy)

end SqProtoS

section Oracle

variable {W : Type} [SampleableType W] (G : GapDHDef W) (M : GdhEnc F W)

/-- A value found is the Diffie-Hellman value. -/
theorem gdhHit_eq {X Y w : W} {m : SqMsg F} (h : gdhHit M (ddhOracle G) X Y m = some w) :
    w = G.cdh X Y := by
  cases m with
  | dat c =>
    simp only [gdhHit] at h
    split_ifs at h with hc
    cases h
    simpa [ddhOracle] using hc.choose_spec.2
  | _ => simp [gdhHit] at h

/-- The encoded Diffie-Hellman value is found. -/
theorem gdhHit_cdh (X Y : W) :
    (gdhHit M (ddhOracle G) X Y (.dat (M.enc (G.cdh X Y)))).isSome = true := by
  have hc : ∃ w, M.enc w = M.enc (G.cdh X Y) ∧ ddhOracle G X Y w = true :=
    ⟨_, rfl, by simp [ddhOracle]⟩
  simp [gdhHit, hc]

open Classical in
/-- **The equality test through the decision oracle** decides the equality of the messages
that symbolic messages stand for, when `enc` and `cdh · Y` are injective. -/
theorem gdhEq_eq (henc : Function.Injective M.enc) (Y : W)
    (hinj : ∀ s s', G.cdh s Y = G.cdh s' Y → s = s') (m m' : GdhMsg F W) :
    gdhEq M (ddhOracle G) Y m m' = decide (GdhMsg.real (fun s => M.enc (G.cdh s Y)) m =
      GdhMsg.real (fun s => M.enc (G.cdh s Y)) m') := by
  refine GdhMsg.seq_eq _ _ _ (fun s s' => ?_) (fun s c => ?_) m m'
  · exact decide_eq_decide.mpr ⟨fun h => h ▸ rfl, fun h => hinj _ _ (henc h)⟩
  · refine decide_eq_decide.mpr ⟨fun ⟨w, hw, ho⟩ => ?_, fun h => ⟨_, h, by simp [ddhOracle]⟩⟩
    simp only [ddhOracle, decide_eq_true_eq] at ho
    subst ho
    exact hw

end Oracle

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {W : Type} [DecidableEq F.Fn] [SampleableType W]

/-- **A step of the simulation.** From a history, a store and a symbolic store standing for it,
with a value found only when the formula failed and only the Diffie-Hellman value, the
simulation step has the output of `stepKS`, the same history, a symbolic store standing for the
store, and keeps these properties of the value found, which, once found, stays found. -/
theorem gdhStep_inv (P : SqProtoS N F A C) (d : GdhSpot N F) (tbl : CRef C)
    (hP : P.GdhSep d tbl) (G : GapDHDef W) (M : GdhEnc F W) (henc : Function.Injective M.enc)
    (adv : (a : A.Act) → A.Ix a → Bool) (sel : SqMsg F → SqMsg F) (sw : SqHist F A → Bool)
    (X Y : W) (ν ν' : NameVal N) (hν : ∀ s i, d.own s i = false → ν' s i = ν s i)
    (hX : F.fn d.fexp (.name d.a (ν d.a d.ia)) = .dat (M.enc X))
    (hY : F.fn d.fexp (.name d.b (ν d.b d.ib)) = .dat (M.enc Y))
    (hB : ∀ h, d.hexp h = true → ∀ m,
      F.hash h m (.name d.b (ν d.b d.ib)) = .dat (M.enc (G.cdh (M.dec m) Y)))
    (hA : ∀ h, d.hexp h = true →
      F.hash h (F.fn d.fexp (.name d.b (ν d.b d.ib))) (.name d.a (ν d.a d.ia)) =
        .dat (M.enc (G.cdh X Y)))
    (hinj : ∀ s s', G.cdh s Y = G.cdh s' Y → s = s')
    (t : SqHist F A × SqStore F C) (s : GdhSt F A C W) (hs1 : s.1 = t.1)
    (hs2 : GdhStore (fun s => M.enc (G.cdh s Y)) (gdhCtx tbl) t.2 s.2.1)
    (hs3 : s.2.2 = none → locBadH (P.cdhFml d adv sel sw) (some ν, t.1) = false)
    (hs4 : ∀ w, s.2.2 = some w → w = G.cdh X Y) (e : SqEv F A) :
    (P.gdhStep d M (gdhEq M (ddhOracle G) Y) (gdhHit M (ddhOracle G) X Y) adv sel X Y ν' s
        e).2 = (P.stepKS ν t e).2 ∧
      (P.gdhStep d M (gdhEq M (ddhOracle G) Y) (gdhHit M (ddhOracle G) X Y) adv sel X Y ν' s
        e).1.1 = (P.stepKS ν t e).1.1 ∧
      GdhStore (fun s => M.enc (G.cdh s Y)) (gdhCtx tbl) (P.stepKS ν t e).1.2
        (P.gdhStep d M (gdhEq M (ddhOracle G) Y) (gdhHit M (ddhOracle G) X Y) adv sel X Y ν' s
          e).1.2.1 ∧
      ((P.gdhStep d M (gdhEq M (ddhOracle G) Y) (gdhHit M (ddhOracle G) X Y) adv sel X Y ν' s
          e).1.2.2 = none →
        locBadH (P.cdhFml d adv sel sw) (some ν, (P.stepKS ν t e).1.1) = false) ∧
      (∀ w, (P.gdhStep d M (gdhEq M (ddhOracle G) Y) (gdhHit M (ddhOracle G) X Y) adv sel X Y
          ν' s e).1.2.2 = some w → w = G.cdh X Y) ∧
      (s.2.2.isSome = true →
        (P.gdhStep d M (gdhEq M (ddhOracle G) Y) (gdhHit M (ddhOracle G) X Y) adv sel X Y ν' s
          e).1.2.2.isSome = true) := by
  obtain ⟨h, w⟩ := t
  obtain ⟨hs, ws, fd⟩ := s
  simp only at hs1 hs2 hs3 hs4
  subst hs1
  set v : W → F.D := fun s => M.enc (G.cdh s Y) with hv
  have hcell := fun r => P.gdhCell_real d tbl hP v ν ν' hν w ws hs2 r
  have hρ : (fun r => GdhMsg.real v (P.gdhCell ν' ws r)) = P.cellVal ν w :=
    funext fun r => (hcell r).1
  have hev := fun (u : STm N F (CRef C)) (τ : GdhTy) (hu : u.gdhTy d (gdhCtx tbl) = some τ)
      (inp : SqMsg F) =>
    STm.gdhEval_real d M (gdhEq M (ddhOracle G) Y) X Y v ν ν' inp (gdhCtx tbl)
      (P.gdhCell ν' ws) hν hX hY hB hA (gdhEq_eq G M henc Y hinj) (fun r => (hcell r).2) u τ hu
  have hdv : d.dhVal ν = .dat (M.enc (G.cdh X Y)) := hA d.hdh d.hexp_hdh
  have hnh : ∀ (pre : SqHist F A) (ex : Bool) (out : SqMsg F),
      (if adv e.act e.ix then gdhHit M (ddhOracle G) X Y (sel e.inp) else none) = none →
        P.cdhFml d adv sel sw ν pre ⟨e.act, e.ix, e.inp, ex, out⟩ = true := by
    intro pre ex out hhit
    cases ha : adv e.act e.ix
    · simp [cdhFml, ha]
    · simp only [ha, ite_true] at hhit
      have hne : sel e.inp ≠ d.dhVal ν := by
        intro hs'
        have := gdhHit_cdh G M X Y (F := F)
        rw [← hdv, ← hs', hhit] at this
        simp at this
      simp [cdhFml, hne]
  have hsh : ∀ w', (if adv e.act e.ix then gdhHit M (ddhOracle G) X Y (sel e.inp) else none) =
      some w' → w' = G.cdh X Y := by
    intro w' hw
    split_ifs at hw
    exact gdhHit_eq G M hw
  by_cases he : P.Enabled hs e.act e.ix
  · obtain ⟨τc, hτc⟩ := hP.cond e.act e.ix
    have hc : (STm.gdhEval d M (gdhEq M (ddhOracle G) Y) X Y ν' e.inp (P.gdhCell ν' ws)
        (P.cond e.act e.ix)).isTrue = P.condVal ν w e.act e.ix e.inp := by
      rw [← GdhMsg.isTrue_real v, (hev _ τc hτc e.inp).1, hρ]
      rfl
    have ho : GdhMsg.cast (STm.gdhEval d M (gdhEq M (ddhOracle G) Y) X Y ν' e.inp
        (P.gdhCell ν' ws) (P.out e.act e.ix)) = P.outVal ν w e.act e.ix e.inp := by
      obtain ⟨eo, so⟩ := hev _ .clean (hP.out e.act e.ix) e.inp
      rw [← GdhMsg.real_of_clean v so, eo, hρ]
      rfl
    by_cases hb : (histExec hs && P.condVal ν w e.act e.ix e.inp) = true
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [gdhStep, stepKS, he, hc, hb, ho]
      · simp [gdhStep, stepKS, he, hc, hb, ho]
      · simp only [gdhStep, stepKS, he, hc, hb, ite_true]
        intro r
        cases hu : P.upd e.act e.ix r with
        | none => simpa [updStore, hu] using hs2 r
        | some u =>
          obtain ⟨τ, hτ, hle⟩ := hP.upd e.act e.ix r u hu
          obtain ⟨e1, s1⟩ := hev u τ hτ e.inp
          rw [hρ] at e1
          refine ⟨by simp [updStore, hu, e1], fun m hm => ?_⟩
          simp only [hu, Option.some.injEq] at hm
          subst hm
          exact GdhTy.sem_le τ _ hle _ s1
      · simp only [gdhStep, stepKS, he, hc, hb, ho, ite_true, Option.or_eq_none_iff]
        rintro ⟨hfd, hhit⟩
        exact locBadH_cons_false (hnh _ _ _ hhit) (hs3 hfd)
      · simp only [gdhStep, he, hc, hb, ite_true, Option.or_eq_some_iff]
        rintro w' (hw | ⟨-, hw⟩)
        · exact hs4 w' hw
        · exact hsh w' hw
      · simp only [gdhStep, he, hc, hb, ite_true]
        cases fd <;> simp
    · simp only [Bool.not_eq_true] at hb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [gdhStep, stepKS, he, hc, hb]
      · simp [gdhStep, stepKS, he, hc, hb]
      · simpa [gdhStep, stepKS, he, hc, hb] using hs2
      · simp only [gdhStep, stepKS, he, hc, hb, ite_true, Bool.false_eq_true, ite_false,
          Option.or_eq_none_iff]
        rintro ⟨hfd, hhit⟩
        exact locBadH_cons_false (hnh _ _ _ hhit) (hs3 hfd)
      · simp only [gdhStep, he, hc, hb, ite_true, Bool.false_eq_true, ite_false,
          Option.or_eq_some_iff]
        rintro w' (hw | ⟨-, hw⟩)
        · exact hs4 w' hw
        · exact hsh w' hw
      · simp only [gdhStep, he, hc, hb, ite_true, Bool.false_eq_true, ite_false]
        cases fd <;> simp
  · have hq : P.gdhStep d M (gdhEq M (ddhOracle G) Y) (gdhHit M (ddhOracle G) X Y) adv sel X Y
        ν' (hs, ws, fd) e = ((hs, ws, fd), (false, .empty)) := by simp [gdhStep, he]
    have hr : P.stepKS ν (hs, w) e = ((hs, w), (false, .empty)) := by simp [stepKS, he]
    rw [hq, hr]
    exact ⟨rfl, rfl, hs2, hs3, hs4, id⟩

/-- **The run of the simulation.** Along the joint run of an environment against the steps
`stepKS` at `ν` and against the simulation at `ν'`, the flag of the formula is at most the event
that the value found is the Diffie-Hellman value. -/
theorem gdh_loop_le (P : SqProtoS N F A C) (d : GdhSpot N F) (tbl : CRef C)
    (hP : P.GdhSep d tbl) (G : GapDHDef W) (M : GdhEnc F W) (henc : Function.Injective M.enc)
    (adv : (a : A.Act) → A.Ix a → Bool) (sel : SqMsg F → SqMsg F) (sw : SqHist F A → Bool)
    (X Y : W) (ν ν' : NameVal N) (hν : ∀ s i, d.own s i = false → ν' s i = ν s i)
    (hX : F.fn d.fexp (.name d.a (ν d.a d.ia)) = .dat (M.enc X))
    (hY : F.fn d.fexp (.name d.b (ν d.b d.ib)) = .dat (M.enc Y))
    (hB : ∀ h, d.hexp h = true → ∀ m,
      F.hash h m (.name d.b (ν d.b d.ib)) = .dat (M.enc (G.cdh (M.dec m) Y)))
    (hA : ∀ h, d.hexp h = true →
      F.hash h (F.fn d.fexp (.name d.b (ν d.b d.ib))) (.name d.a (ν d.a d.ia)) =
        .dat (M.enc (G.cdh X Y)))
    (hinj : ∀ s s', G.cdh s Y = G.cdh s' Y → s = s') {ζ : Type}
    (Zs : Strat ζ (SqEv F A) (SqOut F)) :
    ∀ (n : ℕ) (z : ζ) (t : SqHist F A × SqStore F C) (s : GdhSt F A C W) (b : Bool) (h₀ : Heap),
      s.1 = t.1 → GdhStore (fun s => M.enc (G.cdh s Y)) (gdhCtx tbl) t.2 s.2.1 →
      (s.2.2 = none → locBadH (P.cdhFml d adv sel sw) (some ν, t.1) = false) →
      (∀ w, s.2.2 = some w → w = G.cdh X Y) → (b = true → s.2.2.isSome = true) →
      prTrue (SPComp.bind (loop (P.stepSys ν)
          (fun t => locBadH (P.cdhFml d adv sel sw) (some ν, t.1)) Zs n (z, t, b))
          fun c => SPComp.pure c.2.2) h₀ ≤
        prTrue (SPComp.bind (loop (P.gdhSys d M (gdhEq M (ddhOracle G) Y)
          (gdhHit M (ddhOracle G) X Y) adv sel X Y ν') (fun _ => false) Zs n (z, s, false))
          fun c => SPComp.pure (decide (c.2.1.2.2.getD X = G.cdh X Y))) h₀ := by
  intro n
  induction n with
  | zero =>
    intro z t s b h₀ _ _ _ h4 h5
    simp only [loop, SPComp.pure_bind, prTrue_pure]
    cases b
    · simp
    · obtain ⟨w', hw⟩ := Option.isSome_iff_exists.mp (h5 rfl)
      simp [hw, h4 w' hw]
  | succ n ih =>
    intro z t s b h₀ h1 h2 h3 h4 h5
    simp only [loop, SPComp.bind_assoc, stepSys_step, gdhSys_step, SPComp.pure_bind,
      Bool.or_false]
    refine prTrue_bind_le_of_le _ _ _ _ fun a _ => ?_
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := P.gdhStep_inv d tbl hP G M henc adv sel sw X Y ν ν' hν
      hX hY hB hA hinj t s h1 h2 h3 h4 a.2
    rw [o1]
    refine prTrue_bind_le_of_le _ _ _ _ fun z' h' => ?_
    refine ih z' _ _ _ h' o2 o3 o4 o5 fun hb => ?_
    cases b
    · simp only [Bool.false_or] at hb
      cases hq : (P.gdhStep d M (gdhEq M (ddhOracle G) Y) (gdhHit M (ddhOracle G) X Y) adv sel
          X Y ν' s a.2).1.2.2 with
      | none => simp [o4 hq] at hb
      | some _ => rfl
    · exact o6 (h5 rfl)

end SqProtoS

open Classical in
/-- **The gap Diffie-Hellman rule for protocols with cells.** Let the exponents of the group be
uniform over `E`, read as the names `a[ia]`, `b[ib]` through `ea`, `eb`, with public keys
`pub`; let `fexp(x)` be `enc (pub x)`, every Diffie-Hellman value `h(m, y)` be
`enc (cdh (dec m) (pub y))` and `h(g^y, x)` be `enc (cdh (pub x) (pub y))`, with `enc` and
`cdh · Y` injective. If the exponent names occur in `P` only as allowed by `GdhSep`, then no
adversary query before the switch `sw`, executed or not, has `g^(ab)` at the selected component,
except with the gap Diffie-Hellman advantage of `gdhRedS`. -/
theorem gdh_ruleS {A : ActSig} {C : CellSig} [DecidableEq F.Fn] (P : SqProtoS N F A C)
    (d : GdhSpot N F) (tbl : CRef C) (hP : P.GdhSep d tbl) {W : Type} [SampleableType W]
    (G : GapDHDef W) (M : GdhEnc F W) {E : Type} [Fintype E] [Nonempty E]
    (ea : E ≃ N.Val d.a) (eb : E ≃ N.Val d.b) (priv pub : E → W)
    (hkey : G.keygen = SPComp.bind (SPComp.sample E) fun x => SPComp.pure (priv x, pub x))
    (hga : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (M.enc (pub x)))
    (hgb : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (M.enc (pub y)))
    (hB : ∀ h, d.hexp h = true → ∀ m y,
      F.hash h m (.name d.b (eb y)) = .dat (M.enc (G.cdh (M.dec m) (pub y))))
    (hA : ∀ h, d.hexp h = true → ∀ x y,
      F.hash h (F.fn d.fexp (.name d.b (eb y))) (.name d.a (ea x)) =
        .dat (M.enc (G.cdh (pub x) (pub y))))
    (henc : Function.Injective M.enc)
    (hinj : ∀ y s s', G.cdh s (pub y) = G.cdh s' (pub y) → s = s')
    (adv : (a : A.Act) → A.Ix a → Bool) (sel : SqMsg F → SqMsg F) (sw : SqHist F A → Bool) :
    SqHoldsHS P (P.cdhFml d adv sel sw) fun _ Z =>
      GapDH_Advantage G (P.gdhRedS d M adv sel Z) := by
  intro ζ Z
  rw [P.prBad_sysS_eq (fun s => locBadH (P.cdhFml d adv sel sw) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z]
  have hsum : ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
      prBad (P.stepSys ν) (fun t => locBadH (P.cdhFml d adv sel sw) (some ν, t.1)) Z =
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
        SPComp.bind (run (P.stepSys ν) (fun t => locBadH (P.cdhFml d adv sel sw) (some ν, t.1))
          Z.input) fun c => SPComp.pure c.2.2) Z.heap := by
    rw [prTrue_bind_sample]
    rfl
  rw [hsum, sample_bind_set d.b d.ib, sample_bind_set d.a d.ia]
  simp only [prTrue_bind_sample]
  unfold GapDH_Advantage GapDH_Game
  rw [hkey]
  change _ ≤ prTrue (SPComp.bind (SPComp.bind (SPComp.sample E)
    fun x => SPComp.pure (priv x, pub x)) fun p =>
      SPComp.bind (SPComp.bind (SPComp.sample E) fun x => SPComp.pure (priv x, pub x)) fun q =>
        SPComp.bind (P.gdhRedS d M adv sel Z (ddhOracle G) p.2 q.2) fun Zw =>
          SPComp.pure (decide (Zw = G.cdh p.2 q.2))) Heap.empty
  simp only [SPComp.bind_assoc, SPComp.pure_bind, prTrue_bind_sample]
  rw [← Fintype.card_congr ea, ← Fintype.card_congr eb]
  simp only [← Equiv.sum_comp ea, ← Equiv.sum_comp eb]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  change _ ≤ _ * (_ * prTrue (SPComp.bind (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
      SPComp.bind (loop (P.gdhSys d M (gdhEq M (ddhOracle G) (pub y))
        (gdhHit M (ddhOracle G) (pub x) (pub y)) adv sel (pub x) (pub y) ν) (fun _ => false)
        Z.input Z.input.rounds (Z.input.init, ([], fun _ => none, none), false))
        fun c => SPComp.pure (c.2.1.2.2.getD (pub x))) fun Zw =>
          SPComp.pure (decide (Zw = G.cdh (pub x) (pub y)))) Z.heap)
  simp only [SPComp.bind_assoc, SPComp.pure_bind, prTrue_bind_sample, Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => ?_
  rw [mul_left_comm _ ((Fintype.card E : ℝ≥0∞)⁻¹), mul_left_comm _ ((Fintype.card E : ℝ≥0∞)⁻¹)]
  gcongr
  have hab : (⟨d.a, d.ia⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨d.b, d.ib⟩ :=
    fun h => d.ne (congrArg Sigma.fst h)
  have hνa : ((ν.set d.a d.ia (ea x)).set d.b d.ib (eb y)) d.a d.ia = ea x := by
    rw [NameVal.set_apply_of_ne _ _ _ _ _ _ hab, NameVal.set_apply_self]
  have hνb : ((ν.set d.a d.ia (ea x)).set d.b d.ib (eb y)) d.b d.ib = eb y :=
    NameVal.set_apply_self _ _ _ _
  have hν : ∀ s i, d.own s i = false →
      ν s i = ((ν.set d.a d.ia (ea x)).set d.b d.ib (eb y)) s i := by
    intro s i h
    simp only [GdhSpot.own, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    rw [NameVal.set_apply_of_ne _ _ _ _ _ _ h.2, NameVal.set_apply_of_ne _ _ _ _ _ _ h.1]
  unfold run
  exact P.gdh_loop_le d tbl hP G M henc adv sel sw (pub x) (pub y) _ ν hν
    (by rw [hνa]; exact hga x) (by rw [hνb]; exact hgb y)
    (fun h hh m => by rw [hνb]; exact hB h hh m y)
    (fun h hh => by rw [hνa, hνb]; exact hA h hh x y) (hinj y) Z.input _ _ _ _ _ _ rfl
    (fun r => ⟨rfl, by simp⟩) (fun _ => by simp [locBadH, SqProtoS.stepSys]) (by simp)
    (by simp [locBadH, SqProtoS.stepSys])

end CatCrypt.Crypto.SquirrelLogic
