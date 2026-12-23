/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Squirrel.CryptoRule.SideNil
public import CatCryptCore.Squirrel.CryptoRule.SideRaw
public import CatCryptCore.Crypto.KEM.Games
public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag
public import CatCryptCore.Crypto.OracleAdversaryTimed
public import CatCryptCore.Crypto.SDistTelescope
public import CatCryptCore.ForMathlib.PMFUniformBind

/-!
# The KEM equivalence with many encapsulations

The equivalence `encap[j]() := hencap(pk, r[j])` of a key encapsulation mechanism `S`: on the
left every encapsulation at the offset `j` returns the ciphertext and the key that `S`
encapsulates under the public key `pk = fpk(sk[isk])` with the coins `r[j]`; on the right it
returns the same ciphertext and the independent key `k'[jk j]`. Both sides are the hybrid games
`kemHybGame i` of one key, a seed, the coins of every offset and the key names, at the extreme
hybrids `i = 0` and `i = card J`. The step from `i` to `i + 1` is the IND-CPA game of `S` in
real-or-random form against the reduction `kemCpaRed`, which embeds the challenge at the offset
of number `i`.

## Main results

* `kemHybGame` — the hybrid game `i`: the offsets numbered below `i` answer a random key.
* `kemCpaRed` — the reduction of the hybrid step `i` to `KEM.Games.indcpaAdvantage`.
* `accept_kemHybGame_true`, `accept_kemHybGame_false` — the hybrids `i` and `i + 1` accept
  with the probabilities of the IND-CPA game of `kemCpaRed` with challenge bits `true` and
  `false`.
* `kemIface`, `kemRawIface` — the interface of the oracles `pk` and `encap` and its raw form.
* `kemNames`, `kemSpec`, `kemSide`, `kemCpaEquiv` — the equivalence, its sides the replicated
  packages of slot specifications over `kemRawIface`; `accept_kemSide` — the side `real`
  accepts as the hybrid game `0` or `card` at the cut of the adversary, its queries read as the
  queries of their slots.
* `kemCpaEquiv_adv_le` — its advantage is at most the sum over the offsets of the IND-CPA
  advantages of `kemCpaRed` at that relabelled cut.
* `kemCpaRed.timed`, `kemCpaRed.run_erase_timed`, `kemCpaRed.timeBound_timed` — the costed
  reduction, its erasure and its time.
* `kemProto_kemCpa` — the rule at a protocol that outputs the public key and one encapsulation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## The hybrid games -/

/-- Queries of the encapsulation game: the public key, and the encapsulation at the offset
`j`. -/
inductive KemQuery (J : Type)
  /-- The public key. -/
  | pk
  /-- The encapsulation at the offset `j`. -/
  | encap (j : J)

/-- Answers of the encapsulation game. -/
inductive KemAns (PK K C : Type)
  /-- A public key. -/
  | pk (p : PK)
  /-- A ciphertext and a key. -/
  | encap (c : C) (k : K)

section Games

variable {V J L R K PK C : Type} [Fintype J] [DecidableEq J]

/-- The number of the offset `j` in the enumeration of the finite type `J`. -/
noncomputable abbrev offNum (j : J) : ℕ := (Fintype.equivFin J j : ℕ)

/-- The oracle of the hybrid game `i` at the key `((v, ρ), κ)`: the public key `pkOf v`, and
at the offset `j` the encapsulation `ec (pkOf v) (ρ j)`, whose key is replaced by `κ (jk j)`
when the number of `j` is below `i`. -/
noncomputable def kemHybOracle (pkOf : V → PK) (ec : PK → R → K × C) (jk : J → L) (i : ℕ)
    (κ : (V × (J → R)) × (L → K)) (_ : Unit) : KemQuery J → PMF (KemAns PK K C × Unit)
  | .pk => PMF.pure (.pk (pkOf κ.1.1), ())
  | .encap j => PMF.pure (.encap (ec (pkOf κ.1.1) (κ.1.2 j)).2
      (if offNum j < i then κ.2 (jk j) else (ec (pkOf κ.1.1) (κ.1.2 j)).1), ())

/-- **The hybrid game `i`**: a uniform key seed, uniform coins for every offset and uniform
keys for every key name, and the oracle `kemHybOracle`. -/
noncomputable def kemHybGame [Fintype V] [Nonempty V] [Fintype L] [DecidableEq L] [Fintype R]
    [Nonempty R] [Fintype K] [Nonempty K] (pkOf : V → PK) (ec : PK → R → K × C) (jk : J → L)
    (i : ℕ) :
    KeyedGame (KemQuery J) (KemAns PK K C) where
  Key := (V × (J → R)) × (L → K)
  State := Unit
  keyDist := PMF.uniformFintype _
  oracle := kemHybOracle pkOf ec jk i
  init := ()

/-- The answer of the reduction `kemCpaRed` on the public key `pk`, the challenge ciphertext
`c` and key `k`, with its own coins `κ.1` and keys `κ.2`: the offset of number `i` answers the
challenge, the others as in the hybrid game `i`. -/
noncomputable def kemCpaRedAns (ec : PK → R → K × C) (jk : J → L) (i : ℕ) (pk : PK) (c : C) (k : K)
    (κ : (J → R) × (L → K)) : KemQuery J → KemAns PK K C
  | .pk => .pk pk
  | .encap j => if offNum j = i then .encap c k else .encap (ec pk (κ.1 j)).2
      (if offNum j < i then κ.2 (jk j) else (ec pk (κ.1 j)).1)

/-- The stateless oracle answering `kemCpaRedAns`. -/
noncomputable def kemCpaRedOracle (ec : PK → R → K × C) (jk : J → L) (i : ℕ) (pk : PK) (c : C)
    (k : K) (κ : (J → R) × (L → K)) (_ : Unit) (q : KemQuery J) :
    PMF (KemAns PK K C × Unit) :=
  PMF.pure (kemCpaRedAns ec jk i pk c k κ q, ())

/-- **The reduction of the hybrid step `i`.** On the public key, the challenge ciphertext and
the challenge key, it draws coins and keys for the other offsets and runs `B` against
`kemCpaRedOracle`. -/
noncomputable def kemCpaRed [Fintype L] [DecidableEq L] [Fintype R] [Nonempty R] [Fintype K]
    [Nonempty K] (ec : PK → R → K × C) (jk : J → L)
    (B : OracleAdv (KemQuery J) (KemAns PK K C) Bool) (i : ℕ) : PK → C → K → PMF Bool :=
  fun pk c k => (PMF.uniformFintype ((J → R) × (L → K))).bind fun κ =>
    (OracleAdv.run (kemCpaRedOracle ec jk i pk c k κ) B ()).map Prod.fst

/-- The hybrid oracle `i` with the coins of the offset `j₀` of number `i` set to `w` is the
oracle of the reduction on the encapsulation of `w` as challenge. -/
theorem kemHybOracle_update_true (pkOf : V → PK) (ec : PK → R → K × C) (jk : J → L) (i : ℕ)
    (j₀ : J) (hj₀ : offNum j₀ = i) (v : V) (ρ : J → R) (κ : L → K) (w : R) :
    kemHybOracle pkOf ec jk i ((v, Function.update ρ j₀ w), κ) =
      kemCpaRedOracle ec jk i (pkOf v) (ec (pkOf v) w).2 (ec (pkOf v) w).1 (ρ, κ) := by
  funext u q
  cases q with
  | pk => rfl
  | encap j =>
    by_cases hj : j = j₀
    · subst hj
      simp [kemHybOracle, kemCpaRedOracle, kemCpaRedAns, hj₀]
    · have hne : offNum j ≠ i := fun h => hj ((Fintype.equivFin J).injective
        (Fin.ext (h.trans hj₀.symm)))
      simp [kemHybOracle, kemCpaRedOracle, kemCpaRedAns, hj, hne]

/-- The hybrid oracle `i + 1` with the coins of the offset `j₀` of number `i` set to `w` and
its key name set to `k₁` is the oracle of the reduction on the challenge `k₁`. -/
theorem kemHybOracle_update_false [DecidableEq L] (pkOf : V → PK) (ec : PK → R → K × C)
    (jk : J → L) (hjk : Function.Injective jk) (i : ℕ) (j₀ : J) (hj₀ : offNum j₀ = i) (v : V)
    (ρ : J → R) (κ : L → K) (w : R) (k₁ : K) :
    kemHybOracle pkOf ec jk (i + 1) ((v, Function.update ρ j₀ w), Function.update κ (jk j₀) k₁) =
      kemCpaRedOracle ec jk i (pkOf v) (ec (pkOf v) w).2 k₁ (ρ, κ) := by
  funext u q
  cases q with
  | pk => rfl
  | encap j =>
    by_cases hj : j = j₀
    · subst hj
      simp [kemHybOracle, kemCpaRedOracle, kemCpaRedAns, hj₀]
    · have hne : offNum j ≠ i := fun h => hj ((Fintype.equivFin J).injective
        (Fin.ext (h.trans hj₀.symm)))
      have hlt : offNum j < i + 1 ↔ offNum j < i := by omega
      simp [kemHybOracle, kemCpaRedOracle, kemCpaRedAns, hj, hne, hlt, hjk.ne hj]

variable [Fintype V] [Nonempty V] [Fintype L] [DecidableEq L] [Fintype R] [Nonempty R]
  [Fintype K] [Nonempty K] {SK : Type} (S : KEM.Games.Scheme PK SK K C) (kg : V → PK × SK)
  (hkg : S.keygen = (PMF.uniformFintype V).map kg) (ec : PK → R → K × C)
  (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype R).map (ec pk))

include hkg henc in
/-- **The hybrid `i` is the real IND-CPA game of the reduction.** -/
theorem accept_kemHybGame_true (jk : J → L) (B : OracleAdv (KemQuery J) (KemAns PK K C) Bool)
    (i : ℕ) (j₀ : J) (hj₀ : offNum j₀ = i) :
    (kemHybGame (fun v => (kg v).1) ec jk i).accept B =
      KEM.Games.indcpaGame S (kemCpaRed ec jk B i) true true := by
  unfold KeyedGame.accept KEM.Games.indcpaGame kemCpaRed
  congr 1
  simp only [kemHybGame, hkg, henc, PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, ite_true, PMF.bind_const]
  congr 1
  funext v
  rw [bind_uniform_update j₀, PMF.bind_comm]
  simp only [kemHybOracle_update_true _ ec jk i j₀ hj₀]

include hkg henc in
/-- **The hybrid `i + 1` is the random IND-CPA game of the reduction.** -/
theorem accept_kemHybGame_false (jk : J → L) (hjk : Function.Injective jk)
    (B : OracleAdv (KemQuery J) (KemAns PK K C) Bool) (i : ℕ) (j₀ : J) (hj₀ : offNum j₀ = i) :
    (kemHybGame (fun v => (kg v).1) ec jk (i + 1)).accept B =
      KEM.Games.indcpaGame S (kemCpaRed ec jk B i) false true := by
  unfold KeyedGame.accept KEM.Games.indcpaGame kemCpaRed
  congr 1
  simp only [kemHybGame, hkg, henc, PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, Bool.false_eq_true, ite_false]
  congr 1
  funext v
  rw [bind_uniform_update j₀, PMF.bind_comm]
  congr 1
  funext w
  have h : ∀ a : J → R, ((PMF.uniformFintype (L → K)).bind fun x =>
      PMF.map Prod.fst (OracleAdv.run (kemHybOracle (fun v => (kg v).1) ec jk (i + 1)
        ((v, Function.update a j₀ w), x)) B ())) =
      (PMF.uniformFintype K).bind fun k₁ => (PMF.uniformFintype (L → K)).bind fun x =>
        PMF.map Prod.fst (OracleAdv.run (kemCpaRedOracle ec jk i (kg v).1 (ec (kg v).1 w).2 k₁
          (a, x)) B ()) := by
    intro a
    rw [bind_uniform_update (jk j₀), PMF.bind_comm]
    simp only [kemHybOracle_update_false _ ec jk hjk i j₀ hj₀]
  simp only [h]
  rw [PMF.bind_comm]

export CatCrypt.Crypto (absDiff_le_sum_range)

include hkg henc in
/-- **The hybrid argument.** The advantage between the extreme hybrids is at most the sum over
the offsets of the IND-CPA advantages of `kemCpaRed`. -/
theorem advantage_kemHybGame_le (jk : J → L) (hjk : Function.Injective jk)
    (B : OracleAdv (KemQuery J) (KemAns PK K C) Bool) :
    KeyedGame.advantage (kemHybGame (fun v => (kg v).1) ec jk 0)
        (kemHybGame (fun v => (kg v).1) ec jk (Fintype.card J)) B ≤
      ∑ i ∈ Finset.range (Fintype.card J), KEM.Games.indcpaAdvantage S (kemCpaRed ec jk B i) := by
  unfold KeyedGame.advantage
  refine (absDiff_le_sum_range (fun i => (kemHybGame (fun v => (kg v).1) ec jk i).accept B)
    _).trans (Finset.sum_le_sum fun i hi => le_of_eq ?_)
  have hi' := Finset.mem_range.mp hi
  have hj₀ : offNum ((Fintype.equivFin J).symm ⟨i, hi'⟩) = i := by grind
  rw [accept_kemHybGame_true S kg hkg ec henc jk B i _ hj₀,
    accept_kemHybGame_false S kg hkg ec henc jk hjk B i _ hj₀]
  simp only [KEM.Games.indcpaAdvantage, Advantage, prTrue_liftPMF, absDiff]

end Games

/-! ## The equivalence -/

/-- The oracles of the encapsulation game: the public key and the encapsulation. -/
inductive KemOrc
  /-- The public key, of no offset. -/
  | pk
  /-- The encapsulation, at the offsets of the coin symbol. -/
  | encap
  deriving DecidableEq

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- The offsets of the oracles: none for `pk`, the indices of the coin symbol `r` for
`encap`. -/
abbrev KemOrc.Ix (r : N.Sym) : KemOrc → Type
  | .pk => Unit
  | .encap => N.Idx r

/-- The offsets of each oracle have decidable equality. -/
instance KemOrc.decIx (r : N.Sym) : ∀ o, DecidableEq (KemOrc.Ix (N := N) r o)
  | .pk => inferInstanceAs (DecidableEq Unit)
  | .encap => inferInstanceAs (DecidableEq (N.Idx r))

/-- The query of an oracle call. -/
def KemOrc.query (r : N.Sym) : (o : KemOrc) → KemOrc.Ix r o → KemQuery (N.Idx r)
  | .pk, _ => .pk
  | .encap, j => .encap j

/-- The message an answer stands for: the public key, or the pair of the ciphertext and the
key. -/
def kemRead {PK K C : Type} (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F) (kMsg : K → SqMsg F) :
    KemAns PK K C → SqMsg F
  | .pk p => pkMsg p
  | .encap c k => .pair (cMsg c) (kMsg k)

/-- The query interface of the KEM equivalence: the oracles `pk` and `encap` of no argument. -/
abbrev kemIface {PK K C : Type} (r : N.Sym) (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F)
    (kMsg : K → SqMsg F) : GameIface N F where
  Orc := KemOrc
  arity _ := 0
  Ix := KemOrc.Ix r
  Q := KemQuery (N.Idx r)
  A := KemAns PK K C
  query o ix _ := KemOrc.query r o ix
  read := kemRead pkMsg cMsg kMsg

/-- The encapsulation shapes over `F`: the function symbol `fpk` of the public key, the hash
symbol `hencap` of encapsulation (`hencap(pk, r[j])`, the pair of the ciphertext and the key),
the function symbol `femb` reading a key name as a key, the key seed `sk[isk]`, the coin
symbol `r`, the key symbol `kk` and the key name `kk[jk j]` of the offset `j`. -/
structure KemSpot (N : NameSig) (F : FunSig N) where
  /-- The public key of a key seed. -/
  fpk : F.Fn
  /-- Encapsulation. -/
  hencap : F.Hs
  /-- A key name as a key. -/
  femb : F.Fn
  /-- Symbol of the key seed. -/
  sk : N.Sym
  /-- Index of the key seed. -/
  isk : N.Idx sk
  /-- Symbol of the coins. -/
  r : N.Sym
  /-- Symbol of the random keys. -/
  kk : N.Sym
  /-- The random key name of an offset. -/
  jk : N.Idx r → N.Idx kk

namespace KemSpot

variable (d : KemSpot N F)

/-- The public key `fpk(sk[isk])`. -/
def pkT {V : Type} : STm N F V := .fn d.fpk (.name d.sk d.isk)

/-- The encapsulation `hencap(fpk(sk[isk]), r[j])`. -/
def encT {V : Type} (j : N.Idx d.r) : STm N F V := .hash d.hencap d.pkT (.name d.r j)

/-- The ciphertext of the encapsulation at `j` with the random key `femb(kk[jk j])`. -/
def idealT {V : Type} (j : N.Idx d.r) : STm N F V :=
  .pair (.fst (d.encT j)) (.fn d.femb (.name d.kk (d.jk j)))

/-- The templates of the side `real`: the public key, and the encapsulation or its ideal
form. -/
def tmpl (real : Bool) : (o : KemOrc) → KemOrc.Ix d.r o → STm N F (Fin 0)
  | .pk, _ => d.pkT
  | .encap, j => if real then d.encT j else d.idealT j

/-- The lens onto the key seed `sk[isk]`, the coins of `r` and the keys of `kk`. -/
def lens (hsr : d.sk ≠ d.r) (hsk : d.sk ≠ d.kk) (hrk : d.r ≠ d.kk) :
    NameLens N ((N.Val d.sk × (N.Idx d.r → N.Val d.r)) × (N.Idx d.kk → N.Val d.kk)) :=
  ((NameLens.name d.sk d.isk (Equiv.refl _)).prod (NameLens.sym d.r)
    (fun ν κ => by simp [NameLens.name, NameLens.sym, Function.update_of_ne hsr])
    (fun ν κ₁ κ₂ => by
      simp only [NameLens.name, NameLens.sym, NameVal.set, Equiv.refl_apply]
      rw [Function.update_of_ne hsr, Function.update_comm hsr])).prod (NameLens.sym d.kk)
    (fun ν κ => by
      simp [NameLens.prod, NameLens.name, NameLens.sym, Function.update_of_ne hsk,
        Function.update_of_ne hrk])
    (fun ν κ₁ κ₂ => by
      simp only [NameLens.prod, NameLens.name, NameLens.sym, NameVal.set, Equiv.refl_apply]
      grind)

end KemSpot

section Side

variable {PK SK C : Type} (d : KemSpot N F) (hsr : d.sk ≠ d.r) (hsk : d.sk ≠ d.kk)
  (hrk : d.r ≠ d.kk) (kg : N.Val d.sk → PK × SK) (ec : PK → N.Val d.r → N.Val d.kk × C)
  (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F) (kMsg : N.Val d.kk → SqMsg F)
  (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
  (hencap : ∀ pk w, F.hash d.hencap (pkMsg pk) (.name d.r w) =
    .pair (cMsg (ec pk w).2) (kMsg (ec pk w).1))
  (hemb : ∀ w, F.fn d.femb (.name d.kk w) = kMsg w)

/-- The names of the KEM sides: the key seed `sk[isk]`, the coins `r[j]` of every offset and the
random keys `kk[l]` of every key name. -/
noncomputable def kemNames : List ((s : N.Sym) × N.Idx s) :=
  ⟨d.sk, d.isk⟩ :: ((Finset.univ : Finset (N.Idx d.r)).toList.map (Sigma.mk d.r) ++
    (Finset.univ : Finset (N.Idx d.kk)).toList.map (Sigma.mk d.kk))

/-- The raw form of the KEM interface: the oracles `pk` and `encap` of no argument. -/
abbrev kemRawIface : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) KemOrc (fun _ => 0) (KemOrc.Ix d.r)

/-- The returned term of a slot of the KEM sides, at an environment that reads each name of
`kemNames` at its position, computes the slot's template. -/
theorem kemRet_eval (real : Bool) (o : KemOrc) (ix : KemOrc.Ix d.r o) (ν : NameVal N)
    (args : Fin 0 → SqMsg F) (e : GameLang.ExpEnv (sqSigX N F SqExt.none))
    (hn : ∀ x ∈ kemNames d, e.read ((kemNames d).idxOf x) [] = ⟨SqTy.name x.1, ν x.1 x.2⟩) :
    ((d.tmpl real o ix).toExp (fun s i => .var ((kemNames d).idxOf ⟨s, i⟩) [])
      (.app (SqFn.bool false) []) Fin.elim0).eval e =
        msgVal ((d.tmpl real o ix).eval ν .empty args) := by
  have hsk' : (⟨d.sk, d.isk⟩ : (s : N.Sym) × N.Idx s) ∈ kemNames d := List.mem_cons_self
  have hr' : ∀ j, (⟨d.r, j⟩ : (s : N.Sym) × N.Idx s) ∈ kemNames d := fun j => by
    simp [kemNames]
  have hk' : ∀ l, (⟨d.kk, l⟩ : (s : N.Sym) × N.Idx s) ∈ kemNames d := fun l => by
    simp [kemNames]
  cases o with
  | pk =>
    simp only [KemSpot.tmpl, KemSpot.pkT, STm.toExp, GameLang.Exp.eval, GameLang.Exp.evalList,
      sqSig_interp]
    rw [hn _ hsk']
    exact congrArg msgVal rfl
  | encap =>
    cases real
    · simp only [KemSpot.tmpl, KemSpot.pkT, KemSpot.encT, KemSpot.idealT, STm.toExp,
        GameLang.Exp.eval, GameLang.Exp.evalList, sqSig_interp, Bool.false_eq_true, ite_false]
      rw [hn _ hsk', hn _ (hr' ix), hn _ (hk' (d.jk ix))]
      exact congrArg msgVal rfl
    · simp only [KemSpot.tmpl, KemSpot.pkT, KemSpot.encT, STm.toExp, GameLang.Exp.eval,
        GameLang.Exp.evalList, sqSig_interp, ite_true]
      rw [hn _ hsk', hn _ (hr' ix)]
      exact congrArg msgVal rfl

include hsr hsk hrk in
/-- **The slot specification of the side `real`** of the KEM equivalence: the names `kemNames`,
the slot of `pk` and the slot of `encap` at every offset, each answered at most `q` times, no
cell, the condition `true`, and the template `KemSpot.tmpl d real` returned at the names read
from their draws. -/
noncomputable def kemSpec (real : Bool) (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) KemOrc (fun _ => 0) (KemOrc.Ix d.r) where
  names := kemNames d
  names_nodup := by
    simp [kemNames, List.nodup_append, List.Nodup.map, sigma_mk_injective, Finset.nodup_toList,
      hrk, Ne.symm hsr, Ne.symm hsk]
  ops := ⟨.pk, ()⟩ :: (Finset.univ : Finset (N.Idx d.r)).toList.map fun j => ⟨.encap, j⟩
  mem_ops := by
    rintro ⟨_ | _, ix⟩ <;> simp
  q _ := q
  cells := []
  cond _ _ := .app (SqFn.bool true) []
  writes _ _ := []
  ret o ix := (d.tmpl real o ix).toExp (fun s i => .var ((kemNames d).idxOf ⟨s, i⟩) [])
    (.app (SqFn.bool false) []) Fin.elim0
  tmpl := d.tmpl real
  argOk _ _ _ := True
  ret_eval := by
    intro o ix ν args M n _ hM _
    have hn : ∀ x ∈ kemNames d, (M.env [(0, n)]).read ((kemNames d).idxOf x) [] =
        (⟨SqTy.name x.1, ν x.1 x.2⟩ : GameLang.Val (sqSigX N F SqExt.none)) := by
      intro x hx
      have h := hM ⟨_, List.idxOf_lt_length_of_mem hx⟩
      simp only [List.get_eq_getElem] at h
      rw [List.getElem_idxOf] at h
      simp [GameLang.Mem.env, h]
    exact kemRet_eval d real o ix ν args _ hn

/-- **The side `real`** of the KEM equivalence: the replication of the package of
`kemSpec real q`, each slot parameter at `q`. -/
noncomputable def kemSide (real : Bool) (q : ℕ) : EquivSide (kemRawIface (N := N) (F := F) d) :=
  EquivSide.ofTmpl (kemSpec d hsr hsk hrk real q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The KEM equivalence** at the call bound `q`: every encapsulation returns its key on the
left and a random key on the right, on the raw interface `kemRawIface`. -/
noncomputable def kemCpaEquiv (q : ℕ) : GameEquiv N F where
  I := kemRawIface d
  L := kemSide d hsr hsk hrk true q
  R := kemSide d hsr hsk hrk false q

/-- The answer of the hybrid game `i` at the key `κ`: the public key, and at the offset `j` the
encapsulation with the key replaced by the random key of `j` when the number of `j` is below
`i`. -/
noncomputable def kemHybAns (i : ℕ)
    (κ : (N.Val d.sk × (N.Idx d.r → N.Val d.r)) × (N.Idx d.kk → N.Val d.kk)) :
    KemQuery (N.Idx d.r) → KemAns PK (N.Val d.kk) C
  | .pk => .pk (kg κ.1.1).1
  | .encap j => .encap (ec (kg κ.1.1).1 (κ.1.2 j)).2
      (if offNum j < i then κ.2 (d.jk j) else (ec (kg κ.1.1).1 (κ.1.2 j)).1)

include hsr hsk hrk in
/-- The key of the hybrid games read from the names drawn by the side: the seed, the coins and
the random keys of the valuation that the lens of `kemSpec` sets from the typed key. -/
theorem kemSpec_key (real : Bool) (q : ℕ) (ν₀ ν : NameVal N) :
    (fun t => ((((kemSpec d hsr hsk hrk real q).lens.set ν₀ t) d.sk d.isk,
        ((kemSpec d hsr hsk hrk real q).lens.set ν₀ t) d.r),
      ((kemSpec d hsr hsk hrk real q).lens.set ν₀ t) d.kk))
        ((kemSpec d hsr hsk hrk real q).lens.get ν) = (d.lens hsr hsk hrk).get ν := by
  have hag : ∀ s i, (⟨s, i⟩ : (s : N.Sym) × N.Idx s) ∈ kemNames d →
      ((kemSpec d hsr hsk hrk real q).lens.set ν₀ ((kemSpec d hsr hsk hrk real q).lens.get ν))
        s i = ν s i := fun s i h =>
    (nameKeySet_mem SqExt.none 0 (kemNames d) ν₀ ν _ s i h).trans
      (congrFun (congrFun (nameKeySet_get SqExt.none 0 (kemNames d) ν) s) i)
  simp only [KemSpot.lens, NameLens.prod, NameLens.name, NameLens.sym, Equiv.refl_apply]
  refine Prod.ext (Prod.ext (hag _ _ List.mem_cons_self) (funext fun j => hag _ _ ?_))
    (funext fun l => hag _ _ ?_) <;> simp [kemNames]

include hsr hsk hrk in
/-- The key of the hybrid games read from the typed key drawn by the side is uniform. -/
theorem kemSpec_keyDist (real : Bool) (q : ℕ) (ν₀ : NameVal N) :
    PMF.uniformFintype ((N.Val d.sk × (N.Idx d.r → N.Val d.r)) × (N.Idx d.kk → N.Val d.kk)) =
      (GameLang.tkeyDist (nameKeys SqExt.none 0 (kemSpec d hsr hsk hrk real q).names)).map
        fun t => ((((kemSpec d hsr hsk hrk real q).lens.set ν₀ t) d.sk d.isk,
          ((kemSpec d hsr hsk hrk real q).lens.set ν₀ t) d.r),
          ((kemSpec d hsr hsk hrk real q).lens.set ν₀ t) d.kk) := by
  rw [tkeyDist_nameKeys_eq_map SqExt.none 0 _ (kemSpec d hsr hsk hrk real q).names_nodup,
    PMF.map_comp]
  exact (NameLens.map_get_nameDist (d.lens hsr hsk hrk)).symm.trans
    (congrArg (fun f => PMF.map f (nameDist N))
      (funext fun ν => (kemSpec_key d hsr hsk hrk real q ν₀ ν).symm))

include hpk hencap hemb in
/-- **The side `real` accepts as the hybrid game** `0` (`real = true`) or `card` of the offsets:
at every adversary `B`, as the hybrid game accepts the cut of `B` at `q` with every query read
as the query of its slot and every answer as its message. -/
theorem accept_kemSide (real : Bool) (q : ℕ)
    (B : OracleAdv (kemRawIface d).Q (kemRawIface d).A Bool) :
    (kemSide d hsr hsk hrk real q).game.accept B =
      (kemHybGame (fun v => (kg v).1) ec d.jk (if real then 0 else Fintype.card (N.Idx d.r))).accept
        (OracleAdv.mapQueryAnswer (fun x => KemOrc.query d.r x.1.1 x.1.2)
          (fun a => [msgVal (kemRead pkMsg cMsg kMsg a)]) (B.cap (fun _ => q) Prod.fst [])) := by
  let ν₀ : NameVal N := fun _ _ => Classical.arbitrary _
  have hkey := kemSpec_key d hsr hsk hrk real q ν₀
  refine (kemSpec d hsr hsk hrk real q).accept_repl_nil (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) (fun _ _ => trivial) (fun _ _ _ => rfl) _
    (kemHybAns d kg ec (if real then 0 else Fintype.card (N.Idx d.r)))
    (fun _ _ q => by cases q <;> rfl)
    (fun t => ((((kemSpec d hsr hsk hrk real q).lens.set ν₀ t) d.sk d.isk,
        ((kemSpec d hsr hsk hrk real q).lens.set ν₀ t) d.r),
      ((kemSpec d hsr hsk hrk real q).lens.set ν₀ t) d.kk)) ?_
    (fun op => KemOrc.query d.r op.1 op.2)
    (kemRead pkMsg cMsg kMsg) ?_ B
  · exact kemSpec_keyDist d hsr hsk hrk real q ν₀
  · intro ν o ix
    have h := hkey ν
    dsimp only at h
    rw [h]
    change kemRead pkMsg cMsg kMsg (kemHybAns d kg ec _ ((d.lens hsr hsk hrk).get ν)
      (KemOrc.query d.r o ix)) = (d.tmpl real o ix).eval ν .empty Fin.elim0
    cases o with
    | pk =>
      simp [KemOrc.query, kemRead, kemHybAns, KemSpot.lens, KemSpot.tmpl, KemSpot.pkT,
        NameLens.prod, NameLens.name, STm.eval, hpk]
    | encap =>
      cases real <;>
        simp [KemOrc.query, kemRead, kemHybAns, KemSpot.lens, KemSpot.tmpl, KemSpot.pkT,
          KemSpot.encT, KemSpot.idealT, NameLens.prod, NameLens.name, NameLens.sym, STm.eval,
          Msg.fst, hpk, hencap, hemb]

include hpk hencap hemb in
/-- **The advantage of the KEM equivalence** is at most the sum over the offsets of the IND-CPA
advantages of `kemCpaRed`, against the scheme `S` whose key generation is `kg` of a uniform seed
and whose encapsulation is `ec` of uniform coins, at the cut of `B` at `q` with every query read
as the query of its slot and every answer as its message. -/
theorem kemCpaEquiv_adv_le (q : ℕ) (hjk : Function.Injective d.jk)
    (S : KEM.Games.Scheme PK SK (N.Val d.kk) C)
    (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype (N.Val d.r)).map (ec pk))
    (B : OracleAdv (kemRawIface d).Q (kemRawIface d).A Bool) :
    (kemCpaEquiv d hsr hsk hrk q).adv B ≤
      ∑ i ∈ Finset.range (Fintype.card (N.Idx d.r)),
        KEM.Games.indcpaAdvantage S (kemCpaRed ec d.jk
          (OracleAdv.mapQueryAnswer (fun x => KemOrc.query d.r x.1.1 x.1.2)
            (fun a => [msgVal (kemRead pkMsg cMsg kMsg a)])
            (B.cap (fun _ => q) Prod.fst [])) i) := by
  have h := advantage_kemHybGame_le S kg hkg ec henc d.jk hjk
    (OracleAdv.mapQueryAnswer (fun x => KemOrc.query d.r x.1.1 x.1.2)
      (fun a => [msgVal (kemRead pkMsg cMsg kMsg a)]) (B.cap (fun _ => q) Prod.fst []))
  change absDiff ((kemSide d hsr hsk hrk true q).game.accept B)
    ((kemSide d hsr hsk hrk false q).game.accept B) ≤ _
  rw [accept_kemSide d hsr hsk hrk kg ec pkMsg cMsg kMsg hpk hencap hemb,
    accept_kemSide d hsr hsk hrk kg ec pkMsg cMsg kMsg hpk hencap hemb]
  exact h

/-! ## The rule at a protocol with one encapsulation -/

/-- The actions of a protocol of two steps, `false` before `true`, of one instance each. -/
abbrev twoActs : ActSig where
  Act := Bool
  Ix _ := Unit

/-- The protocol that outputs the public key and then the encapsulation at the offset `j₀`
(`real = true`), or its ciphertext with the random key of `j₀` (`real = false`). -/
def kemProto (j₀ : N.Idx d.r) (real : Bool) : SqProto N F twoActs where
  cond _ _ := .bool true
  out a _ := if a then (if real then d.encT j₀ else d.idealT j₀) else d.pkT
  dep _ _ _ _ := false

/-- The simulator of `kemProto`: the call of `pk` and the call of `encap` at `j₀`. -/
def kemProtoSim (j₀ : N.Idx d.r) : SimProto (kemIface (N := N) d.r pkMsg cMsg kMsg) twoActs where
  cond _ _ := .bool true
  out a _ := if a then .call KemOrc.encap j₀ Fin.elim0 else .call KemOrc.pk () Fin.elim0
  dep _ _ _ _ := false

/-- The simulator of `kemProto` asks two queries. -/
theorem kemProtoSim_budget (j₀ : N.Idx d.r) :
    (kemProtoSim d pkMsg cMsg kMsg j₀).budget = 2 := by
  simp [SimProto.budget, SimProto.instCalls, kemProtoSim, DTm.calls, Fintype.sum_sigma]

/-- The raw form of the simulator of `kemProto` deduces the protocol of side `real` against the
side `real` at the call bound `2`. -/
theorem kemProtoSim_deduces (j₀ : N.Idx d.r) (real : Bool) :
    ∃ Inv, ((kemProtoSim d pkMsg cMsg kMsg j₀).toRaw SqExt.none).Deduces
      (kemSide d hsr hsk hrk real 2) (kemProto d j₀ real) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (kemSpec d hsr hsk hrk real 2) (fun _ => 2)
    (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_
    (fun _ => trivial) (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw, kemProtoSim_budget]
    rfl
  · intro o ix ν inp ρ
    cases o <;> cases real <;> rfl
  · intro a i
    cases a <;> exact ⟨trivial, fun j => j.elim0⟩
  · intro a i
    rfl
  · intro a i
    cases a <;> cases real <;> rfl
  · intro a i
    cases a <;> exact ⟨trivial, fun j => j.elim0⟩
  · rintro ν h ⟨a, ⟨⟩, inp⟩ _ _
    cases a <;> exact ⟨trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩

include hsr hsk hrk hpk hencap hemb in
/-- **The rule at `kemProto`.** The protocol that outputs the public key and an encapsulation
is equivalent to the protocol that outputs the public key, the ciphertext and a random key,
with bound the advantage between the extreme hybrid games `0` and `card` of the reduction of the
environment against `kemProtoSim`. -/
theorem kemProto_kemCpa (j₀ : N.Idx d.r) :
    Indist (kemProto d j₀ true).sys (kemProto d j₀ false).sys fun _ Z =>
      KeyedGame.advantage (kemHybGame (fun v => (kg v).1) ec d.jk 0)
        (kemHybGame (fun v => (kg v).1) ec d.jk (Fintype.card (N.Idx d.r)))
        ((kemProtoSim d pkMsg cMsg kMsg j₀).oprot.reduction Z) := by
  obtain ⟨_, hL⟩ := kemProtoSim_deduces d hsr hsk hrk pkMsg cMsg kMsg j₀ true
  obtain ⟨_, hR⟩ := kemProtoSim_deduces d hsr hsk hrk pkMsg cMsg kMsg j₀ false
  refine crypto_rule_toRaw SqExt.none (kemSide d hsr hsk hrk true 2)
    (kemSide d hsr hsk hrk false 2) _ _ (kemProtoSim d pkMsg cMsg kMsg j₀) hL hR
    (fun B => KeyedGame.advantage (kemHybGame (fun v => (kg v).1) ec d.jk 0)
      (kemHybGame (fun v => (kg v).1) ec d.jk (Fintype.card (N.Idx d.r))) B) fun B hB => ?_
  have hc : B.cap (fun _ => 2) Prod.fst [] = B :=
    OracleAdv.cap_eq_of_isQueryBound [] hB fun _ => (kemProtoSim_budget d pkMsg cMsg kMsg j₀).le
  unfold KeyedGame.advantage
  rw [accept_kemSide d hsr hsk hrk kg ec pkMsg cMsg kMsg hpk hencap hemb,
    accept_kemSide d hsr hsk hrk kg ec pkMsg cMsg kMsg hpk hencap hemb, hc,
    GameIface.subst_rawImpl]
  rfl

/- The bound of `kemProto_kemCpa` is the advantage between the hybrid games at the indices
`if real then 0 else card` of the sides `real = true` and `real = false`. -/
example (B : OracleAdv (KemQuery (N.Idx d.r)) (KemAns PK (N.Val d.kk) C) Bool) :
    KeyedGame.advantage
        (kemHybGame (fun v => (kg v).1) ec d.jk (if true then 0 else Fintype.card (N.Idx d.r)))
        (kemHybGame (fun v => (kg v).1) ec d.jk (if false then 0 else Fintype.card (N.Idx d.r)))
        B =
      KeyedGame.advantage (kemHybGame (fun v => (kg v).1) ec d.jk 0)
        (kemHybGame (fun v => (kg v).1) ec d.jk (Fintype.card (N.Idx d.r))) B :=
  rfl

end Side

/-! ## Running time of the reduction -/

section Timed

open CatCrypt.Crypto.OracleAdv.Timed

variable {J L R K PK C : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]

/-- The step of the costed reduction answering the query `q`: one unit, and the answer
`kemCpaRedAns`. -/
noncomputable def kemCpaRedAnsTimed (ec : PK → R → K × C) (jk : J → L) (i : ℕ) (pk : PK) (c : C)
    (k : K) (κ : (J → R) × (L → K)) (s : Unit) (q : KemQuery J) :
    ℕ × OracleAdv.Timed Empty Empty (KemAns PK K C × Unit) :=
  (1, .ret (kemCpaRedAns ec jk i pk c k κ q, s))

/-- **The costed reduction of the hybrid step `i`**: one draw of the coins and keys of the other
offsets, then the costed adversary `Bt` with every query answered by `kemCpaRedAnsTimed`. -/
noncomputable def kemCpaRed.timed (ec : PK → R → K × C) (jk : J → L)
    (Bt : OracleAdv.Timed (KemQuery J) (KemAns PK K C) Bool) (i : ℕ) (pk : PK) (c : C) (k : K) :
    ℕ × OracleAdv.Timed Empty Empty (Bool × Unit) :=
  (0, .rand (PMF.uniformFintype ((J → R) × (L → K)))
    (fun κ => (simulate (kemCpaRedAnsTimed ec jk i pk c k κ) Bt ()).1)
    (fun κ => (simulate (kemCpaRedAnsTimed ec jk i pk c k κ) Bt ()).2))

omit [DecidableEq J] [Fintype L] [DecidableEq L] [Fintype R] [Nonempty R] [Fintype K]
  [Nonempty K] in
/-- Answering every query by `kemCpaRedAns` and running against any oracle gives the output of
the run against `kemCpaRedOracle`. -/
theorem run_simulate_kemCpaRedAns (ec : PK → R → K × C) (jk : J → L) (i : ℕ) (pk : PK) (c : C)
    (k : K) (κ : (J → R) × (L → K)) {U : Type} (O' : U → Empty → PMF (Empty × U))
    (B : OracleAdv (KemQuery J) (KemAns PK K C) Bool) (s : Unit) (u : U) :
    (OracleAdv.run O' (OracleAdv.simulate
        (fun s q => (kemCpaRedAnsTimed ec jk i pk c k κ s q).2.erase) B s) u).map
      (fun p => p.1.1) = (OracleAdv.run (kemCpaRedOracle ec jk i pk c k κ) B ()).map Prod.fst := by
  induction B generalizing s u with
  | ret a => simp [OracleAdv.simulate, PMF.pure_map]
  | rand p f ih => simp only [OracleAdv.simulate, OracleAdv.run_rand, PMF.map_bind, ih]
  | query q f ih =>
    simp only [OracleAdv.simulate, OracleAdv.run_query, kemCpaRedOracle, PMF.pure_bind]
    exact ih _ s u

/-- **Erasure of the costed reduction.** Run against any oracle, the erasure of
`kemCpaRed.timed` is `kemCpaRed` of the erased adversary. -/
theorem kemCpaRed.run_erase_timed (ec : PK → R → K × C) (jk : J → L)
    (Bt : OracleAdv.Timed (KemQuery J) (KemAns PK K C) Bool) (i : ℕ) (pk : PK) (c : C) (k : K)
    {U : Type} (O' : U → Empty → PMF (Empty × U)) (u : U) :
    (OracleAdv.run O' (kemCpaRed.timed ec jk Bt i pk c k).2.erase u).map (fun p => p.1.1) =
      kemCpaRed ec jk Bt.erase i pk c k := by
  simp only [kemCpaRed.timed, erase, OracleAdv.run_rand, PMF.map_bind, erase_simulate,
    run_simulate_kemCpaRedAns, kemCpaRed]

/-- **Time of the reduction of the hybrid step.** If the costed adversary `Bt` takes time `T`
and asks at most `q` queries, the costed reduction takes time `1 + (T + q)`: one draw and one
unit per query. -/
theorem kemCpaRed.timeBound_timed (ec : PK → R → K × C) (jk : J → L)
    (Bt : OracleAdv.Timed (KemQuery J) (KemAns PK K C) Bool) {T q : ℕ} (hT : Bt.TimeBound T)
    (hq : Bt.erase.IsQueryBound q) (i : ℕ) (pk : PK) (c : C) (k : K) :
    StepTimeBound (kemCpaRed.timed ec jk Bt i pk c k) (1 + (T + q * 1)) := by
  unfold kemCpaRed.timed
  rw [stepTimeBound_zero, timeBound_rand_iff]
  refine ⟨by omega, fun κ => (timeBound_simulate (kemCpaRedAnsTimed ec jk i pk c k κ)
    (fun _ _ => ⟨le_rfl, trivial⟩) hT hq ()).mono (by grind)⟩

end Timed

end CatCrypt.Crypto.SquirrelLogic
