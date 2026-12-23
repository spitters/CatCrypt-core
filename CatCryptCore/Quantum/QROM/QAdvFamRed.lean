/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvFam
public import CatCryptCore.Quantum.QROM.QAdvOverTimed
public import CatCryptCore.Crypto.UCOutcomeCost
public import CatCryptCore.Complexity.D.Reflect
public import CatCryptCore.Quantum.QROM.QOwcpaAux
public import CatCryptCore.Quantum.QROM.PRFAdvEmbed

/-!
# Reductions as uniform circuit families

A uniform family of circuits over a reference gate set (`QAdv.FamTimeOver`) stays uniform when
the oracle of each member is absorbed by a word of the reference set (`QAdv.FamTimeOver.absorb`):
a closed D-term computes the absorbed word from the words of the member and the handler word, at a
step count and a size that depend on the time `T` of the family, the number `q` of queries and
the handler cost `h` only, plus the grades of the terms for the words. The term reads the first
`q + 1` words, each truncated to length `T`, and the handler word truncated to length `1 + h`;
over a positive reference set the truncations are the identity on the words of the family. The
reductions `tReduction`, `qRedEncF` and `qRedExtF`, which absorb the oracle of the adversary,
are then uniform families when the circuits of the adversary are.

A free oracle of D tabulates every map between finite ground types in one query
(`exists_oracle_sizedTimeAdm`), so a bound with classical control is relative to the oracle of D.

The class is that of D. Unruh, *Universally Composable Quantum Multi-Party Computation*
(EUROCRYPT 2010, arXiv 0910.2912), Definition 4, for families of circuits; the absorption of the
oracle is that of Boneh, Dagdelen, Fischlin, Lehmann, Schaffner and Zhandry, *Random Oracles in a
Quantum World* (ASIACRYPT 2011, arXiv 1008.0931), p. 6.

## Main definitions

* `AbsorbProg.mainTm`: the D-term of the absorbed word, with its step count
  `AbsorbProg.mainCost` and size bound `AbsorbProg.mainSize`.
* `AbsorbProg.takeTm`: the D-term of the prefix of a list of words.
* `funOracle`: the oracle of D that answers one pair of types by a given map.

## Main results

* `Reflect.CEq.nil`, `Reflect.CEq.cons`, `Reflect.CEq.lcase_nil`, `Reflect.CEq.lcase_cons`,
  `Reflect.CEq.iter`: exact step counts of the list constructs of D.
* `AbsorbProg.mainTm_ceq`, `AbsorbProg.run_eq`: the term computes the absorbed word of the
  truncated words.
* `sizedTimeAdm_absorbRun`: the absorbed words of a family, as a closed D-term.
* `QAdv.FamTimeOver.absorb`, `QAdvT.famTimeOver_absorb`: oracle absorption keeps a family
  uniform, with an oracle that depends on the index.
* `QAdv.exists_famTimeOver_absorb`, `tReduction.exists_famTimeOver`: the same at a fixed oracle,
  with grades that are functions of `T`, `q`, `h` and the grades of the handler word.
* `qRedEncF.famTimeOver`, `qRedExtF.famTimeOver`: the two hops of the ML-KEM reduction as
  uniform families.
* `queryPrefix.famTimeOver`, `PRFAdvEmbed.padQ.famTimeOver`: a query prefix and a padding of a
  uniform family are uniform.
* `exists_oracle_sizedTimeAdm`: a free oracle of D tabulates at time `2` and the size of the
  description of the two types.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Complexity.D

open CatCrypt.Core

/-! ## Exact step counts of list programs of D -/

namespace Reflect.CEq

variable {Γ : List Ty} {ρ : Env Γ}

/-- `CEq` at the empty list, an unfolding of `Tm.eval`: its value, at no cost. -/
theorem nil {a : Ty} (ρ : Env Γ) : CEq (.nil (a := a)) ρ 0 ([] : List (Val a)) := rfl

/-- `CEq` at a cons cell: the costs of the head and of the tail. -/
theorem cons {a : Ty} {x : Tm Γ a} {xs : Tm Γ (.list a)} {c d : ℕ} {u : Val a}
    {l : List (Val a)} (hx : CEq x ρ c u) (hxs : CEq xs ρ d l) :
    CEq (.cons x xs) ρ (c + d) (u :: l : List (Val a)) := by
  change ((x.eval ρ).bind fun v =>
    (xs.eval ρ).bind fun (l : Val (.list a)) =>
      CTree.ret (((v :: (l : List (Val a))) : List (Val a)) : Val (.list a))) = _
  rw [hx, stepN_ret_bind, hxs]
  erw [stepN_ret_bind]
  rw [stepN_tick_add]
  rfl

/-- `CEq` at a list match on the empty list: one step and the first branch. -/
theorem lcase_nil {a c : Ty} {xs : Tm Γ (.list a)} {n : Tm Γ c} {k : Tm (a :: .list a :: Γ) c}
    {cx cn : ℕ} {w : Val c} (hxs : CEq xs ρ cx ([] : List (Val a))) (hn : CEq n ρ cn w) :
    CEq (.lcase xs n k) ρ (cx + (cn + 1)) w := by
  change ((xs.eval ρ).bind fun (l : Val (.list a)) => CTree.tick (listCase l (n.eval ρ)
    fun x l' => k.eval ((ρ.cons (τ := .list a) l').cons x))) = _
  rw [hxs]
  erw [stepN_ret_bind]
  change stepN CTree.tick cx (CTree.tick (n.eval ρ)) = _
  rw [hn, stepN_tick_succ, stepN_tick_add]
  congr 1
  omega

/-- `CEq` at a list match on a cons cell: one step and the second branch. -/
theorem lcase_cons {a c : Ty} {xs : Tm Γ (.list a)} {n : Tm Γ c} {k : Tm (a :: .list a :: Γ) c}
    {cx ck : ℕ} {y : Val a} {ys : List (Val a)} {w : Val c}
    (hxs : CEq xs ρ cx (y :: ys : List (Val a)))
    (hk : CEq k ((ρ.cons (τ := .list a) ys).cons y) ck w) :
    CEq (.lcase xs n k) ρ (cx + (ck + 1)) w := by
  change ((xs.eval ρ).bind fun (l : Val (.list a)) => CTree.tick (listCase l (n.eval ρ)
    fun x l' => k.eval ((ρ.cons (τ := .list a) l').cons x))) = _
  rw [hxs]
  erw [stepN_ret_bind]
  change stepN CTree.tick cx (CTree.tick (k.eval ((ρ.cons (τ := .list a) ys).cons y))) = _
  rw [hk, stepN_tick_succ, stepN_tick_add]
  congr 1
  omega

/-- `CEq` at an iteration whose step takes `k` steps at every state. -/
theorem iter {c : Ty} {n : Tm Γ .nat} {f : Tm Γ (.arr c c)} {i : Tm Γ c} {cn cf ci k K : ℕ}
    {G : Val (.arr c c)} {F : Val c → Val c} {p : Val c} (hn : CEq n ρ cn K)
    (hf : CEq f ρ cf G) (hi : CEq i ρ ci p)
    (hG : ∀ v, G v = stepN CTree.tick k (.ret (F v))) :
    CEq (.iter n f i) ρ (cn + cf + ci + K * (k + 1)) (F^[K] p) := by
  change ((n.eval ρ).bind fun (K : Val .nat) => (f.eval ρ).bind fun g =>
    (i.eval ρ).bind fun acc => iterT CTree.tick g acc K) = _
  rw [hn]
  erw [stepN_ret_bind]
  rw [hf, stepN_ret_bind, hi, stepN_ret_bind]
  have hit : ∀ (K : ℕ) (acc : Val c),
      iterT CTree.tick G acc K = stepN CTree.tick (K * (k + 1)) (.ret (F^[K] acc)) := by
    intro K
    induction K with
    | zero => intro acc; rw [Nat.zero_mul]; rfl
    | succ K ih =>
      intro acc
      change (CTree.tick (G acc)).bind (fun acc' => iterT CTree.tick G acc' K) = _
      rw [hG, show (CTree.tick (stepN CTree.tick k (.ret (F acc)))).bind
          (fun acc' => iterT CTree.tick G acc' K) =
          CTree.tick ((stepN CTree.tick k (.ret (F acc))).bind
            (fun acc' => iterT CTree.tick G acc' K)) from rfl,
        stepN_ret_bind, ih, Function.iterate_succ_apply, stepN_tick_add,
        show (K + 1) * (k + 1) = k + K * (k + 1) + 1 by rw [Nat.succ_mul]; omega]
      rfl
  rw [hit, stepN_tick_add, stepN_tick_add, stepN_tick_add]

/-- A value given by an equal expression. -/
theorem congr_val {τ : Ty} {t : Tm Γ τ} {c : ℕ} {v v' : Val τ} (h : CEq t ρ c v) (hv : v = v') :
    CEq t ρ c v' :=
  hv ▸ h

/-- A step count given by an equal expression. -/
theorem congr_cost {τ : Ty} {t : Tm Γ τ} {c c' : ℕ} {v : Val τ} (h : CEq t ρ c v) (hc : c = c') :
    CEq t ρ c' v :=
  hc ▸ h

end Reflect.CEq

/-! ## A program of D for the absorbed word

The absorbed word `absorbWord v q W` is computed from the handler word and the list of words by
loops of fixed length: a word is read only up to length `T` and the handler word up to length
`K`, so the step count is the same at every input. -/

namespace AbsorbProg

open CatCrypt.Complexity.HandlerCost (absorbWord)

/-! ### The list functions -/

section Lists

variable {α : Type}

/-- The transfer step on a pair of lists: the head of the first list moves to the front of the
second. -/
def transferStep (p : List α × List α) : List α × List α :=
  match p.1 with
  | [] => p
  | y :: ys => (ys, y :: p.2)

/-- `K` transfer steps move the reversed prefix of length `K` of the first list. -/
theorem transferStep_iterate (K : ℕ) : ∀ xs acc : List α,
    transferStep^[K] (xs, acc) = (xs.drop K, (xs.take K).reverse ++ acc) := by
  induction K with
  | zero => intro xs acc; simp
  | succ K ih =>
    intro xs acc
    cases xs with
    | nil => rw [Function.iterate_succ_apply]; exact (ih [] acc).trans (by simp)
    | cons y ys =>
      rw [Function.iterate_succ_apply]
      exact (ih ys (y :: acc)).trans (by simp)

/-- The prefix of length `K` of `xs` in front of `acc`, by two transfer loops of length `K`. -/
theorem transferStep_iterate_iterate (K : ℕ) (xs acc : List α) :
    (transferStep^[K] ((transferStep^[K] (xs, [])).2, acc)).2 = xs.take K ++ acc := by
  rw [transferStep_iterate, transferStep_iterate]
  simp [List.take_of_length_le (by simp : ((xs.take K).reverse).length ≤ K)]

/-- The state of the program: the words still to read, the handler word, and the output. -/
abbrev State (α : Type) : Type := List (List α) × List α × List α

/-- Read the next word, truncated to length `T`, in front of the output. -/
def pushWord (T : ℕ) (s : State α) : State α :=
  (s.1.tail, s.2.1, (s.1.headD []).take T ++ s.2.2)

/-- Put the handler word, truncated to length `K`, in front of the output. -/
def pushHandler (K : ℕ) (s : State α) : State α :=
  (s.1, s.2.1, s.2.1.take K ++ s.2.2)

/-- One round: the handler word, then the next word. -/
def round (T K : ℕ) (s : State α) : State α :=
  pushWord T (pushHandler K s)

/-- The output of the program at the handler word `v` and the words `Ls`. -/
def run (T K q : ℕ) (v : List α) (Ls : List (List α)) : List (List α) :=
  [((round T K)^[q] (pushWord T (Ls, v, []))).2.2]

/-- The absorbed word with one more call: the last word and the handler word in front. -/
theorem absorbWord_succ {G : Type} (v : List G) : ∀ (k : ℕ) (W : ℕ → List G),
    absorbWord v (k + 1) (fun j => W j) = W (k + 1) ++ v ++ absorbWord v k (fun j => W j) := by
  intro k
  induction k with
  | zero => intro W; simp [absorbWord, Fin.tail]
  | succ k ih =>
    intro W
    have ht : Fin.tail (fun j : Fin (k + 1 + 1 + 1) => W j) = fun j : Fin (k + 1 + 1) =>
        (fun i => W (i + 1)) j := by
      funext j; simp [Fin.tail]
    have ht' : Fin.tail (fun j : Fin (k + 1 + 1) => W j) = fun j : Fin (k + 1) =>
        (fun i => W (i + 1)) j := by
      funext j; simp [Fin.tail]
    rw [absorbWord.eq_2 v (k + 1), ht]
    conv_lhs => rw [ih (fun i => W (i + 1))]
    conv_rhs => rw [absorbWord.eq_2 v k, ht']
    simp

/-- Mapping the absorbed word maps the handler word and each word. -/
theorem map_absorbWord {G G' : Type} (f : G → G') (v : List G) : ∀ (q : ℕ)
    (W : Fin (q + 1) → List G),
    (absorbWord v q W).map f = absorbWord (v.map f) q fun j => (W j).map f := by
  intro q
  induction q with
  | zero => intro W; rfl
  | succ q ih =>
    intro W
    rw [absorbWord.eq_2, absorbWord.eq_2, List.map_append, List.map_append, ih]
    rfl

/-- The head of a suffix is an entry of the list. -/
theorem headD_drop (Ls : List (List α)) (n : ℕ) : (Ls.drop n).headD [] = Ls.getD n [] := by
  induction Ls generalizing n with
  | nil => simp
  | cons L Ls ih => cases n <;> simp

/-- After `k` rounds the output is the absorbed word of the truncated words. -/
theorem round_iterate (T K : ℕ) (Ls : List (List α)) (v : List α) : ∀ k : ℕ,
    (round T K)^[k] (pushWord T (Ls, v, [])) =
      (Ls.drop (k + 1), v, absorbWord (v.take K) k fun j => (Ls.getD j []).take T) := by
  intro k
  induction k with
  | zero => cases Ls <;> simp [pushWord, absorbWord]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      absorbWord_succ (v.take K) k fun j => (Ls.getD j []).take T]
    simp [round, pushWord, pushHandler, List.tail_drop]

/-- The output of the program is the absorbed word of the truncated words. -/
theorem run_eq (T K q : ℕ) (v : List α) (Ls : List (List α)) :
    run T K q v Ls = [absorbWord (v.take K) q fun j => (Ls.getD j []).take T] := by
  simp only [run, round_iterate]

end Lists

/-! ### The terms -/

variable {g : FTy} {Γ : List Ty}

/-- The type of a pair of lists over `e`. -/
abbrev pairTy (e : Ty) : Ty := .prod (.list e) (.list e)

/-- The type of the state: the words still to read, the handler word and the output. -/
abbrev stateTy (g : FTy) : Ty := .prod (.list (.list (.base g))) (pairTy (.base g))

/-- The transfer step. -/
def transferTm {e : Ty} : Tm (pairTy e :: Γ) (pairTy e) :=
  .lcase (.fst (.var .here)) (.var .here)
    (.pair (.var (.there .here)) (.cons (.var .here) (.snd (.var (.there (.there .here))))))

/-- `K` transfer steps from the pair `i`. -/
def revTm {e : Ty} (K : ℕ) (i : Tm Γ (pairTy e)) : Tm Γ (pairTy e) :=
  .iter (.natLit K) (.lam transferTm) i

/-- The prefix of length `K` of `xs` in front of `acc`. -/
def prependTm {e : Ty} (K : ℕ) (xs acc : Tm Γ (.list e)) : Tm Γ (.list e) :=
  .snd (revTm K (.pair (.snd (revTm K (.pair xs .nil))) acc))

/-- The term of `pushWord T`. -/
def pushWordTm (T : ℕ) : Tm (stateTy g :: Γ) (stateTy g) :=
  .pair (.lcase (.fst (.var .here)) .nil (.var (.there .here)))
    (.pair (.fst (.snd (.var .here)))
      (prependTm T (.lcase (.fst (.var .here)) .nil (.var .here)) (.snd (.snd (.var .here)))))

/-- The term of `pushHandler K`. -/
def pushHandlerTm (K : ℕ) : Tm (stateTy g :: Γ) (stateTy g) :=
  .pair (.fst (.var .here))
    (.pair (.fst (.snd (.var .here)))
      (prependTm K (.fst (.snd (.var .here))) (.snd (.snd (.var .here)))))

/-- The term of `round T K`. -/
def roundTm (T K : ℕ) : Tm (stateTy g :: Γ) (stateTy g) :=
  .letE (pushHandlerTm K) (pushWordTm T)

/-- The term of `run T K q`, on the handler word and the list of words. -/
def mainTm (T K q : ℕ) :
    Tm [.prod (.list (.base g)) (.list (.list (.base g)))] (.list (.list (.base g))) :=
  .letE (.letE (.pair (.snd (.var .here)) (.pair (.fst (.var .here)) .nil)) (pushWordTm T))
    (.cons (.snd (.snd (.iter (.natLit q) (.lam (roundTm T K)) (.var .here)))) .nil)

/-- The step count of `mainTm`. -/
def mainCost (T K q : ℕ) : ℕ := 4 * T + 4 + q * (4 * K + 4 * T + 4)

/-- A bound on the size of `mainTm`. -/
def mainSize (T K q : ℕ) : ℕ := 160 + Nat.size q + 2 * Nat.size K + 4 * Nat.size T

open Reflect

/-- The transfer step takes one step at every pair of words. -/
theorem transferTm_ceq {e : Ty} (ρ : Env Γ) (p : List (Val e) × List (Val e)) :
    CEq (transferTm (e := e)) (ρ.cons (τ := pairTy e) p) 1 (transferStep p) := by
  obtain ⟨xs, acc⟩ := p
  cases xs with
  | nil => exact CEq.lcase_nil (CEq.fst (CEq.var .here _)) (CEq.var .here _)
  | cons y ys =>
    exact CEq.lcase_cons (a := e) (y := y) (ys := ys) (CEq.fst (CEq.var .here _))
      (CEq.pair (CEq.var _ _) (CEq.cons (CEq.var _ _) (CEq.snd (CEq.var _ _))))

/-- `K` transfer steps take `2 * K` steps after the initial pair. -/
theorem revTm_ceq {e : Ty} {ρ : Env Γ} {i : Tm Γ (pairTy e)} {ci : ℕ}
    {p : List (Val e) × List (Val e)}
    (hi : CEq i ρ ci p) (K : ℕ) : CEq (revTm K i) ρ (ci + 2 * K) (transferStep^[K] p) :=
  CEq.congr_cost (CEq.iter (c := pairTy e)
    (F := (transferStep : List (Val e) × List (Val e) → List (Val e) × List (Val e)))
    (CEq.natLit K ρ) (CEq.lam _ ρ) hi
    fun v => transferTm_ceq ρ v) (by omega)

/-- `prependTm K` takes `4 * K` steps after its two arguments and puts the prefix of length `K`
in front. -/
theorem prependTm_ceq {e : Ty} {ρ : Env Γ} {xs acc : Tm Γ (.list e)} {cx ca : ℕ}
    {l r : List (Val e)} (hx : CEq xs ρ cx l) (ha : CEq acc ρ ca r) (K : ℕ) :
    CEq (prependTm K xs acc) ρ (cx + ca + 4 * K) (l.take K ++ r) :=
  CEq.congr_val (CEq.congr_cost (CEq.snd (revTm_ceq (CEq.pair
    (CEq.snd (revTm_ceq (CEq.pair hx (CEq.nil ρ)) K)) ha) K)) (by omega))
    (transferStep_iterate_iterate K l r)

/-- `pushWordTm T` computes `pushWord T` in `4 * T + 2` steps. -/
theorem pushWordTm_ceq (ρ : Env Γ) (T : ℕ) (s : State g.den) :
    CEq (pushWordTm (g := g) T) (ρ.cons (τ := stateTy g) s) (4 * T + 2) (pushWord T s) := by
  obtain ⟨Ls, v, R⟩ := s
  cases Ls with
  | nil =>
    exact CEq.congr_cost (CEq.pair (CEq.lcase_nil (CEq.fst (CEq.var .here _)) (CEq.nil _))
      (CEq.pair (CEq.fst (CEq.snd (CEq.var .here _)))
        (prependTm_ceq (CEq.lcase_nil (CEq.fst (CEq.var .here _)) (CEq.nil _))
          (CEq.snd (CEq.snd (CEq.var .here _))) T))) (by omega)
  | cons L Ls =>
    exact CEq.congr_cost (CEq.pair
      (CEq.lcase_cons (a := .list (.base g)) (y := L) (ys := Ls) (CEq.fst (CEq.var .here _))
        (CEq.var _ _))
      (CEq.pair (CEq.fst (CEq.snd (CEq.var .here _)))
        (prependTm_ceq (CEq.lcase_cons (a := .list (.base g)) (y := L) (ys := Ls)
          (CEq.fst (CEq.var .here _)) (CEq.var _ _)) (CEq.snd (CEq.snd (CEq.var .here _))) T)))
      (by omega)

/-- `pushHandlerTm K` computes `pushHandler K` in `4 * K` steps. -/
theorem pushHandlerTm_ceq (ρ : Env Γ) (K : ℕ) (s : State g.den) :
    CEq (pushHandlerTm (g := g) K) (ρ.cons (τ := stateTy g) s) (4 * K) (pushHandler K s) :=
  CEq.congr_cost (CEq.pair (CEq.fst (CEq.var .here _))
    (CEq.pair (CEq.fst (CEq.snd (CEq.var .here _)))
      (prependTm_ceq (CEq.fst (CEq.snd (CEq.var .here _)))
        (CEq.snd (CEq.snd (CEq.var .here _))) K))) (by omega)

/-- `roundTm T K` computes `round T K` in `4 * K + 4 * T + 3` steps. -/
theorem roundTm_ceq (ρ : Env Γ) (T K : ℕ) (s : State g.den) :
    CEq (roundTm (g := g) T K) (ρ.cons (τ := stateTy g) s) (4 * K + 4 * T + 3)
      (round T K s) :=
  CEq.congr_cost (CEq.letE (pushHandlerTm_ceq ρ K s) (pushWordTm_ceq _ T _)) (by omega)

/-- `mainTm T K q` computes `run T K q` in `mainCost T K q` steps at every input. -/
theorem mainTm_ceq (T K q : ℕ) (v : List g.den) (Ls : List (List g.den)) :
    CEq (mainTm (g := g) T K q)
      (Env.nil.cons (τ := .prod (.list (.base g)) (.list (.list (.base g)))) (v, Ls))
      (mainCost T K q) (run T K q v Ls) :=
  CEq.congr_cost (CEq.letE (CEq.letE (CEq.pair (CEq.snd (CEq.var .here _))
      (CEq.pair (CEq.fst (CEq.var .here _)) (CEq.nil _))) (pushWordTm_ceq _ T _))
    (CEq.cons (CEq.snd (CEq.snd (CEq.iter (c := stateTy g)
      (F := (round T K : State g.den → State g.den)) (CEq.natLit q _) (CEq.lam _ _)
      (CEq.var .here _) fun s => roundTm_ceq _ T K s))) (CEq.nil _)))
    (by simp only [mainCost]; ring)

/-- The size of `mainTm T K q` is at most `mainSize T K q`. -/
theorem mainTm_size (T K q : ℕ) : (mainTm (g := g) T K q).size ≤ mainSize T K q := by
  simp only [mainTm, roundTm, pushWordTm, pushHandlerTm, prependTm, revTm, transferTm,
    Tm.size, mainSize]
  omega

/-- The prefix of length `k` of a list of words. -/
def takeTm (k : ℕ) : Tm [.list (.list (.base g))] (.list (.list (.base g))) :=
  prependTm k (.var .here) .nil

/-- `takeTm k` computes the prefix of length `k` in `4 * k` steps at every input. -/
theorem takeTm_ceq (k : ℕ) (Ls : List (List g.den)) :
    CEq (takeTm (g := g) k) (Env.nil.cons (τ := .list (.list (.base g))) Ls) (4 * k)
      (Ls.take k) :=
  CEq.congr_val (CEq.congr_cost (prependTm_ceq (CEq.var .here _) (CEq.nil _) k) (by omega))
    (List.append_nil _)

/-- The size of `takeTm k` is at most `40 + 2 * Nat.size k`. -/
theorem takeTm_size (k : ℕ) : (takeTm (g := g) k).size ≤ 40 + 2 * Nat.size k := by
  simp only [takeTm, prependTm, revTm, transferTm, Tm.size]
  omega

end AbsorbProg

end CatCrypt.Complexity.D

/-! ## Absorption of the oracle in a uniform family -/

namespace CatCrypt.Complexity.D

open CatCrypt.Core

/-- The words of the absorbed circuits as a closed D-term: from the index `x`, the handler word
`V x` and the words `W x` are computed by their terms, and `AbsorbProg.run` assembles the
absorbed word at the step count `mainCost`. -/
theorem sizedTimeAdm_absorbRun (Orc : CTree.Oracle) {a : Ty} {g : FTy} {c s cv sv : ℕ}
    {W : Val a → List (List g.den)} {V : Val a → List g.den}
    (hW : SizedTimeAdm Orc (a := a) (b := .list (.list (.base g))) c s
      fun x => SPComp.pure (W x))
    (hV : SizedTimeAdm Orc (a := a) (b := .list (.base g)) cv sv fun x => SPComp.pure (V x))
    (T K q : ℕ) :
    SizedTimeAdm Orc (a := a) (b := .list (.list (.base g)))
      (c + cv + AbsorbProg.mainCost T K q + 17) (s + sv + AbsorbProg.mainSize T K q + 65)
      fun x => SPComp.pure (AbsorbProg.run T K q (V x) (W x)) := by
  have ha : a.FO := hW.1
  have hdup := sizedTimeAdm_ofBody (O := Orc) (a := a) (b := .prod a a) ha ⟨ha, ha⟩
    (.pair (.var .here) (.var .here)) 0 (fun _ => Nat.le_of_eq rfl)
    (fun x => SPComp.pure ((x, x) : Val (.prod a a))) (fun _ => rfl)
  have h1 : SizedTimeAdm Orc (c + 1) (s + 7) (fun p : Val (.prod a a) =>
      SPComp.pure (α := Val (.prod (.list (.list (.base g))) a)) (W p.1, p.2)) := by
    convert sizedTimeAdm_first (c := a) hW ha using 1
    funext p
    grind
  have hswap := sizedTimeAdm_ofBody (O := Orc) (a := .prod (.list (.list (.base g))) a)
    (b := .prod a (.list (.list (.base g)))) ⟨trivial, ha⟩ ⟨ha, trivial⟩
    (.pair (.snd (.var .here)) (.fst (.var .here))) 0 (fun _ => Nat.le_of_eq rfl)
    (fun p => SPComp.pure ((p.2, p.1) : Val (.prod a (.list (.list (.base g))))))
    (fun _ => rfl)
  have h2 : SizedTimeAdm Orc (cv + 1) (sv + 7)
      (fun p : Val (.prod a (.list (.list (.base g)))) =>
        SPComp.pure (α := Val (.prod (.list (.base g)) (.list (.list (.base g)))))
          (V p.1, p.2)) := by
    convert sizedTimeAdm_first (c := .list (.list (.base g))) hV trivial using 1
    funext p
    grind
  have hmain := sizedTimeAdm_ofBody (O := Orc)
    (a := .prod (.list (.base g)) (.list (.list (.base g)))) (b := .list (.list (.base g)))
    ⟨trivial, trivial⟩ trivial (AbsorbProg.mainTm T K q) (AbsorbProg.mainCost T K q)
    (fun p => Nat.le_of_eq (AbsorbProg.mainTm_ceq T K q p.1 p.2).cost_eq)
    (fun p => SPComp.pure (AbsorbProg.run T K q p.1 p.2)) (fun p => by
      rw [← Tm.run_eval Orc (AbsorbProg.mainTm T K q) trivial (by simp [Ty.FO])]
      erw [AbsorbProg.mainTm_ceq T K q p.1 p.2, run_stepN_tick]
      rfl)
  have hs := AbsorbProg.mainTm_size (g := g) T K q
  exact (sizedTimeAdm_precomp hdup (sizedTimeAdm_precomp h1 (sizedTimeAdm_precomp hswap
    (sizedTimeAdm_precomp h2 hmain)))).mono (by omega) (by simp only [Tm.size] at hs ⊢; omega)

/-- The prefix of length `k` of a list of words, as a closed D-term at time `4 * k + 1`. -/
theorem sizedTimeAdm_takeWords (Orc : CTree.Oracle) {g : FTy} (k : ℕ) :
    SizedTimeAdm Orc (a := .list (.list (.base g))) (b := .list (.list (.base g)))
      (4 * k + 1) (41 + 2 * Nat.size k) fun Ls => SPComp.pure (List.take k Ls) :=
  (sizedTimeAdm_ofBody (O := Orc) (a := .list (.list (.base g))) (b := .list (.list (.base g)))
    trivial trivial (AbsorbProg.takeTm k) (4 * k)
    (fun Ls => Nat.le_of_eq (AbsorbProg.takeTm_ceq k Ls).cost_eq) _ (fun Ls => by
      rw [← Tm.run_eval Orc (AbsorbProg.takeTm k) trivial (by simp [Ty.FO])]
      erw [AbsorbProg.takeTm_ceq k Ls, run_stepN_tick]
      rfl)).mono le_rfl (by have := AbsorbProg.takeTm_size (g := g) k; omega)

end CatCrypt.Complexity.D

namespace CatCrypt.Quantum.QROM

open CatCrypt.Quantum CatCrypt.Complexity.HandlerCost Matrix
open CatCrypt.Complexity.D CatCrypt.Core CatCrypt.Crypto

variable {m n w q : ℕ}

/-- **Oracle absorption of a uniform family.** Over a positive reference set, with words `V x` of
codes for the oracle unitary of `G x`, each of cost at most `1 + h` and written by a closed D-term
at time `cv` and size `sv`, the family of the absorbed circuits is uniform at time `T + q * h`.
The step cost grows by `cv + mainCost T (1 + h) q + 17` and the size by
`sv + mainSize T (1 + h) q + 65`: the term reads the first `q + 1` words, each truncated to
length `T`, and the handler word, truncated to length `1 + h`. -/
theorem QAdv.FamTimeOver.absorb [NeZero n] {Orc : CTree.Oracle} {S₀ : GateSet (m * n * w)}
    (hS : S₀.Positive) {g : FTy} {code : g.den → S₀.G} {a : Ty} {c s T : ℕ}
    {A : Val a → QAdv m n w q} (hA : QAdv.FamTimeOver Orc S₀ code c s T A)
    (G : Val a → Fin m → Fin n) (V : Val a → List g.den)
    (hV : ∀ x, S₀.eval ((V x).map code) = oracleU m n w (G x)) {h : ℕ}
    (hc : ∀ x, S₀.cost ((V x).map code) ≤ 1 + h) {cv sv : ℕ}
    (hw : SizedTimeAdm Orc (a := a) (b := .list (.base g)) cv sv fun x => SPComp.pure (V x)) :
    QAdv.FamTimeOver Orc S₀ code (c + (cv + AbsorbProg.mainCost T (1 + h) q + 17))
      (s + (sv + AbsorbProg.mainSize T (1 + h) q + 65)) (T + q * h)
      fun x => absorbOracle (A x) (G x) := by
  obtain ⟨W₀, ρ, P, hW, hWA⟩ := hA
  set W : Val a → List (List g.den) := W₀ with hW₀
  refine ⟨fun x => AbsorbProg.run (α := g.den) T (1 + h) q (V x) (W x), ρ, P, ?_, fun x => ?_⟩
  · exact (sizedTimeAdm_absorbRun Orc hW hw T (1 + h) q).mono (by omega) (by omega)
  · obtain ⟨hE, hTx⟩ := hWA x
    have hgt : (QAdv.Timed.ofWords code (W x) ρ P : QAdv.Timed S₀ q).gateTime + q ≤ T := by
      simp only [QAdv.Timed.time] at hTx
      omega
    have hlen : ∀ j : Fin (q + 1), ((W x).getD j []).length ≤ T := by
      intro j
      have h1 := hS.length_le_cost
        ((QAdv.Timed.ofWords code (W x) ρ P : QAdv.Timed S₀ q).gates j)
      have h2 := Finset.single_le_sum
        (f := fun j => S₀.cost ((QAdv.Timed.ofWords code (W x) ρ P : QAdv.Timed S₀ q).gates j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h3 : (∑ j, S₀.cost ((QAdv.Timed.ofWords code (W x) ρ P : QAdv.Timed S₀ q).gates j))
          ≤ T := by
        simp only [QAdv.Timed.gateTime] at hgt
        omega
      have h4 : ((W x).getD j []).length =
          ((QAdv.Timed.ofWords code (W x) ρ P : QAdv.Timed S₀ q).gates j).length := by
        simp only [QAdv.Timed.ofWords, List.length_map]
      exact h4.le.trans (h1.trans (h2.trans h3))
    have hvlen : (V x).length ≤ 1 + h := by
      have := hS.length_le_cost ((V x).map code)
      simp only [List.length_map] at this
      exact this.trans (hc x)
    have heq : (QAdv.Timed.ofWords code (AbsorbProg.run (α := g.den) T (1 + h) q (V x) (W x))
        ρ P :
        QAdv.Timed S₀ 0) = (QAdv.Timed.ofWords code (W x) ρ P : QAdv.Timed S₀ q).absorb
          ((V x).map code) := by
      simp only [QAdv.Timed.ofWords, QAdv.Timed.absorb, AbsorbProg.run_eq,
        List.take_of_length_le hvlen]
      congr 1
      funext j
      rw [Fin.fin_one_eq_zero j]
      simp only [Fin.val_zero, List.getD_cons_zero, AbsorbProg.map_absorbWord]
      congr 1
      funext j
      rw [List.take_of_length_le (hlen j)]
    beta_reduce
    rw [heq]
    refine ⟨QAdv.Timed.erases_absorb hE (G x) (hV x), ?_⟩
    rw [QAdv.Timed.time_absorb]
    have := Nat.mul_le_mul_left q (hc x)
    have e : q * (1 + h) = q + q * h := by ring
    omega

/-- **Oracle absorption of a uniform family.** Over a positive reference set, with a word `v`
of codes for the oracle unitary of cost at most `1 + h`, the family of the absorbed circuits is
uniform at time `T + q * h`; the step cost and the size grow by functions of `T`, `q`, `h` and
of the time `cv` and the size `sv` of a closed D-term for the word `v` only. -/
theorem QAdv.exists_famTimeOver_absorb : ∃ ct cs : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    ∀ {m n w q : ℕ} [NeZero n] (Orc : CTree.Oracle) (S₀ : GateSet (m * n * w)) (_ : S₀.Positive)
      {g : FTy} (code : g.den → S₀.G) {a : Ty} {c s T : ℕ} {A : Val a → QAdv m n w q},
      QAdv.FamTimeOver Orc S₀ code c s T A → ∀ (G : Fin m → Fin n) (v : List g.den),
      S₀.eval (v.map code) = oracleU m n w G → ∀ {h : ℕ}, S₀.cost (v.map code) ≤ 1 + h →
      ∀ {cv sv : ℕ}, SizedTimeAdm Orc (a := a) (b := .list (.base g)) cv sv
        (fun _ => SPComp.pure v) →
      QAdv.FamTimeOver Orc S₀ code (c + ct T q h cv sv) (s + cs T q h cv sv) (T + q * h)
        fun x => absorbOracle (A x) G :=
  ⟨fun T q h cv _ => cv + AbsorbProg.mainCost T (1 + h) q + 17,
    fun T q h _ sv => sv + AbsorbProg.mainSize T (1 + h) q + 65, by
      intro m n w q _ Orc S₀ hS g code a c s T A hA G v hv h hc cv sv hw
      exact hA.absorb hS (fun _ => G) (fun _ => v) (fun _ => hv) (fun _ => hc) hw⟩

/-- **`tReduction` as a uniform family.** If the circuits of the adversary are a uniform family
over a positive `S₀` in the coded index, and `S₀` has a word of codes of cost at most `1 + h`
for the oracle unitary, written by a closed D-term at time `cv` and size `sv`, the circuits of
the reduction are a uniform family at time `T + q * h`. -/
theorem tReduction.exists_famTimeOver : ∃ ct cs : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
    ∀ {m n w q : ℕ} {PK M C R : Type} [Fintype M] [Fintype R] [Nonempty R] (eM : M ≃ Fin m)
      (eR : R ≃ Fin n) [NeZero n] (A : TAdv m n w q PK C)
      (run : PK → C → Fin m → QAdvT m n (m * w) q) (runCost : PK → C → Fin m → ℕ)
      (Orc : CTree.Oracle) (S₀ : GateSet (m * n * (m * w))) (_ : S₀.Positive) {g : FTy}
      (code : g.den → S₀.G) {a : Ty} (dec : Val a → PK × C × Fin m) {c s T : ℕ},
      QAdv.FamTimeOver Orc S₀ code c s T
        (fun y => (run (dec y).1 (dec y).2.1 (dec y).2.2).erase) →
      ∀ (G : Fin m → Fin n) (v : List g.den),
      S₀.eval (v.map code) = oracleU m n (m * w) G → ∀ {h : ℕ}, S₀.cost (v.map code) ≤ 1 + h →
      ∀ {cv sv : ℕ}, SizedTimeAdm Orc (a := a) (b := .list (.base g)) cv sv
        (fun _ => SPComp.pure v) →
      QAdv.FamTimeOver Orc S₀ code (c + ct T q h cv sv) (s + cs T q h cv sv) (T + q * h)
        fun y => ((tReduction.timed eM eR A run runCost).run G (dec y).1 (dec y).2.1
          (dec y).2.2).erase := by
  obtain ⟨ct, cs, H⟩ := QAdv.exists_famTimeOver_absorb
  refine ⟨ct, cs, ?_⟩
  intro m n w q PK M C R _ _ _ eM eR _ A run runCost Orc S₀ hS g code a dec c s T hA G v hv h hc
    cv sv hw
  simpa only [tReduction.timed, tReduction.run.tree.timed, QAdvT.erase_absorb] using
    H Orc S₀ hS code hA G v hv hc hw


/-- **Oracle absorption of a uniform family of costed circuits.** The absorption `QAdvT.absorb`
of each member at the oracle `G x` keeps a uniform family uniform, at the grades of
`QAdv.FamTimeOver.absorb`. The circuits of `tReduction`, `qRedEncF` and `qRedExtF` are of this
form. -/
theorem QAdvT.famTimeOver_absorb [NeZero n] {Orc : CTree.Oracle} {S₀ : GateSet (m * n * w)}
    (hS : S₀.Positive) {g : FTy} {code : g.den → S₀.G} {a : Ty} {c s T : ℕ}
    {A : Val a → QAdvT m n w q} (hA : QAdv.FamTimeOver Orc S₀ code c s T fun x => (A x).erase)
    (G : Val a → Fin m → Fin n) (V : Val a → List g.den)
    (hV : ∀ x, S₀.eval ((V x).map code) = oracleU m n w (G x)) {h : ℕ}
    (hc : ∀ x, S₀.cost ((V x).map code) ≤ 1 + h) {cv sv : ℕ}
    (hw : SizedTimeAdm Orc (a := a) (b := .list (.base g)) cv sv fun x => SPComp.pure (V x)) :
    QAdv.FamTimeOver Orc S₀ code (c + (cv + AbsorbProg.mainCost T (1 + h) q + 17))
      (s + (sv + AbsorbProg.mainSize T (1 + h) q + 65)) (T + q * h)
      fun x => (QAdvT.absorb (A x) (G x)).erase := by
  simpa only [QAdvT.erase_absorb] using hA.absorb hS G V hV hc hw


/-- **A query prefix of a uniform family is uniform**, at the same grades: the words of the family
serve unchanged, the measurement `projS S` is the same at every index, and the prefix has at most
the time of the circuit. -/
theorem queryPrefix.famTimeOver {Orc : CTree.Oracle} {S₀ : GateSet (m * n * w)} {g : FTy}
    {code : g.den → S₀.G} {a : Ty} {c s T : ℕ} {A : Val a → QAdv m n w q}
    (hA : QAdv.FamTimeOver Orc S₀ code c s T A) (S : Finset (Fin m)) (j : Fin q) :
    QAdv.FamTimeOver Orc S₀ code c s T fun x => queryPrefix (A x) S j := by
  obtain ⟨W₀, ρ, P, hW, hWA⟩ := hA
  set W : Val a → List (List g.den) := W₀ with hW₀
  refine ⟨W, ρ, projS m n w S, hW, fun x => ⟨⟨fun i => ?_, (hWA x).1.2.1, rfl⟩, ?_⟩⟩
  · have := (hWA x).1.1 (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)
    simpa [QAdv.Timed.ofWords, queryPrefix] using this
  · have hT := (hWA x).2
    have hj := j.isLt
    simp only [QAdv.Timed.time, QAdv.Timed.gateTime, QAdv.Timed.ofWords, Nat.add_zero,
      mul_one] at hT ⊢
    rw [Fin.sum_univ_eq_sum_range (fun i => S₀.cost (((W x).getD i []).map code))] at hT ⊢
    have := Finset.sum_le_sum_of_subset (f := fun i => S₀.cost (((W x).getD i []).map code))
      (Finset.range_subset_range.mpr (show (j : ℕ) + 1 ≤ q + 1 by omega))
    omega

/-- **Padding a uniform family with queries keeps it uniform.** The words are truncated to the
first `j + 1` by a closed D-term, at `4 * (j + 1) + 4` more steps; each padded query adds one
unit of time. -/
theorem PRFAdvEmbed.padQ.famTimeOver {Orc : CTree.Oracle} {S₀ : GateSet (m * n * w)}
    {g : FTy} {code : g.den → S₀.G} {a : Ty} {c s T j : ℕ} {Y : Val a → QAdv m n w j}
    (hY : QAdv.FamTimeOver Orc S₀ code c s T Y) (Q : ℕ) (hj : j ≤ Q) :
    QAdv.FamTimeOver Orc S₀ code (c + 4 * (j + 1) + 4) (s + 2 * Nat.size (j + 1) + 51)
      (T + (Q - j)) fun x => PRFAdvEmbed.padQ Q hj (Y x) := by
  obtain ⟨W₀, ρ, P, hW, hWA⟩ := hY
  set W : Val a → List (List g.den) := W₀ with hW₀
  refine ⟨fun x => List.take (α := List g.den) (j + 1) (W x), ρ, P, ?_,
    fun x => ⟨⟨fun i => ?_, (hWA x).1.2.1, (hWA x).1.2.2⟩, ?_⟩⟩
  · exact (sizedTimeAdm_precomp hW (sizedTimeAdm_takeWords Orc (j + 1))).mono (by omega)
      (by omega)
  · by_cases hi : (i : ℕ) ≤ j
    · have := (hWA x).1.1 ⟨i, by omega⟩
      simpa [QAdv.Timed.ofWords, PRFAdvEmbed.padQ, hi, List.getD_eq_getElem?_getD,
        List.getElem?_take, show (i : ℕ) < j + 1 by omega] using this
    · simp [QAdv.Timed.ofWords, PRFAdvEmbed.padQ, hi, List.getD_eq_getElem?_getD,
        List.getElem?_take, GateSet.eval]
  · have hT := (hWA x).2
    simp only [QAdv.Timed.time, QAdv.Timed.gateTime, QAdv.Timed.ofWords, Nat.add_zero,
      mul_one] at hT ⊢
    rw [Fin.sum_univ_eq_sum_range
      (fun i => S₀.cost ((((W x).take (j + 1)).getD i []).map code))]
    rw [Fin.sum_univ_eq_sum_range (fun i => S₀.cost (((W x).getD i []).map code))] at hT
    have hz : ∀ i ∈ Finset.range (Q + 1), i ∉ Finset.range (j + 1) →
        S₀.cost ((((W x).take (j + 1)).getD i []).map code) = 0 := by
      intro i _ hi
      simp only [Finset.mem_range] at hi
      simp [List.getD_eq_getElem?_getD, hi, GateSet.cost]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show j + 1 ≤ Q + 1 by omega)) hz]
    have hsum : ∑ i ∈ Finset.range (j + 1),
        S₀.cost ((((W x).take (j + 1)).getD i []).map code) =
        ∑ i ∈ Finset.range (j + 1), S₀.cost (((W x).getD i []).map code) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      simp [List.getD_eq_getElem?_getD, hi]
    omega

end CatCrypt.Quantum.QROM

namespace CatCrypt.Complexity.D

open CatCrypt.Core

open Classical in
/-- The oracle that answers the queries from `d` to `r` by the map `f` and fails at every other
pair of types. -/
noncomputable def funOracle (d r : FTy) (f : d.den → r.den) : CTree.Oracle := fun d' r' x =>
  if h : d' = d ∧ r' = r then by obtain ⟨rfl, rfl⟩ := h; exact SPComp.pure (f x)
  else SPComp.fail

/-- `funOracle` answers the queries from `d` to `r` by `f`. -/
theorem funOracle_apply (d r : FTy) (f : d.den → r.den) (x : d.den) :
    funOracle d r f d r x = SPComp.pure (f x) := by
  simp [funOracle]

/-- **A free oracle of D tabulates.** At time `2` and the size of the description of the two
types, every map between finite ground types is realized over some oracle, by the term that makes
one query: a bound with classical control is relative to the oracle of D, as it is to the
reference gate set. -/
theorem exists_oracle_sizedTimeAdm : ∃ n : ℕ, ∀ (d r : FTy) (g : d.den → r.den),
    ∃ Orc : CTree.Oracle, SizedTimeAdm Orc (a := .base d) (b := .base r) n (3 + d.code + r.code)
      fun x => SPComp.pure (g x) := by
  refine ⟨2, fun d r g => ⟨funOracle d r g, ?_⟩⟩
  have h := sizedTimeAdm_ofBody (O := funOracle d r g) (a := .base d) (b := .base r) trivial
    trivial (.query d r (.var .here)) 1 (fun _ => by simp [Tm.cost, Tm.eval, Tm.interp,
      CTree.cost]) (fun x => SPComp.pure (g x)) (fun x => by
      simp only [Tm.denote, Tm.den, Tm.interp]
      exact (congrArg (fun t => SPComp.bind t fun y => SPComp.pure y)
        (funOracle_apply d r g x)).trans (SPComp.pure_bind _ _))
  exact h.mono le_rfl (by simp only [Tm.size]; omega)

end CatCrypt.Complexity.D


namespace CatCrypt.Crypto.MLKEM.PRFMLWE

open CatCrypt.Quantum.QROM CatCrypt.Complexity.HandlerCost CatCrypt.Complexity.D CatCrypt.Core

open CatCrypt.Crypto.MLKEM.PRFAuxHop (QIndAuxPrfAdv) in
/-- **`qRedEncF` as a uniform family.** If the circuits of the adversary at the coded indices
`idx y` are a uniform family over a positive `S₀`, and the words `V y` of codes for the oracle
unitaries of the reduction, of cost at most `1 + h`, are written by a closed D-term at time `cv`
and size `sv`, the circuits of the first hop are a uniform family at time `TA + Q * h`. -/
theorem qRedEncF.famTimeOver {Sd Nc SK C KS K Hash Z Φ ι : Type} {m₁ m₂ m₃ n W Q : ℕ}
    [Fintype Φ] [Nonempty Φ] [Fintype Sd] [Nonempty Sd] [DecidableEq Z] [DecidableEq Hash]
    [NeZero n] (P : MLWE_PKE_Scheme.Params) (f : MLWE_PKE_Basic.CT P.toBasic → C)
    (fCost : MLWE_PKE_Basic.CT P.toBasic → ℕ) (g : C → MLWE_PKE_Basic.CT P.toBasic)
    (gCost : C → ℕ) (eD : Sd × Nc ≃ Fin m₃) (kg : Φ → KS → MLWE_PKE_Basic.PK P.toBasic × SK)
    (kgCost : Φ → KS → ℕ) (enc : MLWE_PKE_Basic.PK P.toBasic → P.PT → (Nc → Fin n) → C)
    (encCost : MLWE_PKE_Basic.PK P.toBasic → P.PT → (Nc → Fin n) → ℕ)
    (dec : SK → C → Option P.PT) (decCost : SK → C → ℕ) (eK : (Nc → Fin n) → KS)
    (eKCost : (Nc → Fin n) → ℕ) (hpk : MLWE_PKE_Basic.PK P.toBasic → Hash)
    (hpkCost : MLWE_PKE_Basic.PK P.toBasic → ℕ) (eG : P.PT × Hash ≃ Fin m₁)
    (eJ : Z × C ≃ Fin m₂) (eKR : K × Sd ≃ Fin n) {ΩG ΩJ ΩH ΩT ΩF : Type}
    (ΦG : ΩG → Fin m₁ → Fin n) (ΦGCost : ΩG → Fin m₁ → ℕ) (ΦJ : ΩJ → Fin m₂ → Fin n)
    (ΦJCost : ΩJ → Fin m₂ → ℕ) (ΦH : ΩH → C → K) (ΦHCost : ΩH → C → ℕ)
    (ΦT : ΩT → C → Fin n) (ΦTCost : ΩT → C → ℕ) (ΦF : ΩF → Fin m₃ → Fin n)
    (ΦFCost : ΩF → Fin m₃ → ℕ)
    (B : QIndAuxPrfAdv ι m₁ m₂ m₃ n W Q (MLWE_PKE_Basic.PK P.toBasic) C K P.PT) (b : Bool)
    (prog : MLWE_PKE_Basic.PK P.toBasic → C → (C → K) → ι → QAdvT (m₁ + m₂ + m₃) n W Q)
    (progCost : MLWE_PKE_Basic.PK P.toBasic → C → (C → K) → ι → ℕ)
    (vec_addCost : P.Vec → P.Vec → ℕ) (mat_vec_mulCost : P.Mat → P.Vec → ℕ)
    (mat_transposeCost : P.Mat → ℕ) (sampleShortCost : P.Seed → ℕ)
    (ring_addCost : P.R → P.R → ℕ) (vec_dotCost : P.Vec → P.Vec → ℕ)
    (m_encodeCost : P.PT → ℕ) (msgsCost : MLWE_PKE_Basic.PK P.toBasic → ι → ℕ)
    (Orc : CTree.Oracle) (S₀ : GateSet ((m₁ + m₂ + m₃) * n * W)) (hS : S₀.Positive) {gc : FTy}
    (code : gc.den → S₀.G) {a : Ty}
    (idx : Val a → MLWE_PKE_Basic.PK P.toBasic × (ι × P.Seed × Z × ΩG × ΩJ × ΩH × ΩT × ΩF))
    {cA sA TA : ℕ}
    (hA : QAdv.FamTimeOver Orc S₀ code cA sA TA fun y =>
      (prog (idx y).1 ((CompressedPKE.mapCiphertext (MLWE_PKE_Scheme.toScheme P) f g).enc (idx y).1
        (B.msg (idx y).1 (idx y).2.1 b) (idx y).2.2.1) (ΦH (idx y).2.2.2.2.2.2.1)
        (idx y).2.1).erase)
    (V : Val a → List gc.den)
    (hV : ∀ y, S₀.eval ((V y).map code) = oracleU (m₁ + m₂ + m₃) n W
      (PRFAuxHop.auxOracleF eD kg enc dec eK hpk eG eJ eKR (ΦF (idx y).2.2.2.2.2.2.2.2) (idx y).1
        (ΦH (idx y).2.2.2.2.2.2.1) (ΦG (idx y).2.2.2.2.1) (ΦJ (idx y).2.2.2.2.2.1)
        (ΦT (idx y).2.2.2.2.2.2.2.1) (idx y).2.2.2.1))
    {h : ℕ} (hc : ∀ y, S₀.cost ((V y).map code) ≤ 1 + h) {cv sv : ℕ}
    (hw : SizedTimeAdm Orc (a := a) (b := .list (.base gc)) cv sv fun y => SPComp.pure (V y)) :
    QAdv.FamTimeOver Orc S₀ code (cA + (cv + AbsorbProg.mainCost TA (1 + h) Q + 17))
      (sA + (sv + AbsorbProg.mainSize TA (1 + h) Q + 65)) (TA + Q * h) fun y =>
      (qRedEncF.tree.timed P f fCost g gCost eD kg kgCost enc encCost dec decCost eK eKCost hpk
        hpkCost eG eJ eKR ΦG ΦGCost ΦJ ΦJCost ΦH ΦHCost ΦT ΦTCost ΦF ΦFCost B b (idx y).1
        (idx y).2 prog progCost vec_addCost mat_vec_mulCost mat_transposeCost sampleShortCost
        ring_addCost vec_dotCost m_encodeCost msgsCost).2.erase := by
  simp only [qRedEncF.tree.timed]
  exact QAdvT.famTimeOver_absorb hS hA _ V hV hc hw

open CatCrypt.Crypto.MLKEM.PRFAuxHop (QIndAuxPrfAdv) in
/-- **`qRedExtF` as a uniform family.** If the circuits of the adversary at the coded indices
`idx y` are a uniform family over a positive `S₀`, and the words `V y` of codes for the oracle
unitaries of the reduction, of cost at most `1 + h`, are written by a closed D-term at time `cv`
and size `sv`, the circuits of the second hop are a uniform family at time `TA + Q * h`. -/
theorem qRedExtF.famTimeOver {Sd Nc SK C KS K Hash Z Φ ι : Type} {m₁ m₂ m₃ n W Q : ℕ}
    [Fintype Φ] [Nonempty Φ] [Fintype Sd] [Nonempty Sd] [DecidableEq Z] [DecidableEq Hash]
    [NeZero n] (P : MLWE_PKE_Scheme.Params) (f : MLWE_PKE_Basic.CT P.toBasic → C)
    (fCost : MLWE_PKE_Basic.CT P.toBasic → ℕ) (eD : Sd × Nc ≃ Fin m₃)
    (kg : Φ → KS → MLWE_PKE_Basic.PK P.toBasic × SK) (kgCost : Φ → KS → ℕ)
    (enc : MLWE_PKE_Basic.PK P.toBasic → P.PT → (Nc → Fin n) → C)
    (encCost : MLWE_PKE_Basic.PK P.toBasic → P.PT → (Nc → Fin n) → ℕ)
    (dec : SK → C → Option P.PT) (decCost : SK → C → ℕ) (eK : (Nc → Fin n) → KS)
    (eKCost : (Nc → Fin n) → ℕ) (hpk : MLWE_PKE_Basic.PK P.toBasic → Hash)
    (hpkCost : MLWE_PKE_Basic.PK P.toBasic → ℕ) (eG : P.PT × Hash ≃ Fin m₁)
    (eJ : Z × C ≃ Fin m₂) (eKR : K × Sd ≃ Fin n) {ΩG ΩJ ΩH ΩT ΩF : Type}
    (ΦG : ΩG → Fin m₁ → Fin n) (ΦGCost : ΩG → Fin m₁ → ℕ) (ΦJ : ΩJ → Fin m₂ → Fin n)
    (ΦJCost : ΩJ → Fin m₂ → ℕ) (ΦH : ΩH → C → K) (ΦHCost : ΩH → C → ℕ)
    (ΦT : ΩT → C → Fin n) (ΦTCost : ΩT → C → ℕ) (ΦF : ΩF → Fin m₃ → Fin n)
    (ΦFCost : ΩF → Fin m₃ → ℕ)
    (B : QIndAuxPrfAdv ι m₁ m₂ m₃ n W Q (MLWE_PKE_Basic.PK P.toBasic) C K P.PT) (b : Bool)
    (prog : MLWE_PKE_Basic.PK P.toBasic → C → (C → K) → ι → QAdvT (m₁ + m₂ + m₃) n W Q)
    (progCost : MLWE_PKE_Basic.PK P.toBasic → C → (C → K) → ι → ℕ)
    (ring_addCost : P.R → P.R → ℕ) (m_encodeCost : P.PT → ℕ)
    (msgsCost : MLWE_PKE_Basic.PK P.toBasic → ι → ℕ)
    (Orc : CTree.Oracle) (S₀ : GateSet ((m₁ + m₂ + m₃) * n * W)) (hS : S₀.Positive) {gc : FTy}
    (code : gc.den → S₀.G) {a : Ty}
    (idx : Val a → (P.Mat × P.Vec × P.Vec × P.R) × (ι × Z × ΩG × ΩJ × ΩH × ΩT × ΩF))
    {cA sA TA : ℕ}
    (hA : QAdv.FamTimeOver Orc S₀ code cA sA TA fun y =>
      (prog ((idx y).1.1, (idx y).1.2.1)
        (f ((idx y).1.2.2.1, P.ring_add (idx y).1.2.2.2
          (P.m_encode (B.msg ((idx y).1.1, (idx y).1.2.1) (idx y).2.1 b))))
        (ΦH (idx y).2.2.2.2.2.1) (idx y).2.1).erase)
    (V : Val a → List gc.den)
    (hV : ∀ y, S₀.eval ((V y).map code) = oracleU (m₁ + m₂ + m₃) n W
      (PRFAuxHop.auxOracleF eD kg enc dec eK hpk eG eJ eKR (ΦF (idx y).2.2.2.2.2.2.2)
        ((idx y).1.1, (idx y).1.2.1) (ΦH (idx y).2.2.2.2.2.1) (ΦG (idx y).2.2.2.1)
        (ΦJ (idx y).2.2.2.2.1) (ΦT (idx y).2.2.2.2.2.2.1) (idx y).2.2.1))
    {h : ℕ} (hc : ∀ y, S₀.cost ((V y).map code) ≤ 1 + h) {cv sv : ℕ}
    (hw : SizedTimeAdm Orc (a := a) (b := .list (.base gc)) cv sv fun y => SPComp.pure (V y)) :
    QAdv.FamTimeOver Orc S₀ code (cA + (cv + AbsorbProg.mainCost TA (1 + h) Q + 17))
      (sA + (sv + AbsorbProg.mainSize TA (1 + h) Q + 65)) (TA + Q * h) fun y =>
      (qRedExtF.tree.timed P f fCost eD kg kgCost enc encCost dec decCost eK eKCost hpk hpkCost
        eG eJ eKR ΦG ΦGCost ΦJ ΦJCost ΦH ΦHCost ΦT ΦTCost ΦF ΦFCost B b (idx y).1 (idx y).2 prog
        progCost ring_addCost m_encodeCost msgsCost).2.erase := by
  simp only [qRedExtF.tree.timed]
  exact QAdvT.famTimeOver_absorb hS hA _ V hV hc hw

end CatCrypt.Crypto.MLKEM.PRFMLWE
