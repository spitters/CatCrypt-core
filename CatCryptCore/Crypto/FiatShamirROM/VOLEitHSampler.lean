/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHProtocol
public import CatCryptCore.Crypto.FiatShamirROM.SignerHybrid
public import CatCryptCore.ForMathlib.PMFUniform

/-!
# The ideal sampler of the seven-round VOLE-in-the-head signature

The ideal sampler of attempts of \`Params7.protocol\` draws a root, a salt, uniform leaf strings
at the hidden leaves and fresh seeds for the commitments of the hidden leaves. Its messages are
the honest messages on the leaf strings of the root with the strings at the hidden leaves
replaced by the uniform ones. When the layer is private at the witness (\`Params7.Private\`),
the messages have the distribution of the simulated messages, and the ideal sampler is
perfectly simulated. Its hidden entries carry a fresh seed, a uniform salt or a uniform
challenge that the trace does not read, which gives the class-wise key bound \`gammaCls\`.

## Main definitions

* \`Params7.Private\` — the messages with uniform strings at the hidden leaves have the
  distribution of the simulated messages
* \`Params7.idAtt\`, \`Params7.idealSampler\` — the attempt of the ideal sampler and the sampler
* \`Params7.betaCls\`, \`Params7.gammaCls\` — the guessing bound of one hidden entry of a class
  and the class-wise key bound

## Main statements

* \`Params7.idealSampler_hvzk\` — the ideal sampler is perfectly simulated at a private witness
* \`Params7.idealSampler_classes\` — its entries are in their classes
* \`Params7.idealSampler_keyBound\` — its class-wise key bound is \`gammaCls\`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

/-! ## Guessing a uniform component -/

/-- A guess from \`Q\` hits a point \`k a\` whose projection \`π (k a)\` is \`f a\`, for \`a\` drawn
from \`p\` with \`p.map f\` uniform on \`B\`, with probability at most \`1/|B|\`. -/
theorem tsum_guess_proj_le {A B Kt : Type} [Fintype B] [Nonempty B] (p : PMF A) (f : A → B)
    (hf : p.map f = PMF.uniformFintype B) (Q : PMF Kt) (k : A → Kt) (π : Kt → B)
    (hk : ∀ a, π (k a) = f a) :
    ∑' a, p a * Q (k a) ≤ (Fintype.card B : ℝ≥0∞)⁻¹ := by
  calc ∑' a, p a * Q (k a) ≤ ∑' a, p a * (Q.map π) (f a) := by
        refine tsum_le_tsum fun a => mul_le_mul' le_rfl ?_
        rw [← hk a, PMF.map_apply]
        refine le_trans (le_of_eq ?_) (le_tsum _ (k a))
        simp
    _ = ∑' b, PMF.uniformFintype B b * (Q.map π) b := by rw [PMF.tsum_mul_comp_eq_map, hf]
    _ = _ := by
        simp only [PMF.uniformFintype_apply, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- A guess from \`Q c\` hits a point \`k (c, a)\` whose projection is \`f a\`, for a uniform pair
\`(c, a)\` with \`f a\` uniform on \`B\`, with probability at most \`1/|B|\`. -/
theorem tsum_guess_prod_le {C A B Kt : Type} [Fintype C] [Nonempty C] [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (f : A → B)
    (hf : (PMF.uniformFintype A).map f = PMF.uniformFintype B)
    (Q : C → PMF Kt) (k : C × A → Kt) (π : Kt → B) (hk : ∀ c a, π (k (c, a)) = f a) :
    ∑' p, PMF.uniformFintype (C × A) p * Q p.1 (k p) ≤ (Fintype.card B : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniform_prod_eq_bind, PMF.tsum_bind_mul]
  calc _ ≤ ∑' c, PMF.uniformFintype C c * (Fintype.card B : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun c => mul_le_mul' le_rfl ?_
        rw [← PMF.tsum_mul_comp_eq_map (PMF.uniformFintype A) (Prod.mk c)
          (fun b : C × A => Q b.1 (k b))]
        exact tsum_guess_proj_le _ f hf (Q c) (fun a => k (c, a)) π (hk c)
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- One coordinate of a uniform function is uniform. -/
theorem map_uniform_eval {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    (i : ι) : (PMF.uniformFintype (ι → A)).map (fun r => r i) = PMF.uniformFintype A := by
  have h := PMF.map_uniform_comp_injective (D := ι) (I := Unit) (R := A)
    (enc := fun _ => i) (fun _ _ _ => Subsingleton.elim _ _)
  calc _ = ((PMF.uniformFintype (ι → A)).map (fun f => f ∘ fun _ : Unit => i)).map
        (Equiv.funUnique Unit A) := by rw [PMF.map_comp]; rfl
    _ = _ := by rw [h, PMF.uniformFintype_map_equiv]

/-- Exchanging two independent expectations. -/
theorem tsum_mul_tsum_comm {A B : Type} (p : PMF A) (p' : PMF B) (f : A → B → ℝ≥0∞) :
    ∑' a, p a * ∑' b, p' b * f a b = ∑' b, p' b * ∑' a, p a * f a b := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  ring

section Sampler

variable {F K : Type} [Field F] [Field K] [Algebra F K]

namespace Params7

variable (P : Params7 F K)

/-! ## Privacy of the layer and the ideal attempt -/

/-- **Privacy of the layer at the witness \`x\`.** For all hidden leaves \`i\`, leaf strings \`r\`
and challenges \`c1\`, \`ch\`, the honest messages on \`r\` with uniform strings at the hidden
leaves have the distribution of the simulated messages on the same strings. -/
def Private (x : P.R.X) : Prop :=
  ∀ (i : Hid P.L.X) (r : P.Leaves) (c1 : P.C1) (ch : P.R.Chal),
    (PMF.uniformFintype (Fin P.L.τ → P.L.Str)).map (fun h => P.msgs x c1 ch (P.fillHid i r h)) =
      (PMF.uniformFintype (Fin P.L.τ → P.L.Str)).map
        (fun h => P.simMsgs (P.R.stmt x) i c1 ch (P.fillHid i r h))

/-- The randomness of the ideal sampler: simulator randomness and fresh leaf seeds. -/
abbrev IdRand : Type := P.SimRand × (P.LeafIdx → P.B.Leaf)

/-- The leaf seeds of the ideal attempt: the fresh seeds `w` at the hidden leaves and the
seeds of the root `r` elsewhere, and the seeds of the root everywhere when no counter
passes. -/
def seedOf (hid : Option (Hid P.L.X)) (r : P.B.Root) (w : P.LeafIdx → P.B.Leaf) :
    P.LeafIdx → P.B.Leaf := fun l =>
  match hid with
  | some i => if l.2 = i l.1 then w l else P.B.leaf r l.1 l.2
  | none => P.B.leaf r l.1 l.2

/-- The leaf strings `r` with the strings `h` at the hidden leaves, and the strings `r` when
no counter passes. -/
def fillOpt (hid : Option (Hid P.L.X)) (r : P.Leaves) (h : Fin P.L.τ → P.L.Str) : P.Leaves :=
  match hid with
  | some i => P.fillHid i r h
  | none => r

/-- The messages of the ideal attempt: the honest messages on the leaf strings of the root with
the uniform strings of the randomness at the hidden leaves. -/
noncomputable def idMsgs (x : P.R.X) (q : P.IdRand) (e : P.Vals) : P.Msgs :=
  P.msgs x (P.c1Of e) (P.chOf e) (P.fillOpt (P.hidOf q.1.1 e) (P.leavesOf q.1.1) q.1.2.2)

variable (M : Type) [DecidableEq M]

/-- The ideal attempt on the statement \`y\`, the witness \`x\` and the message \`m\` at the values
\`e\` with the randomness \`q\`: the points of the messages \`idMsgs\` with the seeds \`seedOf\`,
the public entries of the hidden leaves of the root, and the signature with \`idMsgs\`. -/
noncomputable def idAtt (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals) (q : P.IdRand) :
    (P.protocol M).Attempt where
  key v := P.zKey M y m q.1.2.1 (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2) (P.idMsgs x q e) v
  key_causal v v' i h := P.entKey_causal M _ _ _ _ _ _ _ _ _ v v' i h
  key_inj v i j h := P.entKey_inj M _ _ _ _ _ _ _ _ _ v i j h
  pub _ := P.pubAt (P.hidOf q.1.1 e)
  sign v := P.sigOf q.1.1 q.1.2.1 (P.idMsgs x q e) v

/-- **The ideal sampler**: the ideal attempt with uniform randomness. -/
noncomputable def idealSampler : (P.protocol M).Sampler :=
  fun xw m e => (PMF.uniformFintype P.IdRand).map (P.idAtt M xw.1 xw.2 m e)

/-! ## Entries of an attempt -/

omit [DecidableEq M] in
/-- The point of the commitment entry of a leaf. -/
theorem zKey_leafPos (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (z : P.Msgs) (v : P.Vals) (l : P.LeafIdx) :
    P.zKey M y m s seed z v (P.leafPos l) = .inl (s, l, seed l) := by
  simp [zKey, entKey, leafPos]

omit [DecidableEq M] in
/-- The point of the digest entry. -/
theorem zKey_midPos_zero (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (z : P.Msgs) (v : P.Vals) :
    P.zKey M y m s seed z v (P.midPos 0) = P.digKey M s (P.digsOf v) := by
  simp [zKey, entKey, midPos]

omit [DecidableEq M] in
/-- The point of the entry of the first challenge. -/
theorem zKey_midPos_one (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (z : P.Msgs) (v : P.Vals) :
    P.zKey M y m s seed z v (P.midPos 1) = P.c1Key M y m s (P.comOf v) z.1 := by
  simp [zKey, entKey, midPos]

omit [DecidableEq M] in
/-- The point of the entry of the second challenge. -/
theorem zKey_midPos_two (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (z : P.Msgs) (v : P.Vals) :
    P.zKey M y m s seed z v (P.midPos 2) = P.c2Key M (P.c1Of v) z.2.1 z.2.2.1 z.2.2.2.1 := by
  simp [zKey, entKey, midPos]

omit [DecidableEq M] in
/-- The point of the entry of the third challenge at a counter. -/
theorem zKey_c3Pos (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (z : P.Msgs) (v : P.Vals) (k : Fin P.nCtr) :
    P.zKey M y m s seed z v (P.c3Pos k) = P.c3Key M (P.chOf v) z.2.2.2.2 k := by
  simp [zKey, entKey, c3Pos]

/-- The commitment entry of a leaf is public when the leaf is not hidden. -/
theorem pubAt_leafPos (h : Hid P.L.X) (l : P.LeafIdx) :
    P.pubAt (some h) (P.leafPos l) = decide (l.2 ≠ h l.1) := by
  obtain ⟨e, rfl⟩ := (Fintype.equivFin P.LeafIdx).symm.surjective l
  simp [pubAt, leafPos]

/-- The digest entry and the entries of the first two challenges are public. -/
theorem pubAt_midPos (h : Hid P.L.X) (b : Fin 3) : P.pubAt (some h) (P.midPos b) = true := by
  simp [pubAt, midPos]

/-- The entries of the third challenge are public. -/
theorem pubAt_c3Pos (h : Hid P.L.X) (k : Fin P.nCtr) : P.pubAt (some h) (P.c3Pos k) = true := by
  simp [pubAt, c3Pos]

/-- The class of a commitment entry. -/
theorem eclsOf_leafPos (l : P.LeafIdx) : P.eclsOf (P.leafPos l) = 0 := by
  simp [eclsOf, leafPos]

/-- The class of the digest entry and of the entries of the first two challenges. -/
theorem eclsOf_midPos (b : Fin 3) : P.eclsOf (P.midPos b) = ![1, 2, 3] b := by
  simp [eclsOf, midPos]

/-- The class of an entry of the third challenge. -/
theorem eclsOf_c3Pos (k : Fin P.nCtr) : P.eclsOf (P.c3Pos k) = 4 := by
  simp [eclsOf, c3Pos]

/-- Every entry is a commitment entry, the digest entry, an entry of the first two challenges
or an entry of the third challenge. -/
theorem pos_cases (i : Fin P.nEnt) :
    (∃ l, i = P.leafPos l) ∨ (∃ b, i = P.midPos b) ∨ ∃ k, i = P.c3Pos k := by
  induction i using Fin.addCases with
  | left e =>
    induction e using Fin.addCases with
    | left e => exact Or.inl ⟨(Fintype.equivFin P.LeafIdx).symm e, by simp [leafPos]⟩
    | right b => exact Or.inr (Or.inl ⟨b, rfl⟩)
  | right k => exact Or.inr (Or.inr ⟨k, rfl⟩)

omit [DecidableEq M] in
/-- The point of a public entry at the hidden leaves \`h\` reads the seeds only at the opened
leaves. -/
theorem zKey_seed_congr (y : P.R.Y) (m : M) (s : P.Salt) {seed seed' : P.LeafIdx → P.B.Leaf}
    (z : P.Msgs) (v : P.Vals) (h : Hid P.L.X)
    (hs : ∀ l : P.LeafIdx, l.2 ≠ h l.1 → seed l = seed' l) (j : Fin P.nEnt)
    (hj : P.pubAt (some h) j = true) :
    P.zKey M y m s seed z v j = P.zKey M y m s seed' z v j := by
  rcases P.pos_cases j with ⟨l, rfl⟩ | ⟨b, rfl⟩ | ⟨k, rfl⟩
  · rw [pubAt_leafPos] at hj
    rw [zKey_leafPos, zKey_leafPos, hs l (by simpa using hj)]
  · simp [zKey, entKey, midPos]
  · rw [zKey_c3Pos, zKey_c3Pos]

/-! ## The trace of the ideal attempt -/

/-- The points of the ideal attempt (unfolding lemma of `idAtt`). -/
@[simp] theorem idAtt_key (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals) (q : P.IdRand) :
    (P.idAtt M y x m e q).key =
      P.zKey M y m q.1.2.1 (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2) (P.idMsgs x q e) := rfl

/-- The public entries of the ideal attempt (unfolding lemma of `idAtt`). -/
@[simp] theorem idAtt_pub (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals) (q : P.IdRand)
    (v : P.Vals) : (P.idAtt M y x m e q).pub v = P.pubAt (P.hidOf q.1.1 e) := rfl

/-- The answer of the ideal attempt (unfolding lemma of `idAtt`). -/
@[simp] theorem idAtt_sign (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals) (q : P.IdRand) :
    (P.idAtt M y x m e q).sign = P.sigOf q.1.1 q.1.2.1 (P.idMsgs x q e) := rfl

/-- All entries are programmed, so the values of the ideal attempt are the given values. -/
theorem idAtt_vals (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals) (q : P.IdRand)
    (look : P.Key M → Option P.Ch) (e' : P.Vals) :
    (P.idAtt M y x m e q).vals look e' = e' := by
  unfold Protocol.Attempt.vals
  exact effVec_of_none _ _ (P.idAtt M y x m e q).key_causal e' fun i => rfl

/-- The trace of the ideal attempt is the view of the attempt on its root with its messages. -/
theorem trace_idAtt (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals) (q : P.IdRand) :
    (P.idAtt M y x m e q).trace e = ([], P.viewAt M y m e q.1.1 q.1.2.1 (P.idMsgs x q e)) := by
  simp only [Protocol.Attempt.trace, Protocol.Attempt.evEntries, Protocol.Attempt.pubEntries,
    Protocol.Attempt.entries, idAtt_key, idAtt_pub, idAtt_sign, viewAt]
  cases hh : P.hidOf q.1.1 e with
  | none =>
    have hs : P.selOf q.1.1 e = none := by simpa [hidOf] using hh
    simp [pubAt, sigOf, hs]
  | some h =>
    refine Prod.ext (by simp) (Prod.ext ?_ rfl)
    simp only [Bool.not_false, Bool.true_and]
    refine List.map_congr_left fun j hj => ?_
    congr 1
    refine P.zKey_seed_congr M y m _ _ e h (fun l hl => ?_) j (List.of_mem_filter hj)
    simp [seedOf, hl]

omit [DecidableEq M] in
/-- The view of the ideal attempt does not read its messages when no counter passes, so it is
the view with the uniform strings filled in at the fixed hidden leaves `hidD`. -/
theorem viewAt_idMsgs (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals) (q : P.IdRand)
    (s : P.Salt) :
    P.viewAt M y m e q.1.1 s (P.idMsgs x q e) =
      P.viewAt M y m e q.1.1 s (P.msgs x (P.c1Of e) (P.chOf e)
        (P.fillHid (P.hidD q.1.1 e) (P.leavesOf q.1.1) q.1.2.2)) := by
  rcases hh : P.hidOf q.1.1 e with _ | i <;> simp [viewAt, idMsgs, hidD, fillOpt, hh]

/-- The simulator queries no point, so its trace is its output. -/
theorem simTrace_eq (look : P.Key M → Option P.Ch) (y : P.R.Y) (m : M) (e : P.Vals)
    (s : P.SimRand) : (P.protocol M).simTrace look y m e s = ([], P.simAt M y m e s) :=
  Protocol.simTrace_of_simKey_none (G := P.protocol M) (fun _ _ => rfl) look e

/-! ## Perfect simulation -/

/-- **The ideal sampler is perfectly simulated** at a witness at which the layer is private. -/
theorem idealSampler_hvzk (x : P.R.X) (hP : P.Private x) :
    (P.protocol M).AttHVZKAt (P.idealSampler M) (P.R.stmt x, x) 0 := by
  intro m look g hg
  rw [add_zero]
  refine tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
  simp only [idealSampler, tsum_map_mul']
  calc _ ≤ ∑' q, PMF.uniformFintype P.IdRand q *
        g ([], P.viewAt M (P.R.stmt x) m e q.1.1 q.1.2.1 (P.msgs x (P.c1Of e) (P.chOf e)
          (P.fillHid (P.hidD q.1.1 e) (P.leavesOf q.1.1) q.1.2.2))) := by
        refine tsum_le_tsum fun q => mul_le_mul' le_rfl ?_
        rw [idAtt_vals, trace_idAtt, viewAt_idMsgs]
        split_ifs <;> simp
    _ = ∑' s, PMF.uniformFintype P.SimRand s *
        g ([], P.viewAt M (P.R.stmt x) m e s.1 s.2.1 (P.msgs x (P.c1Of e) (P.chOf e)
          (P.fillHid (P.hidD s.1 e) (P.leavesOf s.1) s.2.2))) :=
        (PMF.tsum_mul_comp_eq_map (PMF.uniformFintype P.IdRand) Prod.fst
          (fun s : P.SimRand => g ([], P.viewAt M (P.R.stmt x) m e s.1 s.2.1
            (P.msgs x (P.c1Of e) (P.chOf e)
              (P.fillHid (P.hidD s.1 e) (P.leavesOf s.1) s.2.2))))).trans
          (by rw [PMF.map_uniform_fst])
    _ = ∑' s, PMF.uniformFintype P.SimRand s * g ([], P.simAt M (P.R.stmt x) m e s) := by
        have hmap := PMF.map_uniform_prod_dep_congr (C := P.B.Root)
          (A := P.Salt × (Fin P.L.τ → P.L.Str)) (A' := P.Salt × (Fin P.L.τ → P.L.Str))
          (fun r (t : P.Salt × P.Msgs) =>
            (([] : List (P.Key M × P.Ch)), P.viewAt M (P.R.stmt x) m e r t.1 t.2))
          (f := fun r t => (t.1, P.msgs x (P.c1Of e) (P.chOf e)
            (P.fillHid (P.hidD r e) (P.leavesOf r) t.2)))
          (f' := fun r t => (t.1, P.simMsgs (P.R.stmt x) (P.hidD r e) (P.c1Of e) (P.chOf e)
            (P.fillHid (P.hidD r e) (P.leavesOf r) t.2)))
          (fun r => PMF.map_uniform_prod_pair_congr (f := fun s => s) (f' := fun s => s) rfl
            (hP _ _ _ _))
        exact (PMF.tsum_mul_comp_eq_map _ _ g).trans
          ((congrArg (fun p => ∑' b, p b * g b) hmap).trans (PMF.tsum_mul_comp_eq_map _ _ g).symm)
    _ = _ := by simp only [simTrace_eq]

/-- The entries of the ideal attempts are in their classes. -/
theorem idealSampler_classes (xw : P.R.Y × P.R.X) :
    (P.protocol M).AttClassesAt (P.classes M) (P.idealSampler M) xw := by
  intro m e a ha v i
  simp only [idealSampler, PMF.support_map, Set.mem_image] at ha
  obtain ⟨q, -, rfl⟩ := ha
  change P.clsOf M (P.zKey M _ _ _ _ _ v i) = P.eclsOf i
  rw [P.clsOf_eq, zKey, P.idxOf_entKey]

/-! ## The key bound -/

/-- The salt of a point: the salt of a leaf commitment, of the digest or of the first
challenge. -/
noncomputable def saltOfKey : P.Key M → P.Salt
  | .inl (s, _, _) => s
  | .inr (.inl (s, _)) => s
  | .inr (.inr (.inl (_, _, s, _, _))) => s
  | _ => Classical.arbitrary _

/-- The seed of the point of a leaf commitment. -/
noncomputable def seedOfKey : P.Key M → P.B.Leaf
  | .inl (_, _, w) => w
  | _ => Classical.arbitrary _

/-- The first challenge of the point of the second challenge. -/
noncomputable def c1OfKey : P.Key M → P.C1
  | .inr (.inr (.inr (.inl (c, _, _, _)))) => c
  | _ => Classical.arbitrary _

/-- The second challenge of the point of a third challenge. -/
noncomputable def chOfKey : P.Key M → P.R.Chal
  | .inr (.inr (.inr (.inr (ch, _, _)))) => ch
  | _ => Classical.arbitrary _

/-- The salt of a uniform randomness of the ideal sampler is uniform. -/
theorem map_uniform_salt :
    (PMF.uniformFintype P.IdRand).map (fun q => q.1.2.1) = PMF.uniformFintype P.Salt := by
  rw [PMF.map_uniform_prod_fst (fun s : P.SimRand => s.2.1),
    PMF.map_uniform_prod_snd (fun t : P.Salt × (Fin P.L.τ → P.L.Str) => t.1)]
  exact PMF.map_uniform_fst

/-- The first challenge of uniform values is uniform. -/
theorem map_uniform_c1Of :
    (PMF.uniformFintype P.Vals).map P.c1Of = PMF.uniformFintype P.C1 := by
  have h : P.c1Of = (fun c : P.Ch => c.2.1) ∘ fun v : P.Vals => v (P.midPos 1) := rfl
  rw [h, ← PMF.map_comp, map_uniform_eval,
    PMF.map_uniform_prod_snd (fun t : P.C1 × P.R.Chal × P.C3 => t.1)]
  exact PMF.map_uniform_fst

/-- The second challenge of uniform values is uniform. -/
theorem map_uniform_chOf :
    (PMF.uniformFintype P.Vals).map P.chOf = PMF.uniformFintype P.R.Chal := by
  have h : P.chOf = (fun c : P.Ch => c.2.2.1) ∘ fun v : P.Vals => v (P.midPos 2) := rfl
  rw [h, ← PMF.map_comp, map_uniform_eval,
    PMF.map_uniform_prod_snd (fun t : P.C1 × P.R.Chal × P.C3 => t.2.1),
    PMF.map_uniform_prod_snd (fun t : P.R.Chal × P.C3 => t.1)]
  exact PMF.map_uniform_fst

/-- The guess of the point of entry \`i\` of the ideal attempt: zero at a public entry, and the
probability that \`Q\` on the trace of \`guessView\` hits its point otherwise. -/
noncomputable def keyGuess (y : P.R.Y) (x : P.R.X) (m : M) (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (e : P.Vals) (q : P.IdRand)
    (i : Fin P.nEnt) : ℝ≥0∞ :=
  if (P.idAtt M y x m e q).pub ((P.idAtt M y x m e q).vals look e) i then 0 else
    Q ((P.idAtt M y x m e q).guessView look e i)
      ((P.idAtt M y x m e q).key ((P.idAtt M y x m e q).vals look e) i)

/-- The guess of the point of entry \`i\` of the ideal attempt, unfolded. -/
theorem keyGuess_eq (y : P.R.Y) (x : P.R.X) (m : M) (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (e : P.Vals) (q : P.IdRand) (i : Fin P.nEnt) :
    P.keyGuess M y x m look Q e q i =
      if P.pubAt (P.hidOf q.1.1 e) i then 0 else
        Q (if (look (P.zKey M y m q.1.2.1 (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2)
              (P.idMsgs x q e) e i)).isSome
            then ([], [], none) else ([], P.viewAt M y m e q.1.1 q.1.2.1 (P.idMsgs x q e)))
          (P.zKey M y m q.1.2.1 (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2) (P.idMsgs x q e) e i) := by
  by_cases hp : P.pubAt (P.hidOf q.1.1 e) i = true
  · simp [keyGuess, hp]
  · simp [keyGuess, Protocol.Attempt.guessView, idAtt_vals, trace_idAtt, hp]

/-- At an entry that is public whenever a counter passes, the guess is a guess from the empty
trace. -/
theorem keyGuess_le_of_pub (y : P.R.Y) (x : P.R.X) (m : M) (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (e : P.Vals) (q : P.IdRand) (i : Fin P.nEnt)
    (hi : ∀ h, P.pubAt (some h) i = true) :
    P.keyGuess M y x m look Q e q i ≤ Q ([], [], none)
      (P.zKey M y m q.1.2.1 (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2) (P.idMsgs x q e) e i) := by
  rw [keyGuess_eq]
  cases hh : P.hidOf q.1.1 e with
  | some h => simp [hi h]
  | none => simp [pubAt, viewAt, hh]

/-- At the commitment entry of a leaf, the guess hits the point with the seed of the leaf from
the empty trace, or the point with the fresh seed of the leaf from the trace, which does not
read the fresh seeds. -/
theorem keyGuess_leafPos_le (y : P.R.Y) (x : P.R.X) (m : M) (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (e : P.Vals) (q : P.IdRand) (l : P.LeafIdx) :
    P.keyGuess M y x m look Q e q (P.leafPos l) ≤
      Q ([], [], none)
        (Sum.inl (q.1.2.1, l, P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2 l) : P.Key M) +
      Q ([], P.viewAt M y m e q.1.1 q.1.2.1 (P.idMsgs x q e))
        (Sum.inl (q.1.2.1, l, q.2 l) : P.Key M) := by
  rw [keyGuess_eq, zKey_leafPos]
  split_ifs with hp hl
  · exact bot_le
  · exact le_add_right le_rfl
  · cases hh : P.hidOf q.1.1 e with
    | none =>
      have hv : P.viewAt M y m e q.1.1 q.1.2.1 (P.idMsgs x q e) = ([], none) := by
        simp [viewAt, hh]
      rw [hv]
      exact le_add_right le_rfl
    | some h =>
      have hs : P.seedOf (some h) q.1.1 q.2 l = q.2 l := by
        rw [hh, pubAt_leafPos] at hp
        simp_all [seedOf]
      rw [hs]
      exact le_add_left le_rfl

/-- The guess of the point of a commitment entry hits it with probability at most
`1/|Salt| + 1/|Leaf|`. -/
theorem entry_le_leafPos (y : P.R.Y) (x : P.R.X) (m : M) (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (l : P.LeafIdx) :
    ∑' e, PMF.uniformFintype P.Vals e * ∑' q, PMF.uniformFintype P.IdRand q *
      P.keyGuess M y x m look Q e q (P.leafPos l) ≤
      (Fintype.card P.Salt : ℝ≥0∞)⁻¹ + (Fintype.card P.B.Leaf : ℝ≥0∞)⁻¹ := by
  refine (tsum_le_tsum fun e => mul_le_mul' le_rfl ?_).trans_eq
    (show ∑' e, PMF.uniformFintype P.Vals e *
        ((Fintype.card P.Salt : ℝ≥0∞)⁻¹ + (Fintype.card P.B.Leaf : ℝ≥0∞)⁻¹) = _ by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have h0 : ∑' q, PMF.uniformFintype P.IdRand q * Q ([], [], none)
      (Sum.inl (q.1.2.1, l, P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2 l) : P.Key M) ≤
      (Fintype.card P.Salt : ℝ≥0∞)⁻¹ :=
    tsum_guess_proj_le _ (fun q => q.1.2.1) P.map_uniform_salt _ _ (P.saltOfKey M)
      fun q => by simp [saltOfKey]
  have h1 := tsum_guess_prod_le (C := P.SimRand) (A := P.LeafIdx → P.B.Leaf)
    (fun w => w l) (map_uniform_eval l)
    (fun s => Q ([], P.viewAt M y m e s.1 s.2.1 (P.msgs x (P.c1Of e) (P.chOf e)
      (P.fillHid (P.hidD s.1 e) (P.leavesOf s.1) s.2.2))))
    (fun q => (Sum.inl (q.1.2.1, l, q.2 l) : P.Key M)) (P.seedOfKey M) fun _ _ => rfl
  have h2 : ∀ q, PMF.uniformFintype P.IdRand q * P.keyGuess M y x m look Q e q (P.leafPos l) ≤
      PMF.uniformFintype P.IdRand q * Q ([], [], none)
        (Sum.inl (q.1.2.1, l, P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2 l) : P.Key M) +
      PMF.uniformFintype P.IdRand q * Q ([], P.viewAt M y m e q.1.1 q.1.2.1
        (P.msgs x (P.c1Of e) (P.chOf e) (P.fillHid (P.hidD q.1.1 e) (P.leavesOf q.1.1) q.1.2.2)))
        (Sum.inl (q.1.2.1, l, q.2 l) : P.Key M) := fun q => by
    rw [← mul_add, ← viewAt_idMsgs]
    exact mul_le_mul' le_rfl (P.keyGuess_leafPos_le M y x m look Q e q l)
  calc _ ≤ _ := tsum_le_tsum h2
    _ = _ := tsum_add
    _ ≤ _ := add_le_add h0 h1

/-- The guess of the point of the digest entry or of the entry of the first challenge hits it
with probability at most \`1/|Salt|\`. -/
theorem entry_le_salt (y : P.R.Y) (x : P.R.X) (m : M) (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (b : Fin 3) (hb : b ≠ 2) :
    ∑' e, PMF.uniformFintype P.Vals e * ∑' q, PMF.uniformFintype P.IdRand q *
      P.keyGuess M y x m look Q e q (P.midPos b) ≤ (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
  have hk : ∀ e (q : P.IdRand), P.saltOfKey M (P.zKey M y m q.1.2.1
      (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2) (P.idMsgs x q e) e (P.midPos b)) = q.1.2.1 := by
    intro e q
    fin_cases b <;> simp_all [zKey_midPos_zero, zKey_midPos_one, digKey, c1Key, saltOfKey]
  calc _ ≤ ∑' e, PMF.uniformFintype P.Vals e * (Fintype.card P.Salt : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
        calc _ ≤ ∑' q, PMF.uniformFintype P.IdRand q * Q ([], [], none)
              (P.zKey M y m q.1.2.1 (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2) (P.idMsgs x q e) e
                (P.midPos b)) :=
              tsum_le_tsum fun q => mul_le_mul' le_rfl
                (P.keyGuess_le_of_pub M y x m look Q e q _ fun h => P.pubAt_midPos h b)
          _ ≤ _ := tsum_guess_proj_le _ (fun q => q.1.2.1) P.map_uniform_salt _ _
                (P.saltOfKey M) (hk e)
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The guess of the point of an entry that is public whenever a counter passes and whose
point determines a uniform function \`f\` of the values hits it with probability at most
\`1/|B|\`. -/
theorem entry_le_vals {B : Type} [Fintype B] [Nonempty B] (y : P.R.Y) (x : P.R.X) (m : M)
    (look : P.Key M → Option P.Ch) (Q : (P.protocol M).Trace → PMF (P.Key M)) (i : Fin P.nEnt)
    (hi : ∀ h, P.pubAt (some h) i = true) (f : P.Vals → B)
    (hf : (PMF.uniformFintype P.Vals).map f = PMF.uniformFintype B) (π : P.Key M → B)
    (hk : ∀ e (q : P.IdRand), π (P.zKey M y m q.1.2.1 (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2)
      (P.idMsgs x q e) e i) = f e) :
    ∑' e, PMF.uniformFintype P.Vals e * ∑' q, PMF.uniformFintype P.IdRand q *
      P.keyGuess M y x m look Q e q i ≤ (Fintype.card B : ℝ≥0∞)⁻¹ := by
  calc _ ≤ ∑' e, PMF.uniformFintype P.Vals e * ∑' q, PMF.uniformFintype P.IdRand q *
        Q ([], [], none) (P.zKey M y m q.1.2.1 (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2)
          (P.idMsgs x q e) e i) :=
        tsum_le_tsum fun e => mul_le_mul' le_rfl (tsum_le_tsum fun q => mul_le_mul' le_rfl
          (P.keyGuess_le_of_pub M y x m look Q e q i hi))
    _ = ∑' q, PMF.uniformFintype P.IdRand q * ∑' e, PMF.uniformFintype P.Vals e *
        Q ([], [], none) (P.zKey M y m q.1.2.1 (P.seedOf (P.hidOf q.1.1 e) q.1.1 q.2)
          (P.idMsgs x q e) e i) := tsum_mul_tsum_comm _ _ _
    _ ≤ ∑' q, PMF.uniformFintype P.IdRand q * (Fintype.card B : ℝ≥0∞)⁻¹ :=
        tsum_le_tsum fun q => mul_le_mul' le_rfl (tsum_guess_proj_le _ f hf _ _ π fun e => hk e q)
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The guessing bound of one hidden entry of each class: `1/|Salt| + 1/|Leaf|` for a leaf
commitment, `1/|Salt|` for the digest and the first challenge, `1/|C1|` for the second
challenge and `1/|Chal|` for the third challenge at a counter. -/
noncomputable def betaCls : Fin 5 → ℝ≥0∞ :=
  ![(Fintype.card P.Salt : ℝ≥0∞)⁻¹ + (Fintype.card P.B.Leaf : ℝ≥0∞)⁻¹,
    (Fintype.card P.Salt : ℝ≥0∞)⁻¹,
    (Fintype.card P.Salt : ℝ≥0∞)⁻¹, (Fintype.card P.C1 : ℝ≥0∞)⁻¹,
    (Fintype.card P.R.Chal : ℝ≥0∞)⁻¹]

/-- The class-wise key bound of the ideal sampler: the number of entries of the class times
the guessing bound of the class. -/
noncomputable def gammaCls (c : Fin 5) : ℝ≥0∞ :=
  ((Finset.univ.filter fun i => P.eclsOf i = c).card : ℝ≥0∞) * P.betaCls c

/-- The guess of the point of entry \`i\` hits it with probability at most the guessing bound
of its class. -/
theorem entry_le (y : P.R.Y) (x : P.R.X) (m : M) (look : P.Key M → Option P.Ch)
    (Q : (P.protocol M).Trace → PMF (P.Key M)) (i : Fin P.nEnt) :
    ∑' e, PMF.uniformFintype P.Vals e * ∑' q, PMF.uniformFintype P.IdRand q *
      P.keyGuess M y x m look Q e q i ≤ P.betaCls (P.eclsOf i) := by
  rcases P.pos_cases i with ⟨l, rfl⟩ | ⟨b, rfl⟩ | ⟨k, rfl⟩
  · rw [eclsOf_leafPos]
    exact P.entry_le_leafPos M y x m look Q l
  · rw [eclsOf_midPos]
    fin_cases b
    · exact (P.entry_le_salt M y x m look Q 0 (by decide)).trans_eq (by simp [betaCls])
    · exact (P.entry_le_salt M y x m look Q 1 (by decide)).trans_eq (by simp [betaCls])
    · refine (P.entry_le_vals M y x m look Q _ (fun h => P.pubAt_midPos h 2) P.c1Of
        P.map_uniform_c1Of (P.c1OfKey M) fun e q => ?_).trans_eq (by simp [betaCls])
      simp [zKey_midPos_two, c2Key, c1OfKey]
  · rw [eclsOf_c3Pos]
    refine (P.entry_le_vals M y x m look Q _ (fun h => P.pubAt_c3Pos h k) P.chOf
      P.map_uniform_chOf (P.chOfKey M) fun e q => ?_).trans_eq (by simp [betaCls])
    simp [zKey_c3Pos, c3Key, chOfKey]

/-- **The class-wise key bound of the ideal sampler** is \`gammaCls\`. -/
theorem idealSampler_keyBound (xw : P.R.Y × P.R.X) :
    (P.protocol M).AttKeyBoundClsAt (P.classes M) (P.idealSampler M) xw P.gammaCls := by
  intro c m look Q
  simp only [idealSampler, tsum_map_mul']
  change ∑' e, PMF.uniformFintype P.Vals e * ∑' q, PMF.uniformFintype P.IdRand q *
      ∑ i ∈ Finset.univ.filter (fun i => P.eclsOf i = c),
        P.keyGuess M xw.1 xw.2 m look Q e q i ≤ _
  calc _ = ∑ i ∈ Finset.univ.filter (fun i => P.eclsOf i = c),
        ∑' e, PMF.uniformFintype P.Vals e * ∑' q, PMF.uniformFintype P.IdRand q *
          P.keyGuess M xw.1 xw.2 m look Q e q i := by
        rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        refine tsum_congr fun e => ?_
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
        simp only [Finset.mul_sum]
    _ ≤ (Finset.univ.filter (fun i => P.eclsOf i = c)).card • P.betaCls c :=
        Finset.sum_le_card_nsmul _ _ _ fun i hi => by
          have h := P.entry_le M xw.1 xw.2 m look Q i
          rwa [(Finset.mem_filter.1 hi).2] at h
    _ = _ := by rw [nsmul_eq_mul]; rfl

end Params7

end Sampler

end CatCrypt.Crypto.FiatShamirROM.VOLEitH
