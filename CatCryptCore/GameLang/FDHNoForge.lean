/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHFindCond
public import CatCryptCore.GameLang.FDHRunAll
public import CatCryptCore.GameLang.Pass.Success

/-!
# FDH game 16 to game 17: the forgery test that never fires

CryptoVerif's `simplify` from game 16 to game 17 of the trace of `fdh.ocv` removes the body of
`OT`. In game 16, `OT` looks up the hash query `u` of its message (`5 = 2[u]`), then a signing
query `w` that took the first branch of `OS` at `u` (`24[w]` defined, `16[w] = u`), and when its
signature is the preimage `22[u]` it looks up the signing queries of its message (`5 = 3[w']`),
raising `forge` when there is none. The signing query `w` itself is one: `OS` defines `24[w]`
only in the branch where `3[w] = 2[16[w]]`, so the inner `find` never takes its else branch, and
every path of `OT` yields.

The invariant behind it is over the arrays and the instances already called (`fdhCvNoForgeInv`):
a defined `24[w]` comes with `16[w]` defined and `3[w] = 2[16[w]]`, and the arrays `2` and `24`
are defined only at instances of `OH` and `OS` already called, so a later call of `OH` does not
overwrite a value `2[u]` that the first part reads. Calls keep it (`fdhCvG₁₆_keep`), and the
realization from a simulation of the calls is stated with an invariant that reads the used
instances (`Pkg.indist_mapBody_used`).

## Main results

* `Pkg.indist_mapBody_used`, `used_update_self` — realization from a simulation of the calls on
  an invariant of the states and the used instances.
* `fdhCv_eq_bitstring_true`, `fdhCv_eq_idx_true` — true equality tests compare equal values.
* `fdhCvOT₁₆With`, `fdhCvG₁₆With_inst` — the body of `OT` in game 16, and the instances of game 16
  with any body of `OT` (`fdhCvG₁₆With`, from the trace import).
* `fdhCvOSInvAt`, `fdhCvG₁₆With_callProg_OS` — a call of `OS` defines `24` only where
  `3 = 2[16]`.
* `fdhCvNoForgeInv`, `fdhCvG₁₆_keep` — the invariant and its preservation by the calls.
* `fdhCvOT₁₆_sim`, `fdhCvG₁₆_indist_G₁₆Y` — the forgery event is never raised.
* `fdhCvOT₁₆Y_sim`, `fdhCvG₁₆Y_indist_G₁₇` — the remaining body of `OT` runs as `yield`.
* `fdhCvG₁₆_indist_G₁₇` — games 16 and 17 realize each other with bound `0`.
* `fdhCvG₉_indist_G₁₃`, `fdhCvG₁₄_indist_G₁₈` — the runs of transitions around the crypto
  step `ow(f)` at every instance.
* `fdhCvG₁₄_forge` — from game 14 on, `forge` has probability `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Realization from a simulation of the calls, on an invariant that reads the used
instances.** As `Pkg.indist_mapBody`, with the invariant a property of the state of the
denotation and of the instances already called: it holds initially, before any call, and an
answered call at an unused instance keeps it once that instance is marked used. -/
theorem Pkg.indist_mapBody_used (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (F : Mem S → Mem S)
    (Inv : DenSt S → ((o : I.Orc) → I.Idx o → Bool) → Prop)
    (h0 : Inv G.initSt fun _ _ => false) (hF0 : F G.initMem = G.initMem)
    (hguard : ∀ st used, Inv st used → ∀ o ĩ vs,
      G.guardOk ρ (F st.mem) st.avail o ĩ vs = G.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st used o i a r, Inv st used → used o i = false →
      ((G.den ρ enc).body st o i a).Returns r →
      Inv r.1 (Function.update used o (Function.update (used o) i true)))
    (hstep : ∀ (st : DenSt S) used (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st used →
      used o i = false → G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, [])) :
    Indist (G.game ρ enc).sys ((G.mapBody T).game ρ enc).sys fun _ _ => 0 := by
  refine CvGame.indist_of_map_conf (fun c => Inv c.st.1 c.used)
    (fun s => (({ s.1 with mem := F s.1.mem } : DenSt S), s.2)) h0 ?_ ?_ ?_ ?_ ?_
  · change (({ G.initSt with mem := F G.initMem } : DenSt S), ()) = ((G.mapBody T).initSt, ())
    rw [hF0]
    rfl
  · intro c o i _
    change ((G.mapBody T).inst? ρ c.st.1.avail o (enc.idx o i)).isSome =
      (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome
    rw [Pkg.inst?_mapBody, Option.isSome_map]
  · intro c a hc hb r hr
    rw [PMF.support_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact hkeep _ _ _ _ _ _ hc (Pkg.game_unblocked ρ enc hb).1
      (OracleAdv.returns_of_mem_support_run _ _ _ _ hy)
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ a hc hb
    have hu := (Pkg.game_unblocked ρ enc hb).1
    have h := Pkg.den_body_mapBody ρ enc G T F F id st a.1 a.2.1 a.2.2 rfl
      fun ι xs b hi => hstep st used a.1 a.2.1 a.2.2 ι xs b hc hu hi
    change PMF.map _ (PMF.map _ _) = PMF.map _ _
    rw [PMF.map_comp]
    exact h
  · intro c o i a hc
    change (G.mapBody T).guardOk ρ (F c.st.1.mem) c.st.1.avail o (enc.idx o i) (enc.arg o a) =
      G.guardOk ρ c.st.1.mem c.st.1.avail o (enc.idx o i) (enc.arg o a)
    rw [Pkg.guardOk_mapBody, hguard _ _ hc]

/-- Marking an instance used marks it used. -/
theorem used_update_self (used : (o : I.Orc) → I.Idx o → Bool) (o : I.Orc) (i : I.Idx o) :
    Function.update used o (Function.update (used o) i true) o i = true := by
  simp

end CatCrypt.GameLang

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- The body of `OT` in game 16, with the else body `k` of its innermost `find` over the arguments
of `OS`. -/
def fdhCvOT₁₆With (k : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]])
      (.find
        (.cons [(27, 1)] [(24, [.var 27 []]), (16, [.var 27 []])]
          (.app FdhCvFn.eq_idx [.var 20 [], .var 16 [.var 27 []]])
          (.ite (.app FdhCvFn.eq_D [.var 6 [], .var 22 [.var 20 []]])
            (.find
              (.cons [(7, 1)] [(3, [.var 7 []])]
                (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
              k)
            .yield)
          .nil)
        .yield)
      .nil)
    .yield

/-- The body of `OT` in game 16. -/
def fdhCvOT₁₆ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  fdhCvOT₁₆With P (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield)

/-- The body of `OT` in game 16 with the forgery event replaced by `yield`: every path yields. -/
def fdhCvOT₁₆Y : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) := fdhCvOT₁₆With P .yield

/-- The body of `OH` in game 16. -/
def fdhCvOH₁₆ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find
    (.cons [(13, 0)] [(22, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
      (.app FdhCvFn.eq_bitstring [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
      (.ret [.app FdhCvFn.f' [.app FdhCvFn.pkgen' [.var 1 []], .var 22 [.var 13 [.idx 0]]]] 2)
      (.cons [(10, 1)] [(21, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
        (.app FdhCvFn.eq_bitstring [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
        (.ret [.app FdhCvFn.f' [.app FdhCvFn.pkgen' [.var 1 []], .var 21 [.var 10 [.idx 0]]]] 2)
        .nil))
    (.sample 22 FdhCvTy.D
      (.ret [.app FdhCvFn.f' [.app FdhCvFn.pkgen' [.var 1 []], .var 22 [.idx 0]]] 2))

/-- The first branch of the `find` of `OS` in game 16, after its index: `24 <- cst_bool` and the
preimage `22[16]` returned. -/
def fdhCvOS₁₆Br : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 24 (.app FdhCvFn.cst_bool []) (.ret [.var 22 [.var 16 [.idx 1]]] 3)

/-- The branches of the `find` of `OS` in game 16. -/
def fdhCvOS₁₆Brs : Branches (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .cons [(16, 0)] [(22, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
    (.app FdhCvFn.eq_bitstring [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
    (fdhCvOS₁₆Br P)
    (.cons [(15, 1)] [(21, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
      (.app FdhCvFn.eq_bitstring [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
      (.ret [.var 21 [.var 15 [.idx 1]]] 3)
      .nil)

/-- The body of `OS` in game 16. -/
def fdhCvOS₁₆ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find (fdhCvOS₁₆Brs P) (.sample 21 FdhCvTy.D (.ret [.var 21 [.idx 1]] 3))

/-- Game 16 with the forgery event replaced by `yield` is game 16 with its bodies mapped. -/
theorem fdhCvG₁₆_mapBody (qH qS : ℕ) :
    (fdhCvG₁₆ P qH qS).mapBody (Body.replaceEq (fdhCvOT₁₆ P) (fdhCvOT₁₆Y P)) =
      fdhCvG₁₆With P qH qS (fdhCvOT₁₆Y P) := by
  simp [fdhCvG₁₆With, fdhCvG₁₆, Pkg.mapBody, OSet.mapBody, Body.replaceEq, fdhCvOT₁₆,
    fdhCvOT₁₆Y, fdhCvOT₁₆With]

/-- Game 16 with the forgery event replaced by `yield` is well formed. -/
theorem fdhCvG₁₆Y_wfB (qH qS : ℕ) : (fdhCvG₁₆With P qH qS (fdhCvOT₁₆Y P)).wfB = true := by
  wfB_closed (fdhCvG₁₆With fdhCvPrims₀ 0 0 (fdhCvOT₁₆Y fdhCvPrims₀)) via fdhCvSigMap P,
    (fun o : FdhCvOrc => o)

/-- The return of `Ogen` makes the oracles `OH`, `OS` and `OT` of game 16 available at no
replication index. -/
theorem fdhCvG₁₆With_siteCtx_cur (qH qS : ℕ) (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    ((fdhCvG₁₆With P qH qS b).siteCtx 1).map Ctx.cur = some [] := rfl

/-- The last element of a drop of a one-element list is its element. -/
theorem fdhCv_drop_singleton {k x v : ℕ} (h : List.drop k [x] = [v]) : v = x := by
  cases k with
  | zero => simpa using h.symm
  | succ k => simp at h

variable {P} in
/-- **The instances of game 16**, with any body of `OT`: at a state of the invariant of the
denotation, an instance of `Ogen` or of `OT` has no replication index, and one of `OH` or `OS` the
index `0` or `1` at the value its index list ends with. -/
theorem fdhCvG₁₆With_inst (ρ : ParamVal) (qH qS : ℕ)
    {bT : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))} {st : DenSt (fdhCvSig P)}
    (hst : (fdhCvG₁₆With P qH qS bT).DenInv st) {o : FdhCvOrc} {ĩ : List ℕ} {ι : IdxEnv}
    {xs : List (Var × (fdhCvSig P).Ty)} {b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))}
    (h : (fdhCvG₁₆With P qH qS bT).inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    (o = .Ogen ∧ ι = [] ∧ xs = [] ∧
      b = .sample 1 FdhCvTy.seed (.ret [.app FdhCvFn.pkgen' [.var 1 []]] 1)) ∨
    (o = .OT ∧ ι = [] ∧ xs = [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] ∧ b = bT) ∨
    (o = .OH ∧ ∃ k v, ĩ.drop k = [v] ∧ ι = [(0, v)] ∧ xs = [(2, FdhCvTy.bitstring)] ∧
      b = fdhCvOH₁₆ P) ∨
    (o = .OS ∧ ∃ k v, ĩ.drop k = [v] ∧ ι = [(1, v)] ∧ xs = [(3, FdhCvTy.bitstring)] ∧
      b = fdhCvOS₁₆ P) := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav, Q, hQ, hinst⟩ := hf
  rcases sp with ⟨_ | n, pre⟩
  · obtain rfl := hst.initAvail _ _ hav
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    simp [fdhCvG₁₆With, OSet.inst?] at hinst
    obtain ⟨⟨rfl, -⟩, rfl, rfl, rfl⟩ := hinst
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨c, hc, hcur, -⟩ := hst.site n pre ι0 hav
    simp only [Pkg.oset?, fdhCvG₁₆With, List.find?_cons, List.find?_nil] at hQ
    by_cases hn : n = 1
    · subst hn
      simp only [BEq.rfl, Option.map_some, Option.some.injEq] at hQ
      subst hQ
      have hc1 := fdhCvG₁₆With_siteCtx_cur P qH qS bT
      rw [hc] at hc1
      simp only [Option.map_some, Option.some.injEq] at hc1
      rw [hc1, List.map_eq_nil_iff] at hcur
      subst hcur
      generalize hl : List.drop pre.length ĩ = l at hinst
      rcases l with _ | ⟨v, l⟩
      · simp [OSet.inst?] at hinst
        obtain ⟨⟨rfl, -⟩, rfl, rfl, rfl⟩ := hinst
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      · simp [OSet.inst?] at hinst
        rcases hinst with ⟨-, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ | ⟨-, -, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, _, v, hl, rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, _, v, hl, rfl, rfl, rfl⟩))
    · simp [show (1 == n) = false from by simpa using Ne.symm hn] at hQ

variable {P} in
/-- The bitstring read off a value: its element at the type `bitstring`, the default bitstring at
another type. -/
noncomputable def fdhCvRdM (v : Val (fdhCvSig P)) : P.bitstring :=
  ((fdhCvPrim P).get? FdhCvTy.bitstring v).getD (default : P.bitstring)

variable {P} in
/-- The two Boolean values of the import are told apart by their element. -/
theorem fdhCv_boolVal_inj {b c : Bool}
    (h : (fdhCvSig P).boolVal b = (fdhCvSig P).boolVal c) : b = c :=
  eq_of_heq (Sigma.mk.inj h).2

variable {P} in
/-- The equality test of bitstrings at every pair of values is the test of the bitstrings read. -/
theorem fdhCv_interp_eq_bitstring_rd (a b : Val (fdhCvSig P)) :
    (fdhCvSig P).interp FdhCvFn.eq_bitstring [a, b] =
      (fdhCvSig P).boolVal (decide (fdhCvRdM a = fdhCvRdM b)) :=
  (fdhCvPrim P).toCvSigTot_interp₂ FdhCvFn.eq_bitstring FdhCvTy.bitstring FdhCvTy.bitstring
    (fun (x y : P.bitstring) => decide (x = y)) rfl HEq.rfl a b

variable {P} in
/-- **A true equality test of bitstrings compares values that read as equal bitstrings.** -/
theorem fdhCv_eq_bitstring_true {a b : Val (fdhCvSig P)}
    (h : (fdhCvSig P).interp FdhCvFn.eq_bitstring [a, b] = (fdhCvSig P).boolVal true) :
    fdhCvRdM a = fdhCvRdM b := by
  rw [fdhCv_interp_eq_bitstring_rd] at h
  exact of_decide_eq_true (fdhCv_boolVal_inj h)

variable {P} in
/-- The index read off a value: its element at the type `idx`, `0` at another type. -/
noncomputable def fdhCvRdI (v : Val (fdhCvSig P)) : ℕ :=
  ((fdhCvPrim P).get? FdhCvTy.idx v).getD (0 : ℕ)

variable {P} in
/-- The index read off a value is `valIdx`. -/
theorem fdhCvRdI_eq_valIdx (b : Val (fdhCvSig P)) : fdhCvRdI b = (fdhCvSig P).valIdx b := by
  unfold fdhCvRdI
  obtain ⟨t, x⟩ := b
  by_cases h : t = FdhCvTy.idx
  · subst h
    rfl
  · have h1 : (fdhCvPrim P).get? FdhCvTy.idx ⟨t, x⟩ = none := by
      simp only [PrimSig.get?]
      exact dite_eq_right h
    have h2 : (fdhCvSig P).valIdx ⟨t, x⟩ = 0 := by
      simp only [CvSig.valIdx]
      exact dite_eq_right h
    exact (congrArg (fun o : Option ℕ => o.getD 0) h1).trans h2.symm

variable {P} in
/-- **A true equality test of an index value against a value reads the index from the value.** -/
theorem fdhCv_eq_idx_true {u : ℕ} {b : Val (fdhCvSig P)}
    (h : (fdhCvSig P).interp FdhCvFn.eq_idx [(fdhCvSig P).idxVal u, b] =
      (fdhCvSig P).boolVal true) :
    (fdhCvSig P).valIdx b = u := by
  have h' : (fdhCvSig P).interp FdhCvFn.eq_idx [(fdhCvSig P).idxVal u, b] =
      (fdhCvSig P).boolVal
        (decide (fdhCvRdI ((fdhCvSig P).idxVal u) = fdhCvRdI b)) :=
    (fdhCvPrim P).toCvSigTot_interp₂ FdhCvFn.eq_idx FdhCvTy.idx FdhCvTy.idx
      (fun (x y : ℕ) => decide (x = y)) rfl HEq.rfl ((fdhCvSig P).idxVal u) b
  have h'' := of_decide_eq_true (fdhCv_boolVal_inj (h'.symm.trans h))
  rw [fdhCvRdI_eq_valIdx, fdhCvRdI_eq_valIdx, CvSig.valIdx_idxVal] at h''
  exact h''.symm

variable {P} in
/-- The property of a memory that the first part of the invariant asks at the index `w` of `OS`:
a defined `24[w]` comes with `16[w]` defined and `3[w]` defined and read as the bitstring of
`2[16[w]]`. -/
def fdhCvOSInvAt (m : Mem (fdhCvSig P)) (w : ℕ) : Prop :=
  (m.arr 24 [w]).isSome → ∃ v, m.arr 16 [w] = some v ∧ (m.arr 3 [w]).isSome ∧
    (m.arr 3 [w]).map fdhCvRdM = (m.arr 2 [(fdhCvSig P).valIdx v]).map fdhCvRdM

variable {P} in
/-- **A call of `OS` defines `24` only in its first branch**: from a memory where `24[w]` is
undefined, a call of `OS` at `w` ends at a memory where a defined `24[w]` comes with `16[w]`
defined and `3[w]` equal to `2[16[w]]`. -/
theorem fdhCvG₁₆With_callProg_OS (ρ : ParamVal) (qH qS : ℕ)
    (bT : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) (started : Bool) (w : ℕ)
    (a : Val (fdhCvSig P)) (s : HSt (fdhCvSig P)) (h24 : s.1.arr 24 [w] = none)
    {out : Out (fdhCvSig P)} {s' : HSt (fdhCvSig P)}
    (hx : (Prog.run (memH ρ) ((fdhCvG₁₆With P qH qS bT).callProg ρ started [(1, w)]
      [(3, FdhCvTy.bitstring)] [a] (fdhCvOS₁₆ P)) s).Returns (out, s')) :
    fdhCvOSInvAt s'.1 w := by
  have hsafe : Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => fdhCvOSInvAt s'.1 w)
      ((fdhCvG₁₆With P qH qS bT).callProg ρ started [(1, w)] [(3, FdhCvTy.bitstring)] [a]
        (fdhCvOS₁₆ P)) s := by
    unfold Pkg.callProg
    refine Prog.Safe.bind _ _ _ (mid := fun _ s₀ => s₀ = s) ?_ fun _ s₀ hs₀ => ?_
    · cases started
      · exact rfl
      · exact rfl
    subst hs₀
    refine ⟨trivial, fun r₀ hr₀ => ?_⟩
    have e₀ := memH_write_eq ρ hr₀
    simp only [fdhCvOS₁₆, Body.lower]
    refine ⟨trivial, fun r₁ hr₁ => ?_⟩
    obtain ⟨o, ho, e₁⟩ := memH_find_eq ρ hr₁
    have hv : IdxEnv.vals [(1, w)] = [w] := rfl
    rw [hv] at e₀
    have hm₁ : r₀.2.1.arr 24 [w] = none := by
      rw [e₀]
      simp [Mem.write, h24]
    rw [e₁]
    have none24 : ∀ m : Mem (fdhCvSig P), m.arr 24 [w] = none → fdhCvOSInvAt m w :=
      fun m hm h => by simp [hm] at h
    cases o with
    | none =>
      refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ⟨trivial, fun r'' hr'' => ?_⟩⟩⟩
      refine none24 _ ?_
      obtain rfl := memH_read_eq ρ hr''
      rw [memH_write_eq ρ hr', memH_sample_eq ρ hr]
      simp [Mem.write, hm₁]
    | some jv =>
      obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ ho
      have hc := FindQ.mem_cands_of_mem_support ρ _ _ _ ho
      have ht := FindQ.mem_tuples_of_mem_cands ρ _ hc hbr
      obtain ⟨_ | _ | j, vs⟩ := jv
      · simp only [Branches.query, fdhCvOS₁₆Brs, List.getElem?_cons_zero,
          Option.some.injEq] at hbr
        subst hbr
        simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
          List.mem_singleton] at ht
        obtain ⟨u, hu, -, rfl⟩ := ht
        refine ⟨trivial, fun r hr => ?_⟩
        simp only [Branches.lowerAt, fdhCvOS₁₆Brs, fdhCvOS₁₆Br, Body.lower]
        refine ⟨trivial, fun r' hr' => ⟨trivial, fun r'' hr'' => ⟨trivial, fun r''' hr''' => ?_⟩⟩⟩
        obtain rfl := memH_read_eq ρ hr'''
        obtain rfl := memH_read_eq ρ hr'
        have e := memH_write_eq ρ hr
        have e' := memH_write_eq ρ hr''
        change fdhCvOSInvAt r''.2.1 w
        rw [e']
        dsimp only
        rw [e]
        dsimp only
        rw [e₀]
        simp only [FindBr.holds, e₀] at hh
        simp [Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals, IdxEnv.get,
          Branches.vars, Branches.query, fdhCvOS₁₆Brs, fdhCvOSInvAt] at hh ⊢
        obtain ⟨⟨-, h2⟩, heq⟩ := hh
        obtain ⟨v, hv2⟩ := Option.isSome_iff_exists.1 h2
        rw [hv2] at heq ⊢
        exact ⟨v.1, v.2, rfl, (fdhCv_eq_bitstring_true heq).symm⟩
      · refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
        obtain rfl := memH_read_eq ρ hr'
        refine none24 _ ?_
        rw [memH_write_eq ρ hr, Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun h => ?_)]
        · exact hm₁
        · obtain ⟨b, hb, e⟩ := List.mem_map.1 h
          obtain ⟨u, hu, hbu⟩ := mem_findBind hb
          simp [Branches.vars, Branches.query, fdhCvOS₁₆Brs] at hu
          subst hu
          rw [e] at hbu
          simp at hbu
      · exact absurd hbr (by simp [Branches.query, fdhCvOS₁₆Brs])
  exact Prog.returns_of_safe _ _ hsafe hx

variable {P} in
/-- **The bodies of `OT` in game 16 and with the forgery event replaced simulate each other**, from
a memory where every defined `24[w]` comes with `16[w]` defined and `3[w] = 2[16[w]]`: when the
test of `OT` is reached at the hash query `u` and the signing query `w`, the innermost `find`
over the arguments of `OS` holds at `w`, so it never takes its else branch. -/
theorem fdhCvOT₁₆_sim (ρ : ParamVal) (s : HSt (fdhCvSig P)) (hs : ∀ w, fdhCvOSInvAt s.1 w) :
    Sim ρ id id ((fdhCvOT₁₆ P).lower ρ []) ((fdhCvOT₁₆Y P).lower ρ []) s s := by
  simp only [fdhCvOT₁₆, fdhCvOT₁₆Y, fdhCvOT₁₆With, Body.lower]
  refine sim_find rfl fun r hr => ?_
  cases r with
  | none => rfl
  | some jv =>
    obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    have hc := FindQ.mem_cands_of_mem_support ρ _ _ _ hr
    have ht := FindQ.mem_tuples_of_mem_cands ρ _ hc hbr
    obtain ⟨_ | j, vs⟩ := jv
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
        List.mem_singleton] at ht
      obtain ⟨u, hu, -, rfl⟩ := ht
      refine sim_write ?_
      simp only [Branches.lowerAt, Body.lower]
      refine sim_find rfl fun r₂ hr₂ => ?_
      cases r₂ with
      | none => rfl
      | some jv₂ =>
        obtain ⟨br₂, hbr₂, hh₂⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr₂
        have hc₂ := FindQ.mem_cands_of_mem_support ρ _ _ _ hr₂
        have ht₂ := FindQ.mem_tuples_of_mem_cands ρ _ hc₂ hbr₂
        obtain ⟨_ | j₂, vs₂⟩ := jv₂
        · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr₂
          subst hbr₂
          simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
            List.mem_singleton] at ht₂
          obtain ⟨w, hw, -, rfl⟩ := ht₂
          refine sim_write ?_
          simp only [Branches.lowerAt, Body.lower]
          refine sim_read rfl ?_
          split
          · refine sim_find rfl fun r₃ hr₃ => ?_
            cases r₃ with
            | none =>
              exfalso
              refine FindQ.none_not_mem_support ρ _ _ _ (jv := (0, [w])) ?_ (br := ([(7, 1)],
                [(3, [.var 7 []])], .app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]))
                rfl ?_ hr₃
              · simp [FindQ.cands, Branches.query, tuples, hw]
              · simp [Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
                  FindBr.holds, Branches.vars, Branches.query] at hh hh₂ ⊢
                obtain ⟨⟨h24, -⟩, hidx⟩ := hh₂
                obtain ⟨v₀, h16, h3, h32⟩ := hs w h24
                rw [h16] at hidx
                have hv₀ : (fdhCvSig P).valIdx v₀ = u := fdhCv_eq_idx_true hidx
                rw [hv₀] at h32
                refine ⟨h3, ?_⟩
                obtain ⟨x3, hx3⟩ := Option.isSome_iff_exists.1 h3
                obtain ⟨x2, hx2⟩ := Option.isSome_iff_exists.1 hh.1.2
                rw [hx3, hx2, Option.map_some, Option.map_some, Option.some.injEq] at h32
                have h5 := hh.2
                rw [hx2, Option.getD_some, fdhCv_interp_eq_bitstring_rd] at h5
                rw [hx3, Option.getD_some, fdhCv_interp_eq_bitstring_rd, h32]
                exact h5
            | some jv₃ => rfl
          · rfl
        · exact absurd hbr₂ (by simp [Branches.query])
    · exact absurd hbr (by simp [Branches.query])

/-- The encodings of the interface give each declaration of game 16, with any body of `OT`, its
arguments. -/
theorem fdhCvG₁₆With_argsSized (qH qS : ℕ) (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₆With P qH qS b) := by
  intro o xs b' h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₆With, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- **The invariant of game 16**: the invariant of the denotation; every defined `24[w]` comes
with `16[w]` defined and `3[w] = 2[16[w]]`; and the arrays `2` and `24` are defined only at the
indices of instances of `OH` and `OS` already called. -/
def fdhCvNoForgeInv (qH qS : ℕ) (st : DenSt (fdhCvSig P))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool) : Prop :=
  (fdhCvG₁₆ P qH qS).DenInv st ∧ (∀ w, fdhCvOSInvAt st.mem w) ∧
    (∀ v, (st.mem.arr 2 [v]).isSome →
      ∃ i : Fin qH, i.val = v ∧ used FdhCvOrc.OH i = true) ∧
    (∀ w, (st.mem.arr 24 [w]).isSome →
      ∃ i : Fin qS, i.val = w ∧ used FdhCvOrc.OS i = true)

/-- **The calls of game 16 keep its invariant.** `Ogen` and `OT` write none of the arrays it
reads; `OH` at `v` writes `2[v]`, which was undefined since the instance was not used, so no
defined `24[w]` reads it; `OS` at `w` writes `3[w]`, `16[w]` and `24[w]`, and defines `24[w]`
only in its first branch, where `3[w] = 2[16[w]]` (`fdhCvG₁₆With_callProg_OS`). -/
theorem fdhCvG₁₆_keep (ρ : ParamVal) (qH qS : ℕ) (st : DenSt (fdhCvSig P))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o) (a : fdhCvArg P o)
    (r : DenSt (fdhCvSig P) × CvRet ((fdhCvIface P qH qS).Res o) × List (fdhCvIface P qH qS).Ev)
    (hst : fdhCvNoForgeInv P qH qS st used) (hu : used o i = false)
    (hr : (((fdhCvG₁₆ P qH qS).den ρ (fdhCvEnc P qH qS)).body st o i a).Returns r) :
    fdhCvNoForgeInv P qH qS r.1 (Function.update used o (Function.update (used o) i true)) := by
  obtain ⟨hden, h1, h2, h3⟩ := hst
  have hden' := Pkg.den_body_inv ρ (Pkg.wfB_sound _ (fdhCvG₁₆_wfB P qH qS))
    ImpSig.wellSized_empty (fdhCvG₁₆With_argsSized P qH qS (fdhCvOT₁₆ P)) hden o i a r hr
  simp only [Pkg.den] at hr
  split at hr
  · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    refine ⟨hden', h1, fun v hv => ?_, fun w hw => ?_⟩
    · obtain ⟨j, hj, hj'⟩ := h2 v hv
      exact ⟨j, hj, used_update_of hj'⟩
    · obtain ⟨j, hj, hj'⟩ := h3 w hw
      exact ⟨j, hj, used_update_of hj'⟩
  · rename_i ι xs b h
    obtain ⟨⟨out, s'⟩, hx, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    refine ⟨hden', ?_⟩
    change (∀ w, fdhCvOSInvAt s'.1 w) ∧
      (∀ v, (s'.1.arr 2 [v]).isSome → ∃ j : Fin qH, j.val = v ∧
        Function.update used o (Function.update (used o) i true) FdhCvOrc.OH j = true) ∧
      (∀ w, (s'.1.arr 24 [w]).isSome → ∃ j : Fin qS, j.val = w ∧
        Function.update used o (Function.update (used o) i true) FdhCvOrc.OS j = true)
    have hcall : ∀ y, y ∉ xs.map Prod.fst → y ∉ b.defs → s'.1.arr y = st.mem.arr y :=
      fun y hy hb => Pkg.callProg_arr ρ y _ _ ι xs _ b (by simp [fdhCvG₁₆, fdhCvG₁₆With]) hy hb _ hx
    have hat := Pkg.callProg_writes_at ρ _ rfl _ ι xs _ b _ hx
    have hmono : ∀ (o' : FdhCvOrc) (j : (fdhCvIface P qH qS).Idx o'), used o' j = true →
        Function.update used o (Function.update (used o) i true) o' j = true :=
      fun _ _ hj => used_update_of hj
    have hrest : s'.1.arr 2 = st.mem.arr 2 → s'.1.arr 24 = st.mem.arr 24 →
        (∀ v, (s'.1.arr 2 [v]).isSome → ∃ j : Fin qH, j.val = v ∧
          Function.update used o (Function.update (used o) i true) FdhCvOrc.OH j = true) ∧
        (∀ w, (s'.1.arr 24 [w]).isSome → ∃ j : Fin qS, j.val = w ∧
          Function.update used o (Function.update (used o) i true) FdhCvOrc.OS j = true) :=
      fun e2 e24 => ⟨fun v hv => by
          rw [e2] at hv
          obtain ⟨j, hj, hj'⟩ := h2 v hv
          exact ⟨j, hj, hmono _ _ hj'⟩,
        fun w hw => by
          rw [e24] at hw
          obtain ⟨j, hj, hj'⟩ := h3 w hw
          exact ⟨j, hj, hmono _ _ hj'⟩⟩
    rcases fdhCvG₁₆With_inst ρ qH qS hden h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, k, v, hk, rfl, rfl, rfl⟩ | ⟨rfl, k, v, hk, rfl, rfl, rfl⟩
    · have e : ∀ y, y ≠ 1 → s'.1.arr y = st.mem.arr y := fun y hy =>
        hcall y (by simp) (by simp [Body.defs, hy])
      refine ⟨fun w => ?_, hrest (e 2 (by decide)) (e 24 (by decide))⟩
      unfold fdhCvOSInvAt
      rw [e 2 (by decide), e 3 (by decide), e 16 (by decide), e 24 (by decide)]
      exact h1 w
    · have e : ∀ y, y ≠ 5 → y ≠ 6 → y ≠ 20 → y ≠ 27 → y ≠ 7 → s'.1.arr y = st.mem.arr y :=
        fun y h5 h6 h20 h27 h7 => hcall y (by change y ∉ ([5, 6] : List Var); simp [h5, h6])
          (by simp [Body.defs, Branches.defs, h20, h27, h7])
      have e2 := e 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      have e24 := e 24 (by decide) (by decide) (by decide) (by decide) (by decide)
      refine ⟨fun w => ?_, hrest e2 e24⟩
      unfold fdhCvOSInvAt
      rw [e2, e24, e 3 (by decide) (by decide) (by decide) (by decide) (by decide),
        e 16 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h1 w
    · change List.drop k [(i : Fin qH).val] = [v] at hk
      obtain rfl := fdhCv_drop_singleton hk
      have e : ∀ y, y ≠ 2 → y ≠ 13 → y ≠ 10 → y ≠ 22 → s'.1.arr y = st.mem.arr y :=
        fun y h2' h13 h10 h22 => hcall y (by change y ∉ ([2] : List Var); simp [h2'])
          (by simp [fdhCvOH₁₆, Body.defs, Branches.defs, h13, h10, h22])
      have e3 := e 3 (by decide) (by decide) (by decide) (by decide)
      have e16 := e 16 (by decide) (by decide) (by decide) (by decide)
      have e24 := e 24 (by decide) (by decide) (by decide) (by decide)
      have hv : ∀ v', v' ≠ (i : Fin qH).val → s'.1.arr 2 [v'] = st.mem.arr 2 [v'] := fun v' hv' =>
        hat 2 [v'] (by simp [IdxEnv.vals, hv'])
      refine ⟨fun w => ?_, fun v' hv' => ?_, fun w hw => ?_⟩
      · unfold fdhCvOSInvAt
        rw [e3, e16, e24]
        intro h24
        obtain ⟨v₀, h16, h3s, h32⟩ := h1 w h24
        refine ⟨v₀, h16, h3s, ?_⟩
        rw [h32, hv]
        intro hvi
        have h2s : (st.mem.arr 2 [(i : Fin qH).val]).isSome := by
          have hs := congrArg Option.isSome h32
          simp only [Option.isSome_map] at hs
          rw [← hvi, ← hs]
          exact h3s
        obtain ⟨j, hj, hj'⟩ := h2 _ h2s
        have hji : j = i := Fin.ext hj
        subst hji
        rw [hu] at hj'
        cases hj'
      · by_cases hvi : v' = (i : Fin qH).val
        · exact ⟨i, hvi.symm, used_update_self (I := fdhCvIface P qH qS) used _ _⟩
        · rw [hv v' hvi] at hv'
          obtain ⟨j, hj, hj'⟩ := h2 v' hv'
          exact ⟨j, hj, hmono _ _ hj'⟩
      · rw [e24] at hw
        obtain ⟨j, hj, hj'⟩ := h3 w hw
        exact ⟨j, hj, hmono _ _ hj'⟩
    · change List.drop k [(i : Fin qS).val] = [v] at hk
      obtain rfl := fdhCv_drop_singleton hk
      have e2 : s'.1.arr 2 = st.mem.arr 2 :=
        hcall 2 (by change (2 : Var) ∉ ([3] : List Var); decide)
          (by simp [fdhCvOS₁₆, fdhCvOS₁₆Brs, fdhCvOS₁₆Br, Body.defs, Branches.defs])
      have hw : ∀ w, w ≠ (i : Fin qS).val → ∀ y, s'.1.arr y [w] = st.mem.arr y [w] :=
        fun w hw' y => hat y [w] (by simp [IdxEnv.vals, hw'])
      have h24 : st.mem.arr 24 [(i : Fin qS).val] = none := by
        cases h : st.mem.arr 24 [(i : Fin qS).val] with
        | none => rfl
        | some _ =>
          obtain ⟨j, hj, hj'⟩ := h3 _ (by rw [h]; rfl)
          have hji : j = i := Fin.ext hj
          subst hji
          rw [hu] at hj'
          cases hj'
      have hOS := fdhCvG₁₆With_callProg_OS ρ qH qS (fdhCvOT₁₆ P) st.started _ _ (st.mem, [])
        h24 hx
      refine ⟨fun w => ?_, fun v' hv' => ?_, fun w hw' => ?_⟩
      · by_cases hwi : w = (i : Fin qS).val
        · subst hwi
          exact hOS
        · unfold fdhCvOSInvAt
          rw [hw w hwi, hw w hwi, hw w hwi, e2]
          exact h1 w
      · rw [e2] at hv'
        obtain ⟨j, hj, hj'⟩ := h2 v' hv'
        exact ⟨j, hj, hmono _ _ hj'⟩
      · by_cases hwi : w = (i : Fin qS).val
        · exact ⟨i, hwi.symm, used_update_self (I := fdhCvIface P qH qS) used _ _⟩
        · rw [hw w hwi] at hw'
          obtain ⟨j, hj, hj'⟩ := h3 w hw'
          exact ⟨j, hj, hmono _ _ hj'⟩

variable {P} in
/-- Writes of variables other than `2`, `3`, `16` and `24` keep the property of the index `w`. -/
theorem fdhCvOSInvAt_write (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (bs : List (Var × Val (fdhCvSig P)))
    {w : ℕ} (hbs : ∀ b ∈ bs, b.1 ≠ 2 ∧ b.1 ≠ 3 ∧ b.1 ≠ 16 ∧ b.1 ≠ 24)
    (h : fdhCvOSInvAt m w) : fdhCvOSInvAt (m.write ĩ bs) w := by
  have e : ∀ y, y = 2 ∨ y = 3 ∨ y = 16 ∨ y = 24 → ∀ w', (m.write ĩ bs).arr y w' = m.arr y w' :=
    fun y hy w' => Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      have := hbs b hb
      rcases hy with hy | hy | hy | hy <;> simp_all)
  unfold fdhCvOSInvAt
  simp only [e 2 (by simp), e 3 (by simp), e 16 (by simp), e 24 (by simp)]
  exact h

/-- **Game 16 and game 16 with the forgery event replaced by `yield` realize each other with bound
`0`**: on the states of the invariant (kept by every call, `fdhCvG₁₆_keep`), the bodies of `OT`
simulate each other (`fdhCvOT₁₆_sim`) and every other body is unchanged. -/
theorem fdhCvG₁₆_indist_G₁₆Y (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₆ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₆With P qH qS (fdhCvOT₁₆Y P)).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  rw [← fdhCvG₁₆_mapBody P qH qS]
  refine Pkg.indist_mapBody_used ρ (fdhCvEnc P qH qS) (fdhCvG₁₆ P qH qS)
    (Body.replaceEq (fdhCvOT₁₆ P) (fdhCvOT₁₆Y P)) id (fdhCvNoForgeInv P qH qS)
    ⟨Pkg.denInv_initSt _, fun w h => by simp [Pkg.initSt, Pkg.initMem] at h,
      fun v h => by simp [Pkg.initSt, Pkg.initMem] at h,
      fun w h => by simp [Pkg.initSt, Pkg.initMem] at h⟩ rfl
    (fun _ _ _ _ _ _ => rfl)
    (fun st used o i a r hst hu hr => fdhCvG₁₆_keep P ρ qH qS st used o i a r hst hu hr)
    fun st used o i a ι xs b hst _ h => ?_
  unfold Pkg.callProg
  have hpre : (if st.started then (PFunctor.FreeM.pure () : Prog (fdhCvSig P)
      (ImpSig.empty (fdhCvSig P)) Unit) else (fdhCvG₁₆ P qH qS).initProg) = .pure () := by
    cases st.started <;> rfl
  rw [hpre]
  refine sim_write ?_
  rcases fdhCvG₁₆With_inst ρ qH qS hst.1 h with ⟨-, -, -, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨-, -, -, -, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩
  · rw [Body.replaceEq_of_ne (by simp [fdhCvOT₁₆, fdhCvOT₁₆With])]
    rfl
  · change Sim ρ id id ((fdhCvOT₁₆ P).lower ρ [])
      ((Body.replaceEq (fdhCvOT₁₆ P) (fdhCvOT₁₆Y P) (fdhCvOT₁₆ P)).lower ρ []) _ _
    rw [Body.replaceEq_self]
    refine fdhCvOT₁₆_sim ρ _ fun w => ?_
    refine fdhCvOSInvAt_write _ _ _ (fun b hb => ?_) (hst.2.1 w)
    have hb5 : b.1 ∈ ([5, 6] : List Var) := (List.of_mem_zip hb).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb5
    rcases hb5 with h' | h' <;> rw [h'] <;> decide
  · rw [Body.replaceEq_of_ne (by simp [fdhCvOT₁₆, fdhCvOT₁₆With, fdhCvOH₁₆])]
    rfl
  · rw [Body.replaceEq_of_ne (by simp [fdhCvOT₁₆, fdhCvOT₁₆With, fdhCvOS₁₆])]
    rfl

/-- The variables the comparison of game 16, with the forgery event replaced, and game 17 erases:
the index variables of the finds of `OT`. -/
def fdhCvNoForgeX : List Var := [20, 27, 7]

variable {P} in
/-- A write of the index variables of a branch of a `find` whose index variables are erased leaves
the memory with them erased. -/
theorem fdhCvNoForge_erase_write (m : Mem (fdhCvSig P)) (ĩ : List ℕ)
    (bs : Branches (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) (j : ℕ) (vs : List ℕ)
    (h : ∀ u ∈ bs.vars j, u.1 ∈ fdhCvNoForgeX) :
    (m.write ĩ (findBind (bs.vars j) vs)).erase fdhCvNoForgeX = m.erase fdhCvNoForgeX :=
  Mem.erase_write_of_mem _ _ _ _ fun b hb => by
    obtain ⟨u, hu, e⟩ := mem_findBind hb
    rw [e]
    exact h u hu

/-- A leaf of the run of the body of `OT` with the forgery event replaced: an optional write of
erased index variables, then `yield`. -/
local macro "fdh_noforge_leaf" : tactic =>
  `(tactic| (
    try dsimp only
    try refine sim_writeL ?_
    try simp only [Branches.lowerAt, Body.lower]
    refine sim_pure _ ?_ rfl
    repeat rw [fdhCvNoForge_erase_write]
    all_goals simp [Branches.vars, Branches.query, fdhCvNoForgeX]))

variable {P} in
/-- **The body of `OT` with the forgery event replaced runs as `yield`** up to the erased index
variables: every path of its finds and its test yields. -/
theorem fdhCvOT₁₆Y_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P)) :
    Sim ρ (Mem.erase fdhCvNoForgeX) (Mem.erase fdhCvNoForgeX) ((fdhCvOT₁₆Y P).lower ρ ι)
      ((Body.yield : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))).lower ρ ι) s s := by
  simp only [fdhCvOT₁₆Y, fdhCvOT₁₆With, Body.lower]
  refine sim_findL fun r _ => ?_
  rcases r with _ | ⟨_ | j, vs⟩
  · exact sim_pure _ rfl rfl
  · refine sim_writeL ?_
    simp only [Branches.lowerAt, Body.lower]
    refine sim_findL fun r₂ _ => ?_
    rcases r₂ with _ | ⟨_ | j₂, vs₂⟩
    · fdh_noforge_leaf
    · refine sim_writeL ?_
      simp only [Branches.lowerAt, Body.lower]
      refine sim_readL ?_
      split
      · refine sim_findL fun r₃ _ => ?_
        rcases r₃ with _ | ⟨_ | j₃, vs₃⟩ <;> fdh_noforge_leaf
      · fdh_noforge_leaf
    · fdh_noforge_leaf
  · fdh_noforge_leaf

/-- Game 17 is game 16 with the forgery event replaced, with the body of `OT` replaced by
`yield`. -/
theorem fdhCvG₁₆Y_mapBody (qH qS : ℕ) :
    (fdhCvG₁₆With P qH qS (fdhCvOT₁₆Y P)).mapBody (Body.replaceEq (fdhCvOT₁₆Y P) .yield) =
      fdhCvG₁₇ P qH qS := by
  simp [fdhCvG₁₇, fdhCvG₁₆With, Pkg.mapBody, OSet.mapBody, Body.replaceEq, fdhCvOT₁₆Y,
    fdhCvOT₁₆With]

/-- **Game 16 with the forgery event replaced and game 17 realize each other with bound `0`**,
through the games erasing the index variables of the finds of `OT` (`indist_of_gameE`), where
the body of `OT` runs as `yield` (`fdhCvOT₁₆Y_sim`) and every other body is unchanged. -/
theorem fdhCvG₁₆Y_indist_G₁₇ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₆With P qH qS (fdhCvOT₁₆Y P)).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₇ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hT := fdhCvG₁₆Y_mapBody P qH qS
  have hmid := Pkg.indist_gameE_same ρ (fdhCvEnc P qH qS) (fdhCvG₁₆With P qH qS (fdhCvOT₁₆Y P))
    (Body.replaceEq (fdhCvOT₁₆Y P) .yield) fdhCvNoForgeX (by simp [fdhCvG₁₆With])
    fun st o ĩ ι xs b _ s _ => by
      by_cases hb : b = fdhCvOT₁₆Y P
      · subst hb
        rw [Body.replaceEq_self]
        exact fdhCvOT₁₆Y_sim ρ ι s
      · rw [Body.replaceEq_of_ne hb]
        rfl
  have h := indist_of_gameE ρ (fdhCvEnc P qH qS) fdhCvNoForgeX
    (Body.replaceEq (fdhCvOT₁₆Y P) .yield) (Pkg.wfB_sound _ (fdhCvG₁₆Y_wfB P qH qS))
    (by rw [hT]; exact Pkg.wfB_sound _ (fdhCvG₁₇_wfB P qH qS))
    (fdhCvG₁₆With_argsSized P qH qS _) rfl (by rw [hT]; rfl) rfl hmid
  rwa [hT] at h

/-- **Games 16 and 17 of the FDH trace realize each other with bound `0`** at every instance:
CryptoVerif's `simplify` from game 16 to game 17, which removes the body of `OT`. The forgery
event of game 16 is never raised (`fdhCvG₁₆_indist_G₁₆Y`, on the invariant `fdhCvNoForgeInv`:
a signing query `w` with `24[w]` defined signed the message `2[16[w]]`, so the lookup of the
message of `OT` among the signing queries succeeds), and the remaining body yields on every path
(`fdhCvG₁₆Y_indist_G₁₇`). -/
theorem fdhCvG₁₆_indist_G₁₇ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₆ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₇ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have h := (fdhCvG₁₆_indist_G₁₆Y P qH qS ρ).trans (fdhCvG₁₆Y_indist_G₁₇ P qH qS ρ)
  simpa using h

/-- **Games 14 and 18 of the FDH trace realize each other with bound `0`** at every instance:
`expand` and `remove assignments of findcond` (`fdhCvG₁₄_indist_G₁₆`), `simplify`
(`fdhCvG₁₆_indist_G₁₇`) and `SA rename` (`fdhCvG₁₇_indist_G₁₈`). -/
theorem fdhCvG₁₄_indist_G₁₈ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have h := ((fdhCvG₁₄_indist_G₁₆ P qH qS ρ).trans (fdhCvG₁₆_indist_G₁₇ P qH qS ρ)).trans
    (fdhCvG₁₇_indist_G₁₈ P qH qS ρ)
  simpa using h

/-- **Games 9 and 13 of the FDH trace realize each other with bound `0`** at every instance:
`remove assignments of findcond` (`fdhCvG₉_indist_G₁₀`), `simplify` with the injectivity of `f`
(`fdhCvG₁₀_indist_G₁₁`), `move all binders` and `remove assignments of binder pk`
(`fdhCvG₁₁_indist_G₁₃`). -/
theorem fdhCvG₉_indist_G₁₃ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have h := ((fdhCvG₉_indist_G₁₀ P qH qS ρ).trans (fdhCvG₁₀_indist_G₁₁ P qH qS ρ)).trans
    (fdhCvG₁₁_indist_G₁₃ P qH qS ρ)
  simpa using h

/-- **From game 14 on, `forge` is never raised**, at every instance: game 14 realizes game 18 with
bound `0` (`fdhCvG₁₄_indist_G₁₈`), whose bodies execute no event. -/
theorem fdhCvG₁₄_forge (qH qS : ℕ) (ρ : ParamVal) :
    CvEventBound ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge fun _ _ => 0 := by
  have h18 : CvEventBound ((fdhCvG₁₈ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge
      fun _ _ => 0 :=
    Pkg.eventBound_of_not_hasEvent ρ (fdhCvEnc P qH qS) (fdhCvG₁₈ P qH qS) (e₀ := FdhCvEv.forge)
      (by rfl) fun e _ _ => by cases e; rfl
  have h := CvEventBound.transport (fdhCvG₁₄_indist_G₁₈ P qH qS ρ) h18
  simpa using h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
