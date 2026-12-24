/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHRom
public import CatCryptCore.GameLang.DropCells
public import CatCryptCore.Crypto.UCCoupling
public import CatCryptCore.GameLang.Pass.DropBranch

/-!
# FDH: the plugged right side of `rom(hash)` against game 2

Game 2 with the cell of the table of the random oracle declared (`fdhCvG₂C`), which no body reads
or writes, realizes game 2 with bound `0` (`Pkg.indist_dropCells`). The plugged right side of
`rom` (`fdhCvG₁R`) is that game with the bodies of `OH`, `OS` and `OT` replaced by the bodies that
read the table in the cell (`fdhCvG₂C_mapBody`); the variables of the finds of game 2 and the names
of the calls of `rom` are call-local, so the two games are compared through their erased games
(`Pkg.indist_gameE_used`), on an invariant that ties the table to the arrays `9`/`14` and
`11`/`12` at the used instances.

## Main results

* `fdhCvG₂C` — game 2 with the cell `0` of the table declared.
* `fdhCvG₂C_dropCells`, `fdhCvG₂_indist_G₂C` — removing the cell gives game 2; the two games
  realize each other with bound `0`.
* `Pkg.indist_gameE_used` — realization between erased games on an invariant that reads the used
  instances.
* `fdhCvOHR`, `fdhCvOSR`, `fdhCvOTR`, `fdhCvRomT`, `fdhCvG₂C_mapBody` — the bodies of the plugged
  right side of `rom`, which is game 2 with the cell and its bodies mapped.
* `fdhCvRomXL`, `fdhCvRomXR`, `fdhCvG₂C_locB`, `fdhCvG₁R_locB` — the erased variables, call-local
  in both games.
* `fdhCvRomRec`, `fdhCvRomTab`, `fdhCvRomF` — the table read off the arrays of game 2 and the map
  of memories into the plugged right side; `fdhCvRomF_erase`, `fdhCvRomF_initMem`,
  `fdhCvG₂C_guardOk_F` — its side conditions.
* `fdhCvG₂_indist_G₁R_of_calls` — game 2 and the plugged right side realize each other with
  bound `0` from an invariant kept by the calls under which the call programs simulate each other
  through `fdhCvRomF`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Realization between erased games on an invariant that reads the used instances.** As
`Pkg.indist_gameE`, with the invariant a property of the state of the denotation and of the
instances already called (as in `Pkg.indist_mapBody_used`): it holds initially, before any
call, an answered call at an unused instance keeps it once that instance is marked used, and the
call programs are simulated at unused instances only. -/
theorem Pkg.indist_gameE_used (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (XL XR : List Var) (F : Mem S → Mem S)
    (Inv : DenSt S → ((o : I.Orc) → I.Idx o → Bool) → Prop)
    (h0 : Inv G.initSt fun _ _ => false) (hF0 : F G.initMem = G.initMem)
    (hnone : ∀ st used, Inv st used → F (st.mem.erase XL) = (F st.mem).erase XR)
    (hguard : ∀ st used, Inv st used → ∀ o ĩ vs,
      G.guardOk ρ (F st.mem) st.avail o ĩ vs = G.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st used o i a r, Inv st used → used o i = false →
      ((G.denE ρ enc XL).body st o i a).Returns r →
      Inv r.1 (Function.update used o (Function.update (used o) i true)))
    (hstep : ∀ (st : DenSt S) used (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st used →
      used o i = false → G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ (fun m => F (m.erase XL)) (Mem.erase XR)
        (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, [])) :
    Indist (G.gameE ρ enc XL).sys ((G.mapBody T).gameE ρ enc XR).sys fun _ _ => 0 := by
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
    simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
    rw [PMF.support_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact hkeep _ _ _ _ _ _ hc hb.1.1.2 (OracleAdv.returns_of_mem_support_run _ _ _ _ hy)
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ ⟨o, i, a⟩ hc hb
    simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
    have hu := hb.1.1.2
    change PMF.map _ (PMF.map _ (OracleAdv.run _ ((G.denE ρ enc XL).body st o i a) ())) =
      PMF.map _ (OracleAdv.run _ (((G.mapBody T).denE ρ enc XR).body
        { st with mem := F st.mem } o i a) ())
    refine (congrArg (PMF.map _) (congrArg (PMF.map _)
      (Pkg.run_denE_body ρ enc XL G st o i a))).trans ?_
    refine Eq.trans ?_ (congrArg (PMF.map _)
      (Pkg.run_denE_body ρ enc XR (G.mapBody T) { st with mem := F st.mem } o i a)).symm
    refine ((congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans (PMF.map_comp _ _ _)).trans
      (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
    exact Pkg.den_body_mapBody ρ enc G T F (fun m => F (m.erase XL)) (Mem.erase XR) st o i a
      (hnone st used hc) fun ι xs b hi => hstep st used o i a ι xs b hc hu hi
  · intro c o i a hc
    change (G.mapBody T).guardOk ρ (F c.st.1.mem) c.st.1.avail o (enc.idx o i) (enc.arg o a) =
      G.guardOk ρ c.st.1.mem c.st.1.avail o (enc.idx o i) (enc.arg o a)
    rw [Pkg.guardOk_mapBody, hguard _ _ hc]

end CatCrypt.GameLang

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib

variable (P : FdhCvPrims)

/-- Game 2 with the cell `0` of the table of `hash` declared, initially empty. -/
def fdhCvG₂C (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) :=
  { fdhCvG₂ P qH qS with cells := [(0, FdhCvTy.tab_hash, .app FdhCvFn.hash_empty [])] }

/-- No body of game 2 with the cell declared reads the cell. -/
theorem fdhCvG₂C_dropOk (qH qS : ℕ) : (fdhCvG₂C P qH qS).dropOk [0] = true := rfl

/-- Removing the cell gives game 2. -/
theorem fdhCvG₂C_dropCells (qH qS : ℕ) : (fdhCvG₂C P qH qS).dropCells [0] = fdhCvG₂ P qH qS := rfl

/-- **Game 2 and game 2 with the cell declared realize each other with bound `0`.** -/
theorem fdhCvG₂_indist_G₂C (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₂ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₂C P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have h := Pkg.indist_dropCells ρ (fdhCvEnc P qH qS) [0] (fdhCvG₂C P qH qS)
    (fdhCvG₂C_dropOk P qH qS)
  rw [fdhCvG₂C_dropCells] at h
  exact UCCoupling.realizes_symm h

/-- The tag of the draw of the right side of `rom` at the call site `21` of `OH`. -/
abbrev fdhCvTagH : Var := plugTag [21] 2

/-- The tag of the draw of the right side of `rom` at the call site `22` of `OS`. -/
abbrev fdhCvTagS : Var := plugTag [22] 2

/-- The body of `OH` with the right side of `rom` plugged: the recorded hash value of the argument,
or a draw recorded in the table. -/
def fdhCvOHR : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .ite (.app FdhCvFn.hash_mem [.cell 0, .var 2 [.idx 0]])
    (.assign 21 (.app FdhCvFn.hash_lookup [.cell 0, .var 2 [.idx 0]]) (.ret [.var 21 [.idx 0]] 2))
    (.sample fdhCvTagH FdhCvTy.D
      (.setCell 0 (.app FdhCvFn.hash_cons [.var 2 [.idx 0], .var fdhCvTagH [.idx 0], .cell 0])
        (.assign 21 (.var fdhCvTagH [.idx 0]) (.ret [.var 21 [.idx 0]] 2))))

/-- The body of `OS` with the right side of `rom` plugged. -/
def fdhCvOSR : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .ite (.app FdhCvFn.hash_mem [.cell 0, .var 3 [.idx 1]])
    (.assign 22 (.app FdhCvFn.hash_lookup [.cell 0, .var 3 [.idx 1]])
      (.ret [.app FdhCvFn.invf [.var 4 [], .var 22 [.idx 1]]] 3))
    (.sample fdhCvTagS FdhCvTy.D
      (.setCell 0 (.app FdhCvFn.hash_cons [.var 3 [.idx 1], .var fdhCvTagS [.idx 1], .cell 0])
        (.assign 22 (.var fdhCvTagS [.idx 1])
          (.ret [.app FdhCvFn.invf [.var 4 [], .var 22 [.idx 1]]] 3))))

/-- The body of `OT` with the right side of `rom` plugged. -/
def fdhCvOTR : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .ite (.app FdhCvFn.hash_mem [.cell 0, .var 5 []])
    (.assign 23 (.app FdhCvFn.eq_D [.app FdhCvFn.f [.var 8 [], .var 6 []],
        .app FdhCvFn.hash_lookup [.cell 0, .var 5 []]])
      (fdhCvOT₁With P (.var 23 [])))
    (.assign 23 (.app FdhCvFn.cfalse []) (fdhCvOT₁With P (.var 23 [])))

/-- The body of `OH` in game 2: the hash value of an earlier query of `OH` or `OS` with the same
message, found by `find`, or a draw. -/
def fdhCvOH₂ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 9
    (.var 2 [.idx 0])
    (.find
       (.cons
          [(13, 0)]
          [(9, [.var 13 [.idx 0]]), (14, [.var 13 [.idx 0]])]
          (.app FdhCvFn.eq_bitstring [.var 9 [.idx 0], .var 9 [.var 13 [.idx 0]]])
          (.ret [.var 14 [.var 13 [.idx 0]]] 2)
          (.cons
             [(10, 1)]
             [(11, [.var 10 [.idx 0]]), (12, [.var 10 [.idx 0]])]
             (.app FdhCvFn.eq_bitstring
                [.var 9 [.idx 0], .var 11 [.var 10 [.idx 0]]])
             (.ret [.var 12 [.var 10 [.idx 0]]] 2)
             .nil))
       (.sample 14 FdhCvTy.D (.ret [.var 14 [.idx 0]] 2)))

/-- The body of `OS` in game 2. -/
def fdhCvOS₂ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 11
    (.var 3 [.idx 1])
    (.find
       (.cons
          [(16, 0)]
          [(9, [.var 16 [.idx 1]]), (14, [.var 16 [.idx 1]])]
          (.app FdhCvFn.eq_bitstring [.var 11 [.idx 1], .var 9 [.var 16 [.idx 1]]])
          (.ret [.app FdhCvFn.invf [.var 4 [], .var 14 [.var 16 [.idx 1]]]] 3)
          (.cons
             [(15, 1)]
             [(11, [.var 15 [.idx 1]]), (12, [.var 15 [.idx 1]])]
             (.app FdhCvFn.eq_bitstring
                [.var 11 [.idx 1], .var 11 [.var 15 [.idx 1]]])
             (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.var 15 [.idx 1]]]] 3)
             .nil))
       (.sample 12 FdhCvTy.D
          (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.idx 1]]] 3)))

/-- The body of `OT` in game 2. -/
def fdhCvOT₂ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 17
    (.var 5 [])
    (.assign 18
       (.app FdhCvFn.f [.var 8 [], .var 6 []])
       (.find
          (.cons
             [(20, 0)]
             [(9, [.var 20 []]), (14, [.var 20 []])]
             (.app FdhCvFn.eq_bitstring [.var 17 [], .var 9 [.var 20 []]])
             (.ite
                (.app FdhCvFn.eq_D [.var 18 [], .var 14 [.var 20 []]])
                (.find
                   (.cons
                      [(7, 1)]
                      [(3, [.var 7 []])]
                      (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]])
                      .yield
                      .nil)
                   (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
                .yield)
             (.cons
                [(19, 1)]
                [(11, [.var 19 []]), (12, [.var 19 []])]
                (.app FdhCvFn.eq_bitstring [.var 17 [], .var 11 [.var 19 []]])
                (.ite
                   (.app FdhCvFn.eq_D [.var 18 [], .var 12 [.var 19 []]])
                   (.find
                      (.cons
                         [(7, 1)]
                         [(3, [.var 7 []])]
                         (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]])
                         .yield
                         .nil)
                      (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
                   .yield)
                .nil))
          (.ite
             (.app FdhCvFn.cfalse [])
             (.find
                (.cons
                   [(7, 1)]
                   [(3, [.var 7 []])]
                   (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]])
                   .yield
                   .nil)
                (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
             .yield)))

/-- The body map from game 2 to the plugged right side of `rom`. -/
noncomputable def fdhCvRomT (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  Body.replaceEq (fdhCvOT₂ P) (fdhCvOTR P)
    (Body.replaceEq (fdhCvOS₂ P) (fdhCvOSR P) (Body.replaceEq (fdhCvOH₂ P) (fdhCvOHR P) b))

/-- **The plugged right side of `rom` is game 2 with the cell declared and its bodies mapped.** -/
theorem fdhCvG₂C_mapBody (qH qS : ℕ) :
    (fdhCvG₂C P qH qS).mapBody (fdhCvRomT P) = fdhCvG₁R P qH qS := by
  have hs : (fdhCvG₁R P qH qS).sites = [(1, .par (.par
      (.repl 0 0 (.decl FdhCvOrc.OH [(2, FdhCvTy.bitstring)] (fdhCvOHR P)))
      (.repl 1 1 (.decl FdhCvOrc.OS [(3, FdhCvTy.bitstring)] (fdhCvOSR P))))
      (.decl FdhCvOrc.OT [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] (fdhCvOTR P)))] := rfl
  have hc : (fdhCvG₁R P qH qS).cells = [(0, FdhCvTy.tab_hash, .app FdhCvFn.hash_empty [])] := rfl
  have hi : (fdhCvG₁R P qH qS).init = [] := rfl
  have ho : (fdhCvG₁R P qH qS).oracles = (fdhCvG₂ P qH qS).oracles := rfl
  rcases hG : fdhCvG₁R P qH qS with ⟨i, c, o, st⟩
  rw [hG] at hs hc hi ho
  simp only at hs hc hi ho
  subst hs hc hi ho
  have hH : fdhCvRomT P (fdhCvOH₂ P) = fdhCvOHR P := by
    simp [fdhCvRomT, Body.replaceEq, fdhCvOH₂, fdhCvOS₂, fdhCvOT₂, fdhCvOHR]
  have hS : fdhCvRomT P (fdhCvOS₂ P) = fdhCvOSR P := by
    simp [fdhCvRomT, Body.replaceEq, fdhCvOH₂, fdhCvOS₂, fdhCvOT₂, fdhCvOSR]
  have hT : fdhCvRomT P (fdhCvOT₂ P) = fdhCvOTR P := by
    simp [fdhCvRomT, Body.replaceEq, fdhCvOH₂, fdhCvOS₂, fdhCvOT₂]
  have hO : fdhCvRomT P (fdhCvRomOgen P) = fdhCvRomOgen P := by
    simp [fdhCvRomT, Body.replaceEq, fdhCvOH₂, fdhCvOS₂, fdhCvOT₂, fdhCvRomOgen]
  have h2 : fdhCvG₂C P qH qS = ⟨[], [(0, FdhCvTy.tab_hash, .app FdhCvFn.hash_empty [])],
      .decl FdhCvOrc.Ogen [] (fdhCvRomOgen P),
      [(1, .par (.par
        (.repl 0 0 (.decl FdhCvOrc.OH [(2, FdhCvTy.bitstring)] (fdhCvOH₂ P)))
        (.repl 1 1 (.decl FdhCvOrc.OS [(3, FdhCvTy.bitstring)] (fdhCvOS₂ P))))
        (.decl FdhCvOrc.OT [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] (fdhCvOT₂ P)))]⟩ := rfl
  rw [h2]
  simp only [Pkg.mapBody, OSet.mapBody, List.map, hH, hS, hT, hO]
  rfl

/-- The variables of the finds and of the test of `OT` in game 2, erased at the end of each call. -/
def fdhCvRomXL : List Var := [13, 10, 16, 15, 20, 19, 17, 18]

/-- The names of the calls of `rom` in the plugged right side, erased at the end of each call. -/
def fdhCvRomXR : List Var := [21, 22, 23]

/-- The erased variables are call-local in game 2 with the cell. -/
theorem fdhCvG₂C_locB (qH qS : ℕ) : (fdhCvG₂C P qH qS).locB fdhCvRomXL = true := rfl

/-- The names of the calls are call-local in the plugged right side. -/
theorem fdhCvG₁R_locB (qH qS : ℕ) : (fdhCvG₁R P qH qS).locB fdhCvRomXR = true := by
  rw [fdhCvG₁R]
  rfl

/-! ## The table of the right side from the arrays of game 2 -/

section Table

open Classical in
/-- The message `y` has the hash value `d` recorded in the arrays of game 2: at an index where
`9` holds `y` and `14` holds `d` (a query of `OH` that drew), or where `11` holds `y` and `12`
holds `d` (a query of `OS` that drew). -/
def fdhCvRomRec (m : Mem (fdhCvSig P)) (y : P.bitstring) (d : P.D) : Prop :=
  (∃ ĩ, m.arr 9 ĩ = some ⟨FdhCvTy.bitstring, y⟩ ∧ m.arr 14 ĩ = some ⟨FdhCvTy.D, d⟩) ∨
    (∃ ĩ, m.arr 11 ĩ = some ⟨FdhCvTy.bitstring, y⟩ ∧ m.arr 12 ĩ = some ⟨FdhCvTy.D, d⟩)

open Classical in
/-- The table of the random oracle read off the arrays of game 2: a hash value recorded for the
message, `none` when there is none. -/
noncomputable def fdhCvRomTab (m : Mem (fdhCvSig P)) (y : P.bitstring) : Option P.D :=
  if h : ∃ d, fdhCvRomRec P m y d then some h.choose else none

/-- The variables of game 2 that the plugged right side does not have, or erases: the arrays of
the queries and draws, the variables of the finds and the names of the calls. -/
def fdhCvRomDrop : List Var := [9, 11, 14, 12] ++ fdhCvRomXL ++ fdhCvRomXR

/-- **The memory of the plugged right side from a memory of game 2**: the draws `14` and `12`
under the tags of the draws of the right side at the call sites of `OH` and `OS`, the arrays of
`fdhCvRomDrop` undefined, and the table read off the arrays (`fdhCvRomTab`) in the cell `0`. -/
noncomputable def fdhCvRomF (m : Mem (fdhCvSig P)) : Mem (fdhCvSig P) where
  arr x := if x = fdhCvTagH then m.arr 14 else if x = fdhCvTagS then m.arr 12 else
    if x ∈ fdhCvRomDrop then fun _ => none else m.arr x
  cell := Function.update m.cell 0 ⟨FdhCvTy.tab_hash, fdhCvRomTab P m⟩
  tbl := m.tbl

/-- The map of memories forgets the erased variables of game 2. -/
theorem fdhCvRomF_erase (m : Mem (fdhCvSig P)) :
    fdhCvRomF P (m.erase fdhCvRomXL) = (fdhCvRomF P m).erase fdhCvRomXR := by
  have hrec : fdhCvRomRec P (m.erase fdhCvRomXL) = fdhCvRomRec P m := by
    funext y d
    simp [fdhCvRomRec, Mem.erase, fdhCvRomXL]
  have htab : fdhCvRomTab P (m.erase fdhCvRomXL) = fdhCvRomTab P m := by
    unfold fdhCvRomTab
    rw [hrec]
  unfold fdhCvRomF
  rw [htab]
  simp only [Mem.erase, Mem.mk.injEq, and_true]
  funext x
  by_cases h1 : x = fdhCvTagH
  · subst h1
    simp only [fdhCvTagH, plugTag, callKey, List.foldr, fdhCvRomXL, fdhCvRomXR]
    simp [Nat.pair]
  by_cases h2 : x = fdhCvTagS
  · subst h2
    simp only [fdhCvTagS, fdhCvTagH, plugTag, callKey, List.foldr, fdhCvRomXL, fdhCvRomXR]
    simp [Nat.pair]
  by_cases h3 : x ∈ fdhCvRomDrop
  · simp [h1, h2, h3]
  · have h4 : x ∉ fdhCvRomXL := fun h => h3 (by simp [fdhCvRomDrop, h])
    have h5 : x ∉ fdhCvRomXR := fun h => h3 (by simp [fdhCvRomDrop, h])
    simp [h1, h2, h3, h4, h5]

/-- The map of memories keeps the initial memory of game 2 with the cell. -/
theorem fdhCvRomF_initMem (qH qS : ℕ) :
    fdhCvRomF P (fdhCvG₂C P qH qS).initMem = (fdhCvG₂C P qH qS).initMem := by
  have hrec : fdhCvRomTab P (fdhCvG₂C P qH qS).initMem = fun _ => none := by
    funext y
    simp [fdhCvRomTab, fdhCvRomRec, Pkg.initMem]
  unfold fdhCvRomF
  rw [hrec]
  simp only [Pkg.initMem, Mem.mk.injEq, and_true]
  refine ⟨?_, ?_⟩
  · funext x
    split_ifs <;> rfl
  · funext c
    by_cases hc : c = 0
    · subst hc
      rfl
    · rw [Function.update_of_ne hc]

/-- **The guards of game 2 with the cell hold equally at a memory and its image.** -/
theorem fdhCvG₂C_guardOk_F (ρ : ParamVal) (qH qS : ℕ) (m : Mem (fdhCvSig P)) (av : AvailMap)
    (o : FdhCvOrc) (ĩ : List ℕ) :
    (fdhCvG₂C P qH qS).guardOk ρ (fdhCvRomF P m) av o ĩ =
      (fdhCvG₂C P qH qS).guardOk ρ m av o ĩ := by
  unfold Pkg.guardOk
  split
  · rename_i ι g hg
    obtain ⟨xs, b, hp⟩ := Pkg.allDecl_guard? ρ (p := fun _ _ g => g.isEmpty) _
      (show (fdhCvG₂C P qH qS).allDecl (fun _ _ g => g.isEmpty) = true from rfl) hg
    simp only [List.isEmpty_iff] at hp
    subst hp
    rfl
  · rfl

/-- **Game 2 and the plugged right side of `rom` realize each other**, given an invariant of the
states of game 2 and the used instances that holds initially, is kept by the calls, and under
which the call programs of game 2 and of the plugged right side simulate each other through the
map `fdhCvRomF` up to the erased variables. -/
theorem fdhCvG₂_indist_G₁R_of_calls (qH qS : ℕ) (ρ : ParamVal)
    (Inv : DenSt (fdhCvSig P) →
      ((o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool) → Prop)
    (h0 : Inv (fdhCvG₂C P qH qS).initSt fun _ _ => false)
    (hkeep : ∀ st used o i a r, Inv st used → used o i = false →
      (((fdhCvG₂C P qH qS).denE ρ (fdhCvEnc P qH qS) fdhCvRomXL).body st o i a).Returns r →
      Inv r.1 (Function.update used o (Function.update (used o) i true)))
    (hstep : ∀ (st : DenSt (fdhCvSig P)) used (o : FdhCvOrc) (i : (fdhCvIface P qH qS).Idx o)
      (a : (fdhCvIface P qH qS).Arg o) ι xs b, Inv st used → used o i = false →
      (fdhCvG₂C P qH qS).inst? ρ st.avail o ((fdhCvEnc P qH qS).idx o i) = some (ι, xs, b) →
      Sim ρ (fun m => fdhCvRomF P (m.erase fdhCvRomXL)) (Mem.erase fdhCvRomXR)
        ((fdhCvG₂C P qH qS).callProg ρ st.started ι xs ((fdhCvEnc P qH qS).arg o a) b)
        ((fdhCvG₂C P qH qS).callProg ρ st.started ι xs ((fdhCvEnc P qH qS).arg o a)
          (fdhCvRomT P b)) (st.mem, []) (fdhCvRomF P st.mem, [])) :
    Indist ((fdhCvG₂ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁R P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hwf2 : (fdhCvG₂C P qH qS).WF := Pkg.wfB_sound _ (by
    wfB_closed (fdhCvG₂C fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
  have hwf1 : (fdhCvG₁R P qH qS).WF := Pkg.wfB_sound _ (by
    rw [← fdhCvG₂C_mapBody]
    wfB_closed ((fdhCvG₂C fdhCvPrims₀ 0 0).mapBody (fdhCvRomT fdhCvPrims₀)) via fdhCvSigMap P,
      (fun o : FdhCvOrc => o))
  have hS : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₂C P qH qS) := by
    intro o xs b h a
    simp only [Pkg.decls, OSet.decls, fdhCvG₂C, fdhCvG₂, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      simp [fdhCvEnc]
  have e₁ := erase_sound ρ (fdhCvEnc P qH qS) fdhCvRomXL hwf2 hS (fdhCvG₂C_locB P qH qS) rfl
  have e₂ := erase_sound ρ (fdhCvEnc P qH qS) fdhCvRomXR hwf1
    (by rw [← fdhCvG₂C_mapBody]; exact ExportEnc.argsSized_mapBody _ hS)
    (fdhCvG₁R_locB P qH qS) rfl
  have hmid := Pkg.indist_gameE_used ρ (fdhCvEnc P qH qS) (fdhCvG₂C P qH qS) (fdhCvRomT P)
    fdhCvRomXL fdhCvRomXR (fdhCvRomF P) Inv h0 (fdhCvRomF_initMem P qH qS)
    (fun st _ _ => fdhCvRomF_erase P st.mem)
    (fun st _ _ o ĩ vs => congrFun (fdhCvG₂C_guardOk_F P ρ qH qS st.mem st.avail o ĩ) vs)
    hkeep hstep
  rw [fdhCvG₂C_mapBody] at hmid
  have h := (((fdhCvG₂_indist_G₂C P qH qS ρ).trans e₁).trans hmid).trans
    (UCCoupling.realizes_symm e₂)
  simpa using h

end Table

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
