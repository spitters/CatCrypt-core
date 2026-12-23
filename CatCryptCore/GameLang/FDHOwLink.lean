/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHOwStep
public import CatCryptCore.GameLang.FDHEagerOw
public import CatCryptCore.GameLang.InitMap
public import CatCryptCore.GameLang.DropCells

/-!
# FDH: the eager form of game 13 against the left plug of `ow(f)`

The left side of `ow(f)` plugged into its context (`fdhCvG₁₃L`, `GameLang/FDHOwStep.lean`) draws a
table of key pairs (variable `0`) and a table of preimages (variable `1`) in its first activation,
keeps the opened set in the cell `0`, which no body reads, and stores in `22` the image of the
preimage at the slot of an instance of `OH`. The eager form of game 13 (`fdhCvG₁₃E`,
`GameLang/FDHEagerOw.lean`) draws its table of preimages (variable `30`) in its first activation,
a seed (variable `1`) in its initial oracle, and stores in `22` the preimage itself.

Without its write-only cell (`Pkg.dropCells`), the left plug is the eager form of game 13 with its
bodies mapped (`fdhOwLinkT`) and the draws of `ow` in its first activation (`Pkg.withInit`):
`fdhCvG₁₃L_dropCells`. The two games realize one another through `Pkg.indist_mapBody_withInit`
(`GameLang/InitMap.lean`) with the memory map `fdhOwLinkF`: the key pair and public key of the seed,
the table `30` under the name `1`, the images of the preimages in `22`, and the answers of `Ox`
(`24`) and `Oeq` (`26`) where the signing and test oracles opened and compared. The first activation
draws a seed where the left plug draws a key pair, which key generation maps the seed to
(`fdhOwLink_sim_Ogen`); every other call runs alike through the map (`fdhOwLink_sim_OH`,
`fdhOwLink_sim_OS`, `fdhOwLink_sim_OT`), on the invariant `fdhOwLinkInv` that the preimages in `22`
are read off the table (`fdhOwLink_keep`). The result is the link `h₁₃L` of
`fdhCv_forge_of_plugLinks`: `fdhCvG₁₃E_indist_G₁₃L`.

## Main results

* `fdhOwOgenE`, `fdhOwOHE`, `fdhOwOSE`, `fdhOwOTE` — the bodies of the eager form of game 13.
* `fdhOwOgenD`, `fdhOwOHD`, `fdhOwOSD`, `fdhOwOTD` — the bodies of the left plug without its cell.
* `fdhOwLinkT` — the body map between them.
* `fdhCvG₁₃E_eq`, `fdhCvG₁₃L_dropCells` — the two games as packages over these bodies.
* `fdhCvG₁₃L_dropOk`, `fdhCvG₁₃LD_indist_G₁₃L` — the cell of the opened set is write-only, and
  the left plug without it realizes the left plug with bound `0`.
* `fdhOwLinkF`, `fdhOwLinkInv` — the memory map and the invariant of the simulation.
* `fdhOwLink_sim_Ogen`, `fdhOwLink_sim_OH`, `fdhOwLink_sim_OS`, `fdhOwLink_sim_OT`,
  `fdhOwLink_step`, `fdhOwLink_keep` — the calls simulate one another and keep the invariant.
* `fdhCvG₁₃E_indist_G₁₃LD`, `fdhCvG₁₃E_indist_G₁₃L` — the eager form of game 13 realizes the
  left plug of `ow(f)` with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

section Bodies

variable (qH : ℕ)

/-- The public key of the seed `1`: `pkgen(1)`. -/
abbrev fdhOwPkE : Exp (fdhOwSig P 0 qH) := .app (fdhOwB .pkgen) [.var 1 []]

/-- The initial oracle of the eager form of game 13: it draws the seed `1` and returns its public
key. -/
def fdhOwOgenE : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .sample 1 (.inl .seed) (.ret [fdhOwPkE P qH] 1)

/-- The hash oracle of the eager form of game 13: it reads the preimage of a new message off the
table and returns its image under `pkgen(1)`. -/
def fdhOwOHE : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(13, 0)] [(22, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
      (.app (fdhOwB .eq_bitstring) [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
      (.ret [.app (fdhOwB .f) [fdhOwPkE P qH, .var 22 [.var 13 [.idx 0]]]] 2)
      (.cons [(10, 1)] [(21, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
        (.app (fdhOwB .eq_bitstring) [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
        (.ret [.app (fdhOwB .f) [fdhOwPkE P qH, .var 21 [.var 10 [.idx 0]]]] 2)
        .nil))
    (.assign 22 (fdhOwAt P 0 qH) (.ret [.app (fdhOwB .f) [fdhOwPkE P qH, .var 22 [.idx 0]]] 2))

/-- The signing oracle of game 13 in the extension for `ow`. -/
def fdhOwOSE : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(16, 0)] [(22, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
      (.app (fdhOwB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
      (.ret [.var 22 [.var 16 [.idx 1]]] 3)
      (.cons [(15, 1)] [(21, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
        (.app (fdhOwB .eq_bitstring) [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
        (.ret [.var 21 [.var 15 [.idx 1]]] 3)
        .nil))
    (.sample 21 (.inl .D) (.ret [.var 21 [.idx 1]] 3))

/-- The test oracle of game 13 in the extension for `ow`. -/
def fdhOwOTE : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app (fdhOwB .eq_bitstring) [.var 5 [], .var 2 [.var 20 []]])
      (.ite (.app (fdhOwB .eq_D) [.var 6 [], .var 22 [.var 20 []]])
        (.find
          (.cons [(7, 1)] [(3, [.var 7 []])]
            (.app (fdhOwB .eq_bitstring) [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
          (.event FdhCvEv.forge [.app (fdhOwB .tuple_unit) []] .yield))
        .yield)
      .nil)
    .yield

/-- The initial oracle of the left plug: the public key at the key `0` of the table of key
pairs. -/
def fdhOwOgenD : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .assign 8 (.app (Sum.inr FdhOwFn.pkAt) [.var 0 [], .app (Sum.inr FdhOwFn.idx0) []])
    (.ret [.var 8 []] 1)

/-- The hash oracle of the left plug: it keeps the image of the preimage at its slot in `22`. -/
def fdhOwOHD : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(13, 0)] [(22, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
      (.app (fdhOwB .eq_bitstring) [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
      (.ret [.var 22 [.var 13 [.idx 0]]] 2)
      (.cons [(10, 1)] [(21, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
        (.app (fdhOwB .eq_bitstring) [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
        (.ret [.app (fdhOwB .f) [.var 8 [], .var 21 [.var 10 [.idx 0]]]] 2)
        .nil))
    (.assign 22 (.app (fdhOwB .f) [.app (Sum.inr FdhOwFn.pkAt) [.var 0 [], .idx 0],
        .app (Sum.inr FdhOwFn.at) [.var 1 [], .idx 0, .idx 0]])
      (.ret [.var 22 [.idx 0]] 2))

/-- The signing oracle of the left plug without its cell: it reads the preimage at the slot of a
hashed message off the table. -/
def fdhOwOSD : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(16, 0)] [(22, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
      (.app (fdhOwB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
      (.assign 24 (.app (Sum.inr FdhOwFn.at) [.var 1 [], .idx 1, .var 16 [.idx 1]])
        (.ret [.var 24 [.idx 1]] 3))
      (.cons [(15, 1)] [(21, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
        (.app (fdhOwB .eq_bitstring) [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
        (.ret [.var 21 [.var 15 [.idx 1]]] 3)
        .nil))
    (.sample 21 (.inl .D) (.ret [.var 21 [.idx 1]] 3))

/-- The test oracle of the left plug: it compares the forgery with the preimage at the slot off
the table. -/
def fdhOwOTD : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app (fdhOwB .eq_bitstring) [.var 5 [], .var 2 [.var 20 []]])
      (.assign 26 (.app (fdhOwB .eq_D) [.var 6 [], .app (Sum.inr FdhOwFn.at) [.var 1 [], .var 20 [],
          .var 20 []]])
        (.ite (.var 26 [])
          (.find
            (.cons [(7, 1)] [(3, [.var 7 []])]
              (.app (fdhOwB .eq_bitstring) [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
            (.event FdhCvEv.forge [.app (fdhOwB .tuple_unit) []] .yield))
          .yield))
      .nil)
    .yield

/-- The body map from the eager form of game 13 to the left plug of `ow(f)` without its cell. -/
noncomputable def fdhOwLinkT (b : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))) :
    Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  Body.replaceEq (fdhOwOTE P qH) (fdhOwOTD P qH)
    (Body.replaceEq (fdhOwOSE P qH) (fdhOwOSD P qH)
      (Body.replaceEq (fdhOwOHE P qH) (fdhOwOHD P qH)
        (Body.replaceEq (fdhOwOgenE P qH) (fdhOwOgenD P qH) b)))

end Bodies

/-- **The eager form of game 13** over its bodies. -/
theorem fdhCvG₁₃E_eq (qH qS : ℕ) :
    fdhCvG₁₃E P qH qS = ⟨[(fdhTabVar, (Sum.inr FdhOwTy.tab))], [],
      .decl FdhCvOrc.Ogen [] (fdhOwOgenE P qH),
      [(1, .par (.par
        (.repl 0 0 (.decl FdhCvOrc.OH [(2, .inl .bitstring)] (fdhOwOHE P qH)))
        (.repl 1 1 (.decl FdhCvOrc.OS [(3, .inl .bitstring)] (fdhOwOSE P qH))))
        (.decl FdhCvOrc.OT [(5, .inl .bitstring), (6, .inl .D)]
          (fdhOwOTE P qH)))]⟩ := by
  rfl

/-- The body map at the initial oracle. -/
theorem fdhOwLinkT_Ogen (qH : ℕ) : fdhOwLinkT P qH (fdhOwOgenE P qH) = fdhOwOgenD P qH := by
  simp [fdhOwLinkT, Body.replaceEq, fdhOwOgenE, fdhOwOHE, fdhOwOSE, fdhOwOTE, fdhOwOgenD]

/-- The body map at the hash oracle. -/
theorem fdhOwLinkT_OH (qH : ℕ) : fdhOwLinkT P qH (fdhOwOHE P qH) = fdhOwOHD P qH := by
  simp [fdhOwLinkT, Body.replaceEq, fdhOwOgenE, fdhOwOHE, fdhOwOSE, fdhOwOTE, fdhOwOHD]

/-- The body map at the signing oracle. -/
theorem fdhOwLinkT_OS (qH : ℕ) : fdhOwLinkT P qH (fdhOwOSE P qH) = fdhOwOSD P qH := by
  simp [fdhOwLinkT, Body.replaceEq, fdhOwOgenE, fdhOwOHE, fdhOwOSE, fdhOwOTE, fdhOwOSD]

/-- The body map at the test oracle. -/
theorem fdhOwLinkT_OT (qH : ℕ) : fdhOwLinkT P qH (fdhOwOTE P qH) = fdhOwOTD P qH := by
  simp [fdhOwLinkT, Body.replaceEq, fdhOwOgenE, fdhOwOHE, fdhOwOSE, fdhOwOTE, fdhOwOTD]

/-- **The left plug of `ow(f)` without its cell** is the eager form of game 13 with its bodies
mapped by `fdhOwLinkT` and the draws of `ow` in its first activation. -/
theorem fdhCvG₁₃L_dropCells (qH qS : ℕ) :
    (fdhCvG₁₃L P qH qS).dropCells [0] =
      ((fdhCvG₁₃E P qH qS).mapBody (fdhOwLinkT P qH)).withInit (owInit (fdhOwSyms P 0 qH)) := by
  rw [fdhCvG₁₃E_eq]
  simp only [Pkg.withInit, Pkg.mapBody, OSet.mapBody, List.map, fdhOwLinkT_Ogen, fdhOwLinkT_OH,
    fdhOwLinkT_OS, fdhOwLinkT_OT]
  rfl

/-- The cell `0` of the opened set is write-only in the left plug of `ow(f)`. -/
theorem fdhCvG₁₃L_dropOk (qH qS : ℕ) : (fdhCvG₁₃L P qH qS).dropOk [0] = true := by
  rfl

/-- **The left plug without its cell realizes the left plug** with bound `0`
(`Pkg.indist_dropCells`). -/
theorem fdhCvG₁₃LD_indist_G₁₃L (qH qS : ℕ) (ρ : ParamVal) :
    Indist (((fdhCvG₁₃E P qH qS).mapBody (fdhOwLinkT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH)) |>.game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₃L P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ _ => 0 := by
  rw [← fdhCvG₁₃L_dropCells]
  exact UCCoupling.realizes_symm
    (Pkg.indist_dropCells ρ (fdhOwEnc P 0 qH qH qS) [0] _ (fdhCvG₁₃L_dropOk P qH qS))

section Sim

variable (qH : ℕ)

/-- The seed of the eager form of game 13 (variable `1`), when drawn. -/
def fdhOwSeed (m : Mem (fdhOwSig P 0 qH)) : Option P.seed :=
  match m.arr 1 [] with
  | some ⟨.inl .seed, s⟩ => some s
  | _ => none

/-- The image under the public key of the seed `s` of a preimage. -/
noncomputable def fdhOwImg (s : P.seed) : Val (fdhOwSig P 0 qH) → Val (fdhOwSig P 0 qH)
  | ⟨.inl .D, x⟩ => ⟨.inl .D, P.f (P.pkgen s) x⟩
  | v => v

/-- The answer `at(tab, j, 16[j])` of `Ox` at the instance `j` of the signing oracle, read off the
table `30` of the eager form. -/
def fdhOwOxE : Exp (fdhOwSig P 0 qH) :=
  .app (Sum.inr FdhOwFn.at) [.var fdhTabVar [], .idx 1, .var 16 [.idx 1]]

/-- The answer `eq(6, at(tab, 20, 20))` of `Oeq` in the test oracle, read off the table `30` of
the eager form. -/
def fdhOwOeqE : Exp (fdhOwSig P 0 qH) :=
  .app (fdhOwB .eq_D) [.var 6 [],
    .app (Sum.inr FdhOwFn.at) [.var fdhTabVar [], .var 20 [], .var 20 []]]

/-- **The memory of the left plug at a memory of the eager form of game 13.** The table of key
pairs (`0`) and the public key (`8`) of the seed `1`, the table of preimages `30` under the name
`1`, the images of the preimages `22` under the public key, the answers of `Ox` (`24`) where the
signing oracle opened a preimage and the answer of `Oeq` (`26`) where the test oracle compared;
the other arrays as they are. -/
noncomputable def fdhOwLinkF (m : Mem (fdhOwSig P 0 qH)) : Mem (fdhOwSig P 0 qH) :=
  { m with
    arr := fun x ĩ =>
      if x = 0 then
        if ĩ = [] then (fdhOwSeed P qH m).map fun s =>
          ⟨Sum.inr FdhOwTy.ks, fun _ => (P.pkgen s, P.skgen s)⟩
        else none
      else if x = 1 then m.arr fdhTabVar ĩ
      else if x = 8 then
        if ĩ = [] then (fdhOwSeed P qH m).map fun s => ⟨.inl .pkey, P.pkgen s⟩ else none
      else if x = 22 then
        match fdhOwSeed P qH m with
        | some s => (m.arr 22 ĩ).map (fdhOwImg P qH s)
        | none => m.arr 22 ĩ
      else if x = 24 then
        match ĩ with
        | [j] =>
          if (m.arr 16 [j]).isSome then some ((fdhOwOxE P qH).eval (m.env [(1, j)])) else none
        | _ => none
      else if x = 26 then
        if ĩ = [] ∧ (m.arr 20 []).isSome then some ((fdhOwOeqE P qH).eval (m.env [])) else none
      else if x = fdhTabVar then none
      else m.arr x ĩ }

/-- The memory map keeps the initial memory of the eager form of game 13. -/
theorem fdhOwLinkF_initMem (qS : ℕ) :
    fdhOwLinkF P qH (fdhCvG₁₃E P qH qS).initMem = (fdhCvG₁₃E P qH qS).initMem := by
  simp only [fdhOwLinkF, fdhOwSeed, Pkg.initMem, Mem.mk.injEq, and_true]
  funext x ĩ
  by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> by_cases h8 : x = 8 <;>
    by_cases h22 : x = 22 <;> by_cases h24 : x = 24 <;> by_cases h26 : x = 26 <;>
    by_cases h30 : x = 30 <;> simp_all [fdhTabVar]
  split <;> rfl

/-- `pkgen` in the extension for `ow`, on a seed. -/
theorem fdhOw_interp_pkgen (sd : P.seed) :
    (fdhOwSig P 0 qH).interp (fdhOwB .pkgen) [⟨.inl .seed, sd⟩] =
      ⟨.inl .pkey, P.pkgen sd⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inl .pkgen) (sd, ⟨⟩)

/-- `f` in the extension for `ow`, on a public key and a preimage. -/
theorem fdhOw_interp_f (pk : P.pkey) (x : P.D) :
    (fdhOwSig P 0 qH).interp (fdhOwB .f) [⟨.inl .pkey, pk⟩, ⟨.inl .D, x⟩] =
      ⟨.inl .D, P.f pk x⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inl .f) (pk, x, ⟨⟩)

/-- The index constant `idx0` in the extension for `ow`. -/
theorem fdhOw_interp_idx0 :
    (fdhOwSig P 0 qH).interp (Sum.inr FdhOwFn.idx0) [] = ⟨.inl .idx, (0 : ℕ)⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inr .idx0) ⟨⟩

/-- `pkAt` in the extension for `ow`, on a table of key pairs and an index. -/
theorem fdhOw_interp_pkAt (k : Fin 1 → P.pkey × P.skey) (j : ℕ) :
    (fdhOwSig P 0 qH).interp (Sum.inr FdhOwFn.pkAt) [⟨Sum.inr FdhOwTy.ks, k⟩, ⟨.inl .idx, j⟩] =
      ⟨.inl .pkey, (k (fdhTabSlot 0 j)).1⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inr .pkAt) (k, j, ⟨⟩)

/-- `at` in the extension for `ow`, on a table of preimages and two indices. -/
theorem fdhOw_interp_at (t : OwIdx 1 (qH + 1) → P.D) (i j : ℕ) :
    (fdhOwSig P 0 qH).interp (Sum.inr FdhOwFn.at)
        [⟨Sum.inr FdhOwTy.tab, t⟩, ⟨.inl .idx, i⟩, ⟨.inl .idx, j⟩] =
      ⟨.inl .D, t (fdhTabSlot 0 i, fdhTabSlot qH j)⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inr .at) (t, i, j, ⟨⟩)

/-- **The instance of the hash oracle in the eager form of game 13**, under the availability
discipline: the index environment binding `0` to the index of the call, the argument `2` and the
body `fdhOwOHE`. -/
theorem fdhCvG₁₃E_inst_OH (qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (i : ℕ) {r : IdxEnv × List (Var × (fdhOwSig P 0 qH).Ty) ×
      Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))}
    (h : (fdhCvG₁₃E P qH qS).inst? ρ av FdhCvOrc.OH [i] = some r) :
    r = ([(0, i)], [(2, .inl .bitstring)], fdhOwOHE P qH) := by
  rw [fdhCvG₁₃E_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  rcases sp with _ | n
  · simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?] at hQ
    subst hQ
    rcases pre with _ | ⟨i', _ | ⟨_, _⟩⟩
    · have hι0 : ι = [] := by
        have := hav _ _ _ hι
        simpa [IdxEnv.vals] using this
      subst hι0
      simp only [List.length_nil, List.drop_zero] at hQi
      simp [OSet.inst?] at hQi
      obtain ⟨_, _, rfl⟩ := hQi
      rfl
    · simp [OSet.inst?] at hQi
    · simp at h2

/-- **The instance of the signing oracle in the eager form of game 13**, under the availability
discipline: the index environment binding `1` to the index of the call, the argument `3` and the
body `fdhOwOSE`. -/
theorem fdhCvG₁₃E_inst_OS (qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (i : ℕ) {r : IdxEnv × List (Var × (fdhOwSig P 0 qH).Ty) ×
      Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))}
    (h : (fdhCvG₁₃E P qH qS).inst? ρ av FdhCvOrc.OS [i] = some r) :
    r = ([(1, i)], [(3, .inl .bitstring)], fdhOwOSE P qH) := by
  rw [fdhCvG₁₃E_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  rcases sp with _ | n
  · simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?] at hQ
    subst hQ
    rcases pre with _ | ⟨i', _ | ⟨_, _⟩⟩
    · have hι0 : ι = [] := by
        have := hav _ _ _ hι
        simpa [IdxEnv.vals] using this
      subst hι0
      simp only [List.length_nil, List.drop_zero] at hQi
      simp [OSet.inst?] at hQi
      obtain ⟨_, _, rfl⟩ := hQi
      rfl
    · simp [OSet.inst?] at hQi
    · simp at h2

/-- **The instance of the test oracle in the eager form of game 13**, under the availability
discipline: the empty index environment, the arguments `5` and `6` and the body `fdhOwOTE`. -/
theorem fdhCvG₁₃E_inst_OT (qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    {r : IdxEnv × List (Var × (fdhOwSig P 0 qH).Ty) ×
      Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))}
    (h : (fdhCvG₁₃E P qH qS).inst? ρ av FdhCvOrc.OT [] = some r) :
    r = ([], [(5, .inl .bitstring), (6, .inl .D)], fdhOwOTE P qH) := by
  rw [fdhCvG₁₃E_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  have hpre : pre = [] := by
    rcases pre with _ | ⟨_, _⟩
    · rfl
    · simp at h2
  subst hpre
  have hι0 : ι = [] := by
    have := hav _ _ _ hι
    simpa [IdxEnv.vals] using this
  subst hι0
  rcases sp with _ | n
  · simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
    obtain ⟨_, _, rfl⟩ := hQi
    rfl

/-- **The instance of the initial oracle in the eager form of game 13**, under the availability
discipline: the empty index environment, no argument and the body `fdhOwOgenE`. -/
theorem fdhCvG₁₃E_inst_Ogen (qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    {r : IdxEnv × List (Var × (fdhOwSig P 0 qH).Ty) ×
      Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))}
    (h : (fdhCvG₁₃E P qH qS).inst? ρ av FdhCvOrc.Ogen [] = some r) :
    r = ([], [], fdhOwOgenE P qH) := by
  rw [fdhCvG₁₃E_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  have hpre : pre = [] := by
    rcases pre with _ | ⟨_, _⟩
    · rfl
    · simp at h2
  subst hpre
  have hι0 : ι = [] := by
    have := hav _ _ _ hι
    simpa [IdxEnv.vals] using this
  subst hι0
  rcases sp with _ | n
  · simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
    obtain ⟨_, _, rfl⟩ := hQi
    rfl
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi

/-- Before the first activation only the initial oracle has an instance. -/
theorem fdhCvG₁₃E_inst_init (qS : ℕ) (ρ : ParamVal) (o : FdhCvOrc) (ĩ : List ℕ)
    (ho : o ≠ FdhCvOrc.Ogen) :
    (fdhCvG₁₃E P qH qS).inst? ρ (fdhCvG₁₃E P qH qS).initSt.avail o ĩ = none := by
  cases h : (fdhCvG₁₃E P qH qS).inst? ρ (fdhCvG₁₃E P qH qS).initSt.avail o ĩ with
  | none => rfl
  | some r =>
    exfalso
    rw [fdhCvG₁₃E_eq] at h
    obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
    simp only [Pkg.initSt] at hι
    split_ifs at hι with hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hι
    simp [Pkg.oset?] at hQ
    subst hQ
    cases o <;> simp_all [OSet.inst?]

/-- **The invariant of the eager form of game 13** along the left plug: the availability
discipline; before the first activation the initial memory and availability; after it, the
initial oracle used, the table `30` and the seed `1` drawn, and every preimage `22[i]` the entry of
the table at the slot of `i`. -/
def fdhOwLinkInv (qS : ℕ) (st : DenSt (fdhOwSig P 0 qH))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool) : Prop :=
  AvailMap.Wf st.avail ∧
  (st.started = false →
    st.mem = (fdhCvG₁₃E P qH qS).initMem ∧ st.avail = (fdhCvG₁₃E P qH qS).initSt.avail) ∧
  (st.started = true → (∀ i, used FdhCvOrc.Ogen i = true) ∧
    ∃ (t : OwIdx 1 (qH + 1) → P.D) (s : P.seed),
      st.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩ ∧
      st.mem.arr 1 [] = some ⟨.inl .seed, s⟩ ∧
      ∀ ĩ v, st.mem.arr 22 ĩ = some v → ∃ i, ĩ = [i] ∧ v = ⟨.inl .D, t (fdhOwSlot qH i)⟩) ∧
  (∀ i, used FdhCvOrc.OT i = false → st.mem.arr 20 [] = none)

/-- The variables that the memory map `fdhOwLinkF` reads or defines. -/
def fdhOwLinkVars : List Var := [0, 1, 6, 8, 16, 20, 22, 24, 26, fdhTabVar]

/-- **The memory map at an array reads only the arrays it looks at.** Memories with the same
cells that agree on `1`, `6`, `16`, `20`, `30` and `y` are mapped to memories that agree on
`y`. -/
theorem fdhOwLinkF_arr_congr (m m' : Mem (fdhOwSig P 0 qH)) (y : Var) (hc : m.cell = m'.cell)
    (h : ∀ z, z ∈ [1, 6, 16, 20, fdhTabVar] ∨ z = y → m.arr z = m'.arr z) :
    (fdhOwLinkF P qH m).arr y = (fdhOwLinkF P qH m').arr y := by
  have hs : fdhOwSeed P qH m = fdhOwSeed P qH m' := by
    simp only [fdhOwSeed, h 1 (by simp)]
  have he : ∀ (ι : IdxEnv) (e : Exp (fdhOwSig P 0 qH)),
      (∀ z, e.occurs z = true → z ∈ [1, 6, 16, 20, fdhTabVar]) →
      e.eval (m.env ι) = e.eval (m'.env ι) := fun ι e hz =>
    Exp.eval_congr (e := m.env ι) (e' := m'.env ι) rfl (by simp only [Mem.env, hc]) e
      fun z hz' => Mem.env_congr ι (h z (Or.inl (hz z hz')))
  have hOx : ∀ ι, (fdhOwOxE P qH).eval (m.env ι) = (fdhOwOxE P qH).eval (m'.env ι) :=
    fun ι => he ι _ fun z hz => by
      simp [fdhOwOxE, Exp.occurs, Exp.occursList] at hz
      rcases hz with rfl | rfl <;> simp [fdhTabVar]
  have hOeq : ∀ ι, (fdhOwOeqE P qH).eval (m.env ι) = (fdhOwOeqE P qH).eval (m'.env ι) :=
    fun ι => he ι _ fun z hz => by
      simp [fdhOwOeqE, Exp.occurs, Exp.occursList] at hz
      rcases hz with rfl | rfl | rfl <;> simp [fdhTabVar]
  funext w
  simp only [fdhOwLinkF, hs, hOx, hOeq, h 16 (by simp), h 20 (by simp), h fdhTabVar (by simp)]
  split_ifs <;> subst_vars <;> simp only [h _ (Or.inr rfl)]

/-- **A write of a variable the memory map does not look at commutes with it.** -/
theorem fdhOwLinkF_write_other (m : Mem (fdhOwSig P 0 qH)) (ĩ : List ℕ) (x : Var)
    (v : Val (fdhOwSig P 0 qH)) (hx : x ∉ fdhOwLinkVars) :
    fdhOwLinkF P qH (m.write ĩ [(x, v)]) = (fdhOwLinkF P qH m).write ĩ [(x, v)] := by
  have hx' : x ∉ [1, 6, 16, 20, fdhTabVar] := fun h => hx (by
    simp only [fdhOwLinkVars, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
  have hF : ∀ y, y ≠ x → (fdhOwLinkF P qH (m.write ĩ [(x, v)])).arr y = (fdhOwLinkF P qH m).arr y :=
    fun y hy => fdhOwLinkF_arr_congr P qH _ _ y rfl fun z hz => by
      have hzx : z ≠ x := by
        rcases hz with hz | rfl
        · exact fun e => hx' (e ▸ hz)
        · exact hy
      simp [Mem.write, Function.update_of_ne hzx]
  have hxF : (fdhOwLinkF P qH (m.write ĩ [(x, v)])).arr x = (m.write ĩ [(x, v)]).arr x := by
    simp only [fdhOwLinkVars, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hx
    obtain ⟨h0, h1, -, h8, -, -, h22, h24, h26, h30⟩ := hx
    simp [fdhOwLinkF, h0, h1, h8, h22, h24, h26, fdhTabVar, h30]
  have hxm : (fdhOwLinkF P qH m).arr x = m.arr x := by
    simp only [fdhOwLinkVars, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hx
    obtain ⟨h0, h1, -, h8, -, -, h22, h24, h26, h30⟩ := hx
    simp [fdhOwLinkF, h0, h1, h8, h22, h24, h26, fdhTabVar, h30]
  refine Mem.ext_fields (funext fun y => funext fun w => ?_) rfl rfl
  by_cases hy : y = x
  · subst hy
    rw [hxF]
    simp [Mem.write, hxm]
  · rw [hF y hy]
    simp [Mem.write, Function.update_of_ne hy]

/-- **A write of a preimage to `22` is mapped to a write of its image** under the public key of
the seed. -/
theorem fdhOwLinkF_write_22 (m : Mem (fdhOwSig P 0 qH)) (ĩ : List ℕ) (s : P.seed)
    (hs : fdhOwSeed P qH m = some s) (x : P.D) :
    fdhOwLinkF P qH (m.write ĩ [(22, ⟨.inl .D, x⟩)]) =
      (fdhOwLinkF P qH m).write ĩ [(22, ⟨.inl .D, P.f (P.pkgen s) x⟩)] := by
  have hs' : fdhOwSeed P qH (m.write ĩ [(22, ⟨.inl .D, x⟩)]) = some s := by
    rw [← hs]
    simp [fdhOwSeed, Mem.write]
  have hF : ∀ y, y ≠ 22 → (fdhOwLinkF P qH (m.write ĩ [(22, ⟨.inl .D, x⟩)])).arr y =
      (fdhOwLinkF P qH m).arr y :=
    fun y hy => fdhOwLinkF_arr_congr P qH _ _ y rfl fun z hz => by
      have hzx : z ≠ 22 := by
        rcases hz with hz | rfl
        · intro e
          subst e
          simp [fdhTabVar] at hz
        · exact hy
      simp [Mem.write, Function.update_of_ne hzx]
  refine Mem.ext_fields (funext fun y => funext fun w => ?_) rfl rfl
  by_cases hy : y = 22
  · subst hy
    simp only [fdhOwLinkF, hs, hs']
    by_cases hw : w = ĩ
    · subst hw
      simp [Mem.write, fdhOwImg]
    · simp [Mem.write, Function.update_of_ne hw]
  · rw [hF y hy]
    simp [Mem.write, Function.update_of_ne hy]

/-- The variables whose arrays the memory map changes. -/
def fdhOwLinkChanged : List Var := [0, 1, 8, 22, 24, 26, fdhTabVar]

/-- The memory map agrees with the memory outside the variables it changes. -/
theorem fdhOwLinkF_agree (m : Mem (fdhOwSig P 0 qH)) :
    Mem.AgreeOn (fun x => x ∉ fdhOwLinkChanged) (fdhOwLinkF P qH m) m := by
  refine ⟨fun x hx => ?_, rfl, rfl⟩
  simp only [fdhOwLinkChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hx
  obtain ⟨h0, h1, h8, h22, h24, h26, h30⟩ := hx
  funext w
  simp [fdhOwLinkF, h0, h1, h8, h22, h24, h26, fdhTabVar, h30]

/-- The memory map defines the entries of `22` that the memory defines. -/
theorem fdhOwLinkF_isSome_22 (m : Mem (fdhOwSig P 0 qH)) (w : List ℕ) :
    ((fdhOwLinkF P qH m).arr 22 w).isSome = (m.arr 22 w).isSome := by
  simp only [fdhOwLinkF, show (22 : Var) ≠ 0 by decide, show (22 : Var) ≠ 1 by decide,
    show (22 : Var) ≠ 8 by decide, ite_false, ite_true]
  split <;> simp

/-- **A write of the index `16` of an opened preimage is mapped to that write and the answer
of `Ox`** in `24`. -/
theorem fdhOwLinkF_write_16 (m : Mem (fdhOwSig P 0 qH)) (j : ℕ) (v : Val (fdhOwSig P 0 qH)) :
    fdhOwLinkF P qH (m.write [j] [(16, v)]) =
      ((fdhOwLinkF P qH m).write [j] [(16, v)]).write [j]
        [(24, (fdhOwOxE P qH).eval ((m.write [j] [(16, v)]).env [(1, j)]))] := by
  have hc : ∀ y, y ≠ 16 → (m.write [j] [(16, v)]).arr y = m.arr y := fun y hy => by
    simp [Mem.write, Function.update_of_ne hy]
  have hs : fdhOwSeed P qH (m.write [j] [(16, v)]) = fdhOwSeed P qH m := by
    simp only [fdhOwSeed, hc 1 (by decide)]
  have hOeq : ∀ ι, (fdhOwOeqE P qH).eval ((m.write [j] [(16, v)]).env ι) =
      (fdhOwOeqE P qH).eval (m.env ι) := fun ι =>
    Exp.eval_congr (e := (m.write [j] [(16, v)]).env ι) (e' := m.env ι) rfl rfl _ fun z hz => by
      simp [fdhOwOeqE, Exp.occurs, Exp.occursList] at hz
      refine Mem.env_congr ι (hc z ?_)
      rcases hz with rfl | rfl | rfl <;> decide
  refine Mem.ext_fields (funext fun y => funext fun w => ?_) rfl rfl
  by_cases h16 : y = 16
  · subst h16
    have h : (fdhOwLinkF P qH (m.write [j] [(16, v)])).arr 16 = (m.write [j] [(16, v)]).arr 16 :=
      by funext w; simp [fdhOwLinkF, fdhTabVar]
    have h' : (fdhOwLinkF P qH m).arr 16 = m.arr 16 := by funext w; simp [fdhOwLinkF, fdhTabVar]
    rw [h]
    by_cases hw : w = [j]
    · subst hw
      simp [Mem.write]
    · simp [Mem.write, Function.update_of_ne hw, h']
  by_cases h24 : y = 24
  · subst h24
    by_cases hw : w = [j]
    · subst hw
      simp [fdhOwLinkF, Mem.write]
    · have hR : (((fdhOwLinkF P qH m).write [j] [(16, v)]).write [j]
          [(24, (fdhOwOxE P qH).eval ((m.write [j] [(16, v)]).env [(1, j)]))]).arr 24 w =
          (fdhOwLinkF P qH m).arr 24 w := by
        simp [Mem.write, Function.update_of_ne hw]
      rw [hR]
      rcases w with _ | ⟨j', _ | ⟨_, _⟩⟩
      · simp [fdhOwLinkF]
      · have hj : j' ≠ j := fun e => hw (e ▸ rfl)
        simp [fdhOwLinkF, fdhOwOxE, Exp.eval, Exp.evalList, Mem.env, Mem.write,
          Function.update_apply, IdxEnv.get, hj, fdhTabVar]
      · simp [fdhOwLinkF]
  · have hR : (((fdhOwLinkF P qH m).write [j] [(16, v)]).write [j]
        [(24, (fdhOwOxE P qH).eval ((m.write [j] [(16, v)]).env [(1, j)]))]).arr y w =
        (fdhOwLinkF P qH m).arr y w := by
      simp [Mem.write, Function.update_of_ne h16, Function.update_of_ne h24]
    rw [hR]
    simp only [fdhOwLinkF, hs, hOeq, hc fdhTabVar (by decide), hc 20 (by decide),
      hc 22 (by decide), hc y h16, h24, ite_false]

/-- **A write of the index `20` of a compared preimage is mapped to that write and the answer
of `Oeq`** in `26`. -/
theorem fdhOwLinkF_write_20 (m : Mem (fdhOwSig P 0 qH)) (v : Val (fdhOwSig P 0 qH)) :
    fdhOwLinkF P qH (m.write [] [(20, v)]) =
      ((fdhOwLinkF P qH m).write [] [(20, v)]).write []
        [(26, (fdhOwOeqE P qH).eval ((m.write [] [(20, v)]).env []))] := by
  have hc : ∀ y, y ≠ 20 → (m.write [] [(20, v)]).arr y = m.arr y := fun y hy => by
    simp [Mem.write, Function.update_of_ne hy]
  have hs : fdhOwSeed P qH (m.write [] [(20, v)]) = fdhOwSeed P qH m := by
    simp only [fdhOwSeed, hc 1 (by decide)]
  have hOx : ∀ ι, (fdhOwOxE P qH).eval ((m.write [] [(20, v)]).env ι) =
      (fdhOwOxE P qH).eval (m.env ι) := fun ι =>
    Exp.eval_congr (e := (m.write [] [(20, v)]).env ι) (e' := m.env ι) rfl rfl _ fun z hz => by
      simp [fdhOwOxE, Exp.occurs, Exp.occursList] at hz
      refine Mem.env_congr ι (hc z ?_)
      rcases hz with rfl | rfl <;> decide
  refine Mem.ext_fields (funext fun y => funext fun w => ?_) rfl rfl
  by_cases h20 : y = 20
  · subst h20
    have h : (fdhOwLinkF P qH (m.write [] [(20, v)])).arr 20 = (m.write [] [(20, v)]).arr 20 :=
      by funext w; simp [fdhOwLinkF, fdhTabVar]
    have h' : (fdhOwLinkF P qH m).arr 20 = m.arr 20 := by funext w; simp [fdhOwLinkF, fdhTabVar]
    rw [h]
    by_cases hw : w = []
    · subst hw
      simp [Mem.write]
    · simp [Mem.write, Function.update_of_ne hw, h']
  by_cases h26 : y = 26
  · subst h26
    by_cases hw : w = []
    · subst hw
      simp [fdhOwLinkF, Mem.write]
    · have hR : (((fdhOwLinkF P qH m).write [] [(20, v)]).write []
          [(26, (fdhOwOeqE P qH).eval ((m.write [] [(20, v)]).env []))]).arr 26 w =
          (fdhOwLinkF P qH m).arr 26 w := by
        simp [Mem.write, Function.update_of_ne hw]
      rw [hR]
      simp [fdhOwLinkF, hw]
  · have hR : (((fdhOwLinkF P qH m).write [] [(20, v)]).write []
        [(26, (fdhOwOeqE P qH).eval ((m.write [] [(20, v)]).env []))]).arr y w =
        (fdhOwLinkF P qH m).arr y w := by
      simp [Mem.write, Function.update_of_ne h20, Function.update_of_ne h26]
    rw [hR]
    simp only [fdhOwLinkF, hs, hOx, hc fdhTabVar (by decide), hc 16 (by decide),
      hc 22 (by decide), hc y h20, h26, ite_false]

/-- **A write of the argument `6` of the test oracle commutes with the memory map** before the
comparison `20` of the test oracle. -/
theorem fdhOwLinkF_write_6 (m : Mem (fdhOwSig P 0 qH)) (ĩ : List ℕ) (v : Val (fdhOwSig P 0 qH))
    (h20 : m.arr 20 [] = none) :
    fdhOwLinkF P qH (m.write ĩ [(6, v)]) = (fdhOwLinkF P qH m).write ĩ [(6, v)] := by
  have hc : ∀ y, y ≠ 6 → (m.write ĩ [(6, v)]).arr y = m.arr y := fun y hy => by
    simp [Mem.write, Function.update_of_ne hy]
  have hs : fdhOwSeed P qH (m.write ĩ [(6, v)]) = fdhOwSeed P qH m := by
    simp only [fdhOwSeed, hc 1 (by decide)]
  have hOx : ∀ ι, (fdhOwOxE P qH).eval ((m.write ĩ [(6, v)]).env ι) =
      (fdhOwOxE P qH).eval (m.env ι) := fun ι =>
    Exp.eval_congr (e := (m.write ĩ [(6, v)]).env ι) (e' := m.env ι) rfl rfl _ fun z hz => by
      simp [fdhOwOxE, Exp.occurs, Exp.occursList] at hz
      refine Mem.env_congr ι (hc z ?_)
      rcases hz with rfl | rfl <;> decide
  refine Mem.ext_fields (funext fun y => funext fun w => ?_) rfl rfl
  by_cases h6 : y = 6
  · subst h6
    have h : (fdhOwLinkF P qH (m.write ĩ [(6, v)])).arr 6 = (m.write ĩ [(6, v)]).arr 6 :=
      by funext w; simp [fdhOwLinkF, fdhTabVar]
    have h' : (fdhOwLinkF P qH m).arr 6 = m.arr 6 := by funext w; simp [fdhOwLinkF, fdhTabVar]
    rw [h]
    by_cases hw : w = ĩ
    · subst hw
      simp [Mem.write]
    · simp [Mem.write, Function.update_of_ne hw, h']
  · have hR : ((fdhOwLinkF P qH m).write ĩ [(6, v)]).arr y w = (fdhOwLinkF P qH m).arr y w := by
      simp [Mem.write, Function.update_of_ne h6]
    rw [hR]
    simp only [fdhOwLinkF, hs, hOx, hc fdhTabVar (by decide), hc 16 (by decide),
      hc 22 (by decide), hc 20 (by decide), hc y h6, h20, Option.isSome_none, Bool.false_eq_true,
      and_false, ite_false]

/-- Writes of variables the memory map does not look at commute with it. -/
theorem fdhOwLinkF_write_list (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val (fdhOwSig P 0 qH))) (m : Mem (fdhOwSig P 0 qH)),
      (∀ b ∈ bs, b.1 ∉ fdhOwLinkVars) →
      fdhOwLinkF P qH (m.write ĩ bs) = (fdhOwLinkF P qH m).write ĩ bs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    have e : ∀ m' : Mem (fdhOwSig P 0 qH), m'.write ĩ (b :: bs) = (m'.write ĩ [b]).write ĩ bs :=
      fun _ => rfl
    rw [e, e, fdhOwLinkF_write_list ĩ bs _ fun b' hb' => h b' (by simp [hb']),
      fdhOwLinkF_write_other P qH m ĩ b.1 b.2 (h b (by simp))]

/-- The table of key pairs of the memory map: the key pair of the seed. -/
theorem fdhOwLinkF_arr_0 (m : Mem (fdhOwSig P 0 qH)) (s : P.seed)
    (hs : fdhOwSeed P qH m = some s) :
    (fdhOwLinkF P qH m).arr 0 [] = some ⟨Sum.inr FdhOwTy.ks, fun _ => (P.pkgen s, P.skgen s)⟩ := by
  simp [fdhOwLinkF, hs]

/-- The table of preimages of the memory map: the table `30`. -/
theorem fdhOwLinkF_arr_1 (m : Mem (fdhOwSig P 0 qH)) :
    (fdhOwLinkF P qH m).arr 1 = m.arr fdhTabVar := by
  funext w
  simp [fdhOwLinkF]

/-- The public key of the memory map: that of the seed. -/
theorem fdhOwLinkF_arr_8 (m : Mem (fdhOwSig P 0 qH)) (s : P.seed)
    (hs : fdhOwSeed P qH m = some s) :
    (fdhOwLinkF P qH m).arr 8 [] = some ⟨.inl .pkey, P.pkgen s⟩ := by
  simp [fdhOwLinkF, hs]

/-- The images of the memory map: the images of the preimages `22` under the public key. -/
theorem fdhOwLinkF_arr_22 (m : Mem (fdhOwSig P 0 qH)) (s : P.seed)
    (hs : fdhOwSeed P qH m = some s) (w : List ℕ) :
    (fdhOwLinkF P qH m).arr 22 w = (m.arr 22 w).map (fdhOwImg P qH s) := by
  simp [fdhOwLinkF, hs]

/-- **The hash oracle**: after the write of its argument, the body of the hash oracle of the eager
form of game 13 and of the left plug simulate one another through `fdhOwLinkF`, at a memory
holding the table, the seed and preimages of `22` read off the table. -/
theorem fdhOwLink_sim_OH (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH)) (i : ℕ)
    (t : OwIdx 1 (qH + 1) → P.D) (s : P.seed)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩)
    (h1 : m.arr 1 [] = some ⟨.inl .seed, s⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v → ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhOwSlot qH k)⟩) :
    Sim ρ (fdhOwLinkF P qH) id ((fdhOwOHE P qH).lower ρ [(0, i)])
      ((fdhOwOHD P qH).lower ρ [(0, i)]) (m, []) (fdhOwLinkF P qH m, []) := by
  have hs : fdhOwSeed P qH m = some s := by simp [fdhOwSeed, h1]
  refine sim_find ?_ fun r hr => ?_
  · refine FindQ.dist_congr_defd (X := fun x => x ∉ fdhOwLinkChanged) (Y := (· = 22))
      (fdhOwLinkF_agree P qH m) (fun y hy w => by subst hy; exact fdhOwLinkF_isSome_22 P qH m w)
      ρ _ _ ?_ ?_
    · intro br hbr x hx
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx <;>
        rcases hx with rfl | rfl | rfl | rfl <;> decide
    · intro br hbr d hd
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> simp at hd <;> rcases hd with rfl | rfl <;>
        simp [fdhOwLinkChanged, fdhTabVar]
  rcases r with _ | ⟨j, vs⟩
  · refine sim_readL (sim_readR ρ (sim_write ?_))
    erw [fdhOwAt_evalList P qH m t h30 i]
    have hvD : Exp.evalList ((fdhOwLinkF P qH m).env [(0, i)])
        [Exp.app (fdhOwB FdhCvFn.f) [Exp.app (Sum.inr FdhOwFn.pkAt) [Exp.var 0 [], Exp.idx 0],
          Exp.app (Sum.inr FdhOwFn.at) [Exp.var 1 [], Exp.idx 0, Exp.idx 0]]] =
        [⟨.inl .D, P.f (P.pkgen s) (t (fdhOwSlot qH i))⟩] := by
      simp only [Exp.evalList, Exp.eval, Mem.env, fdhOwLinkF_arr_0 P qH m s hs,
        fdhOwLinkF_arr_1, h30, List.map_nil, Option.getD_some]
      erw [fdhOw_interp_pkAt P qH _ i, fdhOw_interp_at P qH t i i, fdhOw_interp_f]
      rfl
    simp only [hvD, List.headD_cons]
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, h1]
      erw [fdhOw_interp_pkgen, fdhOw_interp_f]
    · exact fdhOwLinkF_write_22 P qH m _ s hs _
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
    rw [hbr] at hbr'
    cases hbr'
    refine sim_write ?_
    rcases j with _ | _ | j
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals, IdxEnv.get] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', rfl⟩ := h22 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read ?_ (sim_pure _ ?_ rfl)
      · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, findBind,
          Branches.vars, Branches.query, Function.update_apply, h1, hv,
          fdhOwLinkF_arr_22 P qH m s hs,
          fdhOwImg]
        erw [fdhOw_interp_pkgen, fdhOw_interp_f]
      · exact fdhOwLinkF_write_list P qH _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhOwLinkVars, fdhTabVar])
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read ?_ (sim_pure _ ?_ rfl)
      · have h21 : (fdhOwLinkF P qH m).arr 21 = m.arr 21 := (fdhOwLinkF_agree P qH m).1 21 (by
          simp [fdhOwLinkChanged, fdhTabVar])
        have h10 : (fdhOwLinkF P qH m).arr 10 = m.arr 10 := (fdhOwLinkF_agree P qH m).1 10 (by
          simp [fdhOwLinkChanged, fdhTabVar])
        simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, findBind,
          Branches.vars, Branches.query, Function.update_apply, h1, h21,
          fdhOwLinkF_arr_8 P qH m s hs]
        erw [fdhOw_interp_pkgen]
      · exact fdhOwLinkF_write_list P qH _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhOwLinkVars, fdhTabVar])
    · simp [Branches.query] at hbr

/-- The entry `at(tab, j, k)` of the table at the slot of the instance `j` and the index `k` is
the entry at the slot of `k`: there is one key. -/
theorem fdhOwSlot_key (j k : ℕ) : (fdhTabSlot 0 j, fdhTabSlot qH k) = fdhOwSlot qH k := by
  simp only [fdhOwSlot, Prod.mk.injEq, and_true]
  exact Fin.ext (by simp [fdhTabSlot])

/-- **The signing oracle**: after the write of its argument, the body of the signing oracle of
the eager form of game 13 and of the left plug simulate one another through `fdhOwLinkF`, at a
memory holding the table and preimages of `22` read off the table. -/
theorem fdhOwLink_sim_OS (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH)) (j : ℕ)
    (t : OwIdx 1 (qH + 1) → P.D)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v → ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhOwSlot qH k)⟩) :
    Sim ρ (fdhOwLinkF P qH) id ((fdhOwOSE P qH).lower ρ [(1, j)])
      ((fdhOwOSD P qH).lower ρ [(1, j)]) (m, []) (fdhOwLinkF P qH m, []) := by
  refine sim_find ?_ fun r hr => ?_
  · refine FindQ.dist_congr_defd (X := fun x => x ∉ fdhOwLinkChanged) (Y := (· = 22))
      (fdhOwLinkF_agree P qH m) (fun y hy w => by subst hy; exact fdhOwLinkF_isSome_22 P qH m w)
      ρ _ _ ?_ ?_
    · intro br hbr x hx
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx <;>
        rcases hx with rfl | rfl | rfl | rfl <;> decide
    · intro br hbr d hd
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> simp at hd <;> rcases hd with rfl | rfl <;>
        simp [fdhOwLinkChanged, fdhTabVar]
  rcases r with _ | ⟨i, vs⟩
  · refine sim_sample fun x _ => sim_write ?_
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · have h21 : (fdhOwLinkF P qH m).arr 21 = m.arr 21 := (fdhOwLinkF_agree P qH m).1 21 (by
        simp [fdhOwLinkChanged, fdhTabVar])
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write]
    · exact (fdhOwLinkF_write_list P qH _ _ _ (by simp [fdhOwLinkVars, fdhTabVar]))
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
    rw [hbr] at hbr'
    cases hbr'
    refine sim_write ?_
    rcases i with _ | _ | i
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals, IdxEnv.get] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', rfl⟩ := h22 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [Branches.lowerAt, Body.lower]
      have hE : (fdhOwOxE P qH).eval ((m.write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]).env
          [(1, j)]) = ⟨.inl .D, t (fdhOwSlot qH k)⟩ := by
        have h30' : m.arr 30 [] = some ⟨Sum.inr FdhOwTy.tab, t⟩ := h30
        simp [fdhOwOxE, Exp.eval, Exp.evalList, Mem.env, Mem.write, Function.update_apply,
          IdxEnv.get, fdhTabVar, h30']
        erw [fdhOw_interp_at P qH t j k, fdhOwSlot_key]
      have hD : Exp.evalList ((((fdhOwLinkF P qH m).write [j]
          [(16, (fdhOwSig P 0 qH).idxVal k)])).env [(1, j)])
          [Exp.app (Sum.inr FdhOwFn.at) [Exp.var 1 [], Exp.idx 1, Exp.var 16 [Exp.idx 1]]] =
          [⟨.inl .D, t (fdhOwSlot qH k)⟩] := by
        simp [Exp.eval, Exp.evalList, Mem.env, Mem.write, Function.update_apply,
          IdxEnv.get, fdhOwLinkF_arr_1, h30]
        erw [fdhOw_interp_at P qH t j k, fdhOwSlot_key]
      simp only [findBind, Branches.vars, Branches.query, List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
        List.map_nil, IdxEnv.vals]
      refine sim_readR ρ (sim_writeR ρ (sim_read ?_ (sim_pure _ ?_ rfl)))
      · simp only [List.map_cons, List.map_nil, hD, List.headD_cons]
        simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, Function.update_apply, IdxEnv.get, hv]
      · simp only [List.map_cons, List.map_nil, hD, List.headD_cons, id]
        rw [fdhOwLinkF_write_16, hE]
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read ?_ (sim_pure _ ?_ rfl)
      · have h21 : (fdhOwLinkF P qH m).arr 21 = m.arr 21 := (fdhOwLinkF_agree P qH m).1 21 (by
          simp [fdhOwLinkChanged, fdhTabVar])
        have h15 : (fdhOwLinkF P qH m).arr 15 = m.arr 15 := (fdhOwLinkF_agree P qH m).1 15 (by
          simp [fdhOwLinkChanged, fdhTabVar])
        simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, findBind,
          Branches.vars, Branches.query, Function.update_apply, h21, h15]
      · exact fdhOwLinkF_write_list P qH _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhOwLinkVars, fdhTabVar])
    · simp [Branches.query] at hbr

/-- The tail of the test oracle once the comparison holds: the search of a signed message, and
`forge` when there is none. -/
def fdhOwOTTail : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(7, 1)] [(3, [.var 7 []])]
      (.app (fdhOwB .eq_bitstring) [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
    (.event FdhCvEv.forge [.app (fdhOwB .tuple_unit) []] .yield)

/-- The tail of the test oracle simulates itself through `fdhOwLinkF`. -/
theorem fdhOwLink_sim_OTTail (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH))
    (ev : List ((fdhOwSig P 0 qH).EvName × List (Val (fdhOwSig P 0 qH)))) :
    Sim ρ (fdhOwLinkF P qH) id ((fdhOwOTTail P qH).lower ρ []) ((fdhOwOTTail P qH).lower ρ [])
      (m, ev) (fdhOwLinkF P qH m, ev) := by
  refine sim_find ?_ fun r hr => ?_
  · refine FindQ.dist_congr (X := fun x => x ∉ fdhOwLinkChanged) (fdhOwLinkF_agree P qH m) ρ _ _ ?_
    intro br hbr x hx
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    subst hbr
    simp only [Exp.occursList, Exp.occurs, List.any_cons, List.any_nil, Bool.or_eq_true,
      beq_iff_eq, Bool.or_false] at hx
    simp only [or_assoc] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases r with _ | ⟨i, vs⟩
  · refine sim_read ?_ (sim_event (sim_pure _ rfl rfl))
    simp [Exp.evalList, Exp.eval]
  · obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    refine sim_write ?_
    rcases i with _ | i
    · obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
      rw [hbr] at hbr'
      cases hbr'
      simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      exact sim_pure _ (fdhOwLinkF_write_list P qH _ _ _ (by
        simp [findBind, Branches.vars, Branches.query, fdhOwLinkVars, fdhTabVar])) rfl
    · simp [Branches.query] at hbr

/-- **The test oracle**: after the write of its arguments, the body of the test oracle of the
eager form of game 13 and of the left plug simulate one another through `fdhOwLinkF`, at a memory
holding the table and preimages of `22` read off the table. -/
theorem fdhOwLink_sim_OT (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH))
    (t : OwIdx 1 (qH + 1) → P.D)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v → ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhOwSlot qH k)⟩) :
    Sim ρ (fdhOwLinkF P qH) id ((fdhOwOTE P qH).lower ρ [])
      ((fdhOwOTD P qH).lower ρ []) (m, []) (fdhOwLinkF P qH m, []) := by
  refine sim_find ?_ fun r hr => ?_
  · refine FindQ.dist_congr_defd (X := fun x => x ∉ fdhOwLinkChanged) (Y := (· = 22))
      (fdhOwLinkF_agree P qH m) (fun y hy w => by subst hy; exact fdhOwLinkF_isSome_22 P qH m w)
      ρ _ _ ?_ ?_
    · intro br hbr x hx
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      simp [Exp.occursList, Exp.occurs] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro br hbr d hd
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      simp at hd
      rcases hd with rfl | rfl <;> simp [fdhOwLinkChanged, fdhTabVar]
  rcases r with _ | ⟨i, vs⟩
  · exact sim_pure _ rfl rfl
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
    rw [hbr] at hbr'
    cases hbr'
    refine sim_write ?_
    rcases i with _ | i
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', rfl⟩ := h22 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [findBind, Branches.vars, Branches.query, List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
        List.map_nil, IdxEnv.vals, Branches.lowerAt]
      have h30' : m.arr 30 [] = some ⟨Sum.inr FdhOwTy.tab, t⟩ := h30
      have h6 : (fdhOwLinkF P qH m).arr 6 = m.arr 6 := (fdhOwLinkF_agree P qH m).1 6 (by
        simp [fdhOwLinkChanged, fdhTabVar])
      have hE : (fdhOwOeqE P qH).eval ((m.write [] [(20, (fdhOwSig P 0 qH).idxVal k)]).env []) =
          (fdhOwSig P 0 qH).interp (fdhOwB .eq_D) [(m.arr 6 []).getD (fdhOwSig P 0 qH).dfltVal,
            ⟨.inl .D, t (fdhOwSlot qH k)⟩] := by
        simp [fdhOwOeqE, Exp.eval, Exp.evalList, Mem.env, Mem.write, Function.update_apply,
          fdhTabVar, h30']
        erw [fdhOw_interp_at P qH t k k, fdhOwSlot_key]
      have hD : Exp.evalList ((((fdhOwLinkF P qH m).write []
          [(20, (fdhOwSig P 0 qH).idxVal k)])).env [])
          [Exp.app (fdhOwB FdhCvFn.eq_D) [Exp.var 6 [], Exp.app (Sum.inr FdhOwFn.at) [Exp.var 1 [],
            Exp.var 20 [], Exp.var 20 []]]] =
          [(fdhOwSig P 0 qH).interp (fdhOwB .eq_D) [(m.arr 6 []).getD (fdhOwSig P 0 qH).dfltVal,
            ⟨.inl .D, t (fdhOwSlot qH k)⟩]] := by
        simp [Exp.eval, Exp.evalList, Mem.env, Mem.write, Function.update_apply,
          fdhOwLinkF_arr_1, h30, h6]
        erw [fdhOw_interp_at P qH t k k, fdhOwSlot_key]
      have hmem : fdhOwLinkF P qH (m.write [] [(20, (fdhOwSig P 0 qH).idxVal k)]) =
          ((fdhOwLinkF P qH m).write [] [(20, (fdhOwSig P 0 qH).idxVal k)]).write []
            [(26, (fdhOwSig P 0 qH).interp (fdhOwB .eq_D)
              [(m.arr 6 []).getD (fdhOwSig P 0 qH).dfltVal,
                ⟨.inl .D, t (fdhOwSlot qH k)⟩])] := by
        rw [fdhOwLinkF_write_20, hE]
      refine sim_readR ρ (sim_writeR ρ (sim_read ?_ ?_))
      · simp only [hD, List.headD_cons]
        simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, Function.update_apply, 
          IdxEnv.vals, hv]
      · simp only [List.map_nil, hD, List.headD_cons, IdxEnv.vals]
        split
        · rw [← hmem]
          exact fdhOwLink_sim_OTTail P qH ρ _ []
        · exact sim_pure _ hmem rfl
    · simp [Branches.query] at hbr

/-- **A call of the hash oracle of the eager form of game 13 writes a preimage read off the
table**: after the run of its body at the instance `i`, the entry `22[i]` is unchanged or the
entry of the table at the slot of `i`. -/
theorem fdhOwOHE_run_22 (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH)) (i : ℕ)
    (ev : List ((fdhOwSig P 0 qH).EvName × List (Val (fdhOwSig P 0 qH))))
    (t : OwIdx 1 (qH + 1) → P.D) (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩)
    {o : Out (fdhOwSig P 0 qH)} {s' : HSt (fdhOwSig P 0 qH)}
    (hr : (Prog.run (memH ρ) ((fdhOwOHE P qH).lower ρ [(0, i)]) (m, ev)).Returns (o, s')) :
    s'.1.arr 22 [i] = m.arr 22 [i] ∨
      s'.1.arr 22 [i] = some ⟨.inl .D, t (fdhOwSlot qH i)⟩ := by
  simp only [fdhOwOHE, Body.lower, Prog.run, memH, OracleAdv.bind,
    OracleAdv.returns_rand_iff] at hr
  obtain ⟨b, -, hb⟩ := hr
  rcases b with _ | ⟨j, vs⟩
  · right
    simp only [Prog.run, memH, OracleAdv.bind, OracleAdv.returns_ret_iff] at hb
    erw [fdhOwAt_evalList P qH m t h30 i] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj hb
    simp [Mem.write, IdxEnv.vals]
  · left
    rcases j with _ | _ | j <;>
      simp only [Branches.lowerAt, Body.lower, Prog.run, memH, OracleAdv.bind,
        OracleAdv.returns_ret_iff] at hb <;>
      obtain ⟨-, rfl⟩ := Prod.mk.inj hb <;>
      exact congrFun (Mem.write_arr_eq_of_not_mem _ _ _ _ (by
        first
        | (simp [findBind, Branches.vars, Branches.query]; done)
        | (simp [findBind, Branches.vars, Branches.query]
           intro x y h
           rcases vs with _ | ⟨_, _⟩ <;> simp_all))) [i]

/-- The guards of the eager form of game 13 are empty. -/
theorem fdhCvG₁₃E_guards (qS : ℕ) :
    (fdhCvG₁₃E P qH qS).allDecl (fun _ _ g => g.isEmpty) = true := by
  rfl

/-- The guards of the left plug without its cell at a mapped memory hold as those of the eager
form of game 13: both are empty. -/
theorem fdhOwLink_guardOk (qS : ℕ) (ρ : ParamVal) (m m' : Mem (fdhOwSig P 0 qH)) (av : AvailMap)
    (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (((fdhCvG₁₃E P qH qS).mapBody (fdhOwLinkT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).guardOk ρ m av o ĩ =
      (fdhCvG₁₃E P qH qS).guardOk ρ m' av o ĩ := by
  unfold Pkg.guardOk
  rw [Pkg.guard?_withInit, Pkg.guard?_mapBody]
  cases h : (fdhCvG₁₃E P qH qS).guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    obtain ⟨_, _, hgd⟩ := Pkg.allDecl_guard? ρ _ _ (fdhCvG₁₃E_guards P qH qS) h
    simp only [List.isEmpty_iff] at hgd
    subst hgd
    rfl

/-- **The first activation**: the call of the initial oracle of the eager form of game 13, which
draws the table and the seed, and the call of the initial oracle of the left plug, which draws the
key pairs and the table, simulate one another through `fdhOwLinkF`. -/
theorem fdhOwLink_sim_Ogen (qS : ℕ) (ρ : ParamVal) (vs : List (Val (fdhOwSig P 0 qH))) :
    Sim ρ (fdhOwLinkF P qH) id
      ((fdhCvG₁₃E P qH qS).callProg ρ false [] [] vs (fdhOwOgenE P qH))
      ((((fdhCvG₁₃E P qH qS).mapBody (fdhOwLinkT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).callProg ρ false [] [] vs (fdhOwOgenD P qH))
      ((fdhCvG₁₃E P qH qS).initMem, []) ((fdhCvG₁₃E P qH qS).initMem, []) := by
  have hL : runL ρ ((fdhCvG₁₃E P qH qS).callProg ρ false [] [] vs (fdhOwOgenE P qH))
      ((fdhCvG₁₃E P qH qS).initMem, []) =
      ((fdhOwSig P 0 qH).dist (Sum.inr FdhOwTy.tab)).bind fun t =>
        ((fdhOwSig P 0 qH).dist (.inl .seed)).bind fun sd =>
          PMF.pure (((.ret (Exp.evalList ((((((fdhCvG₁₃E P qH qS).initMem.write []
            [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).write []
            [(1, ⟨.inl .seed, sd⟩)])).env []) [fdhOwPkE P qH]), some 1),
            ((((fdhCvG₁₃E P qH qS).initMem.write []
              [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write []
              []).write [] [(1, ⟨.inl .seed, sd⟩)], [])), ()) := rfl
  have hR : runL ρ ((((fdhCvG₁₃E P qH qS).mapBody (fdhOwLinkT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).callProg ρ false [] [] vs (fdhOwOgenD P qH))
      ((fdhCvG₁₃E P qH qS).initMem, []) =
      ((fdhOwSig P 0 qH).dist (Sum.inr FdhOwTy.ks)).bind fun k =>
        ((fdhOwSig P 0 qH).dist (Sum.inr FdhOwTy.tab)).bind fun t =>
          PMF.pure (((.ret (Exp.evalList (((((((fdhCvG₁₃E P qH qS).initMem.write []
            [(0, ⟨Sum.inr FdhOwTy.ks, k⟩)]).write []
            [(1, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).write []
            [(8, (Exp.evalList (((((fdhCvG₁₃E P qH qS).initMem.write []
            [(0, ⟨Sum.inr FdhOwTy.ks, k⟩)]).write []
            [(1, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).env [])
            [.app (Sum.inr FdhOwFn.pkAt) [.var 0 [], .app (Sum.inr FdhOwFn.idx0) []]]).headD
              (fdhOwSig P 0 qH).dfltVal)])).env []) [.var 8 []]), some 1),
            ((((((fdhCvG₁₃E P qH qS).initMem.write []
            [(0, ⟨Sum.inr FdhOwTy.ks, k⟩)]).write []
            [(1, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).write []
            [(8, (Exp.evalList (((((fdhCvG₁₃E P qH qS).initMem.write []
            [(0, ⟨Sum.inr FdhOwTy.ks, k⟩)]).write []
            [(1, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).env [])
            [.app (Sum.inr FdhOwFn.pkAt) [.var 0 [], .app (Sum.inr FdhOwFn.idx0) []]]).headD
              (fdhOwSig P 0 qH).dfltVal)]), [])), ()) := rfl
  have hks : (fdhOwSig P 0 qH).dist (Sum.inr FdhOwTy.ks) =
      ((fdhOwSig P 0 qH).dist (.inl .seed)).map fun sd =>
        (show (fdhOwSig P 0 qH).Car (Sum.inr FdhOwTy.ks) from
          fun _ => (P.pkgen sd, P.skgen sd)) := by
    change (PMF.piFin fun _ => (fdhTdp P).keygen) = (PMF.uniformFintype P.seed).map _
    simp only [PMF.piFin, fdhTdp, PMF.pure_bind]
    rw [PMF.bind_map, ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun sd => congrArg _ (funext fun i => ?_))
    fin_cases i
    rfl
  unfold Sim
  erw [hL, hR]
  rw [hks]
  simp only [PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_comm]
  erw [PMF.bind_map]
  refine congrArg _ (funext fun sd => congrArg _ (funext fun t => ?_))
  congr 1
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · simp only [Exp.evalList, Exp.eval, Mem.env]
    simp [Mem.write, fdhOw_interp_idx0, fdhOw_interp_pkAt]
    exact fdhOw_interp_pkgen P qH sd
  · simp only [fdhOwLinkF, Mem.write, Pkg.initMem]
    congr 1
    funext x ĩ
    split_ifs <;> subst_vars <;>
      simp [fdhTabVar, fdhOwSeed, Function.update_apply, Exp.evalList, Exp.eval, Mem.env,
        fdhOw_interp_idx0, fdhOw_interp_pkAt, *] <;>
      first | exact ⟨sd, rfl, rfl⟩ | (split <;> rfl) | simp_all [fdhTabVar]

/-- **The calls of the eager form of game 13 and of the left plug simulate one another** at an
unused instance, on the invariant `fdhOwLinkInv`. -/
theorem fdhOwLink_step (qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhOwSig P 0 qH))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (a : (fdhCvIface P qH qS).Arg o) (ι : IdxEnv) (xs : List (Var × (fdhOwSig P 0 qH).Ty))
    (b : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)))
    (hinv : fdhOwLinkInv P qH qS st used) (hu : used o i = false)
    (hi : (fdhCvG₁₃E P qH qS).inst? ρ st.avail o ((fdhOwEnc P 0 qH qH qS).idx o i) =
      some (ι, xs, b)) :
    Sim ρ (fdhOwLinkF P qH) id
      ((fdhCvG₁₃E P qH qS).callProg ρ st.started ι xs ((fdhOwEnc P 0 qH qH qS).arg o a) b)
      ((((fdhCvG₁₃E P qH qS).mapBody (fdhOwLinkT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).callProg ρ st.started ι xs
          ((fdhOwEnc P 0 qH qH qS).arg o a) (fdhOwLinkT P qH b))
      (st.mem, []) (fdhOwLinkF P qH st.mem, []) := by
  obtain ⟨hwf, hpre, hpost, hOT⟩ := hinv
  have hstart : o ≠ FdhCvOrc.Ogen → st.started = true := fun ho => by
    cases h : st.started
    · obtain ⟨-, hav⟩ := hpre h
      rw [hav, fdhCvG₁₃E_inst_init P qH qS ρ o _ ho] at hi
      cases hi
    · rfl
  cases o with
  | Ogen =>
    have hs : st.started = false := by
      cases h : st.started
      · rfl
      · exact absurd ((hpost h).1 i) (by simp [hu])
    obtain ⟨hm, -⟩ := hpre hs
    have he := fdhCvG₁₃E_inst_Ogen P qH qS ρ hwf hi
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hs, hm, fdhOwLinkT_Ogen, fdhOwLinkF_initMem]
    exact fdhOwLink_sim_Ogen P qH qS ρ _
  | OH =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h22⟩ := (hpost hs).2
    have he := fdhCvG₁₃E_inst_OH P qH qS ρ hwf _ hi
    cases he
    rw [hs, fdhOwLinkT_OH]
    refine sim_write ?_
    have hx : ∀ x, x ≠ 2 → (st.mem.write (IdxEnv.vals [(0, (i : Fin qH).val)])
        ((List.map Prod.fst
            [(2, (Sum.inl FdhCvTy.bitstring : (fdhOwSig P 0 qH).Ty))]).zip
          ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OH a))).arr x = st.mem.arr x := fun x hx =>
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by
        intro h
        simp only [List.map_cons, List.map_nil, List.mem_map] at h
        obtain ⟨p, hp, rfl⟩ := h
        exact hx (List.mem_singleton.1 (List.of_mem_zip hp).1))
    rw [← fdhOwLinkF_write_list P qH _ _ st.mem (by
      intro b hb
      obtain ⟨p, hp, hpb⟩ := List.mem_map.1 (List.of_mem_zip hb).1
      rw [List.mem_singleton.1 hp] at hpb
      rw [← hpb]
      simp [fdhOwLinkVars, fdhTabVar])]
    exact fdhOwLink_sim_OH P qH ρ _ _ t sd ((congrFun (hx fdhTabVar (by decide)) []).trans h30)
      ((congrFun (hx 1 (by decide)) []).trans h1)
      fun ĩ v h => h22 ĩ v ((congrFun (hx 22 (by decide)) ĩ).symm.trans h)
  | OS =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h22⟩ := (hpost hs).2
    have he := fdhCvG₁₃E_inst_OS P qH qS ρ hwf _ hi
    cases he
    rw [hs, fdhOwLinkT_OS]
    refine sim_write ?_
    have hx : ∀ x, x ≠ 3 → (st.mem.write (IdxEnv.vals [(1, (i : Fin qS).val)])
        ((List.map Prod.fst
            [(3, (Sum.inl FdhCvTy.bitstring : (fdhOwSig P 0 qH).Ty))]).zip
          ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OS a))).arr x = st.mem.arr x := fun x hx =>
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by
        intro h
        simp only [List.map_cons, List.map_nil, List.mem_map] at h
        obtain ⟨p, hp, rfl⟩ := h
        exact hx (List.mem_singleton.1 (List.of_mem_zip hp).1))
    rw [← fdhOwLinkF_write_list P qH _ _ st.mem (by
      intro b hb
      obtain ⟨p, hp, hpb⟩ := List.mem_map.1 (List.of_mem_zip hb).1
      rw [List.mem_singleton.1 hp] at hpb
      rw [← hpb]
      simp [fdhOwLinkVars, fdhTabVar])]
    exact fdhOwLink_sim_OS P qH ρ _ _ t ((congrFun (hx fdhTabVar (by decide)) []).trans h30)
      fun ĩ v h => h22 ĩ v ((congrFun (hx 22 (by decide)) ĩ).symm.trans h)
  | OT =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h22⟩ := (hpost hs).2
    have h20 := hOT i hu
    have he := fdhCvG₁₃E_inst_OT P qH qS ρ hwf hi
    cases he
    rw [hs, fdhOwLinkT_OT]
    refine sim_write ?_
    have hargs : ∀ m : Mem (fdhOwSig P 0 qH), m.arr 20 [] = none →
        fdhOwLinkF P qH (m.write (IdxEnv.vals []) ((List.map Prod.fst
          ([(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)] :
            List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
            ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a))) =
        (fdhOwLinkF P qH m).write (IdxEnv.vals []) ((List.map Prod.fst
          ([(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)] :
            List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
            ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a)) := fun m hm => by
      have e : ∀ m' : Mem (fdhOwSig P 0 qH), m'.write (IdxEnv.vals []) ((List.map Prod.fst
          ([(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)] :
            List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
            ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a)) =
          (m'.write [] [(5,
              (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.bitstring, a.1⟩)]).write []
            [(6, (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.D, a.2⟩)] := fun _ => rfl
      rw [e, e, fdhOwLinkF_write_6 P qH _ _ _ (by
          rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)]; exact hm),
        fdhOwLinkF_write_other P qH _ _ _ _ (by simp [fdhOwLinkVars, fdhTabVar])]
    have hx : ∀ x, x ≠ 5 → x ≠ 6 → (st.mem.write (IdxEnv.vals []) ((List.map Prod.fst
          ([(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)] :
            List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
            ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a))).arr x = st.mem.arr x :=
      fun x h5 h6 => by
        change ((st.mem.write [] [(5,
              (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.bitstring, a.1⟩)]).write []
            [(6, (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.D, a.2⟩)]).arr x = _
        rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using h6),
          Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using h5)]
    dsimp only
    erw [← hargs st.mem h20]
    exact fdhOwLink_sim_OT P qH ρ _ t
      ((congrFun (hx fdhTabVar (by decide) (by decide)) []).trans h30)
      fun ĩ v h => h22 ĩ v ((congrFun (hx 22 (by decide) (by decide)) ĩ).symm.trans h)

/-- The variables the hash oracle of the eager form of game 13 defines. -/
theorem fdhOwOHE_defs : (fdhOwOHE P qH).defs = [13, 10, 22] := rfl

/-- The variables the signing oracle of the eager form of game 13 defines. -/
theorem fdhOwOSE_defs : (fdhOwOSE P qH).defs = [16, 15, 21] := rfl

/-- The variables the test oracle of the eager form of game 13 defines. -/
theorem fdhOwOTE_defs : (fdhOwOTE P qH).defs = [20, 7] := rfl

/-- A call program at a started state is the write of the arguments followed by the body. -/
theorem fdhCvG₁₃E_callProg_started (qS : ℕ) (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH))
    (ι : IdxEnv) (xs : List (Var × (fdhOwSig P 0 qH).Ty)) (vs : List (Val (fdhOwSig P 0 qH)))
    (b : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)))
    {y : Out (fdhOwSig P 0 qH) × HSt (fdhOwSig P 0 qH)}
    (hy : (Prog.run (memH ρ) ((fdhCvG₁₃E P qH qS).callProg ρ true ι xs vs b) (m, [])).Returns y) :
    (Prog.run (memH ρ) (b.lower ρ ι) (m.write ι.vals ((xs.map Prod.fst).zip vs), [])).Returns y :=
  hy

/-- **The first activation of the eager form of game 13** ends in the initial memory with a table
and a seed drawn. -/
theorem fdhCvG₁₃E_callProg_Ogen (qS : ℕ) (ρ : ParamVal) (vs : List (Val (fdhOwSig P 0 qH)))
    {y : Out (fdhOwSig P 0 qH) × HSt (fdhOwSig P 0 qH)}
    (hy : (Prog.run (memH ρ) ((fdhCvG₁₃E P qH qS).callProg ρ false [] [] vs (fdhOwOgenE P qH))
      ((fdhCvG₁₃E P qH qS).initMem, [])).Returns y) :
    ∃ (t : OwIdx 1 (qH + 1) → P.D) (sd : P.seed), y.2.1 =
      (((fdhCvG₁₃E P qH qS).initMem.write []
        [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).write
        [] [(1, ⟨.inl .seed, sd⟩)] := by
  have e : (fdhCvG₁₃E P qH qS).callProg ρ false [] [] vs (fdhOwOgenE P qH) =
      .liftBind (.sample (Sum.inr FdhOwTy.tab)) fun t =>
        .liftBind (.write [] [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]) fun _ =>
          .liftBind (.write [] []) fun _ =>
            .liftBind (.sample (.inl .seed)) fun sd =>
              .liftBind (.write [] [(1, ⟨.inl .seed, sd⟩)]) fun _ =>
                .liftBind (.read [fdhOwPkE P qH] []) fun vs' => .pure (.ret vs', some 1) := rfl
  rw [e] at hy
  simp only [Prog.run, memH, OracleAdv.returns_bind_iff, OracleAdv.returns_rand_iff,
    OracleAdv.returns_ret_iff] at hy
  obtain ⟨_, ⟨t, -, rfl⟩, _, rfl, _, rfl, _, ⟨sd, -, rfl⟩, _, rfl, _, rfl, rfl⟩ := hy
  exact ⟨t, sd, rfl⟩

/-- **The calls of the eager form of game 13 keep the invariant `fdhOwLinkInv`** once the called
instance is marked used. -/
theorem fdhOwLink_keep (qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhOwSig P 0 qH))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (a : (fdhCvIface P qH qS).Arg o)
    (r : ((fdhCvG₁₃E P qH qS).den ρ (fdhOwEnc P 0 qH qH qS)).State ×
      CvRet ((fdhCvIface P qH qS).Res o) × List (fdhCvIface P qH qS).Ev)
    (hinv : fdhOwLinkInv P qH qS st used) (hu : used o i = false)
    (hr : (((fdhCvG₁₃E P qH qS).den ρ (fdhOwEnc P 0 qH qH qS)).body st o i a).Returns r) :
    fdhOwLinkInv P qH qS r.1 (Function.update used o (Function.update (used o) i true)) := by
  obtain ⟨hwf, hpre, hpost, hOT⟩ := hinv
  cases hi : (fdhCvG₁₃E P qH qS).inst? ρ st.avail o ((fdhOwEnc P 0 qH qH qS).idx o i) with
  | none =>
    simp only [Pkg.den, hi] at hr
    have hr' := (OracleAdv.returns_ret_iff _ _).1 hr
    subst hr'
    refine ⟨hwf, hpre, fun hs => ⟨fun i' => used_update_of ((hpost hs).1 i'), (hpost hs).2⟩,
      fun i' hi' => hOT i' ?_⟩
    cases h : used FdhCvOrc.OT i'
    · rfl
    · rw [used_update_of h] at hi'
      cases hi'
  | some x =>
    obtain ⟨ι, xs, b⟩ := x
    simp only [Pkg.den, hi] at hr
    obtain ⟨y, hy, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    have hr'' := (OracleAdv.returns_ret_iff _ _).1 hr'
    subst hr''
    have hOT' : ∀ i', Function.update used o (Function.update (used o) i true) FdhCvOrc.OT i' =
        false → used FdhCvOrc.OT i' = false := fun i' hi' => by
      cases h : used FdhCvOrc.OT i'
      · rfl
      · rw [used_update_of h] at hi'
        cases hi'
    have hstart : o ≠ FdhCvOrc.Ogen → st.started = true := fun ho => by
      cases h : st.started
      · obtain ⟨-, hav⟩ := hpre h
        rw [hav, fdhCvG₁₃E_inst_init P qH qS ρ o _ ho] at hi
        cases hi
      · rfl
    have hself : Function.update used o (Function.update (used o) i true) o i = true := by simp
    refine ⟨hwf.after ι y.1.2 y.2.1, fun h => by simp [DenSt.after] at h, fun _ => ?_, ?_⟩
    · cases o with
      | Ogen =>
        have hs : st.started = false := by
          cases h : st.started
          · rfl
          · exact absurd ((hpost h).1 i) (by simp [hu])
        obtain ⟨hm, -⟩ := hpre hs
        have he := fdhCvG₁₃E_inst_Ogen P qH qS ρ hwf hi
        cases he
        rw [hs, hm] at hy
        obtain ⟨t, sd, hM⟩ := fdhCvG₁₃E_callProg_Ogen P qH qS ρ _ hy
        refine ⟨fun i' => by cases i'; cases i; exact hself, t, sd, ?_, ?_, ?_⟩
        · simp [DenSt.after, hM, Mem.write, fdhTabVar]
        · simp [DenSt.after, hM, Mem.write, fdhTabVar]
        · intro ĩ v hv
          simp [DenSt.after, hM, Mem.write, fdhTabVar, Pkg.initMem] at hv
      | OH =>
        have hs := hstart (fun h => by cases h)
        obtain ⟨hOg, t, sd, h30, h1, h22⟩ := hpost hs
        have he := fdhCvG₁₃E_inst_OH P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₃E_callProg_started P qH qS ρ _ _ _ _ _ hy
        have hx : ∀ x w, x ≠ 2 → (st.mem.write (IdxEnv.vals [(0, (i : Fin qH).val)])
            ((List.map Prod.fst
            [(2, (Sum.inl FdhCvTy.bitstring : (fdhOwSig P 0 qH).Ty))]).zip
              ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OH a))).arr x w = st.mem.arr x w :=
          fun x w hx => Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by
            intro h
            obtain ⟨p, hp, hpx⟩ := List.mem_map.1 h
            obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (List.of_mem_zip hp).1
            rw [List.mem_singleton.1 hq] at hqp
            exact hx (hpx ▸ hqp ▸ rfl)))
        have hf := fun x w h => Body.run_arr_eq ρ (fdhOwOHE P qH) _ _ hy' x w h
        refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_⟩
        · simp only [DenSt.after]
          rw [hf fdhTabVar [] (Or.inl (by rw [fdhOwOHE_defs]; decide))]
          exact (hx fdhTabVar [] (by decide)).trans h30
        · simp only [DenSt.after]
          rw [hf 1 [] (Or.inl (by rw [fdhOwOHE_defs]; decide))]
          exact (hx 1 [] (by decide)).trans h1
        · intro ĩ v hv
          simp only [DenSt.after] at hv
          by_cases hĩ : ĩ = [(i : Fin qH).val]
          · subst hĩ
            rcases fdhOwOHE_run_22 P qH ρ _ _ [] t
              ((hx fdhTabVar [] (by decide)).trans h30) hy' with h | h
            · rw [h] at hv
              exact h22 _ _ ((hx 22 _ (by decide)).symm.trans hv)
            · rw [h] at hv
              cases hv
              exact ⟨_, rfl, rfl⟩
          · rw [hf 22 ĩ (Or.inr hĩ)] at hv
            exact h22 _ _ ((hx 22 _ (by decide)).symm.trans hv)
      | OS =>
        have hs := hstart (fun h => by cases h)
        obtain ⟨hOg, t, sd, h30, h1, h22⟩ := hpost hs
        have he := fdhCvG₁₃E_inst_OS P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₃E_callProg_started P qH qS ρ _ _ _ _ _ hy
        have hx : ∀ x w, x ≠ 3 → (st.mem.write (IdxEnv.vals [(1, (i : Fin qS).val)])
            ((List.map Prod.fst
            [(3, (Sum.inl FdhCvTy.bitstring : (fdhOwSig P 0 qH).Ty))]).zip
              ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OS a))).arr x w = st.mem.arr x w :=
          fun x w hx => Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by
            intro h
            obtain ⟨p, hp, hpx⟩ := List.mem_map.1 h
            obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (List.of_mem_zip hp).1
            rw [List.mem_singleton.1 hq] at hqp
            exact hx (hpx ▸ hqp ▸ rfl)))
        have hf := fun x w h => Body.run_arr_eq ρ (fdhOwOSE P qH) _ _ hy' x w h
        refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_⟩
        · simp only [DenSt.after]
          rw [hf fdhTabVar [] (Or.inl (by rw [fdhOwOSE_defs]; decide))]
          exact (hx fdhTabVar [] (by decide)).trans h30
        · simp only [DenSt.after]
          rw [hf 1 [] (Or.inl (by rw [fdhOwOSE_defs]; decide))]
          exact (hx 1 [] (by decide)).trans h1
        · intro ĩ v hv
          simp only [DenSt.after] at hv
          rw [hf 22 ĩ (Or.inl (by rw [fdhOwOSE_defs]; decide))] at hv
          exact h22 _ _ ((hx 22 _ (by decide)).symm.trans hv)
      | OT =>
        have hs := hstart (fun h => by cases h)
        obtain ⟨hOg, t, sd, h30, h1, h22⟩ := hpost hs
        have he := fdhCvG₁₃E_inst_OT P qH qS ρ hwf hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₃E_callProg_started P qH qS ρ _ _ _ _ _ hy
        have hx : ∀ x w, x ≠ 5 → x ≠ 6 → (st.mem.write (IdxEnv.vals [])
            ((List.map Prod.fst ([(5, .inl FdhCvTy.bitstring),
              (6, .inl FdhCvTy.D)] : List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
              ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a))).arr x w = st.mem.arr x w :=
          fun x w h5 h6 => by
            change ((st.mem.write [] [(5,
              (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.bitstring, a.1⟩)]).write []
                [(6, (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.D, a.2⟩)]).arr x w = _
            rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simpa using h6)),
              Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simpa using h5))]
        have hf := fun x w h => Body.run_arr_eq ρ (fdhOwOTE P qH) _ _ hy' x w h
        refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_⟩
        · simp only [DenSt.after]
          rw [hf fdhTabVar [] (Or.inl (by rw [fdhOwOTE_defs]; decide))]
          exact (hx fdhTabVar [] (by decide) (by decide)).trans h30
        · simp only [DenSt.after]
          rw [hf 1 [] (Or.inl (by rw [fdhOwOTE_defs]; decide))]
          exact (hx 1 [] (by decide) (by decide)).trans h1
        · intro ĩ v hv
          simp only [DenSt.after] at hv
          rw [hf 22 ĩ (Or.inl (by rw [fdhOwOTE_defs]; decide))] at hv
          exact h22 _ _ ((hx 22 _ (by decide) (by decide)).symm.trans hv)
    · intro i' hi'
      have h20 := hOT i' (hOT' i' hi')
      simp only [DenSt.after]
      cases o with
      | Ogen =>
        have hs : st.started = false := by
          cases h : st.started
          · rfl
          · exact absurd ((hpost h).1 i) (by simp [hu])
        obtain ⟨hm, -⟩ := hpre hs
        have he := fdhCvG₁₃E_inst_Ogen P qH qS ρ hwf hi
        cases he
        rw [hs, hm] at hy
        obtain ⟨t, sd, hM⟩ := fdhCvG₁₃E_callProg_Ogen P qH qS ρ _ hy
        simp [hM, Mem.write, fdhTabVar, Pkg.initMem]
      | OH =>
        have hs := hstart (fun h => by cases h)
        have he := fdhCvG₁₃E_inst_OH P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₃E_callProg_started P qH qS ρ _ _ _ _ _ hy
        rw [Body.run_arr_eq ρ (fdhOwOHE P qH) _ _ hy' 20 [] (Or.inr (by simp [IdxEnv.vals]))]
        exact (Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr (by simp [IdxEnv.vals]))).trans h20
      | OS =>
        have hs := hstart (fun h => by cases h)
        have he := fdhCvG₁₃E_inst_OS P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₃E_callProg_started P qH qS ρ _ _ _ _ _ hy
        rw [Body.run_arr_eq ρ (fdhOwOSE P qH) _ _ hy' 20 [] (Or.inr (by simp [IdxEnv.vals]))]
        exact (Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr (by simp [IdxEnv.vals]))).trans h20
      | OT =>
        exfalso
        cases i'
        cases i
        rw [hself] at hi'
        cases hi'

/-- **The eager form of game 13 realizes the left plug of `ow(f)` without its cell** with bound
`0`. -/
theorem fdhCvG₁₃E_indist_G₁₃LD (qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((((fdhCvG₁₃E P qH qS).mapBody (fdhOwLinkT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ _ => 0 := by
  refine Pkg.indist_mapBody_withInit ρ (fdhOwEnc P 0 qH qH qS) (fdhCvG₁₃E P qH qS)
    (fdhOwLinkT P qH) (owInit (fdhOwSyms P 0 qH)) (fdhOwLinkF P qH) (fdhOwLinkInv P qH qS)
    ⟨AvailMap.wf_initSt _, fun _ => ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true,
      fun _ _ => rfl⟩
    (fdhOwLinkF_initMem P qH qS)
    (fun st _ _ o ĩ vs => congrFun (fdhOwLink_guardOk P qH qS ρ _ _ _ o ĩ) vs)
    (fun st used o i a r h hu hr => fdhOwLink_keep P qH qS ρ st used o i a r h hu hr)
    (fun st used o i a ι xs b h hu hi => fdhOwLink_step P qH qS ρ st used o i a ι xs b h hu hi)

end Sim

/-- **The eager form of game 13 realizes the left plug of `ow(f)`** with bound `0`: the link
`h₁₃L` of `fdhCv_forge_of_plugLinks`. The eager form realizes the left plug without its cell
(`fdhCvG₁₃E_indist_G₁₃LD`), which realizes the left plug (`fdhCvG₁₃LD_indist_G₁₃L`). -/
theorem fdhCvG₁₃E_indist_G₁₃L (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₃L P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ _ => 0 := by
  simpa using (fdhCvG₁₃E_indist_G₁₃LD P qH qS ρ).trans (fdhCvG₁₃LD_indist_G₁₃L P qH qS ρ)


end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
