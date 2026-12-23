/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHEagerRemove
public import CatCryptCore.GameLang.FDHRemoveInvfStep
public import CatCryptCore.GameLang.InitMap

/-!
# FDH: the eager form of game 8 against the left plug of `remove_invf(f)`

The left side of `remove_invf(f)` plugged into its context (`fdhCvG₈L`,
`GameLang/FDHRemoveInvfStep.lean`) draws a key pair (variable `40`) and a table (variable `41`) in
its first activation, keeps `im(even(i))`, the entry of the table, in `14`, and answers `OS` by
`ant`, the inverse of the entry under the secret key of the pair, kept in `31`, `32` or `33`. The
eager form of game 8 with both groups on one table (`fdhCvG₈ER`, `GameLang/FDHEagerRemove.lean`)
draws its table (variable `30`) in its first activation and a seed (variable `1`) in its initial
oracle, and answers `OS` by the inverse under the secret key of the seed.

The left plug is the eager form with its bodies mapped (`fdhRemLT`) and the draws of
`remove_invf` in its first activation (`fdhCvG₈L_eq`); the two realize one another through
`Pkg.indist_mapBody_withInit` (`GameLang/InitMap.lean`) with the memory map `fdhRemLF`: the key
pair of the seed, the table `30` under the name `41`, and the answers `31`, `32`, `33` of `OS`.

## Main results

* `fdhRemOgenE`, `fdhRemOHE`, `fdhRemOSE`, `fdhRemOTE` — the bodies of the eager form.
* `fdhRemOgenL`, `fdhRemOHL`, `fdhRemOSL` — the bodies of the left plug.
* `fdhRemLT`, `fdhCvG₈ER_eq`, `fdhCvG₈L_eq` — the body map and the two games over these bodies.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

section Bodies

variable (n : ℕ)

/-- The secret key of the seed `1`: `skgen(1)`. -/
abbrev fdhRemSkE : Exp (fdhTabSig P n) := .app (fdhTabB .skgen) [.var 1 []]

/-- The initial oracle of the eager form: it draws the seed `1` and returns its public key. -/
noncomputable def fdhRemOgenE : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .sample 1 (.inl .seed)
    (.assign 8 (.app (fdhTabB .pkgen) [.var 1 []]) (.ret [.var 8 []] 1))

/-- The hash oracle of the eager form: it reads the preimage of a new message at its even slot. -/
noncomputable def fdhRemOHE : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(13, 0)] [(14, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
      (.app (fdhTabB .eq_bitstring) [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
      (.ret [.var 14 [.var 13 [.idx 0]]] 2)
      (.cons [(10, 1)] [(12, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
        (.app (fdhTabB .eq_bitstring) [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
        (.ret [.var 12 [.var 10 [.idx 0]]] 2)
        .nil))
    (.assign 14 (fdhRemAt P n .OH) (.ret [.var 14 [.idx 0]] 2))

/-- The signing oracle of the eager form: it inverts under the secret key of the seed. -/
noncomputable def fdhRemOSE : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(16, 0)] [(14, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
      (.app (fdhTabB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
      (.ret [.app (fdhTabB .invf) [fdhRemSkE P n, .var 14 [.var 16 [.idx 1]]]] 3)
      (.cons [(15, 1)] [(12, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
        (.app (fdhTabB .eq_bitstring) [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
        (.ret [.app (fdhTabB .invf) [fdhRemSkE P n, .var 12 [.var 15 [.idx 1]]]] 3)
        .nil))
    (.assign 12 (fdhRemAt P n .OS)
      (.ret [.app (fdhTabB .invf) [fdhRemSkE P n, .var 12 [.idx 1]]] 3))

/-- The test oracle of game 8 (and of its eager form and the left plug). -/
noncomputable def fdhRemOTE : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(20, 0)] [(14, [.var 20 []]), (2, [.var 20 []])]
      (.app (fdhTabB .eq_bitstring) [.var 5 [], .var 2 [.var 20 []]])
      (.assign 18 (.app (fdhTabB .f) [.var 8 [], .var 6 []])
        (.ite (.app (fdhTabB .eq_D) [.var 18 [], .var 14 [.var 20 []]])
          (.find
            (.cons [(7, 1)] [(3, [.var 7 []])]
              (.app (fdhTabB .eq_bitstring) [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
            (.event FdhCvEv.forge [.app (fdhTabB .tuple_unit) []] .yield))
          .yield))
      .nil)
    .yield

/-- The entry of the table `41` of the left plug at a slot. -/
abbrev fdhRemAtL (e : Exp (fdhTabSig P n)) : Exp (fdhTabSig P n) :=
  .app (Sum.inr FdhTabFn.at) [.var 41 [], e]

/-- The inverse under the key pair `40` of the left plug. -/
abbrev fdhRemInvL (e : Exp (fdhTabSig P n)) : Exp (fdhTabSig P n) :=
  .app (Sum.inr FdhTabFn.invk) [.var 40 [], e]

/-- The initial oracle of the left plug: the public key of the key pair `40`. -/
noncomputable def fdhRemOgenL : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .assign 8 (.app (Sum.inr FdhTabFn.pk) [.var 40 []]) (.ret [.var 8 []] 1)

/-- The hash oracle of the left plug: the entry of the table `41` at the even slot. -/
noncomputable def fdhRemOHL : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(13, 0)] [(14, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
      (.app (fdhTabB .eq_bitstring) [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
      (.ret [.var 14 [.var 13 [.idx 0]]] 2)
      (.cons [(10, 1)] [(12, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
        (.app (fdhTabB .eq_bitstring) [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
        (.ret [.var 12 [.var 10 [.idx 0]]] 2)
        .nil))
    (.assign 14 (fdhRemAtL P n (fdhEven P (.idx 0))) (.ret [.var 14 [.idx 0]] 2))

/-- The signing oracle of the left plug: `ant` at the slot of the hashed or signed message, kept
in `31`, `32` or `33`. -/
noncomputable def fdhRemOSL : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(16, 0)] [(14, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
      (.app (fdhTabB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
      (.assign 31 (fdhRemInvL P n (fdhRemAtL P n (fdhEven P (.var 16 [.idx 1]))))
        (.ret [.var 31 [.idx 1]] 3))
      (.cons [(15, 1)] [(12, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
        (.app (fdhTabB .eq_bitstring) [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
        (.assign 32 (fdhRemInvL P n (fdhRemAtL P n (fdhOdd P (.var 15 [.idx 1]))))
          (.ret [.var 32 [.idx 1]] 3))
        .nil))
    (.assign 12 (fdhRemAtL P n (fdhOdd P (.idx 1)))
      (.assign 33 (fdhRemInvL P n (fdhRemAtL P n (fdhOdd P (.idx 1))))
        (.ret [.var 33 [.idx 1]] 3)))

/-- The body map from the eager form of game 8 to the left plug of `remove_invf(f)`. -/
noncomputable def fdhRemLT (b : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))) :
    Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  Body.replaceEq (fdhRemOSE P n) (fdhRemOSL P n)
    (Body.replaceEq (fdhRemOHE P n) (fdhRemOHL P n)
      (Body.replaceEq (fdhRemOgenE P n) (fdhRemOgenL P n) b))

end Bodies

/-- **The eager form of game 8 with both groups on one table** over its bodies. -/
theorem fdhCvG₈ER_eq (n qH qS : ℕ) :
    fdhCvG₈ER P n qH qS = ⟨[(fdhTabVar, Sum.inr FdhTabTy.tab)], [],
      .decl FdhCvOrc.Ogen [] (fdhRemOgenE P n),
      [(1, .par (.par
        (.repl 0 0 (.decl FdhCvOrc.OH [(2, .inl .bitstring)] (fdhRemOHE P n)))
        (.repl 1 1 (.decl FdhCvOrc.OS [(3, .inl .bitstring)] (fdhRemOSE P n))))
        (.decl FdhCvOrc.OT [(5, .inl .bitstring), (6, .inl .D)]
          (fdhRemOTE P n)))]⟩ := by
  rfl

/-- The body map at the initial oracle. -/
theorem fdhRemLT_Ogen (n : ℕ) : fdhRemLT P n (fdhRemOgenE P n) = fdhRemOgenL P n := by
  simp [fdhRemLT, Body.replaceEq, fdhRemOgenE, fdhRemOHE, fdhRemOSE, fdhRemOgenL]

/-- The body map at the hash oracle. -/
theorem fdhRemLT_OH (n : ℕ) : fdhRemLT P n (fdhRemOHE P n) = fdhRemOHL P n := by
  simp [fdhRemLT, Body.replaceEq, fdhRemOgenE, fdhRemOHE, fdhRemOSE, fdhRemOHL]

/-- The body map at the signing oracle. -/
theorem fdhRemLT_OS (n : ℕ) : fdhRemLT P n (fdhRemOSE P n) = fdhRemOSL P n := by
  simp [fdhRemLT, Body.replaceEq, fdhRemOgenE, fdhRemOHE, fdhRemOSE, fdhRemOSL]

/-- The body map at the test oracle. -/
theorem fdhRemLT_OT (n : ℕ) : fdhRemLT P n (fdhRemOTE P n) = fdhRemOTE P n := by
  simp [fdhRemLT, Body.replaceEq, fdhRemOgenE, fdhRemOHE, fdhRemOSE, fdhRemOTE]

/-- **The left plug of `remove_invf(f)`** is the eager form of game 8 with both groups on one table
with its bodies mapped by `fdhRemLT` and the draws of `remove_invf` in its first activation. -/
theorem fdhCvG₈L_eq (qH qS : ℕ) :
    fdhCvG₈L P qH qS =
      ((fdhCvG₈ER P (2 * (qH + qS)) qH qS).mapBody (fdhRemLT P (2 * (qH + qS)))).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)] := by
  rw [fdhCvG₈ER_eq]
  simp only [Pkg.withInit, Pkg.mapBody, OSet.mapBody, List.map, fdhRemLT_Ogen, fdhRemLT_OH,
    fdhRemLT_OS, fdhRemLT_OT]
  rfl

section Map

variable (n : ℕ)

/-- The seed of the eager form (variable `1`), when drawn. -/
def fdhRemSeed (m : Mem (fdhTabSig P n)) : Option P.seed :=
  match m.arr 1 [] with
  | some ⟨.inl .seed, s⟩ => some s
  | _ => none

/-- The answer `ant(even(16[j]))` of the signing oracle at a hashed message, read off the table
`30` of the eager form under the secret key of the seed. -/
noncomputable def fdhRemE31 : Exp (fdhTabSig P n) :=
  .app (fdhTabB .invf) [fdhRemSkE P n, .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [],
    fdhEven P (.var 16 [.idx 1])]]

/-- The answer `ant(odd(15[j]))` of the signing oracle at a signed message. -/
noncomputable def fdhRemE32 : Exp (fdhTabSig P n) :=
  .app (fdhTabB .invf) [fdhRemSkE P n, .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [],
    fdhOdd P (.var 15 [.idx 1])]]

/-- The answer `ant(odd(j))` of the signing oracle at a new message. -/
noncomputable def fdhRemE33 : Exp (fdhTabSig P n) :=
  .app (fdhTabB .invf) [fdhRemSkE P n,
    .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], fdhOdd P (.idx 1)]]

/-- The answer of the signing oracle at the index `x` of the answer variable, read from the
index variable `y` it is defined by, by the expression `e`. -/
noncomputable def fdhRemAns (m : Mem (fdhTabSig P n)) (y : Var) (e : Exp (fdhTabSig P n))
    (ĩ : List ℕ) : Option (Val (fdhTabSig P n)) :=
  match ĩ with
  | [j] => if (m.arr y [j]).isSome then some (e.eval (m.env [(1, j)])) else none
  | _ => none

/-- **The memory of the left plug at a memory of the eager form of game 8.** The key pair (`40`)
of the seed, the table `30` under the name `41`, the answers `31`, `32`, `33` of `OS` where it
answered, the seed and the table `30` erased; the other arrays as they are. -/
noncomputable def fdhRemLF (m : Mem (fdhTabSig P n)) : Mem (fdhTabSig P n) :=
  { m with
    arr := fun x ĩ =>
      if x = 1 then none
      else if x = fdhTabVar then none
      else if x = 40 then
        if ĩ = [] then (fdhRemSeed P n m).map fun s =>
          ⟨Sum.inr FdhTabTy.kp, (P.pkgen s, P.skgen s)⟩
        else none
      else if x = 41 then m.arr fdhTabVar ĩ
      else if x = 31 then fdhRemAns P n m 16 (fdhRemE31 P n) ĩ
      else if x = 32 then fdhRemAns P n m 15 (fdhRemE32 P n) ĩ
      else if x = 33 then fdhRemAns P n m 12 (fdhRemE33 P n) ĩ
      else m.arr x ĩ }

/-- The variables the memory map reads or changes. -/
def fdhRemLVars : List Var := [1, 12, 15, 16, 31, 32, 33, 40, 41, fdhTabVar]

/-- The variables whose arrays the memory map changes. -/
def fdhRemLChanged : List Var := [1, 31, 32, 33, 40, 41, fdhTabVar]

/-- The memory map agrees with the memory outside the variables it changes. -/
theorem fdhRemLF_agree (m : Mem (fdhTabSig P n)) :
    Mem.AgreeOn (fun x => x ∉ fdhRemLChanged) (fdhRemLF P n m) m := by
  refine ⟨fun x hx => ?_, rfl, rfl⟩
  simp only [fdhRemLChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hx
  obtain ⟨h1, h31, h32, h33, h40, h41, h30⟩ := hx
  funext w
  simp [fdhRemLF, h1, h31, h32, h33, h40, h41, fdhTabVar, h30]

/-- **The memory map at an array reads only the arrays it looks at.** -/
theorem fdhRemLF_arr_congr (m m' : Mem (fdhTabSig P n)) (y : Var) (hc : m.cell = m'.cell)
    (h : ∀ z, z ∈ [1, 12, 15, 16, fdhTabVar] ∨ z = y → m.arr z = m'.arr z) :
    (fdhRemLF P n m).arr y = (fdhRemLF P n m').arr y := by
  have hs : fdhRemSeed P n m = fdhRemSeed P n m' := by
    simp only [fdhRemSeed, h 1 (by simp)]
  have he : ∀ (ι : IdxEnv) (e : Exp (fdhTabSig P n)),
      (∀ z, e.occurs z = true → z ∈ [1, 12, 15, 16, fdhTabVar]) →
      e.eval (m.env ι) = e.eval (m'.env ι) := fun ι e hz =>
    Exp.eval_congr (e := m.env ι) (e' := m'.env ι) rfl (by simp only [Mem.env, hc]) e
      fun z hz' => Mem.env_congr ι (h z (Or.inl (hz z hz')))
  have hE : ∀ (y' : Var) (e : Exp (fdhTabSig P n)), y' ∈ [12, 15, 16] →
      (∀ z, e.occurs z = true → z ∈ [1, 12, 15, 16, fdhTabVar]) →
      fdhRemAns P n m y' e = fdhRemAns P n m' y' e := fun y' e hy hz => by
    funext ĩ
    have hy' : m.arr y' = m'.arr y' := h y' (Or.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto))
    unfold fdhRemAns
    split
    · simp only [hy', he _ e hz]
    · rfl
  have h31 := hE 16 (fdhRemE31 P n) (by simp) fun z hz => by
    simp [fdhRemE31, Exp.occurs, Exp.occursList] at hz
    rcases hz with rfl | rfl | rfl <;> simp [fdhTabVar]
  have h32 := hE 15 (fdhRemE32 P n) (by simp) fun z hz => by
    simp [fdhRemE32, Exp.occurs, Exp.occursList] at hz
    rcases hz with rfl | rfl | rfl <;> simp [fdhTabVar]
  have h33 := hE 12 (fdhRemE33 P n) (by simp) fun z hz => by
    simp [fdhRemE33, Exp.occurs, Exp.occursList] at hz
    rcases hz with rfl | rfl <;> simp [fdhTabVar]
  funext w
  simp only [fdhRemLF, hs, h31, h32, h33, h fdhTabVar (by simp)]
  split_ifs <;> subst_vars <;> simp only [h _ (Or.inr rfl)]

/-- **A write of a variable the memory map does not look at commutes with it.** -/
theorem fdhRemLF_write_other (m : Mem (fdhTabSig P n)) (ĩ : List ℕ) (x : Var)
    (v : Val (fdhTabSig P n)) (hx : x ∉ fdhRemLVars) :
    fdhRemLF P n (m.write ĩ [(x, v)]) = (fdhRemLF P n m).write ĩ [(x, v)] := by
  have hx' : x ∉ [1, 12, 15, 16, fdhTabVar] := fun h => hx (by
    simp only [fdhRemLVars, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
  have hF : ∀ y, y ≠ x → (fdhRemLF P n (m.write ĩ [(x, v)])).arr y = (fdhRemLF P n m).arr y :=
    fun y hy => fdhRemLF_arr_congr P n _ _ y rfl fun z hz => by
      have hzx : z ≠ x := by
        rcases hz with hz | rfl
        · exact fun e => hx' (e ▸ hz)
        · exact hy
      simp [Mem.write, Function.update_of_ne hzx]
  have hxF : ∀ m' : Mem (fdhTabSig P n), (fdhRemLF P n m').arr x = m'.arr x := fun m' => by
    simp only [fdhRemLVars, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hx
    obtain ⟨h1, -, -, -, h31, h32, h33, h40, h41, h30⟩ := hx
    funext w
    simp [fdhRemLF, h1, h31, h32, h33, h40, h41, fdhTabVar, h30]
  refine Mem.ext_fields (funext fun y => funext fun w => ?_) rfl rfl
  by_cases hy : y = x
  · subst hy
    rw [hxF]
    simp [Mem.write, hxF m]
  · rw [hF y hy]
    simp [Mem.write, Function.update_of_ne hy]

/-- Writes of variables the memory map does not look at commute with it. -/
theorem fdhRemLF_write_list (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val (fdhTabSig P n))) (m : Mem (fdhTabSig P n)),
      (∀ b ∈ bs, b.1 ∉ fdhRemLVars) →
      fdhRemLF P n (m.write ĩ bs) = (fdhRemLF P n m).write ĩ bs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    have e : ∀ m' : Mem (fdhTabSig P n), m'.write ĩ (b :: bs) = (m'.write ĩ [b]).write ĩ bs :=
      fun _ => rfl
    rw [e, e, fdhRemLF_write_list ĩ bs _ fun b' hb' => h b' (by simp [hb']),
      fdhRemLF_write_other P n m ĩ b.1 b.2 (h b (by simp))]

/-- The variables the memory map reads at an array: an answer reads its index variable, the seed
and the table; the key pair the seed; the table `41` the table `30`; any other array itself. -/
def fdhRemLReads (x : Var) : List Var :=
  if x = 31 then [16, 1, fdhTabVar] else if x = 32 then [15, 1, fdhTabVar]
  else if x = 33 then [12, 1, fdhTabVar] else if x = 40 then [1] else if x = 41 then [fdhTabVar]
  else [x]

/-- An answer reads its index variable and the arrays its expression reads. -/
theorem fdhRemAns_congr (m m' : Mem (fdhTabSig P n)) (y : Var) (e : Exp (fdhTabSig P n))
    (hc : m.cell = m'.cell) (hy : m.arr y = m'.arr y)
    (he : ∀ z, e.occurs z = true → m.arr z = m'.arr z) :
    fdhRemAns P n m y e = fdhRemAns P n m' y e := by
  funext ĩ
  unfold fdhRemAns
  split
  · rw [hy, Exp.eval_congr (e := m.env _) (e' := m'.env _) rfl (by simp only [Mem.env, hc]) e
      fun z hz => Mem.env_congr _ (he z hz)]
  · rfl

/-- **The memory map at an array reads only `fdhRemLReads`.** -/
theorem fdhRemLF_arr_congr_reads (m m' : Mem (fdhTabSig P n)) (x : Var) (hc : m.cell = m'.cell)
    (h : ∀ z ∈ fdhRemLReads x, m.arr z = m'.arr z) :
    (fdhRemLF P n m).arr x = (fdhRemLF P n m').arr x := by
  funext w
  by_cases h1 : x = 1
  · subst h1; simp [fdhRemLF]
  by_cases h30 : x = fdhTabVar
  · subst h30; simp [fdhRemLF, fdhTabVar]
  by_cases h40 : x = 40
  · subst h40
    have h1' := h 1 (by simp [fdhRemLReads])
    simp [fdhRemLF, fdhRemSeed, h1', fdhTabVar]
  by_cases h41 : x = 41
  · subst h41
    have h' := h fdhTabVar (by simp [fdhRemLReads])
    simp only [fdhRemLF, fdhTabVar] at h' ⊢
    simp [h']
  by_cases h31 : x = 31
  · subst h31
    simp only [fdhRemLF, fdhTabVar]
    norm_num
    rw [fdhRemAns_congr P n m m' 16 _ hc (h 16 (by simp [fdhRemLReads])) fun z hz => h z (by
      simp [fdhRemE31, Exp.occurs, Exp.occursList] at hz
      rcases hz with rfl | rfl | rfl <;> simp [fdhRemLReads])]
  by_cases h32 : x = 32
  · subst h32
    simp only [fdhRemLF, fdhTabVar]
    norm_num
    rw [fdhRemAns_congr P n m m' 15 _ hc (h 15 (by simp [fdhRemLReads])) fun z hz => h z (by
      simp [fdhRemE32, Exp.occurs, Exp.occursList] at hz
      rcases hz with rfl | rfl | rfl <;> simp [fdhRemLReads])]
  by_cases h33 : x = 33
  · subst h33
    simp only [fdhRemLF, fdhTabVar]
    norm_num
    rw [fdhRemAns_congr P n m m' 12 _ hc (h 12 (by simp [fdhRemLReads])) fun z hz => h z (by
      simp [fdhRemE33, Exp.occurs, Exp.occursList] at hz
      rcases hz with rfl | rfl <;> simp [fdhRemLReads])]
  have hx := h x (by simp [fdhRemLReads, h31, h32, h33, h40, h41])
  simp [fdhRemLF, h1, h30, h40, h41, h31, h32, h33, hx]

/-- **A write of an index or a preimage defining an answer** is mapped to that write and the
write of the answer. -/
theorem fdhRemLF_write_ans (m : Mem (fdhTabSig P n)) (j : ℕ) (y z : Var)
    (e : Exp (fdhTabSig P n)) (v : Val (fdhTabSig P n))
    (hyz : (y = 16 ∧ z = 31 ∧ e = fdhRemE31 P n) ∨ (y = 15 ∧ z = 32 ∧ e = fdhRemE32 P n) ∨
      (y = 12 ∧ z = 33 ∧ e = fdhRemE33 P n)) :
    fdhRemLF P n (m.write [j] [(y, v)]) =
      ((fdhRemLF P n m).write [j] [(y, v)]).write [j]
        [(z, e.eval ((m.write [j] [(y, v)]).env [(1, j)]))] := by
  have hpass : ∀ (m' : Mem (fdhTabSig P n)), (fdhRemLF P n m').arr y = m'.arr y := fun m' => by
    funext w
    rcases hyz with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> simp [fdhRemLF, fdhTabVar]
  have hzy : z ≠ y := by
    rcases hyz with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) rfl rfl
  by_cases hxz : x = z
  · subst hxz
    by_cases hw : w = [j]
    · subst hw
      rcases hyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [fdhRemLF, fdhRemAns, Mem.write, fdhTabVar]
    · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw),
        Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hzy)]
      rcases w with _ | ⟨j', _ | ⟨_, _⟩⟩
      · rcases hyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simp [fdhRemLF, fdhRemAns, fdhTabVar]
      · have hj : j' ≠ j := fun h => hw (by rw [h])
        rcases hyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simp [fdhRemLF, fdhRemAns, fdhTabVar, Mem.write, Function.update_apply, hj,
            fdhRemE31, fdhRemE32, fdhRemE33, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get]
      · rcases hyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          simp [fdhRemLF, fdhRemAns, fdhTabVar]
  · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hxz)]
    by_cases hxy : x = y
    · subst hxy
      rw [hpass]
      exact congrFun (Mem.write_arr_congr_at _ _ _ _ _ (hpass m).symm) w
    · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hxy)]
      refine congrFun (fdhRemLF_arr_congr_reads P n (m.write [j] [(y, v)]) m x (by simp)
        fun z' hz' => ?_) w
      have hz'y : z' ≠ y := by
        rintro rfl
        rcases hyz with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
          simp only [fdhRemLReads] at hz' <;> split_ifs at hz' <;> simp_all [fdhTabVar]
      simp [Mem.write, Function.update_of_ne hz'y]

end Map

section Sim

variable (n : ℕ)

/-- `skgen` in the extended signature, on a seed. -/
theorem fdhTab_interp_skgen (sd : P.seed) :
    (fdhTabSig P n).interp (fdhTabB .skgen) [⟨.inl .seed, sd⟩] =
      ⟨.inl .skey, P.skgen sd⟩ :=
  (fdhTabPrim P n).toCvSigTot_interp (.inl .skgen) (sd, ⟨⟩)

/-- `pkgen` in the extended signature, on a seed. -/
theorem fdhTab_interp_pkgen (sd : P.seed) :
    (fdhTabSig P n).interp (fdhTabB .pkgen) [⟨.inl .seed, sd⟩] =
      ⟨.inl .pkey, P.pkgen sd⟩ :=
  (fdhTabPrim P n).toCvSigTot_interp (.inl .pkgen) (sd, ⟨⟩)

/-- `invf` in the extended signature, on a secret key and a preimage. -/
theorem fdhTab_interp_invf (sk : P.skey) (x : P.D) :
    (fdhTabSig P n).interp (fdhTabB .invf) [⟨.inl .skey, sk⟩, ⟨.inl .D, x⟩] =
      ⟨.inl .D, P.invf sk x⟩ :=
  (fdhTabPrim P n).toCvSigTot_interp (.inl .invf) (sk, x, ⟨⟩)

/-- `pk` in the extended signature, on a key pair. -/
theorem fdhTab_interp_pk (k : P.pkey × P.skey) :
    (fdhTabSig P n).interp (Sum.inr FdhTabFn.pk) [⟨Sum.inr FdhTabTy.kp, k⟩] = ⟨.inl .pkey, k.1⟩ :=
  (fdhTabPrim P n).toCvSigTot_interp (.inr .pk) (k, ⟨⟩)

/-- `invk` in the extended signature, on a key pair and a preimage. -/
theorem fdhTab_interp_invk (k : P.pkey × P.skey) (x : P.D) :
    (fdhTabSig P n).interp (Sum.inr FdhTabFn.invk) [⟨Sum.inr FdhTabTy.kp, k⟩, ⟨.inl .D, x⟩] =
      ⟨.inl .D, P.invf k.2 x⟩ :=
  (fdhTabPrim P n).toCvSigTot_interp (.inr .invk) (k, x, ⟨⟩)

/-- `at` in the extended signature, on a table and an index. -/
theorem fdhTab_interp_at (t : Fin (n + 1) → P.D) (i : ℕ) :
    (fdhTabSig P n).interp (Sum.inr FdhTabFn.at) [⟨Sum.inr FdhTabTy.tab, t⟩, ⟨.inl .idx, i⟩] =
      ⟨.inl .D, t (fdhTabSlot n i)⟩ :=
  (fdhTabPrim P n).toCvSigTot_interp (.inr .at) (t, i, ⟨⟩)

/-- `even` in the extended signature. -/
theorem fdhTab_interp_even (i : ℕ) :
    (fdhTabSig P n).interp (Sum.inr FdhTabFn.even) [⟨.inl .idx, i⟩] =
      ⟨.inl .idx, 2 * i⟩ :=
  (fdhTabPrim P n).toCvSigTot_interp (.inr .even) (i, ⟨⟩)

/-- `odd` in the extended signature. -/
theorem fdhTab_interp_odd (i : ℕ) :
    (fdhTabSig P n).interp (Sum.inr FdhTabFn.odd) [⟨.inl .idx, i⟩] =
      ⟨.inl .idx, 2 * i + 1⟩ :=
  (fdhTabPrim P n).toCvSigTot_interp (.inr .odd) (i, ⟨⟩)

/-- Reads of terms that mention no variable the memory map changes agree at a memory and its
image. -/
theorem fdhRemLF_evalList (m : Mem (fdhTabSig P n)) (ι : IdxEnv) (es : List (Exp (fdhTabSig P n)))
    (h : ∀ x, Exp.occursList x es = true → x ∉ fdhRemLChanged) :
    Exp.evalList ((fdhRemLF P n m).env ι) es = Exp.evalList (m.env ι) es :=
  Exp.evalList_congr (e := (fdhRemLF P n m).env ι) (e' := m.env ι) rfl rfl es
    fun x hx => Mem.env_congr ι ((fdhRemLF_agree P n m).1 x (h x hx))

/-- **The hash oracle**: after the write of its argument, the body of the hash oracle of the eager
form and of the left plug simulate one another through `fdhRemLF`, at a memory holding the
table. -/
theorem fdhRemL_sim_OH (ρ : ParamVal) (m : Mem (fdhTabSig P n)) (i : ℕ)
    (t : Fin (n + 1) → P.D) (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩) :
    Sim ρ (fdhRemLF P n) id ((fdhRemOHE P n).lower ρ [(0, i)])
      ((fdhRemOHL P n).lower ρ [(0, i)]) (m, []) (fdhRemLF P n m, []) := by
  refine sim_find ?_ fun r hr => ?_
  · refine FindQ.dist_congr (X := fun x => x ∉ fdhRemLChanged) (fdhRemLF_agree P n m) ρ _ _ ?_
    intro br hbr x hx
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx <;>
      simp only [fdhRemLChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro hc <;> rcases hc with h | h | h | h | h | h | h <;> subst h <;> simp at hx
  rcases r with _ | ⟨j, vs⟩
  · have hv : Exp.evalList ((fdhRemLF P n m).env [(0, i)])
        [fdhRemAtL P n (fdhEven P (.idx 0))] =
        Exp.evalList (m.env [(0, i)]) [fdhRemAt P n .OH] := by
      have h41 : (fdhRemLF P n m).arr 41 = m.arr fdhTabVar := by
        funext w; simp [fdhRemLF, fdhTabVar]
      erw [fdhRemAt_evalList P n m t h30 .OH (Or.inl rfl) i]
    refine sim_read hv (sim_write (sim_read ?_ (sim_pure _ ?_ rfl)))
    · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write]
    · exact fdhRemLF_write_list P n _ _ _ (by simp [fdhRemLVars, fdhTabVar])
  · obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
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
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read ?_ (sim_pure _ ?_ rfl)
      · rw [← fdhRemLF_write_list P n _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhRemLVars, fdhTabVar])]
        exact fdhRemLF_evalList P n _ _ _ (by
          intro x hx; simp [Exp.occursList, Exp.occurs] at hx
          simp only [fdhRemLChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
          intro hc; rcases hc with h | h | h | h | h | h | h <;> subst h <;> simp at hx)
      · exact fdhRemLF_write_list P n _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhRemLVars, fdhTabVar])
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read ?_ (sim_pure _ ?_ rfl)
      · rw [← fdhRemLF_write_list P n _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhRemLVars, fdhTabVar])]
        exact fdhRemLF_evalList P n _ _ _ (by
          intro x hx; simp [Exp.occursList, Exp.occurs] at hx
          simp only [fdhRemLChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
          intro hc; rcases hc with h | h | h | h | h | h | h <;> subst h <;> simp at hx)
      · exact fdhRemLF_write_list P n _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhRemLVars, fdhTabVar])
    · simp [Branches.query] at hbr

/-- The key pair of the memory map: that of the seed. -/
theorem fdhRemLF_arr_40 (m : Mem (fdhTabSig P n)) (s : P.seed) (hs : fdhRemSeed P n m = some s) :
    (fdhRemLF P n m).arr 40 [] = some ⟨Sum.inr FdhTabTy.kp, (P.pkgen s, P.skgen s)⟩ := by
  simp [fdhRemLF, hs, fdhTabVar]

/-- The table `41` of the memory map: the table `30`. -/
theorem fdhRemLF_arr_41 (m : Mem (fdhTabSig P n)) :
    (fdhRemLF P n m).arr 41 = m.arr fdhTabVar := by
  funext w
  simp [fdhRemLF, fdhTabVar]

/-- **The answer of the signing oracle** at a memory of the left plug: the inverse under the
secret key of the pair of the entry of the table at the slot `s`. -/
theorem fdhRemL_inv_eval (m : Mem (fdhTabSig P n)) (s : P.seed) (t : Fin (n + 1) → P.D)
    (h40 : m.arr 40 [] = some ⟨Sum.inr FdhTabTy.kp, (P.pkgen s, P.skgen s)⟩)
    (h41 : m.arr 41 [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (ι : IdxEnv) (e : Exp (fdhTabSig P n)) (k : ℕ)
    (he : e.eval (m.env ι) = ⟨.inl .idx, k⟩) :
    (fdhRemInvL P n (fdhRemAtL P n e)).eval (m.env ι) =
      ⟨.inl .D, P.invf (P.skgen s) (t (fdhTabSlot n k))⟩ := by
  simp only [Exp.eval, Exp.evalList, Mem.env, List.map_nil, h40, h41, Option.getD_some]
  erw [he, fdhTab_interp_at, fdhTab_interp_invk]

/-- **The answer of the signing oracle** at a memory of the eager form: the inverse under the
secret key of the seed of the entry of the table `30` at the slot `s`. -/
theorem fdhRemE_inv_eval (m : Mem (fdhTabSig P n)) (s : P.seed) (t : Fin (n + 1) → P.D)
    (h1 : m.arr 1 [] = some ⟨.inl .seed, s⟩)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (ι : IdxEnv) (e : Exp (fdhTabSig P n))
    (k : ℕ) (he : e.eval (m.env ι) = ⟨.inl .idx, k⟩) :
    (Exp.app (fdhTabB .invf) [fdhRemSkE P n,
      .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], e]]).eval
        (m.env ι) =
      ⟨.inl .D, P.invf (P.skgen s) (t (fdhTabSlot n k))⟩ := by
  simp only [Exp.eval, Exp.evalList, Mem.env, List.map_nil, h1, h30, Option.getD_some]
  erw [he, fdhTab_interp_at, fdhTab_interp_skgen, fdhTab_interp_invf]

/-- **The signing oracle**: after the write of its argument, the body of the signing oracle of
the eager form and of the left plug simulate one another through `fdhRemLF`, at a memory holding
the table, the seed, and preimages of `14` and `12` read off the table at their slots. -/
theorem fdhRemL_sim_OS (ρ : ParamVal) (m : Mem (fdhTabSig P n)) (j : ℕ)
    (t : Fin (n + 1) → P.D) (s : P.seed)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (h1 : m.arr 1 [] = some ⟨.inl .seed, s⟩)
    (h14 : ∀ ĩ v, m.arr 14 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k))⟩)
    (h12 : ∀ ĩ v, m.arr 12 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩) :
    Sim ρ (fdhRemLF P n) id ((fdhRemOSE P n).lower ρ [(1, j)])
      ((fdhRemOSL P n).lower ρ [(1, j)]) (m, []) (fdhRemLF P n m, []) := by
  have hs : fdhRemSeed P n m = some s := by simp [fdhRemSeed, h1]
  refine sim_find ?_ fun r hr => ?_
  · refine FindQ.dist_congr (X := fun x => x ∉ fdhRemLChanged) (fdhRemLF_agree P n m) ρ _ _ ?_
    intro br hbr x hx
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx <;>
      simp only [fdhRemLChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro hc <;> rcases hc with h | h | h | h | h | h | h <;> subst h <;> simp at hx
  rcases r with _ | ⟨i, vs⟩
  · -- a new message: the preimage at the odd slot of the instance
    have hv : Exp.evalList ((fdhRemLF P n m).env [(1, j)])
        [fdhRemAtL P n (fdhOdd P (.idx 1))] =
        Exp.evalList (m.env [(1, j)]) [fdhRemAt P n .OS] := by
      simp [Exp.evalList, Exp.eval, Mem.env, fdhRemLF_arr_41, fdhRemAt]
    have hx : Exp.evalList (m.env [(1, j)]) [fdhRemAt P n .OS] =
        [⟨.inl .D, t (fdhTabSlot n (2 * j + 1))⟩] :=
      fdhRemAt_evalList P n m t h30 .OS (Or.inr rfl) j
    have hV : (Exp.evalList (((fdhRemLF P n m).write [j]
        [(12, ⟨.inl FdhCvTy.D, t (fdhTabSlot n (2 * j + 1))⟩)]).env [(1, j)])
        [fdhRemInvL P n (fdhRemAtL P n (fdhOdd P (Exp.idx 1)))]).headD
          (fdhTabSig P n).dfltVal =
        ⟨.inl .D, P.invf (P.skgen s) (t (fdhTabSlot n (2 * j + 1)))⟩ := by
      simp only [Exp.evalList, List.headD_cons]
      refine fdhRemL_inv_eval P n _ s t ?_ ?_ _ _ (2 * j + 1) ?_
      · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)]
        exact fdhRemLF_arr_40 P n m s hs
      · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp), fdhRemLF_arr_41]
        exact h30
      · simp only [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get]
        erw [fdhTab_interp_odd]
        rfl
    have hE : (fdhRemE33 P n).eval ((m.write [j]
        [(12, ⟨.inl FdhCvTy.D, t (fdhTabSlot n (2 * j + 1))⟩)]).env [(1, j)]) =
        ⟨.inl .D, P.invf (P.skgen s) (t (fdhTabSlot n (2 * j + 1)))⟩ := by
      refine fdhRemE_inv_eval P n _ s t ?_ ?_ _ _ (2 * j + 1) ?_
      · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)]
        exact h1
      · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp [fdhTabVar])]
        exact h30
      · simp only [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get]
        erw [fdhTab_interp_odd]
        rfl
    refine sim_read hv (sim_write (sim_readR ρ (sim_writeR ρ (sim_read ?_ (sim_pure _ ?_ rfl)))))
    all_goals rw [hx]
    all_goals simp only [List.headD_cons, IdxEnv.vals, List.map_cons, List.map_nil]
    · rw [hV]
      simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, IdxEnv.get, h1]
      erw [fdhTab_interp_skgen, fdhTab_interp_invf]
    · rw [hV, fdhRemLF_write_ans P n m j 12 33 (fdhRemE33 P n) _ (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)),
        hE]
      rfl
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
      obtain ⟨k', hk', rfl⟩ := h14 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [findBind, Branches.vars, Branches.query, List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
        List.map_nil, IdxEnv.vals, Branches.lowerAt, Body.lower]
      have hev : ∀ m' : Mem (fdhTabSig P n), m'.arr 16 [j] = some ((fdhTabSig P n).idxVal k) →
          (fdhEven P (.var 16 [.idx 1])).eval (m'.env [(1, j)]) = ⟨.inl .idx, 2 * k⟩ :=
        fun m' h => by
          simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, h]
          erw [fdhTab_interp_even]
          rfl
      have hV : (Exp.evalList (((fdhRemLF P n m).write [j]
          [(16, (fdhTabSig P n).idxVal k)]).env [(1, j)])
          [fdhRemInvL P n (fdhRemAtL P n (fdhEven P (.var 16 [.idx 1])))]).headD
            (fdhTabSig P n).dfltVal =
          ⟨.inl .D, P.invf (P.skgen s) (t (fdhTabSlot n (2 * k)))⟩ := by
        simp only [Exp.evalList, List.headD_cons]
        refine fdhRemL_inv_eval P n _ s t ?_ ?_ _ _ (2 * k) (hev _ (by simp [Mem.write]))
        · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)]
          exact fdhRemLF_arr_40 P n m s hs
        · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp), fdhRemLF_arr_41]
          exact h30
      have hE : (fdhRemE31 P n).eval ((m.write [j] [(16, (fdhTabSig P n).idxVal k)]).env
          [(1, j)]) = ⟨.inl .D, P.invf (P.skgen s) (t (fdhTabSlot n (2 * k)))⟩ := by
        refine fdhRemE_inv_eval P n _ s t ?_ ?_ _ _ (2 * k) (hev _ (by simp [Mem.write]))
        · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)]
          exact h1
        · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp [fdhTabVar])]
          exact h30
      refine sim_readR ρ (sim_writeR ρ (sim_read ?_ (sim_pure _ ?_ rfl)))
      · rw [hV]
        simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, IdxEnv.get, h1, hv,
          Function.update_apply]
        erw [fdhTab_interp_skgen, fdhTab_interp_invf]
      · rw [hV, fdhRemLF_write_ans P n m j 16 31 (fdhRemE31 P n) _ (Or.inl ⟨rfl, rfl, rfl⟩), hE]
        rfl
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals, IdxEnv.get] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', rfl⟩ := h12 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [findBind, Branches.vars, Branches.query, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.zip_cons_cons,
        List.zip_nil_right, List.map_cons, List.map_nil, IdxEnv.vals, Branches.lowerAt,
        Body.lower]
      have hod : ∀ m' : Mem (fdhTabSig P n), m'.arr 15 [j] = some ((fdhTabSig P n).idxVal k) →
          (fdhOdd P (.var 15 [.idx 1])).eval (m'.env [(1, j)]) = ⟨.inl .idx, 2 * k + 1⟩ :=
        fun m' h => by
          simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, h]
          erw [fdhTab_interp_odd]
          rfl
      have hV : (Exp.evalList (((fdhRemLF P n m).write [j]
          [(15, (fdhTabSig P n).idxVal k)]).env [(1, j)])
          [fdhRemInvL P n (fdhRemAtL P n (fdhOdd P (.var 15 [.idx 1])))]).headD
            (fdhTabSig P n).dfltVal =
          ⟨.inl .D, P.invf (P.skgen s) (t (fdhTabSlot n (2 * k + 1)))⟩ := by
        simp only [Exp.evalList, List.headD_cons]
        refine fdhRemL_inv_eval P n _ s t ?_ ?_ _ _ (2 * k + 1) (hod _ (by simp [Mem.write]))
        · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)]
          exact fdhRemLF_arr_40 P n m s hs
        · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp), fdhRemLF_arr_41]
          exact h30
      have hE : (fdhRemE32 P n).eval ((m.write [j] [(15, (fdhTabSig P n).idxVal k)]).env
          [(1, j)]) = ⟨.inl .D, P.invf (P.skgen s) (t (fdhTabSlot n (2 * k + 1)))⟩ := by
        refine fdhRemE_inv_eval P n _ s t ?_ ?_ _ _ (2 * k + 1) (hod _ (by simp [Mem.write]))
        · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)]
          exact h1
        · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp [fdhTabVar])]
          exact h30
      refine sim_readR ρ (sim_writeR ρ (sim_read ?_ (sim_pure _ ?_ rfl)))
      · rw [hV]
        simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, IdxEnv.get, h1, hv,
          Function.update_apply]
        erw [fdhTab_interp_skgen, fdhTab_interp_invf]
      · rw [hV, fdhRemLF_write_ans P n m j 15 32 (fdhRemE32 P n) _
          (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), hE]
        rfl
    · simp [Branches.query] at hbr

/-- The tail of the test oracle once the comparison holds: the search of a signed message, and
`forge` when there is none. -/
noncomputable def fdhRemOTTail : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(7, 1)] [(3, [.var 7 []])]
      (.app (fdhTabB .eq_bitstring) [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
    (.event FdhCvEv.forge [.app (fdhTabB .tuple_unit) []] .yield)

/-- The tail of the test oracle simulates itself through `fdhRemLF`. -/
theorem fdhRemL_sim_OTTail (ρ : ParamVal) (m : Mem (fdhTabSig P n))
    (ev : List ((fdhTabSig P n).EvName × List (Val (fdhTabSig P n)))) :
    Sim ρ (fdhRemLF P n) id ((fdhRemOTTail P n).lower ρ []) ((fdhRemOTTail P n).lower ρ [])
      (m, ev) (fdhRemLF P n m, ev) := by
  refine sim_find ?_ fun r hr => ?_
  · refine FindQ.dist_congr (X := fun x => x ∉ fdhRemLChanged) (fdhRemLF_agree P n m) ρ _ _ ?_
    intro br hbr x hx
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    subst hbr
    simp [Exp.occursList, Exp.occurs] at hx
    simp only [fdhRemLChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
    intro hc; rcases hc with h | h | h | h | h | h | h <;> subst h <;> simp at hx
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
      exact sim_pure _ (fdhRemLF_write_list P n _ _ _ (by
        simp [findBind, Branches.vars, Branches.query, fdhRemLVars, fdhTabVar])) rfl
    · simp [Branches.query] at hbr

/-- **The test oracle**: after the write of its arguments, the body of the test oracle, the same
in the eager form and the left plug, simulates itself through `fdhRemLF`. -/
theorem fdhRemL_sim_OT (ρ : ParamVal) (m : Mem (fdhTabSig P n)) :
    Sim ρ (fdhRemLF P n) id ((fdhRemOTE P n).lower ρ []) ((fdhRemOTE P n).lower ρ [])
      (m, []) (fdhRemLF P n m, []) := by
  refine sim_find ?_ fun r hr => ?_
  · refine FindQ.dist_congr (X := fun x => x ∉ fdhRemLChanged) (fdhRemLF_agree P n m) ρ _ _ ?_
    intro br hbr x hx
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    subst hbr
    simp [Exp.occursList, Exp.occurs] at hx
    simp only [fdhRemLChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
    intro hc; rcases hc with h | h | h | h | h | h | h <;> subst h <;> simp at hx
  rcases r with _ | ⟨i, vs⟩
  · exact sim_pure _ rfl rfl
  · obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
    rw [hbr] at hbr'
    cases hbr'
    rcases i with _ | i
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      refine sim_write ?_
      rw [← fdhRemLF_write_list P n _ _ _ (by
        simp [findBind, Branches.vars, Branches.query, fdhRemLVars, fdhTabVar])]
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read (fdhRemLF_evalList P n _ _ _ (by
        intro x hx; simp [Exp.occursList, Exp.occurs] at hx
        simp only [fdhRemLChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
        intro hc; rcases hc with h | h | h | h | h | h | h <;> subst h <;> simp at hx)) ?_
      refine sim_write ?_
      rw [← fdhRemLF_write_list P n _ _ _ (by simp [fdhRemLVars, fdhTabVar])]
      refine sim_read (fdhRemLF_evalList P n _ _ _ (by
        intro x hx; simp [Exp.occursList, Exp.occurs] at hx
        simp only [fdhRemLChanged, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
        intro hc; rcases hc with h | h | h | h | h | h | h <;> subst h <;> simp at hx)) ?_
      split
      · exact fdhRemL_sim_OTTail P n ρ _ []
      · exact sim_pure _ rfl rfl
    · simp [Branches.query] at hbr

/-- **The first activation**: the call of the initial oracle of the eager form, which draws the
table and the seed, and the call of the initial oracle of the left plug, which draws the key pair
and the table, simulate one another through `fdhRemLF`. -/
theorem fdhRemL_sim_Ogen (qH qS : ℕ) (ρ : ParamVal) (vs : List (Val (fdhTabSig P n))) :
    Sim ρ (fdhRemLF P n) id
      ((fdhCvG₈ER P n qH qS).callProg ρ false [] [] vs (fdhRemOgenE P n))
      ((((fdhCvG₈ER P n qH qS).mapBody (fdhRemLT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).callProg ρ false [] []
          vs (fdhRemOgenL P n))
      ((fdhCvG₈ER P n qH qS).initMem, []) ((fdhCvG₈ER P n qH qS).initMem, []) := by
  set M := (fdhCvG₈ER P n qH qS).initMem with hM
  have hL : runL ρ ((fdhCvG₈ER P n qH qS).callProg ρ false [] [] vs (fdhRemOgenE P n)) (M, []) =
      ((fdhTabSig P n).dist (Sum.inr FdhTabTy.tab)).bind fun t =>
        ((fdhTabSig P n).dist (.inl .seed)).bind fun sd =>
          PMF.pure (((.ret (Exp.evalList (((((M.write []
            [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
            [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).write []
            [(8, (Exp.evalList ((((M.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
            [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).env [])
            [.app (fdhTabB .pkgen) [.var 1 []]]).headD (fdhTabSig P n).dfltVal)]).env [])
            [.var 8 []]), some 1),
            ((((M.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
            [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).write []
            [(8, (Exp.evalList ((((M.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
            [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).env [])
            [.app (fdhTabB .pkgen) [.var 1 []]]).headD (fdhTabSig P n).dfltVal)], [])), ()) := rfl
  have hR : runL ρ ((((fdhCvG₈ER P n qH qS).mapBody (fdhRemLT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).callProg ρ false [] []
          vs (fdhRemOgenL P n))
      (M, []) =
      ((fdhTabSig P n).dist (Sum.inr FdhTabTy.kp)).bind fun k =>
        ((fdhTabSig P n).dist (Sum.inr FdhTabTy.tab)).bind fun t =>
          PMF.pure (((.ret (Exp.evalList (((((M.write [] [(40, ⟨Sum.inr FdhTabTy.kp, k⟩)]).write []
            [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).write []
            [(8, (Exp.evalList ((((M.write [] [(40, ⟨Sum.inr FdhTabTy.kp, k⟩)]).write []
            [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).env [])
            [.app (Sum.inr FdhTabFn.pk) [.var 40 []]]).headD (fdhTabSig P n).dfltVal)]).env [])
            [.var 8 []]), some 1),
            ((((M.write [] [(40, ⟨Sum.inr FdhTabTy.kp, k⟩)]).write []
            [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).write []
            [(8, (Exp.evalList ((((M.write [] [(40, ⟨Sum.inr FdhTabTy.kp, k⟩)]).write []
            [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).env [])
            [.app (Sum.inr FdhTabFn.pk) [.var 40 []]]).headD
              (fdhTabSig P n).dfltVal)], [])), ()) := rfl
  have hkp : (fdhTabSig P n).dist (Sum.inr FdhTabTy.kp) =
      ((fdhTabSig P n).dist (.inl .seed)).map fun sd =>
        (show (fdhTabSig P n).Car (Sum.inr FdhTabTy.kp) from (P.pkgen sd, P.skgen sd)) := rfl
  unfold Sim
  erw [hL, hR]
  rw [hkp]
  simp only [PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_comm]
  erw [PMF.bind_map]
  refine congrArg _ (funext fun sd => congrArg _ (funext fun t => ?_))
  congr 1
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · simp [Exp.evalList, Exp.eval, Mem.env, Mem.write]
    erw [fdhTab_interp_pkgen]
  · clear hL hR hkp
    clear_value M
    subst hM
    dsimp only
    have hpk : (Exp.evalList (((((fdhCvG₈ER P n qH qS).initMem.write []
        [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).write []
        [(1, ⟨.inl .seed, sd⟩)]).env []) [.app (fdhTabB .pkgen) [.var 1 []]]).headD
          (fdhTabSig P n).dfltVal = ⟨.inl .pkey, P.pkgen sd⟩ := by
      simp [Exp.evalList, Exp.eval, Mem.env, Mem.write]
      erw [fdhTab_interp_pkgen]
    have hpk' : ∀ F0 : Mem (fdhTabSig P n), (Exp.evalList ((((F0.write []
        [(40, ⟨Sum.inr FdhTabTy.kp, (P.pkgen sd, P.skgen sd)⟩)]).write []
          [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
        [] []).env []) [.app (Sum.inr FdhTabFn.pk) [.var 40 []]]).headD (fdhTabSig P n).dfltVal =
        ⟨.inl .pkey, P.pkgen sd⟩ := fun F0 => by
      simp [Exp.evalList, Exp.eval, Mem.env, Mem.write]
      erw [fdhTab_interp_pk]
    rw [hpk, hpk', id, fdhRemLF_write_list P n _ _ _ (by simp [fdhRemLVars, fdhTabVar])]
    congr 1
    refine Mem.ext_fields (funext fun x => funext fun w => ?_) rfl rfl
    by_cases hw : w = []
    · subst hw
      by_cases h40 : x = 40
      · subst h40
        simp [fdhRemLF, fdhRemSeed, Mem.write, fdhTabVar]
        exact ⟨sd, rfl, rfl⟩
      by_cases h41 : x = 41
      · subst h41
        simp [fdhRemLF, Mem.write, fdhTabVar]
      simp only [fdhRemLF]
      split_ifs <;> simp_all [Mem.write, Pkg.initMem, fdhRemAns, fdhTabVar]
    · simp only [fdhRemLF]
      split_ifs <;> simp_all [Mem.write, Pkg.initMem, fdhRemAns, fdhTabVar] <;>
        split <;> simp_all

/-- The memory map keeps the initial memory of the eager form. -/
theorem fdhRemLF_initMem (qH qS : ℕ) :
    fdhRemLF P n (fdhCvG₈ER P n qH qS).initMem = (fdhCvG₈ER P n qH qS).initMem := by
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) rfl rfl
  simp only [fdhRemLF, fdhRemSeed, Pkg.initMem]
  split_ifs <;> simp [fdhRemAns] <;> split <;> simp

/-- The guards of the eager form are empty. -/
theorem fdhCvG₈ER_guards (qH qS : ℕ) :
    (fdhCvG₈ER P n qH qS).allDecl (fun _ _ g => g.isEmpty) = true := by
  rfl

/-- The guards of the left plug at a mapped memory hold as those of the eager form: both are
empty. -/
theorem fdhRemL_guardOk (qH qS : ℕ) (ρ : ParamVal) (m m' : Mem (fdhTabSig P n)) (av : AvailMap)
    (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (((fdhCvG₈ER P n qH qS).mapBody (fdhRemLT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).guardOk ρ m av o ĩ =
      (fdhCvG₈ER P n qH qS).guardOk ρ m' av o ĩ := by
  unfold Pkg.guardOk
  rw [Pkg.guard?_withInit, Pkg.guard?_mapBody]
  cases h : (fdhCvG₈ER P n qH qS).guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    obtain ⟨_, _, hgd⟩ := Pkg.allDecl_guard? ρ _ _ (fdhCvG₈ER_guards P n qH qS) h
    simp only [List.isEmpty_iff] at hgd
    subst hgd
    rfl

/-- **The instances of the eager form**, under the availability discipline: `OH` at `[(0, i)]`
with the argument `2`, `OS` at `[(1, i)]` with the argument `3`, `OT` and `Ogen` at `[]`. -/
theorem fdhCvG₈ER_inst (qH qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (o : FdhCvOrc) (ĩ : List ℕ) {r : IdxEnv × List (Var × (fdhTabSig P n).Ty) ×
      Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))}
    (h : (fdhCvG₈ER P n qH qS).inst? ρ av o ĩ = some r) :
    (o = .OH → ∀ i, ĩ = [i] → r = ([(0, i)], [(2, .inl .bitstring)], fdhRemOHE P n)) ∧
    (o = .OS → ∀ i, ĩ = [i] → r = ([(1, i)], [(3, .inl .bitstring)], fdhRemOSE P n)) ∧
    (o = .OT → ĩ = [] →
      r = ([], [(5, .inl .bitstring), (6, .inl .D)], fdhRemOTE P n)) ∧
    (o = .Ogen → ĩ = [] → r = ([], [], fdhRemOgenE P n)) := by
  rw [fdhCvG₈ER_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl i rfl
    rcases sp with _ | n'
    · simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
    · have hn : n' = 1 := by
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
  · rintro rfl i rfl
    rcases sp with _ | n'
    · simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
    · have hn : n' = 1 := by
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
  · rintro rfl rfl
    have hpre : pre = [] := by
      rcases pre with _ | ⟨_, _⟩
      · rfl
      · simp at h2
    subst hpre
    have hι0 : ι = [] := by
      have := hav _ _ _ hι
      simpa [IdxEnv.vals] using this
    subst hι0
    rcases sp with _ | n'
    · simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
    · have hn : n' = 1 := by
        by_contra hn
        simp [Pkg.oset?] at hQ
        exact hn hQ.1.symm
      subst hn
      simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
      obtain ⟨_, _, rfl⟩ := hQi
      rfl
  · rintro rfl rfl
    have hpre : pre = [] := by
      rcases pre with _ | ⟨_, _⟩
      · rfl
      · simp at h2
    subst hpre
    have hι0 : ι = [] := by
      have := hav _ _ _ hι
      simpa [IdxEnv.vals] using this
    subst hι0
    rcases sp with _ | n'
    · simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
      obtain ⟨_, _, rfl⟩ := hQi
      rfl
    · have hn : n' = 1 := by
        by_contra hn
        simp [Pkg.oset?] at hQ
        exact hn hQ.1.symm
      subst hn
      simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi

/-- Before the first activation of the eager form only the initial oracle has an instance. -/
theorem fdhCvG₈ER_inst_init (qH qS : ℕ) (ρ : ParamVal) (o : FdhCvOrc) (ĩ : List ℕ)
    (ho : o ≠ FdhCvOrc.Ogen) :
    (fdhCvG₈ER P n qH qS).inst? ρ (fdhCvG₈ER P n qH qS).initSt.avail o ĩ = none := by
  cases h : (fdhCvG₈ER P n qH qS).inst? ρ (fdhCvG₈ER P n qH qS).initSt.avail o ĩ with
  | none => rfl
  | some r =>
    exfalso
    rw [fdhCvG₈ER_eq] at h
    obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
    simp only [Pkg.initSt] at hι
    split_ifs at hι with hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hι
    simp [Pkg.oset?] at hQ
    subst hQ
    cases o <;> simp_all [OSet.inst?]

/-- **The invariant of the eager form** along the left plug: the availability discipline; before
the first activation the initial memory and availability; after it, the initial oracle used, the
table `30` and the seed `1` drawn, and every preimage of `14` and `12` the entry of the table at
its even or odd slot. -/
def fdhRemLInv (qH qS : ℕ) (st : DenSt (fdhTabSig P n))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool) : Prop :=
  AvailMap.Wf st.avail ∧
  (st.started = false →
    st.mem = (fdhCvG₈ER P n qH qS).initMem ∧ st.avail = (fdhCvG₈ER P n qH qS).initSt.avail) ∧
  (st.started = true → (∀ i, used FdhCvOrc.Ogen i = true) ∧
    ∃ (t : Fin (n + 1) → P.D) (s : P.seed),
      st.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩ ∧
      st.mem.arr 1 [] = some ⟨.inl .seed, s⟩ ∧
      (∀ ĩ v, st.mem.arr 14 ĩ = some v →
        ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k))⟩) ∧
      (∀ ĩ v, st.mem.arr 12 ĩ = some v →
        ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩))

/-- The argument variables of the declarations of game 8: `2`, `3`, or `5` and `6`. -/
abbrev FdhRemArgs (xs : List (Var × (fdhTabSig P n).Ty)) : Prop :=
  xs.map Prod.fst = [2] ∨ xs.map Prod.fst = [3] ∨ xs.map Prod.fst = [5, 6]

/-- The argument variables are among `2`, `3`, `5`, `6`. -/
theorem fdhRemArgs_mem (xs : List (Var × (fdhTabSig P n).Ty)) (hxs : FdhRemArgs P n xs) (x : Var)
    (hx : x ∈ xs.map Prod.fst) : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 := by
  rcases hxs with h | h | h <;> rw [h] at hx <;> simp at hx <;> simp_all

/-- The arguments of a call commute with the memory map. -/
theorem fdhRemLF_write_args (ĩ : List ℕ) (xs : List (Var × (fdhTabSig P n).Ty))
    (vs : List (Val (fdhTabSig P n))) (m : Mem (fdhTabSig P n)) (hxs : FdhRemArgs P n xs) :
    fdhRemLF P n (m.write ĩ ((xs.map Prod.fst).zip vs)) =
      (fdhRemLF P n m).write ĩ ((xs.map Prod.fst).zip vs) :=
  fdhRemLF_write_list P n ĩ _ m fun b hb => by
    have := fdhRemArgs_mem P n xs hxs b.1 (List.of_mem_zip hb).1
    simp only [fdhRemLVars, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
    rcases this with h | h | h | h <;> rw [h] <;> decide

/-- The arguments of a call keep the arrays of other variables. -/
theorem fdhRem_write_args_arr (ĩ : List ℕ) (xs : List (Var × (fdhTabSig P n).Ty))
    (vs : List (Val (fdhTabSig P n))) (m : Mem (fdhTabSig P n)) (x : Var)
    (hxs : FdhRemArgs P n xs) (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) :
    (m.write ĩ ((xs.map Prod.fst).zip vs)).arr x = m.arr x :=
  Mem.write_arr_eq_of_not_mem _ _ _ _ fun h => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    have := fdhRemArgs_mem P n xs hxs b.1 (List.of_mem_zip hb).1
    rcases this with h | h | h | h <;> simp_all

/-- **The calls of the eager form and of the left plug simulate one another** at an unused
instance, on the invariant `fdhRemLInv`. -/
theorem fdhRemL_step (qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P n))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (a : (fdhCvIface P qH qS).Arg o) (ι : IdxEnv) (xs : List (Var × (fdhTabSig P n).Ty))
    (b : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)))
    (hinv : fdhRemLInv P n qH qS st used) (hu : used o i = false)
    (hi : (fdhCvG₈ER P n qH qS).inst? ρ st.avail o ((fdhTabEnc P n qH qS).idx o i) =
      some (ι, xs, b)) :
    Sim ρ (fdhRemLF P n)
      id ((fdhCvG₈ER P n qH qS).callProg ρ st.started ι xs ((fdhTabEnc P n qH qS).arg o a) b)
      ((((fdhCvG₈ER P n qH qS).mapBody (fdhRemLT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).callProg ρ st.started ι xs
          ((fdhTabEnc P n qH qS).arg o a) (fdhRemLT P n b))
      (st.mem, []) (fdhRemLF P n st.mem, []) := by
  obtain ⟨hwf, hpre, hpost⟩ := hinv
  have hstart : o ≠ FdhCvOrc.Ogen → st.started = true := fun ho => by
    cases h : st.started
    · obtain ⟨-, hav⟩ := hpre h
      rw [hav, fdhCvG₈ER_inst_init P n qH qS ρ o _ ho] at hi
      cases hi
    · rfl
  have hI := fdhCvG₈ER_inst P n qH qS ρ hwf o _ hi
  cases o with
  | Ogen =>
    have hs : st.started = false := by
      cases h : st.started
      · rfl
      · exact absurd ((hpost h).1 i) (by simp [hu])
    obtain ⟨hm, -⟩ := hpre hs
    have he := hI.2.2.2 rfl rfl
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hs, hm, fdhRemLT_Ogen]
    rw [fdhRemLF_initMem]
    exact fdhRemL_sim_Ogen P n qH qS ρ ((fdhTabEnc P n qH qS).arg FdhCvOrc.Ogen a)
  | OH =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, -, -, -⟩ := (hpost hs).2
    have he := hI.1 rfl _ rfl
    cases he
    rw [hs, fdhRemLT_OH]
    refine sim_write ?_
    dsimp only
    erw [← fdhRemLF_write_args P n _ _ _ st.mem (Or.inl rfl)]
    exact fdhRemL_sim_OH P n ρ _ _ t
      ((congrFun (fdhRem_write_args_arr P n _ _ _ _ _ (Or.inl rfl) (by simp [fdhTabVar])) []).trans
        h30)
  | OS =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h14, h12⟩ := (hpost hs).2
    have he := hI.2.1 rfl _ rfl
    cases he
    rw [hs, fdhRemLT_OS]
    refine sim_write ?_
    dsimp only
    erw [← fdhRemLF_write_args P n _ _ _ st.mem (Or.inr (Or.inl rfl))]
    have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
      (IdxEnv.vals [(1, (i : Fin qS).val)]) [(3, .inl FdhCvTy.bitstring)]
      ((fdhTabEnc P n qH qS).arg FdhCvOrc.OS a) st.mem x (Or.inr (Or.inl rfl)) hx
    exact fdhRemL_sim_OS P n ρ _ _ t sd
      ((congrFun (hx fdhTabVar (by simp [fdhTabVar])) []).trans h30)
      ((congrFun (hx 1 (by decide)) []).trans h1)
      (fun ĩ v h => h14 ĩ v ((congrFun (hx 14 (by decide)) ĩ).symm.trans h))
      (fun ĩ v h => h12 ĩ v ((congrFun (hx 12 (by decide)) ĩ).symm.trans h))
  | OT =>
    have he := hI.2.2.1 rfl rfl
    cases he
    rw [hstart (fun h => by cases h), fdhRemLT_OT]
    refine sim_write ?_
    dsimp only
    erw [← fdhRemLF_write_args P n _ _ _ st.mem (Or.inr (Or.inr rfl))]
    exact fdhRemL_sim_OT P n ρ _

/-- The variables the hash oracle of the eager form defines. -/
theorem fdhRemOHE_defs : (fdhRemOHE P n).defs = [13, 10, 14] := rfl

/-- The variables the signing oracle of the eager form defines. -/
theorem fdhRemOSE_defs : (fdhRemOSE P n).defs = [16, 15, 12] := rfl

/-- The variables the test oracle defines. -/
theorem fdhRemOTE_defs : (fdhRemOTE P n).defs = [20, 18, 7] := rfl

/-- **A call of a drawing oracle of the eager form writes a preimage read off the table**: after
the run of the body of `OH` (`OS`) at the instance `i`, the entry `14[i]` (`12[i]`) is unchanged or
the entry of the table at the even (odd) slot of `i`. -/
theorem fdhRemE_run_draw (ρ : ParamVal) (m : Mem (fdhTabSig P n)) (o : FdhCvOrc)
    (ho : o = .OH ∨ o = .OS) (i : ℕ)
    (ev : List ((fdhTabSig P n).EvName × List (Val (fdhTabSig P n))))
    (t : Fin (n + 1) → P.D) (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    {out : Out (fdhTabSig P n)} {s' : HSt (fdhTabSig P n)}
    (hr : (Prog.run (memH ρ) ((if o = .OH then fdhRemOHE P n else fdhRemOSE P n).lower ρ
      [(fdhRemRep o, i)]) (m, ev)).Returns (out, s')) :
    s'.1.arr (fdhRemX o) [i] = m.arr (fdhRemX o) [i] ∨
      s'.1.arr (fdhRemX o) [i] = some ⟨.inl .D, t (fdhTabSlot n (fdhRemPos o i))⟩ := by
  have hat := fdhRemAt_evalList P n m t h30 o ho i
  rcases ho with rfl | rfl
  all_goals
    simp only [fdhRemOHE, fdhRemOSE, ↓reduceIte, reduceCtorEq, Body.lower, Prog.run, memH,
      OracleAdv.bind, OracleAdv.returns_rand_iff] at hr
    obtain ⟨b, -, hb⟩ := hr
    rcases b with _ | ⟨j, vs⟩
    · right
      simp only [Prog.run, memH, OracleAdv.bind, OracleAdv.returns_ret_iff] at hb
      erw [hat] at hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj hb
      simp [Mem.write, IdxEnv.vals, fdhRemX, fdhRemRep]
    · left
      rcases j with _ | _ | j <;>
        simp only [Branches.lowerAt, Body.lower, Prog.run, memH, OracleAdv.bind,
          OracleAdv.returns_ret_iff] at hb <;>
        obtain ⟨-, rfl⟩ := Prod.mk.inj hb <;>
        exact congrFun (Mem.write_arr_eq_of_not_mem _ _ _ _ (by
          first
          | (simp [findBind, Branches.vars, Branches.query, fdhRemX]; done)
          | (simp [findBind, Branches.vars, Branches.query, fdhRemX]
             intro x y h
             rcases vs with _ | ⟨_, _⟩ <;> simp_all))) [i]

/-- A call program at a started state is the write of the arguments followed by the body. -/
theorem fdhCvG₈ER_callProg_started (qH qS : ℕ) (ρ : ParamVal) (m : Mem (fdhTabSig P n))
    (ι : IdxEnv) (xs : List (Var × (fdhTabSig P n).Ty)) (vs : List (Val (fdhTabSig P n)))
    (b : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)))
    {y : Out (fdhTabSig P n) × HSt (fdhTabSig P n)}
    (hy : (Prog.run (memH ρ) ((fdhCvG₈ER P n qH qS).callProg ρ true ι xs vs b) (m, [])).Returns
      y) :
    (Prog.run (memH ρ) (b.lower ρ ι) (m.write ι.vals ((xs.map Prod.fst).zip vs), [])).Returns y :=
  hy

/-- **The first activation of the eager form** ends in the initial memory with a table, a seed and
its public key. -/
theorem fdhCvG₈ER_callProg_Ogen (qH qS : ℕ) (ρ : ParamVal) (vs : List (Val (fdhTabSig P n)))
    {y : Out (fdhTabSig P n) × HSt (fdhTabSig P n)}
    (hy : (Prog.run (memH ρ) ((fdhCvG₈ER P n qH qS).callProg ρ false [] [] vs (fdhRemOgenE P n))
      ((fdhCvG₈ER P n qH qS).initMem, [])).Returns y) :
    ∃ (t : Fin (n + 1) → P.D) (sd : P.seed) (v : Val (fdhTabSig P n)), y.2.1 =
      ((((fdhCvG₈ER P n qH qS).initMem.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
        [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).write [] [(8, v)] := by
  have e : (fdhCvG₈ER P n qH qS).callProg ρ false [] [] vs (fdhRemOgenE P n) =
      .liftBind (.sample (Sum.inr FdhTabTy.tab)) fun t =>
        .liftBind (.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]) fun _ =>
          .liftBind (.write [] []) fun _ =>
            .liftBind (.sample (.inl .seed)) fun sd =>
              .liftBind (.write [] [(1, ⟨.inl .seed, sd⟩)]) fun _ =>
                .liftBind (.read [.app (fdhTabB .pkgen) [.var 1 []]] []) fun ws =>
                  .liftBind (.write [] [(8, ws.headD (fdhTabSig P n).dfltVal)]) fun _ =>
                    .liftBind (.read [.var 8 []] []) fun vs' => .pure (.ret vs', some 1) := rfl
  rw [e] at hy
  simp only [Prog.run, memH, OracleAdv.returns_bind_iff, OracleAdv.returns_rand_iff,
    OracleAdv.returns_ret_iff] at hy
  obtain ⟨_, ⟨t, -, rfl⟩, _, rfl, _, rfl, _, ⟨sd, -, rfl⟩, _, rfl, _, rfl, _, rfl, _, rfl,
    rfl⟩ := hy
  exact ⟨t, sd, _, rfl⟩

/-- **The calls of the eager form keep the invariant `fdhRemLInv`** once the called instance is
marked used. -/
theorem fdhRemL_keep (qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P n))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (a : (fdhCvIface P qH qS).Arg o)
    (r : ((fdhCvG₈ER P n qH qS).den ρ (fdhTabEnc P n qH qS)).State ×
      CvRet ((fdhCvIface P qH qS).Res o) × List (fdhCvIface P qH qS).Ev)
    (hinv : fdhRemLInv P n qH qS st used) (hu : used o i = false)
    (hr : (((fdhCvG₈ER P n qH qS).den ρ (fdhTabEnc P n qH qS)).body st o i a).Returns r) :
    fdhRemLInv P n qH qS r.1 (Function.update used o (Function.update (used o) i true)) := by
  obtain ⟨hwf, hpre, hpost⟩ := hinv
  cases hi : (fdhCvG₈ER P n qH qS).inst? ρ st.avail o ((fdhTabEnc P n qH qS).idx o i) with
  | none =>
    simp only [Pkg.den, hi] at hr
    have hr' := (OracleAdv.returns_ret_iff _ _).1 hr
    subst hr'
    exact ⟨hwf, hpre, fun hs => ⟨fun i' => used_update_of ((hpost hs).1 i'), (hpost hs).2⟩⟩
  | some x =>
    obtain ⟨ι, xs, b⟩ := x
    simp only [Pkg.den, hi] at hr
    obtain ⟨y, hy, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    have hr'' := (OracleAdv.returns_ret_iff _ _).1 hr'
    subst hr''
    have hstart : o ≠ FdhCvOrc.Ogen → st.started = true := fun ho => by
      cases h : st.started
      · obtain ⟨-, hav⟩ := hpre h
        rw [hav, fdhCvG₈ER_inst_init P n qH qS ρ o _ ho] at hi
        cases hi
      · rfl
    have hself : Function.update used o (Function.update (used o) i true) o i = true := by simp
    have hI := fdhCvG₈ER_inst P n qH qS ρ hwf o _ hi
    refine ⟨hwf.after ι y.1.2 y.2.1, fun h => by simp [DenSt.after] at h, fun _ => ?_⟩
    cases o with
    | Ogen =>
      have hs : st.started = false := by
        cases h : st.started
        · rfl
        · exact absurd ((hpost h).1 i) (by simp [hu])
      obtain ⟨hm, -⟩ := hpre hs
      have he := hI.2.2.2 rfl rfl
      cases he
      rw [hs, hm] at hy
      obtain ⟨t, sd, v, hM⟩ := fdhCvG₈ER_callProg_Ogen P n qH qS ρ _ hy
      refine ⟨fun i' => by cases i'; cases i; exact hself, t, sd, ?_, ?_, ?_, ?_⟩
      · simp [DenSt.after, hM, Mem.write, fdhTabVar]
      · simp [DenSt.after, hM, Mem.write, fdhTabVar]
      · intro ĩ v' hv
        simp [DenSt.after, hM, Mem.write, fdhTabVar, Pkg.initMem] at hv
      · intro ĩ v' hv
        simp [DenSt.after, hM, Mem.write, fdhTabVar, Pkg.initMem] at hv
    | OH =>
      have hs := hstart (fun h => by cases h)
      obtain ⟨hOg, t, sd, h30, h1, h14, h12⟩ := hpost hs
      have he := hI.1 rfl _ rfl
      cases he
      rw [hs] at hy
      have hy' := fdhCvG₈ER_callProg_started P n qH qS ρ _ _ _ _ _ hy
      have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
        (IdxEnv.vals [(0, (i : Fin qH).val)]) [(2, .inl FdhCvTy.bitstring)]
        ((fdhTabEnc P n qH qS).arg FdhCvOrc.OH a) st.mem x (Or.inl rfl) hx
      have hf := fun x w h => Body.run_arr_eq ρ (fdhRemOHE P n) _ _ hy' x w h
      refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_, ?_⟩
      · simp only [DenSt.after]
        rw [hf fdhTabVar [] (Or.inl (by rw [fdhRemOHE_defs]; decide))]
        exact (congrFun (hx fdhTabVar (by decide)) []).trans h30
      · simp only [DenSt.after]
        rw [hf 1 [] (Or.inl (by rw [fdhRemOHE_defs]; decide))]
        exact (congrFun (hx 1 (by decide)) []).trans h1
      · intro ĩ v hv
        simp only [DenSt.after] at hv
        by_cases hĩ : ĩ = [(i : Fin qH).val]
        · subst hĩ
          rcases fdhRemE_run_draw P n ρ _ .OH (Or.inl rfl) _ [] t
            ((congrFun (hx fdhTabVar (by decide)) []).trans h30) hy' with h | h
          · simp only [fdhRemX] at h
            erw [h] at hv
            exact h14 _ _ ((congrFun (hx 14 (by decide)) _).symm.trans hv)
          · simp only [fdhRemX, fdhRemPos] at h
            erw [h] at hv
            cases hv
            exact ⟨_, rfl, rfl⟩
        · rw [hf 14 ĩ (Or.inr hĩ)] at hv
          exact h14 _ _ ((congrFun (hx 14 (by decide)) _).symm.trans hv)
      · intro ĩ v hv
        simp only [DenSt.after] at hv
        rw [hf 12 ĩ (Or.inl (by rw [fdhRemOHE_defs]; decide))] at hv
        exact h12 _ _ ((congrFun (hx 12 (by decide)) _).symm.trans hv)
    | OS =>
      have hs := hstart (fun h => by cases h)
      obtain ⟨hOg, t, sd, h30, h1, h14, h12⟩ := hpost hs
      have he := hI.2.1 rfl _ rfl
      cases he
      rw [hs] at hy
      have hy' := fdhCvG₈ER_callProg_started P n qH qS ρ _ _ _ _ _ hy
      have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
        (IdxEnv.vals [(1, (i : Fin qS).val)]) [(3, .inl FdhCvTy.bitstring)]
        ((fdhTabEnc P n qH qS).arg FdhCvOrc.OS a) st.mem x (Or.inr (Or.inl rfl)) hx
      have hf := fun x w h => Body.run_arr_eq ρ (fdhRemOSE P n) _ _ hy' x w h
      refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_, ?_⟩
      · simp only [DenSt.after]
        rw [hf fdhTabVar [] (Or.inl (by rw [fdhRemOSE_defs]; decide))]
        exact (congrFun (hx fdhTabVar (by decide)) []).trans h30
      · simp only [DenSt.after]
        rw [hf 1 [] (Or.inl (by rw [fdhRemOSE_defs]; decide))]
        exact (congrFun (hx 1 (by decide)) []).trans h1
      · intro ĩ v hv
        simp only [DenSt.after] at hv
        rw [hf 14 ĩ (Or.inl (by rw [fdhRemOSE_defs]; decide))] at hv
        exact h14 _ _ ((congrFun (hx 14 (by decide)) _).symm.trans hv)
      · intro ĩ v hv
        simp only [DenSt.after] at hv
        by_cases hĩ : ĩ = [(i : Fin qS).val]
        · subst hĩ
          rcases fdhRemE_run_draw P n ρ _ .OS (Or.inr rfl) _ [] t
            ((congrFun (hx fdhTabVar (by decide)) []).trans h30) hy' with h | h
          · simp only [fdhRemX] at h
            erw [h] at hv
            exact h12 _ _ ((congrFun (hx 12 (by decide)) _).symm.trans hv)
          · simp only [fdhRemX, fdhRemPos] at h
            erw [h] at hv
            cases hv
            exact ⟨_, rfl, rfl⟩
        · rw [hf 12 ĩ (Or.inr hĩ)] at hv
          exact h12 _ _ ((congrFun (hx 12 (by decide)) _).symm.trans hv)
    | OT =>
      have hs := hstart (fun h => by cases h)
      obtain ⟨hOg, t, sd, h30, h1, h14, h12⟩ := hpost hs
      have he := hI.2.2.1 rfl rfl
      cases he
      rw [hs] at hy
      have hy' := fdhCvG₈ER_callProg_started P n qH qS ρ _ _ _ _ _ hy
      have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
        (IdxEnv.vals []) [(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)]
        ((fdhTabEnc P n qH qS).arg FdhCvOrc.OT a) st.mem x (Or.inr (Or.inr rfl)) hx
      have hf := fun x w h => Body.run_arr_eq ρ (fdhRemOTE P n) _ _ hy' x w h
      refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_, ?_⟩
      · simp only [DenSt.after]
        rw [hf fdhTabVar [] (Or.inl (by rw [fdhRemOTE_defs]; decide))]
        exact (congrFun (hx fdhTabVar (by decide)) []).trans h30
      · simp only [DenSt.after]
        rw [hf 1 [] (Or.inl (by rw [fdhRemOTE_defs]; decide))]
        exact (congrFun (hx 1 (by decide)) []).trans h1
      · intro ĩ v hv
        simp only [DenSt.after] at hv
        rw [hf 14 ĩ (Or.inl (by rw [fdhRemOTE_defs]; decide))] at hv
        exact h14 _ _ ((congrFun (hx 14 (by decide)) _).symm.trans hv)
      · intro ĩ v hv
        simp only [DenSt.after] at hv
        rw [hf 12 ĩ (Or.inl (by rw [fdhRemOTE_defs]; decide))] at hv
        exact h12 _ _ ((congrFun (hx 12 (by decide)) _).symm.trans hv)

/-- **The eager form of game 8 with both groups on one table realizes the left plug of
`remove_invf(f)` in its form over the eager game** with bound `0`. -/
theorem fdhCvG₈ER_indist_G₈LE (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys
      ((((fdhCvG₈ER P n qH qS).mapBody (fdhRemLT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).game ρ (fdhTabEnc P n qH qS)).sys
      fun _ _ => 0 :=
  Pkg.indist_mapBody_withInit ρ (fdhTabEnc P n qH qS) (fdhCvG₈ER P n qH qS)
    (fdhRemLT P n)
    [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)] (fdhRemLF P n) (fdhRemLInv P n qH qS)
    ⟨AvailMap.wf_initSt _, fun _ => ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩
    (fdhRemLF_initMem P n qH qS)
    (fun _ _ _ o ĩ vs => congrFun (fdhRemL_guardOk P n qH qS ρ _ _ _ o ĩ) vs)
    (fun st used o i a r h hu hr => fdhRemL_keep P n qH qS ρ st used o i a r h hu hr)
    (fun st used o i a ι xs b h hu hi => fdhRemL_step P n qH qS ρ st used o i a ι xs b h hu hi)

end Sim

/-- **Game 8 realizes the left plug of `remove_invf(f)`** with bound `0`: the link `h₈L` of
`fdhCv_forge_of_removeInvfLinks`. Game 8 realizes its eager form with both groups on one table
(`fdhCvG₈_indist_G₈ER`), which realizes the left plug (`fdhCvG₈ER_indist_G₈LE`,
`fdhCvG₈L_eq`). -/
theorem fdhCvG₈_indist_G₈L (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₈L P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys fun _ _ => 0 := by
  rw [fdhCvG₈L_eq]
  simpa using ((fdhCvG₈_indist_G₈ER P (2 * (qH + qS)) qH qS le_rfl ρ).1).trans
    (fdhCvG₈ER_indist_G₈LE P (2 * (qH + qS)) qH qS ρ)

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
