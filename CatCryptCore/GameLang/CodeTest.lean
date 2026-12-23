/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Code
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.Games
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_1_9

/-!
# Tests of the closed encoding of games: the games of the imported FDH and HPKE Base traces

The coding of the signature and the interface of the imported FDH trace
(`CryptoVerifLogic/Import/FDH/Prims.lean`) at every choice of the primitives: nine type codes (the
type of tables of the random oracle among them), twenty function symbols (the table symbols among
them), one event, no table and four oracle names. The code of a game does not
depend on the primitives (`t_enc_closed`), and decoding inverts encoding (`t_dec_enc`).

The coding of the signature and the interface of the imported HPKE Base trace
(`CryptoVerifLogic/Import/HPKEBase/Prims.lean`) at every choice of the primitives: twenty-two type
codes, fifty-two function symbols, no event, one table and four oracle names.

## Main results

* `fdhTab`, `fdhDecMap`, `fdhCoding` — the table, the decoding and the coding of the FDH trace.
* `t_enc_closed` — the code of game 1 at any primitives is its code at the closed instance.
* `t_dec_enc` — decoding the code of game 18 gives game 18.
* `t_enc_init` — the code of game 1 evaluates: it has no initial draws and one site.
* `hpkeTab`, `hpkeDecMap`, `hpkeCoding` — the table, the decoding and the coding of the HPKE Base
  trace.
* `t_hpke_enc_closed` — the code of HPKE game 1 at any primitives is its code at the closed
  instance.
* `t_hpke_dec_enc` — decoding the code of HPKE game 9 gives game 9.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CodeTest

open CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
open CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

/-- The table of the signature of the FDH trace. -/
def fdhTab : SigTab where
  nTy := 9
  nFn := 20
  nEv := 1
  nTbl := 0
  nOrc := 4
  dom := ![[1, 4], [5, 3], [4, 4], [], [3, 3], [0, 3], [2], [2], [], [], [], [0, 3], [2], [], [7, 7], [],
    [8, 4], [8, 4], [4, 3, 8], []]
  cod := ![3, 3, 6, 4, 6, 3, 5, 0, 6, 4, 3, 3, 0, 6, 6, 6, 6, 3, 8, 8]
  boolTy := 6
  idxTy := 7
  tblTy t := t.elim0

/-- The encoding of the type codes of the FDH trace. -/
def fdhEncTy : FdhCvTy → Fin 9
  | .pkey => 0
  | .hashkey => 1
  | .seed => 2
  | .D => 3
  | .bitstring => 4
  | .skey => 5
  | .bool => 6
  | .idx => 7
  | .tab_hash => 8

/-- The encoding of the function symbols of the FDH trace. -/
def fdhEncFn : FdhCvFn → Fin 20
  | .hash => 0
  | .invf => 1
  | .eq_bitstring => 2
  | .tuple_unit => 3
  | .eq_D => 4
  | .f => 5
  | .skgen => 6
  | .pkgen => 7
  | .cfalse => 8
  | .cst_bitstring => 9
  | .cst_D => 10
  | .f' => 11
  | .pkgen' => 12
  | .cst_bool => 13
  | .eq_idx => 14
  | .ctrue => 15
  | .hash_mem => 16
  | .hash_lookup => 17
  | .hash_cons => 18
  | .hash_empty => 19

/-- The encoding of the oracle names of the FDH trace. -/
def fdhEncOrc : FdhCvOrc → Fin 4
  | .Ogen => 0
  | .OH => 1
  | .OS => 2
  | .OT => 3

/-- The decoding of the type codes of the FDH trace. -/
def fdhDecTy : Fin 9 → FdhCvTy :=
  ![.pkey, .hashkey, .seed, .D, .bitstring, .skey, .bool, .idx, .tab_hash]

/-- The decoding of the function symbols of the FDH trace. -/
def fdhDecFn : Fin 20 → FdhCvFn :=
  ![.hash, .invf, .eq_bitstring, .tuple_unit, .eq_D, .f, .skgen, .pkgen, .cfalse, .cst_bitstring,
    .cst_D, .f', .pkgen', .cst_bool, .eq_idx, .ctrue, .hash_mem, .hash_lookup, .hash_cons,
    .hash_empty]

/-- The decoding of the oracle names of the FDH trace. -/
def fdhDecOrc : Fin 4 → FdhCvOrc := ![.Ogen, .OH, .OS, .OT]

/-- The decoding of type codes is injective. -/
theorem fdhDecTy_injective : Function.Injective fdhDecTy := by decide

/-- The decoding of function symbols is injective. -/
theorem fdhDecFn_injective : Function.Injective fdhDecFn := by decide

/-- The argument types of the decoded symbols are the decoded argument types. -/
theorem fdhDec_dom : ∀ f, fdhCvDom (fdhDecFn f) = (fdhTab.dom f).map fdhDecTy := by decide

/-- The result types of the decoded symbols are the decoded result types. -/
theorem fdhDec_cod : ∀ f, fdhCvCod (fdhDecFn f) = fdhDecTy (fdhTab.cod f) := by decide

/-- Decoding inverts the encoding of type codes. -/
theorem fdhDecTy_enc : ∀ t, fdhDecTy (fdhEncTy t) = t := by intro t; cases t <;> rfl

/-- Decoding inverts the encoding of function symbols. -/
theorem fdhDecFn_enc : ∀ g, fdhDecFn (fdhEncFn g) = g := by intro g; cases g <;> rfl

/-- Decoding inverts the encoding of oracle names. -/
theorem fdhDecOrc_enc : ∀ o, fdhDecOrc (fdhEncOrc o) = o := by intro o; cases o <;> rfl

/-- The decoding of the table of the FDH trace, at the primitives `P`. -/
def fdhDecMap (P : FdhCvPrims) : CvSig.Map fdhTab.sig (fdhCvSig P) where
  ty := fdhDecTy
  fn := fdhDecFn
  ev _ := .forge
  tbl t := t.elim0
  ty_inj := fdhDecTy_injective
  fn_inj := fdhDecFn_injective
  dom_fn := fdhDec_dom
  cod_fn := fdhDec_cod
  boolTy_eq := rfl
  idxTy_eq := rfl
  tblTy_tbl t := t.elim0

/-- **The coding of the FDH trace** at the primitives `P` and the query bounds `qH`, `qS`. -/
def fdhCoding (P : FdhCvPrims) (qH qS : ℕ) :
    GameCoding (fdhCvSig P) (fdhCvIface P qH qS) where
  tab := fdhTab
  map := fdhDecMap P
  orc := fdhDecOrc
  encTy := fdhEncTy
  encFn := fdhEncFn
  encEv _ := ⟨0, Nat.one_pos⟩
  encTbl t := t.elim
  encOrc := fdhEncOrc
  ty_enc := fdhDecTy_enc
  fn_enc := fdhDecFn_enc
  ev_enc e := by cases e; rfl
  tbl_enc t := t.elim
  orc_enc := fdhDecOrc_enc

/-- **The code of a game does not depend on the primitives**: the code of game 1 at the primitives
`P` is its code at the closed instance. -/
theorem t_enc_closed (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCoding P qH qS).enc (fdhCvG₁ P qH qS) =
      (fdhCoding fdhCvPrims₀ 0 0).enc (fdhCvG₁ fdhCvPrims₀ 0 0) := rfl

/-- **Decoding inverts encoding** at game 18 of the trace. -/
theorem t_dec_enc (P : FdhCvPrims) (qH qS : ℕ) :
    (fdhCoding P qH qS).dec ((fdhCoding P qH qS).enc (fdhCvG₁₈ P qH qS)) = fdhCvG₁₈ P qH qS :=
  (fdhCoding P qH qS).dec_enc _

/-- The code of game 1 evaluates in the kernel: no initial draws and one site. -/
theorem t_enc_init :
    ((fdhCoding fdhCvPrims₀ 0 0).enc (fdhCvG₁ fdhCvPrims₀ 0 0)).init = [] ∧
      ((fdhCoding fdhCvPrims₀ 0 0).enc (fdhCvG₁ fdhCvPrims₀ 0 0)).sites.length = 1 := by
  decide +kernel

/-- The table of the signature of the HPKE Base trace. -/
def hpkeTab : SigTab where
  nTy := 22
  nFn := 54
  nEv := 0
  nTbl := 1
  nOrc := 4
  dom := ![
    [], [], [4, 6], [8], [], [8, 9, 5], [11, 12, 12], [], [13], [12, 12], [5, 5, 11, 12], [5], [5],
    [5], [], [13], [13], [13], [10], [10], [], [4, 5], [4, 5], [0, 5, 5], [1, 17], [4, 13],
    [5, 5, 11, 12], [19], [19], [18], [18], [], [5, 5], [5], [2], [2], [0, 0], [1, 1], [4, 4],
    [20, 20], [21, 21], [20], [4, 6], [2], [2], [1, 17], [], [8, 4], [9, 9], [], [], [5, 5, 11, 12],
    [11, 12], []]
  cod := ![
    0, 3, 7, 7, 9, 10, 13, 12, 14, 12, 7, 7, 15, 3, 15, 12, 12, 11, 12, 11, 14, 7, 16, 5, 18, 19,
    5, 13, 4, 4, 8, 7, 0, 5, 1, 6, 0, 0, 0, 0, 0, 21, 7, 6, 1, 18, 8, 18, 0, 9, 10, 5, 10, 0]
  boolTy := 0
  idxTy := 20
  tblTy _ := [1, 4, 5, 5, 5]

/-- The encoding of the type codes of the HPKE Base trace. -/
def hpkeEncTy : HpkeCvTy → Fin 22
  | .bool => 0
  | .pkey_t => 1
  | .keypairseed_t => 2
  | .Open_res_t => 3
  | .kemciph_t => 4
  | .bitstring => 5
  | .skey_t => 6
  | .bitstringbot => 7
  | .kemkey_t => 8
  | .mode_t => 9
  | .keys_t => 10
  | .key_t => 11
  | .nonce_t => 12
  | .context_t => 13
  | .SetupR_res_t => 14
  | .Context_Open_res_t => 15
  | .Seal_res_t => 16
  | .encapseed => 17
  | .Encap_res_t => 18
  | .SetupS_res_t => 19
  | .idx => 20
  | .encoded_Nc_t => 21

/-- The encoding of the function symbols of the HPKE Base trace. -/
def hpkeEncFn : HpkeCvFn → Fin 54
  | .ctrue => 0
  | .Open_None => 1
  | .Decap => 2
  | .Decap_Some => 3
  | .mode_base => 4
  | .KeySchedule_mode => 5
  | .Context => 6
  | .nonce_zero => 7
  | .SetupR_Some => 8
  | .xor => 9
  | .Open_inner => 10
  | .injbot => 11
  | .Context_Open_Some => 12
  | .Open_Some => 13
  | .Context_Open_None => 14
  | .x3_proj_Context => 15
  | .x2_proj_Context => 16
  | .x1_proj_Context => 17
  | .x2_proj_tuple_key_nonce => 18
  | .x1_proj_tuple_key_nonce => 19
  | .SetupR_None => 20
  | .ChallEnc => 21
  | .Seal_Some => 22
  | .if_bitstring => 23
  | .encap_r => 24
  | .SetupS_Some => 25
  | .Seal_inner => 26
  | .x2_proj_SetupS_Some => 27
  | .x1_proj_SetupS_Some => 28
  | .x2_proj_Encap_tuple => 29
  | .x1_proj_Encap_tuple => 30
  | .bottom => 31
  | .eq_bitstring => 32
  | .Length => 33
  | .pkgen => 34
  | .skgen => 35
  | .band => 36
  | .eq_pkey_t => 37
  | .eq_kemciph_t => 38
  | .eq_idx => 39
  | .eq_encoded_Nc_t => 40
  | .tuple_idx => 41
  | .decap2 => 42
  | .skgen2 => 43
  | .pkgen2 => 44
  | .encap_r2 => 45
  | .cst_kemkey_t => 46
  | .Encap_tuple => 47
  | .eq_mode_t => 48
  | .cst_mode_t => 49
  | .cst_keys_t => 50
  | .enc' => 51
  | .tuple_key_nonce => 52
  | .cfalse => 53

/-- The encoding of the oracle names of the HPKE Base trace. -/
def hpkeEncOrc : HpkeCvOrc → Fin 4
  | .Ostart => 0
  | .Osetup => 1
  | .Oadec => 2
  | .Ochall => 3

/-- The decoding of the type codes of the HPKE Base trace. -/
def hpkeDecTy : Fin 22 → HpkeCvTy :=
  ![.bool, .pkey_t, .keypairseed_t, .Open_res_t, .kemciph_t, .bitstring, .skey_t, .bitstringbot,
    .kemkey_t, .mode_t, .keys_t, .key_t, .nonce_t, .context_t, .SetupR_res_t, .Context_Open_res_t,
    .Seal_res_t, .encapseed, .Encap_res_t, .SetupS_res_t, .idx, .encoded_Nc_t]

/-- The decoding of the function symbols of the HPKE Base trace. -/
def hpkeDecFn : Fin 54 → HpkeCvFn :=
  ![.ctrue, .Open_None, .Decap, .Decap_Some, .mode_base, .KeySchedule_mode, .Context, .nonce_zero,
    .SetupR_Some, .xor, .Open_inner, .injbot, .Context_Open_Some, .Open_Some, .Context_Open_None,
    .x3_proj_Context, .x2_proj_Context, .x1_proj_Context, .x2_proj_tuple_key_nonce,
    .x1_proj_tuple_key_nonce, .SetupR_None, .ChallEnc, .Seal_Some, .if_bitstring, .encap_r,
    .SetupS_Some, .Seal_inner, .x2_proj_SetupS_Some, .x1_proj_SetupS_Some, .x2_proj_Encap_tuple,
    .x1_proj_Encap_tuple, .bottom, .eq_bitstring, .Length, .pkgen, .skgen, .band, .eq_pkey_t,
    .eq_kemciph_t, .eq_idx, .eq_encoded_Nc_t, .tuple_idx, .decap2, .skgen2, .pkgen2, .encap_r2,
    .cst_kemkey_t, .Encap_tuple, .eq_mode_t, .cst_mode_t, .cst_keys_t, .enc', .tuple_key_nonce, .cfalse]

/-- The decoding of the oracle names of the HPKE Base trace. -/
def hpkeDecOrc : Fin 4 → HpkeCvOrc :=
  ![.Ostart, .Osetup, .Oadec, .Ochall]

/-- The decoding of the type codes of the HPKE Base trace is injective. -/
theorem hpkeDecTy_injective : Function.Injective hpkeDecTy := by decide

/-- The decoding of the function symbols of the HPKE Base trace is injective. -/
theorem hpkeDecFn_injective : Function.Injective hpkeDecFn := by decide

/-- The argument types of the decoded HPKE symbols are the decoded argument types. -/
theorem hpkeDec_dom : ∀ f, hpkeCvDom (hpkeDecFn f) = (hpkeTab.dom f).map hpkeDecTy := by decide

/-- The result types of the decoded HPKE symbols are the decoded result types. -/
theorem hpkeDec_cod : ∀ f, hpkeCvCod (hpkeDecFn f) = hpkeDecTy (hpkeTab.cod f) := by decide

/-- The entry types of the HPKE table are the decoded entry types. -/
theorem hpkeDec_tblTy : ∀ t, hpkeCvTblTy .E = (hpkeTab.tblTy t).map hpkeDecTy := by decide

/-- Decoding inverts the encoding of the HPKE type codes. -/
theorem hpkeDecTy_enc : ∀ t, hpkeDecTy (hpkeEncTy t) = t := by intro t; cases t <;> rfl

/-- Decoding inverts the encoding of the HPKE function symbols. -/
theorem hpkeDecFn_enc : ∀ g, hpkeDecFn (hpkeEncFn g) = g := by intro g; cases g <;> rfl

/-- Decoding inverts the encoding of the HPKE oracle names. -/
theorem hpkeDecOrc_enc : ∀ o, hpkeDecOrc (hpkeEncOrc o) = o := by intro o; cases o <;> rfl

/-- The decoding of the table of the HPKE Base trace, at the primitives `P`. -/
noncomputable def hpkeDecMap (P : HpkeCvPrims) : CvSig.Map hpkeTab.sig (hpkeCvSig P) where
  ty := hpkeDecTy
  fn := hpkeDecFn
  ev e := e.elim0
  tbl _ := .E
  ty_inj := hpkeDecTy_injective
  fn_inj := hpkeDecFn_injective
  dom_fn := hpkeDec_dom
  cod_fn := hpkeDec_cod
  boolTy_eq := rfl
  idxTy_eq := rfl
  tblTy_tbl := hpkeDec_tblTy

/-- **The coding of the HPKE Base trace** at the primitives `P` and the parameters `N`,
`Qdperuser`, `Qcperuser`. -/
noncomputable def hpkeCoding (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    GameCoding (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser) where
  tab := hpkeTab
  map := hpkeDecMap P
  orc := hpkeDecOrc
  encTy := hpkeEncTy
  encFn := hpkeEncFn
  encEv e := nomatch e
  encTbl _ := ⟨0, Nat.one_pos⟩
  encOrc := hpkeEncOrc
  ty_enc := hpkeDecTy_enc
  fn_enc := hpkeDecFn_enc
  ev_enc e := nomatch e
  tbl_enc t := by cases t; rfl
  orc_enc := hpkeDecOrc_enc

/-- **The code of an HPKE game does not depend on the primitives**: the code of game 1 at the
primitives `P` is its code at the closed instance. -/
theorem t_hpke_enc_closed (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    (hpkeCoding P N Qdperuser Qcperuser).enc (hpkeCvG₁ P N Qdperuser Qcperuser) =
      (hpkeCoding hpkeCvPrims₀ 0 0 0).enc (hpkeCvG₁ hpkeCvPrims₀ 0 0 0) := rfl

/-- **Decoding inverts encoding** at game 9 of the HPKE Base trace. -/
theorem t_hpke_dec_enc (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    (hpkeCoding P N Qdperuser Qcperuser).dec
        ((hpkeCoding P N Qdperuser Qcperuser).enc (hpkeCvG₉ P N Qdperuser Qcperuser)) =
      hpkeCvG₉ P N Qdperuser Qcperuser :=
  (hpkeCoding P N Qdperuser Qcperuser).dec_enc _

end CatCrypt.GameLang.CodeTest
