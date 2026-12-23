/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Tactic.SqHist
public import CatCryptCore.Squirrel.Tactic.AutoArm
public import CatCryptCore.Squirrel.Examples.SignalAuthCore

/-!
# Tests of `sq_hist`

The history goals of the Signal proof closed by `sq_hist`: over an arbitrary protocol with cells
(the executed prefix, a dependency of an executed entry, the order of three entries, the constancy
of a cell with one writer), and at Signal's rewritten cut at the oracle (block 1 of a session
before an executed later block, `sig_dep_chain`; the record of block 1 after the block,
`sig_rec_stable`).

## Main results

* Examples only: the goal shapes `y.exec = true`, `∃ inp out, ⟨b, j, inp, true, out⟩ ∈ pre`,
  `z ∈ histBefore h x`, `P.storeOf ν h r = P.storeOf ν (z :: histBefore h z) r` and their Signal
  instances, by `sq_hist` and by `catcrypt_auto`.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open SignalFlow SignalRO

section Generic

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-- `executable`: the entries before an executed entry are executed. -/
example (P : SqProtoS N F A C) (ν : NameVal N) (pre : SqHist F A) (x y : Entry A (SqMsg F))
    (hR : P.Reach ν (x :: pre)) (hx : x.exec = true) (hy : y ∈ pre) : y.exec = true := by
  sq_hist

/-- `executable` at an entry of a history: the entries older than an executed entry. -/
example (P : SqProtoS N F A C) (ν : NameVal N) (h : SqHist F A) (y z : Entry A (SqMsg F))
    (hR : P.Reach ν h) (hz : z ∈ h) (hzx : z.exec = true) (hy : y ∈ histBefore h z) :
    y.exec = true := by
  sq_hist

/-- `depends`: an executed entry follows an executed entry of an instance it depends on. -/
example (P : SqProtoS N F A C) (ν : NameVal N) (pre : SqHist F A) (a b : A.Act) (i : A.Ix a)
    (j : A.Ix b) (inp out : SqMsg F) (hR : P.Reach ν (⟨a, i, inp, true, out⟩ :: pre))
    (hd : P.dep a i b j = true) :
    ∃ inp' out', (⟨b, j, inp', true, out'⟩ : Entry A (SqMsg F)) ∈ pre := by
  sq_hist

/-- `depends` along two dependencies. -/
example (P : SqProtoS N F A C) (ν : NameVal N) (pre : SqHist F A) (a b c : A.Act) (i : A.Ix a)
    (j : A.Ix b) (k : A.Ix c) (inp out : SqMsg F) (hR : P.Reach ν (⟨a, i, inp, true, out⟩ :: pre))
    (hab : P.dep a i b j = true) (hbc : P.dep b j c k = true) :
    ∃ inp' out', (⟨c, k, inp', true, out'⟩ : Entry A (SqMsg F)) ∈ pre := by
  sq_hist [SqProtoS.DependsOn.trans (SqProtoS.DependsOn.of_dep hab) (SqProtoS.DependsOn.of_dep hbc)]

/-- `auto` on an order constraint: the order of the entries is transitive. -/
example {M : Type} (h : Hist A M) (hnd : h.Nodup) (x y z : Entry A M)
    (h₁ : y ∈ histBefore h x) (h₂ : z ∈ histBefore h y) : z ∈ histBefore h x := by
  sq_hist

/-- `const`: a cell that only the instance of `z` writes keeps its value after `z`. -/
example (P : SqProtoS N F A C) (ν : NameVal N) (h : SqHist F A) (z : Entry A (SqMsg F))
    (r : CRef C) (hR : P.Reach ν h) (hz : z ∈ h)
    (honly : ∀ a i, (⟨a, i⟩ : (a : A.Act) × A.Ix a) ≠ z.key → P.upd a i r = none) :
    P.storeOf ν h r = P.storeOf ν (z :: histBefore h z) r := by
  sq_hist [honly]

/-- The `catcrypt_auto` arm on an `executable` goal. -/
example (P : SqProtoS N F A C) (ν : NameVal N) (pre : SqHist F A) (x y : Entry A (SqMsg F))
    (hR : P.Reach ν (x :: pre)) (hx : x.exec = true) (hy : y ∈ pre) : y.exec = true := by
  catcrypt_auto

end Generic

section Signal

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)

/-- The goal of `sig_dep_chain`: block 1 of a session precedes its executed block `k ≥ 2`. -/
example (cap : ℕ) (ν : NameVal (roNames n m V K q)) (r : SRole) (x : Fin n × Fin m) (k : ℕ)
    (h2 : 2 ≤ k) (hk : k < sLen r)
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (inp out : SqMsg (roFun n m V K q D I H))
    (hR : (signalReplRO n m V K q D I H SPay.fresh cap).Reach ν
      (⟨(Sum.inl ⟨r, ⟨k, hk⟩⟩ : ((sActs n m).withRO q).Act), x, inp, true, out⟩ :: pre)) :
    ∃ inp' out', (⟨(Sum.inl ⟨r, ⟨1, by omega⟩⟩ : ((sActs n m).withRO q).Act), x, inp', true,
      out'⟩ : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) ∈ pre := by
  sq_hist [sig_dep_succ n m V K q D I H SPay.fresh cap]

/-- The goal of `sig_rec_stable`: the record of block 1 keeps the value it holds after the
block. -/
example (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (hR : (signalReplRO n m V K q D I H SPay.fresh cap).Reach ν h) (r : SRole) (hb : 1 < sLen r)
    (x : Fin n × Fin m) (inp₁ out₁ : SqMsg (roFun n m V K q D I H))
    (h₁ : (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ :
      Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) ∈ h) :
    sigCV n m V K q D I H SPay.fresh cap ν h (CellSig.embRef (sigRec1 n m V D SPay.fresh r x)) =
      sigCV n m V K q D I H SPay.fresh cap ν (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ ::
        histBefore h ⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩)
        (CellSig.embRef (sigRec1 n m V D SPay.fresh r x)) := by
  sq_hist [sig_ro_upd_rec_ne n m V K q D I H SPay.fresh cap ⟨r, ⟨1, hb⟩⟩ x]

end Signal

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth
