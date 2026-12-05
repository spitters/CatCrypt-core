/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.ReplaceTyped
public import CatCryptCore.GameLang.Pass.Event

/-!
# `insertEvent` keeps packages well typed

`insertEvent e c s p q` replaces, in every declaration whose body is the body at the path `p`, the
subbody `k` at the path `q` by `if c then event_abort e else k`; with a Boolean test the result is
well typed when the package is.

## Main results

* `Body.wellTyped_modAt` — modifying a subbody by a map that keeps bodies well typed.
* `insertEvent_wellTyped` — well-typed in, well-typed out, for a Boolean test.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} {T : TyEnv S}

/-- Modifying the subbody at a path by a map that keeps bodies well typed keeps a body well
typed. -/
theorem Body.wellTyped_modAt (b₀ : Body S Imp) (q : Path) (f : Body S Imp → Body S Imp)
    (hf : ∀ k : Body S Imp, k.WellTyped T → (f k).WellTyped T) (b : Body S Imp)
    (hb : b.WellTyped T) : (b₀.modAt q f b).WellTyped T := by
  unfold Body.modAt
  split_ifs with h
  · subst h
    split
    · rename_i k hk
      exact Body.wellTyped_replace q _ hb _ (hf k (Body.wellTyped_at? q _ hb k hk))
    · exact hb
  · exact hb

/-- **`insertEvent` keeps packages well typed**, for a Boolean test. -/
theorem insertEvent_wellTyped {e : S.EvName} {c : Exp S} {s : Option Site} {p q : Path}
    {P P' : Pkg S Imp I} (h : insertEvent e c s p q P = some P') (hw : P.WellTyped T)
    (hc : Exp.HasTy T c S.boolTy) : P'.WellTyped T := by
  unfold insertEvent at h
  split at h
  · cases h
  · rename_i b₀ _
    split_ifs at h
    cases h
    exact Pkg.wellTyped_mapBody (b₀.modAt q (insEv e c))
      (Body.wellTyped_modAt b₀ q (insEv e c) fun k hk => ⟨hc, trivial, hk⟩) hw

end CatCrypt.GameLang
