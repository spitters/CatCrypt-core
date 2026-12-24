/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Choreo

/-!
# Parties of a concurrent choreography

Definitions on the parties of a choreography `CStmt` (real and idealized hosts) shared by the
concurrent semantics, the synchronization judgment and the endpoint projection: the labelled
messages exchanged between parties, the attack on the parties induced by an attack on the
hosts, the idealized hosts a choreography names, and the parties that receive the selection
of a conditional.

## Main definitions

* `DMsg`: a message between parties, a label over the parties with a value or a selection bit.
* `Attack.toParties PL A ks`: the attack on the parties induced by the attack `A` on the hosts,
  for the idealized hosts `ks`.
* `Party.ideal?`, `CStmt.idealKs`: the idealized host of a party, and the idealized hosts a
  choreography names.
* `selTargets p s₁ s₂`: the parties that receive the selection of a conditional decided at `p`.

## Main results

* `mem_selTargets`: the selection targets are the parties of the branches other than `p`.
* `nodup_selTargets`: the selection targets have no repetition.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

/-- Messages of the projected distributed system: a label and a projected message. -/
abbrev DMsg (LL : LocalLang) (H K : Type) : Type := Label (Party H K) × (LL.Val ⊕ Bool)

variable {LL : LocalLang} {H K C : Type}

section Parties

variable [DecidableEq H] [DecidableEq K]

/-- The attack on the parties induced by the attack `A` on the hosts, for the idealized hosts
`ks`: a host party is corrupt or malicious when its host is; an idealized host of `ks` is
corrupt when its label is public under `A` and malicious when its label is untrusted and
public under `A`. -/
def Attack.toParties (PL : PartyLabeling H K) (A : Attack H) (ks : Finset K) :
    Attack (Party H K) where
  corrupt := A.corrupt.image Party.host ∪
    (ks.filter fun k => Label.isPublicB A (PL.idealLabel k)).image Party.ideal
  malicious := A.malicious.image Party.host ∪
    (ks.filter fun k => Label.isUntrustedB A (PL.idealLabel k) &&
      Label.isPublicB A (PL.idealLabel k)).image Party.ideal
  malicious_sub := by
    refine Finset.union_subset_union (Finset.image_subset_image A.malicious_sub)
      (Finset.image_subset_image ?_)
    intro k
    simp +contextual

/-- The idealized host of a party, if it is one. -/
def Party.ideal? : Party H K → Option K
  | .host _ => none
  | .ideal k => some k

/-- The idealized hosts that the choreography `s` names. -/
def CStmt.idealKs (s : CStmt LL H K C) : Finset K :=
  (s.parties.filterMap Party.ideal?).toFinset

/-- The parties that receive the selection of a conditional decided at `p` with branches
`s₁` and `s₂`: the parties the branches name, other than `p`, without repetition. -/
def selTargets (p : Party H K) (s₁ s₂ : CStmt LL H K C) : List (Party H K) :=
  ((s₁.parties ++ s₂.parties).filter (· ≠ p)).dedup

/-- A party receives the selection of a conditional decided at `p` exactly when it occurs in one
of the branches and differs from `p`. -/
theorem mem_selTargets (p r : Party H K) (s₁ s₂ : CStmt LL H K C) :
    r ∈ selTargets p s₁ s₂ ↔ (r ∈ s₁.parties ∨ r ∈ s₂.parties) ∧ r ≠ p := by
  simp [selTargets, List.mem_dedup, List.mem_filter, or_and_right]

/-- The list of selection targets has no repetition. -/
theorem nodup_selTargets (p : Party H K) (s₁ s₂ : CStmt LL H K C) :
    (selTargets p s₁ s₂).Nodup :=
  List.nodup_dedup _

end Parties

end CatCrypt.SecureSynthesis
