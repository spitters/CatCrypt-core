/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCTransparentIndist
public import CatCryptCore.GameLang.Hop
public import CatCryptCore.Tactics.AutoDispatchCore

/-!
# The tactics `gamelang_hop`, `gamelang_hops` and the `catcrypt_auto` arm

`gamelang_hop` closes a goal `Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0`
between two concrete games of the game language by one exact pass, found by a search that the
kernel evaluates (`hopFree_sound`, `hopSized_sound`), and a goal
`Realizes (G.game ρ enc).sys (G.gameE ρ enc X).sys fun _ _ => 0` by `erase_sound`. The
argument bounds `enc.ArgsSized G` and `enc.ArgsSized G'` of the sized passes and of the erasure
are taken from the local context. Each candidate lemma is applied under `with_reducible`, so
that a goal of another form fails at once instead of unfolding the denotations of the games.

## Main definitions

* `gamelang_hop` — the tactic.
* `gamelang_hops [s₁, …]`, `gamelang_hops [s₁ ⇒ G₁, …, sₖ]` — a script of passes, composed by
  `Seq.sound` (steps without hypothesis and of bound `0`) or, with named intermediate games, by
  `Realizes.trans` over `Step.sound_to`.
* The `catcrypt_auto` shape `gamelang realizes` of the direct stage (`Realizes` mentioning
  `Pkg.game` or `Pkg.gameE`), with the arm `gamelang_hop`.
-/

public section

/-- **One exact hop of the game language.** Closes
`Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0` when one of the candidate steps
`lazify`, `moveUp`, `moveDown [x]`, `swap p` maps `G` to `G'`, or, with `enc.ArgsSized G` and
`enc.ArgsSized G'` in the context and `G.wfB = true`, one of `removeAssign`, `moveDownE [x]`,
`dropDead [x]`, `exactHop G'`; and closes
`Realizes (G.game ρ enc).sys (G.gameE ρ enc X).sys fun _ _ => 0` by `erase_sound`. -/
macro "gamelang_hop" : tactic => `(tactic| first
  | (with_reducible refine CatCrypt.GameLang.hopFree_sound _ _ _ _ ?_); decide +kernel
  | (with_reducible refine CatCrypt.GameLang.hopSized_sound _ _ _ _ ?_ ?_ ?_ ?_) <;>
      first | assumption | decide +kernel
  | (with_reducible
        refine CatCrypt.GameLang.erase_sound _ _ _
          (CatCrypt.GameLang.Pkg.wfB_sound _ ?_) ?_ ?_ ?_) <;>
      first | assumption | decide +kernel)

catcrypt_auto_shape "gamelang realizes" direct priority 95 :=
  all [any [app CatCrypt.Crypto.UCTransparent.Realizes, app CatCrypt.Crypto.UCTransparent.Indist],
    mentions [CatCrypt.GameLang.Pkg.game, CatCrypt.GameLang.Pkg.gameE]]
catcrypt_auto_arm "gamelang realizes" order 10 budget_div 1 := "gamelang_hop"

/-- An item of a `gamelang_hops` script: a step of the game language, with the game it returns
after `⇒`. -/
syntax gamelangHopItem := term:41 (" ⇒ " term:41)?

/-- The `Realizes.trans` chain of `Step.sound_to` over the items of a `gamelang_hops` script. -/
syntax "gamelang_hop_chain% " "[" gamelangHopItem,+ "]" : term

macro_rules
  | `(gamelang_hop_chain% [$s:term]) =>
    `(CatCrypt.GameLang.Step.sound_to _ _ $s ?_ ?_ ?_)
  | `(gamelang_hop_chain% [$s:term ⇒ $g:term]) =>
    `(CatCrypt.GameLang.Step.sound_to _ _ $s (G' := $g) ?_ ?_ ?_)
  | `(gamelang_hop_chain% [$s:term ⇒ $g:term, $rest,*]) =>
    `(CatCrypt.Crypto.UCTransparent.Realizes.trans
      (CatCrypt.GameLang.Step.sound_to _ _ $s (G' := $g) ?_ ?_ ?_)
      (gamelang_hop_chain% [$rest,*]))

/-- **A script of passes of the game language.** `gamelang_hops [s₁, …, sₖ]` closes
`Realizes (G.game ρ enc).sys (G'.game ρ enc).sys ε` when the steps without hypothesis and of bound
`0` run from `G` to `G'` (`Seq.sound`, `Seq.hyp_of_free`, `Seq.bound_eq_zero`) and `0 ≤ ε`.
`gamelang_hops [s₁ ⇒ G₁, …, sₖ]` names the game each step returns; its links are joined by
`Realizes.trans` (`Step.sound_to`), the hypotheses of the steps are taken from the local context
(the facts over array reads of a `removeAssign` step from a game without them,
`Pkg.denArrKept_of_arrNil`),
and the sum of the bounds is compared with `ε` by `simp`. Each run of a step is decided by
`decide +kernel`. -/
syntax (name := gamelangHops) "gamelang_hops " "[" gamelangHopItem,+ "]" : tactic

macro_rules
  | `(tactic| gamelang_hops [$items,*]) => do
    let its := items.getElems
    if its.all (fun it => it.raw[1].getNumArgs == 0) then
      let ss : Array Lean.Term := its.map fun it => ⟨it.raw[0]⟩
      `(tactic| ((with_reducible
          refine CatCrypt.Crypto.UCTransparent.Realizes.mono
            (CatCrypt.GameLang.Seq.sound _ _ [$ss,*] (CatCrypt.GameLang.Pkg.wfB_sound _ ?_)
              (CatCrypt.GameLang.Seq.hyp_of_free _ _ ?_ _) ?_) ?_) <;>
        first
          | decide +kernel
          | exact fun _ _ => (congrFun (congrFun (CatCrypt.GameLang.Seq.bound_eq_zero _ _
              (by decide +kernel) _) _) _).trans_le zero_le))
    else
    `(tactic| ((with_reducible
        refine CatCrypt.Crypto.UCTransparent.Realizes.mono (gamelang_hop_chain% [$items,*]) ?_) <;>
      first
        | decide +kernel
        | trivial
        | assumption
        | exact And.intro ‹_› ‹_›
        | exact And.intro ‹_› (CatCrypt.GameLang.Pkg.denArrKept_of_arrNil _ _
            (CatCrypt.GameLang.Pkg.wfB_sound _ (by decide +kernel)) ‹_› (by decide +kernel))
        | (intro _ _; simp [CatCrypt.GameLang.Step.boundTo, CatCrypt.GameLang.Step.bound])))

end
