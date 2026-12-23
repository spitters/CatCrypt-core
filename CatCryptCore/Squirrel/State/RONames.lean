/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.RO

/-!
# Random-oracle values as names

In the protocol `SqProtoS.withRO` a site of the random oracle evaluates to a lookup in the table
cell. The protocol `SqProtoS.roNamed` replaces chosen sites by the finite search over a list of
candidates: the site `s` of the instance `x` reads
`ite (key = key c₁) (ans c₁) (ite (key = key c₂) (ans c₂) … (ans x s))`, where `key c` is a term
over the state of the site and `ans c` the answer name of the site of `c`. This is the form of
the hash rule of Squirrel: after it each branch is a name, so that the rules of keyed primitives
(`intctxt_ad_ruleS`) apply to it, and `STm.eval_hash_ite` moves a keyed hash into the branches.

The table updates of the two protocols are the same terms over the respective keys. The local
formula `SqProtoS.candFml` states that at every site of an executed instance the lookup in the
table and the candidate search have the same value; `ro_names_ruleS` turns it into an
equivalence of the two protocols with its error. `STm.eval_candVal` evaluates the search as the
answer of the first candidate whose key is the key of the site.

## Main results

* `ROCand`, `STm.candVal`, `STm.siteTmpl` — candidates and the value of a site in `roNamed`.
* `STm.roizeV` — the sites of a term threaded through a table term, with given site values.
* `STm.RoSiteOK`, `SqProtoS.RoInstOK`, `SqProtoS.candFml` — the agreement of the lookups with the
  site values.
* `SqProtoS.roNamed` — the protocol with the sites replaced by candidate searches.
* `ro_names_ruleS` — the random oracle at the candidate searches.
* `STm.eval_candVal`, `STm.eval_hash_ite` — evaluation of the search; a hash over an `ite`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform

variable {N : NameSig} {F : FunSig N}

/-- A candidate for the value of a site: the instance `inst` whose site `site` may have inserted
the key, and the term `key` over the state of the site that equals that key. -/
structure ROCand (N : NameSig) (F : FunSig N) (A : ActSig) (q : ℕ) (V : Type) where
  /-- The key of the candidate, a term over the state of the site. -/
  key : STm N F V
  /-- The instance of the candidate. -/
  inst : ((a : A.Act) × A.Ix a) ⊕ Fin q
  /-- The site of the candidate in its instance. -/
  site : ℕ

namespace STm

variable {A : ActSig} {q : ℕ} {V W : Type}

/-! ## Congruence of the table terms -/

/-- Substitution into a lookup. -/
theorem tblFound_bind (σ : V → STm N F W) :
    ∀ (n : ℕ) (c k : STm N F V), (tblFound n c k).bind σ = tblFound n (c.bind σ) (k.bind σ)
  | 0, _, _ => rfl
  | n + 1, c, k => by simp [tblFound, bind, tblFound_bind σ n]

/-- Substitution into the value of a lookup. -/
theorem tblVal_bind (σ : V → STm N F W) :
    ∀ (n : ℕ) (c k : STm N F V), (tblVal n c k).bind σ = tblVal n (c.bind σ) (k.bind σ)
  | 0, _, _ => rfl
  | n + 1, c, k => by simp [tblVal, bind, tblVal_bind σ n]

/-- The substitution of `c`, `k` and `v` for the variables `some true`, `some false` and
`none`. -/
def sub3 (c k v : STm N F V) : Option Bool → STm N F V
  | some true => c
  | some false => k
  | none => v

/-- The upsert as a substitution instance. -/
theorem tblUpsert_eq_bind (n : ℕ) (c k v : STm N F V) :
    tblUpsert n c k v =
      (tblUpsert n (.var (some true)) (.var (some false)) (.var none)).bind (sub3 c k v) := by
  simp [tblUpsert, tblIns, bind, tblFound_bind, sub3]

/-- The value of an upsert depends on the values of its table, key and value. -/
theorem eval_tblUpsert_congr (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) (n : ℕ)
    (c k v c' k' v' : STm N F V) (hc : c.eval ν inp ρ = c'.eval ν inp ρ)
    (hk : k.eval ν inp ρ = k'.eval ν inp ρ) (hv : v.eval ν inp ρ = v'.eval ν inp ρ) :
    (tblUpsert n c k v).eval ν inp ρ = (tblUpsert n c' k' v').eval ν inp ρ := by
  rw [tblUpsert_eq_bind n c k v, tblUpsert_eq_bind n c' k' v', eval_bind, eval_bind]
  congr 1
  funext x
  rcases x with _ | _ | _ <;> simp [sub3, hc, hk, hv]

/-! ## Candidates and site values -/

/-- The substitution of the table `T` for the variable `inr true`, of the key `K` for `inr false`
and of the variables of `V` for themselves. -/
def tmplSub (T K : STm N F V) : V ⊕ Bool → STm N F V :=
  Sum.elim .var fun b => if b then T else K

/-- **The candidate search.** Over the variables `inl` of the state, the key `inr false` of the
site: the answer of the first candidate whose key is the key of the site, `dflt` if none. -/
def candVal (d : ROSpot N F A q) (cs : List (ROCand N F A q V)) (dflt : STm N F (V ⊕ Bool)) :
    STm N F (V ⊕ Bool) :=
  cs.foldr (fun c acc =>
    .ite (.eq (.var (.inr false)) (c.key.bind fun v => .var (.inl v)))
      (d.siteAns c.inst c.site) acc) dflt

/-- The value of the site `j` of the instance `x`: the lookup of the key `inr false` in the
table `inr true` when `L j` is `none`, the candidate search over `L j` with the answer of the
site as default otherwise. -/
def siteTmpl (d : ROSpot N F A q) (x : ((a : A.Act) × A.Ix a) ⊕ Fin q)
    (L : ℕ → Option (List (ROCand N F A q V))) (j : ℕ) : STm N F (V ⊕ Bool) :=
  match L j with
  | none => tblVal (d.cap + 1) (.var (.inr true)) (.var (.inr false))
  | some cs => candVal d cs (d.siteAns x j)

open Classical in
/-- **Evaluation of the candidate search**: the answer of the first candidate whose key
evaluates to the value of the key of the site, or the default. -/
theorem eval_candVal (d : ROSpot N F A q) (cs : List (ROCand N F A q V))
    (dflt : STm N F (V ⊕ Bool)) (ν : NameVal N) (inp : SqMsg F) (ρ : V ⊕ Bool → SqMsg F) :
    (candVal d cs dflt).eval ν inp ρ =
      match cs.find? (fun c => decide (ρ (.inr false) = c.key.eval ν inp (ρ ∘ .inl))) with
      | some c => (d.siteAns c.inst c.site).eval ν inp ρ
      | none => dflt.eval ν inp ρ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hk : (STm.eq (.var (.inr false)) (c.key.bind fun v => .var (.inl v)) :
        STm N F (V ⊕ Bool)).eval ν inp ρ =
          .bool (decide (ρ (.inr false) = c.key.eval ν inp (ρ ∘ .inl))) := by
      simp only [eval, eval_bind]
      rfl
    simp only [candVal, List.foldr_cons] at ih ⊢
    rw [eval.eq_9, hk, List.find?_cons]
    by_cases hd : ρ (.inr false) = c.key.eval ν inp (ρ ∘ .inl)
    · simp [hd, Msg.isTrue]
    · simp [hd, Msg.isTrue, ih]

/-! ## Threading with given site values -/

/-- The sites of a term threaded through a table term as in `roize`, the value of the site
numbered `j` being the template `val j` with the upserted table and the key substituted. -/
def roizeV (d : ROSpot N F A q) (site : ℕ → STm N F V) (val : ℕ → STm N F (V ⊕ Bool)) :
    STm N F V → ℕ × STm N F V → STm N F V × (ℕ × STm N F V)
  | .name s i, st => (.name s i, st)
  | .cst c, st => (.cst c, st)
  | .bool b, st => (.bool b, st)
  | .fn f t, st => let r := roizeV d site val t st; (.fn f r.1, r.2)
  | .hash h t k, st =>
    let r₁ := roizeV d site val t st
    let r₂ := roizeV d site val k r₁.2
    if d.isRO h then
      ((val r₂.2.1).bind (tmplSub (tblUpsert d.cap r₂.2.2 (roKey d h r₁.1 r₂.1) (site r₂.2.1))
          (roKey d h r₁.1 r₂.1)),
        (r₂.2.1 + 1, tblUpsert d.cap r₂.2.2 (roKey d h r₁.1 r₂.1) (site r₂.2.1)))
    else (.hash h r₁.1 r₂.1, r₂.2)
  | .pair t u, st =>
    let r₁ := roizeV d site val t st
    let r₂ := roizeV d site val u r₁.2
    (.pair r₁.1 r₂.1, r₂.2)
  | .fst t, st => let r := roizeV d site val t st; (.fst r.1, r.2)
  | .snd t, st => let r := roizeV d site val t st; (.snd r.1, r.2)
  | .ite c t e, st =>
    let r₁ := roizeV d site val c st
    let r₂ := roizeV d site val t r₁.2
    let r₃ := roizeV d site val e r₂.2
    (.ite r₁.1 r₂.1 r₃.1, r₃.2)
  | .eq t u, st =>
    let r₁ := roizeV d site val t st
    let r₂ := roizeV d site val u r₁.2
    (.eq r₁.1 r₂.1, r₂.2)
  | .input, st => (.input, st)
  | .var x, st => (.var x, st)

/-- **Agreement of the sites.** Along the thread of `roize` from `st`, at every site of an
oracle symbol, the lookup in the upserted table has the value of the template `val j` at that
table and key. -/
def RoSiteOK (d : ROSpot N F A q) (site : ℕ → STm N F V) (val : ℕ → STm N F (V ⊕ Bool))
    (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    STm N F V → ℕ × STm N F V → Prop
  | .fn _ t, st => RoSiteOK d site val ν inp ρ t st
  | .hash h t k, st =>
    RoSiteOK d site val ν inp ρ t st ∧ RoSiteOK d site val ν inp ρ k (t.roize d site st).2 ∧
      (d.isRO h = true →
        (tblVal (d.cap + 1)
            (tblUpsert d.cap (k.roize d site (t.roize d site st).2).2.2
              (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1)
              (site (k.roize d site (t.roize d site st).2).2.1))
            (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1)).eval
            ν inp ρ =
          ((val (k.roize d site (t.roize d site st).2).2.1).bind
            (tmplSub (tblUpsert d.cap (k.roize d site (t.roize d site st).2).2.2
              (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1)
              (site (k.roize d site (t.roize d site st).2).2.1))
            (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1))).eval
            ν inp ρ)
  | .pair t u, st =>
    RoSiteOK d site val ν inp ρ t st ∧ RoSiteOK d site val ν inp ρ u (t.roize d site st).2
  | .fst t, st => RoSiteOK d site val ν inp ρ t st
  | .snd t, st => RoSiteOK d site val ν inp ρ t st
  | .ite c t e, st =>
    RoSiteOK d site val ν inp ρ c st ∧ RoSiteOK d site val ν inp ρ t (c.roize d site st).2 ∧
      RoSiteOK d site val ν inp ρ e (t.roize d site (c.roize d site st).2).2
  | .eq t u, st =>
    RoSiteOK d site val ν inp ρ t st ∧ RoSiteOK d site val ν inp ρ u (t.roize d site st).2
  | _, _ => True

/-- Unfolding lemma of `roizeV` at an oracle site. -/
theorem roizeV_hash_ro (d : ROSpot N F A q) (site : ℕ → STm N F V)
    (val : ℕ → STm N F (V ⊕ Bool)) (h : F.Hs) (t k : STm N F V) (st : ℕ × STm N F V)
    (hro : d.isRO h = true) :
    (STm.hash h t k).roizeV d site val st =
      ((val (k.roizeV d site val (t.roizeV d site val st).2).2.1).bind
          (tmplSub (tblUpsert d.cap (k.roizeV d site val (t.roizeV d site val st).2).2.2
            (roKey d h (t.roizeV d site val st).1
              (k.roizeV d site val (t.roizeV d site val st).2).1)
            (site (k.roizeV d site val (t.roizeV d site val st).2).2.1))
          (roKey d h (t.roizeV d site val st).1
            (k.roizeV d site val (t.roizeV d site val st).2).1)),
        ((k.roizeV d site val (t.roizeV d site val st).2).2.1 + 1,
          tblUpsert d.cap (k.roizeV d site val (t.roizeV d site val st).2).2.2
            (roKey d h (t.roizeV d site val st).1
              (k.roizeV d site val (t.roizeV d site val st).2).1)
            (site (k.roizeV d site val (t.roizeV d site val st).2).2.1))) := by
  simp [roizeV, hro]

/-- **`roize` and `roizeV` agree** from two states with the same site number and tables of the
same value, when the sites agree along the thread of `roize`: the results, the site numbers and
the values of the final tables are equal. -/
theorem eval_roize_roizeV (d : ROSpot N F A q) (site : ℕ → STm N F V)
    (val : ℕ → STm N F (V ⊕ Bool)) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F)
    (t : STm N F V) :
    ∀ st stV : ℕ × STm N F V, st.1 = stV.1 → st.2.eval ν inp ρ = stV.2.eval ν inp ρ →
      RoSiteOK d site val ν inp ρ t st →
      (t.roize d site st).1.eval ν inp ρ = (t.roizeV d site val stV).1.eval ν inp ρ ∧
        (t.roize d site st).2.1 = (t.roizeV d site val stV).2.1 ∧
        (t.roize d site st).2.2.eval ν inp ρ = (t.roizeV d site val stV).2.2.eval ν inp ρ := by
  induction t with
  | hash h t k iht ihk =>
    intro st stV h1 h2 hok
    obtain ⟨hokt, hokk, hsite⟩ := hok
    obtain ⟨e1, c1, t1⟩ := iht st stV h1 h2 hokt
    obtain ⟨e2, c2, t2⟩ := ihk _ _ c1 t1 hokk
    by_cases hro : d.isRO h = true
    · rw [roize_hash_ro d site h t k st hro, roizeV_hash_ro d site val h t k stV hro]
      have hK : (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1).eval
          ν inp ρ = (roKey d h (t.roizeV d site val stV).1
            (k.roizeV d site val (t.roizeV d site val stV).2).1).eval ν inp ρ := by
        simp only [roKey, eval, e1, e2]
      have hT := eval_tblUpsert_congr ν inp ρ d.cap _ _
        (site (k.roize d site (t.roize d site st).2).2.1) _ _
        (site (k.roizeV d site val (t.roizeV d site val stV).2).2.1) t2 hK (by rw [c2])
      refine ⟨?_, by simp only [c2], hT⟩
      dsimp only
      rw [hsite hro, eval_bind, eval_bind]
      refine congrArg₂ (fun ρ' u => eval ν inp ρ' u) ?_ (by rw [c2])
      funext x
      rcases x with x | _ | _
      · rfl
      · simpa [tmplSub] using hK
      · simpa [tmplSub] using hT
    · simp only [roize, roizeV, hro, Bool.false_eq_true, ite_false, eval]
      exact ⟨by rw [e1, e2], c2, t2⟩
  | fn f t ih =>
    intro st stV h1 h2 hok
    obtain ⟨e1, c1, t1⟩ := ih st stV h1 h2 hok
    simp only [roize, roizeV, eval]
    exact ⟨by rw [e1], c1, t1⟩
  | pair t u iht ihu =>
    intro st stV h1 h2 hok
    obtain ⟨e1, c1, t1⟩ := iht st stV h1 h2 hok.1
    obtain ⟨e2, c2, t2⟩ := ihu _ _ c1 t1 hok.2
    simp only [roize, roizeV, eval]
    exact ⟨by rw [e1, e2], c2, t2⟩
  | fst t ih =>
    intro st stV h1 h2 hok
    obtain ⟨e1, c1, t1⟩ := ih st stV h1 h2 hok
    simp only [roize, roizeV, eval]
    exact ⟨by rw [e1], c1, t1⟩
  | snd t ih =>
    intro st stV h1 h2 hok
    obtain ⟨e1, c1, t1⟩ := ih st stV h1 h2 hok
    simp only [roize, roizeV, eval]
    exact ⟨by rw [e1], c1, t1⟩
  | ite c t e ihc iht ihe =>
    intro st stV h1 h2 hok
    obtain ⟨e1, c1, t1⟩ := ihc st stV h1 h2 hok.1
    obtain ⟨e2, c2, t2⟩ := iht _ _ c1 t1 hok.2.1
    obtain ⟨e3, c3, t3⟩ := ihe _ _ c2 t2 hok.2.2
    simp only [roize, roizeV, eval]
    exact ⟨by rw [e1, e2, e3], c3, t3⟩
  | eq t u iht ihu =>
    intro st stV h1 h2 hok
    obtain ⟨e1, c1, t1⟩ := iht st stV h1 h2 hok.1
    obtain ⟨e2, c2, t2⟩ := ihu _ _ c1 t1 hok.2
    simp only [roize, roizeV, eval]
    exact ⟨by rw [e1, e2], c2, t2⟩
  | name s i => exact fun st stV h1 h2 _ => ⟨rfl, h1, h2⟩
  | cst c => exact fun st stV h1 h2 _ => ⟨rfl, h1, h2⟩
  | bool b => exact fun st stV h1 h2 _ => ⟨rfl, h1, h2⟩
  | input => exact fun st stV h1 h2 _ => ⟨rfl, h1, h2⟩
  | var x => exact fun st stV h1 h2 _ => ⟨rfl, h1, h2⟩

/-- **A keyed hash over a conditional**: `h(m, ite c k₁ k₂)` has the value of
`ite c h(m, k₁) h(m, k₂)`. -/
theorem eval_hash_ite (h : F.Hs) (m c k₁ k₂ : STm N F V) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) :
    (STm.hash h m (.ite c k₁ k₂)).eval ν inp ρ =
      (STm.ite c (.hash h m k₁) (.hash h m k₂)).eval ν inp ρ := by
  simp only [eval]
  split <;> rfl

end STm

/-- The candidates of the sites of the protocol instances: `cand a i j` is `none` at a site `j`
of `(a, i)` that keeps its lookup, and the list of its candidates otherwise. -/
abbrev ROCandMap (N : NameSig) (F : FunSig N) (A : ActSig) (C : CellSig) (q : ℕ) : Type :=
  (a : A.Act) → A.Ix a → ℕ → Option (List (ROCand N F A q (CRef C.withTbl)))

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {q : ℕ}

/-- The site values of the instance `(a, i)`. -/
def candTmpl (d : ROSpot N F A q) (cand : ROCandMap N F A C q) (a : A.Act) (i : A.Ix a) :
    ℕ → STm N F (CRef C.withTbl ⊕ Bool) :=
  STm.siteTmpl d (.inl ⟨a, i⟩) (cand a i)

/-- The updates of the cells of the list `L` at the instance `(a, i)` as in `roUpds`, with the
site values of `cand`. -/
def roUpdsV (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (a : A.Act) (i : A.Ix a) :
    List (CRef C) → ℕ × STm N F (CRef C.withTbl) →
      (CRef C → Option (STm N F (CRef C.withTbl))) × (ℕ × STm N F (CRef C.withTbl)) :=
  P.roUpdsOf (STm.roizeV d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i)) a i

/-- Unfolding lemma of `roUpdsV` at the empty list. -/
theorem roUpdsV_nil (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (a : A.Act) (i : A.Ix a) (st : ℕ × STm N F (CRef C.withTbl)) :
    P.roUpdsV d cand a i [] st = (fun _ => none, st) := rfl

/-- Unfolding lemma of `roUpdsV` at a cons. -/
theorem roUpdsV_cons (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (a : A.Act) (i : A.Ix a) (r : CRef C) (rs : List (CRef C))
    (st : ℕ × STm N F (CRef C.withTbl)) :
    P.roUpdsV d cand a i (r :: rs) st =
      match P.upd a i r with
      | none => P.roUpdsV d cand a i rs st
      | some u =>
        let r₁ := (liftC u).roizeV d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i) st
        let r₂ := P.roUpdsV d cand a i rs r₁.2
        (fun r' => if r' = r then some r₁.1 else r₂.1 r', r₂.2) := rfl

/-- The condition, the output and the updates of `(a, i)` as in `roThread`, with the site values
of `cand`. -/
noncomputable def roThreadV (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (cand : ROCandMap N F A C q) (a : A.Act) (i : A.Ix a) :
    (STm N F (CRef C.withTbl) × STm N F (CRef C.withTbl) ×
      (CRef C → Option (STm N F (CRef C.withTbl)))) × (ℕ × STm N F (CRef C.withTbl)) :=
  P.roThreadOf (STm.roizeV d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i)) a i

/-- Unfolding lemma of `roThreadV`. -/
theorem roThreadV_eq (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (a : A.Act) (i : A.Ix a) :
    P.roThreadV d cand a i =
      let c := (liftC (P.cond a i)).roizeV d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i)
        (0, .var C.roTbl)
      let o := (liftC (P.out a i)).roizeV d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i) c.2
      let u := P.roUpdsV d cand a i (Finset.univ : Finset (CRef C)).toList o.2
      ((c.1, o.1, u.1), u.2) := rfl

/-- **Random-oracle values as names.** The protocol `P.withRO d` with the sites of its protocol
instances valued by `cand`: a site with candidates reads the candidate search, with the answer
name of the site as default, in place of its lookup. The table updates, the hash queries, the
initial terms and the dependencies are those of `P.withRO d`. -/
noncomputable def roNamed (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (cand : ROCandMap N F A C q) : SqProtoS N F (A.withRO q) C.withTbl where
  init := (P.withRO d).init
  cond a := match a with
    | .inl a => fun i => (P.roThreadV d cand a i).1.1
    | .inr u => (P.withRO d).cond (.inr u)
  out a := match a with
    | .inl a => fun i => (P.roThreadV d cand a i).1.2.1
    | .inr u => (P.withRO d).out (.inr u)
  upd a := match a with
    | .inl a => fun i r => match r with
      | ⟨.inl c, x⟩ => (P.roThreadV d cand a i).1.2.2 ⟨c, x⟩
      | ⟨.inr _, _⟩ => some (P.roThreadV d cand a i).2.2
    | .inr u => (P.withRO d).upd (.inr u)
  dep := (P.withRO d).dep

/-- The agreement of the sites of the updates of the list `L` at `(a, i)`, along the thread of
`roUpds`. -/
def RoUpdsOK (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (a : A.Act) (i : A.Ix a) (ν : NameVal N) (inp : SqMsg F)
    (ρ : CRef C.withTbl → SqMsg F) : List (CRef C) → ℕ × STm N F (CRef C.withTbl) → Prop
  | [], _ => True
  | r :: rs, st =>
    match P.upd a i r with
    | none => RoUpdsOK P d cand a i ν inp ρ rs st
    | some u =>
      STm.RoSiteOK d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i) ν inp ρ (liftC u) st ∧
        RoUpdsOK P d cand a i ν inp ρ rs ((liftC u).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2

/-- The agreement of the sites of the instance `(a, i)` at the input `inp` and the values `ρ` of
the cells: at every site of its condition, output and updates the lookup in the table has the
value of the candidate search. -/
def RoInstOK (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C.withTbl → SqMsg F) (a : A.Act) (i : A.Ix a) :
    Prop :=
  STm.RoSiteOK d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i) ν inp ρ (liftC (P.cond a i))
      (0, .var C.roTbl) ∧
    STm.RoSiteOK d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i) ν inp ρ (liftC (P.out a i))
      ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2 ∧
    P.RoUpdsOK d cand a i ν inp ρ (Finset.univ : Finset (CRef C)).toList
      ((liftC (P.out a i)).roize d (d.siteAns (.inl ⟨a, i⟩))
        ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2).2

open Classical in
/-- The agreement of the sites at an event, at the store of the history `pre` in `P.withRO d`;
true at the hash queries. -/
noncomputable def candEv (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (cand : ROCandMap N F A C q) (ν : NameVal N) (pre : SqHist F (A.withRO q))
    (e : SqEv F (A.withRO q)) : Bool :=
  match e with
  | ⟨.inl a, i, inp⟩ =>
    decide (P.RoInstOK d cand ν inp ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν pre)) a i)
  | ⟨.inr _, _, _⟩ => true

/-- **The candidate formula**: at an executed instance, every site of its condition, output and
updates whose candidates are given has the value of the candidate search, at the store of the
history before it. -/
noncomputable def candFml (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (cand : ROCandMap N F A C q) (ν : NameVal N) (pre : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) : Bool :=
  P.candEv d cand ν pre ⟨x.act, x.ix, x.inp⟩

/-- The updates of `roUpds` and `roUpdsV` agree in value, site number and table, when their
sites agree. -/
theorem roUpds_roUpdsV (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (cand : ROCandMap N F A C q) (a : A.Act) (i : A.Ix a) (ν : NameVal N) (inp : SqMsg F)
    (ρ : CRef C.withTbl → SqMsg F) (L : List (CRef C)) :
    ∀ st stV : ℕ × STm N F (CRef C.withTbl), st.1 = stV.1 →
      st.2.eval ν inp ρ = stV.2.eval ν inp ρ → P.RoUpdsOK d cand a i ν inp ρ L st →
      (∀ r, ((P.roUpds d a i L st).1 r).map (·.eval ν inp ρ) =
          ((P.roUpdsV d cand a i L stV).1 r).map (·.eval ν inp ρ)) ∧
        (P.roUpds d a i L st).2.1 = (P.roUpdsV d cand a i L stV).2.1 ∧
        (P.roUpds d a i L st).2.2.eval ν inp ρ = (P.roUpdsV d cand a i L stV).2.2.eval ν inp ρ := by
  induction L with
  | nil => exact fun st stV h1 h2 _ => ⟨fun _ => rfl, h1, h2⟩
  | cons r rs ih =>
    intro st stV h1 h2 hok
    cases hu : P.upd a i r with
    | none =>
      simp only [RoUpdsOK, hu] at hok
      simpa [roUpds_cons, roUpdsV_cons, hu] using ih st stV h1 h2 hok
    | some u =>
      simp only [RoUpdsOK, hu] at hok
      obtain ⟨e1, c1, t1⟩ := STm.eval_roize_roizeV d _ _ ν inp ρ (liftC u) st stV h1 h2 hok.1
      obtain ⟨hf, c2, t2⟩ := ih _ _ c1 t1 hok.2
      simp only [roUpds_cons, roUpdsV_cons, hu]
      refine ⟨fun r' => ?_, c2, t2⟩
      by_cases hr : r' = r
      · simp [hr, e1]
      · simp [hr, hf r']

/-- The threads of `roThread` and `roThreadV` agree in value when the sites of the instance
agree. -/
theorem roThread_roThreadV (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (cand : ROCandMap N F A C q) (ν : NameVal N) (inp : SqMsg F)
    (ρ : CRef C.withTbl → SqMsg F) (a : A.Act) (i : A.Ix a)
    (hok : P.RoInstOK d cand ν inp ρ a i) :
    (P.roThread d a i).1.1.eval ν inp ρ = (P.roThreadV d cand a i).1.1.eval ν inp ρ ∧
      (P.roThread d a i).1.2.1.eval ν inp ρ = (P.roThreadV d cand a i).1.2.1.eval ν inp ρ ∧
      (∀ r, ((P.roThread d a i).1.2.2 r).map (·.eval ν inp ρ) =
          ((P.roThreadV d cand a i).1.2.2 r).map (·.eval ν inp ρ)) ∧
      (P.roThread d a i).2.2.eval ν inp ρ = (P.roThreadV d cand a i).2.2.eval ν inp ρ := by
  obtain ⟨hc, ho, hu⟩ := hok
  obtain ⟨e1, c1, t1⟩ := STm.eval_roize_roizeV d _ _ ν inp ρ _ _ _ rfl rfl hc
  obtain ⟨e2, c2, t2⟩ := STm.eval_roize_roizeV d _ _ ν inp ρ _ _ _ c1 t1 ho
  obtain ⟨f3, -, t3⟩ := P.roUpds_roUpdsV d cand a i ν inp ρ _ _ _ c2 t2 hu
  exact ⟨e1, e2, f3, t3⟩

/-- Two protocols whose updates of `(a, i)` have the same values, at cells of the same values,
have the same updated store. -/
theorem updStore_congr {P Q : SqProtoS N F A C} (ν : NameVal N) (w : SqStore F C) (a : A.Act)
    (i : A.Ix a) (inp : SqMsg F) (hρ : P.cellVal ν w = Q.cellVal ν w)
    (h : ∀ r, (P.upd a i r).map (·.eval ν inp (P.cellVal ν w)) =
      (Q.upd a i r).map (·.eval ν inp (P.cellVal ν w))) :
    P.updStore ν w a i inp = Q.updStore ν w a i inp := by
  funext r
  have hr := h r
  unfold updStore
  rw [← hρ]
  cases hp : P.upd a i r <;> cases hq : Q.upd a i r <;> simp_all

end SqProtoS

open Classical in
/-- **The random oracle at candidate searches.** If the candidate formula holds in
`P.withRO d` with error `δ`, then `P.withRO d` and `P.roNamed d cand`, in which the sites with
candidates read the candidate search, are equivalent with bound `δ`. -/
theorem ro_names_ruleS {A : ActSig} {C : CellSig} {q : ℕ} (P : SqProtoS N F A C)
    (d : ROSpot N F A q) (cand : ROCandMap N F A C q) {δ : SqBound F (A.withRO q)}
    (hc : SqHoldsHS (P.withRO d) (P.candFml d cand) δ) :
    Indist (P.withRO d).sysS (P.roNamed d cand).sysS δ := by
  refine SqProtoS.indist_of_holds_agree (P.candEv d cand) rfl (fun ν h e he => ?_) hc
  rcases e with ⟨a | u, i, inp⟩
  · have hok : P.RoInstOK d cand ν inp
        ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) a i := of_decide_eq_true he
    obtain ⟨hc', ho, hu, ht⟩ := P.roThread_roThreadV d cand ν inp _ a i hok
    refine ⟨?_, ho, ?_⟩
    · change ((P.roThread d a i).1.1.eval ν inp _).isTrue =
        ((P.roThreadV d cand a i).1.1.eval ν inp _).isTrue
      rw [hc']
      rfl
    · refine SqProtoS.updStore_congr (P := P.withRO d) (Q := P.roNamed d cand) ν _ (.inl a) i
        inp rfl fun r => ?_
      rcases r with ⟨c | w, x⟩
      · exact hu ⟨c, x⟩
      · change some ((P.roThread d a i).2.2.eval ν inp _) =
          some ((P.roThreadV d cand a i).2.2.eval ν inp _)
        rw [ht]
  · exact ⟨rfl, rfl, rfl⟩

end CatCrypt.Crypto.SquirrelLogic
