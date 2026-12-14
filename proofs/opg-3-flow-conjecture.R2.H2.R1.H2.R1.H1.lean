import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `opg-3-flow-conjecture.R2.H2.R1.H2.R1.H1`

We prove Kochol's regularization reduction directly via a one-shot double-cycle blowup:
1. Delete all loops from the given 4-edge-connected multigraph `(V, E, tail, head)` without a
   nowhere-zero `ZMod 3`-flow; the loopless graph `(V, E₀)` remains 4-edge-connected, has
   no nowhere-zero `ZMod 3`-flow, has at least two vertices, and therefore has minimum degree ≥ 4.
2. Replace every vertex `v` of degree `d(v) ≥ 4` by a cycle of `d(v)` vertices in which each
   adjacent pair is joined by 2 parallel edges and each cycle vertex receives 1 incident half-edge
   of `v`. Every vertex of the resulting multigraph `(V', E')` has degree `1 + 2 + 2 = 5`.
3. Every double-cycle cluster is 4-edge-connected (deleting `< 4` edges breaks at most one double
   edge, leaving a spanning path), so walks in `(V, E₀)` avoiding `< 4` edges lift to `(V', E')`.
4. Any nowhere-zero `ZMod 3`-flow on `(V', E')` restricts to one on `(V, E₀)` by summing flow
   conservation across each cluster (all internal gadget edges cancel), yielding a contradiction.
5. Reindex `(V', E')` onto `(Fin n, Fin m)`.
-/

namespace OMA.Proof_opg_3_flow_R2_H2_R1_H2_R1_H1

open Finset OMA.S_opg_3_flow_conjecture

private def HasFlow {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∃ g : E → ZMod 3, (∀ e : E, g e ≠ 0) ∧
    ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => h e = v), g e) =
      ∑ e ∈ Finset.univ.filter (fun e => t e = v), g e

private lemma adjAvoiding_symm {V E : Type} {t h : E → V} {S : Finset E} {u w : V}
    (hadj : AdjAvoiding t h S u w) : AdjAvoiding t h S w u := by
  rcases hadj with ⟨e, heS, h1 | h2⟩
  · exact ⟨e, heS, Or.inr h1⟩
  · exact ⟨e, heS, Or.inl h2⟩

private lemma reflTransGen_adjAvoiding_symm {V E : Type} {t h : E → V} {S : Finset E} {u w : V}
    (hp : Relation.ReflTransGen (AdjAvoiding t h S) u w) :
    Relation.ReflTransGen (AdjAvoiding t h S) w u := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjAvoiding_symm hstep) ih

private lemma noflow_not_subsingleton {V E : Type} [Fintype E] [DecidableEq V]
    {t h : E → V} (hnf : ¬ HasFlow t h) : ∀ v : V, ∃ w : V, w ≠ v := by
  intro v
  by_contra hall
  push Not at hall
  apply hnf
  refine ⟨fun _ => 1, fun _ => (by decide : (1 : ZMod 3) ≠ 0), fun u => ?_⟩
  have hfilt : Finset.univ.filter (fun e : E => h e = u) =
      Finset.univ.filter (fun e : E => t e = u) := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    rw [hall (h e), hall (t e)]
  rw [hfilt]

private lemma loopless_edgeConnected {V E : Type} [DecidableEq V] [DecidableEq E]
    {t h : E → V} (h4 : EdgeConnected t h 4) :
    EdgeConnected (fun e : {e : E // t e ≠ h e} => t e.1)
      (fun e : {e : E // t e ≠ h e} => h e.1) 4 := by
  intro S₀ hS₀ u w
  let S : Finset E := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS : S.card < 4 := by simpa [S] using hS₀
  have hp := h4 S hS u w
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    by_cases hbc : b = c
    · subst hbc; exact ih
    · rcases hstep with ⟨e, heS, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · have hne : t e ≠ h e := by rw [ht, hh]; exact hbc
        have heS₀ : (⟨e, hne⟩ : {e : E // t e ≠ h e}) ∉ S₀ := by
          intro hmem
          exact heS (mem_map.mpr ⟨⟨e, hne⟩, hmem, rfl⟩)
        exact Relation.ReflTransGen.tail ih ⟨⟨e, hne⟩, heS₀, Or.inl ⟨ht, hh⟩⟩
      · have hne : t e ≠ h e := by rw [ht, hh]; exact Ne.symm hbc
        have heS₀ : (⟨e, hne⟩ : {e : E // t e ≠ h e}) ∉ S₀ := by
          intro hmem
          exact heS (mem_map.mpr ⟨⟨e, hne⟩, hmem, rfl⟩)
        exact Relation.ReflTransGen.tail ih ⟨⟨e, hne⟩, heS₀, Or.inr ⟨ht, hh⟩⟩

private lemma loopless_noflow {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {t h : E → V} (hnf : ¬ HasFlow t h) :
    ¬ HasFlow (fun e : {e : E // t e ≠ h e} => t e.1)
      (fun e : {e : E // t e ≠ h e} => h e.1) := by
  classical
  rintro ⟨g₀, hg₀, hcons⟩
  apply hnf
  let g : E → ZMod 3 := fun e => if hne : t e ≠ h e then g₀ ⟨e, hne⟩ else 1
  refine ⟨g, ?_, ?_⟩
  · intro e
    dsimp only [g]
    split_ifs with hne
    · exact hg₀ ⟨e, hne⟩
    · decide
  · intro v
    have hsplitH : ∑ e ∈ univ.filter (fun e => h e = v), g e =
        (∑ e ∈ (univ.filter (fun e => h e = v)).filter (fun e => t e ≠ h e), g e) +
        (∑ e ∈ (univ.filter (fun e => h e = v)).filter (fun e => ¬ t e ≠ h e), g e) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have hsplitT : ∑ e ∈ univ.filter (fun e => t e = v), g e =
        (∑ e ∈ (univ.filter (fun e => t e = v)).filter (fun e => t e ≠ h e), g e) +
        (∑ e ∈ (univ.filter (fun e => t e = v)).filter (fun e => ¬ t e ≠ h e), g e) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplitH, hsplitT]
    have hloop : (univ.filter (fun e => h e = v)).filter (fun e => ¬ t e ≠ h e) =
        (univ.filter (fun e => t e = v)).filter (fun e => ¬ t e ≠ h e) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, not_not]
      constructor
      · rintro ⟨hh, hth⟩; exact ⟨hth.trans hh, hth⟩
      · rintro ⟨ht, hth⟩; exact ⟨hth.symm.trans ht, hth⟩
    have hnonH : ∑ e ∈ (univ.filter (fun e => h e = v)).filter (fun e => t e ≠ h e), g e =
        ∑ e ∈ univ.filter (fun e : {e : E // t e ≠ h e} => h e.1 = v), g₀ e := by
      refine Finset.sum_bij (fun e he => ⟨e, (mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp he).1).2⟩
      · intro a _ b _ hab
        exact congrArg Subtype.val hab
      · intro ⟨e, hne⟩ he
        refine ⟨e, ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, hne⟩
      · intro e he
        have hne : t e ≠ h e := (mem_filter.mp he).2
        simp [g, hne]
    have hnonT : ∑ e ∈ (univ.filter (fun e => t e = v)).filter (fun e => t e ≠ h e), g e =
        ∑ e ∈ univ.filter (fun e : {e : E // t e ≠ h e} => t e.1 = v), g₀ e := by
      refine Finset.sum_bij (fun e he => ⟨e, (mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp he).1).2⟩
      · intro a _ b _ hab
        exact congrArg Subtype.val hab
      · intro ⟨e, hne⟩ he
        refine ⟨e, ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩, hne⟩
      · intro e he
        have hne : t e ≠ h e := (mem_filter.mp he).2
        simp [g, hne]
    rw [hloop, hnonH, hnonT, hcons v]

private lemma incident_card_ge_four {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {t h : E → V} (h4 : EdgeConnected t h 4) (hns : ∀ v : V, ∃ w : V, w ≠ v) (v : V) :
    4 ≤ (univ.filter (fun e : E => t e = v ∨ h e = v)).card := by
  by_contra hlt
  push Not at hlt
  let S : Finset E := univ.filter (fun e : E => t e = v ∨ h e = v)
  obtain ⟨w, hwv⟩ := hns v
  have hp := h4 S hlt v w
  rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨u, hadj, _⟩
  · exact hwv rfl
  · rcases hadj with ⟨e, heS, ⟨ht, _⟩ | ⟨_, hh⟩⟩
    · exact heS (mem_filter.mpr ⟨mem_univ _, Or.inl ht⟩)
    · exact heS (mem_filter.mpr ⟨mem_univ _, Or.inr hh⟩)

private def nextFin {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.1 + 1) % d, Nat.mod_lt _ hd⟩

private def prevFin {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.1 + d - 1) % d, Nat.mod_lt _ hd⟩

private lemma nextFin_prevFin {d : ℕ} (hd : 0 < d) (i : Fin d) :
    nextFin hd (prevFin hd i) = i := by
  ext
  simp only [nextFin, prevFin]
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [h0]
    have : (0 + d - 1) % d = d - 1 := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [this]
    have : d - 1 + 1 = d := by omega
    rw [this, Nat.mod_self]
  · have : (i.1 + d - 1) % d = i.1 - 1 := by
      have h1 : i.1 + d - 1 = (i.1 - 1) + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    have : i.1 - 1 + 1 = i.1 := by omega
    rw [this, Nat.mod_eq_of_lt hi]

private lemma prevFin_nextFin {d : ℕ} (hd : 0 < d) (i : Fin d) :
    prevFin hd (nextFin hd i) = i := by
  ext
  simp only [nextFin, prevFin]
  have hi := i.2
  by_cases hlast : i.1 + 1 = d
  · rw [hlast, Nat.mod_self]
    have hlt : 0 + d - 1 < d := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hlt : i.1 + 1 < d := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : i.1 + 1 + d - 1 = i.1 + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma nextFin_eq_iff {d : ℕ} (hd : 0 < d) (j i : Fin d) :
    nextFin hd j = i ↔ j = prevFin hd i := by
  constructor
  · intro h; rw [← h, prevFin_nextFin]
  · intro h; rw [h, nextFin_prevFin]

private lemma shiftFin_step {d : ℕ} (hd : 0 < d) (s : Fin d) (r : ℕ) :
    nextFin hd ⟨(s.1 + r) % d, Nat.mod_lt _ hd⟩ = ⟨(s.1 + (r + 1)) % d, Nat.mod_lt _ hd⟩ := by
  ext
  simp only [nextFin]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma cycle_reach_avoiding_one {V : Type} {R : V → V → Prop}
    {d : ℕ} (hd : 0 < d) (f : Fin d → V)
    (hsym : ∀ x y, R x y → R y x)
    (hstep : ∀ k : Fin d, (∃ k₀ : Fin d, ∀ j, ¬ R (f j) (f (nextFin hd j)) → j = k₀) → True)
    (hbad : ∀ k₁ k₂ : Fin d, ¬ R (f k₁) (f (nextFin hd k₁)) →
      ¬ R (f k₂) (f (nextFin hd k₂)) → k₁ = k₂)
    (i j : Fin d) :
    Relation.ReflTransGen R (f i) (f j) := by
  classical
  have hreach_from : ∀ s : Fin d, (∀ r : ℕ, r + 1 < d → R (f ⟨(s.1 + r) % d, Nat.mod_lt _ hd⟩)
      (f ⟨(s.1 + (r + 1)) % d, Nat.mod_lt _ hd⟩)) →
      ∀ a : Fin d, Relation.ReflTransGen R (f s) (f a) := by
    intro s hok a
    let r : ℕ := (a.1 + d - s.1) % d
    have hr : r < d := Nat.mod_lt _ hd
    have hpos : (⟨(s.1 + r) % d, Nat.mod_lt _ hd⟩ : Fin d) = a := by
      ext
      dsimp only [r]
      have ha := a.2
      have hs := s.2
      by_cases hle : s.1 ≤ a.1
      · have : (a.1 + d - s.1) % d = a.1 - s.1 := by
          have h1 : a.1 + d - s.1 = (a.1 - s.1) + d := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this]
        have : s.1 + (a.1 - s.1) = a.1 := by omega
        rw [this, Nat.mod_eq_of_lt ha]
      · have : (a.1 + d - s.1) % d = a.1 + d - s.1 := Nat.mod_eq_of_lt (by omega)
        rw [this]
        have : s.1 + (a.1 + d - s.1) = a.1 + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have hrec : ∀ m : ℕ, m < d →
        Relation.ReflTransGen R (f s) (f ⟨(s.1 + m) % d, Nat.mod_lt _ hd⟩) := by
      intro m
      induction m with
      | zero =>
        intro _
        have : (⟨(s.1 + 0) % d, Nat.mod_lt _ hd⟩ : Fin d) = s := by
          ext; simp [Nat.mod_eq_of_lt s.2]
        rw [this]
      | succ m ih =>
        intro hm
        exact Relation.ReflTransGen.tail (ih (by omega)) (hok m hm)
    exact hpos ▸ hrec r hr
  have hsym_rtg : ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.head (hsym _ _ hs) ih
  by_cases hex : ∃ k₀ : Fin d, ¬ R (f k₀) (f (nextFin hd k₀))
  · obtain ⟨k₀, hk₀⟩ := hex
    let s : Fin d := nextFin hd k₀
    have hok : ∀ r : ℕ, r + 1 < d →
        R (f ⟨(s.1 + r) % d, Nat.mod_lt _ hd⟩)
          (f ⟨(s.1 + (r + 1)) % d, Nat.mod_lt _ hd⟩) := by
      intro r hr
      let u : Fin d := ⟨(s.1 + r) % d, Nat.mod_lt _ hd⟩
      have hnext : nextFin hd u = ⟨(s.1 + (r + 1)) % d, Nat.mod_lt _ hd⟩ := shiftFin_step hd s r
      rw [← hnext]
      by_contra hnot
      have heq : u = k₀ := hbad u k₀ hnot hk₀
      have hval : (s.1 + r) % d = k₀.1 := congrArg Fin.val heq
      have hsval : s.1 = (k₀.1 + 1) % d := rfl
      rw [hsval] at hval
      have hmod : (k₀.1 + (r + 1)) % d = k₀.1 := by
        have : ((k₀.1 + 1) % d + r) % d = (k₀.1 + (r + 1)) % d := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 r]
        rw [← this, hval]
      have hklt := k₀.2
      have hcontr : (k₀.1 + (r + 1)) % d ≠ k₀.1 := by
        by_cases hsum : k₀.1 + (r + 1) < d
        · rw [Nat.mod_eq_of_lt hsum]; omega
        · have hsub : k₀.1 + (r + 1) = (k₀.1 + (r + 1) - d) + d := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      exact hcontr hmod
    exact Relation.ReflTransGen.trans (hsym_rtg _ _ (hreach_from s hok i)) (hreach_from s hok j)
  · push Not at hex
    let s : Fin d := ⟨0, hd⟩
    have hok : ∀ r : ℕ, r + 1 < d →
        R (f ⟨(s.1 + r) % d, Nat.mod_lt _ hd⟩)
          (f ⟨(s.1 + (r + 1)) % d, Nat.mod_lt _ hd⟩) := by
      intro r _
      rw [← shiftFin_step hd s r]
      exact hex _
    exact Relation.ReflTransGen.trans (hsym_rtg _ _ (hreach_from s hok i)) (hreach_from s hok j)

private lemma blowup_exists {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (hloopless : ∀ e : E, t e ≠ h e)
    (h4 : EdgeConnected t h 4) (hnf : ¬ HasFlow t h) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq V'),
      ∃ t' h' : E' → V', EdgeConnected t' h' 4 ∧
        (∀ v : V', (univ.filter (fun e => t' e = v)).card +
          (univ.filter (fun e => h' e = v)).card = 5) ∧
        ¬ HasFlow t' h' := by
  classical
  have hns : ∀ v : V, ∃ w : V, w ≠ v := noflow_not_subsingleton hnf
  let Inc (v : V) : Finset E := univ.filter (fun e : E => t e = v ∨ h e = v)
  let d (v : V) : ℕ := (Inc v).card
  have hd4 : ∀ v : V, 4 ≤ d v := fun v => incident_card_ge_four h4 hns v
  have hdpos : ∀ v : V, 0 < d v := fun v => lt_of_lt_of_le (by omega) (hd4 v)
  let slot (v : V) : {e : E // e ∈ Inc v} ≃ Fin (d v) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (Inc v))
  let V' : Type := Σ v : V, Fin (d v)
  let E' : Type := E ⊕ (Σ v : V, Fin (d v) × Bool)
  let t' : E' → V' := fun e =>
    match e with
    | Sum.inl e₀ => ⟨t e₀, slot (t e₀) ⟨e₀, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩⟩
    | Sum.inr ⟨v, i, _⟩ => ⟨v, i⟩
  let h' : E' → V' := fun e =>
    match e with
    | Sum.inl e₀ => ⟨h e₀, slot (h e₀) ⟨e₀, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩⟩⟩
    | Sum.inr ⟨v, i, _⟩ => ⟨v, nextFin (hdpos v) i⟩
  refine ⟨V', E', inferInstance, inferInstance, inferInstance, t', h', ?_, ?_, ?_⟩
  · -- 4-edge-connectivity of (V', E', t', h')
    intro S hS ⟨u, i⟩ ⟨w, j⟩
    have hcluster : ∀ (v : V) (a b : Fin (d v)),
        Relation.ReflTransGen (AdjAvoiding t' h' S) ⟨v, a⟩ ⟨v, b⟩ := by
      intro v a b
      refine cycle_reach_avoiding_one (hdpos v) (fun k : Fin (d v) => (⟨v, k⟩ : V'))
        (fun _ _ h => adjAvoiding_symm h) (fun _ _ => trivial) ?_ a b
      intro k₁ k₂ h1 h2
      by_contra hne
      have hmem : ∀ k : Fin (d v), ¬ AdjAvoiding t' h' S ⟨v, k⟩ ⟨v, nextFin (hdpos v) k⟩ →
          (Sum.inr ⟨v, k, false⟩ : E') ∈ S ∧ (Sum.inr ⟨v, k, true⟩ : E') ∈ S := by
        intro k hk
        constructor
        · by_contra hnot
          exact hk ⟨Sum.inr ⟨v, k, false⟩, hnot, Or.inl ⟨rfl, rfl⟩⟩
        · by_contra hnot
          exact hk ⟨Sum.inr ⟨v, k, true⟩, hnot, Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨h1f, h1t⟩ := hmem k₁ h1
      obtain ⟨h2f, h2t⟩ := hmem k₂ h2
      let T : Finset E' :=
        {Sum.inr ⟨v, k₁, false⟩, Sum.inr ⟨v, k₁, true⟩,
         Sum.inr ⟨v, k₂, false⟩, Sum.inr ⟨v, k₂, true⟩}
      have hTsub : T ⊆ S := by
        intro x hx
        simp only [T, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hTcard : T.card = 4 := by
        have h12 : (Sum.inr ⟨v, k₁, false⟩ : E') ≠ Sum.inr ⟨v, k₁, true⟩ := by simp
        have h13 : (Sum.inr ⟨v, k₁, false⟩ : E') ≠ Sum.inr ⟨v, k₂, false⟩ := by simp [hne]
        have h14 : (Sum.inr ⟨v, k₁, false⟩ : E') ≠ Sum.inr ⟨v, k₂, true⟩ := by simp [hne]
        have h23 : (Sum.inr ⟨v, k₁, true⟩ : E') ≠ Sum.inr ⟨v, k₂, false⟩ := by simp [hne]
        have h24 : (Sum.inr ⟨v, k₁, true⟩ : E') ≠ Sum.inr ⟨v, k₂, true⟩ := by simp [hne]
        have h34 : (Sum.inr ⟨v, k₂, false⟩ : E') ≠ Sum.inr ⟨v, k₂, true⟩ := by simp
        simp [T, h12, h13, h14, h23, h24, h34]
      have hle := card_le_card hTsub
      omega
    let S₀ : Finset E := univ.filter (fun e : E => Sum.inl e ∈ S)
    have hS₀ : S₀.card < 4 := by
      have hsub : S₀.image (Sum.inl : E → E') ⊆ S := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp he).2
      have hcard : (S₀.image (Sum.inl : E → E')).card = S₀.card :=
        card_image_of_injective S₀ Sum.inl_injective
      have hle := card_le_card hsub
      omega
    have hbase := h4 S₀ hS₀ u w
    have hlifted : ∀ x y : V, Relation.ReflTransGen (AdjAvoiding t h S₀) x y →
        ∀ (a : Fin (d x)) (b : Fin (d y)),
        Relation.ReflTransGen (AdjAvoiding t' h' S) ⟨x, a⟩ ⟨y, b⟩ := by
      intro x y hp
      induction hp with
      | refl => intro a b; exact hcluster x a b
      | @tail y z _ hstep ih =>
        intro a b
        rcases hstep with ⟨e, heS₀, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
        · have heS : (Sum.inl e : E') ∉ S := by
            intro hm; exact heS₀ (mem_filter.mpr ⟨mem_univ _, hm⟩)
          let idxY : Fin (d y) := slot y ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inl ht⟩⟩
          let idxZ : Fin (d z) := slot z ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inr hh⟩⟩
          have ht'e : t' (Sum.inl e) = ⟨y, idxY⟩ := by
            dsimp only [t', idxY]; subst ht; rfl
          have hh'e : h' (Sum.inl e) = ⟨z, idxZ⟩ := by
            dsimp only [h', idxZ]; subst hh; rfl
          have hadj' : AdjAvoiding t' h' S ⟨y, idxY⟩ ⟨z, idxZ⟩ :=
            ⟨Sum.inl e, heS, Or.inl ⟨ht'e, hh'e⟩⟩
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.tail (ih a idxY) hadj')
            (hcluster z idxZ b)
        · have heS : (Sum.inl e : E') ∉ S := by
            intro hm; exact heS₀ (mem_filter.mpr ⟨mem_univ _, hm⟩)
          let idxY : Fin (d y) := slot y ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inr hh⟩⟩
          let idxZ : Fin (d z) := slot z ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inl ht⟩⟩
          have ht'e : t' (Sum.inl e) = ⟨z, idxZ⟩ := by
            dsimp only [t', idxZ]; subst ht; rfl
          have hh'e : h' (Sum.inl e) = ⟨y, idxY⟩ := by
            dsimp only [h', idxY]; subst hh; rfl
          have hadj' : AdjAvoiding t' h' S ⟨y, idxY⟩ ⟨z, idxZ⟩ :=
            ⟨Sum.inl e, heS, Or.inr ⟨ht'e, hh'e⟩⟩
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.tail (ih a idxY) hadj')
            (hcluster z idxZ b)
    exact hlifted u w hbase i j
  · -- 5-regularity of (V', E', t', h')
    intro ⟨v, i⟩
    have hsplitT : (univ.filter (fun e : E' => t' e = ⟨v, i⟩)).card =
        (univ.filter (fun e : E => t' (Sum.inl e) = ⟨v, i⟩)).card +
        (univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => t' (Sum.inr p) = ⟨v, i⟩)).card := by
      have hcard_sum : ∀ P : E' → Prop, [DecidablePred P] →
          (univ.filter P).card =
            (univ.filter (fun e : E => P (Sum.inl e))).card +
            (univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => P (Sum.inr p))).card := by
        intro P _
        rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
          ← Fintype.card_sum]
        refine Fintype.card_congr
          { toFun := fun x => match x with
              | ⟨Sum.inl e, hx⟩ => Sum.inl ⟨e, hx⟩
              | ⟨Sum.inr p, hx⟩ => Sum.inr ⟨p, hx⟩
            invFun := fun y => match y with
              | Sum.inl ⟨e, hx⟩ => ⟨Sum.inl e, hx⟩
              | Sum.inr ⟨p, hx⟩ => ⟨Sum.inr p, hx⟩
            left_inv := by rintro ⟨e | p, hx⟩ <;> rfl
            right_inv := by rintro (⟨e, hx⟩ | ⟨p, hx⟩) <;> rfl }
      exact hcard_sum _
    have hsplitH : (univ.filter (fun e : E' => h' e = ⟨v, i⟩)).card =
        (univ.filter (fun e : E => h' (Sum.inl e) = ⟨v, i⟩)).card +
        (univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => h' (Sum.inr p) = ⟨v, i⟩)).card := by
      have hcard_sum : ∀ P : E' → Prop, [DecidablePred P] →
          (univ.filter P).card =
            (univ.filter (fun e : E => P (Sum.inl e))).card +
            (univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => P (Sum.inr p))).card := by
        intro P _
        rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
          ← Fintype.card_sum]
        refine Fintype.card_congr
          { toFun := fun x => match x with
              | ⟨Sum.inl e, hx⟩ => Sum.inl ⟨e, hx⟩
              | ⟨Sum.inr p, hx⟩ => Sum.inr ⟨p, hx⟩
            invFun := fun y => match y with
              | Sum.inl ⟨e, hx⟩ => ⟨Sum.inl e, hx⟩
              | Sum.inr ⟨p, hx⟩ => ⟨Sum.inr p, hx⟩
            left_inv := by rintro ⟨e | p, hx⟩ <;> rfl
            right_inv := by rintro (⟨e, hx⟩ | ⟨p, hx⟩) <;> rfl }
      exact hcard_sum _
    have hgadT : (univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => t' (Sum.inr p) = ⟨v, i⟩)).card = 2 := by
      have heq : univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => t' (Sum.inr p) = ⟨v, i⟩) =
          {⟨v, i, false⟩, ⟨v, i, true⟩} := by
        ext ⟨w, j, b⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, t']
        constructor
        · intro he
          have hw : w = v := congrArg Sigma.fst he
          subst hw
          have hj : j = i := eq_of_heq (Sigma.mk.inj he).2
          subst hj
          cases b <;> simp
        · rintro (h1 | h2)
          · rcases h1; rfl
          · rcases h2; rfl
      rw [heq]
      have hne : (⟨v, i, false⟩ : Σ w : V, Fin (d w) × Bool) ≠ ⟨v, i, true⟩ := by simp
      simp [hne]
    have hgadH : (univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => h' (Sum.inr p) = ⟨v, i⟩)).card = 2 := by
      let j₀ : Fin (d v) := prevFin (hdpos v) i
      have heq : univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => h' (Sum.inr p) = ⟨v, i⟩) =
          {⟨v, j₀, false⟩, ⟨v, j₀, true⟩} := by
        ext ⟨w, j, b⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, h']
        constructor
        · intro he
          have hw : w = v := congrArg Sigma.fst he
          subst hw
          have hj' : nextFin (hdpos w) j = i := eq_of_heq (Sigma.mk.inj he).2
          have hj : j = j₀ := (nextFin_eq_iff (hdpos w) j i).mp hj'
          subst hj
          cases b <;> simp
        · rintro (h1 | h2)
          · rcases h1; exact congrArg (Sigma.mk v) (nextFin_prevFin (hdpos v) i)
          · rcases h2; exact congrArg (Sigma.mk v) (nextFin_prevFin (hdpos v) i)
      rw [heq]
      have hne : (⟨v, j₀, false⟩ : Σ w : V, Fin (d w) × Bool) ≠ ⟨v, j₀, true⟩ := by simp
      simp [hne]
    have horig : (univ.filter (fun e : E => t' (Sum.inl e) = ⟨v, i⟩)).card +
        (univ.filter (fun e : E => h' (Sum.inl e) = ⟨v, i⟩)).card = 1 := by
      let eStar : {e : E // e ∈ Inc v} := (slot v).symm i
      have hdisj : Disjoint (univ.filter (fun e : E => t' (Sum.inl e) = ⟨v, i⟩))
          (univ.filter (fun e : E => h' (Sum.inl e) = ⟨v, i⟩)) := by
        rw [Finset.disjoint_left]
        intro e ht hh
        have ht' : t e = v := congrArg Sigma.fst (mem_filter.mp ht).2
        have hh' : h e = v := congrArg Sigma.fst (mem_filter.mp hh).2
        exact hloopless e (ht'.trans hh'.symm)
      rw [← card_union_of_disjoint hdisj]
      have hunion : univ.filter (fun e : E => t' (Sum.inl e) = ⟨v, i⟩) ∪
          univ.filter (fun e : E => h' (Sum.inl e) = ⟨v, i⟩) = {eStar.1} := by
        ext e
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro (ht | hh)
          · have htv : t e = v := congrArg Sigma.fst ht
            have hidx : slot v ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inl htv⟩⟩ = i := by
              dsimp only [t'] at ht
              subst htv
              exact eq_of_heq (Sigma.mk.inj ht).2
            have hsub : (⟨e, mem_filter.mpr ⟨mem_univ _, Or.inl htv⟩⟩ : {e : E // e ∈ Inc v}) = eStar := by
              dsimp only [eStar]; exact (slot v).eq_symm_apply.mpr hidx
            exact congrArg Subtype.val hsub
          · have hhv : h e = v := congrArg Sigma.fst hh
            have hidx : slot v ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inr hhv⟩⟩ = i := by
              dsimp only [h'] at hh
              subst hhv
              exact eq_of_heq (Sigma.mk.inj hh).2
            have hsub : (⟨e, mem_filter.mpr ⟨mem_univ _, Or.inr hhv⟩⟩ : {e : E // e ∈ Inc v}) = eStar := by
              dsimp only [eStar]; exact (slot v).eq_symm_apply.mpr hidx
            exact congrArg Subtype.val hsub
        · rintro rfl
          have hmem : eStar.1 ∈ Inc v := eStar.2
          have hth : t eStar.1 = v ∨ h eStar.1 = v := (mem_filter.mp hmem).2
          have hslot : slot v eStar = i := (slot v).apply_symm_apply i
          have hmk : ∀ (w : V) (e : E) (hw : w = v) (h1 : e ∈ Inc w) (h2 : e ∈ Inc v),
              (⟨w, slot w ⟨e, h1⟩⟩ : V') = ⟨v, slot v ⟨e, h2⟩⟩ := by
            rintro _ e rfl _ _; rfl
          rcases hth with htv | hhv
          · left
            dsimp only [t']
            rw [hmk (t eStar.1) eStar.1 htv _ eStar.2, hslot]
          · right
            dsimp only [h']
            rw [hmk (h eStar.1) eStar.1 hhv _ eStar.2, hslot]
      rw [hunion, card_singleton]
    rw [hsplitT, hsplitH, hgadT, hgadH]
    omega
  · -- No nowhere-zero ZMod 3-flow on (V', E', t', h')
    rintro ⟨g', hg', hcons'⟩
    apply hnf
    refine ⟨fun e => g' (Sum.inl e), fun e => hg' (Sum.inl e), fun v => ?_⟩
    have hsum : (∑ i : Fin (d v), ∑ e ∈ univ.filter (fun e : E' => h' e = ⟨v, i⟩), g' e) =
        ∑ i : Fin (d v), ∑ e ∈ univ.filter (fun e : E' => t' e = ⟨v, i⟩), g' e :=
      Finset.sum_congr rfl fun i _ => hcons' ⟨v, i⟩
    have hsum_fib : ∀ f : E' → V',
        (∑ i : Fin (d v), ∑ e ∈ univ.filter (fun e : E' => f e = ⟨v, i⟩), g' e) =
        ∑ e ∈ univ.filter (fun e : E' => (f e).1 = v), g' e := by
      intro f
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases hfe : f e with ⟨w, k⟩
      by_cases hw : w = v
      · subst hw
        simp only [if_true]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik
          have hne : (⟨w, k⟩ : V') ≠ ⟨w, i⟩ := fun h => hik (eq_of_heq (Sigma.mk.inj h).2).symm
          simp [hne]
        · intro h; exact (h (mem_univ k)).elim
      · simp only [hw, if_false]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : (⟨w, k⟩ : V') ≠ ⟨v, i⟩ := fun h => hw (congrArg Sigma.fst h)
        simp [hne]
    rw [hsum_fib h', hsum_fib t'] at hsum
    have hsplit : ∀ P : E' → Prop, [DecidablePred P] →
        (∑ e ∈ univ.filter P, g' e) =
          (∑ e ∈ univ.filter (fun e : E => P (Sum.inl e)), g' (Sum.inl e)) +
          (∑ p ∈ univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => P (Sum.inr p)), g' (Sum.inr p)) := by
      intro P _
      simp only [Finset.sum_filter]
      exact Fintype.sum_sum_type (fun e : E' => if P e then g' e else 0)
    rw [hsplit (fun e => (h' e).1 = v), hsplit (fun e => (t' e).1 = v)] at hsum
    have hgad_eq :
        (∑ p ∈ univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => (h' (Sum.inr p)).1 = v), g' (Sum.inr p)) =
        (∑ p ∈ univ.filter (fun p : (Σ w : V, Fin (d w) × Bool) => (t' (Sum.inr p)).1 = v), g' (Sum.inr p)) := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ⟨w, j, b⟩
      simp [h', t']
    rw [hgad_eq] at hsum
    exact add_right_cancel hsum

private lemma reindex_graph {V' E' : Type} [Fintype V'] [Fintype E'] [DecidableEq V']
    (t' h' : E' → V') (h4 : EdgeConnected t' h' 4)
    (hreg : ∀ v : V', (univ.filter (fun e => t' e = v)).card +
      (univ.filter (fun e => h' e = v)).card = 5)
    (hnf : ¬ HasFlow t' h') :
    ∃ n m : ℕ, ∃ t h : Fin m → Fin n, EdgeConnected t h 4 ∧
      (∀ v : Fin n, (univ.filter (fun e => t e = v)).card +
        (univ.filter (fun e => h e = v)).card = 5) ∧
      ¬ HasFlow t h := by
  let n := Fintype.card V'
  let m := Fintype.card E'
  let eV : V' ≃ Fin n := Fintype.equivFin V'
  let eE : E' ≃ Fin m := Fintype.equivFin E'
  let t : Fin m → Fin n := fun e => eV (t' (eE.symm e))
  let h : Fin m → Fin n := fun e => eV (h' (eE.symm e))
  refine ⟨n, m, t, h, ?_, ?_, ?_⟩
  · intro S hS u w
    let S' : Finset E' := S.map eE.symm.toEmbedding
    have hS' : S'.card < 4 := by simpa [S'] using hS
    have hp := h4 S' hS' (eV.symm u) (eV.symm w)
    have hlift : ∀ x y : V', Relation.ReflTransGen (AdjAvoiding t' h' S') x y →
        Relation.ReflTransGen (AdjAvoiding t h S) (eV x) (eV y) := by
      intro x y hpxy
      induction hpxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        rcases hstep with ⟨e', he'S', ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
        · have heS : eE e' ∉ S := by
            intro hm
            exact he'S' (mem_map.mpr ⟨eE e', hm, by simp⟩)
          exact Relation.ReflTransGen.tail ih
            ⟨eE e', heS, Or.inl ⟨by simp [t, ht], by simp [h, hh]⟩⟩
        · have heS : eE e' ∉ S := by
            intro hm
            exact he'S' (mem_map.mpr ⟨eE e', hm, by simp⟩)
          exact Relation.ReflTransGen.tail ih
            ⟨eE e', heS, Or.inr ⟨by simp [t, ht], by simp [h, hh]⟩⟩
    simpa using hlift (eV.symm u) (eV.symm w) hp
  · intro v
    have hcardT : (univ.filter (fun e : Fin m => t e = v)).card =
        (univ.filter (fun e' : E' => t' e' = eV.symm v)).card := by
      refine Finset.card_bij (fun e _ => eE.symm e) ?_ ?_ ?_
      · intro e he
        have ht : eV (t' (eE.symm e)) = v := (mem_filter.mp he).2
        exact mem_filter.mpr ⟨mem_univ _, eV.injective (by simpa using ht)⟩
      · intro a _ b _ hab; exact eE.symm.injective hab
      · intro e' he'
        refine ⟨eE e', ?_, by simp⟩
        have ht' : t' e' = eV.symm v := (mem_filter.mp he').2
        exact mem_filter.mpr ⟨mem_univ _, by simp [t, ht']⟩
    have hcardH : (univ.filter (fun e : Fin m => h e = v)).card =
        (univ.filter (fun e' : E' => h' e' = eV.symm v)).card := by
      refine Finset.card_bij (fun e _ => eE.symm e) ?_ ?_ ?_
      · intro e he
        have hh : eV (h' (eE.symm e)) = v := (mem_filter.mp he).2
        exact mem_filter.mpr ⟨mem_univ _, eV.injective (by simpa using hh)⟩
      · intro a _ b _ hab; exact eE.symm.injective hab
      · intro e' he'
        refine ⟨eE e', ?_, by simp⟩
        have hh' : h' e' = eV.symm v := (mem_filter.mp he').2
        exact mem_filter.mpr ⟨mem_univ _, by simp [h, hh']⟩
    rw [hcardT, hcardH]
    exact hreg (eV.symm v)
  · rintro ⟨g, hg, hcons⟩
    apply hnf
    refine ⟨fun e' => g (eE e'), fun e' => hg (eE e'), fun v' => ?_⟩
    have hc := hcons (eV v')
    have hsumH : (∑ e ∈ univ.filter (fun e : Fin m => h e = eV v'), g e) =
        ∑ e' ∈ univ.filter (fun e' : E' => h' e' = v'), g (eE e') := by
      refine Finset.sum_bij (fun e _ => eE.symm e) ?_ ?_ ?_ ?_
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _, eV.injective (mem_filter.mp he).2⟩
      · intro a _ b _ hab; exact eE.symm.injective hab
      · intro e' he'
        refine ⟨eE e', ?_, by simp⟩
        exact mem_filter.mpr ⟨mem_univ _, by simp [h, (mem_filter.mp he').2]⟩
      · intro e _; simp
    have hsumT : (∑ e ∈ univ.filter (fun e : Fin m => t e = eV v'), g e) =
        ∑ e' ∈ univ.filter (fun e' : E' => t' e' = v'), g (eE e') := by
      refine Finset.sum_bij (fun e _ => eE.symm e) ?_ ?_ ?_ ?_
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _, eV.injective (mem_filter.mp he).2⟩
      · intro a _ b _ hab; exact eE.symm.injective hab
      · intro e' he'
        refine ⟨eE e', ?_, by simp⟩
        exact mem_filter.mpr ⟨mem_univ _, by simp [t, (mem_filter.mp he').2]⟩
      · intro e _; simp
    rw [← hsumH, ← hsumT]
    exact hc

end OMA.Proof_opg_3_flow_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V E _ _ _ tail head h4 _ hnf
  let E₀ := {e : E // tail e ≠ head e}
  let t₀ : E₀ → V := fun e => tail e.1
  let h₀ : E₀ → V := fun e => head e.1
  have h4₀ : OMA.S_opg_3_flow_conjecture.EdgeConnected t₀ h₀ 4 :=
    OMA.Proof_opg_3_flow_R2_H2_R1_H2_R1_H1.loopless_edgeConnected h4
  have hnf₀ : ¬ OMA.Proof_opg_3_flow_R2_H2_R1_H2_R1_H1.HasFlow t₀ h₀ :=
    OMA.Proof_opg_3_flow_R2_H2_R1_H2_R1_H1.loopless_noflow hnf
  obtain ⟨V', E', _, _, _, t', h', h4', hreg', hnf'⟩ :=
    OMA.Proof_opg_3_flow_R2_H2_R1_H2_R1_H1.blowup_exists t₀ h₀ (fun e => e.2) h4₀ hnf₀
  exact OMA.Proof_opg_3_flow_R2_H2_R1_H2_R1_H1.reindex_graph t' h' h4' hreg' hnf'
