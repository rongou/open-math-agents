import OMAReductions.R_wp_bipartite_graph_R1_H3_R1
import Mathlib

/-!
# Proof of H3: Unbalanced Baseline and Odd Near-Balanced Bipartite Matrix Bounds

Credit and attribution: adapted from the Lean 4 formalization by Matthew J. Colbrook and
Catherine Drysdale, Crown graphs maximise the representation number of bipartite graphs,
arXiv:2609.35842, https://github.com/miinadietrich/crown_graphs_maximise (Apache License 2.0).

This file establishes both infinite families in `OMA.R_wp_bipartite_graph_R1_H3_R1.H3`:
1. Every `(2k) × b` Boolean bipartite matrix with `2 ≤ k` admits a `(k + 1)`-uniform word
   representation (`Crown.Baseline.matrix_representable`).
2. Every `(2k - 1) × (2k + 1)` Boolean bipartite matrix with `3 ≤ k` (including `5 × 7`) admits
   a `k`-uniform word representation (`Crown.OddGraphs.matrix_representable_three`).
-/

namespace Crown.Ranks

universe u v w
variable {I : Type u} {V : Type v} {X : Type w}

abbrev InitialRow (I : Type u) := I → Option (Fin 3)
abbrev CompletedRow (I : Type u) := I → Fin 5

variable {ρ σ : InitialRow I} {r : CompletedRow I}

def prescribed (u : Fin 3) : Fin 5 := ⟨u.val + 1, by omega⟩

def completeEntry (a : Option (Fin 3)) (t : Bool) : Fin 5 :=
  match a with
  | none => if t then 4 else 0
  | some u => prescribed u

def complete (ρ : InitialRow I) (t : Bool) : CompletedRow I :=
  fun i => completeEntry (ρ i) t

def Completes (ρ : InitialRow I) (r : CompletedRow I) : Prop :=
  ∀ i, match ρ i with
  | none => r i = 0 ∨ r i = 4
  | some u => r i = prescribed u

def StrictBelow (r s : CompletedRow I) : Prop := ∀ i, r i < s i

def PotentialEntry (a b : Option (Fin 3)) : Prop :=
  ∀ u v : Fin 3, a = some u → b = some v → u < v

def PotentialBelow (ρ σ : InitialRow I) : Prop :=
  ∀ i, PotentialEntry (ρ i) (σ i)

def Fixed (ρ : InitialRow I) : Prop := ∀ i, ρ i ≠ none

def HasStar (ρ : InitialRow I) : Prop := ∃ i, ρ i = none

def OneStar (ρ : InitialRow I) : Prop :=
  ∃ j, ρ j = none ∧ ∀ i, ρ i = none → i = j

def MultiStar (ρ : InitialRow I) : Prop :=
  ∃ i j, i ≠ j ∧ ρ i = none ∧ ρ j = none

theorem complete_completes (ρ : InitialRow I) (t : Bool) :
    Completes ρ (complete ρ t) := by
  intro i
  cases h : ρ i with
  | none => cases t <;> simp [complete, completeEntry, h]
  | some u => simp [complete, completeEntry, h]

/-- The coordinate truth table, including the case of two coincident stars. -/
theorem completeEntry_lt_iff :
    ∀ (a b : Option (Fin 3)) (t u : Bool),
      completeEntry a t < completeEntry b u ↔
        PotentialEntry a b ∧ (a = none → t = false) ∧
          (b = none → u = true) := by
  intro a b t u
  cases a <;> cases b <;> cases t <;> cases u <;>
    simp [completeEntry, PotentialEntry, prescribed, -Fin.val_fin_lt, Fin.lt_def] <;> omega

/-- Strict comparison between uniformly completed rows. -/
theorem strictBelow_complete_iff (ρ σ : InitialRow I) (t u : Bool) :
    StrictBelow (complete ρ t) (complete σ u) ↔
      PotentialBelow ρ σ ∧ (HasStar ρ → t = false) ∧
        (HasStar σ → u = true) := by
  constructor
  · intro h
    refine ⟨fun i => ((completeEntry_lt_iff _ _ _ _).mp (h i)).1, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact ((completeEntry_lt_iff _ _ _ _).mp (h i)).2.1 hi
    · rintro ⟨i, hi⟩
      exact ((completeEntry_lt_iff _ _ _ _).mp (h i)).2.2 hi
  · rintro ⟨h, ht, hu⟩ i
    exact (completeEntry_lt_iff _ _ _ _).mpr
      ⟨h i, fun hi => ht ⟨i, hi⟩, fun hi => hu ⟨i, hi⟩⟩

theorem fixed_not_hasStar (h : Fixed ρ) : ¬ HasStar ρ := by
  rintro ⟨i, hi⟩
  exact h i hi

theorem oneStar_hasStar (h : OneStar ρ) : HasStar ρ := by
  obtain ⟨i, hi, _⟩ := h
  exact ⟨i, hi⟩

/-- A fixed row has a unique completion. -/
theorem fixed_completion_unique (hρ : Fixed ρ) (hr : Completes ρ r) (t : Bool) :
    r = complete ρ t := by
  funext i
  cases hi : ρ i with
  | none => exact False.elim (hρ i hi)
  | some u => simpa [complete, completeEntry, hi] using hr i

/-- Every completion of a one-star row is represented by its Boolean variable. -/
theorem oneStar_completion_coverage (hρ : OneStar ρ) (hr : Completes ρ r) :
    ∃ t : Bool, r = complete ρ t := by
  obtain ⟨j, hj, hu⟩ := hρ
  have hstar : r j = 0 ∨ r j = 4 := by simpa [hj] using hr j
  rcases hstar with hz | hf
  · refine ⟨false, ?_⟩
    funext i
    cases hi : ρ i with
    | none =>
      have hij := hu i hi
      subst i
      simpa [complete, completeEntry, hj] using hz
    | some u => simpa [complete, completeEntry, hi] using hr i
  · refine ⟨true, ?_⟩
    funext i
    cases hi : ρ i with
    | none =>
      have hij := hu i hi
      subst i
      simpa [complete, completeEntry, hj] using hf
    | some u => simpa [complete, completeEntry, hi] using hr i

/-- The first line of the manuscript's Boolean constraint table. -/
theorem fixed_fixed_comparison (hρ : Fixed ρ) (hσ : Fixed σ) (t u : Bool) :
    StrictBelow (complete ρ t) (complete σ u) ↔ PotentialBelow ρ σ := by
  simp [strictBelow_complete_iff, fixed_not_hasStar hρ, fixed_not_hasStar hσ]

/-- The second line of the table: the lower row's star must receive 4. -/
theorem oneStar_fixed_constraint (hρ : OneStar ρ) (hσ : Fixed σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ t = true := by
  have hs := oneStar_hasStar hρ
  simp only [strictBelow_complete_iff, hp, hs, true_implies,
    fixed_not_hasStar hσ, false_implies, and_true, true_and]
  cases t <;> decide

/-- The third line of the table: the upper row's star must receive 0. -/
theorem fixed_oneStar_constraint (hρ : Fixed ρ) (hσ : OneStar σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ u = false := by
  have hs := oneStar_hasStar hσ
  simp only [strictBelow_complete_iff, hp, hs, true_implies,
    fixed_not_hasStar hρ, false_implies, true_and]
  cases u <;> decide

/-- The fourth line of the table, without a distinct-star-coordinate assumption. -/
theorem oneStar_oneStar_constraint (hρ : OneStar ρ) (hσ : OneStar σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ (u = true → t = true) := by
  have hsρ := oneStar_hasStar hρ
  have hsσ := oneStar_hasStar hσ
  simp only [strictBelow_complete_iff, hp, hsρ, hsσ, true_implies, true_and]
  cases t <;> cases u <;> decide

/-- A completed row containing both extremes cannot compare with any row. -/
theorem extremes_incomparable (r : CompletedRow I)
    (hz : ∃ i, r i = 0) (hf : ∃ i, r i = 4) (s : CompletedRow I) :
    ¬ StrictBelow r s ∧ ¬ StrictBelow s r := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := hf
  constructor
  · intro h
    have hlt := h j
    rw [hj] at hlt
    have hb := (s j).isLt
    change 4 < (s j).val at hlt
    omega
  · intro h
    have hlt := h i
    rw [hi] at hlt
    change (s i).val < 0 at hlt
    omega

/-- L09: a row with at least two stars admits a universally incomparable completion. -/
theorem multiStar_completion (ρ : InitialRow I) (h : MultiStar ρ) :
    ∃ r : CompletedRow I, Completes ρ r ∧
      ∀ s : CompletedRow I, ¬ StrictBelow r s ∧ ¬ StrictBelow s r := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := h
  let r : CompletedRow I := fun a =>
    if a = j then 4 else completeEntry (ρ a) false
  refine ⟨r, ?_, ?_⟩
  · intro a
    by_cases ha : a = j
    · subst a
      simp [r, hj]
    · cases he : ρ a with
      | none => simp [r, ha, he, completeEntry]
      | some u => simp [r, ha, he, completeEntry]
  · intro s
    apply extremes_incomparable r
    · exact ⟨i, by simp [r, hij, hi, completeEntry]⟩
    · exact ⟨j, by simp [r]⟩

/-- Four prescribed ranks cannot increase strictly within one coordinate. -/
theorem no_four_prescribed (a b c d : Fin 3) :
    ¬ (a < b ∧ b < c ∧ c < d) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [Fin.lt_def]
  omega

/-- Three strictly increasing prescribed ranks are exactly 1,2,3 in manuscript notation. -/
theorem three_prescribed_values (a b c : Fin 3) (hab : a < b) (hbc : b < c) :
    a.val = 0 ∧ b.val = 1 ∧ c.val = 2 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [Fin.lt_def] at hab hbc
  omega

theorem no_four_nonstar (a b c d : InitialRow I) (i : I)
    (ha : a i ≠ none) (hb : b i ≠ none) (hc : c i ≠ none) (hd : d i ≠ none)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  cases ea : a i with
  | none => exact ha ea
  | some av =>
    cases eb : b i with
    | none => exact hb eb
    | some bv =>
      cases ec : c i with
      | none => exact hc ec
      | some cv =>
        cases ed : d i with
        | none => exact hd ed
        | some dv =>
          exact no_four_prescribed av bv cv dv
            ⟨hab i av bv ea eb, hbc i bv cv eb ec, hcd i cv dv ec ed⟩

/-- At least four coordinates leave one outside any three specified coordinates. -/
theorem coordinate_avoiding_three (hk : 4 ≤ k) (a b c : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b ∨ i = c := by
    intro i
    by_cases ha : i = a
    · exact Or.inl ha
    by_cases hb : i = b
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr (Classical.byContradiction (fun hc => hn ⟨i, ha, hb, hc⟩)))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  have h3 := h ⟨3, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2 h3
  omega

/-- The long-path impossibility used in L13: a fixed row cannot be followed
by three one-star rows in an increasing potential chain when k ≥ 4. -/
theorem no_fixed_three_star_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : Fixed a)
    (hb : OneStar b) (hc : OneStar c) (hd : OneStar d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨id, _, hud⟩ := hd
  obtain ⟨i, hib, hic, hid⟩ := coordinate_avoiding_three hk ib ic id
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h))
    (fun h => hid (hud i h)) hab hbc hcd

/-- The two-intermediate-row impossibility used in L13. -/
theorem no_fixed_two_star_fixed_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : Fixed a)
    (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hib, hic, _⟩ := coordinate_avoiding_three hk ib ic ic
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h)) (hd i) hab hbc hcd

theorem no_three_star_fixed_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : OneStar a)
    (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ia, _, hua⟩ := ha
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hia, hib, hic⟩ := coordinate_avoiding_three hk ia ib ic
  exact no_four_nonstar a b c d i
    (fun h => hia (hua i h)) (fun h => hib (hub i h))
    (fun h => hic (huc i h)) (hd i) hab hbc hcd

/-! The abstract implication-closure argument used by the finite test. -/

/-- Closure of the directly forced-1 variables under directed implications. -/
inductive Forced (one : X → Prop) (edge : X → X → Prop) : X → Prop
  | seed {x} : one x → Forced one edge x
  | step {x y} : Forced one edge x → edge x y → Forced one edge y

def ValidChoice (one zero : X → Prop) (edge : X → X → Prop) (t : X → Bool) : Prop :=
  (∀ x, one x → t x = true) ∧ (∀ x, zero x → t x = false) ∧
    (∀ x y, edge x y → t x = true → t y = true)

theorem forced_true (h : ValidChoice one zero edge t) (hf : Forced one edge x) :
    t x = true := by
  induction hf with
  | seed ho => exact h.1 _ ho
  | step _ he ih => exact h.2.2 _ _ he ih

/-- L11's implication-closure criterion; it holds without a finiteness restriction.
The separate obstruction from a fixed/fixed pair is handled by the rank table. -/
theorem choice_exists_iff (one zero : X → Prop) (edge : X → X → Prop) :
    (∃ t, ValidChoice one zero edge t) ↔
      ¬ ∃ x, Forced one edge x ∧ zero x := by
  classical
  constructor
  · rintro ⟨t, ht⟩ ⟨x, hf, hz⟩
    have htrue := forced_true ht hf
    have hfalse := ht.2.1 x hz
    simp [htrue] at hfalse
  · intro hn
    let t : X → Bool := fun x => decide (Forced one edge x)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro x hx
      exact decide_eq_true (Forced.seed hx)
    · intro x hx
      apply decide_eq_false
      intro hf
      exact hn ⟨x, hf, hx⟩
    · intro x y he hx
      have hf : Forced one edge x := of_decide_eq_true hx
      exact decide_eq_true (Forced.step hf he)

def DirectOne (rows : V → InitialRow I) (b : V) : Prop :=
  OneStar (rows b) ∧ ∃ u, Fixed (rows u) ∧ PotentialBelow (rows b) (rows u)

def DirectZero (rows : V → InitialRow I) (b : V) : Prop :=
  OneStar (rows b) ∧ ∃ l, Fixed (rows l) ∧ PotentialBelow (rows l) (rows b)

def Implies (rows : V → InitialRow I) (b c : V) : Prop :=
  OneStar (rows b) ∧ OneStar (rows c) ∧ PotentialBelow (rows c) (rows b)

/-- With k ≥ 4, every forced variable is direct or one implication from direct. -/
theorem forced_short (hk : 4 ≤ k) (rows : V → InitialRow (Fin k))
    (hf : Forced (DirectOne rows) (Implies rows) b) :
    DirectOne rows b ∨
      (OneStar (rows b) ∧ ∃ c u, OneStar (rows c) ∧ Fixed (rows u) ∧
        PotentialBelow (rows b) (rows c) ∧ PotentialBelow (rows c) (rows u)) := by
  induction hf with
  | seed h => exact Or.inl h
  | @step x y _ he ih =>
    rcases ih with hd | ⟨_, c, u, hc, hu, hxc, hcu⟩
    · obtain ⟨hx, u, hu, hxu⟩ := hd
      exact Or.inr ⟨he.2.1, x, u, hx, hu, he.2.2, hxu⟩
    · exact False.elim (no_three_star_fixed_chain hk (rows y) (rows x)
        (rows c) (rows u) he.2.1 he.1 hc hu he.2.2 hxc hcu)

/-- L12's implication part: a contradictory closure contains a direct conflict. -/
theorem forced_zero_iff_direct (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    (∃ b, Forced (DirectOne rows) (Implies rows) b ∧ DirectZero rows b) ↔
      ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  constructor
  · rintro ⟨b, hf, hz⟩
    rcases forced_short hk rows hf with hd | ⟨hb, c, u, hc, hu, hbc, hcu⟩
    · exact ⟨b, hd, hz⟩
    · obtain ⟨_, l, hl, hlb⟩ := hz
      exact False.elim (no_fixed_two_star_fixed_chain hk (rows l) (rows b)
        (rows c) (rows u) hl hb hc hu hlb hbc hcu)
  · rintro ⟨b, ho, hz⟩
    exact ⟨b, Forced.seed ho, hz⟩

theorem rank_choice_exists_iff (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    (∃ t, ValidChoice (DirectOne rows) (DirectZero rows) (Implies rows) t) ↔
      ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [choice_exists_iff, forced_zero_iff_direct hk rows]

def Feasible (rows : V → InitialRow I) : Prop :=
  ∃ r : V → CompletedRow I, (∀ b, Completes (rows b) (r b)) ∧
    ∀ b c, ¬ StrictBelow (r b) (r c)

/-- With a nonempty coordinate type, including equal row indices in `Feasible`
is equivalent to the manuscript's restriction to distinct vertices. -/
theorem feasible_iff_distinct [Nonempty I] (rows : V → InitialRow I) :
    Feasible rows ↔ ∃ r : V → CompletedRow I,
      (∀ b, Completes (rows b) (r b)) ∧
        ∀ b c, b ≠ c → ¬ StrictBelow (r b) (r c) := by
  constructor
  · rintro ⟨r, hr, hn⟩
    exact ⟨r, hr, fun b c _ => hn b c⟩
  · rintro ⟨r, hr, hn⟩
    refine ⟨r, hr, ?_⟩
    intro b c hlt
    by_cases hbc : b = c
    · subst c
      obtain ⟨i⟩ := ‹Nonempty I›
      exact Nat.lt_irrefl _ (hlt i)
    · exact hn b c hbc hlt

def NoFixedPair (rows : V → InitialRow I) : Prop :=
  ∀ b c, Fixed (rows b) → Fixed (rows c) → ¬ PotentialBelow (rows b) (rows c)

theorem fixed_or_oneStar_of_not_multiStar (ρ : InitialRow I) (h : ¬ MultiStar ρ) :
    Fixed ρ ∨ OneStar ρ := by
  classical
  by_cases hs : HasStar ρ
  · obtain ⟨j, hj⟩ := hs
    refine Or.inr ⟨j, hj, ?_⟩
    intro i hi
    exact Classical.byContradiction (fun hij => h ⟨i, j, hij, hi, hj⟩)
  · exact Or.inl (fun i hi => hs ⟨i, hi⟩)

/-- L09--L11 combined: the rank completion problem is exactly its Boolean system
together with the absence of fixed-pair obstructions. -/
theorem feasible_iff_constraints (rows : V → InitialRow I) :
    Feasible rows ↔ NoFixedPair rows ∧
      ∃ t, ValidChoice (DirectOne rows) (DirectZero rows) (Implies rows) t := by
  classical
  constructor
  · rintro ⟨r, hr, hn⟩
    have hp : NoFixedPair rows := by
      intro b c hb hc hbc
      apply hn b c
      rw [fixed_completion_unique hb (hr b) false,
        fixed_completion_unique hc (hr c) false]
      exact (fixed_fixed_comparison hb hc false false).mpr hbc
    let t : V → Bool := fun b =>
      if h : OneStar (rows b) then
        Classical.choose (oneStar_completion_coverage h (hr b)) else false
    have ht : ∀ b, OneStar (rows b) → r b = complete (rows b) (t b) := by
      intro b hb
      simp only [t, dif_pos hb]
      exact Classical.choose_spec (oneStar_completion_coverage hb (hr b))
    refine ⟨hp, t, ?_, ?_, ?_⟩
    · rintro b ⟨hb, u, hu, hbu⟩
      apply (oneStar_fixed_constraint hb hu hbu (t b) false).mp
      rw [← ht b hb, ← fixed_completion_unique hu (hr u) false]
      exact hn b u
    · rintro b ⟨hb, l, hl, hlb⟩
      apply (fixed_oneStar_constraint hl hb hlb false (t b)).mp
      rw [← fixed_completion_unique hl (hr l) false, ← ht b hb]
      exact hn l b
    · rintro b c ⟨hb, hc, hcb⟩ hbt
      apply (oneStar_oneStar_constraint hc hb hcb (t c) (t b)).mp _ hbt
      rw [← ht c hc, ← ht b hb]
      exact hn c b
  · rintro ⟨hp, t, ht⟩
    let r : V → CompletedRow I := fun b =>
      if h : MultiStar (rows b) then Classical.choose (multiStar_completion (rows b) h)
      else complete (rows b) (t b)
    have hr : ∀ b, Completes (rows b) (r b) := by
      intro b
      by_cases hb : MultiStar (rows b)
      · simpa only [r, dif_pos hb] using
          (Classical.choose_spec (multiStar_completion (rows b) hb)).1
      · simpa only [r, dif_neg hb] using complete_completes (rows b) (t b)
    refine ⟨r, hr, ?_⟩
    intro b c hlt
    by_cases hb : MultiStar (rows b)
    · have hi := (Classical.choose_spec (multiStar_completion (rows b) hb)).2 (r c)
      exact hi.1 (by simpa only [r, dif_pos hb] using hlt)
    by_cases hc : MultiStar (rows c)
    · have hi := (Classical.choose_spec (multiStar_completion (rows c) hc)).2 (r b)
      exact hi.2 (by simpa only [r, dif_pos hc] using hlt)
    have hcomp : StrictBelow (complete (rows b) (t b)) (complete (rows c) (t c)) := by
      simpa only [r, dif_neg hb, dif_neg hc] using hlt
    obtain ⟨hpot, htb, htc⟩ := (strictBelow_complete_iff _ _ _ _).mp hcomp
    rcases fixed_or_oneStar_of_not_multiStar (rows b) hb with hbf | hbs
    · rcases fixed_or_oneStar_of_not_multiStar (rows c) hc with hcf | hcs
      · exact hp b c hbf hcf hpot
      · have hzero := ht.2.1 c ⟨hcs, b, hbf, hpot⟩
        have hone := htc (oneStar_hasStar hcs)
        simp [hzero] at hone
    · have hzero := htb (oneStar_hasStar hbs)
      rcases fixed_or_oneStar_of_not_multiStar (rows c) hc with hcf | hcs
      · have hone := ht.1 b ⟨hbs, c, hcf, hpot⟩
        simp [hzero] at hone
      · have hone := ht.2.2 c b ⟨hcs, hbs, hpot⟩ (htc (oneStar_hasStar hcs))
        simp [hzero] at hone

/-- L12: complete obstruction classification for arbitrary rank families, k ≥ 4. -/
theorem feasible_iff_no_obstructions (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    Feasible rows ↔ NoFixedPair rows ∧
      ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [feasible_iff_constraints, rank_choice_exists_iff hk rows]

/-- The rank pattern in the central row obstruction is forced: off its star,
the lower, central and upper prescribed ranks are exactly 1,2,3. -/
theorem central_triple_values (l c u : InitialRow I) (j : I)
    (hl : Fixed l) (hc : OneStar c) (hu : Fixed u) (hj : c j = none)
    (hlc : PotentialBelow l c) (hcu : PotentialBelow c u) :
    ∀ i, i ≠ j → l i = some 0 ∧ c i = some 1 ∧ u i = some 2 := by
  obtain ⟨j', _, huniq⟩ := hc
  intro i hij
  have hc' : c i ≠ none := fun he => hij ((huniq i he).trans (huniq j hj).symm)
  cases el : l i with
  | none => exact False.elim (hl i el)
  | some lv =>
    cases ec : c i with
    | none => exact False.elim (hc' ec)
    | some cv =>
      cases eu : u i with
      | none => exact False.elim (hu i eu)
      | some uv =>
        obtain ⟨h0, h1, h2⟩ := three_prescribed_values lv cv uv
          (hlc i lv cv el ec) (hcu i cv uv ec eu)
        exact ⟨congrArg some (Fin.ext h0),
          congrArg some (Fin.ext h1), congrArg some (Fin.ext h2)⟩


end Crown.Ranks

namespace Crown.Orders

open scoped BigOperators

variable {V : Type*} [Fintype V]

noncomputable def enumeration : List V := (Finset.univ : Finset V).toList

theorem mem_enumeration (b : V) : b ∈ enumeration (V := V) := by
  simp [enumeration]

theorem enumeration_nodup : (enumeration (V := V)).Nodup := Finset.nodup_toList _

noncomputable def sortByKey {K : Type*} [LinearOrder K] (key : V → K) : List V :=
  (enumeration (V := V)).mergeSort (fun b c => key b ≤ key c)

theorem sortByKey_perm {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Perm enumeration := List.mergeSort_perm _ _

theorem sortByKey_nodup {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Nodup := (sortByKey_perm key).nodup_iff.mpr enumeration_nodup

theorem mem_sortByKey {K : Type*} [LinearOrder K] (key : V → K) (b : V) :
    b ∈ sortByKey key := (sortByKey_perm key).mem_iff.mpr (mem_enumeration b)

theorem sortByKey_pairwise {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Pairwise (fun b c => key b ≤ key c) := by
  let rel : V → V → Prop := fun b c => key b ≤ key c
  let : IsTrans V rel := ⟨fun _ _ _ => le_trans⟩
  let : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  exact List.pairwise_mergeSort' rel enumeration

variable [DecidableEq V]

def Before (l : List V) (b c : V) : Prop := l.idxOf b < l.idxOf c

theorem key_le_of_before {K : Type*} [LinearOrder K] (key : V → K)
    (h : Before (sortByKey key) b c) : key b ≤ key c := by
  have hb := List.idxOf_lt_length_iff.mpr (mem_sortByKey key b)
  have hc := List.idxOf_lt_length_iff.mpr (mem_sortByKey key c)
  have hs := List.pairwise_iff_getElem.mp (sortByKey_pairwise key)
    _ _ hb hc h
  simpa using hs

omit [Fintype V] in
theorem before_or_before (l : List V) (hb : b ∈ l) (_hc : c ∈ l) (hbc : b ≠ c) :
    Before l b c ∨ Before l c b := by
  have hn : l.idxOf b ≠ l.idxOf c := fun h => hbc ((List.idxOf_inj hb).mp h)
  exact lt_or_gt_of_ne hn

variable {k : ℕ}

def rankSum (r : V → Ranks.CompletedRow (Fin k)) (b : V) : ℕ :=
  ∑ i, (r b i).val

noncomputable def firstKey (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) (b : V) :
    ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ) :=
  toLex ((r b z).val, toLex (OrderDual.toDual (rankSum r b), enumeration.idxOf b))

noncomputable def firstOrder (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) : List V :=
  sortByKey (firstKey r z)

noncomputable def laterKey (r : V → Ranks.CompletedRow (Fin k))
    (z i : Fin k) (b : V) : ℕ ×ₗ ℕᵒᵈ :=
  toLex ((r b i).val, OrderDual.toDual ((firstOrder r z).idxOf b))

noncomputable def orders (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) : List V :=
  if i = z then firstOrder r z else sortByKey (laterKey r z i)

theorem orders_nodup (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) :
    (orders r z i).Nodup := by
  unfold orders firstOrder
  split <;> apply sortByKey_nodup

theorem mem_orders (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) (b : V) :
    b ∈ orders r z i := by
  unfold orders firstOrder
  split <;> apply mem_sortByKey

theorem first_key_consequences (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k)
    (h : Before (firstOrder r z) b c) :
    (r b z).val ≤ (r c z).val ∧
      ((r b z).val = (r c z).val → rankSum r c ≤ rankSum r b) := by
  have hh := key_le_of_before (firstKey r z) h
  have hh' := Prod.Lex.toLex_le_toLex'.mp hh
  refine ⟨hh'.1, ?_⟩
  intro he
  have hh'' := Prod.Lex.toLex_le_toLex'.mp (hh'.2 he)
  exact hh''.1

theorem later_key_consequences (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (sortByKey (laterKey r z i)) b c) :
    (r b i).val ≤ (r c i).val ∧
      ((r b i).val = (r c i).val →
        (firstOrder r z).idxOf c ≤ (firstOrder r z).idxOf b) := by
  exact Prod.Lex.toLex_le_toLex'.mp (key_le_of_before (laterKey r z i) h)

theorem coordinate_mono (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (orders r z i) b c) : r b i ≤ r c i := by
  by_cases hi : i = z
  · subst i
    have h' : Before (firstOrder r z) b c := by simpa [orders] using h
    exact (first_key_consequences r z h').1
  · have h' : Before (sortByKey (laterKey r z i)) b c := by
      simpa [orders, hi] using h
    exact (later_key_consequences r z i h').1

/-- Constant relative order in all constructed permutations forces a strict
all-coordinate comparison. The strict sum argument needs a second coordinate. -/
theorem all_before_strict (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (z : Fin k) (h : ∀ i, Before (orders r z i) b c) : Ranks.StrictBelow (r b) (r c) := by
  have hz : Before (firstOrder r z) b c := by simpa [orders] using h z
  have hle : ∀ i, (r b i).val ≤ (r c i).val := fun i => coordinate_mono r z i (h i)
  have hstrict : ∀ i, i ≠ z → (r b i).val < (r c i).val := by
    intro i hi
    have h' : Before (sortByKey (laterKey r z i)) b c := by
      simpa [orders, hi] using h i
    have he := (later_key_consequences r z i h').2
    change (firstOrder r z).idxOf b < (firstOrder r z).idxOf c at hz
    have hneq : (r b i).val ≠ (r c i).val := fun hh => (not_le_of_gt hz) (he hh)
    exact lt_of_le_of_ne (hle i) hneq
  have hzlt : (r b z).val < (r c z).val := by
    have hneq : (r b z).val ≠ (r c z).val := by
      intro he
      have hsumle := (first_key_consequences r z hz).2 he
      have hother : ∃ i : Fin k, i ≠ z := by
        by_cases hz0 : z = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [hz0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hz0⟩
      obtain ⟨i, hi⟩ := hother
      have hsumlt : rankSum r b < rankSum r c :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hstrict i hi⟩
      exact (not_le_of_gt hsumlt) hsumle
    exact lt_of_le_of_ne (hle z) hneq
  intro i
  by_cases hi : i = z
  · simpa [hi] using hzlt
  · exact hstrict i hi

/-- L04: actual permutations, nondecreasing in their own coordinates, with both
relative orders for each distinct pair. -/
theorem coordinate_orders (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (hn : ∀ b c, b ≠ c → ¬ Ranks.StrictBelow (r b) (r c)) :
    ∃ π : Fin k → List V,
      (∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) ∧
      (∀ i b c, Before (π i) b c → r b i ≤ r c i) ∧
      ∀ b c, b ≠ c → (∃ i, Before (π i) b c) ∧ (∃ i, Before (π i) c b) := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  refine ⟨orders r z, fun i => ⟨orders_nodup r z i, mem_orders r z i⟩,
    fun i b c h => coordinate_mono r z i h, ?_⟩
  have hex : ∀ b c, b ≠ c → ∃ i, Before (orders r z i) b c := by
    intro b c hbc
    by_contra! hnone
    have hall : ∀ i, Before (orders r z i) c b := by
      intro i
      exact (before_or_before _ (mem_orders r z i b) (mem_orders r z i c) hbc).resolve_left
        (hnone i)
    exact hn c b (Ne.symm hbc) (all_before_strict hk r z hall)
  intro b c hbc
  exact ⟨hex b c hbc, hex c b (Ne.symm hbc)⟩

/-- A feasible initial rank family supplies all rank and permutation data used
by the block construction, without an extra ordering hypothesis. -/
theorem feasible_coordinate_orders (hk : 2 ≤ k)
    (rows : V → Ranks.InitialRow (Fin k)) (hf : Ranks.Feasible rows) :
    ∃ (r : V → Ranks.CompletedRow (Fin k)) (π : Fin k → List V),
      (∀ b, Ranks.Completes (rows b) (r b)) ∧
      (∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) ∧
      (∀ i b c, Before (π i) b c → r b i ≤ r c i) ∧
      ∀ b c, b ≠ c → (∃ i, Before (π i) b c) ∧ (∃ i, Before (π i) c b) := by
  obtain ⟨r, hr, hn⟩ := hf
  obtain ⟨π, hπ, hm, hb⟩ := coordinate_orders hk r (fun b c _ => hn b c)
  exact ⟨r, π, hr, hπ, hm, hb⟩


end Crown.Orders

/-!
# Uniform word representations

These definitions express the graph invariant used by Colbrook and Drysdale,
*Crown graphs maximise the representation number of bipartite graphs*.
The alternation relation concerns distinct vertices; a uniform representation
uses every vertex with positive multiplicity. Lists and simple graphs use
Mathlib's standard definitions.
-/

namespace Crown

/-- Restrict a word to two letters, retaining their original order. -/
def restrictPair {V : Type*} [DecidableEq V] (w : List V) (a b : V) : List V :=
  w.filter fun x => x = a ∨ x = b

/-- Two letters alternate when their restricted word has unequal neighbours. -/
def Alternates {V : Type*} [DecidableEq V] (w : List V) (a b : V) : Prop :=
  (restrictPair w a b).IsChain (· ≠ ·)

/-- Every letter occurs exactly `k` times. Positivity is supplied by `Represents`. -/
def Uniform {V : Type*} [DecidableEq V] (k : ℕ) (w : List V) : Prop :=
  ∀ v, w.count v = k

/-- A positive uniform representation captures every edge and every nonedge. -/
def Represents {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (w : List V) : Prop :=
  0 < k ∧ Uniform k w ∧ ∀ a b, a ≠ b → (G.Adj a b ↔ Alternates w a b)

/-- A graph has a representation in which every letter occurs `k` times. -/
def KRepresentable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w, Represents G k w

/-- Existence of a positive uniform word representation. -/
def Representable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ k, KRepresentable G k

/-- Least positive uniform multiplicity, or zero for a nonrepresentable graph.
Results using this invariant must establish representability independently. -/
noncomputable def representationNumber {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact if h : Representable G then Nat.find h else 0

/-- The crown has two sides of size `n`, with only equal-index cross edges deleted. -/
def crownGraph (n : ℕ) : SimpleGraph (Bool × Fin n) where
  Adj a b := a.1 ≠ b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Natural-number ceiling of division by four. -/
def quarterCeil (n : ℕ) : ℕ := (n + 3) / 4

/-- Natural-number ceiling of division by two. -/
def halfCeil (n : ℕ) : ℕ := (n + 1) / 2

/-- Exact crown value claimed in the manuscript, including all small orders. -/
def crownValue (n : ℕ) : ℕ :=
  if n ≤ 3 then 2 else if n = 4 then 3 else halfCeil n

end Crown

/-!
# Elementary properties of uniform representations

These lemmas connect positive multiplicity, least multiplicity and word length.
In particular the default zero value for a nonrepresentable graph never supplies
a representation or a spurious positive representation-number conclusion.
-/

namespace Crown

variable {V : Type*} [DecidableEq V]

theorem restrictPair_comm (w : List V) (a b : V) :
    restrictPair w a b = restrictPair w b a := by
  simp [restrictPair, or_comm]

theorem alternates_comm (w : List V) (a b : V) :
    Alternates w a b ↔ Alternates w b a := by
  rw [Alternates, Alternates, restrictPair_comm]

theorem kRepresentable_pos {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) : 0 < k := by
  obtain ⟨w, hw⟩ := h
  exact hw.1

theorem representationNumber_spec {G : SimpleGraph V} (h : Representable G) :
    KRepresentable G (representationNumber G) := by
  classical
  simpa [representationNumber, h] using Nat.find_spec h

theorem representationNumber_pos {G : SimpleGraph V} (h : Representable G) :
    0 < representationNumber G :=
  kRepresentable_pos (representationNumber_spec h)

theorem representationNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) : representationNumber G ≤ k := by
  classical
  have hex : Representable G := ⟨k, h⟩
  simpa [representationNumber, hex] using Nat.find_min' hex h

theorem representationNumber_eq_zero_iff {G : SimpleGraph V} :
    representationNumber G = 0 ↔ ¬Representable G := by
  classical
  constructor
  · intro hz hr
    have := representationNumber_pos hr
    omega
  · intro hr
    simp [representationNumber, hr]

theorem sum_counts [Fintype V] (w : List V) :
    (∑ v : V, w.count v) = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem uniform_length [Fintype V] {k : ℕ} {w : List V}
    (h : Uniform k w) : w.length = Fintype.card V * k := by
  calc
    w.length = ∑ v : V, w.count v := (sum_counts w).symm
    _ = ∑ _v : V, k := Finset.sum_congr rfl (fun v _ => h v)
    _ = Fintype.card V * k := by simp

theorem restrictPair_append (u w : List V) (a b : V) :
    restrictPair (u ++ w) a b = restrictPair u a b ++ restrictPair w a b := by
  simp [restrictPair]

theorem restrictPair_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    restrictPair (w.map f) (f a) (f b) = (restrictPair w a b).map f := by
  unfold restrictPair
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = a ∨ x = b <;> simp [hf.eq_iff, hx] <;>
      simpa only [Bool.decide_or] using ih

theorem alternates_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    Alternates (w.map f) (f a) (f b) ↔ Alternates w a b := by
  simp only [Alternates, restrictPair_map f hf, List.isChain_map, hf.ne_iff]

theorem isChain_of_sublist_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hc : List.IsChain R l₂) (h : l₁ <:+: l₂) : List.IsChain R l₁ := by
  rcases h with ⟨s, t, rfl⟩
  exact ((List.isChain_append.mp hc).1 |> List.isChain_append.mp).2.1

/-- A repeated letter inside a restricted word prevents alternation. -/
theorem not_alternates_of_repeat {w : List V} {a b x : V}
    (h : [x, x] <:+: restrictPair w a b) : ¬Alternates w a b := by
  intro hc
  have hx := isChain_of_sublist_append hc h
  simp at hx

/-- A representing word transports along an equivalence of labelled graphs. -/
theorem represents_equiv {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b)
    {k : ℕ} {w : List V} (h : Represents G k w) :
    Represents H k (w.map e) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    simpa only [List.count_map_of_injective w e e.injective] using h.2.1 u
  · intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [he, alternates_map e e.injective]
    exact h.2.2 a b (fun hh => hab (congrArg e hh))


/-- Deletion of all letters outside a vertex predicate, with the retained
letters regarded as vertices of the induced graph. -/
def restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) : List {v // p v} :=
  w.filterMap fun v => if h : p v then some ⟨v, h⟩ else none

omit [DecidableEq V] in
theorem map_restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) :
    (restrictVertices p w).map Subtype.val = w.filter (fun v => decide (p v)) := by
  unfold restrictVertices
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : p x <;> simpa [hx] using ih

theorem restrictPair_filter (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : V) (ha : p a) (hb : p b) :
    restrictPair (w.filter fun v => decide (p v)) a b = restrictPair w a b := by
  unfold restrictPair
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hx : x = a ∨ x = b
  · have hp : p x := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    simp [hx, hp]
  · simp [hx]

theorem alternates_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : {v // p v}) :
    Alternates (restrictVertices p w) a b ↔ Alternates w a.val b.val := by
  rw [← alternates_map Subtype.val Subtype.val_injective, map_restrictVertices]
  simp only [Alternates, restrictPair_filter p w a.val b.val a.property b.property]

theorem count_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a : {v // p v}) : (restrictVertices p w).count a = w.count a.val := by
  rw [← List.count_map_of_injective (restrictVertices p w) Subtype.val
    Subtype.val_injective, map_restrictVertices]
  exact List.count_filter (by simp [a.property])

/-- Induced-subgraph deletion preserves the same positive multiplicity. -/
theorem represents_induce {G : SimpleGraph V} {k : ℕ} {w : List V}
    (h : Represents G k w) (p : V → Prop) [DecidablePred p] :
    Represents (G.induce {v | p v}) k (restrictVertices p w) := by
  refine ⟨h.1, fun a => ?_, fun a b hab => ?_⟩
  · have ha := (count_restrictVertices p w a).trans (h.2.1 a.val)
    have hcount : @List.count _ instBEqOfDecidableEq a (restrictVertices p w) =
        @List.count _ Subtype.instBEq a (restrictVertices p w) := by
      apply List.countP_congr
      intro x _
      simp only [beq_iff_eq]
    exact hcount.trans ha
  · rw [alternates_restrictVertices]
    exact h.2.2 a.val b.val (fun he => hab (Subtype.ext he))

theorem kRepresentable_induce {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) (p : V → Prop) [DecidablePred p] :
    KRepresentable (G.induce {v | p v}) k := by
  obtain ⟨w, hw⟩ := h
  exact ⟨restrictVertices p w, represents_induce hw p⟩


/-- Multiplicity one forces every distinct pair to be adjacent. -/
theorem one_uniform_complete {G : SimpleGraph V} (h : KRepresentable G 1) :
    ∀ a b, a ≠ b → G.Adj a b := by
  obtain ⟨w, hw⟩ := h
  have hnd : w.Nodup := List.nodup_iff_count.mpr (fun a => by rw [hw.2.1 a])
  intro a b hab
  apply (hw.2.2 a b hab).mpr
  exact (hnd.filter _).isChain

theorem two_le_representationNumber_of_nonedge {G : SimpleGraph V}
    (hr : Representable G) {a b : V} (hab : a ≠ b) (hn : ¬G.Adj a b) :
    2 ≤ representationNumber G := by
  have hp := representationNumber_pos hr
  have hs := representationNumber_spec hr
  by_contra h
  have he : representationNumber G = 1 := by omega
  rw [he] at hs
  exact hn (one_uniform_complete hs a b hab)


/-- A representation of a larger graph restricts along any induced embedding. -/
theorem kRepresentable_of_inducedEmbedding {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (he : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) {k : ℕ}
    (h : KRepresentable H k) : KRepresentable G k := by
  classical
  obtain ⟨w, hw⟩ := kRepresentable_induce h (fun v => v ∈ Set.range f)
  let e : V ≃ Set.range f := Equiv.ofInjective f f.injective
  refine ⟨w.map e.symm, represents_equiv e.symm ?_ hw⟩
  intro a b
  have ha : f (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have hb : f (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  simpa only [SimpleGraph.induce_adj, ha, hb] using he (e.symm a) (e.symm b)


/-- The least multiplicity gives the least length among all positive uniform
representations, with an attaining word. -/
theorem minimum_uniform_length [Fintype V] {G : SimpleGraph V}
    (hr : Representable G) :
    ∃ w, Represents G (representationNumber G) w ∧
      w.length = Fintype.card V * representationNumber G ∧
      ∀ k u, Represents G k u → w.length ≤ u.length := by
  obtain ⟨w, hw⟩ := representationNumber_spec hr
  refine ⟨w, hw, uniform_length hw.2.1, ?_⟩
  intro k u hu
  rw [uniform_length hw.2.1, uniform_length hu.2.1]
  exact Nat.mul_le_mul_left _ (representationNumber_le ⟨u, hu⟩)


end Crown

/-!
# The explicit five-gap word

The alphabet is the disjoint union of the paired part `Fin k × Bool` and
the other vertex part `B`.  Boolean `false` labels x and `true` labels y.
The definitions below are literally the words W_i, D_i and their concatenation
from equations (2.3)--(2.4) of the Colbrook–Drysdale manuscript, with zero-based
indices. The construction adapts the method of Mozhui and Krishna, Section 2,
*On the conjecture of the representation number of bipartite graphs*
(arXiv:2506.01057v1), as developed in that manuscript.
-/

namespace Crown.Blocks

open scoped BigOperators

variable {k : ℕ} {B : Type*} [DecidableEq B]

abbrev Alphabet (k : ℕ) (B : Type*) := Sum (Fin k × Bool) B

-- Use the equality test chosen by `Crown.Uniform`, including on the sum type.
local instance : BEq (Alphabet k B) := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq (Alphabet k B) where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

def x (i : Fin k) : Alphabet k B := Sum.inl (i, false)
def y (i : Fin k) : Alphabet k B := Sum.inl (i, true)

def gap (rank : B → Fin 5) (π : List B) (j : Fin 5) : List (Alphabet k B) :=
  (π.filter fun b => rank b = j).map Sum.inr

def block (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    List (Alphabet k B) :=
  gap (fun b => r b i) (π i) 0 ++ [x i] ++
  gap (fun b => r b i) (π i) 1 ++ [y i] ++
  gap (fun b => r b i) (π i) 2 ++ [x i] ++
  gap (fun b => r b i) (π i) 3 ++ [y i] ++
  gap (fun b => r b i) (π i) 4

def retained (i : Fin k) : List (Fin k) :=
  (List.finRange k).filter fun j => j ≠ i ∧ j ≠ finRotate k i

def separator (i : Fin k) : List (Alphabet k B) :=
  (retained i).map y ++ (retained i).map x

def word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) :
    List (Alphabet k B) :=
  (List.finRange k).flatMap fun i => block r π i ++ separator i

theorem count_gap_left (rank : B → Fin 5) (π : List B) (j : Fin 5)
    (a : Fin k × Bool) : (gap rank π j).count (Sum.inl a) = 0 := by
  simp [gap, List.count_eq_zero]

theorem count_gap_right (rank : B → Fin 5) (π : List B) (j : Fin 5) (b : B) :
    (gap rank π j : List (Alphabet k B)).count (Sum.inr b) =
      if rank b = j then π.count b else 0 := by
  rw [gap, List.count_map_of_injective _ Sum.inr Sum.inr_injective]
  by_cases h : rank b = j
  · simp [h]
  · simp [h, List.count_eq_zero]

theorem count_block_left (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (block r π i).count (Sum.inl (j, side)) = if j = i then 2 else 0 := by
  simp only [block, List.count_append, count_gap_left]
  by_cases h : j = i
  · subst j
    cases side <;> simp [x, y]
  · cases side <;> simp [x, y, h, Ne.symm h]

theorem count_block_right (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (b : B) : (block r π i).count (Sum.inr b) = (π i).count b := by
  have hb : r b i = 0 ∨ r b i = 1 ∨ r b i = 2 ∨ r b i = 3 ∨ r b i = 4 := by
    have hv := (r b i).isLt
    simp only [Fin.ext_iff]
    omega
  rcases hb with hb | hb | hb | hb | hb <;>
    simp [block, x, y, count_gap_right, hb]

theorem count_side_list (is : List (Fin k)) (a b : Bool) (j : Fin k) :
    (is.map (fun i => Sum.inl (i, a) : Fin k → Alphabet k B)).count (Sum.inl (j, b)) =
      if a = b then is.count j else 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    cases a <;> cases b <;> simp [ih, List.count_cons]

theorem count_retained (i j : Fin k) :
    (retained i).count j = if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  simp only [retained]
  split_ifs with h
  · rw [List.count_filter (by simpa only [decide_eq_true_eq] using h), List.count_finRange]
  · apply List.count_eq_zero.mpr
    simpa only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using h

theorem count_separator_left (i j : Fin k) (side : Bool) :
    (separator i : List (Alphabet k B)).count (Sum.inl (j, side)) =
      if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  rw [separator, List.count_append]
  change ((retained i).map (fun j => Sum.inl (j, true) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) +
    ((retained i).map (fun j => Sum.inl (j, false) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) = _
  rw [count_side_list, count_side_list]
  cases side <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
    zero_add, add_zero, count_retained]

theorem count_separator_right (i : Fin k) (b : B) :
    (separator i : List (Alphabet k B)).count (Sum.inr b) = 0 := by
  simp [separator, x, y, List.count_eq_zero]

theorem rotate_ne (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  cases k with
  | zero => omega
  | succ n =>
    intro h
    have hv := congrArg Fin.val h
    rw [coe_finRotate] at hv
    split_ifs at hv with hi
    · simp [hi] at hv
      omega
    · omega

theorem count_block_separator_balance (hk : 2 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (block r π i ++ separator i).count (Sum.inl (j, side)) +
      (if j = finRotate k i then 1 else 0) = 1 + (if j = i then 1 else 0) := by
  have hi := rotate_ne hk i
  simp only [List.count_append, count_block_left, count_separator_left]
  by_cases hji : j = i <;> by_cases hjr : j = finRotate k i <;>
    simp_all

theorem count_word_eq_sum (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a : Alphabet k B) :
    (word r π).count a = ∑ i : Fin k, (block r π i ++ separator i).count a := by
  rw [word, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange k)]
  simp

/-- Each letter has exactly k occurrences in the displayed construction.
Uniformity already holds for k = 2; the representation proof requires k ≥ 3. -/
theorem word_uniform (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k))
    (π : Fin k → List B) (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) :
    Crown.Uniform k (word r π) := by
  intro a
  rw [count_word_eq_sum]
  cases a with
  | inr b =>
    have hc : ∀ i, (block r π i ++ separator i).count (Sum.inr b) = 1 := by
      intro i
      simp only [List.count_append, count_block_right, count_separator_right, Nat.add_zero]
      exact List.count_eq_one_of_mem (hπ i).1 ((hπ i).2 b)
    simp [hc]
  | inl a =>
    obtain ⟨j, side⟩ := a
    have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => count_block_separator_balance hk r π i j side)
    have hr : (∑ i : Fin k, if j = finRotate k i then 1 else 0) = 1 := by
      rw [Equiv.sum_comp (finRotate k) (fun i => if j = i then (1 : ℕ) else 0)]
      simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hr] at hs
    have hone : (∑ _i : Fin k, (1 : ℕ)) = k := by simp
    have hj : (∑ i : Fin k, if j = i then (1 : ℕ) else 0) = 1 := by simp
    rw [hone, hj] at hs
    omega

theorem restrictPair_cons (d : B) (l : List B) (b c : B) :
    Crown.restrictPair (d :: l) b c =
      if d = b ∨ d = c then d :: Crown.restrictPair l b c else Crown.restrictPair l b c := by
  simp [Crown.restrictPair, List.filter_cons]

theorem restrictPair_of_not_mem_left (l : List B) (b c : B) (hb : b ∉ l) :
    Crown.restrictPair l b c = l.filter (fun x => x = c) := by
  apply List.filter_congr
  intro d hd
  have hdb : d ≠ b := fun he => hb (he ▸ hd)
  simp [hdb]

/-- Restriction of a permutation to two distinct letters remembers their relative order. -/
theorem restrictPair_permutation (l : List B) (hn : l.Nodup) (b c : B)
    (hb : b ∈ l) (hc : c ∈ l) (hbc : b ≠ c) :
    Crown.restrictPair l b c = if l.idxOf b < l.idxOf c then [b, c] else [c, b] := by
  induction l with
  | nil => simp at hb
  | cons d l ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hdb : d = b
    · subst d
      have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left (Ne.symm hbc)
      have ht : Crown.restrictPair l b c = [c] := by
        rw [restrictPair_of_not_mem_left l b c hn'.1, List.filter_eq,
          List.count_eq_one_of_mem hn'.2 hcl]
        rfl
      simp [restrictPair_cons, ht, hbc]
    by_cases hdc : d = c
    · subst d
      have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left hbc
      have ht : Crown.restrictPair l b c = [b] := by
        rw [Crown.restrictPair_comm, restrictPair_of_not_mem_left l c b hn'.1,
          List.filter_eq, List.count_eq_one_of_mem hn'.2 hbl]
        rfl
      simp [restrictPair_cons, ht, hbc.symm]
    · have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hdb)
      have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left (Ne.symm hdc)
      have hh := ih hn'.2 hbl hcl
      simpa [restrictPair_cons, Orders.Before, List.idxOf_cons, hdb, hdc,
        Ne.symm hdb, Ne.symm hdc] using hh

def buckets (rank : B → Fin 5) (l : List B) : List B :=
  l.filter (fun b => rank b = 0) ++ l.filter (fun b => rank b = 1) ++
    l.filter (fun b => rank b = 2) ++ l.filter (fun b => rank b = 3) ++
      l.filter (fun b => rank b = 4)

omit [DecidableEq B] in
/-- Nondecreasing ranks make the five rank classes consecutive subwords. -/
theorem buckets_eq (rank : B → Fin 5) (l : List B)
    (hs : l.Pairwise (fun b c => rank b ≤ rank c)) : buckets rank l = l := by
  induction l with
  | nil => simp [buckets]
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := List.pairwise_cons.mp hs
    have hz : ∀ j : Fin 5, j < rank d → l.filter (fun b => rank b = j) = [] := by
      intro j hj
      apply List.filter_eq_nil_iff.mpr
      intro b hb he
      have he' : rank b = j := of_decide_eq_true he
      have hh := hd b hb
      rw [he'] at hh
      exact (not_le_of_gt hj) hh
    have hi := ih hl
    have hr : rank d = 0 ∨ rank d = 1 ∨ rank d = 2 ∨ rank d = 3 ∨ rank d = 4 := by
      have hv := (rank d).isLt
      simp only [Fin.ext_iff]
      omega
    conv_rhs => rw [← hi]
    rcases hr with hr | hr | hr | hr | hr <;>
      simp [buckets, hr, hz]

theorem pairwise_of_before (l : List B) (hn : l.Nodup) (rank : B → Fin 5)
    (hm : ∀ b c, Orders.Before l b c → rank b ≤ rank c) :
    l.Pairwise (fun b c => rank b ≤ rank c) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  apply hm
  simpa only [Orders.Before, hn.idxOf_getElem i hi, hn.idxOf_getElem j hj] using hij

def rightProjection (w : List (Alphabet k B)) : List B := w.filterMap Sum.getRight?

omit [DecidableEq B] in
theorem rightProjection_block (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (hs : (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    rightProjection (block r π i) = π i := by
  simpa [rightProjection, block, gap, x, y, List.filterMap_map, List.filterMap_cons,
    Sum.getRight?, Function.comp_def,
    buckets] using buckets_eq (fun b => r b i) (π i) hs

omit [DecidableEq B] in
theorem rightProjection_separator (i : Fin k) :
    rightProjection (separator i : List (Alphabet k B)) = [] := by
  simp [rightProjection, separator, x, y, List.filterMap_map, Function.comp_def]

omit [DecidableEq B] in
theorem rightProjection_word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    rightProjection (word r π) = (List.finRange k).flatMap π := by
  simp only [rightProjection, word, List.filterMap_flatMap]
  apply List.flatMap_congr
  intro i _
  change rightProjection (block r π i ++ separator i) = π i
  simp only [rightProjection, List.filterMap_append]
  change rightProjection (block r π i) ++ rightProjection (separator i) = π i
  rw [rightProjection_block r π i (hs i), rightProjection_separator, List.append_nil]

theorem restrictPair_rightProjection (w : List (Alphabet k B)) (b c : B) :
    Crown.restrictPair w (Sum.inr b) (Sum.inr c) =
      (Crown.restrictPair (rightProjection w) b c).map Sum.inr := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl a => simpa [Crown.restrictPair, rightProjection, List.filterMap_cons] using ih
    | inr a =>
      by_cases h : a = b ∨ a = c <;>
        simp [Crown.restrictPair, rightProjection, h] at ih ⊢ <;> exact ih

omit [DecidableEq B] in
theorem block_infix_word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : block r π i <:+: word r π := by
  obtain ⟨as, bs, he⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  refine ⟨as.flatMap (fun j => block r π j ++ separator j),
    separator i ++ bs.flatMap (fun j => block r π j ++ separator j), ?_⟩
  simp [word, he, List.flatMap_append, List.append_assoc]

theorem restrict_gap_left_pair (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a b : Fin k × Bool) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inl b) = [] := by
  simp [Crown.restrictPair, gap, List.filter_map, Function.comp_def]

theorem different_pair_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (s t : Bool) (hij : i ≠ j) :
    ¬ Crown.Alternates (word r π) (Sum.inl (i, s)) (Sum.inl (j, t)) := by
  have hr : Crown.restrictPair (block r π i) (Sum.inl (i, s)) (Sum.inl (j, t)) =
      [Sum.inl (i, s), Sum.inl (i, s)] := by
    simp only [block, Crown.restrictPair_append, restrict_gap_left_pair]
    cases s <;> cases t <;>
      simp [Crown.restrictPair, x, y, hij]
  apply Crown.not_alternates_of_repeat (x := Sum.inl (i, s))
  rw [← hr]
  exact List.IsInfix.filter _ (block_infix_word r π i)

def pairChunk (b c : B) (t : Bool) : List B := if t then [b, c] else [c, b]

omit [DecidableEq B] in
theorem pairChunk_front_eq (b c : B) (s t : Bool) (w : List B)
    (hc : (pairChunk b c s ++ pairChunk b c t ++ w).IsChain (· ≠ ·)) : s = t := by
  cases s <;> cases t <;> first | rfl | simp [pairChunk, List.isChain_cons_cons] at hc

omit [DecidableEq B] in
theorem pairChunks_same_head (b c : B) (t : Bool) (ts : List Bool)
    (hc : (pairChunk b c t ++ ts.flatMap (pairChunk b c)).IsChain (· ≠ ·)) :
    ∀ u ∈ ts, u = t := by
  induction ts generalizing t with
  | nil => simp
  | cons s ts ih =>
    have he : t = s := pairChunk_front_eq b c t s (ts.flatMap (pairChunk b c))
      (by simpa only [List.flatMap_cons, List.append_assoc] using hc)
    have ht : (pairChunk b c s ++ ts.flatMap (pairChunk b c)).IsChain (· ≠ ·) := by
      cases t <;> exact hc.tail.tail
    intro u hu
    rcases List.mem_cons.mp hu with hus | hu
    · exact hus.trans he.symm
    · exact (ih s ht u hu).trans he.symm

omit [DecidableEq B] in
theorem pairChunks_nonchain (b c : B) (ts : List Bool)
    (hf : false ∈ ts) (ht : true ∈ ts) :
    ¬ (ts.flatMap (pairChunk b c)).IsChain (· ≠ ·) := by
  intro hc
  cases ts with
  | nil => simp at hf
  | cons s ts =>
    have hh := pairChunks_same_head b c s ts hc
    cases s with
    | false => exact Bool.noConfusion (hh true (by simpa using ht))
    | true => exact Bool.noConfusion (hh false (by simpa using hf))

theorem permutations_nonedge (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates ((List.finRange k).flatMap π) b c := by
  let ts : List Bool := (List.finRange k).map fun i => decide ((π i).idxOf b < (π i).idxOf c)
  have hrestrict : Crown.restrictPair ((List.finRange k).flatMap π) b c =
      ts.flatMap (pairChunk b c) := by
    simp only [Crown.restrictPair, List.filter_flatMap, ts, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    simpa only [Crown.restrictPair, pairChunk, decide_eq_true_eq] using
      restrictPair_permutation (π i) (hπ i).1 b c ((hπ i).2 b) ((hπ i).2 c) hbc
  have htrue : true ∈ ts := by
    obtain ⟨i, hi⟩ := hf
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, decide_eq_true hi⟩
  have hfalse : false ∈ ts := by
    obtain ⟨i, hi⟩ := hr
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, decide_eq_false (not_lt_of_gt hi)⟩
  unfold Crown.Alternates
  rw [hrestrict]
  exact pairChunks_nonchain b c ts hfalse htrue

theorem right_pair_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates (word r π) (Sum.inr b) (Sum.inr c) := by
  have hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i) :=
    fun i => pairwise_of_before (π i) (hπ i).1 (fun b => r b i) (hm i)
  unfold Crown.Alternates
  rw [restrictPair_rightProjection, rightProjection_word r π hs, List.isChain_map]
  simpa only [Sum.inr.injEq, ne_eq, Crown.Alternates] using permutations_nonedge π hπ b c hbc hf hr

theorem restrict_block_same_pair (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) : Crown.restrictPair (block r π j) (x i) (y i) =
      if j = i then [x i, y i, x i, y i] else [] := by
  simp only [block, x, y, Crown.restrictPair_append, restrict_gap_left_pair]
  by_cases h : j = i
  · subst j
    simp [Crown.restrictPair]
  · simp [Crown.restrictPair, h]

theorem restrict_side_list (js : List (Fin k)) (side : Bool) (i : Fin k) :
    Crown.restrictPair (js.map (fun j => Sum.inl (j, side) : Fin k → Alphabet k B))
      (x i) (y i) = List.replicate (js.count i) (Sum.inl (i, side)) := by
  cases side <;>
    simp [Crown.restrictPair, x, y, List.filter_map, Function.comp_def,
      List.filter_eq, List.map_replicate]

theorem restrict_separator_same_pair (i j : Fin k) :
    Crown.restrictPair (separator j : List (Alphabet k B)) (x i) (y i) =
      if i ≠ j ∧ i ≠ finRotate k j then [y i, x i] else [] := by
  rw [separator, Crown.restrictPair_append]
  change Crown.restrictPair ((retained j).map (fun j => Sum.inl (j, true))) (x i) (y i) ++
    Crown.restrictPair ((retained j).map (fun j => Sum.inl (j, false))) (x i) (y i) = _
  rw [restrict_side_list, restrict_side_list, count_retained]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, x, y, -finRotate_apply]

def pairTokens (i j : Fin k) : List Bool :=
  (if j = i then [true, true] else []) ++
    if i ≠ j ∧ i ≠ finRotate k j then [false] else []

theorem restrict_word_same_pair (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : Crown.restrictPair (word r π) (x i) (y i) =
      ((List.finRange k).flatMap (pairTokens i)).flatMap (pairChunk (x i : Alphabet k B) (y i)) := by
  simp only [word, Crown.restrictPair, List.filter_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _
  change Crown.restrictPair (block r π j ++ separator j) (x i) (y i) = _
  rw [Crown.restrictPair_append, restrict_block_same_pair, restrict_separator_same_pair]
  by_cases hj : j = i <;> by_cases hi : i ≠ j ∧ i ≠ finRotate k j <;>
    simp [pairTokens, pairChunk, hj, hi, -finRotate_apply]

theorem coordinate_avoiding_two (hk : 3 ≤ k) (a b : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b := by
    intro i
    by_cases ha : i = a
    · exact Or.inl ha
    exact Or.inr (Classical.byContradiction (fun hb => hn ⟨i, ha, hb⟩))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2
  omega

theorem same_pair_nonedge (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    ¬ Crown.Alternates (word r π) (x i) (y i) := by
  have ht : true ∈ (List.finRange k).flatMap (pairTokens i) := by
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [pairTokens]⟩
  have hf : false ∈ (List.finRange k).flatMap (pairTokens i) := by
    obtain ⟨j, hji, hjr⟩ := coordinate_avoiding_two hk i ((finRotate k).symm i)
    have hir : i ≠ finRotate k j := by
      intro he
      apply hjr
      rw [he, Equiv.symm_apply_apply]
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      by simp [pairTokens, hji, Ne.symm hji, hir, -finRotate_apply]⟩
  unfold Crown.Alternates
  rw [restrict_word_same_pair]
  exact pairChunks_nonchain (x i) (y i) _ hf ht

def RankAdjacent (q : Fin 5) (side : Bool) : Prop :=
  if side then q = 2 ∨ q = 3 else q = 1 ∨ q = 2

def beforeCount (q : Fin 5) (side : Bool) : ℕ :=
  (q.val + if side then 0 else 1) / 2

def crossLocal (q : Fin 5) (side : Bool) (a b : Alphabet k B) : List (Alphabet k B) :=
  List.replicate (beforeCount q side) a ++ [b] ++
    List.replicate (2 - beforeCount q side) a

theorem rank_cases (q : Fin 5) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by
  have hq := q.isLt
  simp only [Fin.ext_iff]
  omega

omit [DecidableEq B] in
theorem crossLocal_edge (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : RankAdjacent q side) : crossLocal q side a b = [a, b, a] := by
  rcases rank_cases q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, crossLocal, beforeCount] at h ⊢

omit [DecidableEq B] in
theorem crossLocal_nonedge (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : ¬ RankAdjacent q side) : ¬ (crossLocal q side a b).IsChain (· ≠ ·) := by
  rcases rank_cases q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, crossLocal, beforeCount, List.isChain_cons_cons] at h ⊢

theorem restrict_gap_cross (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a : Fin k × Bool) (b : B) (hb : π.count b = 1) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inr b) =
      if rank b = q then [Sum.inr b] else [] := by
  rw [restrictPair_of_not_mem_left _ _ _ (by simp [gap]), List.filter_eq, count_gap_right]
  by_cases h : rank b = q <;> simp [h, hb]

theorem restrict_block_cross (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1) :
    Crown.restrictPair (block r π j) (Sum.inl (i, side)) (Sum.inr b) =
      if j = i then crossLocal (r b i) side (Sum.inl (i, side)) (Sum.inr b)
      else [Sum.inr b] := by
  simp only [block, Crown.restrictPair_append, restrict_gap_cross _ _ _ _ _ hb]
  by_cases hji : j = i
  · subst j
    rcases rank_cases (r b i) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, crossLocal, beforeCount]
  · rcases rank_cases (r b j) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, hji]

theorem restrict_separator_cross (i j : Fin k) (side : Bool) (b : B) :
    Crown.restrictPair (separator j : List (Alphabet k B)) (Sum.inl (i, side)) (Sum.inr b) =
      if i ≠ j ∧ i ≠ finRotate k j then [Sum.inl (i, side)] else [] := by
  rw [Crown.restrictPair_comm, restrictPair_of_not_mem_left _ _ _
    (by simp [separator, x, y]), List.filter_eq, count_separator_left]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, -finRotate_apply]

theorem cross_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : (π i).count b = 1)
    (hn : ¬ RankAdjacent (r b i) side) :
    ¬ Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) := by
  intro hc
  have hi := List.IsInfix.filter
    (fun a => decide (a = Sum.inl (i, side) ∨ a = Sum.inr b)) (block_infix_word r π i)
  have hlocal := Crown.isChain_of_sublist_append hc hi
  change (Crown.restrictPair (block r π i) (Sum.inl (i, side)) (Sum.inr b)).IsChain (· ≠ ·) at hlocal
  rw [restrict_block_cross r π i i side b hb, if_pos rfl] at hlocal
  exact crossLocal_nonedge (r b i) side (Sum.inl (i, side)) (Sum.inr b) hn hlocal

def edgeCell (a b : Alphabet k B) (i j : Fin k) : List (Alphabet k B) :=
  if j = i then [a, b, a] else if i = finRotate k j then [b] else [b, a]

omit [DecidableEq B] in
theorem edgeCell_nonempty (a b : Alphabet k B) (i j : Fin k) : edgeCell a b i j ≠ [] := by
  unfold edgeCell
  split_ifs <;> simp

omit [DecidableEq B] in
theorem edgeCell_chain (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    (edgeCell a b i j).IsChain (· ≠ ·) := by
  unfold edgeCell
  split_ifs <;> simp [List.isChain_cons_cons, hab, Ne.symm hab]

omit [DecidableEq B] in
theorem edgeCell_boundary (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    ∀ u ∈ (edgeCell a b i j).getLast?, ∀ v ∈ (edgeCell a b i (finRotate k j)).head?, u ≠ v := by
  by_cases hji : j = i
  · subst j
    have hi := rotate_ne hk i
    simp only [edgeCell, if_neg hi]
    split_ifs <;> simp [hab]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := Ne.symm (rotate_ne hk j)
      simp [edgeCell, hir, hjr, Ne.symm hab, -finRotate_apply]
    · simp only [edgeCell, if_neg hji, if_neg hir, if_neg (Ne.symm hir)]
      split_ifs <;> simp [hab]

theorem finRange_successor_chain (k : ℕ) :
    (List.finRange k).IsChain (fun i j => j = finRotate k i) := by
  apply List.isChain_iff_getElem.mpr
  intro n hn
  simp only [List.length_finRange] at hn
  simp only [List.getElem_finRange]
  cases k with
  | zero => omega
  | succ m => exact (finRotate_of_lt (by omega : n < m)).symm

omit [DecidableEq B] in
theorem edgeCells_chain (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i : Fin k) :
    ((List.finRange k).flatMap (edgeCell a b i)).IsChain (· ≠ ·) := by
  rw [List.flatMap_def]
  apply (List.isChain_flatten ?_).mpr
  · refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      exact edgeCell_chain a b hab i j
    · rw [List.isChain_map]
      apply (finRange_successor_chain k).imp
      intro j l he
      subst l
      exact edgeCell_boundary hk a b hab i j
  · intro he
    obtain ⟨j, _, hj⟩ := List.mem_map.mp he
    exact edgeCell_nonempty a b i j hj

theorem restrict_cell_edge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.restrictPair (block r π j ++ separator j) (Sum.inl (i, side)) (Sum.inr b) =
      edgeCell (Sum.inl (i, side)) (Sum.inr b) i j := by
  rw [Crown.restrictPair_append, restrict_block_cross r π i j side b hb,
    restrict_separator_cross]
  by_cases hji : j = i
  · subst j
    simp [edgeCell, crossLocal_edge _ _ _ _ he]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := fun hh => hji (hh.trans hir.symm)
      simp [edgeCell, hir, hjr, -finRotate_apply]
    · simp [edgeCell, hji, Ne.symm hji, hir, -finRotate_apply]

theorem cross_edge (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) := by
  have hw : Crown.restrictPair (word r π) (Sum.inl (i, side)) (Sum.inr b) =
      (List.finRange k).flatMap (edgeCell (Sum.inl (i, side)) (Sum.inr b) i) := by
    simp only [word, Crown.restrictPair, List.filter_flatMap]
    apply List.flatMap_congr
    intro j _
    exact restrict_cell_edge r π i j side b (hb j) he
  unfold Crown.Alternates
  rw [hw]
  exact edgeCells_chain hk _ _ (by simp) i

theorem cross_iff (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1) :
    Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) ↔ RankAdjacent (r b i) side := by
  constructor
  · intro ha
    exact Classical.byContradiction (fun hn => cross_nonedge r π i side b (hb i) hn ha)
  · exact cross_edge hk r π i side b hb

theorem left_pair_nonedge (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a b : Fin k × Bool) (hab : a ≠ b) :
    ¬ Crown.Alternates (word r π) (Sum.inl a) (Sum.inl b) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  by_cases hij : i = j
  · subst j
    cases s <;> cases t
    · exact False.elim (hab rfl)
    · exact same_pair_nonedge hk r π i
    · rw [Crown.alternates_comm]
      exact same_pair_nonedge hk r π i
    · exact False.elim (hab rfl)
  · exact different_pair_nonedge r π i j s t hij

def rankGraph (r : B → Ranks.CompletedRow (Fin k)) : SimpleGraph (Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => RankAdjacent (r b p.1) p.2
    | Sum.inr b, Sum.inl p => RankAdjacent (r b p.1) p.2
    | _, _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

/-- L06--L07: the explicit construction represents the graph prescribed by
the completed ranks, and has exactly k occurrences of every vertex. -/
theorem word_represents_rankGraph (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (ho : ∀ b c, b ≠ c → (∃ i, Orders.Before (π i) b c) ∧
      (∃ i, Orders.Before (π i) c b)) :
    Crown.Represents (rankGraph r) k (word r π) := by
  have hk2 : 2 ≤ k := by omega
  have hc : ∀ b j, (π j).count b = 1 :=
    fun b j => List.count_eq_one_of_mem (hπ j).1 ((hπ j).2 b)
  refine ⟨by omega, word_uniform hk2 r π hπ, ?_⟩
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hn := left_pair_nonedge hk r π a b (fun he => hab (congrArg Sum.inl he))
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩
    | inr b => exact (cross_iff hk2 r π a.1 a.2 b (hc b)).symm
  | inr a =>
    cases b with
    | inl b =>
      rw [Crown.alternates_comm]
      exact (cross_iff hk2 r π b.1 b.2 a (hc a)).symm
    | inr b =>
      have hab' : a ≠ b := fun he => hab (congrArg Sum.inr he)
      have hn := right_pair_nonedge r π hπ hm a b hab' (ho a b hab').1 (ho a b hab').2
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩

/-- The graph of an initial rank table. Choosing zero for stars specifies
its adjacency only; it makes no assertion that this completion is feasible. -/
def initialRankGraph (rows : B → Ranks.InitialRow (Fin k)) : SimpleGraph (Alphabet k B) :=
  rankGraph (fun b => Ranks.complete (rows b) false)

theorem completion_preserves_adjacency (ρ : Ranks.InitialRow (Fin k))
    (r : Ranks.CompletedRow (Fin k)) (hr : Ranks.Completes ρ r) (i : Fin k) (side : Bool) :
    RankAdjacent (r i) side ↔ RankAdjacent (Ranks.complete ρ false i) side := by
  cases hi : ρ i with
  | none =>
    have he : r i = 0 ∨ r i = 4 := by simpa [hi] using hr i
    rcases he with he | he <;> cases side <;>
      simp [RankAdjacent, Ranks.complete, Ranks.completeEntry, hi, he]
  | some u =>
    have he : r i = Ranks.prescribed u := by simpa [hi] using hr i
    simp [Ranks.complete, Ranks.completeEntry, hi, he]

theorem completion_graph_eq (rows : B → Ranks.InitialRow (Fin k))
    (r : B → Ranks.CompletedRow (Fin k)) (hr : ∀ b, Ranks.Completes (rows b) (r b)) :
    rankGraph r = initialRankGraph rows := by
  apply SimpleGraph.ext
  funext a b
  apply propext
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact completion_preserves_adjacency (rows b) (r b) (hr b) a.1 a.2
  | inr a =>
    cases b with
    | inl b => exact completion_preserves_adjacency (rows a) (r a) (hr a) b.1 b.2
    | inr b => rfl

/-- A feasible oriented rank table gives a genuine k-uniform graph representation.
The vertex type contains every paired endpoint and every row label, including
distinct labels with identical rows. -/
theorem feasible_representable [Fintype B] (hk : 3 ≤ k)
    (rows : B → Ranks.InitialRow (Fin k)) (hf : Ranks.Feasible rows) :
    Crown.KRepresentable (initialRankGraph rows) k := by
  obtain ⟨r, π, hr, hπ, hm, ho⟩ := Orders.feasible_coordinate_orders (by omega : 2 ≤ k) rows hf
  rw [← completion_graph_eq rows r hr]
  exact ⟨word r π, word_represents_rankGraph hk r π hπ hm ho⟩


end Crown.Blocks

namespace Crown.Orientations

open Crown.Ranks

abbrev NeighbourRow (I : Type*) := I → Bool × Bool

def entry : Bool × Bool → Bool → Option (Fin 3)
  | (false, false), _ => none
  | (true, true), _ => some 1
  | (true, false), o => if o then some 2 else some 0
  | (false, true), o => if o then some 0 else some 2

def row {I : Type*} (N : NeighbourRow I) (o : I → Bool) : InitialRow I :=
  fun i => entry (N i) (o i)

theorem entry_none_iff : ∀ p : Bool × Bool, ∀ o : Bool,
    entry p o = none ↔ p = (false, false) := by decide

end Crown.Orientations

namespace Crown.BalancedLarge

variable {k : ℕ} {B : Type*}

def bit (p : Bool × Bool) (side : Bool) : Bool := if side then p.2 else p.1

def rawGraph (N : B → Orientations.NeighbourRow (Fin k)) :
    SimpleGraph (Blocks.Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => bit (N b p.1) p.2 = true
    | Sum.inr b, Sum.inl p => bit (N b p.1) p.2 = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

def endpointSwap (o : Fin k → Bool) : (Fin k × Bool) ≃ (Fin k × Bool) where
  toFun p := (p.1, xor p.2 (o p.1))
  invFun p := (p.1, xor p.2 (o p.1))
  left_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]
  right_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]

def alphabetSwap (o : Fin k → Bool) : Blocks.Alphabet k B ≃ Blocks.Alphabet k B :=
  Equiv.sumCongr (endpointSwap o) (Equiv.refl B)

theorem entry_adjacent : ∀ p : Bool × Bool, ∀ o s : Bool,
    Blocks.RankAdjacent (Ranks.completeEntry (Orientations.entry p o) false) s ↔
      bit p (xor s o) = true := by
  rintro ⟨a, b⟩ o s
  cases a <;> cases b <;> cases o <;> cases s <;>
    simp [Blocks.RankAdjacent, Ranks.completeEntry, Ranks.prescribed, Orientations.entry, bit]

theorem swap_adj (N : B → Orientations.NeighbourRow (Fin k)) (o : Fin k → Bool)
    (a b : Blocks.Alphabet k B) :
    (rawGraph N).Adj (alphabetSwap o a) (alphabetSwap o b) ↔
      (Blocks.initialRankGraph (fun b => Orientations.row (N b) o)).Adj a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact (entry_adjacent (N b a.1) (o a.1) a.2).symm
  | inr a =>
    cases b with
    | inl b => exact (entry_adjacent (N a b.1) (o b.1) b.2).symm
    | inr b => rfl

/-- A bipartite graph with arbitrary Boolean adjacency matrix. -/
def matrixGraph {A B : Type*} (M : A → B → Bool) : SimpleGraph (A ⊕ B) where
  Adj a b := match a, b with
    | Sum.inl a, Sum.inr b => M a b = true
    | Sum.inr b, Sum.inl a => M a b = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

noncomputable def pairEquiv (k : ℕ) : (Fin k × Bool) ≃ Fin (2 * k) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])

end Crown.BalancedLarge

namespace Crown.Baseline

variable {k : ℕ} {B : Type*}

def reverseRank (r : Fin 5) : Fin 5 := ⟨4 - r.val, by omega⟩

def extendedRanks (z : Fin k) (r : B → Ranks.CompletedRow (Fin k)) :
    B → Ranks.CompletedRow (Fin (k + 1)) :=
  fun b => Fin.lastCases (reverseRank (r b z)) (r b)

theorem extendedRanks_incomparable (z : Fin k) (r : B → Ranks.CompletedRow (Fin k))
    (b c : B) : ¬ Ranks.StrictBelow (extendedRanks z r b) (extendedRanks z r c) := by
  intro h
  have hfirst := h z.castSucc
  have hlast := h (Fin.last k)
  simp only [extendedRanks, Fin.lastCases_castSucc, Fin.lastCases_last] at hfirst hlast
  change (r b z).val < (r c z).val at hfirst
  change 4 - (r b z).val < 4 - (r c z).val at hlast
  have hb := (r b z).isLt
  have hc := (r c z).isLt
  omega

def alphabetEmbedding : Blocks.Alphabet k B ↪ Blocks.Alphabet (k + 1) B where
  toFun := Sum.map (fun p => (p.1.castSucc, p.2)) id
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq] at h
        have hi := Fin.castSucc_injective k h.1
        exact congrArg Sum.inl (Prod.ext hi h.2)
      | inr b => cases h
    | inr a =>
      cases b with
      | inl b => cases h
      | inr b => exact congrArg Sum.inr (Sum.inr.inj h)

/-- R01 for any completed rank table, with no comparability restriction. -/
theorem rankGraph_representable [Fintype B] [DecidableEq B] (hk : 2 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) :
    Crown.KRepresentable (Blocks.rankGraph r) (k + 1) := by
  let z : Fin k := ⟨0, by omega⟩
  obtain ⟨π, hπ, hm, ho⟩ := Orders.coordinate_orders (by omega : 2 ≤ k + 1)
    (extendedRanks z r) (fun b c _ => extendedRanks_incomparable z r b c)
  have hrep : Crown.KRepresentable (Blocks.rankGraph (extendedRanks z r)) (k + 1) :=
    ⟨_, Blocks.word_represents_rankGraph (by omega) _ π hπ hm ho⟩
  apply Crown.kRepresentable_of_inducedEmbedding alphabetEmbedding _ hrep
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b =>
      change Blocks.RankAdjacent (r b a.1) a.2 ↔
        Blocks.RankAdjacent (Fin.lastCases (reverseRank (r b z)) (r b) a.1.castSucc) a.2
      rw [Fin.lastCases_castSucc]
  | inr a =>
    cases b with
    | inl b =>
      change Blocks.RankAdjacent (r a b.1) b.2 ↔
        Blocks.RankAdjacent (Fin.lastCases (reverseRank (r a z)) (r a) b.1.castSucc) b.2
      rw [Fin.lastCases_castSucc]
    | inr b => rfl

theorem raw_representable [Fintype B] [DecidableEq B] (hk : 2 ≤ k)
    (N : B → Orientations.NeighbourRow (Fin k)) :
    Crown.KRepresentable (BalancedLarge.rawGraph N) (k + 1) := by
  let rows := fun b => Orientations.row (N b) (fun _ => false)
  obtain ⟨w, hw⟩ := rankGraph_representable hk (fun b => Ranks.complete (rows b) false)
  exact ⟨w.map (BalancedLarge.alphabetSwap (fun _ => false)),
    Crown.represents_equiv (BalancedLarge.alphabetSwap (fun _ => false))
      (BalancedLarge.swap_adj N (fun _ => false)) hw⟩

/-- Every bipartite graph with one part of size 2k and an arbitrary finite
other part is (k+1)-representable for k≥2. -/
theorem matrix_representable [Fintype B] [DecidableEq B] (k : ℕ) (hk : 2 ≤ k)
    (M : Fin (2 * k) → B → Bool) :
    Crown.KRepresentable (BalancedLarge.matrixGraph M) (k + 1) := by
  let N : B → Orientations.NeighbourRow (Fin k) :=
    fun b i => (M (BalancedLarge.pairEquiv k (i, false)) b,
      M (BalancedLarge.pairEquiv k (i, true)) b)
  let e := Equiv.sumCongr (BalancedLarge.pairEquiv k) (Equiv.refl B)
  obtain ⟨w, hw⟩ := raw_representable hk N
  refine ⟨w.map e, Crown.represents_equiv e ?_ hw⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => cases a with | mk i s => cases s <;> rfl
  | inr a =>
    cases b with
    | inl b => cases b with | mk i s => cases s <;> rfl
    | inr b => rfl


end Crown.Baseline

/-! With one distinguished coordinate restricted to star or rank one, the
short-obstruction classification also holds for three coordinates. -/

namespace Crown.SpecialRows
open Crown.Ranks

universe u
variable {k : Nat} {V : Type u} (rows : V → InitialRow (Fin k)) (z : Fin k)

theorem comparison_star (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    {a b : V} (h : PotentialBelow (rows a) (rows b)) :
    rows a z = none ∨ rows b z = none := by
  rcases hsp a with ha | ha
  · exact Or.inl ha
  rcases hsp b with hb | hb
  · exact Or.inr hb
  exact False.elim ((Nat.lt_irrefl 0) (h z 0 0 ha hb))

theorem avoiding_two (hk : 3 ≤ k) (a b : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b := by
    intro i
    by_cases hi : i = a
    · exact Or.inl hi
    · exact Or.inr (Classical.byContradiction (fun hb => hn ⟨i, hi, hb⟩))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2
  omega

theorem no_three_star_fixed (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    (hk : 3 ≤ k) (a b c u : V)
    (ha : OneStar (rows a)) (hb : OneStar (rows b)) (hc : OneStar (rows c))
    (hu : Fixed (rows u)) (hab : PotentialBelow (rows a) (rows b))
    (hbc : PotentialBelow (rows b) (rows c)) (hcu : PotentialBelow (rows c) (rows u)) : False := by
  have hcz : rows c z = none := (comparison_star rows z hsp hcu).resolve_right (hu z)
  obtain ⟨ic, hic, huc⟩ := hc
  have hicz : ic = z := (huc z hcz).symm
  subst ic
  obtain ⟨ia, hia, hua⟩ := ha
  obtain ⟨ib, hib, hub⟩ := hb
  rcases comparison_star rows z hsp hab with haz | hbz
  · have hiaz : ia = z := (hua z haz).symm
    subst ia
    obtain ⟨i, hiz, hib'⟩ := avoiding_two hk z ib
    exact no_four_nonstar (rows a) (rows b) (rows c) (rows u) i
      (fun h => hiz (hua i h)) (fun h => hib' (hub i h))
      (fun h => hiz (huc i h)) (hu i) hab hbc hcu
  · have hibz : ib = z := (hub z hbz).symm
    subst ib
    obtain ⟨i, hiz, hia'⟩ := avoiding_two hk z ia
    exact no_four_nonstar (rows a) (rows b) (rows c) (rows u) i
      (fun h => hia' (hua i h)) (fun h => hiz (hub i h))
      (fun h => hiz (huc i h)) (hu i) hab hbc hcu

theorem no_fixed_two_star_fixed (hk : 3 ≤ k) (a b c d : InitialRow (Fin k))
    (ha : Fixed a) (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c) (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hib, hic⟩ := avoiding_two hk ib ic
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h)) (hd i) hab hbc hcd

theorem forced_short (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    (hk : 3 ≤ k) {b : V}
    (hf : Forced (DirectOne rows) (Implies rows) b) :
    DirectOne rows b ∨ (OneStar (rows b) ∧ ∃ c u, OneStar (rows c) ∧ Fixed (rows u) ∧
      PotentialBelow (rows b) (rows c) ∧ PotentialBelow (rows c) (rows u)) := by
  induction hf with
  | seed h => exact Or.inl h
  | @step x y _ he ih =>
    rcases ih with hd | ⟨_, c, u, hc, hu, hxc, hcu⟩
    · obtain ⟨hx, u, hu, hxu⟩ := hd
      exact Or.inr ⟨he.2.1, x, u, hx, hu, he.2.2, hxu⟩
    · exact False.elim (no_three_star_fixed rows z hsp hk y x c u
        he.2.1 he.1 hc hu he.2.2 hxc hcu)

theorem forced_zero_iff_direct (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    (hk : 3 ≤ k) :
    (∃ b, Forced (DirectOne rows) (Implies rows) b ∧ DirectZero rows b) ↔
      ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  constructor
  · rintro ⟨b, hf, hz⟩
    rcases forced_short rows z hsp hk hf with hd | ⟨hb, c, u, hc, hu, hbc, hcu⟩
    · exact ⟨b, hd, hz⟩
    · obtain ⟨_, l, hl, hlb⟩ := hz
      exact False.elim (no_fixed_two_star_fixed hk (rows l) (rows b) (rows c) (rows u)
        hl hb hc hu hlb hbc hcu)
  · rintro ⟨b, ho, hz⟩
    exact ⟨b, Forced.seed ho, hz⟩

theorem feasible_iff (hsp : ∀ b, rows b z = none ∨ rows b z = some 0)
    (hk : 3 ≤ k) :
    Feasible rows ↔ NoFixedPair rows ∧ ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [feasible_iff_constraints, choice_exists_iff, forced_zero_iff_direct rows z hsp hk]


end Crown.SpecialRows

namespace Crown.OddRanks

open Crown.Ranks

variable {k : ℕ} {B : Type*}

def degree (N : Orientations.NeighbourRow (Fin k)) : ℕ :=
  ∑ i, ((if (N i).1 then 1 else 0) + (if (N i).2 then 1 else 0))

def Centre (N : Orientations.NeighbourRow (Fin k)) (z : Fin k) : Prop :=
  ∀ i, N i = if i = z then (false, false) else (true, true)

def Safe (N : B → Orientations.NeighbourRow (Fin k)) (z : Fin k) : Prop :=
  (¬ ∃ c, Centre (N c) z) ∨
    ∀ l u, degree (N l) = k → degree (N u) = k →
      (N l z).1 = true → (N u z).1 = true → l = u

abbrev rows (N : B → Orientations.NeighbourRow (Fin k)) : B → InitialRow (Fin k) :=
  fun b => Orientations.row (N b) (fun _ => false)

theorem entry_zero_iff (p : Bool × Bool) :
    Orientations.entry p false = some 0 ↔ p = (true, false) := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

theorem entry_one_iff (p : Bool × Bool) :
    Orientations.entry p false = some 1 ↔ p = (true, true) := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

theorem entry_two_iff (p : Bool × Bool) :
    Orientations.entry p false = some 2 ↔ p = (false, true) := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

theorem fixed_special (N : B → Orientations.NeighbourRow (Fin k)) (z : Fin k)
    (hsp : ∀ b, (N b z).2 = false) (b : B) (hb : Fixed (rows N b)) :
    N b z = (true, false) := by
  have hn := hb z
  rcases he : N b z with ⟨a,s⟩
  have hs := hsp b
  rw [he] at hs
  cases s <;> cases a <;> simp_all [rows, Orientations.row, Orientations.entry]

theorem no_fixed_pair (N : B → Orientations.NeighbourRow (Fin k)) (z : Fin k)
    (hsp : ∀ b, (N b z).2 = false) : NoFixedPair (rows N) := by
  intro b c hb hc hbc
  have hbz := fixed_special N z hsp b hb
  have hcz := fixed_special N z hsp c hc
  have hlt := hbc z 0 0 ((entry_zero_iff _).mpr hbz) ((entry_zero_iff _).mpr hcz)
  exact (Nat.lt_irrefl 0) hlt

theorem degree_of_single (N : Orientations.NeighbourRow (Fin k))
    (h : ∀ i, N i = (true, false) ∨ N i = (false, true)) : degree N = k := by
  unfold degree
  have he : ∀ i, (if (N i).1 then 1 else 0) + (if (N i).2 then 1 else 0) = (1 : ℕ) := by
    intro i; rcases h i with hi | hi <;> simp [hi]
  simp [he]

/-- R07: a direct central obstruction has precisely the missing-a central
neighbourhood and two distinct degree-k outer rows adjacent to a. -/
theorem obstruction_shape (hk : 3 ≤ k) (N : B → Orientations.NeighbourRow (Fin k))
    (z : Fin k) (hsp : ∀ b, (N b z).2 = false)
    (c : B) (hone : DirectOne (rows N) c) (hzero : DirectZero (rows N) c) :
    ∃ l u, l ≠ u ∧ Centre (N c) z ∧ degree (N l) = k ∧ degree (N u) = k ∧
      (N l z).1 = true ∧ (N u z).1 = true := by
  obtain ⟨hc, u, hu, hcu⟩ := hone
  obtain ⟨_, l, hl, hlc⟩ := hzero
  have hcone := hc
  obtain ⟨j, hj, _⟩ := hcone
  have hvals := central_triple_values (rows N l) (rows N c) (rows N u) j hl hc hu hj hlc hcu
  have hjz : j = z := by
    by_contra hne
    have hc1 := (hvals z (Ne.symm hne)).2.1
    have he := (entry_one_iff (N c z)).mp hc1
    have hs := hsp c
    simp [he] at hs
  subst j
  have hcz : N c z = (false, false) := (Orientations.entry_none_iff _ _).mp hj
  have hlz := fixed_special N z hsp l hl
  have huz := fixed_special N z hsp u hu
  have hlall : ∀ i, N l i = (true, false) := by
    intro i; by_cases hi : i = z
    · simpa [hi] using hlz
    · exact (entry_zero_iff _).mp (hvals i hi).1
  have huall : ∀ i, N u i = (true, false) ∨ N u i = (false, true) := by
    intro i; by_cases hi : i = z
    · exact Or.inl (by simpa [hi] using huz)
    · exact Or.inr ((entry_two_iff _).mp (hvals i hi).2.2)
  have hlu : l ≠ u := by
    intro he
    have hex : ∃ i : Fin k, i ≠ z := by
      by_cases hz : z = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hz]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hz⟩
    obtain ⟨i, hi⟩ := hex
    have hli := hlall i
    have hui := (entry_two_iff _).mp (hvals i hi).2.2
    rw [he, hui] at hli
    cases hli
  refine ⟨l, u, hlu, ?_, degree_of_single _ (fun i => Or.inl (hlall i)),
    degree_of_single _ huall, ?_, ?_⟩
  · intro i; by_cases hi : i = z
    · simpa [hi] using hcz
    · simpa [hi] using (entry_one_iff _).mp (hvals i hi).2.1
  · simp [hlz]
  · simp [huz]

theorem feasible_of_safe (hk : 4 ≤ k) (N : B → Orientations.NeighbourRow (Fin k))
    (z : Fin k) (hsp : ∀ b, (N b z).2 = false) (hsafe : Safe N z) : Feasible (rows N) := by
  apply (feasible_iff_no_obstructions hk _).mpr
  refine ⟨no_fixed_pair N z hsp, ?_⟩
  rintro ⟨c, hone, hzero⟩
  obtain ⟨l,u,hlu,hc,hl,hu,hlz,huz⟩ := obstruction_shape (by omega) N z hsp c hone hzero
  rcases hsafe with hnone | hone
  · exact hnone ⟨c,hc⟩
  · exact hlu (hone l u hl hu hlz huz)

/-- The distinguished isolated endpoint also permits the three-pair case. -/
theorem feasible_of_safe_three (hk : 3 ≤ k) (N : B → Orientations.NeighbourRow (Fin k))
    (z : Fin k) (hsp : ∀ b, (N b z).2 = false) (hsafe : Safe N z) : Feasible (rows N) := by
  have hrows : ∀ b, rows N b z = none ∨ rows N b z = some 0 := by
    intro b
    rcases he : N b z with ⟨a,s⟩
    have hs := hsp b
    rw [he] at hs
    cases s <;> cases a <;> simp_all [rows, Orientations.row, Orientations.entry]
  apply (Crown.SpecialRows.feasible_iff (rows N) z hrows hk).mpr
  refine ⟨no_fixed_pair N z hsp, ?_⟩
  rintro ⟨c, hone, hzero⟩
  obtain ⟨l,u,hlu,hc,hl,hu,hlz,huz⟩ := obstruction_shape hk N z hsp c hone hzero
  rcases hsafe with hnone | hone
  · exact hnone ⟨c,hc⟩
  · exact hlu (hone l u hl hu hlz huz)


end Crown.OddRanks

/-! The vertex-selection argument of Section 6.2. Neighbourhoods may repeat:
the indexing type B retains the multiplicity of every vertex. -/

namespace Crown

theorem exists_safe_odd_vertex_three {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (k : ℕ) (hk : 3 ≤ k)
    (hA : Fintype.card A = 2*k-1)
    (hB : Fintype.card B ≤ Fintype.card A + 2) (N : B → Finset A) :
    ∃ a : A, (¬ ∃ c : B, N c = Finset.univ.erase a) ∨
      ∀ l u : B, (N l).card = k → (N u).card = k →
        a ∈ N l → a ∈ N u → l = u := by
  classical
  by_cases hall : ∀ a : A, ∃ c : B, N c = Finset.univ.erase a
  · choose f hf using hall
    have hfi : Function.Injective f := by
      intro a b hab
      have he : Finset.univ.erase a = Finset.univ.erase b := by
        rw [← hf a, ← hf b, hab]
      exact (Finset.erase_inj _ (Finset.mem_univ a)).mp he
    let C : Finset B := Finset.univ.image f
    let F : Finset B := Finset.univ.filter (fun b => (N b).card = k)
    have hC : C.card = Fintype.card A := by simp [C, Finset.card_image_of_injective, hfi]
    have hFC : F ⊆ Finset.univ \ C := by
      intro b hb
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, ?_⟩
      intro hbc
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hbc
      have hdeg : (N (f a)).card = k := (Finset.mem_filter.mp hb).2
      rw [hf a, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hA] at hdeg
      omega
    have hF : F.card ≤ 2 := by
      have hle := Finset.card_le_card hFC
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hC] at hle
      omega
    by_cases hnonempty : F.Nonempty
    · obtain ⟨b, hb⟩ := hnonempty
      have hdeg : (N b).card = k := (Finset.mem_filter.mp hb).2
      have hsmall : (N b).card < (Finset.univ : Finset A).card := by
        rw [hdeg, Finset.card_univ, hA]
        omega
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
      refine ⟨a, Or.inr ?_⟩
      intro l u hl hu hal hau
      have herase : (F.erase b).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hb]
        omega
      apply Finset.card_le_one.mp herase
      · apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
        intro h; subst l; exact ha hal
      · apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
        intro h; subst u; exact ha hau
    · have hpos : 0 < (Finset.univ : Finset A).card := by
        rw [Finset.card_univ, hA]; omega
      obtain ⟨a, _⟩ := Finset.card_pos.mp hpos
      refine ⟨a, Or.inr ?_⟩
      intro l u hl _ _ _
      exact False.elim (hnonempty ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩)
  · push_neg at hall
    obtain ⟨a, ha⟩ := hall
    exact ⟨a, Or.inl (by simpa using ha)⟩

theorem exists_safe_odd_vertex {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (k : ℕ) (hk : 4 ≤ k)
    (hA : Fintype.card A = 2*k-1)
    (hB : Fintype.card B ≤ Fintype.card A + 2) (N : B → Finset A) :
    ∃ a : A, (¬ ∃ c : B, N c = Finset.univ.erase a) ∨
      ∀ l u : B, (N l).card = k → (N u).card = k →
        a ∈ N l → a ∈ N u → l = u :=
  exists_safe_odd_vertex_three k (by omega) hA hB N


end Crown

/-! R07--R09: an actual representation for the odd smaller part. The pairing
contains a prescribed real vertex and a fresh isolated vertex; both the
neighbourhood cardinality and the final graph are transported explicitly. -/

namespace Crown.OddGraphs

variable {k : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem exists_pairing (hk : 3 ≤ k) (hA : Fintype.card A = 2*k-1) (a : A)
    (z : Fin k) : ∃ e : (Fin k × Bool) ≃ Option A,
      e (z,false) = some a ∧ e (z,true) = none := by
  classical
  have hcard : Fintype.card (Fin k × Bool) = Fintype.card (Option A) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, hA]
    omega
  let e₀ := Fintype.equivOfCardEq hcard
  let e₁ := e₀.trans (Equiv.swap (e₀ (z,true)) none)
  have he₁ : e₁ (z,true) = none := by simp [e₁]
  have hne : e₁ (z,false) ≠ none := by
    intro hh
    have hp := e₁.injective (hh.trans he₁.symm)
    cases hp
  let e := e₁.trans (Equiv.swap (e₁ (z,false)) (some a))
  refine ⟨e, by simp [e], ?_⟩
  simp only [e, Equiv.trans_apply, he₁]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (by simp)

def optBit (M : A → B → Bool) (b : B) : Option A → Bool
  | none => false
  | some a => M a b

def pairedBits (M : A → B → Bool) (e : (Fin k × Bool) ≃ Option A) :
    B → Orientations.NeighbourRow (Fin k) :=
  fun b i => (optBit M b (e (i,false)), optBit M b (e (i,true)))

def neighbourhood (M : A → B → Bool) (b : B) : Finset A :=
  Finset.univ.filter (fun a => M a b = true)

theorem paired_degree (M : A → B → Bool) (e : (Fin k × Bool) ≃ Option A) (b : B) :
    OddRanks.degree (pairedBits M e b) = (neighbourhood M b).card := by
  classical
  have hs : OddRanks.degree (pairedBits M e b) =
      ∑ p : Fin k × Bool, if optBit M b (e p) then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [OddRanks.degree, pairedBits, Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.add_comm _ _
  calc
    OddRanks.degree (pairedBits M e b) = _ := hs
    _ = ∑ p : Option A, if optBit M b p then 1 else 0 :=
      Equiv.sum_comp e (fun p => if optBit M b p then (1 : ℕ) else 0)
    _ = (neighbourhood M b).card := by
      rw [Fintype.sum_option]
      change 0 + (∑ a : A, if M a b = true then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun a => M a b = true)).card
      rw [Nat.zero_add]
      exact (Finset.card_filter (fun a => M a b = true) Finset.univ).symm

theorem centre_neighbourhood (M : A → B → Bool) (e : (Fin k × Bool) ≃ Option A)
    (a : A) (z : Fin k) (hez : e (z,false) = some a) (hed : e (z,true) = none)
    (b : B) (hc : OddRanks.Centre (pairedBits M e b) z) :
    neighbourhood M b = Finset.univ.erase a := by
  ext x
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  obtain ⟨⟨i,s⟩, hi⟩ := e.surjective (some x)
  have hcz := hc i
  by_cases hiz : i = z
  · subst i
    cases s with
    | false =>
      have hxa : x = a := Option.some.inj (hi.symm.trans hez)
      subst x
      have hz := congrArg Prod.fst hcz
      have hm : M a b = false := by simpa [pairedBits, hez, optBit] using hz
      simp [hm]
    | true => rw [hed] at hi; cases hi
  · have hxa : x ≠ a := by
      intro hxa
      have hp := e.injective (hi.trans (congrArg some hxa) |>.trans hez.symm)
      exact hiz (congrArg Prod.fst hp)
    have hm : M x b = true := by
      cases s with
      | false => simpa [pairedBits, hiz, hi, optBit] using congrArg Prod.fst hcz
      | true => simpa [pairedBits, hiz, hi, optBit] using congrArg Prod.snd hcz
    simp [hm, hxa]

theorem safe_pairedBits (M : A → B → Bool) (e : (Fin k × Bool) ≃ Option A)
    (a : A) (z : Fin k) (hez : e (z,false) = some a) (hed : e (z,true) = none)
    (hs : (¬ ∃ c, neighbourhood M c = Finset.univ.erase a) ∨
      ∀ l u, (neighbourhood M l).card = k → (neighbourhood M u).card = k →
        a ∈ neighbourhood M l → a ∈ neighbourhood M u → l = u) :
    OddRanks.Safe (pairedBits M e) z := by
  rcases hs with hn | hu
  · left
    rintro ⟨c,hc⟩
    exact hn ⟨c,centre_neighbourhood M e a z hez hed c hc⟩
  · right
    intro l u hl hu' hal hau
    apply hu l u
    · simpa only [paired_degree] using hl
    · simpa only [paired_degree] using hu'
    · simpa [neighbourhood, pairedBits, hez, optBit] using hal
    · simpa [neighbourhood, pairedBits, hez, optBit] using hau

def addDummyEmbedding : A ⊕ B ↪ Option A ⊕ B where
  toFun := Sum.map some id
  inj' := by intro a b h; cases a <;> cases b <;> simpa using h

/-- Every Boolean bipartite matrix with an odd part of size 2k−1 and at
most 2k+1 rows has an actual k-uniform representative, for k≥3. -/
theorem matrix_representable_three (k : ℕ) (hk : 3 ≤ k) (hA : Fintype.card A = 2*k-1)
    (hB : Fintype.card B ≤ Fintype.card A + 2) (M : A → B → Bool) :
    Crown.KRepresentable (BalancedLarge.matrixGraph M) k := by
  classical
  obtain ⟨a,ha⟩ := Crown.exists_safe_odd_vertex_three k hk hA hB (neighbourhood M)
  let z : Fin k := ⟨0,by omega⟩
  obtain ⟨e,hez,hed⟩ := exists_pairing hk hA a z
  have hsp : ∀ b, (pairedBits M e b z).2 = false := by
    intro b; simp [pairedBits, hed, optBit]
  have hf := OddRanks.feasible_of_safe_three hk (pairedBits M e) z hsp
    (safe_pairedBits M e a z hez hed ha)
  obtain ⟨w,hw⟩ := Blocks.feasible_representable (by omega : 3 ≤ k) _ hf
  let es := BalancedLarge.alphabetSwap (B := B) (fun _ : Fin k => false)
  have hr := Crown.represents_equiv es (BalancedLarge.swap_adj (pairedBits M e) _) hw
  let et := Equiv.sumCongr e (Equiv.refl B)
  have ht : Crown.KRepresentable (BalancedLarge.matrixGraph (fun p b => optBit M b p)) k := by
    refine ⟨_, Crown.represents_equiv et ?_ hr⟩
    intro p q
    cases p with
    | inl p =>
      cases q with
      | inl q => rfl
      | inr q => cases p with | mk i s => cases s <;> rfl
    | inr p =>
      cases q with
      | inl q => cases q with | mk i s => cases s <;> rfl
      | inr q => rfl
  apply Crown.kRepresentable_of_inducedEmbedding addDummyEmbedding _ ht
  intro p q; cases p <;> cases q <;> rfl

theorem matrix_representable (k : ℕ) (hk : 4 ≤ k) (hA : Fintype.card A = 2*k-1)
    (hB : Fintype.card B ≤ Fintype.card A + 2) (M : A → B → Bool) :
    Crown.KRepresentable (BalancedLarge.matrixGraph M) k :=
  matrix_representable_three k (by omega) hA hB M

/-- The five-by-seven finite case follows from the distinguished-coordinate argument. -/
theorem five_seven (M : Fin 5 → Fin 7 → Bool) :
    Crown.KRepresentable (BalancedLarge.matrixGraph M) 3 :=
  matrix_representable_three 3 (by decide) (by simp) (by simp) M


end Crown.OddGraphs

section Bridge

private theorem crown_to_oma {A B : Type} [DecidableEq A] [DecidableEq B] {k : ℕ}
    {M : A → B → Bool} (h : Crown.KRepresentable (Crown.BalancedLarge.matrixGraph M) k) :
    ∃ w, OMA.S_wp_bipartite_graph.IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) k w := by
  obtain ⟨w, _, hunif, halt⟩ := h
  refine ⟨w, hunif, fun a b hab => ?_⟩
  have hadj :
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true).Adj a b ↔
        (Crown.BalancedLarge.matrixGraph M).Adj a b := by
    cases a <;> cases b <;> simp [SimpleGraph.fromRel_adj, Crown.BalancedLarge.matrixGraph]
  have hfilt :
      Crown.Alternates w a b ↔ OMA.S_wp_bipartite_graph.Alternate w a b := by
    unfold Crown.Alternates Crown.restrictPair OMA.S_wp_bipartite_graph.Alternate
    have hf : (w.filter fun x => decide (x = a ∨ x = b)) =
        w.filter (fun x => @decide (x = a ∨ x = b) _) := by
      apply List.filter_congr
      intro x _
      by_cases hx : x = a ∨ x = b <;> simp [hx]
    rfl
  exact hadj.trans ((halt a b hab).trans hfilt)

end Bridge

theorem OMA.solution : OMA.R_wp_bipartite_graph_R1_H3_R1.H3 :=
  ⟨fun k b hk M => crown_to_oma (Crown.Baseline.matrix_representable k hk M),
   fun k hk M => crown_to_oma
     (Crown.OddGraphs.matrix_representable_three k hk (by simp) (by simp; omega) M)⟩
