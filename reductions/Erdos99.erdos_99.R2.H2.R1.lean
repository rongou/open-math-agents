import OMAReductions.R_Erdos99_erdos_99_R2
import Mathlib

/-!
# Reduction `Erdos99.erdos_99.R2.H2.R1` of step `H2` of the reduction `Erdos99.erdos_99.R2`

The reduction `Erdos99.erdos_99.R2` splits Erdős Problem 99 into two steps by the number of
ordered pairs of points at distance 1 in a set with `n` points: fewer than `3 * n` (step
`R2.H1`) or at least `3 * n` (step `R2.H2`). This file proves the step `R2.H2` from four
statements. The four statements are not special to this step: the whole problem follows from
them (`target_of_hyps`), and the step follows from the problem (`step_of_target`). Below, the
target is the statement of Erdős Problem 99.

The target follows from four statements. `H1` is open: no proof of it is known. `H2`, `H3` and
`H4` are not open: Lean proofs of them exist and were checked on one computer as chains of
modules. They are hypotheses here because a reduction file of the site declares nothing but its
hypotheses and may have at most 512 KiB. The proofs of `H2` and `H3` are about 1.77 MB and
0.76 MB of Lean text, and the proof of `H4` (45 KB) uses definitions of its own.

This file does not claim that the problem is solved. `H1` is as hard as the target: it follows
from the target (`H1_of_target`), because for large `n` the target leaves no set for `H1` to
speak about, and with `H2` to `H4` it implies the target (`target_of_hyps`). The reduction
changes the form of the open statement, to one inequality for the sets of a possible
counterexample.

Words used below, for a finite set `A` of the plane and a number `n`.
* `A` is a triangle-free minimizer with `n` points (`T A` in the text of `H1` and `H3`) if `A`
  has `n` points, minimum distance 1, the least diameter among the sets with `n` points and
  minimum distance 1, and no three points pairwise at distance 1. The target says that for all
  large `n` there is no such set.
* `u A` is the number of ordered pairs of points of `A` at distance 1, and `d A` is the number
  of ordered pairs of points of `A` at distance `diam A`.
* `A` is contact-minimal with `n` points if it is a triangle-free minimizer with `n` points and
  the pair `(u A, d A)` is least in the lexicographic order among the triangle-free minimizers
  with `n` points. If a triangle-free minimizer with `n` points exists, a contact-minimal one
  exists (`exists_lex_min`).
* The skeleton `S` of `A` is the set of the points of `A` at distance 1 from another point of
  `A`. The other points of `A` are its free points.
* `c = π / (2 * √3)`.

The hypotheses.
* `H1` (open). For all large `n`, every contact-minimal set `A` with `n` points has
  `|A \ S| + c * (diam A) ^ 2 ≤ n + 19 * diam S`.
* `H2`. There is `N` such that no finite set `X` of the plane with at least `N` points has these
  seven properties: distinct points are at distance at least 1; no three points are pairwise at
  distance 1; `c * (diam X) ^ 2 ≤ |X| + 19 * diam X`; `X` is not contained in a line; for every
  point `x` of `X` that is not a vertex of the convex hull and every direction `ν`, some point
  `y` of `X` at distance 1 from `x` has `⟪y - x, ν⟫ > 0`; the graph on `X` of the pairs at
  distance 1 is connected; `2 * |X| ≤ m + t + 2`, where `m` is the number of unordered pairs of
  points of `X` at distance 1 and `t` the number of unordered pairs of distinct points at
  distance `diam X`.
* `H3`. If `A` is contact-minimal with `n ≥ 3` points, its skeleton has the last four of these
  seven properties.
* `H4`. A finite set `A` of the plane with minimum distance 1 has `diam A ≥ √(|A| / c) - 2`.

The proof of `target_of_hyps`.
If the target fails for `n`, a contact-minimal set `B` with `n` points
exists. Let `S` be its skeleton. `S` has the first two properties because `S ⊆ B`, and the last
four by `H3`. By `H4` the diameter of `B` is large when `n` is large. Then `H1` gives the third
property for `S` and shows that `S` has many points (`card_and_density_of_surplus`). This
contradicts `H2`.
-/

namespace OMA.R_Erdos99_erdos_99_R2_H2_R1

open EuclideanGeometry

/-- Open. For all large `n`, every contact-minimal set `A` with `n` points and skeleton `S` has
`|A \ S| + c * (diam A) ^ 2 ≤ n + 19 * diam S`, with `c = π / (2 * √3)`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    let T : Finset ℝ² → Prop := fun B => B.card = n ∧ Erdos99.HasMinDist1 B ∧
      IsMinOn (fun C : Finset ℝ² => Metric.diam (C : Set ℝ²))
        {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
      ¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
    let u : Finset ℝ² → ℕ := fun B => ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card
    let d : Finset ℝ² → ℕ := fun B =>
      ((B ×ˢ B).filter (fun z => dist z.1 z.2 = Metric.diam (B : Set ℝ²))).card
    let S : Finset ℝ² := A.filter (fun p => ∃ q ∈ A, dist p q = 1)
    (T A ∧ ∀ B : Finset ℝ², T B → u A ≤ u B ∧ (u B = u A → d A ≤ d B)) →
      ((A \ S).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Metric.diam (A : Set ℝ²) ^ 2
        ≤ (n : ℝ) + 19 * Metric.diam (S : Set ℝ²)

/-- Theorem E in its robust form: there is `N` such that no finite set `X` of the plane with at
least `N` points has the seven properties listed at the head of this file. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ X : Finset ℝ², N ≤ X.card →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
    (¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, dist a b = 1 ∧ dist b c = 1 ∧ dist a c = 1) →
    Real.pi / (2 * Real.sqrt 3) * Metric.diam (X : Set ℝ²) ^ 2
      ≤ (X.card : ℝ) + 19 * Metric.diam (X : Set ℝ²) →
    ¬ Collinear ℝ (X : Set ℝ²) →
    (∀ x ∈ X, x ∉ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) → ∀ ν : ℝ², ν ≠ 0 →
      ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) →
    (SimpleGraph.fromRel (fun x y : X => dist (x : ℝ²) y = 1)).Connected →
    2 * X.card ≤
      (((X ×ˢ X).filter (fun z => dist z.1 z.2 = 1)).image (fun z => s(z.1, z.2))).card +
      (((X ×ˢ X).filter (fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = Metric.diam (X : Set ℝ²))).image
        (fun z => s(z.1, z.2))).card + 2 →
    False

/-- The skeleton `S` of a contact-minimal set `A` with `n ≥ 3` points is not contained in a
line, has the fan property, has a connected graph of unit pairs, and has `2 * |S| ≤ m + t + 2`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ A : Finset ℝ²,
    let T : Finset ℝ² → Prop := fun B => B.card = n ∧ Erdos99.HasMinDist1 B ∧
      IsMinOn (fun C : Finset ℝ² => Metric.diam (C : Set ℝ²))
        {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
      ¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
    let u : Finset ℝ² → ℕ := fun B => ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card
    let d : Finset ℝ² → ℕ := fun B =>
      ((B ×ˢ B).filter (fun z => dist z.1 z.2 = Metric.diam (B : Set ℝ²))).card
    let S : Finset ℝ² := A.filter (fun p => ∃ q ∈ A, dist p q = 1)
    (T A ∧ ∀ B : Finset ℝ², T B → u A ≤ u B ∧ (u B = u A → d A ≤ d B)) →
      ¬ Collinear ℝ (S : Set ℝ²) ∧
      (∀ x ∈ S, x ∉ Set.extremePoints ℝ (convexHull ℝ (S : Set ℝ²)) → ∀ ν : ℝ², ν ≠ 0 →
        ∃ y ∈ S, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) ∧
      (SimpleGraph.fromRel (fun x y : S => dist (x : ℝ²) y = 1)).Connected ∧
      2 * S.card ≤
        (((S ×ˢ S).filter (fun z => dist z.1 z.2 = 1)).image (fun z => s(z.1, z.2))).card +
        (((S ×ˢ S).filter (fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = Metric.diam (S : Set ℝ²))).image
          (fun z => s(z.1, z.2))).card + 2

/-- The density bound: a finite set `A` of the plane with minimum distance 1 has
`diam A ≥ √(2 * √3 / π * |A|) - 2`. -/
def H4 : Prop :=
  ∀ A : Finset ℝ², Erdos99.HasMinDist1 A →
    Real.sqrt (2 * Real.sqrt 3 / Real.pi * (A.card : ℝ)) - 2 ≤ Metric.diam (A : Set ℝ²)

/-- A family that is not empty has a member that minimises a function with values in `ℕ`. -/
lemma exists_min_nat {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have hex : ∃ k, ∃ a, P a ∧ f a = k := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.find_spec hex
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact Nat.find_min' hex ⟨b, hb, rfl⟩

/-- A family that is not empty has a member that minimises the pair `(u, d)` in the
lexicographic order. -/
lemma exists_lex_min {α : Type*} (T : α → Prop) (u d : α → ℕ) (h : ∃ a, T a) :
    ∃ a, T a ∧ ∀ b, T b → u a ≤ u b ∧ (u b = u a → d a ≤ d b) := by
  obtain ⟨a₁, ha₁, hmin₁⟩ := exists_min_nat T u h
  obtain ⟨a, ⟨ha, hau⟩, hmin⟩ := exists_min_nat (fun b => T b ∧ u b = u a₁) d ⟨a₁, ha₁, rfl⟩
  refine ⟨a, ha, fun b hb => ⟨?_, fun hbu => ?_⟩⟩
  · rw [hau]
    exact hmin₁ b hb
  · exact hmin b ⟨hb, hbu.trans hau⟩

/-- `2 * √3 / π ≥ 1`. -/
lemma one_le_two_mul_sqrt_three_div_pi : (1 : ℝ) ≤ 2 * Real.sqrt 3 / Real.pi := by
  have h3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi := Real.pi_lt_d2
  rw [le_div_iff₀ Real.pi_pos]
  linarith

/-- `π / (2 * √3) ≥ 0.9`. -/
lemma nine_tenths_le_pi_div : (9 / 10 : ℝ) ≤ Real.pi / (2 * Real.sqrt 3) := by
  have h3 : Real.sqrt 3 < (1.74 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi := Real.pi_gt_d2
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- A subset of a set with minimum distance 1 has all distances between distinct points at
least 1. -/
lemma separated_of_subset {A S : Finset ℝ²} (hSA : S ⊆ A) (hA : Erdos99.HasMinDist1 A) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y :=
  fun x hx y hy hxy => hA.1 x (hSA hx) y (hSA hy) hxy

/-- A subset of a set without three points pairwise at distance 1 has no such three points. -/
lemma no_unit_triangle_of_subset {A S : Finset ℝ²} (hSA : S ⊆ A)
    (hA : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) :
    ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, dist a b = 1 ∧ dist b c = 1 ∧ dist a c = 1 := by
  rintro ⟨a, ha, b, hb, c, hc, h⟩
  exact hA ⟨a, hSA ha, b, hSA hb, c, hSA hc, h⟩

/-- The arithmetic of the reduction. Let `S ⊆ A`, let `A` have `n ≥ (NG + 44) ^ 2` points and
the density bound of `H4`, and let the inequality of `H1` hold for `A` and `S`. Then `S` has at
least `NG` points and `c * (diam S) ^ 2 ≤ |S| + 19 * diam S`. -/
lemma card_and_density_of_surplus {A S : Finset ℝ²} (hSA : S ⊆ A) {NG n : ℕ}
    (hcard : A.card = n) (hn : (NG + 44) ^ 2 ≤ n)
    (hB : Real.sqrt (2 * Real.sqrt 3 / Real.pi * (A.card : ℝ)) - 2
      ≤ Metric.diam (A : Set ℝ²))
    (hF : ((A \ S).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Metric.diam (A : Set ℝ²) ^ 2
      ≤ (n : ℝ) + 19 * Metric.diam (S : Set ℝ²)) :
    NG ≤ S.card ∧
      Real.pi / (2 * Real.sqrt 3) * Metric.diam (S : Set ℝ²) ^ 2
        ≤ (S.card : ℝ) + 19 * Metric.diam (S : Set ℝ²) := by
  subst hcard
  have hNG0 : (0 : ℝ) ≤ (NG : ℝ) := Nat.cast_nonneg NG
  have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hnR : ((NG : ℝ) + 44) ^ 2 ≤ (A.card : ℝ) := by exact_mod_cast hn
  have hC := one_le_two_mul_sqrt_three_div_pi
  have hsq : (NG : ℝ) + 44 ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * (A.card : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hD42 : (NG : ℝ) + 42 ≤ Metric.diam (A : Set ℝ²) := by linarith
  have hD : (42 : ℝ) ≤ Metric.diam (A : Set ℝ²) := by linarith
  have hDpos : (0 : ℝ) ≤ Metric.diam (A : Set ℝ²) := by linarith
  have hc := nine_tenths_le_pi_div
  have hdiam : Metric.diam (S : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) :=
    Metric.diam_mono (Finset.coe_subset.2 hSA) A.finite_toSet.isBounded
  have hD0 : 0 ≤ Metric.diam (S : Set ℝ²) := Metric.diam_nonneg
  have hcardS : ((A \ S).card : ℝ) + (S.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hSA
  constructor
  · have h1 : Real.pi / (2 * Real.sqrt 3) * Metric.diam (A : Set ℝ²) ^ 2
        - 19 * Metric.diam (A : Set ℝ²) ≤ (S.card : ℝ) := by linarith
    have h3 : (9 / 10 : ℝ) * Metric.diam (A : Set ℝ²) ^ 2
        ≤ Real.pi / (2 * Real.sqrt 3) * Metric.diam (A : Set ℝ²) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    have h4 : 20 * Metric.diam (A : Set ℝ²) ≤ (9 / 10 : ℝ) * Metric.diam (A : Set ℝ²) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hD) hDpos]
    have h5 : (NG : ℝ) ≤ (S.card : ℝ) := by linarith
    exact_mod_cast h5
  · have hsqd : Metric.diam (S : Set ℝ²) ^ 2 ≤ Metric.diam (A : Set ℝ²) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hdiam) hD0,
        sq_nonneg (Metric.diam (A : Set ℝ²) - Metric.diam (S : Set ℝ²))]
    have hc0 : (0 : ℝ) ≤ Real.pi / (2 * Real.sqrt 3) := by positivity
    have h := mul_le_mul_of_nonneg_left hsqd hc0
    linarith

/-- `H1` follows from the target. If the target holds, then for large `n` there is no
triangle-free minimizer with `n` points, and `H1` holds for lack of sets. -/
lemma H1_of_target : type_of% @Erdos99.erdos_99 → H1 := by
  intro h
  unfold H1
  refine Filter.Eventually.mono h (fun n hn A hA => ?_)
  obtain ⟨p, hp, q, hq, r, hr, hpqr⟩ := hn A hA.1.1 hA.1.2.1 hA.1.2.2.1
  exact (hA.1.2.2.2 ⟨p, hp, q, hq, r, hr, hpqr⟩).elim

/-- If `H1`, `H2`, `H3` and `H4` hold, the target holds. -/
lemma target_of_hyps : H1 → H2 → H3 → H4 → type_of% @Erdos99.erdos_99 := by
  intro h1 h2 h3 h4
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 h1
  obtain ⟨NG, hNG⟩ := h2
  refine Filter.eventually_atTop.2
    ⟨max N1 ((NG + 44) ^ 2), fun n hn A hcard hA hmin => ?_⟩
  by_contra htri
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : (NG + 44) ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn3 : 3 ≤ n := by nlinarith [Nat.zero_le NG]
  have htri' : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
      dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
    rintro ⟨p, hp, q, hq, r, hr, h⟩
    exact htri ⟨p, hp, q, hq, r, hr, h⟩
  obtain ⟨B, hB⟩ := exists_lex_min
    (fun B : Finset ℝ² => B.card = n ∧ Erdos99.HasMinDist1 B ∧
      IsMinOn (fun C : Finset ℝ² => Metric.diam (C : Set ℝ²))
        {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
      ¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (fun B : Finset ℝ² => ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card)
    (fun B : Finset ℝ² =>
      ((B ×ˢ B).filter (fun z => dist z.1 z.2 = Metric.diam (B : Set ℝ²))).card)
    ⟨A, hcard, hA, hmin, htri'⟩
  have hsub : B.filter (fun p => ∃ q ∈ B, dist p q = 1) ⊆ B := Finset.filter_subset _ _
  have hFP := hN1 n hn1 B hB
  obtain ⟨hcol, hfan, hconn, hrow⟩ := h3 n hn3 B hB
  obtain ⟨hcardS, hdens⟩ :=
    card_and_density_of_surplus hsub hB.1.1 hn2 (h4 B hB.1.2.1) hFP
  exact hNG _ hcardS (separated_of_subset hsub hB.1.2.1)
    (no_unit_triangle_of_subset hsub hB.1.2.2.2) hdens hcol hfan hconn hrow

/-- The step `H2` of the reduction `R2` follows from the target: a set that has the
properties listed in the step and cannot be improved would be a triangle-free minimizer. -/
lemma step_of_target (h : type_of% @Erdos99.erdos_99) : OMA.R_Erdos99_erdos_99_R2.H2 := by
  unfold OMA.R_Erdos99_erdos_99_R2.H2
  filter_upwards [h] with n hn
  intro A hcard hsep hunit _ _ _ _ _ _ _ htri _
  by_contra hno
  have hmin : IsMinOn (fun B : Finset ℝ² => Metric.diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A := by
    intro B hB
    by_contra hlt
    have hlt' : Metric.diam (B : Set ℝ²) < Metric.diam (A : Set ℝ²) := lt_of_not_ge hlt
    exact hno ⟨B, hB.1, fun p hp q hq hpq => hB.2.1 p hp q hq hpq, hlt'⟩
  obtain ⟨p, hp, q, hq, r, hr, hpqr⟩ :=
    hn A hcard ⟨fun p hp q hq hpq => hsep p hp q hq hpq, hunit⟩ hmin
  exact htri ⟨p, hp, q, hq, r, hr, hpqr⟩

/-- The reduction: if `H1`, `H2`, `H3` and `H4` hold, the step `H2` of the reduction `R2`
holds. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos99_erdos_99_R2.H2 :=
  fun h1 h2 h3 h4 => step_of_target (target_of_hyps h1 h2 h3 h4)

end OMA.R_Erdos99_erdos_99_R2_H2_R1
