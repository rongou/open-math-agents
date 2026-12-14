import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
# Concentration of projected affine parameters

A lower bound on the collision sum extracts one dense fibre.
All three edge parameters then agree, so one real number suffices.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical BigOperators

/-- The geometric estimate on the average size of a parameter fibre. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 / 1296 → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ U : Finset (S × S × S), ExplicitDisjoint U → μ * (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) →
  (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
    (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
    (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) →
  (∃ c : S → Fin 3, ∀ e ∈ U, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ U,
    μ * (S.card : ℝ) ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
    μ * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
    μ * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) →
  (∀ x : S,
    3 * (U.filter (fun f => f.1 = x)).card ≤ S.card - 1 ∧
    3 * (U.filter (fun f => f.2.1 = x)).card ≤ S.card - 1 ∧
    3 * (U.filter (fun f => f.2.2 = x)).card ≤ S.card - 1) →
  let t := fun e : S × S × S =>
    ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0) / ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0)
  (U.card : ℝ) * (η * (S.card : ℝ) ^ 2) ≤
    ∑ e ∈ U, ((U.filter (fun f => t f = t e)).card : ℝ)

/-- Eliminate the three real coordinates along a common-parameter triangle. -/
def H2 : Prop :=
  ∀ x y z p q r t : ℝ, x ≠ y → x ≠ q → r ≠ y →
    (p - x) / (y - x) = t → (z - x) / (q - x) = t → (z - r) / (y - r) = t →
    (q - z) / (q - x) * ((p - x) / (y - p)) / ((z - r) / (y - r)) =
      (1 - t) * (t / (1 - t)) / t

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1.H2 := by
  intro energy coord μ hμ hu
  obtain ⟨η, hη, N, bound⟩ := energy μ hμ hu
  refine ⟨1, η, hη, N + 1, ?_⟩
  intro S hS general U disj dense inj shape color low high
  let t := fun e : S × S × S =>
    ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0) / ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0)
  let F := fun e : S × S × S => U.filter (fun f => t f = t e)
  have total : (U.card : ℝ) * (η * (S.card : ℝ) ^ 2) ≤ ∑ e ∈ U, ((F e).card : ℝ) :=
    bound S (by omega) general U disj dense inj shape color low high
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have un : U.Nonempty := by
    have h : 0 < (U.card : ℝ) := lt_of_lt_of_le (by positivity) dense
    exact card_pos.mp (by exact_mod_cast h)
  have large : ∃ e ∈ U, η * (S.card : ℝ) ^ 2 ≤ ((F e).card : ℝ) := by
    by_contra! h
    have small : ∑ e ∈ U, ((F e).card : ℝ) < ∑ _e ∈ U, η * (S.card : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty un h
    exact total.not_gt (by simpa only [sum_const, nsmul_eq_mul] using small)
  obtain ⟨e, _, he⟩ := large
  refine ⟨F e, filter_subset _ _, he, {(1 - t e) * (t e / (1 - t e)) / t e}, ?_, ?_⟩
  · simp
  intro x y z p q r hp hq hr _ _
  obtain ⟨hpU, ep⟩ := mem_filter.mp hp
  obtain ⟨hqU, eq⟩ := mem_filter.mp hq
  obtain ⟨hrU, er⟩ := mem_filter.mp hr
  apply mem_singleton.mpr
  exact coord ((x : ℝ²) 0) ((y : ℝ²) 0) ((z : ℝ²) 0)
    ((p : ℝ²) 0) ((q : ℝ²) 0) ((r : ℝ²) 0) (t e)
    (shape _ hpU).2.2.2.2.2.1 (shape _ hqU).2.2.2.2.2.1 (shape _ hrU).2.2.2.2.2.1
    ep eq er

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1
