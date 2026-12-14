import OMAReductions.R_Erdos159_erdos_159_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local radius-two bound suffices in the low maximum degree case

The extraction step asks for a radius-two ball large enough to recover the
ambient order using its square root. The local Ramsey estimate is imposed
only on the induced graph on that ball. Combining the two estimates halves
the exponent saving.
-/

-- Credit: @Ho2ru

namespace OMA.R_Erdos159_erdos_159_R2_H1_R1

open scoped Classical
open SimpleGraph

/-- Extract a large radius-two ball from a nonempty graph of girth at least five. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n → 0 < m →
    ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
    ¬ (completeGraph (Fin n)).IsContained Gᶜ →
    ∃ (B : Finset (Fin m)) (center : Fin m),
      (center ∈ B ∧ ∀ z ∈ B, z = center ∨ G.Adj center z ∨
          ∃ u ∈ B, G.Adj center u ∧ G.Adj u z) ∧
        (m : ℝ) ≤ 2 * (n : ℝ) * (Real.sqrt (B.card : ℝ) + 1)

/-- A uniform power saving for induced radius-two balls with the local restrictions. -/
def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (B : Finset (Fin m)) (center : Fin m), 1 ≤ n →
      (center ∈ B ∧ ∀ z ∈ B, z = center ∨ G.Adj center z ∨
          ∃ u ∈ B, G.Adj center u ∧ G.Adj u z) →
      ¬ (cycleGraph 4).IsContained (G.induce (B : Set (Fin m))) →
      (G.induce (B : Set (Fin m))).CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained (Gᶜ.induce (B : Set (Fin m))) →
      (∀ v ∈ B, 2 * (B.filter (G.Adj v)).card ≤ n) →
      (B.card : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R2.H1 := by
  rintro hextract ⟨ε, A, hε, hA, hballs⟩
  let e : ℝ := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have heε : e ≤ ε := min_le_left _ _
  have he1 : e ≤ 1 := min_le_right _ _
  have hA0 : 0 ≤ A := (zero_le_one : (0 : ℝ) ≤ 1).trans hA
  refine ⟨e / 2, 2 * (Real.sqrt A + 1), by positivity, ?_, ?_⟩
  · linarith [Real.sqrt_nonneg A]
  intro n m G hn hC4 hC3 hind hdeg
  by_cases hm : m = 0
  · rw [hm, Nat.cast_zero]
    positivity
  obtain ⟨B, center, hB, hsize⟩ := hextract n m G hn (Nat.pos_of_ne_zero hm) hC4 hC3 hind
  have hC4B : ¬ (cycleGraph 4).IsContained (G.induce (B : Set (Fin m))) :=
    fun h => hC4 (h.trans ⟨SimpleGraph.Copy.induce G _⟩)
  have hC3B : (G.induce (B : Set (Fin m))).CliqueFree 3 :=
    (cliqueFree_induce_iff G _ 3).mpr hC3.cliqueFreeOn
  have hindB : ¬ (completeGraph (Fin n)).IsContained (Gᶜ.induce (B : Set (Fin m))) :=
    fun h => hind (h.trans ⟨SimpleGraph.Copy.induce Gᶜ _⟩)
  have hdegB : ∀ v ∈ B, 2 * (B.filter (G.Adj v)).card ≤ n := by
    intro v _
    have hsub : B.filter (G.Adj v) ⊆ Finset.univ.filter (G.Adj v) :=
      Finset.filter_subset_filter (G.Adj v) (Finset.subset_univ B)
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans (hdeg v)
  have hcard := hballs n m G B center hn hB hC4B hC3B hindB hdegB
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR0 : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hcard' : (B.card : ℝ) ≤ A * (n : ℝ) ^ (2 - e) :=
    hcard.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (sub_le_sub_left heε 2)) hA0)
  have hsqrt : Real.sqrt (B.card : ℝ) ≤ Real.sqrt A * (n : ℝ) ^ (1 - e / 2) := by
    calc
      Real.sqrt (B.card : ℝ) ≤ Real.sqrt (A * (n : ℝ) ^ (2 - e)) :=
        Real.sqrt_le_sqrt hcard'
      _ = Real.sqrt A * (n : ℝ) ^ (1 - e / 2) := by
        rw [Real.sqrt_mul hA0, Real.sqrt_eq_rpow ((n : ℝ) ^ (2 - e)),
          ← Real.rpow_mul hnR0.le]
        rw [show (2 - e) * (1 / 2 : ℝ) = 1 - e / 2 by ring]
  have hone : 1 ≤ (n : ℝ) ^ (1 - e / 2) := Real.one_le_rpow hnR (by linarith)
  calc
    (m : ℝ) ≤ 2 * (n : ℝ) * (Real.sqrt (B.card : ℝ) + 1) := hsize
    _ ≤ 2 * (n : ℝ) * ((Real.sqrt A + 1) * (n : ℝ) ^ (1 - e / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul, one_mul]
      exact add_le_add hsqrt hone
    _ = 2 * (Real.sqrt A + 1) * (n : ℝ) ^ (2 - e / 2) := by
      rw [show (2 : ℝ) - e / 2 = 1 + (1 - e / 2) by ring,
        Real.rpow_add hnR0, Real.rpow_one]
      ring

end OMA.R_Erdos159_erdos_159_R2_H1_R1
