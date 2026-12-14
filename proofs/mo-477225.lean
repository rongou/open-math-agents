-- Upstream: statements/mo-477225.lean (declaration OMA.S_mo_477225.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_477225
import Mathlib

namespace OMA.S_mo_477225

open MvPolynomial
theorem sb_Q {k : Type*} [Field k] (q : QuadraticCoefficients k) (sc : Bool) :
    ∃ R : ChartRing k, quadOnChart q sc = C (q 0) + X 1 * R := by
  cases sc
  · exact ⟨C (q 1) + C (q 2) * X 0 + C (q 3) * X 1 + C (q 4) * X 1 * X 0 + C (q 5) * X 1 * X 0 ^ 2,
      by unfold quadOnChart; simp only [Bool.false_eq_true, ↓reduceIte]; ring⟩
  · exact ⟨C (q 1) * X 0 + C (q 2) + C (q 3) * X 1 * X 0 ^ 2 + C (q 4) * X 1 * X 0 + C (q 5) * X 1,
      by unfold quadOnChart; simp only [↓reduceIte]; ring⟩

theorem sb_pair {R : Type*} [CommRing R] {a b c d : R} (h1 : a ∈ Ideal.span {c, d})
    (h2 : b ∈ Ideal.span {c, d}) (h3 : c ∈ Ideal.span {a, b}) (h4 : d ∈ Ideal.span {a, b}) :
    Ideal.span {a, b} = Ideal.span {c, d} := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro x (rfl | rfl); exacts [h1, h2]
  · rw [Ideal.span_le]; rintro x (rfl | rfl); exacts [h3, h4]

theorem sb_main : ∀ {k : Type*} [Field k],
    ∀ (a : k) (q : QuadraticCoefficients k) (secondChart : Bool),
      (a ≠ 0 →
        intersectionIdeal a q secondChart =
          Ideal.span {X 1, X 2 + C (q 0 / a) * X 3}) ∧
      (a = 0 → q 0 ≠ 0 →
        intersectionIdeal a q secondChart = Ideal.span {X 1, X 3}) ∧
      (a = 0 → q 0 = 0 →
        intersectionIdeal a q secondChart = Ideal.span {X 1}) := by
  intro k _ a q sc
  obtain ⟨R, hR⟩ := sb_Q q sc
  unfold intersectionIdeal
  rw [hR]
  refine ⟨fun ha => ?_, fun ha hq => ?_, fun ha hq => ?_⟩
  · have hc : C a * C (q 0 / a) = (C (q 0) : ChartRing k) := by
      rw [← C_mul, mul_div_cancel₀ _ ha]
    have h1 : C a⁻¹ * C a = (1 : ChartRing k) := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]
    have h2 : C a⁻¹ * C (q 0) = (C (q 0 / a) : ChartRing k) := by rw [← C_mul, div_eq_inv_mul]
    apply sb_pair
    · exact Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩
    · exact Ideal.mem_span_pair.mpr ⟨R * X 3, C a, by linear_combination (X 3 : ChartRing k) * hc⟩
    · exact Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩
    · exact Ideal.mem_span_pair.mpr ⟨-(C a⁻¹ * R * X 3), C a⁻¹,
        by linear_combination (X 2 : ChartRing k) * h1 + (X 3 : ChartRing k) * h2⟩
  · subst ha
    have h1 : C (q 0)⁻¹ * C (q 0) = (1 : ChartRing k) := by rw [← C_mul, inv_mul_cancel₀ hq, C_1]
    apply sb_pair
    · exact Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩
    · exact Ideal.mem_span_pair.mpr ⟨R * X 3, C (q 0), by rw [C_0]; ring⟩
    · exact Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩
    · exact Ideal.mem_span_pair.mpr ⟨-(C (q 0)⁻¹ * R * X 3), C (q 0)⁻¹,
        by rw [C_0]; linear_combination (X 3 : ChartRing k) * h1⟩
  · subst ha
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.subset_span rfl
      · exact Ideal.mem_span_singleton'.mpr ⟨R * X 3, by rw [hq, C_0]; ring⟩
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

end OMA.S_mo_477225

theorem OMA.solution : type_of% @OMA.S_mo_477225.main := OMA.S_mo_477225.sb_main
