import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1
import Mathlib

/-!
Reduction of `LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1.H2.R1.H2` (monic
irreducible reciprocal integer polynomials of even degree `≥ 4` with Mahler measure `> 1`) by
proving unconditionally that `f.coeff 0 = 1` (from `f.Monic` and `f.reverse = f`), then splitting
the quartic case `f.natDegree = 4` (`H1`) from higher even degrees `6 ≤ f.natDegree` (`H2`) and
combining their uniform gaps via `min c₁ c₂`.
-/

open Polynomial

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1

private lemma coeff_zero_eq_one {f : ℤ[X]} (hmonic : f.Monic) (hrev : f.reverse = f) :
    f.coeff 0 = 1 := by
  have h := Polynomial.coeff_zero_reverse f
  rw [hrev, hmonic.leadingCoeff] at h
  exact h

/-- Quartic (`natDegree = 4`) monic irreducible reciprocal integer polynomials with `coeff 0 = 1`. -/
def H1 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f.reverse = f →
    f.coeff 0 = 1 → f.natDegree = 4 →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f →
    c ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f

/-- Higher even degrees (`6 ≤ natDegree`) for monic irreducible reciprocal integer polynomials
with `coeff 0 = 1`. -/
def H2 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f.reverse = f →
    f.coeff 0 = 1 → Even f.natDegree → 6 ≤ f.natDegree →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f →
    c ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f

theorem main : H1 → H2 →
    OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1.H2 := by
  rintro ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro f hmonic hirr hrev heven hdeg4 hm
  have hc0 := coeff_zero_eq_one hmonic hrev
  by_cases h4 : f.natDegree = 4
  · exact le_trans (min_le_left c₁ c₂) (h1 f hmonic hirr hrev hc0 h4 hm)
  · have h6 : 6 ≤ f.natDegree := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact le_trans (min_le_right c₁ c₂) (h2 f hmonic hirr hrev hc0 heven h6 hm)

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1
