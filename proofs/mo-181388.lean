import OMAStatements.S_mo_181388
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_181388.main := by
  constructor
  · -- Part 1: Two-sided hypercontractivity sandwich on [ρ₀, 1]
    intro Q ρ₀ ρ hanti hρ₀ hρ₀ρ hρ1
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ₀ hρ₀ρ
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    have hmem_ρ₀ : ρ₀ ∈ Ioc (0 : ℝ) 1 := ⟨hρ₀, le_trans hρ₀ρ hρ1⟩
    have hmem_ρ : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ_pos, hρ1⟩
    have hmem_1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hlow : (1 : ℝ) ^ 2 * (Q 1 - 1) ≤ ρ ^ 2 * (Q ρ - 1) := hanti hmem_ρ hmem_1 hρ1
    have hhigh : ρ ^ 2 * (Q ρ - 1) ≤ ρ₀ ^ 2 * (Q ρ₀ - 1) := hanti hmem_ρ₀ hmem_ρ hρ₀ρ
    constructor
    · have : (Q 1 - 1) / ρ ^ 2 ≤ Q ρ - 1 := by
        rw [div_le_iff₀ hρ2_pos]
        linarith
      linarith
    · have : Q ρ - 1 ≤ (ρ₀ ^ 2 / ρ ^ 2) * (Q ρ₀ - 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ2_pos]
        linarith
      linarith
  · -- Part 2: Exact Gaussian Mehler formula and critical integrability threshold
    intro α ρ x hα hα2 hρ hρ1
    have h1mρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    have hdenom_pos : 0 < 1 - 2 * α * (1 - ρ ^ 2) := by nlinarith
    have hdenom_ne : 1 - 2 * α * (1 - ρ ^ 2) ≠ 0 := ne_of_gt hdenom_pos
    set b : ℝ := (1 - 2 * α * (1 - ρ ^ 2)) / 2
    have hb_pos : 0 < b := by positivity
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    set c : ℝ := 2 * α * ρ * Real.sqrt (1 - ρ ^ 2) * x
    set shift : ℝ := c / (2 * b)
    constructor
    · -- Complete the square in the integrand
      have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1mρ2
      have hexp_eq : ∀ y : ℝ,
          Real.exp (α * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2) * Real.exp (-(y ^ 2) / 2) =
            Real.exp (α * ρ ^ 2 * x ^ 2 / (1 - 2 * α * (1 - ρ ^ 2))) *
              Real.exp (-b * (y - shift) ^ 2) := by
        intro y
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have h1 : α * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 + -(y ^ 2) / 2 =
            α * ρ ^ 2 * x ^ 2 + c * y - b * y ^ 2 := by
          calc α * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2 + -(y ^ 2) / 2
              = α * ρ ^ 2 * x ^ 2 + 2 * α * ρ * Real.sqrt (1 - ρ ^ 2) * x * y +
                  α * Real.sqrt (1 - ρ ^ 2) ^ 2 * y ^ 2 - y ^ 2 / 2 := by ring
            _ = α * ρ ^ 2 * x ^ 2 + c * y - b * y ^ 2 := by rw [hsq]; dsimp [b, c]; ring
        have h2 : α * ρ ^ 2 * x ^ 2 / (1 - 2 * α * (1 - ρ ^ 2)) + -b * (y - shift) ^ 2 =
            α * ρ ^ 2 * x ^ 2 + c * y - b * y ^ 2 := by
          have hc2 : c ^ 2 / (4 * b) =
              2 * α ^ 2 * ρ ^ 2 * (1 - ρ ^ 2) * x ^ 2 / (1 - 2 * α * (1 - ρ ^ 2)) := by
            have hcsq : c ^ 2 = 4 * α ^ 2 * ρ ^ 2 * (1 - ρ ^ 2) * x ^ 2 := by
              dsimp [c]
              calc (2 * α * ρ * Real.sqrt (1 - ρ ^ 2) * x) ^ 2
                  = 4 * α ^ 2 * ρ ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 * x ^ 2 := by ring
                _ = 4 * α ^ 2 * ρ ^ 2 * (1 - ρ ^ 2) * x ^ 2 := by rw [hsq]
            rw [hcsq]
            dsimp [b]
            field_simp [hdenom_ne]
          have hcomp : -b * (y - shift) ^ 2 = -b * y ^ 2 + c * y - c ^ 2 / (4 * b) := by
            dsimp [shift]
            field_simp [hb_ne]
            ring
          have hdiff : α * ρ ^ 2 * x ^ 2 / (1 - 2 * α * (1 - ρ ^ 2)) -
              2 * α ^ 2 * ρ ^ 2 * (1 - ρ ^ 2) * x ^ 2 / (1 - 2 * α * (1 - ρ ^ 2)) =
              α * ρ ^ 2 * x ^ 2 := by
            rw [← sub_div, div_eq_iff hdenom_ne]
            ring
          rw [hcomp, hc2]
          linarith
        linarith
      simp_rw [hexp_eq, integral_const_mul]
      have htrans : (∫ y : ℝ, Real.exp (-b * (y - shift) ^ 2)) =
          ∫ y : ℝ, Real.exp (-b * y ^ 2) :=
        MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => Real.exp (-b * y ^ 2)) shift
      rw [htrans, integral_gaussian b]
      have hsqrt : (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / b) =
          1 / Real.sqrt (1 - 2 * α * (1 - ρ ^ 2)) := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hrat : Real.pi / b = 2 * Real.pi / (1 - 2 * α * (1 - ρ ^ 2)) := by
          dsimp [b]
          field_simp [hdenom_ne]
        rw [hrat, Real.sqrt_div (by positivity)]
        have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [hsq_ne]
      calc
        (1 / Real.sqrt (2 * Real.pi)) *
            (Real.exp (α * ρ ^ 2 * x ^ 2 / (1 - 2 * α * (1 - ρ ^ 2))) * Real.sqrt (Real.pi / b))
            = ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / b)) *
                Real.exp (α * ρ ^ 2 * x ^ 2 / (1 - 2 * α * (1 - ρ ^ 2))) := by ring
        _ = (1 / Real.sqrt (1 - 2 * α * (1 - ρ ^ 2))) *
              Real.exp (α * ρ ^ 2 * x ^ 2 / (1 - 2 * α * (1 - ρ ^ 2))) := by rw [hsqrt]
    · -- Critical integrability exponent threshold
      intro q
      have hcoeff_pos : 0 < α * ρ ^ 2 / (1 - 2 * α * (1 - ρ ^ 2)) := by positivity
      have hval : (1 / 2 : ℝ) / (α * ρ ^ 2 / (1 - 2 * α * (1 - ρ ^ 2))) =
          1 + (1 - 2 * α) / (2 * α * ρ ^ 2) := by
        have hαρ : α * ρ ^ 2 ≠ 0 := by positivity
        field_simp [hdenom_ne, hαρ]
        ring
      rw [← lt_div_iff₀ hcoeff_pos, hval]
