import OMAStatements.S_mo_237129
import Mathlib
-- Credit: @pankajarm

namespace OMA.X199w5C

section

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem pow_succ_idem (p : A) (hpp : p * p = p) (k : ℕ) : p ^ (k + 1) = p := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, hpp]

theorem exp_smul_idem (p : A) (hpp : p * p = p) (z : ℂ) :
    NormedSpace.exp (z • p) = 1 + (Complex.exp z - 1) • p := by
  have hz : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • z ^ n)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • z ^ n) • p) (Complex.exp z • p) :=
    hz.smul_const p
  have h2 : HasSum (fun n : ℕ => if n = 0 then (1 - p) else (0 : A)) (1 - p) :=
    hasSum_ite_eq 0 (1 - p)
  have h3 := h1.add h2
  have h4 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (z • p) ^ n)
      (NormedSpace.exp (z • p)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • p)
  have heq : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (z • p) ^ n) =
      (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • z ^ n) • p +
        (if n = 0 then (1 - p) else (0 : A))) := by
    funext n
    cases n with
    | zero => simp
    | succ k =>
      rw [smul_pow, pow_succ_idem p hpp k, smul_smul]
      simp
  rw [heq] at h4
  rw [h4.unique h3, sub_smul, one_smul]
  abel

theorem mul_form (p : A) (hpp : p * p = p) (c d : ℂ) :
    (1 + c • p) * (1 + d • p) = 1 + (c + d + c * d) • p := by
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hpp,
    add_smul, smul_add, smul_smul]
  rw [mul_comm d c]
  abel

end

theorem solC : type_of% @OMA.S_mo_237129.main := by
  intro A _ _ _ _ _ p hpp hp γ
  have hγ : ∀ t : ℝ, γ t = 1 + (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) • p :=
    fun t => exp_smul_idem p hpp _
  have hstar : ∀ c : ℂ, star (1 + c • p) = 1 + (starRingEnd ℂ c) • p := by
    intro c
    rw [star_add, star_one, star_smul, hp]
    rfl
  have hconj : ∀ t : ℝ, starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = 1 := by
    intro t
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [show 2 * (Real.pi : ℂ) * -Complex.I * (t : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)
      = 0 by ring, Complex.exp_zero]
  refine ⟨hγ, ?_, ?_, ?_, ?_⟩
  · intro s t
    rw [hγ, hγ, hγ, mul_form p hpp]
    congr 2
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  · rw [hγ]
    simp
  · rw [hγ]
    simp
  · intro t
    rw [hγ, hstar]
    have hc := hconj t
    constructor
    · rw [mul_form p hpp]
      rw [show starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) +
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) +
          starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) = 0 by
        rw [map_sub, map_one]; linear_combination hc]
      simp
    · rw [mul_form p hpp]
      rw [show (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) +
          starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) +
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) *
          starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) = 0 by
        rw [map_sub, map_one]; linear_combination hc]
      simp

end OMA.X199w5C

theorem OMA.solution : type_of% @OMA.S_mo_237129.main := OMA.X199w5C.solC
