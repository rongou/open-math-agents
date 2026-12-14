import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2
import Mathlib

/-! Separate transport of the exact Euler coefficients from rational modularity
at the conductor. Fricke acts by a scalar on the matched form; its involution
forces the sign. The period-one q-expansion gives the logarithmic profile. -/
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R1

open MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Real

private lemma empty_kernel {d : ℕ} (hd : d = 1) (x : ℝ) :
    (∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) = Real.exp (-x) := by
  subst d
  simp [volume_pi, Measure.real]

private lemma sign_of_reflection {g : ℝ → ℂ} {a : ℂ}
    (h : ∀ t, g (-t) = a * g t) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ t, g (-t) = ε * g t := by
  by_cases hg : ∃ t, g t ≠ 0
  · obtain ⟨t, ht⟩ := hg
    have ht' := h (-t)
    rw [neg_neg, h t, ← mul_assoc, ← sq] at ht'
    have hEq : a ^ 2 * g t = 1 * g t := by simpa only [one_mul] using ht'.symm
    have ha : a ^ 2 = 1 := mul_right_cancel₀ ht hEq
    have he : (a - 1) * (a + 1) = 0 := by linear_combination ha
    refine ⟨a, ?_, h⟩
    rcases mul_eq_zero.mp he with he | he
    · exact Or.inl (sub_eq_zero.mp he)
    · exact Or.inr (eq_neg_of_add_eq_zero_left he)
  · push Not at hg
    exact ⟨1, Or.inl rfl, fun t => by simp [hg]⟩

private lemma profile_of_fricke {N : ℕ} (hN : 0 < N) (f : CuspForm (Gamma0 N) 2)
    (a : ℕ → ℂ) (ha : ∀ n, (qExpansion 1 f).coeff n = a n) {lam : ℂ}
    (hF : ∀ z w : ℍ, (w : ℂ) = -1 / ((N : ℂ) * (z : ℂ)) →
      f w = lam * (N : ℂ) * (z : ℂ)^2 * f z) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℝ, (Real.exp (-t) : ℂ) * (∑' n : ℕ, a n * (Real.exp (-(c * n * Real.exp (-t))) : ℂ)) =
        ε * ((Real.exp t : ℂ) * (∑' n : ℕ, a n * (Real.exp (-(c * n * Real.exp t)) : ℂ))) := by
  let B : ℝ := Real.sqrt N
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hB : 0 < B := Real.sqrt_pos.2 hNr
  have hNB : (N : ℝ) = B ^ 2 := (Real.sq_sqrt hNr.le).symm
  let c : ℝ := 2 * Real.pi / B
  have hc : 0 < c := div_pos Real.two_pi_pos hB
  let z (t : ℝ) : ℍ := ⟨((Real.exp t / B : ℝ) : ℂ) * Complex.I, by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero] using div_pos (Real.exp_pos t) hB⟩
  have hz (t : ℝ) : (z t : ℂ) = (Real.exp t : ℂ) / (B : ℂ) * Complex.I := by simp [z]
  have hnB : (N : ℂ) = (B : ℂ)^2 := by exact_mod_cast hNB
  have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hR (t : ℝ) : (z (-t) : ℂ) = -1 / ((N : ℂ) * (z t : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (z t).ne_zero)]
    rw [hz, hz, hnB, Real.exp_neg, Complex.ofReal_inv]
    field_simp [hBc, Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne']
    norm_num [Complex.I_sq]
  have hW (t : ℝ) : (N : ℂ) * (z t : ℂ)^2 = -((Real.exp t : ℂ)^2) := by
    rw [hz, hnB, mul_pow, Complex.I_sq]
    field_simp [hBc]
  have hp : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨(Gamma0 N : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods one_pos hp⟩
  have hq (t : ℝ) : (∑' n : ℕ, a n * (Real.exp (-(c * n * Real.exp t)) : ℂ)) = f (z t) := by
    have h := (ModularForm.hasSum_qExpansion f one_pos hp (z t)).tsum_eq
    rw [← h]
    apply tsum_congr
    intro n
    rw [ha]
    congr 1
    rw [Complex.ofReal_exp, Function.Periodic.qParam, ← Complex.exp_nat_mul, hz]
    congr 1
    push_cast
    simp only [div_one, c, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hBc]
    ring_nf
    simp [Complex.I_sq]
  refine ⟨c, hc, ?_⟩
  let g : ℝ → ℂ := fun t => (Real.exp t : ℂ) * f (z t)
  suffices hg : ∀ t : ℝ, g (-t) = -lam * g t by
    obtain ⟨ε, hε, h⟩ := sign_of_reflection hg
    exact ⟨ε, hε, fun t => by simpa only [hq, g] using h t⟩
  intro t
  dsimp only [g]
  rw [hF (z t) (z (-t)) (hR t), mul_assoc lam, hW, Real.exp_neg, Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne']

/-- Transport of the Euler coefficients across a degree-one extension. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ E₀ : WeierstrassCurve.Affine ℚ, E₀.IsElliptic ∧ ∀ n : ℕ, E.LFunction n = E₀.LFunction n

/-- Rational modularity with exact Euler coefficients (including bad primes)
and the Fricke eigenline at the positive level. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (f : CuspForm (Gamma0 N) 2) (lam : ℂ),
      0 < N ∧ (∀ n : ℕ, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
      ∀ z w : ℍ, (w : ℂ) = -1 / ((N : ℂ) * (z : ℂ)) →
        f w = lam * (N : ℂ) * (z : ℂ)^2 * f z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2.H1 := by
  intro transport modularity K _ _ _ E _ hd d W g
  obtain ⟨E₀, hE₀, ha⟩ := transport K E hd
  have := hE₀
  obtain ⟨N, f, lam, hN, hf, hF⟩ := modularity E₀
  have hf' (n : ℕ) : (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by rw [hf, ha]
  obtain ⟨c, hc, ε, hε, h⟩ := profile_of_fricke hN f _ hf' hF
  have hW (x : ℝ) : W x = Real.exp (-x) := empty_kernel hd x
  refine ⟨c, hc, ε, hε, fun t => ?_⟩
  simpa only [g, hW] using h t

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R1
