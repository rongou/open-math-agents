import OMAStatements.S_mo_468544
import Mathlib

namespace OMA.MO468544

open OMA.S_mo_468544

open OMA.S_mo_468544

/-- The sample points: an eighth of a turn plus half turns. -/
noncomputable def pt (k : ℕ) : ℝ := Real.pi / 4 + k * Real.pi

theorem sin_pt (k : ℕ) : Real.sin (2 * pt k) = 1 := by
  have h : 2 * pt k = Real.pi / 2 + k * (2 * Real.pi) := by unfold pt; ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

theorem cos_pt (k : ℕ) : Real.cos (2 * pt k) = 0 := by
  have h : 2 * pt k = Real.pi / 2 + k * (2 * Real.pi) := by unfold pt; ring
  rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]

theorem gap_pos : 0 < a - c := by
  unfold a c
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem c_pos : 0 < c := by unfold c; norm_num

theorem gap_pt (k : ℕ) : gap (pt k) = a - c := by
  unfold gap; rw [sin_pt]; ring

theorem grade_pt (k : ℕ) : OMA.S_mo_468544.grade (pt k) = 0 := by
  unfold OMA.S_mo_468544.grade; exact cos_pt k

theorem vx_pt (k : ℕ) : vx (pt k) = 0 := by
  unfold vx; rw [grade_pt]; simp

theorem vy_pt (k : ℕ) : vy (pt k) = 1 := by
  unfold vy; rw [sin_pt, gap_pt, mul_one]; exact div_self gap_pos.ne'

theorem cx_pt (k : ℕ) : cx (pt k) = pt k := by
  unfold cx; rw [vx_pt]; ring

theorem cy_pt (k : ℕ) : cy (pt k) = a + c := by
  unfold cy; rw [vy_pt]; ring

theorem cy'_pt (k : ℕ) : cy' (pt k) = 0 := by
  unfold cy'; rw [vx_pt]; simp

theorem cy''_pt (k : ℕ) : cy'' (pt k) = -c / (a - c) ^ 2 := by
  unfold cy''; rw [vy_pt, vx_pt, gap_pt]; ring

theorem kin_pt (k : ℕ) :
    kineticFactor (pt k) = (1 + c / (a - c)) ^ 2 + (3 / 16) / (a - c) ^ 2 := by
  unfold kineticFactor cx'; rw [cy'_pt, vy_pt, gap_pt]; ring

theorem key (g cθ sθ E u x d c A K : ℝ) (hd : 0 < d) (hc : 0 < c) (hK : 0 < K)
    (hgs : 0 < g * sθ) (hu : u / 2 * K + g * (A * cθ - x * sθ) = E)
    (hn : 0 ≤ -c / d ^ 2 * u + g * cθ) :
    x ≤ (g * cθ * d ^ 2 / c / 2 * K - E + g * A * cθ) / (g * sθ) := by
  have h2 : 0 < d ^ 2 := pow_pos hd 2
  have h3 : 0 ≤ g * cθ * d ^ 2 - c * u := by
    have h4 := mul_nonneg hn h2.le
    have e : (-c / d ^ 2 * u + g * cθ) * d ^ 2 =
        g * cθ * d ^ 2 - c * u * (d ^ 2 / d ^ 2) := by ring
    rw [div_self h2.ne', mul_one] at e
    linarith
  have h5 : u ≤ g * cθ * d ^ 2 / c := by
    rw [le_div_iff₀ hc]; linarith
  have h6 : u / 2 * K ≤ g * cθ * d ^ 2 / c / 2 * K :=
    mul_le_mul_of_nonneg_right (by linarith) hK.le
  rw [le_div_iff₀ hgs]
  have e4 : x * (g * sθ) = u / 2 * K - E + g * A * cθ := by
    linear_combination (-1 : ℝ) * hu
  linarith

theorem main' :
    ∀ g θ : ℝ, 0 < g → 0 < Real.sin θ →
      ¬ ∃ (x₀ E : ℝ) (u : ℝ → ℝ),
        ∀ x > x₀, 0 ≤ u x ∧ DifferentiableAt ℝ u x ∧
          u x / 2 * kineticFactor x + potential g θ x = E ∧
          0 ≤ normalReaction g θ u x := by
  intro g θ hg hs
  rintro ⟨x₀, E, u, h⟩
  have hd : 0 < a - c := gap_pos
  have h2 : 0 < (a - c) ^ 2 := pow_pos hd 2
  have hK : 0 < (1 + c / (a - c)) ^ 2 + (3 / 16) / (a - c) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (by norm_num) h2)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (g * Real.cos θ * (a - c) ^ 2 / c / 2 *
      ((1 + c / (a - c)) ^ 2 + (3 / 16) / (a - c) ^ 2) - E + g * (a + c) * Real.cos θ) /
      (g * Real.sin θ) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max x₀ M / Real.pi)
  have hpi := Real.pi_pos
  have hk2 : max x₀ M < k * Real.pi := by rwa [div_lt_iff₀ hpi] at hk
  have hpt : max x₀ M < pt k := by unfold pt; linarith
  have hx : pt k > x₀ := lt_of_le_of_lt (le_max_left _ _) hpt
  have hx2 : M < pt k := lt_of_le_of_lt (le_max_right _ _) hpt
  obtain ⟨-, -, hen, hnr⟩ := h (pt k) hx
  rw [kin_pt] at hen
  unfold potential at hen
  rw [cy_pt, cx_pt] at hen
  unfold normalReaction at hnr
  rw [cy''_pt, cy'_pt, grade_pt] at hnr
  have hnr2 : 0 ≤ -c / (a - c) ^ 2 * u (pt k) + g * Real.cos θ := by
    have e : -c / (a - c) ^ 2 * u (pt k) + 0 * (deriv u (pt k) / 2) -
        0 * (cx'' (pt k) * u (pt k) + cx' (pt k) * (deriv u (pt k) / 2)) +
        g * (Real.cos θ + 0 * Real.sin θ) = -c / (a - c) ^ 2 * u (pt k) + g * Real.cos θ := by
      ring
    rw [e] at hnr
    exact hnr
  have hfin := key g (Real.cos θ) (Real.sin θ) E (u (pt k)) (pt k) (a - c) c (a + c) _ hd c_pos hK
    (mul_pos hg hs) hen hnr2
  rw [← hM] at hfin
  linarith

end OMA.MO468544

theorem OMA.solution : type_of% @OMA.S_mo_468544.main := by
  exact OMA.MO468544.main'
