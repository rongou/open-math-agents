import OMAStatements.S_mo_264804

namespace OMA.P_mo_264804

open scoped TensorProduct
open OMA.S_mo_264804 TensorProduct

noncomputable def v (a b : ℂ) : H := WithLp.toLp 2 ![a, b]

lemma nv (u : H) : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma sv (a b : ℂ) : v a b = a • v 1 0 + b • v 0 1 := by
  ext i; fin_cases i <;> simp [v]

noncomputable def W : (H ⊗[ℂ] H) ⊗[ℂ] H :=
  (v 1 0 ⊗ₜ v 1 0) ⊗ₜ v 0 1 + (v 1 0 ⊗ₜ v 0 1) ⊗ₜ v 1 0 + (v 0 1 ⊗ₜ v 1 0) ⊗ₜ v 1 0

@[simp] lemma tc (x y z : H) (i j k) :
    toCoord3 ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) i j k = x i * y j * z k := by
  simp [toCoord3, toCoord2]

@[simp] lemma tW (i j k : Fin 2) :
    toCoord3 W i j k = if (i : ℕ) + j + k = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [W, v]

lemma hW : hilbNorm W = √3 := by
  norm_num [hilbNorm, Fin.sum_univ_two]

lemma iW : injNorm W ≤ 2 / √3 := by
  refine csSup_le ⟨_, 0, 0, 0, by simp, by simp, by simp, rfl⟩ ?_
  rintro _ ⟨u, v, z, hu, hv, hz, rfl⟩
  have h : innerT W ((u ⊗ₜ v) ⊗ₜ z) = u 0 * (v 0 * z 1 + v 1 * z 0) + u 1 * v 0 * z 0 := by
    simp [innerT, Fin.sum_univ_two]; ring
  have h4 : ‖innerT W ((u ⊗ₜ v) ⊗ₜ z)‖ ≤
      ‖u 0‖ * (‖v 0‖ * ‖z 1‖ + ‖v 1‖ * ‖z 0‖) + ‖u 1‖ * ‖v 0‖ * ‖z 0‖ := by
    rw [h]; refine (norm_add_le _ _).trans ?_; simp only [norm_mul]; gcongr
    exact (norm_add_le _ _).trans (by simp)
  have h1 : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 ≤ 1 := by nlinarith [nv u, norm_nonneg u]
  have h2 : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤ 1 := by nlinarith [nv v, norm_nonneg v]
  have h3 : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≤ 1 := by nlinarith [nv z, norm_nonneg z]
  have h5 : 0 ≤ ‖v 1‖ * ‖z 1‖ := by positivity
  have t : (2 / √3) ^ 2 = 4 / 3 := by simp [div_pow]; norm_num
  have t0 : 0 < 2 / √3 := by positivity
  have h0 := norm_nonneg (innerT W ((u ⊗ₜ v) ⊗ₜ z))
  generalize ‖u 0‖ = a, ‖u 1‖ = b, ‖v 0‖ = c, ‖v 1‖ = d, ‖z 0‖ = e, ‖z 1‖ = f at *
  have h6 : c * e ≤ 1 - d * f := by nlinarith [sq_nonneg (c - e), sq_nonneg (d - f)]
  have h7 : (a * (c * f + d * e) + b * c * e) ^ 2 ≤ 4 / 3 := by
    nlinarith [sq_nonneg (a * (c * e) - b * (c * f + d * e)), sq_nonneg (d * f - 1 / 3),
      mul_nonneg (sub_nonneg.2 h1) (add_nonneg (sq_nonneg (c * f + d * e)) (sq_nonneg (c * e))),
      mul_nonneg (sub_nonneg.2 h2) (add_nonneg (sq_nonneg e) (sq_nonneg f)),
      mul_le_mul_of_nonneg_right h6 h5]
  nlinarith

lemma pW : projNorm W ≤ 3 * √3 / 2 := by
  have h3 : √3 ^ 2 = 3 := by simp
  have r : √3 * √(1 / 3) = 1 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  obtain ⟨a, b, c, w, hw, hk, hn, hab, hc⟩ : ∃ a b c w : ℂ, w ^ 2 + w + 1 = 0 ∧
      3 * c * a ^ 2 * b = 1 ∧ ‖w‖ = 1 ∧ ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ ‖c‖ = √3 / 2 := by
    refine ⟨(√(2 / 3) : ℝ), (√(1 / 3) : ℝ), (√3 / 2 : ℝ), -1 / 2 + (√3 / 2 : ℝ) * Complex.I,
      Complex.ext (by simp [pow_two]; nlinarith) (by simp [pow_two]; ring), ?_, ?_, ?_, ?_⟩
    · norm_cast; rw [Real.sq_sqrt (by norm_num)]; linear_combination r
    · rw [Complex.norm_eq_sqrt_sq_add_sq]; simp; norm_num [div_pow]
    · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt, Real.sq_sqrt] <;> norm_num
    · simp
  let x := ![v a b, v a (w * b), v a (w ^ 2 * b)]
  refine csInf_le ⟨0, ?_⟩ ⟨3, ![c, c * w ^ 2, c * w], x, x, x, fun j => ?_, ?_, ?_⟩
  · rintro _ ⟨m, c', x', y', z', _, _, rfl⟩
    positivity
  · have : ‖x j‖ ^ 2 ≤ 1 := by
      fin_cases j <;> simp [x, nv, v, hn, hab]
    have := norm_nonneg (x j)
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have key : W = c • ((v a b ⊗ₜ v a b) ⊗ₜ v a b) +
        (c * w ^ 2) • ((v a (w * b) ⊗ₜ v a (w * b)) ⊗ₜ v a (w * b)) +
        (c * w) • ((v a (w ^ 2 * b) ⊗ₜ v a (w ^ 2 * b)) ⊗ₜ v a (w ^ 2 * b)) := by
      simp only [W, sv a, add_tmul, tmul_add, ← smul_tmul', tmul_smul, smul_add, smul_smul]
      match_scalars <;> first
        | linear_combination (-(c * a ^ 3)) * hw
        | linear_combination (c * a ^ 3) * hw
        | linear_combination (-1 : ℂ) * hk + (-2 * c * a ^ 2 * b * (w - 1)) * hw
        | linear_combination hk + (2 * c * a ^ 2 * b * (w - 1)) * hw
        | linear_combination (-c * a * b ^ 2 * (1 + (w ^ 2 + w) * (w - 1))) * hw
        | linear_combination (c * a * b ^ 2 * (1 + (w ^ 2 + w) * (w - 1))) * hw
        | linear_combination (-c * b ^ 3 * (1 + (w - 1) * (w ^ 2 + w ^ 4 + w))) * hw
    simpa [Fin.sum_univ_three, x] using key
  · simp [Fin.sum_univ_three, hn, hc]
    ring

end OMA.P_mo_264804

open OMA.S_mo_264804 OMA.P_mo_264804

theorem OMA.solution : type_of% @OMA.S_mo_264804.main := by
  refine ⟨W, ?_⟩
  rintro ⟨N, hN, l, -, -, -, -, -, hp, hh, hi⟩
  have hle i : ‖l i‖ ≤ injNorm W := hi ▸ Finset.le_sup' (‖l ·‖) (Finset.mem_univ i)
  have hq : ∑ i, ‖l i‖ ^ 2 = 3 := by
    rw [hW, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)] at hh
    exact hh.trans (Real.mul_self_sqrt (by norm_num))
  have hM := (norm_nonneg _).trans (hle ⟨0, hN⟩)
  have a1 : injNorm W * √3 ≤ 2 := (le_div_iff₀ (by positivity)).1 iW
  have a2 := mul_le_mul_of_nonneg_left (hp ▸ pW) hM
  have h3 : √3 ^ 2 = 3 := by simp
  generalize injNorm W = M at *
  have hs : ∑ i, ‖l i‖ * (M - ‖l i‖) = M * ∑ i, ‖l i‖ - 3 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← sq, hq, Finset.mul_sum, mul_comm]
  have h0 : 0 ≤ ∑ i, ‖l i‖ * (M - ‖l i‖) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by simp) (by linarith [hle i])
  have a3 : M * √3 = 2 := by nlinarith
  have hM2 : M ^ 2 = 4 / 3 := by
    have := congrArg (· ^ 2) a3
    simp only [mul_pow, h3] at this
    linarith
  have hc i : ‖l i‖ ^ 2 = 4 / 3 * ((if l i = 0 then 0 else 1 : ℕ) : ℝ) := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (norm_nonneg (l j)) (sub_nonneg.2 (hle j))).1 (by nlinarith) i (Finset.mem_univ i)
    split_ifs with h
    · simp [h]
    · rcases mul_eq_zero.1 this with h' | h'
      · simp_all
      · rw [← hM2]; simp [show ‖l i‖ = M by linarith]
  rw [Finset.sum_congr rfl fun i _ => hc i, ← Finset.mul_sum, ← Nat.cast_sum] at hq
  have : ((4 * ∑ i, (if l i = 0 then 0 else 1 : ℕ) : ℕ) : ℝ) = (9 : ℕ) := by push_cast at hq ⊢; linarith
  have := Nat.cast_injective this
  omega
