import OMAStatements.S_mo_160391

open Filter Topology OMA.S_mo_160391

noncomputable section

private def gaussian (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-(z * z) - (n : ℂ) * (z + 1))

private theorem gaussian_entire (n : ℕ) : Differentiable ℂ (gaussian n) := by
  unfold gaussian
  fun_prop

private theorem gaussian_weight (n : ℕ) (ε : ℝ) (z : sector) :
    Real.exp (ε * ‖(z : ℂ)‖) * ‖gaussian n z‖ ≤ Real.exp (ε ^ 2 - n) := by
  let w : ℂ := z
  change Real.exp (ε * ‖w‖) * ‖gaussian n w‖ ≤ _
  have hw : ‖w‖ < (5 / 4 : ℝ) * w.re := z.property
  have hnorm : 0 ≤ ‖w‖ := norm_nonneg w
  have hre : 0 ≤ w.re := by linarith
  have hcone : ‖w‖ ^ 2 ≤ ((5 / 4 : ℝ) * w.re) ^ 2 :=
    pow_le_pow_left₀ hnorm hw.le 2
  have hnormSq : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hquad : ‖w‖ ^ 2 / 4 ≤ (w * w).re := by
    rw [Complex.mul_re]
    nlinarith
  have hlinear : ((n : ℂ) * (w + 1)).re = (n : ℝ) * (w.re + 1) := by
    simp [Complex.mul_re]
  have hmul : 0 ≤ (n : ℝ) * w.re := mul_nonneg (Nat.cast_nonneg _) hre
  rw [gaussian, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Complex.sub_re, Complex.neg_re, hlinear]
  nlinarith [sq_nonneg (‖w‖ / 2 - ε)]

private def sectorGaussian (n : ℕ) : SectorTest where
  value z := gaussian n z
  holomorphic := ⟨gaussian n, (gaussian_entire n).differentiableOn, fun _ => rfl⟩
  rapid ε _ := ⟨Real.exp (ε ^ 2 - n), gaussian_weight n ε⟩

private theorem sectorGaussian_vanishes : VanishesInDecay sectorGaussian := by
  intro ε _ δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (ε ^ 2 - Real.log δ)
  filter_upwards [eventually_ge_atTop N] with n hn z
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ Real.exp (ε ^ 2 - n) := gaussian_weight n ε z
    _ < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

theorem OMA.solution : type_of% @OMA.S_mo_160391.main := by
  rintro ⟨L, hcont, hEval⟩
  have hzero := hcont sectorGaussian sectorGaussian_vanishes
  have hvalue (n : ℕ) : L (sectorGaussian n) = Complex.exp (-1) := by
    rw [hEval (gaussian n) (sectorGaussian n) (gaussian_entire n) (fun _ => rfl)]
    simp [gaussian]
  have hnonzero : Tendsto (fun n => L (sectorGaussian n)) atTop (𝓝 (Complex.exp (-1))) :=
    tendsto_const_nhds.congr (fun n => (hvalue n).symm)
  exact Complex.exp_ne_zero _ (tendsto_nhds_unique hnonzero hzero)
