import OMAStatements.S_mo_135671

open OMA.S_mo_135671 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_135671.main := by
  intro q hq hq1 t
  let p (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 - q^(j+1))
  have hp (n : ℕ) : 0 < p n :=
    Finset.prod_pos fun j _ => sub_pos.mpr (pow_lt_one₀ hq.le hq1 (j.succ_ne_zero))
  have hp1 (n : ℕ) : p n ≤ 1 :=
    Finset.prod_le_one (fun j _ => sub_nonneg.mpr (pow_le_one₀ hq.le hq1.le))
      (fun j _ => sub_le_self _ (pow_nonneg hq.le _))
  have he (n : ℕ) : poch q q n = (p n : ℂ) := by
    simp [p, poch, pow_succ, mul_comm]
  have hn (n : ℕ) : poch q q n ≠ 0 := by
    rw [he]; exact_mod_cast (hp n).ne'
  constructor
  · intro hsum
    let u (j : ℕ) : ℝ := -(q^(j+1))
    have hu : Summable (fun j => ‖u j‖) := by
      simpa [u, Real.norm_eq_abs, abs_of_nonneg hq.le, pow_succ] using
        (summable_geometric_of_lt_one hq.le hq1).mul_right q
    let L : ℝ := ∏' j, (1 + u j)
    have hL : L ≠ 0 := tprod_one_add_ne_zero_of_summable (fun j => by
      simpa only [u, ← sub_eq_add_neg] using
        (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (j.succ_ne_zero))).ne') hu
    have hlim : Tendsto p atTop (𝓝 L) := by
      simpa [p, L, u, sub_eq_add_neg] using
        (multipliable_one_add_of_summable hu).hasProd.tendsto_prod_nat
    have hpc : Tendsto (poch q q) atTop (𝓝 (L : ℂ)) := by
      rw [funext he]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
    have hpow := hsum.summable.tendsto_atTop_zero.div hpc (by exact_mod_cast hL)
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    change Tendsto (fun n => (t * (q : ℂ))^n * poch q q n / poch q q n) _ _ at hpow
    simpa [hn] using hpow
  · intro ht
    have hs : Summable (fun n : ℕ => (t * (q : ℂ))^n * poch q q n) := by
      apply (summable_geometric_of_lt_one (norm_nonneg _) ht).of_norm_bounded
      intro n
      rw [norm_mul, norm_pow, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp n)]
      exact mul_le_of_le_one_right (by positivity) (hp1 n)
    convert hs.hasSum using 1
    unfold phi21
    apply tsum_congr
    intro n
    rw [show poch 0 q n = 1 by simp [poch], one_mul, mul_div_cancel_right₀ _ (hn n)]
    exact mul_comm _ _

