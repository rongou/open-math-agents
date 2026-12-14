import OMAReductions.R_Erdos906_erdos_906_R1
import Mathlib

/-!
Step Erdos906.erdos_906.R1.H1: hypothesis H1 of reduction Erdos906.erdos_906.R1.

If a transcendental entire function `f` has, for every Gaussian rational `a + b i` and every
`m ≥ 1`, zeros of all sufficiently high derivatives within `1 / m` of `a + b i`, then for every
strictly increasing `n : ℕ → ℕ` the zeros of the derivatives `f^(n k)` are dense in `ℂ`.

Proof. Take the same `f`. Given `w ∈ ℂ` and `ε > 0`, choose rationals `a, b` within `ε / 4` of
`re w` and `im w`, so `‖(a + b i) - w‖ < ε / 2`, and `m ≥ 1` with `1 / m < ε / 2`. The hypothesis
gives `N₀`; since `n` is strictly increasing, `n N₀ ≥ N₀`, so some `z` with `f^(n N₀)(z) = 0`
lies within `1 / m` of `a + b i`, hence within `ε` of `w`.
-/

theorem OMA.solution : OMA.R_Erdos906_erdos_906_R1.H1 := by
  rintro ⟨f, htr, hdiff, hzeros⟩
  refine ⟨f, htr, hdiff, fun n hn => ?_⟩
  rw [Metric.dense_iff]
  intro w ε hε
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show w.re - ε / 4 < w.re + ε / 4 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show w.im - ε / 4 < w.im + ε / 4 by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hmpos
    omega
  have hinv : 1 / (m : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hε] at hm
    rw [div_lt_div_iff₀ hmpos (by norm_num)]
    linarith
  obtain ⟨N₀, hN₀⟩ := hzeros a b m hm1
  obtain ⟨z, hz, hz0⟩ := hN₀ (n N₀) (hn.id_le N₀)
  have hc : ‖((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - w‖ < ε / 2 := by
    have h1 : |(a : ℝ) - w.re| < ε / 4 := by rw [abs_lt]; constructor <;> linarith
    have h2 : |(b : ℝ) - w.im| < ε / 4 := by rw [abs_lt]; constructor <;> linarith
    calc ‖((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - w‖
        ≤ |(((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - w).re| +
          |(((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - w).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |(a : ℝ) - w.re| + |(b : ℝ) - w.im| := by simp
      _ < ε / 2 := by linarith
  refine ⟨z, ?_, ⟨N₀, hz0⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖z - w‖ ≤ ‖z - ((a : ℝ) + (b : ℝ) * Complex.I : ℂ)‖ +
        ‖((a : ℝ) + (b : ℝ) * Complex.I : ℂ) - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring
