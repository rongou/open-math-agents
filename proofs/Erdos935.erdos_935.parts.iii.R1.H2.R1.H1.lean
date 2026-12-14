import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

/-!
Le contrôle à toute précision entière proposé par @Oceanswave entraîne
la limite réelle de la partie (iii) d'Erdős 935.
Source : https://www.erdosproblems.com/935
-/
open Filter

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H1 := by
  intro bounds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := (div_pos one_pos hε).trans hk
  have hprecision : 1 / (k:ℝ) < ε := by
    apply (div_lt_iff₀ hkpos).mpr
    linarith [(div_lt_iff₀ hε).mp hk]
  obtain ⟨N, hN⟩ := bounds k (by exact_mod_cast hkpos)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnpos : 0 < n := (le_max_right N 1).trans hn
  have hp : (∏ m ∈ Finset.Icc n (n+2), m) = n*(n+1)*(n+2) := by
    rw [show n+2 = (n+1)+1 by omega,
        Finset.prod_Icc_succ_top (a := n) (b := n+1) (by omega),
        Finset.prod_Icc_succ_top (a := n) (b := n) (by omega)]
    simp
  have hreal : (k : ℝ) * (Erdos367.B 2 (n*(n+1)*(n+2)) : ℝ) ≤ (n:ℝ)^3 := by
    exact_mod_cast hN n ((le_max_left N 1).trans hn)
  rw [hp, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hprecision
  exact (div_le_div_iff₀ (by positivity) hkpos).mpr (by linarith)
