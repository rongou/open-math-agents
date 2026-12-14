import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R1

open Filter SimpleGraph
open scoped Topology

theorem OMA.solution :
    OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1.H1 := by
  intro hcore
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℕ := ⌈1 / ε⌉₊ + 1
  obtain ⟨K, hK⟩ := hcore M
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hpos, hle⟩ := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hRpos : (0 : ℝ) < (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) := by
    exact_mod_cast hpos
  have hleR : (M : ℝ) * (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) ≤
      (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) := by
    exact_mod_cast hle
  have hdiv : (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) /
      (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) ≤ 1 / (M : ℝ) := by
    rw [div_le_div_iff₀ hRpos hMpos]
    linarith
  have hMgt : 1 / ε < (M : ℝ) := by
    push_cast [M]
    linarith [Nat.le_ceil (1 / ε)]
  have hinv : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMpos]
    have := (div_lt_iff₀ hε).mp hMgt
    linarith
  exact lt_of_le_of_lt hdiv hinv
