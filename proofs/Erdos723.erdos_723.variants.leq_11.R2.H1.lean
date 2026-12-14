import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/- Shortened by @science-prince after the accepted case split credited to
   @dreadloop (registry: @Gammett, #184897). Mathlib decides prime powers
   of naturals using the bounded logarithm and smallest prime factor.
   The exceptional orders six and ten remain separate obligations. -/

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h k
  interval_cases n <;> decide +kernel
