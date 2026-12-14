-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1
/-! Adjacent extremal-number bounds imply strict monotonicity on the interval. -/

theorem OMA.solution : OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1.H1 := by
  intro h k
  by_cases hk : 5 ≤ k
  · obtain ⟨N, hN⟩ := h k hk
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    apply strictMonoOn_of_lt_succ Set.ordConnected_Ioc
    intro l _ hl hl'
    obtain ⟨G, hG, hsep⟩ := hN n hn l hl.1 hl'.2
    apply lt_of_le_of_lt (Erdos766.minExtremalNumber_le n G hG)
    let e := SimpleGraph.extremalNumber n G
    have hstep : (e : ℕ∞) < ((e + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self e
    apply hstep.trans_le
    apply le_iInf₂
    intro J hJ
    exact_mod_cast Nat.succ_le_of_lt (hsep J hJ)
  · have hk' : k ≤ 4 := by omega
    have hempty : k ^ 2 / 4 ≤ k := by interval_cases k <;> decide
    apply Filter.Eventually.of_forall
    intro n a ha
    exact False.elim ((not_lt_of_ge hempty) (ha.1.trans_le ha.2))
