import OMAStatements.S_arxiv_2412_17385

-- Problem: An application of the spherical completion to finite-dimensional normed spaces
-- Upstream: formal-conjectures statements/arxiv-2412.17385.lean:0 (declaration OMA.S_arxiv_2412_17385.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b hK hx hy hd
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  have hclosed : IsClosed (K : Set L) :=
    (completeSpace_coe_iff_isComplete (s := (K : Set L))).mp (by assumption) |>.isClosed
  have hdx : 0 < Metric.infDist x K := by
    rcases (Metric.infDist_nonneg (x := x) (s := (K : Set L))).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx
      have := (Metric.mem_closure_iff_infDist_zero hne).mpr h.symm
      rwa [hclosed.closure_eq] at this
  have ult : ∀ u v w : L, ‖u - w‖ ≤ max ‖u - v‖ ‖v - w‖ := fun u v w => by
    simpa using IsUltrametricDist.norm_add_le_max (u - v) (v - w)
  set dy := Metric.infDist y (K : Set L) with hdy
  have key : ∀ k : L, k ∈ K → y - k ≠ 0 → ¬ ‖y - k‖ ≤ dy := by
    intro k hk hyk h
    obtain ⟨k', hk'⟩ := hK (y - k) hyk
    have := Metric.infDist_le_dist_of_mem (x := y) (show k + k' ∈ (K : Set L) from K.add_mem hk k'.2)
    rw [dist_eq_norm, ← sub_sub] at this
    linarith
  have hyK : ∀ k : L, k ∈ K → y - k ≠ 0 := fun k hk h => hy (by rw [sub_eq_zero] at h; rw [h]; exact hk)
  have hd' : ‖y - ((a : L) * x + b)‖ ≤ dy := by rwa [dist_eq_norm] at hd
  have ha : (a : L) ≠ 0 := by
    intro h0
    apply key b b.2 (hyK _ b.2)
    rw [h0, zero_mul, zero_add] at hd'
    exact hd'
  have hna : 0 < ‖(a : L)‖ := norm_pos_iff.mpr ha
  have h1 : ‖(a : L)‖ * Metric.infDist x K ≤ dy := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨k, hk, hk2⟩ := (Metric.infDist_lt_iff hne).mp hlt
    have m : ‖(a : L) * x + b - k‖ < ‖(a : L)‖ * Metric.infDist x K := by
      calc _ ≤ max ‖(a : L) * x + b - y‖ ‖y - k‖ := ult _ _ _
        _ < _ := max_lt (by rw [norm_sub_rev]; linarith) (by rwa [← dist_eq_norm])
    have mem : (k - b) / a ∈ (K : Set L) := K.div_mem (K.sub_mem hk b.2) a.2
    have h3 := Metric.infDist_le_dist_of_mem (x := x) mem
    rw [dist_eq_norm] at h3
    have e : (a : L) * x + b - k = (a : L) * (x - (k - b) / a) := by field_simp; ring
    rw [e, norm_mul] at m
    have := mul_le_mul_of_nonneg_left h3 hna.le
    linarith
  have h2 : dy ≤ ‖(a : L)‖ * Metric.infDist x K := by
    by_contra hlt
    push_neg at hlt
    have h4 : Metric.infDist x K < dy / ‖(a : L)‖ := by rw [lt_div_iff₀ hna]; linarith
    obtain ⟨k', hk', hk2⟩ := (Metric.infDist_lt_iff hne).mp h4
    rw [dist_eq_norm] at hk2
    have mem : (a : L) * k' + b ∈ K := K.add_mem (K.mul_mem a.2 hk') b.2
    apply key _ mem (hyK _ mem)
    calc ‖y - ((a : L) * k' + b)‖ ≤ max ‖y - ((a : L) * x + b)‖ ‖(a : L) * x + b - ((a : L) * k' + b)‖ :=
          ult _ _ _
      _ ≤ dy := max_le hd' (by
          have e : (a : L) * x + b - ((a : L) * k' + b) = (a : L) * (x - k') := by ring
          rw [e, norm_mul, mul_comm]
          exact ((lt_div_iff₀ hna).mp hk2).le)
  rw [eq_div_iff hdx.ne']
  linarith
