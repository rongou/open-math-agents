import OMAStatements.S_mo_349626

open OMA.S_mo_349626 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro h
  have hW := h (fun n => -(n:ℝ)) (fun n => (n:ℝ)+1) (fun n => by positivity) (by
    intro n p hp
    simp only [circleDisk, Set.mem_ofPred_eq] at hp ⊢
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : p.1 - -(n:ℝ) ≤ n + 1 := by nlinarith [sq_nonneg p.2, sq_nonneg (p.1 + n - (n+1))]
    nlinarith)
  have h0 : ((1:ℝ), (0:ℝ)) ∈ ⋃ n : ℕ, circleDisk (-((n:ℕ):ℝ)) (((n:ℕ):ℝ)+1) := Set.mem_iUnion.2 ⟨0, by simp [circleDisk]⟩
  obtain ⟨K, hK, hKn⟩ := hW.exists_compact_mem_nhds ⟨(1,0), h0⟩
  rw [mem_nhds_subtype] at hKn
  obtain ⟨u, hu, huK⟩ := hKn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hcl : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hmem : ((1:ℝ), ε/2) ∈ closure (Subtype.val '' K) := by
    rw [Metric.mem_closure_iff]
    intro e he
    set t := min e ε / 2 with ht
    have htpos : 0 < t := by positivity
    have hte : t < e := by have := min_le_left e ε; linarith
    have htε : t < ε := by have := min_le_right e ε; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((ε/2)^2/t + t)
    have hq : ((1:ℝ) - t, ε/2) ∈ ⋃ n : ℕ, circleDisk (-((n:ℕ):ℝ)) (((n:ℕ):ℝ)+1) := by
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      simp only [circleDisk, Set.mem_ofPred_eq]
      have : (ε/2)^2/t * t = (ε/2)^2 := div_mul_cancel₀ _ htpos.ne'
      nlinarith
    have hqb : ((1:ℝ) - t, ε/2) ∈ Metric.ball ((1:ℝ), (0:ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      apply max_lt
      · rw [abs_lt]; constructor <;> linarith
      · rw [abs_lt]; constructor <;> linarith
    refine ⟨((1:ℝ) - t, ε/2), ⟨⟨_, hq⟩, huK (hball hqb), rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    apply max_lt
    · rw [abs_lt]; constructor <;> linarith
    · simpa using he
  rw [hcl.closure_eq] at hmem
  obtain ⟨⟨q, hqU⟩, _, rfl⟩ := hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hqU
  simp only [circleDisk, Set.mem_ofPred_eq] at hn
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg ε]
