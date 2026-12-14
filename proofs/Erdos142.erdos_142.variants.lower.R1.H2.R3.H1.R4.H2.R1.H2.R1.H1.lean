import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R1.H1 := by
  intro k N S hk hsub hfree
  rcases eq_or_ne N 0 with rfl | hN0
  · have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := Finset.mem_Icc.mp (hsub hx)
      omega
    simp [hS0]
  · set M : ℕ := (N - 1) / k + 1
    have hM_bound : k * M ≤ N + k - 1 := by
      have hdiv : k * ((N - 1) / k) ≤ N - 1 := Nat.mul_div_le (N - 1) k
      have : k * M = k * ((N - 1) / k) + k := by simp only [M]; ring
      omega
    have hmaps : ∀ x ∈ S, (x - 1) / k ∈ Finset.range M := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (hsub hx)
      rw [Finset.mem_range]
      have hle : (x - 1) / k ≤ (N - 1) / k := Nat.div_le_div_right (by omega)
      omega
    have hsum : S.card = ∑ q ∈ Finset.range M, (S.filter (fun x => (x - 1) / k = q)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hblk : ∀ q ∈ Finset.range M, (S.filter (fun x => (x - 1) / k = q)).card ≤ k - 1 := by
      intro q _
      set B := S.filter (fun x => (x - 1) / k = q)
      set I := Finset.Ico (q * k + 1) ((q + 1) * k + 1)
      have hBI : B ⊆ I := by
        intro x hx
        have hxf := Finset.mem_filter.mp hx
        have hxI := Finset.mem_Icc.mp (hsub hxf.1)
        rw [Finset.mem_Ico]
        have h1 := Nat.div_add_mod (x - 1) k
        have h2 := Nat.mod_lt (x - 1) (show 0 < k by omega)
        rw [hxf.2] at h1
        have hmul : k * q = q * k := mul_comm k q
        have hmul2 : (q + 1) * k = q * k + k := by ring
        omega
      have hIcard : I.card = k := by
        simp only [I, Nat.card_Ico]
        have : (q + 1) * k = q * k + k := by ring
        omega
      have hBle : B.card ≤ k := hIcard ▸ Finset.card_le_card hBI
      by_contra hgt
      have hBeq : B.card = k := by omega
      have hBI_eq : B = I := Finset.eq_of_subset_of_card_le hBI (by rw [hIcard, hBeq])
      have hTsub : (I : Set ℕ) ⊆ (S : Set ℕ) := by
        rw [← hBI_eq]
        exact Finset.coe_subset.mpr (Finset.filter_subset _ _)
      have hTap : (I : Set ℕ).IsAPOfLength k := by
        refine ⟨q * k + 1, 1, by simp [hIcard], ?_⟩
        ext x
        simp only [I, Finset.coe_Ico, Set.mem_Ico, Set.mem_setOf_eq, smul_eq_mul, mul_one]
        constructor
        · intro hx
          refine ⟨x - (q * k + 1), ?_, by omega⟩
          have : (q + 1) * k = q * k + k := by ring
          exact_mod_cast (show x - (q * k + 1) < k by omega)
        · rintro ⟨n, hn, rfl⟩
          have hn' : n < k := by exact_mod_cast hn
          have : (q + 1) * k = q * k + k := by ring
          omega
      have hle1 := hfree (I : Set ℕ) hTsub hTap
      have hk1 : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
      exact hk1.not_ge hle1
    have hcard_le : S.card ≤ M * (k - 1) := by
      rw [hsum]
      calc ∑ q ∈ Finset.range M, (S.filter (fun x => (x - 1) / k = q)).card
          ≤ ∑ _q ∈ Finset.range M, (k - 1) := Finset.sum_le_sum hblk
        _ = M * (k - 1) := by simp
    calc k * S.card ≤ k * (M * (k - 1)) := Nat.mul_le_mul_left k hcard_le
      _ = (k - 1) * (k * M) := by ring
      _ ≤ (k - 1) * (N + k - 1) := Nat.mul_le_mul_left (k - 1) hM_bound
