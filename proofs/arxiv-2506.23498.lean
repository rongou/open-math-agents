import OMAStatements.S_arxiv_2506_23498

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main := by
  intro b hb hs ε hε
  have hlim := hs.hasSum.tendsto_sum_nat
  have hev : ∀ᶠ n in Filter.atTop, ∑' i, b i - ε / 4 < ∑ i ∈ Finset.range n, b i :=
    hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := hev.exists
  apply (Set.finite_Iic ⌈2 * (N:ℝ) / ε⌉₊).subset
  intro m ⟨hm, hmS⟩
  simp only [Set.mem_Iic]
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  set S : Set ℕ := {j | 1 / (2 * (m : ℝ)) < b j} with hSdef
  have hncard : S.ncard ≠ 0 := by
    intro h; rw [h] at hmS; simp at hmS; nlinarith
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero hncard
  set F := hfin.toFinset
  have hF : (F.card : ℝ) = S.ncard := by rw [Set.ncard_eq_toFinset_card S hfin]
  set G := F.filter (fun j => N ≤ j)
  have hFG : F.card ≤ G.card + N := by
    calc F.card ≤ (G ∪ Finset.range N).card := by
          apply Finset.card_le_card
          intro j hj
          by_cases h : N ≤ j
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_range.2 (by omega))
      _ ≤ G.card + (Finset.range N).card := Finset.card_union_le _ _
      _ = G.card + N := by simp
  have hdisj : Disjoint G (Finset.range N) := by
    rw [Finset.disjoint_left]
    intro j hj hj2
    have := (Finset.mem_filter.1 hj).2
    have := Finset.mem_range.1 hj2
    omega
  have hsum : ∑ j ∈ G, b j + ∑ j ∈ Finset.range N, b j ≤ ∑' i, b i := by
    rw [← Finset.sum_union hdisj]
    exact hs.sum_le_tsum _ (fun i _ => (hb i).le)
  have hlow : (G.card : ℝ) * (1 / (2 * (m:ℝ))) ≤ ∑ j ∈ G, b j := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    have hjF := (Finset.mem_filter.1 hj).1
    have : j ∈ S := hfin.mem_toFinset.1 hjF
    exact this.le
  have hFG' : (F.card : ℝ) ≤ G.card + N := by exact_mod_cast hFG
  have h1 : (G.card : ℝ) < ε / 4 * (2 * m) := by
    have : (G.card : ℝ) * (1 / (2 * (m:ℝ))) < ε / 4 := by linarith
    rw [mul_one_div, div_lt_iff₀ (by positivity)] at this
    exact this
  have h2 : (m:ℝ) ≤ 2 * N / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  exact_mod_cast (Nat.cast_le (α := ℝ)).1 (h2.trans (Nat.le_ceil _))
