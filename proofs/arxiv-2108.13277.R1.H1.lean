import OMAReductions.R_arxiv_2108_13277_R1

/-!
# Step H1 of reduction R1 for arXiv 2108.13277: Hadwiger's covering conjecture for simplices

Credit: @bigdegenenergy

Proof. Let `c` be any interior point of `K = conv {v_0, …, v_n}` and set `ε = 1/(n+1)`.
Write `x ∈ K` as `x = ∑_{j ∈ s} w_j v_j`. Some weight satisfies `w_i ≥ ε`. Then
`x - ε (v_i - c) = (1 - ε) z + ε c`, where `z = ∑ (w_j - ε δ_{ij})/(1 - ε) v_j ∈ K`.
This point is in `int K`. So the `n + 1 ≤ 2 ^ n` translates by `ε (v_i - c)` cover `K`.
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_arxiv_2108_13277_R1.H1 := by
  intro n hn K hconv _hcomp hint hsimp
  obtain ⟨v, _hv, hK⟩ := hsimp
  obtain ⟨c, hc⟩ := hint
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hεpos : 0 < ε := by rw [hε]; positivity
  have h1ε : 0 < 1 - ε := by
    rw [hε]
    have : (1 : ℝ) / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  refine ⟨Finset.univ.image (fun i => ε • (v i - c)), ?_, ?_⟩
  · calc (Finset.univ.image (fun i => ε • (v i - c))).card ≤ (Finset.univ : Finset (Fin (n + 1))).card :=
          Finset.card_image_le
      _ = n + 1 := by simp
      _ ≤ 2 ^ n := Nat.lt_two_pow_self
  · intro x hx
    have hvK : ∀ j, v j ∈ K := fun j => by
      rw [hK]; exact subset_convexHull ℝ _ (Set.mem_range_self j)
    have hx' := hx
    rw [hK, convexHull_range_eq_exists_affineCombination] at hx'
    obtain ⟨s, w, hw0, hw1, hxe⟩ := hx'
    rw [Finset.affineCombination_eq_linear_combination s v w hw1] at hxe
    have hsne : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hw1; simp at hw1
    have hcard : (s.card : ℝ) ≤ (n : ℝ) + 1 := by
      have : s.card ≤ n + 1 := by
        calc s.card ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_le_univ s
          _ = n + 1 := by simp
      exact_mod_cast this
    obtain ⟨i, his, hi⟩ : ∃ i ∈ s, ε ≤ w i := by
      apply Finset.exists_le_of_sum_le hsne
      rw [Finset.sum_const, nsmul_eq_mul, hw1, hε]
      rw [mul_one_div, div_le_one (by positivity)]
      exact hcard
    set μ : Fin (n + 1) → ℝ := fun j => w j - (if j = i then ε else 0) with hμ
    have hμ0 : ∀ j ∈ s, 0 ≤ μ j := by
      intro j hj
      simp only [hμ]
      split_ifs with h
      · subst h; linarith
      · linarith [hw0 j hj]
    have hμsum : ∑ j ∈ s, μ j = 1 - ε := by
      simp only [hμ, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos his, hw1]
    set z : EuclideanSpace ℝ (Fin n) := ∑ j ∈ s, (μ j / (1 - ε)) • v j with hz
    have hzK : z ∈ K := by
      apply hconv.sum_mem
      · intro j hj; exact div_nonneg (hμ0 j hj) h1ε.le
      · rw [← Finset.sum_div, hμsum, div_self h1ε.ne']
      · intro j _; exact hvK j
    have hzs : (1 - ε) • z = x - ε • v i := by
      rw [hz, Finset.smul_sum]
      have : ∀ j ∈ s, (1 - ε) • ((μ j / (1 - ε)) • v j) = w j • v j - (if j = i then ε else 0) • v j := by
        intro j _
        rw [smul_smul, mul_div_cancel₀ _ h1ε.ne', hμ]
        simp only
        rw [sub_smul]
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hxe]
      congr 1
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', if_pos his]
    have hp : x - ε • (v i - c) ∈ interior K := by
      apply hconv.combo_self_interior_subset_interior h1ε.le hεpos (by ring)
      have h : (1 - ε) • z + ε • c ∈ (1 - ε) • K + ε • interior K :=
        Set.add_mem_add (Set.smul_mem_smul_set hzK) (Set.smul_mem_smul_set hc)
      convert h using 1
      rw [hzs, smul_sub]
      abel
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨ε • (v i - c), ⟨i, rfl⟩, x - ε • (v i - c), hp, ?_⟩
    abel
