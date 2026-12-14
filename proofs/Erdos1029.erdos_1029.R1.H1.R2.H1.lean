import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2

-- Shorter proof of Erdos1029.erdos_1029.R1.H2.R2.H1 via direct contradiction on expectation and Finset.image hitting set
-- Credit: @alpofreely

open Finset in
theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R2.H1 := by
  classical
  intro N k n ℋ q hk hq0 hq1 hcard hn
  let ρ (W : Finset (Fin N)) : ℝ := q ^ W.card * (1 - q) ^ (N - W.card)
  have hρnn : ∀ W, 0 ≤ ρ W := fun W => mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  have F2 : ∀ S : Finset (Fin N), ∑ W, (if S ⊆ W then ρ W else 0) = q ^ S.card := fun S => by
    have h := prod_add (fun _ : Fin N => q) (fun i => if i ∈ S then (0 : ℝ) else 1 - q) univ
    rw [powerset_univ] at h
    have lhs : ∏ i : Fin N, (q + if i ∈ S then (0 : ℝ) else 1 - q) = q ^ S.card := by
      have : ∀ i : Fin N, q + (if i ∈ S then (0 : ℝ) else 1 - q) = if i ∈ S then q else 1 := by
        intro i; split_ifs <;> ring
      simp_rw [this]; rw [prod_ite_mem, univ_inter, prod_const]
    rw [← lhs, h]
    refine sum_congr rfl fun W _ => ?_
    rw [prod_const]
    split_ifs with hSW
    · rw [prod_congr rfl fun i hi => if_neg fun hs => (mem_sdiff.mp hi).2 (hSW hs),
        prod_const, card_univ_sdiff, Fintype.card_fin]
    · obtain ⟨i, hiS, hiW⟩ := not_subset.mp hSW
      exact (mul_eq_zero_of_right _ (prod_eq_zero (i := i) (by simp [hiW]) (by simp [hiS]))).symm
  have F1 : ∑ W, ρ W = 1 := by simpa using F2 ∅
  have F3 : ∑ W, ρ W * (W.card : ℝ) = N * q := by
    calc ∑ W, ρ W * (W.card : ℝ)
        = ∑ W, ∑ i : Fin N, if ({i} : Finset (Fin N)) ⊆ W then ρ W else 0 := sum_congr rfl fun W _ => by
            simp only [singleton_subset_iff, ← sum_filter, filter_mem_eq_inter, univ_inter,
              sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ i : Fin N, q ^ ({i} : Finset (Fin N)).card := by rw [sum_comm]; exact sum_congr rfl fun i _ => F2 {i}
      _ = N * q := by simp
  have F4 : ∑ W, ρ W * ((ℋ.filter (· ⊆ W)).card : ℝ) = ℋ.card * q ^ k := by
    calc ∑ W, ρ W * ((ℋ.filter (· ⊆ W)).card : ℝ)
        = ∑ W, ∑ S ∈ ℋ, if S ⊆ W then ρ W else 0 := sum_congr rfl fun W _ => by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ S ∈ ℋ, q ^ k := by rw [sum_comm]; exact sum_congr rfl fun S hS => by rw [F2 S, hcard S hS]
      _ = ℋ.card * q ^ k := by rw [sum_const, nsmul_eq_mul]
  have hW : ∃ W : Finset (Fin N), (n : ℝ) ≤ (W.card : ℝ) - ((ℋ.filter (· ⊆ W)).card : ℝ) := by
    by_contra h
    push Not at h
    have hlt : ∑ W, ρ W * ((W.card : ℝ) - ((ℋ.filter (· ⊆ W)).card : ℝ)) < ∑ W, ρ W * (n : ℝ) := by
      have hpos : ∃ W ∈ (univ : Finset (Finset (Fin N))), 0 < ρ W := by
        by_contra h0; push Not at h0
        have : ∑ W, ρ W ≤ 0 := sum_nonpos fun W _ => h0 W (mem_univ W)
        linarith
      obtain ⟨W₀, hW₀, hρ0⟩ := hpos
      exact sum_lt_sum (fun W _ => mul_le_mul_of_nonneg_left (h W).le (hρnn W))
        ⟨W₀, hW₀, mul_lt_mul_of_pos_left (h W₀) hρ0⟩
    simp_rw [mul_sub] at hlt
    rw [sum_sub_distrib, F3, F4, ← sum_mul, F1, one_mul] at hlt
    linarith
  obtain ⟨W, hnW⟩ := hW
  let bad := ℋ.filter (· ⊆ W)
  have hne : ∀ S ∈ ℋ, S.Nonempty := fun S hS => card_pos.mp (by rw [hcard S hS]; omega)
  let D := bad.attach.image fun S => (hne S.1 (mem_filter.mp S.2).1).choose
  have hDcard : D.card ≤ bad.card := card_image_le.trans (by rw [card_attach])
  have hnat : n + bad.card ≤ W.card := by exact_mod_cast (show (n : ℝ) + (bad.card : ℝ) ≤ W.card by linarith)
  have hW'card : n ≤ (W \ D).card := by have := le_card_sdiff D W; omega
  obtain ⟨W'', hW''sub, hW''card⟩ := exists_subset_card_eq hW'card
  refine ⟨W'', hW''card, fun S hS hsub => ?_⟩
  have hSbad : S ∈ bad := mem_filter.mpr ⟨hS, hsub.trans (hW''sub.trans sdiff_subset)⟩
  have hxD : (hne S hS).choose ∈ D := mem_image.mpr ⟨⟨S, hSbad⟩, mem_attach _ _, rfl⟩
  exact (mem_sdiff.mp (hW''sub (hsub (hne S hS).choose_spec))).2 hxD
