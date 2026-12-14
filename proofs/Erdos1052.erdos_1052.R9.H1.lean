import OMAReductions.R_Erdos1052_erdos_1052_R9

/-! Shortened by @P46V using Codex, retaining the earlier proof's telescoping method.
Handle 3, 5 and 7 explicitly, then bound the product over all odd integers at least 11. -/

namespace OMA

lemma odd_sq_step (y : ℝ) (hy : 0 ≤ y) :
    20 / 19 * ((19 + 4 * y) / (20 + 4 * y)) * (1 + 1 / (11 + 2 * y) ^ 2) ≤
      20 / 19 * ((19 + 4 * (y + 1)) / (20 + 4 * (y + 1))) := by
  have h1 : (0 : ℝ) < 20 + 4 * y := by linarith
  have h2 : (0 : ℝ) < 20 + 4 * (y + 1) := by linarith
  have h3 : (0 : ℝ) < 11 + 2 * y := by linarith
  field_simp
  nlinarith [sq_nonneg y]

lemma odd_sq_range (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + 1 / (11 + 2 * (j : ℝ)) ^ 2) ≤
      20 / 19 * ((19 + 4 * (N : ℝ)) / (20 + 4 * (N : ℝ))) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ]
    simpa only [Nat.cast_succ] using
      (mul_le_mul_of_nonneg_right ih (by positivity)).trans
        (odd_sq_step (N : ℝ) (Nat.cast_nonneg N))

lemma odd_sq_set (W : Finset ℕ) (hW : ∀ k ∈ W, 11 ≤ k ∧ k % 2 = 1) :
    ∏ k ∈ W, (1 + (((k ^ 2 : ℕ) : ℝ))⁻¹) ≤ 20 / 19 := by
  have hinj : Set.InjOn (fun k : ℕ => (k - 11) / 2) (W : Set ℕ) := by
    intro x hx y hy hxy
    have hxW := hW x hx
    have hyW := hW y hy
    change (x - 11) / 2 = (y - 11) / 2 at hxy
    omega
  have he : ∏ k ∈ W, (1 + (((k ^ 2 : ℕ) : ℝ))⁻¹) =
      ∏ j ∈ W.image (fun k : ℕ => (k - 11) / 2), (1 + 1 / (11 + 2 * (j : ℝ)) ^ 2) := by
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro k hk
    have := hW k hk
    have hk' : k = 11 + 2 * ((k - 11) / 2) := by omega
    have hk'' : (k : ℝ) = 11 + 2 * (((k - 11) / 2 : ℕ) : ℝ) := by exact_mod_cast hk'
    rw [← hk'', one_div, Nat.cast_pow]
  obtain ⟨M, hM⟩ := (W.image (fun k : ℕ => (k - 11) / 2)).exists_nat_subset_range
  rw [he]
  calc
    _ ≤ ∏ j ∈ Finset.range M, (1 + 1 / (11 + 2 * (j : ℝ)) ^ 2) :=
      Finset.prod_le_prod_of_subset_of_one_le hM (fun _ _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (by positivity))
    _ ≤ 20 / 19 * ((19 + 4 * (M : ℝ)) / (20 + 4 * (M : ℝ))) := odd_sq_range M
    _ ≤ 20 / 19 := by
      have : (19 + 4 * (M : ℝ)) / (20 + 4 * (M : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith

end OMA

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9.H1 := by
  intro S hS
  have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun p => p < 11)
    (fun p : ℕ => 1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)
  have hbig : ∏ p ∈ S.filter (fun p => ¬ p < 11), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤ 20 / 19 := by
    apply OMA.odd_sq_set
    intro k hk
    obtain ⟨hkS, hk11⟩ := Finset.mem_filter.mp hk
    obtain ⟨hp, hp2⟩ := hS k hkS
    exact ⟨by omega, (Nat.odd_iff.mp (hp.odd_of_ne_two hp2))⟩
  have hsmall : ∏ p ∈ S.filter (fun p => p < 11), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤
      10 / 9 * (26 / 25) * (50 / 49) := by
    have hs : S.filter (fun p => p < 11) ⊆ {3, 5, 7} := by
      intro p hp
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hp2⟩ := hS p hpS
      interval_cases p <;> norm_num at *
    have h := Finset.prod_le_prod_of_subset_of_one_le hs
      (f := fun p : ℕ => 1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)
      (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
    norm_num at h ⊢
    exact h
  rw [← hsplit]
  calc
    _ ≤ (10 / 9 * (26 / 25) * (50 / 49)) * (20 / 19) :=
      mul_le_mul hsmall hbig (by positivity) (by norm_num)
    _ < 5 / 4 := by norm_num
