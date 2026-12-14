import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1

namespace OMA.H1aux

open Erdos142 Filter

theorem free_of_shift {A B : Set ℕ} {k : ℕ} (hB : B.IsAPOfLengthFree k) (u v : ℕ)
    (f : ℕ → ℕ) (hf : ∀ x ∈ A, f x + u = x + v) (hfB : ∀ x ∈ A, f x ∈ B) :
    A.IsAPOfLengthFree k := by
  intro t ht htap
  by_cases hk : (k : ℕ∞) ≤ 1
  · exact hk
  obtain ⟨a, d, hcard, heq⟩ := htap
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk
    · exact h
  have ha : a ∈ t := by
    rw [heq]; exact ⟨0, by exact_mod_cast hk0, by simp⟩
  have hinj : Set.InjOn f t := by
    intro x hx y hy hxy
    have h1 := hf x (ht hx); have h2 := hf y (ht hy); omega
  apply hB (f '' t)
  · rintro _ ⟨x, hx, rfl⟩; exact hfB x (ht hx)
  · refine ⟨f a, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, hinj.encard_image, ← ENat.card_coe_set_eq, hcard]
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' := hx
        rw [heq] at hx'
        obtain ⟨n, hn, rfl⟩ := hx'
        refine ⟨n, hn, ?_⟩
        have h1 := hf _ (ht hx); have h2 := hf a (ht ha)
        simp only [smul_eq_mul] at h1 ⊢; omega
      · rintro ⟨n, hn, rfl⟩
        have hx : a + n • d ∈ t := by rw [heq]; exact ⟨n, hn, rfl⟩
        refine ⟨a + n • d, hx, ?_⟩
        have h1 := hf _ (ht hx); have h2 := hf a (ht ha)
        simp only [smul_eq_mul] at h1 ⊢; omega

theorem block (i : ℕ) : (1 : ℝ) / 2 ≤ ∑ x ∈ Finset.Ico ((2:ℕ) ^ i) (2 ^ (i + 1)), (x : ℝ)⁻¹ := by
  have h := Finset.card_nsmul_le_sum (Finset.Ico ((2:ℕ) ^ i) (2 ^ (i + 1))) (fun x : ℕ => (x : ℝ)⁻¹)
    ((2 : ℝ) ^ (i + 1))⁻¹ (by
      intro x hx
      rw [Finset.mem_Ico] at hx
      have hxpos : (0 : ℝ) < x := by
        have : 0 < 2 ^ i := by positivity
        exact_mod_cast (by omega : 0 < x)
      apply inv_anti₀ hxpos
      exact_mod_cast hx.2.le)
  rw [Nat.card_Ico, show 2 ^ (i + 1) - 2 ^ i = 2 ^ i by rw [pow_succ]; omega,
    nsmul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  push_cast
  rw [pow_succ]
  field_simp

theorem dyadic (a m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ x ∈ Finset.Ico ((2:ℕ) ^ a) (2 ^ (a + m)), (x : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by norm_num) (by omega) :
        2 ^ a ≤ 2 ^ (a + m))
      (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (a + m) ≤ 2 ^ (a + (m + 1)))]
    have := block (a + m)
    rw [show a + m + 1 = a + (m + 1) by omega] at this
    push_cast
    linarith

end OMA.H1aux

open Erdos142 Filter OMA.H1aux in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R2_H2_R1.H1 := by
  intro k hk
  filter_upwards [eventually_ge_atTop 2] with j hj
  set N := 2 ^ j with hNdef
  set M := 2 ^ (j / 2) with hMdef
  have hN4 : 4 ≤ N := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hMN : M ≤ N := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  -- extremizer
  have hmem : r k N ∈ {x | ∃ (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x} := by
    apply Nat.sSup_mem
    · refine ⟨0, ∅, by simp, ?_, rfl⟩
      intro t ht hap
      rw [Finset.coe_empty, Set.subset_empty_iff] at ht
      subst ht
      exact absurd hap (Set.not_isAPOfLength_empty (by exact_mod_cast (by omega : 0 < k)))
    · refine ⟨N, ?_⟩
      rintro _ ⟨S, hS, _, rfl⟩
      simpa using Finset.card_le_card hS
  obtain ⟨B, hBsub, hBfree, hBcard⟩ := hmem
  rw [← hBcard]
  let P : ℕ → ℕ → Prop := fun s x => s ≤ x + N ∧ x + N - s ∈ B
  let As : ℕ → Finset ℕ := fun s => (Finset.Icc M N).filter (fun x => P s x)
  let w : ℕ → ℝ := fun s => ∑ x ∈ As s, (x : ℝ)⁻¹
  set H := ∑ x ∈ Finset.Icc M N, (x : ℝ)⁻¹ with hH
  have hsum : (B.card : ℝ) * H ≤ ∑ s ∈ Finset.range (2 * N + 1), w s := by
    have : ∑ s ∈ Finset.range (2 * N + 1), w s =
        ∑ x ∈ Finset.Icc M N, (((Finset.range (2 * N + 1)).filter (fun s => P s x)).card : ℝ)
          * (x : ℝ)⁻¹ := by
      simp only [w, As, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [this, hH, Finset.mul_sum]
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [Finset.mem_Icc] at hx
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card_of_injOn (fun b => x + N - b) (by
        intro b hb
        have hb' := Finset.mem_Icc.1 (hBsub hb)
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range, P]
        refine ⟨by omega, by omega, ?_⟩
        rw [show x + N - (x + N - b) = b by omega]; exact hb)
      (by
        intro b hb c hc hbc
        have hb' := Finset.mem_Icc.1 (hBsub hb)
        have hc' := Finset.mem_Icc.1 (hBsub hc)
        simp only at hbc; omega)
  obtain ⟨s, hs, hws⟩ := Finset.exists_le_of_sum_le (s := Finset.range (2 * N + 1)) ⟨0, by simp⟩
    (f := fun _ => (B.card : ℝ) * H / (2 * N + 1)) (g := w) (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : ((2 * N + 1 : ℕ) : ℝ) * ((B.card : ℝ) * H / (2 * N + 1)) = B.card * H := by
        push_cast; field_simp
      rw [this]
      exact hsum)
  refine ⟨As s, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [Finset.coe_filter]
    exact free_of_shift (A := {x | x ∈ Finset.Icc M N ∧ P s x}) hBfree s N (fun x => x + N - s)
      (fun x hx => by have := hx.2.1; show x + N - s + s = x + N; omega) (fun x hx => hx.2.2)
  · -- harmonic lower bound
    have hHj : (j : ℝ) / 4 ≤ H := by
      have h1 := dyadic (j / 2) (j - j / 2)
      rw [show j / 2 + (j - j / 2) = j by omega] at h1
      have h2 : ∑ x ∈ Finset.Ico ((2:ℕ) ^ (j / 2)) (2 ^ j), (x : ℝ)⁻¹ ≤ H :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
          (fun _ _ _ => by positivity)
      have h3 : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j ≤ 2 * (j - j / 2))
      linarith
    have hws' : w s = ∑ n ∈ As s, (n : ℝ)⁻¹ := rfl
    rw [← hws']
    have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have hc : (0 : ℝ) ≤ B.card := by positivity
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have key : (j : ℝ) * (B.card / N) ≤ 10 * ((B.card : ℝ) * H / (2 * N + 1)) := by
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hc hj0, mul_le_mul_of_nonneg_left hHj hc,
        mul_nonneg (mul_nonneg hc hj0) (by linarith : (0 : ℝ) ≤ N - 2)]
    have hNcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
    rw [← hNcast]
    linarith
