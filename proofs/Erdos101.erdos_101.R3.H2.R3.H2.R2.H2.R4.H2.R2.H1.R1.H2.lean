import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H2.R2.H1.R1.H2: double count pairs (a, p) with a in W p: some anchor a lies in at least 4|Z|/|B| of the four-point sets; square this and combine with the two size bounds
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2_H1_R1.H2 := by
  show ∀ c C N : ℕ, 0 < N → ∀ (B Z : Finset (EuclideanSpace ℝ (Fin 2))) (W : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), B.card ^ 2 ≤ C * N → N ≤ c ^ 2 * Z.card → (∀ p ∈ Z, W p ⊆ B ∧ (W p).card = 4) → ∃ a ∈ B, ∃ Y ⊆ Z, N ≤ c ^ 4 * C * Y.card ^ 2 ∧ ∀ y ∈ Y, a ∈ W y
  classical
  intro c C N hN B Z W hB hZ hW
  have hZpos : 0 < Z.card := by
    rcases Nat.eq_zero_or_pos Z.card with h | h
    · rw [h, Nat.mul_zero] at hZ
      omega
    · exact h
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hZpos
  have hBne : B.Nonempty := by
    have h1 := hW p0 hp0
    have h2 : 0 < (W p0).card := by
      rw [h1.2]
      norm_num
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h2
    exact ⟨x, h1.1 hx⟩
  obtain ⟨a, haB, hamax⟩ := Finset.exists_max_image B
    (fun b => (Finset.filter (fun p => b ∈ W p) Z).card) hBne
  have hsum : (Finset.sum B (fun b => (Finset.filter (fun p => b ∈ W p) Z).card))
      = Finset.sum Z (fun p => (Finset.filter (fun b => b ∈ W p) B).card) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hfil : ∀ p ∈ Z, (Finset.filter (fun b => b ∈ W p) B).card = 4 := by
    intro p hp
    have h1 := hW p hp
    have h2 : Finset.filter (fun b => b ∈ W p) B = W p := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨h1.1 h, h⟩
    rw [h2, h1.2]
  have hsum2 : Finset.sum Z (fun p => (Finset.filter (fun b => b ∈ W p) B).card) = 4 * Z.card := by
    rw [Finset.sum_congr rfl hfil, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hle : (Finset.sum B (fun b => (Finset.filter (fun p => b ∈ W p) Z).card))
      ≤ B.card * (Finset.filter (fun p => a ∈ W p) Z).card := by
    have h1 := Finset.sum_le_card_nsmul B
      (fun b => (Finset.filter (fun p => b ∈ W p) Z).card)
      ((Finset.filter (fun p => a ∈ W p) Z).card) (fun b hb => hamax b hb)
    rw [smul_eq_mul] at h1
    exact h1
  have h4 : 4 * Z.card ≤ B.card * (Finset.filter (fun p => a ∈ W p) Z).card := by
    rw [← hsum2, ← hsum]
    exact hle
  refine ⟨a, haB, Finset.filter (fun p => a ∈ W p) Z, Finset.filter_subset _ _, ?_, ?_⟩
  · generalize (Finset.filter (fun p => a ∈ W p) Z).card = y at h4 ⊢
    generalize Z.card = z at h4 hZ
    generalize B.card = b at h4 hB
    have e1 : (4 * z) ^ 2 ≤ (b * y) ^ 2 := Nat.pow_le_pow_left h4 2
    have e2 : (b * y) ^ 2 ≤ C * N * y ^ 2 := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_right _ hB
    have e3 : N ^ 2 ≤ (c ^ 2 * z) ^ 2 := Nat.pow_le_pow_left hZ 2
    have e5 : z ^ 2 ≤ (4 * z) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e4 : N * N ≤ N * (c ^ 4 * C * y ^ 2) := by
      calc N * N = N ^ 2 := by ring
        _ ≤ (c ^ 2 * z) ^ 2 := e3
        _ = c ^ 4 * z ^ 2 := by ring
        _ ≤ c ^ 4 * (4 * z) ^ 2 := Nat.mul_le_mul_left _ e5
        _ ≤ c ^ 4 * (C * N * y ^ 2) := Nat.mul_le_mul_left _ (le_trans e1 e2)
        _ = N * (c ^ 4 * C * y ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left e4 hN
  · intro y hy
    exact (Finset.mem_filter.mp hy).2
