import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R2_H3_R1

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R2_H3_R1.H2 := by
  classical
  intro k N p hk3 _ hNp S hS hfree
  have : NeZero p := ⟨by omega⟩
  rintro ⟨a, d, hd, hall⟩
  have hex : ∀ i : ℕ, ∃ x : ℕ, i < k → (x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hx, hxe⟩ := mem_image.mp (hall i hi)
      exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hex
  set δ : ℤ := (x 1 : ℤ) - x 0 with hδ
  have hbound : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := fun i hi => mem_Icc.mp (hS (hx i hi).1)
  have hδd : ((δ : ℤ) : ZMod p) = d := by
    rw [hδ]
    push_cast
    rw [(hx 1 (by omega)).2, (hx 0 (by omega)).2]
    push_cast
    ring
  have hstep : ∀ i, i + 1 < k → (x (i + 1) : ℤ) - x i = δ := by
    intro i hi
    have h1 : ((((x (i + 1) : ℤ) - x i) - δ : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hδd, (hx (i + 1) hi).2, (hx i (by omega)).2]
      push_cast
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have := hbound (i + 1) hi
    have := hbound i (by omega)
    have := hbound 1 (by omega)
    have := hbound 0 (by omega)
    have h2 : |((x (i + 1) : ℤ) - x i) - δ| < (p : ℤ) := by
      rw [abs_lt, hδ]
      constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h1 h2
    linarith
  have hlin : ∀ i, i < k → (x i : ℤ) = x 0 + i * δ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := hstep i hi
      have := ih (by omega)
      push_cast
      linarith
  have hδ0 : δ ≠ 0 := by
    intro h0
    apply hd
    rw [← hδd, h0]
    simp
  apply hfree
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · refine ⟨x (k - 1), (-δ).toNat, by omega, ?_⟩
    intro i hi
    have e : x (k - 1) + i * (-δ).toNat = x (k - 1 - i) := by
      have h1 := hlin (k - 1) (by omega)
      have h2 := hlin (k - 1 - i) (by omega)
      have h3 : ((-δ).toNat : ℤ) = -δ := Int.toNat_of_nonneg (by omega)
      have h4 : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by omega
      have : ((x (k - 1) + i * (-δ).toNat : ℕ) : ℤ) = (x (k - 1 - i) : ℤ) := by
        push_cast
        rw [h3, h1, h2, h4]
        ring
      exact_mod_cast this
    rw [e]
    exact (hx (k - 1 - i) (by omega)).1
  · refine ⟨x 0, δ.toNat, by omega, ?_⟩
    intro i hi
    have e : x 0 + i * δ.toNat = x i := by
      have h2 := hlin i hi
      have h3 : (δ.toNat : ℤ) = δ := Int.toNat_of_nonneg (by omega)
      have : ((x 0 + i * δ.toNat : ℕ) : ℤ) = (x i : ℤ) := by
        push_cast
        rw [h3, h2]
      exact_mod_cast this
    rw [e]
    exact (hx i hi).1
