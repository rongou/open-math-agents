import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `H1`: Block Bound and Prime Embedding for 4-AP-Free Sets
-/

private lemma contains_ap4 {b d : ℕ} {S : Finset ℕ} (hd : 0 < d)
    (hmem : ∀ i < 4, b + i * d ∈ S) : ¬ (S : Set ℕ).IsAPOfLengthFree 4 := by
  intro hfree
  let f : ℕ → ℕ := fun i ↦ b + i * d
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let P := (Finset.range 4).image f
  have hcard : P.card = 4 := by
    simp [P, Finset.card_image_of_injective _ hf]
  have hsub : (P : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength 4 := by
    refine ⟨b, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ ↦ (n : ℕ∞)) hcard
    · ext x
      simp [P, f]
  have hkle : (4 : ℕ∞) ≤ 1 := hfree _ hsub hap
  have hkle' : 4 ≤ 1 := by exact_mod_cast hkle
  omega

private lemma block_bound {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) : 4 * S.card ≤ 3 * (N + 3) := by
  let M : ℕ := (N + 3) / 4
  let B : ℕ → Finset ℕ := fun k ↦ Finset.Icc (4 * k + 1) (4 * k + 4)
  have hcover : S ⊆ (Finset.range M).biUnion (fun k ↦ S ∩ B k) := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hS hx)
    refine Finset.mem_biUnion.mpr ⟨(x - 1) / 4, Finset.mem_range.mpr ?_, Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ?_⟩⟩
    · dsimp [M]; omega
    · omega
  have hblk : ∀ k : ℕ, (S ∩ B k).card ≤ 3 := by
    intro k
    by_contra hgt
    have hge4 : 4 ≤ (S ∩ B k).card := by omega
    have hBcard : (B k).card ≤ 4 := by
      dsimp [B]
      rw [Nat.card_Icc]
      omega
    have heq : S ∩ B k = B k := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hBcard.trans hge4)
    have hsub : B k ⊆ S := by
      rw [← heq]
      exact Finset.inter_subset_left
    refine contains_ap4 (b := 4 * k + 1) (d := 1) (S := S) (by omega) (fun i hi ↦ hsub ?_) hfree
    dsimp [B]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : S.card ≤ 3 * M := by
    calc S.card
        ≤ ((Finset.range M).biUnion (fun k ↦ S ∩ B k)).card := Finset.card_le_card hcover
      _ ≤ ∑ k ∈ Finset.range M, (S ∩ B k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.range M, 3 := Finset.sum_le_sum (fun k _ ↦ hblk k)
      _ = 3 * M := by simp [mul_comm]
  have hM : 4 * M ≤ N + 3 := by dsimp [M]; omega
  omega

private lemma nat_eq_of_zmod_eq {p a b : ℕ} [NeZero p] (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hval := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  exact hval

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1.H1 := by
  intro N hN S hS hfree
  refine ⟨block_bound hS hfree, ?_⟩
  obtain ⟨p, hp, hp2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, hp, hp2N, by omega, ?_, ?_⟩
  · refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hS hx)).2
    have hyN : y ≤ N := (Finset.mem_Icc.mp (hS hy)).2
    exact nat_eq_of_zmod_eq (by omega) (by omega) hxy
  · rintro ⟨a, d, hd0, hap⟩
    have hmem : ∀ i : ℕ, i < 4 → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
      intro i hi
      exact Finset.mem_image.mp (hap i hi)
    obtain ⟨x₀, hx₀, hx₀eq⟩ := hmem 0 (by omega)
    obtain ⟨x₁, hx₁, hx₁eq⟩ := hmem 1 (by omega)
    obtain ⟨x₂, hx₂, hx₂eq⟩ := hmem 2 (by omega)
    obtain ⟨x₃, hx₃, hx₃eq⟩ := hmem 3 (by omega)
    have hx₀N : x₀ ≤ N := (Finset.mem_Icc.mp (hS hx₀)).2
    have hx₁N : x₁ ≤ N := (Finset.mem_Icc.mp (hS hx₁)).2
    have hx₂N : x₂ ≤ N := (Finset.mem_Icc.mp (hS hx₂)).2
    have hx₃N : x₃ ≤ N := (Finset.mem_Icc.mp (hS hx₃)).2
    have hne : x₀ ≠ x₁ := by
      intro heq
      apply hd0
      have h01 : (x₀ : ZMod p) = (x₁ : ZMod p) := by rw [heq]
      rw [hx₀eq, hx₁eq] at h01
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h01
      exact eq_of_sub_eq_zero (by linear_combination -h01)
    have heq02 : x₀ + x₂ = 2 * x₁ := by
      apply nat_eq_of_zmod_eq (p := p) (by omega) (by omega)
      push_cast
      rw [hx₀eq, hx₁eq, hx₂eq]
      push_cast
      ring
    have heq13 : x₁ + x₃ = 2 * x₂ := by
      apply nat_eq_of_zmod_eq (p := p) (by omega) (by omega)
      push_cast
      rw [hx₁eq, hx₂eq, hx₃eq]
      push_cast
      ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine contains_ap4 (b := x₀) (d := x₁ - x₀) (S := S) (by omega) ?_ hfree
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · simpa using hx₀
      · convert hx₁ using 1; omega
      · convert hx₂ using 1; omega
      · convert hx₃ using 1; omega
    · refine contains_ap4 (b := x₃) (d := x₀ - x₁) (S := S) (by omega) ?_ hfree
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · simpa using hx₃
      · convert hx₂ using 1; omega
      · convert hx₁ using 1; omega
      · convert hx₀ using 1; omega
