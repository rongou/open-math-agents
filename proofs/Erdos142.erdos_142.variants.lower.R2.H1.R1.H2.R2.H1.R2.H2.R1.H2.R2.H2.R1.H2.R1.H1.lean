import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R1.H2.R1
-- Credit: @58trgrgy2s-oss
import Mathlib

-- Block count: every block of four consecutive integers misses a point of a 4-AP-free set.
-- Lifting: for a prime p > 2N, three residues of points of [1, N] in arithmetic progression
-- modulo p are in arithmetic progression in the integers, so a 4-AP modulo p lifts.

namespace OMA.Erdos142Lift

theorem no_ap4 (S : Set ℕ) (h : S.IsAPOfLengthFree 4) (a d : ℕ) (hd : 0 < d)
    (hall : ∀ i < 4, a + i * d ∈ S) : False := by
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j hij
    have : i * d = j * d := by simpa using hij
    exact Nat.eq_of_mul_eq_mul_right hd this
  have D3 : Set.IsAPOfLength (((Finset.range 4).image (fun i => a + i * d) : Finset ℕ) : Set ℕ)
      ((4 : ℕ) : ℕ∞) := by
    refine ⟨a, d, ?_, ?_⟩
    · show Set.encard _ = _
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
        Finset.card_range]
    · ext x
      simp [smul_eq_mul]
  have l4 : (((Finset.range 4).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hall i hi
  have h' : S.IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by
    rw [Nat.cast_ofNat]
    exact h
  have := h' _ l4 D3
  have : (4 : ℕ) ≤ 1 := by exact_mod_cast this
  omega

theorem lift_eq {p : ℕ} (u v : ℕ) (hu : u < p) (hv : v < p)
    (h : ((u : ℕ) : ZMod p) = ((v : ℕ) : ZMod p)) : u = v := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at this

end OMA.Erdos142Lift

open OMA.Erdos142Lift in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro N hN S hS hfree
  have noAP := no_ap4 (S : Set ℕ) hfree
  refine ⟨?_, ?_⟩
  · have hblock : ∀ j, (S.filter (fun x => (x - 1) / 4 = j)).card ≤ 3 := by
      intro j
      by_contra hc
      push Not at hc
      have hsub : S.filter (fun x => (x - 1) / 4 = j) ⊆ Finset.Icc (4 * j + 1) (4 * j + 4) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hx1 := hS hx.1
        rw [Finset.mem_Icc] at hx1 ⊢
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc]; omega)
      apply noAP (4 * j + 1) 1 (by norm_num)
      intro i hi
      have hm : 4 * j + 1 + i * 1 ∈ S.filter (fun x => (x - 1) / 4 = j) := by
        rw [heq, Finset.mem_Icc]
        omega
      exact (Finset.mem_filter.mp hm).1
    have hcover : S ⊆ (Finset.range ((N + 3) / 4)).biUnion
        (fun j => S.filter (fun x => (x - 1) / 4 = j)) := by
      intro x hx
      rw [Finset.mem_biUnion]
      refine ⟨(x - 1) / 4, ?_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      have hx1 := hS hx
      rw [Finset.mem_Icc] at hx1
      rw [Finset.mem_range]
      omega
    have hc1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hc2 : ∑ j ∈ Finset.range ((N + 3) / 4), (S.filter (fun x => (x - 1) / 4 = j)).card ≤
        ∑ j ∈ Finset.range ((N + 3) / 4), 3 := Finset.sum_le_sum (fun j _ => hblock j)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc2
    omega
  · obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
    refine ⟨p, hp, hp1, by omega, ?_, ?_⟩
    · apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      have hx' := hS (Finset.mem_coe.mp hx)
      have hy' := hS (Finset.mem_coe.mp hy)
      rw [Finset.mem_Icc] at hx' hy'
      exact lift_eq x y (by omega) (by omega) hxy
    · rintro ⟨a, d, hd, hall⟩
      have hmem : ∀ i < 4, ∃ x ∈ S, (x : ZMod p) = a + ((i : ℕ) : ZMod p) * d := by
        intro i hi
        obtain ⟨x, hx, hx2⟩ := Finset.mem_image.mp (hall i hi)
        exact ⟨x, hx, hx2⟩
      obtain ⟨x0, h0S, h0⟩ := hmem 0 (by norm_num)
      obtain ⟨x1, h1S, h1⟩ := hmem 1 (by norm_num)
      obtain ⟨x2, h2S, h2⟩ := hmem 2 (by norm_num)
      obtain ⟨x3, h3S, h3⟩ := hmem 3 (by norm_num)
      have b0 := hS h0S
      have b1 := hS h1S
      have b2 := hS h2S
      have b3 := hS h3S
      rw [Finset.mem_Icc] at b0 b1 b2 b3
      have e1 : x0 + x2 = 2 * x1 := by
        refine lift_eq (p := p) (x0 + x2) (2 * x1) (by omega) (by omega) ?_
        push_cast
        rw [h0, h1, h2]
        push_cast
        ring
      have e2 : x1 + x3 = 2 * x2 := by
        refine lift_eq (p := p) (x1 + x3) (2 * x2) (by omega) (by omega) ?_
        push_cast
        rw [h1, h2, h3]
        push_cast
        ring
      have hne : x0 ≠ x1 := by
        intro h
        apply hd
        have hdd : ((x1 : ℕ) : ZMod p) - ((x0 : ℕ) : ZMod p) = d := by
          rw [h0, h1]
          push_cast
          ring
        rw [h, sub_self] at hdd
        exact hdd.symm
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · apply noAP x0 (x1 - x0) (by omega)
        intro i hi
        interval_cases i
        · have e : x0 + 0 * (x1 - x0) = x0 := by omega
          rw [e]
          exact h0S
        · have e : x0 + 1 * (x1 - x0) = x1 := by omega
          rw [e]
          exact h1S
        · have e : x0 + 2 * (x1 - x0) = x2 := by omega
          rw [e]
          exact h2S
        · have e : x0 + 3 * (x1 - x0) = x3 := by omega
          rw [e]
          exact h3S
      · apply noAP x3 (x0 - x1) (by omega)
        intro i hi
        interval_cases i
        · have e : x3 + 0 * (x0 - x1) = x3 := by omega
          rw [e]
          exact h3S
        · have e : x3 + 1 * (x0 - x1) = x2 := by omega
          rw [e]
          exact h2S
        · have e : x3 + 2 * (x0 - x1) = x1 := by omega
          rw [e]
          exact h1S
        · have e : x3 + 3 * (x0 - x1) = x0 := by omega
          rw [e]
          exact h0S
