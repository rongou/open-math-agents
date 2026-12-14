import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R3

/-!
# Density bound and Bertrand prime-field embedding for 4-AP-free subsets of `[1, N]`
-/

open Finset

private lemma no_ap4_of_free {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S := by
  rintro ⟨a, d, hd, hterms⟩
  let f (i : ℕ) := a + i * d
  let T := (Finset.range 4).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 4 := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hle : (4 : ℕ∞) ≤ 1 := hfree _ hsub ⟨a, d, by simp [hcard], hT⟩
  norm_num at hle

private lemma natCast_zmod_eq_of_lt {p x y : ℕ} (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le x) hx
  have : NeZero p := ⟨hp.ne'⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R3.H1 := by
  intro N hN2 S hSN hSfree
  have hfree := no_ap4_of_free hSfree
  constructor
  · let K := (N + 3) / 4
    let B (k : ℕ) : Finset ℕ := Finset.Icc (4 * k + 1) (4 * k + 4)
    have hcover : S ⊆ (Finset.range K).biUnion (fun k => S ∩ B k) := by
      intro x hxS
      have hxIcc := hSN hxS
      rw [Finset.mem_Icc] at hxIcc
      refine Finset.mem_biUnion.mpr ⟨(x - 1) / 4, Finset.mem_range.mpr ?_, Finset.mem_inter.mpr ⟨hxS, ?_⟩⟩
      · change (x - 1) / 4 < (N + 3) / 4
        omega
      · rw [Finset.mem_Icc]
        omega
    have hblk (k : ℕ) : (S ∩ B k).card ≤ 3 := by
      by_contra! h4
      have hBc : (B k).card = 4 := by
        dsimp [B]
        rw [Nat.card_Icc]
        omega
      have heq : S ∩ B k = B k :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      apply hfree
      refine ⟨4 * k + 1, 1, Nat.zero_lt_one, fun i hi => ?_⟩
      have hiB : 4 * k + 1 + i * 1 ∈ B k := by
        rw [Finset.mem_Icc]
        omega
      rw [← heq] at hiB
      exact (Finset.mem_inter.mp hiB).1
    have hScard : S.card ≤ 3 * K := calc
      S.card ≤ ((Finset.range K).biUnion (fun k => S ∩ B k)).card := Finset.card_le_card hcover
      _ ≤ ∑ k ∈ Finset.range K, (S ∩ B k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.range K, 3 := Finset.sum_le_sum fun k _ => hblk k
      _ = 3 * K := by simp [mul_comm]
    have h4K : 4 * K ≤ N + 3 := Nat.mul_div_le (N + 3) 4
    omega
  · obtain ⟨p, hp, h2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
    refine ⟨p, hp, h2N, by omega, ?_, ?_⟩
    · apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      have hx1 := Finset.mem_Icc.mp (hSN hx)
      have hy1 := Finset.mem_Icc.mp (hSN hy)
      exact natCast_zmod_eq_of_lt (by omega) (by omega) hxy
    · rintro ⟨a, d, hd0, hap⟩
      have get_mem (i : ℕ) (hi : i < 4) : ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
        obtain ⟨x, hxS, hxe⟩ := Finset.mem_image.mp (hap i hi)
        exact ⟨x, hxS, hxe⟩
      obtain ⟨x0, hx0S, hx0eq⟩ := get_mem 0 (by omega)
      obtain ⟨x1, hx1S, hx1eq⟩ := get_mem 1 (by omega)
      obtain ⟨x2, hx2S, hx2eq⟩ := get_mem 2 (by omega)
      obtain ⟨x3, hx3S, hx3eq⟩ := get_mem 3 (by omega)
      have hx0b := Finset.mem_Icc.mp (hSN hx0S)
      have hx1b := Finset.mem_Icc.mp (hSN hx1S)
      have hx2b := Finset.mem_Icc.mp (hSN hx2S)
      have hx3b := Finset.mem_Icc.mp (hSN hx3S)
      have hx01ne : x0 ≠ x1 := by
        intro heq
        subst heq
        have hz : a + ((0 : ℕ) : ZMod p) * d = a + ((1 : ℕ) : ZMod p) * d := hx0eq.symm.trans hx1eq
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hz
        exact hd0 (by linear_combination -hz)
      rcases lt_or_gt_of_ne hx01ne with hlt | hgt
      · let δ := x1 - x0
        have hδ1 : 1 ≤ δ := by omega
        have hδN : δ ≤ N - 1 := by omega
        have hd_cast : d = (δ : ZMod p) := by
          have hsub : (x1 : ZMod p) - (x0 : ZMod p) = d := by
            rw [hx0eq, hx1eq]
            simp
          rw [← hsub, ← Nat.cast_sub hlt.le]
        have hx2_eq : x2 = x1 + δ := by
          apply natCast_zmod_eq_of_lt (by omega : x2 < p) (by omega : x1 + δ < p)
          push_cast
          rw [hx2eq, hx1eq, hd_cast]
          push_cast
          ring
        have hx3_eq : x3 = x2 + δ := by
          apply natCast_zmod_eq_of_lt (by omega : x3 < p) (by omega : x2 + δ < p)
          push_cast
          rw [hx3eq, hx2eq, hd_cast]
          push_cast
          ring
        apply hfree
        refine ⟨x0, δ, hδ1, fun i hi => ?_⟩
        interval_cases i
        · simpa using hx0S
        · simpa [show x0 + δ = x1 by omega] using hx1S
        · simpa [show x0 + 2 * δ = x2 by omega] using hx2S
        · simpa [show x0 + 3 * δ = x3 by omega] using hx3S
      · let δ := x0 - x1
        have hδ1 : 1 ≤ δ := by omega
        have hδN : δ ≤ N - 1 := by omega
        have hd_cast : d = -((δ : ZMod p)) := by
          have hsub : (x0 : ZMod p) - (x1 : ZMod p) = -d := by
            rw [hx0eq, hx1eq]
            simp
          have hneg : -((x0 : ZMod p) - (x1 : ZMod p)) = d := by rw [hsub]; ring
          rw [← hneg, ← Nat.cast_sub hgt.le]
        have hneg : ((δ : ℕ) : ZMod p) = -d := by rw [hd_cast]; ring
        have hx1_eq : x1 = x2 + δ := by
          apply natCast_zmod_eq_of_lt (by omega : x1 < p) (by omega : x2 + δ < p)
          push_cast
          rw [hx1eq, hx2eq, hneg]
          push_cast
          ring
        have hx2_eq : x2 = x3 + δ := by
          apply natCast_zmod_eq_of_lt (by omega : x2 < p) (by omega : x3 + δ < p)
          push_cast
          rw [hx2eq, hx3eq, hneg]
          push_cast
          ring
        apply hfree
        refine ⟨x3, δ, hδ1, fun i hi => ?_⟩
        interval_cases i
        · simpa using hx3S
        · simpa [show x3 + δ = x2 by omega] using hx2S
        · simpa [show x3 + 2 * δ = x1 by omega] using hx1S
        · simpa [show x3 + 3 * δ = x0 by omega] using hx0S
