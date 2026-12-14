import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Block Bound and Prime Embedding for 4-AP-Free Sets
-/

private lemma no_four_ap_nat {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree 4)
    {a d : ℕ} (hd : d ≠ 0) (hmem : ∀ i : ℕ, i < 4 → a + i * d ∈ S) : False := by
  let T : Finset ℕ := (Finset.range 4).image (fun n => a + n * d)
  have ht_sub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    rcases hx with ⟨n, hn, rfl⟩
    exact hmem n hn
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := fun m n hmn =>
    Nat.mul_right_cancel (Nat.pos_of_ne_zero hd) (Nat.add_left_cancel hmn)
  have hT_card : T.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard : ENat.card (T : Set ℕ) = 4 := by
    rw [ENat.card_coe_set_eq]
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using congrArg (Nat.cast (R := ℕ∞)) hT_card
  have ht_eq : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext x
    simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
  have hle : (4 : ℕ∞) ≤ 1 := hfree (T : Set ℕ) ht_sub ⟨a, d, hcard, ht_eq⟩
  norm_num at hle

private lemma block_bound {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) : 4 * S.card ≤ 3 * (N + 3) := by
  let k := (N + 3) / 4
  have hsub : S ⊆ (Finset.range k).biUnion (fun m => S ∩ Finset.Icc (4 * m + 1) (4 * m + 4)) := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_biUnion]
    refine ⟨(x - 1) / 4, Finset.mem_range.mpr ?_, Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ?_⟩⟩
    · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      have : (x - 1) / 4 * 4 ≤ x - 1 := Nat.div_mul_le_self _ 4
      omega
    · omega
  have hcard_le : S.card ≤ ∑ m ∈ Finset.range k, (S ∩ Finset.Icc (4 * m + 1) (4 * m + 4)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hblock : ∀ m, (S ∩ Finset.Icc (4 * m + 1) (4 * m + 4)).card ≤ 3 := by
    intro m
    by_contra! hgt
    have hIcc_card : (Finset.Icc (4 * m + 1) (4 * m + 4)).card = 4 := by
      rw [Nat.card_Icc]; omega
    have heq : S ∩ Finset.Icc (4 * m + 1) (4 * m + 4) = Finset.Icc (4 * m + 1) (4 * m + 4) :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hmem : ∀ i : ℕ, i < 4 → (4 * m + 1) + i * 1 ∈ S := by
      intro i hi
      have : (4 * m + 1) + i * 1 ∈ Finset.Icc (4 * m + 1) (4 * m + 4) := by
        rw [Finset.mem_Icc]; omega
      rw [← heq] at this
      exact (Finset.mem_inter.mp this).1
    exact no_four_ap_nat hfree one_ne_zero hmem
  have hsum : ∑ m ∈ Finset.range k, (S ∩ Finset.Icc (4 * m + 1) (4 * m + 4)).card ≤ 3 * k := by
    calc ∑ m ∈ Finset.range k, (S ∩ Finset.Icc (4 * m + 1) (4 * m + 4)).card
        ≤ ∑ _m ∈ Finset.range k, 3 := Finset.sum_le_sum (fun m _ => hblock m)
      _ = 3 * k := by simp [mul_comm]
  have hdiv : 4 * k ≤ N + 3 := Nat.mul_div_le (N + 3) 4
  omega

private lemma mod_prime_embed {N : ℕ} (hN : 2 ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  obtain ⟨p, hp, hp2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  refine ⟨p, hp, hp2N, by omega, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hS hx)).2
    have hyN : y ≤ N := (Finset.mem_Icc.mp (hS hy)).2
    have hv := congr_arg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  · rintro ⟨a, d, hd, hmem⟩
    have hmem' : ∀ i : ℕ, i < 4 → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
      intro i hi
      simpa [Finset.mem_image] using hmem i hi
    obtain ⟨x0, hx0, h0⟩ := hmem' 0 (by norm_num)
    obtain ⟨x1, hx1, h1⟩ := hmem' 1 (by norm_num)
    obtain ⟨x2, hx2, h2⟩ := hmem' 2 (by norm_num)
    obtain ⟨x3, hx3, h3⟩ := hmem' 3 (by norm_num)
    have hbd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
    obtain ⟨hx0_1, hx0_N⟩ := hbd x0 hx0
    obtain ⟨hx1_1, hx1_N⟩ := hbd x1 hx1
    obtain ⟨hx2_1, hx2_N⟩ := hbd x2 hx2
    obtain ⟨hx3_1, hx3_N⟩ := hbd x3 hx3
    have hd01 : (((x1 : ℤ) - (x0 : ℤ) : ℤ) : ZMod p) = d := by
      push_cast; rw [h1, h0]; ring
    have hd12 : (((x2 : ℤ) - (x1 : ℤ) : ℤ) : ZMod p) = d := by
      push_cast; rw [h2, h1]; ring
    have hd23 : (((x3 : ℤ) - (x2 : ℤ) : ℤ) : ZMod p) = d := by
      push_cast; rw [h3, h2]; ring
    have heq_int : ∀ u v : ℤ, ((u : ZMod p) = (v : ZMod p)) → |u - v| < (p : ℤ) → u = v := by
      intro u v huv hlt
      have hdvd : (p : ℤ) ∣ u - v := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; exact sub_eq_zero.mpr huv
      exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hlt)
    have hdiff12 : (x1 : ℤ) - (x0 : ℤ) = (x2 : ℤ) - (x1 : ℤ) :=
      heq_int _ _ (hd01.trans hd12.symm) (by rw [abs_lt]; constructor <;> omega)
    have hdiff23 : (x2 : ℤ) - (x1 : ℤ) = (x3 : ℤ) - (x2 : ℤ) :=
      heq_int _ _ (hd12.trans hd23.symm) (by rw [abs_lt]; constructor <;> omega)
    rcases lt_trichotomy x0 x1 with hlt | heq | hgt
    · let δ := x1 - x0
      have hδ : δ ≠ 0 := by omega
      refine no_four_ap_nat hfree hδ (a := x0) (fun i hi => ?_)
      interval_cases i
      · simpa using hx0
      · convert hx1 using 1; omega
      · convert hx2 using 1; omega
      · convert hx3 using 1; omega
    · subst heq
      rw [sub_self, Int.cast_zero] at hd01
      exact hd hd01.symm
    · let δ := x0 - x1
      have hδ : δ ≠ 0 := by omega
      refine no_four_ap_nat hfree hδ (a := x3) (fun i hi => ?_)
      interval_cases i
      · simpa using hx3
      · convert hx2 using 1; omega
      · convert hx1 using 1; omega
      · convert hx0 using 1; omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro N hN S hS hfree
  exact ⟨block_bound hS hfree, mod_prime_embed hN hS hfree⟩
