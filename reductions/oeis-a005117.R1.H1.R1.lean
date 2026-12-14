import OMAReductions.R_oeis_a005117_R1

/-!
Reduction oeis-a005117.R1.H1.R1 of the infinitude subproblem H1 of oeis-a005117.R1.
Computes coeff 0..3 explicitly, derives modular obstructions for n = 3 (b % 6 = 0 or 2)
and n = 4 (b % 3 != 2), proves unconditionally that even coefficient sums force even
qualifying bases for all n >= 5, and partitions n >= 3 across H1..H4.
-/

namespace OMA.R_oeis_a005117_R1_H1_R1

open OMA.S_oeis_a005117

section Helpers

private theorem coeff_0 : coeff 0 = 1 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 0, coeff j < x}
  change sInf S = 1
  have he : 1 ∈ S := ⟨⟨by decide, squarefree_one⟩, fun j hj => by omega⟩
  have hs := Nat.sInf_mem ⟨1, he⟩
  exact le_antisymm (Nat.sInf_le he) (show 1 ≤ sInf S from hs.1.1)

private theorem coeff_1 : coeff 1 = 2 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 1, coeff j < x}
  change sInf S = 2
  have he : 2 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 2 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j
    simp [coeff_0]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨2, he⟩
  have hlast := hs.2 0 (by decide)
  rw [coeff_0] at hlast
  omega

private theorem coeff_2 : coeff 2 = 3 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 2, coeff j < x}
  change sInf S = 3
  have he : 3 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 3 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coeff_0, coeff_1]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨3, he⟩
  have hlast := hs.2 1 (by decide)
  rw [coeff_1] at hlast
  omega

private theorem coeff_3 : coeff 3 = 5 := by
  unfold coeff
  rw [Nat.nth_eq_sInf]
  let S : Set ℕ := {x | (0 < x ∧ Squarefree x) ∧ ∀ j < 3, coeff j < x}
  change sInf S = 5
  have he : 5 ∈ S := by
    refine ⟨⟨by decide, (show Nat.Prime 5 by decide).squarefree⟩, ?_⟩
    intro j hj
    interval_cases j <;> simp [coeff_0, coeff_1, coeff_2]
  apply le_antisymm (Nat.sInf_le he)
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨5, he⟩
  have hlast := hs.2 2 (by decide)
  rw [coeff_2] at hlast
  by_contra h
  have hb : sInf S = 4 := by omega
  have hf : Squarefree 4 := hb ▸ hs.1.2
  exact (Nat.squarefree_iff_prime_squarefree.mp hf 2 (by decide)) (by decide)

private lemma poly_gt_three {n b : ℕ} (hn : 3 ≤ n) (hb : 1 ≤ b) :
    3 < ∑ i ∈ Finset.range n, coeff i * b ^ i := by
  have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ i ∈ ({0, 1} : Finset ℕ), coeff i * b ^ i) ≤
      ∑ i ∈ Finset.range n, coeff i * b ^ i :=
    Finset.sum_le_sum_of_subset h01
  have h01_val : (∑ i ∈ ({0, 1} : Finset ℕ), coeff i * b ^ i) = 1 + 2 * b := by
    rw [Finset.sum_pair (by decide)]
    simp [coeff_0, coeff_1]
  have h2 : 2 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h012 : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum3 : (∑ i ∈ ({0, 1, 2} : Finset ℕ), coeff i * b ^ i) ≤
      ∑ i ∈ Finset.range n, coeff i * b ^ i :=
    Finset.sum_le_sum_of_subset h012
  have h012_val : (∑ i ∈ ({0, 1, 2} : Finset ℕ), coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [coeff_0, coeff_1, coeff_2]
    ring
  have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb
  omega

private lemma bases_3_sub :
    primeBases 3 ⊆ {b : ℕ | 3 < b ∧ (b % 6 = 0 ∨ b % 6 = 2) ∧ Nat.Prime (1 + 2 * b + 3 * b ^ 2)} := by
  intro b hb
  rcases hb with ⟨hgt, hpr⟩
  rw [coeff_2] at hgt
  have hsum : (∑ i ∈ Finset.range 3, coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 := by
    simp [Finset.sum_range_succ, coeff_0, coeff_1, coeff_2]
  rw [hsum] at hpr
  have hval_gt : 3 < 1 + 2 * b + 3 * b ^ 2 := by
    have : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
    omega
  have hne2 : b % 2 ≠ 1 := by
    intro hodd
    have hpow : b ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
    have hdiv2 : 2 ∣ 1 + 2 * b + 3 * b ^ 2 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod 1, Nat.mul_mod 3, hpow]
      omega
    have h2 := (hpr.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp hdiv2
    omega
  have hne3 : b % 3 ≠ 1 := by
    intro hm1
    have hpow : b ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hm1]
    have hdiv3 : 3 ∣ 1 + 2 * b + 3 * b ^ 2 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod 1, Nat.mul_mod 2, Nat.mul_mod 3, hm1, hpow]
    have h3 := (hpr.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hdiv3
    omega
  exact ⟨hgt, by omega, hpr⟩

private lemma bases_4_sub :
    primeBases 4 ⊆ {b : ℕ | 5 < b ∧ b % 3 ≠ 2 ∧ Nat.Prime (1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3)} := by
  intro b hb
  rcases hb with ⟨hgt, hpr⟩
  rw [coeff_3] at hgt
  have hsum : (∑ i ∈ Finset.range 4, coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 := by
    simp [Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3]
  rw [hsum] at hpr
  have hval_gt : 3 < 1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 := by
    have : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
    have : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b (by omega)
    omega
  have hne3 : b % 3 ≠ 2 := by
    intro hm2
    have hpow2 : b ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hm2]
    have hpow3 : b ^ 3 % 3 = 2 := by rw [Nat.pow_mod, hm2]
    have hdiv3 : 3 ∣ 1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (1 + 2 * b), Nat.add_mod 1,
          Nat.mul_mod 2, Nat.mul_mod 3, Nat.mul_mod 5, hm2, hpow2, hpow3]
    have h3 := (hpr.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hdiv3
    omega
  exact ⟨hgt, hne3, hpr⟩

private lemma even_base_of_even_sum {n b : ℕ} (hn : 5 ≤ n)
    (heven_sum : 2 ∣ ∑ i ∈ Finset.range n, coeff i) (hb : b ∈ primeBases n) :
    2 ∣ b := by
  rcases hb with ⟨hgt, hpr⟩
  have hb1 : 1 ≤ b := by omega
  have hgt3 : 3 < ∑ i ∈ Finset.range n, coeff i * b ^ i := poly_gt_three (by omega) hb1
  by_contra hnb
  have hb_mod : b % 2 = 1 := by omega
  have hbz : (b : ZMod 2) = 1 := by
    have := ZMod.natCast_eq_zero_iff (b - 1) 2
    have hsub : 2 ∣ b - 1 := by omega
    have h0 : ((b - 1 : ℕ) : ZMod 2) = 0 := this.mpr hsub
    have hb1' : 1 ≤ b := hb1
    push_cast [hb1'] at h0
    exact eq_of_sub_eq_zero h0
  have hz_poly : ((∑ i ∈ Finset.range n, coeff i * b ^ i : ℕ) : ZMod 2) = 0 := by
    push_cast
    simp only [hbz, one_pow, mul_one]
    rw [← Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr heven_sum
  have hdvd2 : 2 ∣ ∑ i ∈ Finset.range n, coeff i * b ^ i :=
    (ZMod.natCast_eq_zero_iff _ 2).mp hz_poly
  have h2 := (hpr.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp hdvd2
  omega

end Helpers

def H1 : Prop :=
  {b : ℕ | 3 < b ∧ (b % 6 = 0 ∨ b % 6 = 2) ∧ Nat.Prime (1 + 2 * b + 3 * b ^ 2)}.Infinite

def H2 : Prop :=
  {b : ℕ | 5 < b ∧ b % 3 ≠ 2 ∧ Nat.Prime (1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3)}.Infinite

def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    {b : ℕ | b ∈ primeBases n ∧ 2 ∣ b}.Infinite

def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ¬ 2 ∣ (∑ i ∈ Finset.range n, coeff i) → (primeBases n).Infinite

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a005117_R1.H1 := by
  intro h1 h2 h3 h4 n hn
  by_cases hn3 : n = 3
  · subst hn3
    have hsub : {b : ℕ | 3 < b ∧ (b % 6 = 0 ∨ b % 6 = 2) ∧ Nat.Prime (1 + 2 * b + 3 * b ^ 2)} ⊆
        primeBases 3 := by
      intro b ⟨hgt, _, hpr⟩
      refine ⟨?_, ?_⟩
      · simpa [coeff_2] using hgt
      · have hsum : (∑ i ∈ Finset.range 3, coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 := by
          simp [Finset.sum_range_succ, coeff_0, coeff_1, coeff_2]
        rwa [hsum]
    exact h1.mono hsub
  · by_cases hn4 : n = 4
    · subst hn4
      have hsub : {b : ℕ | 5 < b ∧ b % 3 ≠ 2 ∧ Nat.Prime (1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3)} ⊆
          primeBases 4 := by
        intro b ⟨hgt, _, hpr⟩
        refine ⟨?_, ?_⟩
        · simpa [coeff_3] using hgt
        · have hsum : (∑ i ∈ Finset.range 4, coeff i * b ^ i) = 1 + 2 * b + 3 * b ^ 2 + 5 * b ^ 3 := by
            simp [Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3]
          rwa [hsum]
      exact h2.mono hsub
    · have hn5 : 5 ≤ n := by omega
      by_cases heven : 2 ∣ ∑ i ∈ Finset.range n, coeff i
      · exact (h3 n hn5 heven).mono (fun _ hb => hb.1)
      · exact h4 n hn5 heven

end OMA.R_oeis_a005117_R1_H1_R1
