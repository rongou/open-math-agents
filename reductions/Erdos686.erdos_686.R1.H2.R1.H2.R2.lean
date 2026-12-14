import OMAReductions.R_Erdos686_erdos_686_R1_H2_R1
import Mathlib

/-! An explicit endpoint bound for ratios that are kth powers of rationals,
where k is the common block length. Squaring each block product lets us pair
in reverse order and compare factors expressed in terms of the block center. -/

namespace OMA.R_Erdos686_erdos_686_R1_H2_R1_H2_R2

open Finset

private def block (k n : ℕ) : ℕ := ∏ i ∈ Icc 1 k, (n + i)

private def center (k n : ℕ) : ℤ := 2 * (n : ℤ) + (k : ℤ) + 1

private def offset (k i : ℕ) : ℤ := 2 * (i : ℤ) - ((k : ℤ) - 1)

private theorem paired (k n : ℕ) :
    (2^k * (block k n : ℤ))^2 =
      ∏ i ∈ range k, (center k n ^ 2 - offset k i ^ 2) := by
  let f (i : ℕ) : ℤ := 2 * ((n : ℤ) + 1 + (i : ℤ))
  have hf : (∏ i ∈ range k, f i) = 2^k * (block k n : ℤ) := by
    simp only [f, prod_mul_distrib, prod_const, card_range, block, Nat.cast_prod, Nat.cast_add]
    congr 1
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    simp [Int.add_assoc]
  rw [← hf, pow_two]
  nth_rw 2 [← prod_range_reflect f k]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hir := mem_range.mp hi
  have hei : (((k-1-i : ℕ) : ℤ)) = (k : ℤ) - 1 - (i : ℤ) := by
    rw [Nat.cast_sub (by omega : i ≤ k-1), Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  simp only [f, hei, center, offset]
  ring

private theorem offset_bound {k i : ℕ} (hi : i ∈ range k) :
    |offset k i| ≤ (k : ℤ) - 1 := by
  have hir := mem_range.mp hi
  rw [abs_le]
  unfold offset
  constructor <;> omega

private theorem paired_pos {k i : ℕ} (hi : i ∈ range k) (n : ℕ) :
    0 < center k n ^ 2 - offset k i ^ 2 := by
  have hs : |offset k i| < center k n := by
    have := offset_bound hi
    unfold center
    omega
  have hc : 0 ≤ center k n := by unfold center; positivity
  have h := (sq_lt_sq₀ (abs_nonneg _) hc).2 hs
  rw [sq_abs] at h
  omega

private theorem scaled_pair {k n b : ℕ} :
    (∏ i ∈ range k, (b : ℤ)^2 * (center k n ^ 2 - offset k i ^ 2)) =
      ((2 : ℤ)^k * (b : ℤ)^k * (block k n : ℤ))^2 := by
  rw [prod_mul_distrib, prod_const, card_range, ← paired, mul_pow, ← pow_mul]
  rw [Nat.mul_comm 2 k, pow_mul]
  ring

/-- If the ratio of two products of k consecutive positive integers is the
kth power of u/v > 1, the doubled center of the smaller block is bounded. -/
theorem rational_power_bound (k n m u v : ℕ) (hk : 2 ≤ k) (hv : 0 < v) (hu : v < u)
    (he : v^k * block k m = u^k * block k n) :
    v * (2*m + k + 1) < u * (2*n + k + 1) ∧
      2 * u * (2*n + k + 1) ≤ u^2 * (k-1)^2 + 1 := by
  have hupos : 0 < u := hv.trans hu
  have heZ : (v : ℤ)^k * (block k m : ℤ) = (u : ℤ)^k * (block k n : ℤ) := by
    exact_mod_cast he
  let F (i : ℕ) : ℤ := (v : ℤ)^2 * (center k m ^ 2 - offset k i ^ 2)
  let G (i : ℕ) : ℤ := (u : ℤ)^2 * (center k n ^ 2 - offset k i ^ 2)
  have heq : ∏ i ∈ range k, F i = ∏ i ∈ range k, G i := by
    simp only [F,G,scaled_pair]
    rw [mul_assoc, mul_assoc, heZ]
  have hFp (i : ℕ) (hi : i ∈ range k) : 0 < F i := by
    unfold F
    exact mul_pos (by positivity) (paired_pos hi _)
  have hGp (i : ℕ) (hi : i ∈ range k) : 0 < G i := by
    unfold G
    exact mul_pos (by positivity) (paired_pos hi _)
  have hcl : (v : ℤ) * center k m < (u : ℤ) * center k n := by
    by_contra! h
    have hpos (j : ℕ) : 0 ≤ center k j := by unfold center; positivity
    have hsq := (sq_le_sq₀ (mul_nonneg (by positivity) (hpos _))
      (mul_nonneg (by positivity) (hpos _))).2 h
    have huv : (v : ℤ)^2 < (u : ℤ)^2 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).2 (by exact_mod_cast hu)
    have hpt (i : ℕ) : G i ≤ F i := by
      have hh := mul_le_mul_of_nonneg_right huv.le (sq_nonneg (offset k i))
      simp only [G,F]
      simp only [mul_pow] at hsq
      linarith only [hsq, hh]
    have hstrict : G 0 < F 0 := by
      have hno : 0 < offset k 0 ^ 2 := by
        have hh : offset k 0 ≠ 0 := by unfold offset; norm_num; omega
        exact sq_pos_of_ne_zero hh
      have hh := mul_lt_mul_of_pos_right huv hno
      simp only [G,F]
      simp only [mul_pow] at hsq
      linarith only [hsq, hh]
    have hex := prod_lt_prod hGp (fun i _ => hpt i) ⟨0, mem_range.mpr (by omega), hstrict⟩
    exact (ne_of_lt hex) heq.symm
  refine ⟨?_, ?_⟩
  · unfold center at hcl
    exact_mod_cast hcl
  by_contra! hbad
  have hbadZ : (u : ℤ)^2 * ((k : ℤ)-1)^2 + 1 < 2*(u : ℤ)*center k n := by
    have h : ((u^2 * (k-1)^2 + 1 : ℕ) : ℤ) < ((2*u*(2*n+k+1) : ℕ) : ℤ) := by
      exact_mod_cast hbad
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at h
    exact h
  have hle : (v : ℤ)*center k m ≤ (u : ℤ)*center k n - 1 := by omega
  have hnon : 0 ≤ (v : ℤ)*center k m := by unfold center; positivity
  have hsq := (sq_le_sq₀ hnon (hnon.trans hle)).2 hle
  have hlt (i : ℕ) (hi : i ∈ range k) : F i < G i := by
    have hab := offset_bound hi
    have hD : 0 ≤ (k : ℤ)-1 := by omega
    have hs := (sq_le_sq₀ (abs_nonneg _) hD).2 hab
    rw [sq_abs] at hs
    have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (u : ℤ))
    have hz : 0 ≤ (v : ℤ)^2 * offset k i ^ 2 := by positivity
    simp only [F,G]
    nlinarith only [hsq, hbadZ, hh, hz]
  have hne : (range k).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  exact (ne_of_lt (prod_lt_prod_of_nonempty hFp hlt hne)) heq


-- Credit for the reduction to this step: @JaviSoto.

private def HasRatio (k a n m : ℕ) : Prop :=
  ((a ^ 2 : ℕ) : ℚ) = (block k m : ℚ) / (block k n : ℚ)

private def ValidPowerBound : Prop :=
  ∀ k a n m b : ℕ, 2 ≤ k → 2 ≤ a → HasRatio k a n m → a^2 = b^k →
    k ≤ Nat.log 2 (a^2) ∧
      2*m+k+1 < b*(2*n+k+1) ∧ 2*b*(2*n+k+1) ≤ b^2*(k-1)^2+1

/-- An explicit cutoff whenever the square ratio is itself a kth power. -/
def H1 : Prop := ValidPowerBound

theorem power_bound : H1 := by
  intro k a n m b hk ha hr hb
  have hp : 0 < block k n := by
    unfold block
    exact prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega
  have hpos : (0 : ℚ) < (block k n : ℚ) := by exact_mod_cast hp
  have he : a^2 * block k n = block k m := by
    exact_mod_cast (eq_div_iff hpos.ne').mp hr
  have hb2 : 1 < b := by
    by_contra! h
    have hpow : b^k ≤ 1^k := Nat.pow_le_pow_left h k
    simp only [one_pow, ← hb] at hpow
    nlinarith
  have hlen : k ≤ Nat.log 2 (a^2) := (Nat.le_log_iff_pow_le (by decide) (by positivity)).mpr
    (by rw [hb]; exact Nat.pow_le_pow_left (by omega) k)
  have he' : 1^k * block k m = b^k * block k n := by
    simpa [← hb] using he.symm
  obtain ⟨hm, hn⟩ := rational_power_bound k n m b 1 hk (by decide) hb2 he'
  exact ⟨hlen, by simpa using hm, hn⟩

/-- Above the cutoff, only witnesses whose ratio is not a kth power need
to be considered. This restriction does not assume the block length is even. -/
def H2 : Prop :=
  ValidPowerBound → ∀ a : ℕ, 2 ≤ a → a ≠ 3 → (∀ s : ℕ, a ≠ 4*s+6) →
    (∀ n < a, ∀ j < a,
      ((fun z : ℤ × ℤ => (2 * (2 * (n : ℤ) + 3) * z.1 - z.2, z.1))^[j] (1, 0)).1 ≠ a) →
    ∃ k ≥ 3, ∃ n m : ℕ, n + k ≤ m ∧ HasRatio k a n m ∧
      (∀ b : ℕ, a^2 = b^k → k ≤ Nat.log 2 (a^2) ∧
        2*m+k+1 < b*(2*n+k+1) ∧ 2*b*(2*n+k+1) ≤ b^2*(k-1)^2+1)

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_R1_H2_R1.H2 := by
  intro hbound h a ha h3 h6 hPell
  obtain ⟨k,hk,n,m,hm,he,_⟩ := h hbound a ha h3 h6 hPell
  exact ⟨k,hk,n,m,hm,he⟩

theorem restricted_witness_iff :
    H2 ↔ OMA.R_Erdos686_erdos_686_R1_H2_R1.H2 := by
  refine ⟨main power_bound, ?_⟩
  intro h hbound a ha h3 h6 hPell
  obtain ⟨k,hk,n,m,hm,he⟩ := h a ha h3 h6 hPell
  exact ⟨k,hk,n,m,hm,he,fun b hb => hbound k a n m b (by omega) ha he hb⟩

end OMA.R_Erdos686_erdos_686_R1_H2_R1_H2_R2
