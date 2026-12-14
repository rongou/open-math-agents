import OMAReductions.R_oeis_a261878_R1_H1_R1

-- Reduction oeis-a261878.R1.H1.R1.H1.R1 of step oeis-a261878.R1.H1.R1.H1
-- Credit: @zepedroc

/-!
# Equal fractional parts of disjoint harmonic blocks

Equal fractional parts give an integer shift between the two block sums.
The preceding reduction bounds the endpoint and length of the later block.
The endpoint bound puts its sum below one, so the positive earlier sum is
either equal to it or exceeds it by a positive integer.

The zero shift is Theorem 2 of P. Erdős and I. Niven, *Some properties of partial
sums of the harmonic series*, Bull. Amer. Math. Soc. 52 (1946), 248–251
(https://www.renyi.hu/~p_erdos/1946-10.pdf). Their closing question concerns
congruence modulo one. `H2` isolates the remaining positive shifts for these
disjoint blocks, with the bounds furnished by the parent reduction.
-/

namespace OMA.R_oeis_a261878_R1_H1_R1_H1_R1

open scoped BigOperators
open OMA.S_oeis_a261878 (H)

/-- Erdős–Niven: two distinct nonempty harmonic blocks of positive indices have different sums. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → a ≤ b → 1 ≤ c → c ≤ d → (a, b) ≠ (c, d) → H a b ≠ H c d

/-- For the bounded disjoint blocks, the earlier sum cannot exceed the later by a positive integer. -/
def H2 : Prop :=
  ∀ a b c d m : ℕ, 2 ≤ a → a ≤ b → 7 < b → b < c → c ≤ d → 1 ≤ m →
    d < 2 * c - 2 → (∀ e : ℕ, b < 2 ^ e → d + 1 - c < 2 ^ e) → H a b ≠ H c d + m

-- Adapted from reductions/oeis-a261878.R1.H1.R1.lean.
private lemma H_pos {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : 0 < H a b := by
  refine Finset.sum_pos (fun i hi => ?_) (Finset.nonempty_Icc.mpr hab)
  have : 0 < i := ha.trans_le (Finset.mem_Icc.mp hi).1
  positivity

private lemma H_le_length_div_start {a b : ℕ} (ha : 0 < a) :
    H a b ≤ ((b + 1 - a : ℕ) : ℚ) / a := by
  calc
    H a b ≤ ∑ _i ∈ Finset.Icc a b, (1 : ℚ) / a := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      exact one_div_le_one_div_of_le (by exact_mod_cast ha)
        (by exact_mod_cast (Finset.mem_Icc.mp hi).1)
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]

private lemma int_shift_of_fract_eq {x y : ℚ} (h : Int.fract x = Int.fract y) :
    ∃ z : ℤ, x = y + z := by
  use ⌊x⌋ - ⌊y⌋
  simp only [Int.fract] at h
  push_cast
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a261878_R1_H1_R1.H1 := by
  intro hequal hshifted a b c d ha hab hb hbc hcd hfr
  have bounds (e : ℕ) (he : b < 2 ^ e) :=
    OMA.R_oeis_a261878_R1_H1_R1.disjoint_bounds ha hab hbc hcd he (Or.inl hfr)
  have hend := (bounds b (Nat.lt_two_pow_self)).1
  have hright : H c d < 1 := by
    refine (H_le_length_div_start (by omega)).trans_lt ((div_lt_one ?_).2 ?_)
    · exact_mod_cast (show 0 < c by omega)
    · exact_mod_cast (show d + 1 - c < c by omega)
  obtain ⟨z, hz⟩ := int_shift_of_fract_eq hfr
  have hz_nonneg : 0 ≤ z := by
    by_contra! hneg
    have hle : (z : ℚ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith [H_pos (by omega : 0 < a) hab]
  rcases eq_or_lt_of_le hz_nonneg with hzero | hpos
  · have hne : (a, b) ≠ (c, d) := by simp only [ne_eq, Prod.mk.injEq]; omega
    exact hequal a b c d (by omega) hab (by omega) hcd hne (by simpa [← hzero] using hz)
  · have hm : 1 ≤ z.toNat := by omega
    have hcast : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hz_nonneg
    exact hshifted a b c d z.toNat ha hab hb hbc hcd hm hend (fun e he => (bounds e he).2)
      (by simpa only [hcast] using hz)

end OMA.R_oeis_a261878_R1_H1_R1_H1_R1
