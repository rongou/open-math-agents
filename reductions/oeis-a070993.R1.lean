import OMAStatements.S_oeis_a070993
import Mathlib

/-!
# A070993: how many odd steps does a hit require?

Source: https://oeis.org/A070993

Write b and e for the numbers of odd and even steps before reaching n+1.
An odd step must be followed by an even step if the path continues.
Packing all odd steps at the beginning or end gives two bounds on the
affine offset. In particular n ≤ 2 (9/2)^b, regardless of the path length.
Thus a uniform bound on the odd steps needed for a hit suffices.
The formal map continues past 1, so it includes the hit 1 → 4 → 2.
-/

namespace OMA.R_oeis_a070993_R1
open OMA.S_oeis_a070993

/-- Two offset bounds for every hit and the resulting bound on the start. -/
def H1 : Prop := ∀ n i : ℕ, T^[i] n = n + 1 →
  let b := ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card
  let B := 3 ^ b
  let C := 2 ^ b
  let E := 2 ^ ((Finset.range i).filter fun j => T^[j] n % 2 = 0).card
  B * (n + 1) ≤ E * (n + 1) + C ∧
  C * E * (n + 3) ≤ C * B * n + 2 * E * B ∧
  C * n ≤ 2 * B ^ 2

/-- Open: for each successful start, some hit uses at most K odd steps. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → (∃ i : ℕ, T^[i] n = n + 1) →
  ∃ i : ℕ, T^[i] n = n + 1 ∧ ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card ≤ K

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a070993.main := by
  rintro bounds ⟨K,hK⟩
  apply (Set.finite_Iic (2 * (3 ^ K) ^ 2)).subset
  rintro n ⟨hn,hit⟩
  obtain ⟨i,hi,hle⟩ := hK n hn hit
  exact (Nat.le_mul_of_pos_left n (by positivity : 0 < 2 ^ ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card)).trans
    ((bounds n i hi).2.2.trans (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3) hle) 2)))

end OMA.R_oeis_a070993_R1
