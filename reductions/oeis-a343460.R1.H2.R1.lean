import OMAReductions.R_oeis_a343460_R1

import Mathlib

/-! A bounded verification and a square-root criterion for signed pentagonal residuals. -/


namespace A343460

/-- A square discriminant gives a generalized pentagonal representation. -/
theorem pentagonal_of_square {r w : ℕ} (h : 24 * r + 1 = w ^ 2) :
    ∃ z : ℤ, z * (3 * z + 1) / 2 = (r : ℤ) := by
  have hInt : 24 * (r : ℤ) + 1 = (w : ℤ) ^ 2 := by exact_mod_cast h
  have hmod : (((w : ℤ) % 6) ^ 2) % 6 = 1 := by
    rw [pow_two, ← Int.mul_emod, ← pow_two, ← hInt]
    omega
  have hnonneg := Int.emod_nonneg (w : ℤ) (by decide : (6 : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos (w : ℤ) (by decide : (0 : ℤ) < 6)
  have hresidue : (w : ℤ) % 6 = 1 ∨ (w : ℤ) % 6 = 5 := by
    interval_cases hm : (w : ℤ) % 6 using hnonneg, hlt
    all_goals norm_num [hm] at hmod <;> norm_num [hm]
  obtain ⟨t, htmod, htSq⟩ : ∃ t : ℤ, t % 6 = 1 ∧ t ^ 2 = 24 * (r : ℤ) + 1 := by
    rcases hresidue with hone | hfive
    · exact ⟨(w : ℤ), hone, hInt.symm⟩
    · refine ⟨-(w : ℤ), by omega, ?_⟩
      calc
        (-(w : ℤ)) ^ 2 = (w : ℤ) ^ 2 := by ring
        _ = 24 * (r : ℤ) + 1 := hInt.symm
  let z : ℤ := (t - 1) / 6
  have hz : 6 * z + 1 = t := by
    dsimp [z]
    omega
  have hpoly : 12 * (z * (3 * z + 1)) = 24 * (r : ℤ) := by
    calc
      12 * (z * (3 * z + 1)) = (6 * z + 1) ^ 2 - 1 := by ring
      _ = t ^ 2 - 1 := by rw [hz]
      _ = 24 * (r : ℤ) := by omega
  have hnum : z * (3 * z + 1) = 2 * (r : ℤ) := by omega
  refine ⟨z, ?_⟩
  rw [hnum]
  omega

end A343460

namespace OMA.R_oeis_a343460_R1_H2_R1

/-- The original representation in the additional bounded range. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 50000 →
  ∃ x y k : ℕ, ∃ z : ℤ, 0 < k ∧
    (x : ℤ) ^ 6 + (y : ℤ) ^ 3 + z * (3 * z + 1) / 2 + 2 ^ k = (n : ℤ)

/-- On the tail, the unsigned residual must pass one integer square-root test. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n → ∃ x y k : ℕ, 0 < k ∧
  let s := x ^ 6 + y ^ 3 + 2 ^ k
  s ≤ n ∧ let q := 24 * (n - s) + 1; q.sqrt ^ 2 = q

theorem main : H1 → H2 → OMA.R_oeis_a343460_R1.H2 := by
  intro hfinite htail n hlo _
  by_cases hhi : n ≤ 50000
  · exact hfinite n hlo hhi
  obtain ⟨x, y, k, hk, hs, hsq⟩ := htail n (lt_of_not_ge hhi)
  let r := n - (x ^ 6 + y ^ 3 + 2 ^ k)
  have hroot : 24 * r + 1 = (24 * r + 1).sqrt ^ 2 := hsq.symm
  obtain ⟨z, hz⟩ := A343460.pentagonal_of_square hroot
  have hsum : x ^ 6 + y ^ 3 + 2 ^ k + r = n := Nat.add_sub_of_le hs
  have hsumZ : (x : ℤ) ^ 6 + (y : ℤ) ^ 3 + 2 ^ k + (r : ℤ) = (n : ℤ) := by
    exact_mod_cast hsum
  refine ⟨x, y, k, z, hk, ?_⟩
  rw [hz]
  simpa only [add_assoc, add_left_comm, add_comm] using hsumZ

end OMA.R_oeis_a343460_R1_H2_R1
