import OMAStatements.S_mo_414791
import Mathlib

/-! Discharge the fields containing a square root of -1 and strip factors of 16
from the integer problem. The finite witnesses cover all inputs up to 150. -/
-- Source: statements/mo-414791.lean
namespace OMA.R_mo_414791_R1

private def Represents {K : Type} [Field K] (a : K) : Prop :=
  ∃ w x y z : K, a = w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2

private def IntegralRep (n : ℕ) : Prop :=
  ∃ w x y z : ℕ, 81 * n = 81 * w ^ 4 + x ^ 4 + y ^ 2 + z ^ 2

/-- The number-field case away from sums of two squares and fields containing i. -/
private def FieldCases : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], (∀ i : K, i ^ 2 ≠ -1) →
    ∀ a : K, (∀ σ : K →+* ℝ, 0 ≤ σ a) →
    (¬ ∃ y z : K, a = y ^ 2 + z ^ 2) → Represents a

/-- Only inputs above the table and not divisible by 16 remain. -/
private def LargeCases : Prop := ∀ n : ℕ, 150 < n → ¬ 16 ∣ n → IntegralRep n

private lemma overField (h : FieldCases) (K : Type) [Field K] [NumberField K]
    (a : K) (ha : ∀ σ : K →+* ℝ, 0 ≤ σ a) : Represents a := by
  by_cases hs : ∃ y z : K, a = y ^ 2 + z ^ 2
  · obtain ⟨y, z, hyz⟩ := hs
    exact ⟨0, 0, y, z, by simpa using hyz⟩
  by_cases hi : ∃ i : K, i ^ 2 = -1
  · obtain ⟨i, hi⟩ := hi
    refine ⟨0, 0, (a + 1) / 2, i * ((a - 1) / 2), ?_⟩
    rw [mul_pow i, hi]
    ring
  exact h K (fun i hsq => hi ⟨i, hsq⟩) a ha hs

private lemma scale (m : ℕ) (hm : IntegralRep m) : IntegralRep (16 * m) := by
  obtain ⟨w, x, y, z, h⟩ := hm
  refine ⟨2 * w, 2 * x, 4 * y, 4 * z, ?_⟩
  rw [show 81 * (16 * m) = 16 * (81 * m) by ring, h]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/88529
-- Credit: @SulkBash for the table of witnesses, converted to integer equations.
private lemma small (n : ℕ) (hn : n ≤ 150) : IntegralRep n := by
  unfold IntegralRep
  interval_cases n
  · exact ⟨0, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 0, 0, 9, by norm_num⟩
  · exact ⟨0, 0, 9, 9, by norm_num⟩
  · exact ⟨0, 1, 11, 11, by norm_num⟩
  · exact ⟨0, 0, 0, 18, by norm_num⟩
  · exact ⟨0, 0, 9, 18, by norm_num⟩
  · exact ⟨0, 1, 1, 22, by norm_num⟩
  · exact ⟨1, 1, 1, 22, by norm_num⟩
  · exact ⟨0, 0, 18, 18, by norm_num⟩
  · exact ⟨0, 0, 0, 27, by norm_num⟩
  · exact ⟨0, 0, 9, 27, by norm_num⟩
  · exact ⟨0, 1, 7, 29, by norm_num⟩
  · exact ⟨1, 1, 7, 29, by norm_num⟩
  · exact ⟨0, 0, 18, 27, by norm_num⟩
  · exact ⟨0, 3, 18, 27, by norm_num⟩
  · exact ⟨1, 3, 18, 27, by norm_num⟩
  · exact ⟨0, 0, 0, 36, by norm_num⟩
  · exact ⟨0, 0, 9, 36, by norm_num⟩
  · exact ⟨0, 0, 27, 27, by norm_num⟩
  · exact ⟨0, 1, 13, 37, by norm_num⟩
  · exact ⟨0, 0, 18, 36, by norm_num⟩
  · exact ⟨0, 1, 10, 40, by norm_num⟩
  · exact ⟨0, 1, 10, 41, by norm_num⟩
  · exact ⟨1, 1, 10, 41, by norm_num⟩
  · exact ⟨0, 2, 22, 38, by norm_num⟩
  · exact ⟨0, 0, 0, 45, by norm_num⟩
  · exact ⟨0, 0, 9, 45, by norm_num⟩
  · exact ⟨0, 1, 31, 35, by norm_num⟩
  · exact ⟨1, 1, 31, 35, by norm_num⟩
  · exact ⟨0, 0, 18, 45, by norm_num⟩
  · exact ⟨0, 3, 18, 45, by norm_num⟩
  · exact ⟨1, 3, 18, 45, by norm_num⟩
  · exact ⟨0, 0, 36, 36, by norm_num⟩
  · exact ⟨0, 2, 16, 49, by norm_num⟩
  · exact ⟨0, 0, 27, 45, by norm_num⟩
  · exact ⟨0, 1, 5, 53, by norm_num⟩
  · exact ⟨0, 0, 0, 54, by norm_num⟩
  · exact ⟨0, 0, 9, 54, by norm_num⟩
  · exact ⟨0, 1, 26, 49, by norm_num⟩
  · exact ⟨1, 1, 26, 49, by norm_num⟩
  · exact ⟨0, 0, 18, 54, by norm_num⟩
  · exact ⟨0, 0, 36, 45, by norm_num⟩
  · exact ⟨0, 2, 19, 55, by norm_num⟩
  · exact ⟨0, 1, 1, 59, by norm_num⟩
  · exact ⟨1, 1, 1, 59, by norm_num⟩
  · exact ⟨0, 0, 27, 54, by norm_num⟩
  · exact ⟨0, 1, 2, 61, by norm_num⟩
  · exact ⟨1, 1, 2, 61, by norm_num⟩
  · exact ⟨0, 2, 44, 44, by norm_num⟩
  · exact ⟨0, 0, 0, 63, by norm_num⟩
  · exact ⟨0, 0, 9, 63, by norm_num⟩
  · exact ⟨0, 3, 9, 63, by norm_num⟩
  · exact ⟨0, 0, 36, 54, by norm_num⟩
  · exact ⟨0, 0, 18, 63, by norm_num⟩
  · exact ⟨0, 1, 23, 62, by norm_num⟩
  · exact ⟨1, 1, 23, 62, by norm_num⟩
  · exact ⟨0, 2, 26, 62, by norm_num⟩
  · exact ⟨0, 1, 46, 50, by norm_num⟩
  · exact ⟨0, 0, 27, 63, by norm_num⟩
  · exact ⟨0, 1, 17, 67, by norm_num⟩
  · exact ⟨1, 1, 17, 67, by norm_num⟩
  · exact ⟨0, 0, 45, 54, by norm_num⟩
  · exact ⟨0, 1, 11, 70, by norm_num⟩
  · exact ⟨1, 1, 11, 70, by norm_num⟩
  · exact ⟨0, 0, 0, 72, by norm_num⟩
  · exact ⟨0, 0, 9, 72, by norm_num⟩
  · exact ⟨0, 1, 4, 73, by norm_num⟩
  · exact ⟨0, 1, 49, 55, by norm_num⟩
  · exact ⟨0, 0, 18, 72, by norm_num⟩
  · exact ⟨0, 2, 47, 58, by norm_num⟩
  · exact ⟨0, 1, 38, 65, by norm_num⟩
  · exact ⟨1, 1, 38, 65, by norm_num⟩
  · exact ⟨0, 0, 54, 54, by norm_num⟩
  · exact ⟨0, 0, 27, 72, by norm_num⟩
  · exact ⟨0, 0, 45, 63, by norm_num⟩
  · exact ⟨0, 1, 43, 65, by norm_num⟩
  · exact ⟨1, 1, 43, 65, by norm_num⟩
  · exact ⟨0, 2, 50, 61, by norm_num⟩
  · exact ⟨0, 1, 29, 74, by norm_num⟩
  · exact ⟨1, 1, 29, 74, by norm_num⟩
  · exact ⟨0, 0, 36, 72, by norm_num⟩
  · exact ⟨0, 0, 0, 81, by norm_num⟩
  · exact ⟨0, 0, 9, 81, by norm_num⟩
  · exact ⟨0, 1, 41, 71, by norm_num⟩
  · exact ⟨0, 2, 8, 82, by norm_num⟩
  · exact ⟨0, 0, 18, 81, by norm_num⟩
  · exact ⟨0, 3, 18, 81, by norm_num⟩
  · exact ⟨1, 3, 18, 81, by norm_num⟩
  · exact ⟨0, 6, 54, 54, by norm_num⟩
  · exact ⟨0, 0, 45, 72, by norm_num⟩
  · exact ⟨0, 0, 27, 81, by norm_num⟩
  · exact ⟨0, 3, 27, 81, by norm_num⟩
  · exact ⟨1, 3, 27, 81, by norm_num⟩
  · exact ⟨0, 2, 11, 86, by norm_num⟩
  · exact ⟨0, 5, 10, 83, by norm_num⟩
  · exact ⟨1, 5, 10, 83, by norm_num⟩
  · exact ⟨0, 2, 4, 88, by norm_num⟩
  · exact ⟨0, 0, 36, 81, by norm_num⟩
  · exact ⟨0, 0, 63, 63, by norm_num⟩
  · exact ⟨0, 3, 63, 63, by norm_num⟩
  · exact ⟨0, 0, 0, 90, by norm_num⟩
  · exact ⟨0, 0, 9, 90, by norm_num⟩
  · exact ⟨0, 3, 9, 90, by norm_num⟩
  · exact ⟨1, 3, 9, 90, by norm_num⟩
  · exact ⟨0, 0, 18, 90, by norm_num⟩
  · exact ⟨0, 2, 5, 92, by norm_num⟩
  · exact ⟨0, 0, 45, 81, by norm_num⟩
  · exact ⟨0, 3, 45, 81, by norm_num⟩
  · exact ⟨1, 3, 45, 81, by norm_num⟩
  · exact ⟨0, 0, 27, 90, by norm_num⟩
  · exact ⟨0, 3, 27, 90, by norm_num⟩
  · exact ⟨1, 3, 27, 90, by norm_num⟩
  · exact ⟨2, 2, 4, 88, by norm_num⟩
  · exact ⟨0, 0, 63, 72, by norm_num⟩
  · exact ⟨0, 3, 63, 72, by norm_num⟩
  · exact ⟨0, 1, 17, 95, by norm_num⟩
  · exact ⟨0, 0, 36, 90, by norm_num⟩
  · exact ⟨0, 0, 54, 81, by norm_num⟩
  · exact ⟨0, 3, 54, 81, by norm_num⟩
  · exact ⟨1, 3, 54, 81, by norm_num⟩
  · exact ⟨0, 2, 10, 98, by norm_num⟩
  · exact ⟨0, 0, 0, 99, by norm_num⟩
  · exact ⟨0, 0, 9, 99, by norm_num⟩
  · exact ⟨0, 1, 41, 91, by norm_num⟩
  · exact ⟨1, 1, 41, 91, by norm_num⟩
  · exact ⟨0, 0, 18, 99, by norm_num⟩
  · exact ⟨0, 1, 2, 101, by norm_num⟩
  · exact ⟨1, 1, 2, 101, by norm_num⟩
  · exact ⟨0, 0, 72, 72, by norm_num⟩
  · exact ⟨0, 1, 52, 88, by norm_num⟩
  · exact ⟨0, 0, 27, 99, by norm_num⟩
  · exact ⟨0, 1, 1, 103, by norm_num⟩
  · exact ⟨0, 2, 26, 100, by norm_num⟩
  · exact ⟨0, 1, 44, 94, by norm_num⟩
  · exact ⟨0, 1, 38, 97, by norm_num⟩
  · exact ⟨1, 1, 38, 97, by norm_num⟩
  · exact ⟨0, 0, 54, 90, by norm_num⟩
  · exact ⟨0, 0, 36, 99, by norm_num⟩
  · exact ⟨0, 1, 19, 104, by norm_num⟩
  · exact ⟨0, 1, 43, 97, by norm_num⟩
  · exact ⟨1, 1, 43, 97, by norm_num⟩
  · exact ⟨0, 2, 13, 106, by norm_num⟩
  · exact ⟨0, 5, 26, 101, by norm_num⟩
  · exact ⟨1, 5, 26, 101, by norm_num⟩
  · exact ⟨0, 0, 0, 108, by norm_num⟩
  · exact ⟨0, 0, 9, 108, by norm_num⟩
  · exact ⟨0, 0, 45, 99, by norm_num⟩
  · exact ⟨0, 1, 5, 109, by norm_num⟩
  · exact ⟨0, 0, 18, 108, by norm_num⟩
  · exact ⟨0, 0, 63, 90, by norm_num⟩
  · exact ⟨0, 1, 7, 110, by norm_num⟩

private lemma allNat (h : LargeCases) (n : ℕ) : IntegralRep n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 150
    · exact small n hn
    by_cases hd : 16 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      exact scale m (ih m (by omega))
    exact h n (by omega) hd

def H1 : Prop := FieldCases

def H2 : Prop := LargeCases

theorem main : H1 → H2 → type_of% @OMA.S_mo_414791.main := by
  intro h₁ h₂
  exact ⟨overField h₁, allNat h₂⟩

end OMA.R_mo_414791_R1
