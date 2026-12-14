import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic

/-! # Unipotent exponentiation via truncated logarithm and exponential
Source: https://mathoverflow.net/questions/296493
Credit: @yhay81

From MO 296493 on `Hom_grp(𝔾_a, G)` and unipotent elements in characteristic
zero: let `A` be an associative unital `ℚ`-algebra and `u : A` be unipotent of
index `N ≥ 1`, meaning `(u - 1) ^ N = 0`. Define the truncated logarithm
`L = ∑ m ∈ Finset.Ico 1 N, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • (u - 1) ^ m`
and the polynomial one-parameter subgroup
`φ(t) = ∑ k ∈ Finset.range N, (t ^ k / (Nat.factorial k : ℚ)) • L ^ k`.
Then:
1. `L ^ N = 0`;
2. `φ 0 = 1` and `φ (s + t) = φ s * φ t` for all `s, t : ℚ` (so `φ` is a
   polynomial group homomorphism `(ℚ, +) → Aˣ`);
3. `φ 1 = u`.
-/
namespace OMA.S_mo_296493

/-- Truncated nilpotent logarithm `log(1 + (u - 1))` of order `< N`. -/
def unipotentLog {A : Type} [Ring A] [Algebra ℚ A] (N : ℕ) (u : A) : A :=
  ∑ m ∈ Finset.Ico 1 N, (((-1 : ℚ) ^ (m - 1)) / (m : ℚ)) • (u - 1) ^ m

/-- Truncated exponential `exp(t • L)` of order `< N`. -/
def unipotentExp {A : Type} [Ring A] [Algebra ℚ A] (N : ℕ) (L : A) (t : ℚ) : A :=
  ∑ k ∈ Finset.range N, ((t ^ k) / (Nat.factorial k : ℚ)) • L ^ k

theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℚ A] (N : ℕ) (u : A),
      1 ≤ N → (u - 1) ^ N = 0 →
      let L := unipotentLog N u
      let φ := unipotentExp N L
      L ^ N = 0 ∧
      φ 0 = 1 ∧
      (∀ s t : ℚ, φ (s + t) = φ s * φ t) ∧
      φ 1 = u := by
  sorry

end OMA.S_mo_296493
