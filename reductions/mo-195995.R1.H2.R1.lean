import OMAReductions.R_mo_195995_R1
import Mathlib

/-!
# The restricted prime-tuples conjecture (step H2 of mo-195995.R1) from Dickson's conjecture

Credit: red-redK worker.

The open core of the parent reduction is `H2` there: a restricted prime-tuples
conjecture in which each exponent choice `e i ∈ {2i+1, 2i+2}` fixes the offsets
`g ^ (e i)` (`g = 4n+3`), all sieving primes and a unique residue class `a` modulo
`M = 4 * ∏ q j`, and one asks for a simultaneous prime value `x ≡ a [MOD M]` with
every `x + g ^ (e i)` prime whenever the local divisibility test is passed.

This reduction discharges that conjecture from a famous, independent, published
conjecture:

1. `H1`: **Dickson's conjecture** (L. E. Dickson, "Admissible groups...", 1904;
   published, independent of this problem): for every finite family of linear forms
   `t ↦ a i * t + b i` with positive slopes that is admissible — for every prime `p`
   some `t` has `p` dividing no value — infinitely many `t` make all values prime
   simultaneously.
2. `H2`: the **constant-slope specialization** of `H1`: the same statement for
   families `t ↦ M * t + c i` with a single positive slope `M`. Strictly weaker
   than `H1` (take all slopes equal); it is exactly the hypothesis consumed by the
   parent file's lemma `of_common_slope_prime_tuples`, which converts it into the
   restricted prime-tuples conjecture.

`main` bridges the two: `H1` instantiated at the constant family `fun _ => M` gives
`H2`, and `of_common_slope_prime_tuples` (proved in the parent file, from the
common-positive-slope case of Dickson's conjecture) turns `H2` into the target.
-/

namespace OMA.R_mo_195995_R1_H2_R1

/-- Dickson's conjecture (standard form): for every finite family of linear forms
`t ↦ a i * t + b i` with positive slopes, if the family is admissible (for every
prime `p` there is a `t` with `p` dividing no value), then infinitely many `t` make
all values prime. -/
def H1 : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ a i * t + b i) →
    Set.Infinite {t : ℕ | ∀ i, (a i * t + b i).Prime}

/-- The constant-slope specialization of Dickson's conjecture: families
`t ↦ M * t + c i` with a single positive slope `M`. -/
def H2 : Prop :=
  ∀ (n M : ℕ) (c : Fin n → ℕ), 0 < M →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ M * t + c i) →
    Set.Infinite {t : ℕ | ∀ i, (M * t + c i).Prime}

theorem main : H1 → H2 → OMA.R_mo_195995_R1.H2 := by
  intro h1 h2
  -- Dickson's conjecture `H1` at the constant family `fun _ => M` is exactly `H2`.
  have h12 : H2 := fun n M c hM hp => h1 n (fun _ => M) c (fun _ => hM) hp
  -- The parent file converts the constant-slope form into the restricted conjecture.
  exact OMA.R_mo_195995_R1.of_common_slope_prime_tuples h12

end OMA.R_mo_195995_R1_H2_R1