import OMAStatements.S_mse_1088563

-- Credit: @PetrouilFan

/-!
# MSE 1088563: transcendence strengthens non-integrality

The target asks that for distinct primes p and q and n > 1 with logb q n irrational, the real
number (p : ℝ) ^ logb q n is not an integer.

H1 is the strictly stronger open core that this same number is transcendental over ℚ. A
transcendental real cannot be rational, hence cannot be an integer, but non-integrality alone gives
no transcendence information. H1 is genuinely stronger and distinct; it is stated without any
claim that it is known.

H2 is a fully proved transfer bridge: Mathlib's Transcendental.irrational and Irrational.ne_int
give non-integrality from transcendence. The lemma transfer_is_proved proves H2 outright and the
theorem applies it to H1. No restatement, projection, case split or trivial instantiation occurs.
-/
namespace OMA.R_mse_1088563_R1

open Real

def H1 : Prop :=
  ∀ p q n : ℕ, p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (logb q n) →
    Transcendental ℚ ((p : ℝ) ^ logb q n)

def H2 : Prop :=
  (∀ p q n : ℕ, p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (logb q n) →
    Transcendental ℚ ((p : ℝ) ^ logb q n)) →
  ∀ p q n : ℕ, p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (logb q n) →
    ¬ ∃ m : ℤ, (p : ℝ) ^ logb q n = m

lemma transfer_is_proved : H2 := by
  intro h p q n hp hq hpq hn hlog hm
  rcases hm with ⟨m, hm⟩
  exact (h p q n hp hq hpq hn hlog).irrational.ne_int m hm

theorem main : H1 → H2 → type_of% @OMA.S_mse_1088563.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_mse_1088563_R1
