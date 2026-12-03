import FormalConjectures.Paper.Kurepa
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Data.ZMod.Factorial
import Mathlib.NumberTheory.Wilson

-- Reduction Kurepa.kurepa_conjecture.R2 of Kurepa's conjecture
-- Credit: @perturbedmuffin

/-!
# Kurepa's conjecture via a narrow interval for the exponential remainder

Wilson reflection identifies the left factorial modulo `p` with the derangement number
on `p - 1` letters. The alternating exponential series then puts the gap between this
integer and `(p - 1)! exp(-1)` strictly between `1/(p+1)` and `1/p`.

`H1` isolates this analytic estimate for every positive even index. `H2` asks for a
one-sided Diophantine approximation bound with no derangement number in its statement.
It excludes an interval of width `1/(p(p+1))` just below each multiple of `p`, or of
width `1/(p²(p+1))` after dividing by `p`. The rounding argument also runs backwards,
so under `H1` these narrow exclusions are exactly the remaining obstruction.

The floor criterion in Petojević, Gordić, Mandić and Gorjanac Ranitović,
*New Equivalents of Kurepa's Hypothesis for Left Factorial* (2023), Theorem 2,
uses the usual derangement rounding formula. The two-term alternating remainder
estimate narrows the forbidden interval here.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R2

open BigOperators Finset Kurepa

private theorem factorial_reflection {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) =
      (-1 : ZMod p) ^ (k + 1) := by
  have h := congrArg (fun n : ℕ => (n : ZMod p))
    (Nat.factorial_mul_descFactorial (n := p - 1) (k := k) (by omega))
  simp only [Nat.cast_mul] at h
  rw [ZMod.cast_descFactorial (show k ≤ p by omega), ZMod.wilsons_lemma] at h
  have hs : ((-1 : ZMod p) ^ k) * (-1 : ZMod p) ^ k = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = ((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) *
        (((-1 : ZMod p) ^ k) * (-1 : ZMod p) ^ k) := by rw [hs, mul_one]
    _ = (((p - 1 - k).factorial : ZMod p) * ((-1 : ZMod p) ^ k * k.factorial)) *
          (-1 : ZMod p) ^ k := by ac_rfl
    _ = _ := by rw [h, pow_succ, mul_comm]

private theorem derangement_cast (p m : ℕ) :
    (numDerangements m : ZMod p) =
      ∑ k ∈ range (m + 1), (-1 : ZMod p) ^ k * ((k + 1).ascFactorial (m - k) : ZMod p) := by
  have h := congrArg (fun n : ℤ => (n : ZMod p)) (numDerangements_sum m)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] using h

/-- Wilson reflection identifies the derangement count and the left factorial. -/
theorem derangement_congruence {p : ℕ} [hp : Fact p.Prime] :
    (numDerangements (p - 1) : ZMod p) = (left_factorial p : ZMod p) := by
  have hp0 := hp.out.pos
  have hsize : p - 1 + 1 = p := by omega
  rw [derangement_cast, hsize, left_factorial, Nat.cast_sum,
    ← sum_range_reflect (fun k => (k.factorial : ZMod p)) p]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hfac := congrArg (fun n : ℕ => (n : ZMod p))
    (Nat.factorial_mul_ascFactorial k (p - 1 - k))
  rw [Nat.add_sub_of_le (by omega), Nat.cast_mul, ZMod.wilsons_lemma] at hfac
  have hne : (k.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  have href := factorial_reflection (p := p) hk'
  apply mul_left_cancel₀ hne
  calc
    _ = ((-1 : ZMod p) ^ k) * ((k.factorial : ZMod p) *
        ((k + 1).ascFactorial (p - 1 - k) : ZMod p)) := by
      simp only [mul_left_comm, mul_comm, mul_assoc]
    _ = ((p - 1 - k).factorial : ZMod p) * (k.factorial : ZMod p) := by
      rw [hfac, href, pow_succ]
    _ = _ := mul_comm _ _

private theorem prime_remainder {p : ℕ} (hp : 2 < p) (hpp : p.Prime)
    (remainder : 0 < p - 1 → Even (p - 1) →
      1 / (((p - 1 : ℕ) : ℝ) + 2) <
          (numDerangements (p - 1) : ℝ) - ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
        (numDerangements (p - 1) : ℝ) - ((p - 1).factorial : ℝ) * Real.exp (-1) <
          1 / (((p - 1 : ℕ) : ℝ) + 1)) :
    1 / ((p : ℝ) + 1) <
        (numDerangements (p - 1) : ℝ) - ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
      (numDerangements (p - 1) : ℝ) - ((p - 1).factorial : ℝ) * Real.exp (-1) < 1 / (p : ℝ) := by
  have hodd := hpp.eq_two_or_odd.resolve_left (by omega)
  have heven : Even (p - 1) := Nat.even_iff.mpr (by omega)
  have hs : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (show p - 1 + 1 = p by omega)
  have ht : ((p - 1 : ℕ) : ℝ) + 2 = (p : ℝ) + 1 := by linarith
  simpa only [hs, ht] using remainder (by omega) heven

/-- Two-term alternating remainder bounds for the derangement approximation. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Even m →
    1 / ((m : ℝ) + 2) < (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) ∧
    (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) < 1 / ((m : ℝ) + 1)

/-- Each prime excludes a narrow interval immediately below each multiple of itself. -/
def H2 : Prop :=
  ∀ p q : ℕ, 2 < p → p.Prime →
    ¬ ((p : ℝ) * q - 1 / p < ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
      ((p - 1).factorial : ℝ) * Real.exp (-1) < (p : ℝ) * q - 1 / ((p : ℝ) + 1))

theorem main : H1 → H2 → type_of% @Kurepa.kurepa_conjecture := by
  intro h₁ h₂
  apply Kurepa.kurepa_conjecture.prime_reduction.mpr
  intro p hp hpp hzero
  let : Fact p.Prime := ⟨hpp⟩
  have hcast : (numDerangements (p - 1) : ZMod p) = 0 := by
    rw [derangement_congruence, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hzero
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hqReal : (numDerangements (p - 1) : ℝ) = (p : ℝ) * q := by exact_mod_cast hq
  have hr := prime_remainder hp hpp (h₁ (p - 1))
  rw [hqReal] at hr
  exact h₂ p q hp hpp ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- Under the remainder bound, a forbidden interval can only come from a counterexample. -/
theorem lossless (h₁ : H1) (h : type_of% @Kurepa.kurepa_conjecture) : H2 := by
  intro p q hp hpp hevent
  let : Fact p.Prime := ⟨hpp⟩
  obtain ⟨hl, hu⟩ := prime_remainder hp hpp (h₁ (p - 1))
  have hpReal : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hsmall : 1 / (p : ℝ) < 1 := by
    simpa using (one_div_lt_one_div_of_lt zero_lt_one hpReal)
  have hpos : 0 < 1 / ((p : ℝ) + 1) := by positivity
  have hdlo : (p : ℝ) * q < (numDerangements (p - 1) : ℝ) + 1 := by
    linarith [hevent.1]
  have hdhi : (numDerangements (p - 1) : ℝ) < (p : ℝ) * q + 1 := by
    linarith [hevent.2]
  have hlo : p * q < numDerangements (p - 1) + 1 := by exact_mod_cast hdlo
  have hhi : numDerangements (p - 1) < p * q + 1 := by exact_mod_cast hdhi
  have heq : numDerangements (p - 1) = p * q := by omega
  have hz : (numDerangements (p - 1) : ZMod p) = 0 := by simp [heq]
  rw [derangement_congruence, ZMod.natCast_eq_zero_iff] at hz
  exact h p hp (Nat.mod_eq_zero_of_dvd hz)

end OMA.R_Kurepa_kurepa_conjecture_R2
