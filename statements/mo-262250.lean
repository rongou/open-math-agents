import Mathlib

/-!
# On discrepancy of integer sequences related to Erdos-Turan-Koksma

Source: https://mathoverflow.net/questions/262250
Credit: @jaredwilder

READING CHOICES:
- The sequence has an arbitrary finite positive length k and natural-number entries.
- The scale n is a positive natural number; the real exponent eta satisfies 0 < eta < 1.
- The notation a_i approximately n means n <= a_i <= 2*n. This is a fixed-factor
  interpretation of the source's otherwise unquantified approximate sign.
- The notation p approximately n^(ell'+eta) means the prime p lies between
  n^(ell'+eta) and 2*n^(ell'+eta), with real exponentiation.
- The relation hypothesis applies to NONZERO integer vectors. The literal
  wording includes the zero vector and is inconsistent without this exception.
- ell' is a natural number at least one; the original's interval is strict.
- The modular residues are least nonnegative natural residues, so membership in
  [0,n^ell'] means only the upper-bound inequality.
- The original question is read as universal over admissible n,k,a,eta,ell',p.
-/

namespace OMA.S_mo_262250

/-- A uniform version of the asker's simultaneous modular approximation question. -/
theorem main :
    ∀ (k n : ℕ) (a : Fin k → ℕ) (η : ℝ) (ell : ℕ) (p : ℕ),
      0 < η → η < 1 → 0 < k → 0 < n → 1 ≤ ell →
      (∀ i, n ≤ a i ∧ a i ≤ 2 * n) →
      (∀ d : Fin k → ℤ,
        (∑ i, (a i : ℤ) * d i) = 0 →
        (∀ i, ((|d i| : ℤ) : ℝ) ≤ (n : ℝ) ^ η) →
        (∀ i, d i = 0)) →
      Nat.Prime p →
      (n : ℝ) ^ ((ell : ℝ) + η) ≤ (p : ℝ) →
      (p : ℝ) ≤ 2 * (n : ℝ) ^ ((ell : ℝ) + η) →
      ∃ m : ℕ,
        (n : ℝ) ^ (η + (ell : ℝ) - 1) < (m : ℝ) ∧
        (m : ℝ) < (p : ℝ) - (n : ℝ) ^ (η + (ell : ℝ) - 1) ∧
        ∀ i, m * a i % p ≤ n ^ ell := by
  sorry

end OMA.S_mo_262250
