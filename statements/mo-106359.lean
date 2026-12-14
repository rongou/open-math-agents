import Mathlib

/-!
# Legendre symbol sums over intervals and the class number

Source: https://mathoverflow.net/questions/106359
Credit: @zarnab222-dev

This states the source's assertions for the primes p < 100 only. For primes p = 3 (mod 4), p > 3, with
h the class number of Q(i sqrt p) and Sigma(a,b) the sum of the Legendre symbol (x/p) over the integers
ap < x < bp, the source asserts: Sigma(1/2,1) = m_p h where m_p depends only on p mod 8, and that
Sigma(0,1/6), Sigma(1/6,1/3), Sigma(1/3,1/2) are all of the form m_p h, with m_p depending only on p mod 24.
Conventions: the Legendre symbol is 0 on multiples of p, 1 on nonzero squares mod p, -1 otherwise;
Sig p n1 d1 n2 d2 is Sigma(n1/d1, n2/d2); h p is the number of reduced forms a x^2 + b xy + c y^2 of
discriminant -p (|b| <= a <= c, b >= 0 when |b| = a or a = c), which is the class number of Q(i sqrt p)
for these p. All reduced forms have 1 <= a <= p and |b| <= p, so the finite search box is complete.
-/

namespace OMA.S_mo_106359

/-- The Legendre symbol (x/p). -/
def leg (p x : ℕ) : ℤ :=
  if x % p = 0 then 0 else if ∃ y ∈ Finset.range p, y ^ 2 % p = x % p then 1 else -1

/-- Sigma(n1/d1, n2/d2): the sum of (x/p) over the integers x with (n1/d1) p < x < (n2/d2) p, x < p. -/
def Sig (p n₁ d₁ n₂ d₂ : ℕ) : ℤ :=
  ∑ x ∈ (Finset.range p).filter (fun x => n₁ * p < d₁ * x ∧ d₂ * x < n₂ * p), leg p x

/-- The number of reduced binary quadratic forms (a, b, c) of discriminant b^2 - 4ac = -p. A form is
encoded by (a, B, s) with B = |b| and b = B when s = 0, b = -B when s = 1; then c = (B^2 + p) / (4a). -/
def h (p : ℕ) : ℕ :=
  ((Finset.range (p + 1) ×ˢ Finset.range (p + 1) ×ˢ Finset.range 2).filter (fun t =>
    1 ≤ t.1 ∧ 4 * t.1 ∣ t.2.1 ^ 2 + p ∧ t.2.1 ≤ t.1 ∧ t.1 ≤ (t.2.1 ^ 2 + p) / (4 * t.1) ∧
      (t.2.2 = 0 ∨ (0 < t.2.1 ∧ t.2.1 ≠ t.1 ∧ t.1 ≠ (t.2.1 ^ 2 + p) / (4 * t.1))))).card

theorem main : ∃ m₀ m₁ m₂ m₃ : ℕ → ℤ, ∀ p : ℕ, p.Prime → p % 4 = 3 → p ≠ 3 → p < 100 →
    Sig p 1 2 1 1 = m₀ (p % 8) * h p ∧ Sig p 0 1 1 6 = m₁ (p % 24) * h p ∧
      Sig p 1 6 1 3 = m₂ (p % 24) * h p ∧ Sig p 1 3 1 2 = m₃ (p % 24) * h p := by
  sorry

end OMA.S_mo_106359
