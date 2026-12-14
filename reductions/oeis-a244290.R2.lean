import OMAStatements.S_oeis_a244290

-- Reduction oeis-a244290.R2 of A244290: Smallest prime a(n) = x^2 + y^2 such that c^2 + d^2 = A002313(n) and c*x + d*y = 1, where c,d,x,y are integers.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: c*x + d*y = 1 forces p*q = (c^2+d^2)(x^2+y^2) = 1 + (c*y - d*x)^2. Conversely, if p = a^2+b^2
-- (Fermat) and p divides s^2+1, then p divides (b*s-a)(b*s+a), and for the right sign of a one
-- gets x, y with x^2+y^2 = (s^2+1)/p and a*x + b*y = 1 (H1, purely algebraic).
-- So the problem is the prime-value statement H2: every prime p = 1 (mod 4) admits s with
-- s^2 + 1 = p*q, q prime, q < p^2 (equivalently s^2 < p^3 - 1), a Landau-type question about
-- primes (s^2+1)/p along the two residue classes s = +-sqrt(-1) (mod p).
-- main also handles A002313 (Nat.nth): P n is a prime = 1 (mod 4) for n > 1.
-- Numerics: H2 holds for all 12980 primes p = 1 (mod 4) below 3*10^5, always with s < 45*p
-- (far below the allowed s < p^(3/2)). H1 has a short Lean proof (Nat.Prime.sq_add_sq + sign choice).

namespace OMA.R_oeis_a244290_R2

open OMA.S_oeis_a244290

/-- Algebraic step: a prime `p = 1 (mod 4)` dividing `s^2 + 1` gives `c, d, x, y` with
`c^2 + d^2 = p`, `x^2 + y^2 = (s^2+1)/p` and `c*x + d*y = 1`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ s : ℤ, (p : ℤ) ∣ s ^ 2 + 1 →
  ∃ c d x y : ℤ, c ^ 2 + d ^ 2 = p ∧ x ^ 2 + y ^ 2 = (s ^ 2 + 1) / p ∧ c * x + d * y = 1

/-- Core prime statement: for every prime `p = 1 (mod 4)` some `s` has `s^2 + 1 = p * q`
with `q` prime and `q < p^2`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 →
  ∃ q : ℕ, q.Prime ∧ q < p ^ 2 ∧ ∃ s : ℤ, s ^ 2 + 1 = p * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244290.main := by
  intro h1 h2 n hn
  have hspec : (P n).Prime ∧ P n % 4 = 1 := by
    have hinf : {p : ℕ | p.Prime ∧ (p = 2 ∨ p % 4 = 1)}.Infinite := by
      refine (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num)).mono ?_
      intro p hp
      exact ⟨hp.1, Or.inr hp.2⟩
    have hmem := Nat.nth_mem_of_infinite hinf (n - 1)
    have h0 := Nat.nth_mem_of_infinite hinf 0
    have hlt : Nat.nth (fun p : ℕ => p.Prime ∧ (p = 2 ∨ p % 4 = 1)) 0 <
        Nat.nth (fun p : ℕ => p.Prime ∧ (p = 2 ∨ p % 4 = 1)) (n - 1) :=
      Nat.nth_strictMono hinf (by omega)
    have h2le := h0.1.two_le
    refine ⟨hmem.1, ?_⟩
    rcases hmem.2 with h | h
    · unfold P; omega
    · exact h
  obtain ⟨hpr, h4⟩ := hspec
  obtain ⟨q, hq, hlt, s, hs⟩ := h2 (P n) hpr h4
  obtain ⟨c, d, x, y, hcd, hxy, hcx⟩ := h1 (P n) hpr h4 s ⟨q, hs⟩
  have hp0 : ((P n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  have hdiv : (s ^ 2 + 1) / ((P n : ℕ) : ℤ) = q := by
    rw [hs]; exact Int.mul_ediv_cancel_left _ hp0
  exact ⟨q, hq, hlt, c, d, x, y, by rw [hxy, hdiv], hcd, hcx⟩

end OMA.R_oeis_a244290_R2
