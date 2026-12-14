import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Data.Complex.Basic

namespace OMA.S_mo_410531

/--
Twisted divisor function $d_{\chi,\chi}(n) = \sum_{d \mid n} \chi(d)\,\chi(n/d)$
associated to a Dirichlet character $\chi \pmod q$.
-/
noncomputable def twistedDivisor {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ d ∈ Nat.divisors n, χ d * χ (n / d)

/--
In MathOverflow question 410531 ("The binary additive divisor problem in arithmetic
progressions"), the asker asks how to evaluate the binary additive divisor sum
$\sum_{n \le N,\; n \equiv a \pmod q} d(n)\,d(n + h)$ restricted to an arithmetic progression.

As outlined in Peter Humphries's comments on the question, detecting the congruence
$n \equiv a \pmod q$ (for $\gcd(a, q) = 1$) via Dirichlet character orthogonality reduces
the arithmetic-progression additive divisor sum to a linear combination of twisted additive
divisor sums involving $d_{\chi,\chi}(n) = \sum_{ab = n} \chi(a)\chi(b)$:
1. For every Dirichlet character $\chi \pmod q$ and $n \in \mathbb{N}$,
   $d_{\chi,\chi}(n) = \chi(n)\,d(n)$.
2. For every $q \ge 1$, unit $a \in (\mathbb{Z}/q\mathbb{Z})^\times$, and $N, h \in \mathbb{N}$,
   $$\sum_{\substack{1 \le n \le N \\ n \equiv a \pmod q}} d(n)\,d(n + h)
     = \frac{1}{\varphi(q)} \sum_{\chi \pmod q} \chi(a^{-1})
       \sum_{n=1}^{N} d_{\chi,\chi}(n)\,d(n + h).$$

Credit: @yhay81
-/
theorem main :
    (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ),
      twistedDivisor χ n = χ n * ((Nat.divisors n).card : ℂ)) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ (N h : ℕ),
        ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ZMod q) = a),
          (((Nat.divisors n).card * (Nat.divisors (n + h)).card : ℕ) : ℂ) =
        ((q.totient : ℂ)⁻¹) *
          ∑ χ : DirichletCharacter ℂ q,
            χ a⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              twistedDivisor χ n * ((Nat.divisors (n + h)).card : ℂ)) := by
  sorry

end OMA.S_mo_410531
