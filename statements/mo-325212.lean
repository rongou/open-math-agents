import Mathlib

/-!
# Polynomiality of the dimension-normalized symmetric group character

Source by Gabriel. https://mathoverflow.net/questions/325212
Credit @evnsnclr

For each conjugacy class of \(S_n\), does one shifted symmetric function give the
irreducible character value divided by the degree for every partition of every
size \(m \ge n\), using the class extended by fixed points in \(S_m\)?

The question says to take any conjugacy class and divide its character value by
the value at the identity. A permutation represents the class, and its cycle type
with fixed points added gives the class in degree \(m\), as Gabriel specifies at
https://mathoverflow.net/questions/325212#comment812067_325212.
Gabriel specifies symmetry in \(\lambda_i-i\) at
https://mathoverflow.net/questions/325212#comment812062_325212.
The same comments specify the parts as variables and membership in \(\Lambda^*\).
Accordingly, parts are in decreasing order with zero padding, and the family of
complex polynomials is symmetric in the shifted coordinates, compatible with
appending an unshifted zero, and uniformly bounded in total degree. This is the
filtered projective limit of Okounkov and Olshanski, Definition 1.1.
https://arxiv.org/abs/q-alg/9605042

Character values use the Frobenius coefficient formula with one variable per
positive part, as in Theorem 5.15.1 of Introduction to Representation Theory.
https://math.mit.edu/~etingof/representationtheorybook.pdf#page=125
The ratio uses the displayed normalization from the question.
Eskin and Okounkov define their \(f_C\) with the conjugacy class size as a factor
before Proposition 2.9. https://arxiv.org/abs/math/0006171

Numerical controls used exact integer coefficient extraction. The full tables
for \(S_3\) and \(S_4\) agreed with their ordinary irreducible character tables.
For transpositions on \((m-1,1)\) with \(4 \le m \le 10\), the numerator and
denominator agreed with the standard representation traces \(m-3\) and \(m-1\).
This two-row family tests polynomiality with second part fixed at one.
-/

namespace OMA.S_mo_325212

open scoped BigOperators
open MvPolynomial

/-- A part in a zero-based row, padded by zeros. -/
def rowLength {m : ℕ} (shape : Nat.Partition m) (i : ℕ) : ℕ :=
  ((shape.parts.sort (· ≥ ·))[i]?).getD 0

/-- The cycle lengths, including all fixed points in the ambient symmetric group. -/
def extendedCycleType {n : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin n)) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (m - σ.support.card) 1

/-- The irreducible character at the given cycle lengths, by the Frobenius formula. -/
noncomputable def character {m : ℕ} (shape : Nat.Partition m) (cycles : Multiset ℕ) : ℂ :=
  let k := shape.parts.card
  let vandermonde : MvPolynomial (Fin k) ℂ :=
    ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (X i - X j)
  let powerSums : MvPolynomial (Fin k) ℂ :=
    (cycles.map fun r => ∑ i : Fin k, X i ^ r).prod
  let exponents : Fin k →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i : Fin k => rowLength shape i + (k - 1 - i.val))
  coeff exponents (vandermonde * powerSums)

/-- Setting the last unshifted part to zero sets the last shifted variable to \(-(k+1)\). -/
noncomputable def restrictShifted {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℂ) :
    MvPolynomial (Fin k) ℂ :=
  bind₁ (Fin.lastCases (C (-((k : ℂ) + 1))) X) p

theorem main :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      ∃ (d : ℕ) (p : (k : ℕ) → MvPolynomial (Fin k) ℂ),
        (∀ k, (p k).totalDegree ≤ d) ∧
        (∀ (k : ℕ) (τ : Equiv.Perm (Fin k)), rename τ (p k) = p k) ∧
        (∀ k, restrictShifted (p (k + 1)) = p k) ∧
        ∀ (m : ℕ), n ≤ m → ∀ (shape : Nat.Partition m) (k : ℕ), shape.parts.card ≤ k →
          eval (fun i : Fin k => (rowLength shape i : ℂ) - ((i.val : ℂ) + 1)) (p k) =
            character shape (extendedCycleType m σ) /
              character shape (Multiset.replicate m 1) := by
  sorry

end OMA.S_mo_325212
