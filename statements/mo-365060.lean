import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Ekedahl sieve for composite moduli (mo-365060)

Formalization of the extension of Ekedahl's sieve from prime moduli to square-free
composite moduli $q > M$:

1. **Square-free root bound**: For any univariate integral polynomial
   $f(t) = C t^m + \sum_{s < m} a_s t^s$ with $C \neq 0$ and $m \ge 1$, and any
   positive square-free integer $q$, the number of residue classes $t \bmod q$
   vanishing modulo every prime $p \mid q$ is at most $\gcd(|C|, q) \cdot m^{\omega(q)}$.
2. **Ekedahl sieve for square-free composite moduli**: For any triangular system
   $F_1, \dots, F_k$ of codimension $k \ge 1$ in $\mathbb{A}^{d+k}_{\mathbb{Z}}$ with
   common nonzero constant leading coefficient $C \neq 0$ in $x_{d+j}$ (obtained from a
   codimension-$k$ closed subscheme $Y \subset \mathbb{A}^n_{\mathbb{Z}}$ by Generic
   Noether Normalization), any bounded region $B \subset \mathbb{R}^{d+k}$, and any
   $\varepsilon > 0$, the number of lattice points $a \in rB \cap \mathbb{Z}^{d+k}$
   satisfying $F_j(a) \equiv 0 \pmod{p}$ for all $p \mid q$ for some square-free
   $q > M$ is $O_{\varepsilon, F, B}(r^{d+k+\varepsilon} / M^{k-1} + r^{d+1+\varepsilon})$
   uniformly for all $r, M \ge 1$.
3. **Triangular denominator clearing**: Any family of monic integral relations
   $T^{m_j} + \sum_{s < m_j} Q_{j,s}(x_1, \dots, x_d) T^s \in \mathbb{Q}[x_1,\dots,x_d][T]$
   clears to a triangular integral system with a common positive constant leading
   coefficient $C > 0$.
-/

namespace OMA.S_mo_365060

/-- A positive integer $q$ is square-free if no square of a prime divides $q$. -/
def IsSquarefreeNat (q : ℕ) : Prop :=
  0 < q ∧ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ q

/-- Evaluation of a univariate integral polynomial $C t^m + \sum_{s < m} a_s t^s$. -/
def evalUniPoly (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (t : ℤ) : ℤ :=
  C * t ^ m + ∑ s : Fin m, a s * t ^ s.val

/-- Residue classes $t \in \{0, \dots, q-1\}$ where $C t^m + \sum_{s < m} a_s t^s \equiv 0 \pmod{p}$
for every prime $p \mid q$. -/
noncomputable def uniModRoots (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (q : ℕ) : Finset (Fin q) :=
  by
    classical
    exact Finset.univ.filter fun t =>
      ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ evalUniPoly C m a (t.val : ℤ)

/-- Evaluation of a triangular integral polynomial
$F(x_1, \dots, x_d, t) = C t^m + \sum_{s < m} P_s(x_1, \dots, x_d) t^s$. -/
noncomputable def evalTriangular {d : ℕ} (C : ℤ) (m : ℕ)
    (P : Fin m → MvPolynomial (Fin d) ℤ) (x : Fin d → ℤ) (t : ℤ) : ℤ :=
  C * t ^ m + ∑ s : Fin m, MvPolynomial.eval x (P s) * t ^ s.val

/-- The Ekedahl sieve set $S_M(r)$ for square-free composite moduli $q > M$:
integer points $a \in rB \cap \mathbb{Z}^{d+k}$ such that for some square-free $q > M$,
every prime $p \mid q$ divides $F_j(a_1, \dots, a_d, a_{d+j})$ for all $j = 1, \dots, k$. -/
def ekedahlSieveSet (d k : ℕ) (C : ℤ) (m : Fin k → ℕ)
    (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ)
    (B : Set (Fin (d + k) → ℝ)) (r M : ℝ) : Set (Fin (d + k) → ℤ) :=
  {a | (∃ b ∈ B, ∀ i : Fin (d + k), (a i : ℝ) = r * b i) ∧
    ∃ q : ℕ, IsSquarefreeNat q ∧ M < (q : ℝ) ∧
      ∀ j : Fin k, ∀ p : ℕ, p.Prime → p ∣ q →
        (p : ℤ) ∣ evalTriangular C (m j) (P j)
          (fun i : Fin d => a (Fin.castAdd k i)) (a (Fin.natAdd d j))}

theorem main :
    (∀ (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (q : ℕ),
      C ≠ 0 → 1 ≤ m → IsSquarefreeNat q →
      (uniModRoots C m a q).card ≤ Nat.gcd C.natAbs q * m ^ q.primeFactors.card) ∧
    (∀ (d k : ℕ) (C : ℤ) (m : Fin k → ℕ)
      (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ)
      (B : Set (Fin (d + k) → ℝ)) (ε : ℝ),
      1 ≤ k → C ≠ 0 → (∀ j, 1 ≤ m j) →
      (∃ R : ℝ, 0 < R ∧ ∀ b ∈ B, ∀ i, |b i| ≤ R) →
      0 < ε →
      ∃ K : ℝ, 0 < K ∧ ∀ r M : ℝ, 1 ≤ r → 1 ≤ M →
        ∃ S : Finset (Fin (d + k) → ℤ),
          (∀ a, a ∈ ekedahlSieveSet d k C m P B r M → a ∈ S) ∧
          (S.card : ℝ) ≤
            K * (r ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ) + r ^ ((d + 1 : ℝ) + ε))) ∧
    (∀ (d k : ℕ) (m : Fin k → ℕ)
      (Q : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℚ),
      ∃ (C : ℤ) (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ),
        0 < C ∧
        ∀ (j : Fin k) (x : Fin d → ℤ) (t : ℤ),
          (evalTriangular C (m j) (P j) x t : ℚ) =
            (C : ℚ) * ((t : ℚ) ^ m j +
              ∑ s : Fin (m j),
                MvPolynomial.eval (fun i => (x i : ℚ)) (Q j s) * (t : ℚ) ^ s.val)) := by
  sorry

end OMA.S_mo_365060
