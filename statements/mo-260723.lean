import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.CharZero.Defs

/-!
# Shifted Schur Functions and Coherent Bases for the Center of $U(\mathfrak{sl}_n)$ (MO 260723)

Under the Harish-Chandra isomorphism over a field $K$ of characteristic $0$ (such as $\mathbb{C}$),
the center $Z(\mathfrak{gl}_n)$ of the universal enveloping algebra $U(\mathfrak{gl}_n)$ is
identified with the algebra $\Lambda^*(n) \subseteq K[x_0, \dots, x_{n-1}]$ of shifted symmetric
polynomials (polynomials symmetric in the shifted variables $y_i = x_i - i$). Okounkov and
Olshanski's shifted Schur functions form a basis of $\Lambda^*(n)$ satisfying the coherence
(stability) property $f^{(n+1)}(x_0, \dots, x_{n-1}, 0) = f^{(n)}(x_0, \dots, x_{n-1})$.

The center $Z(\mathfrak{sl}_n) \subseteq Z(\mathfrak{gl}_n)$ corresponds to the subalgebra
$\Lambda^*(n)^{\mathrm{trans}}$ of translation-invariant shifted symmetric polynomials. We prove:

1. **Coherence surjectivity for $\mathfrak{gl}_n$**: for every $n$ and constant $a \in K$,
   specializing $x_n \mapsto a$ maps $\Lambda^*(n+1)$ surjectively onto $\Lambda^*(n)$.
2. **Obstruction for $\mathfrak{sl}_n$**: for every $n$ and constant $a \in K$, the only
   polynomials $f \in \Lambda^*(n+1)^{\mathrm{trans}}$ whose specialization $x_n \mapsto a$
   remains in $\Lambda^*(n)^{\mathrm{trans}}$ are constant polynomials. Hence no non-constant
   coherent family (and no coherent basis) exists in $Z(\mathfrak{sl}_n)$ under constant
   specialization.
3. **Barycentric coherent basis for $Z(\mathfrak{sl}_n)$**: for every $n \ge 1$, the centered
   shifted elementary symmetric polynomials $c_k^{(n)}(x) = e_k(y_0 - \bar{y}_n, \dots,
   y_{n-1} - \bar{y}_n)$ ($2 \le k \le n$) freely generate $\Lambda^*(n)^{\mathrm{trans}}$ as a
   polynomial $K$-algebra (so their monomials form a $K$-basis of $Z(\mathfrak{sl}_n)$), and
   replacing constant specialization with the shifted barycentric specialization
   $x_n \mapsto \frac{1}{n}\sum_{i=0}^{n-1} x_i + \frac{n+1}{2}$ yields a surjective homomorphism
   $\Lambda^*(n+1)^{\mathrm{trans}} \twoheadrightarrow \Lambda^*(n)^{\mathrm{trans}}$ satisfying
   exact coherence $c_k^{(n+1)} \mapsto c_k^{(n)}$ ($2 \le k \le n$) and $c_{n+1}^{(n+1)} \mapsto 0$.
-/

namespace OMA.S_mo_260723

open MvPolynomial

/-- A polynomial in `n` variables is shifted symmetric (in the Harish-Chandra algebra of
`Z(gl_n)`) if substituting `x_i ↦ y_i + i` produces an ordinary symmetric polynomial. -/
def isShiftedSymmetric {K : Type*} [Field K] {n : ℕ} (p : MvPolynomial (Fin n) K) : Prop :=
  (aeval (fun i : Fin n => X i + C (i : K)) p).IsSymmetric

/-- A polynomial in `n` variables is translation-invariant if shifting all variables by any
constant `c : K` leaves it unchanged. -/
def isTranslationInvariant {K : Type*} [Field K] {n : ℕ} (p : MvPolynomial (Fin n) K) : Prop :=
  ∀ c : K, aeval (fun i : Fin n => X i + C c) p = p

/-- Membership in the Harish-Chandra image of the center `Z(sl_n)`: shifted symmetric and
translation-invariant. -/
def isSlCenter {K : Type*} [Field K] {n : ℕ} (p : MvPolynomial (Fin n) K) : Prop :=
  isShiftedSymmetric p ∧ isTranslationInvariant p

/-- Constant specialization `x_n ↦ a` from `n + 1` variables to `n` variables (Okounkov–Olshanski
stability map when `a = 0`). -/
noncomputable def constSpec {K : Type*} [Field K] (n : ℕ) (a : K) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (Fin.snoc (fun i : Fin n => X i) (C a))

/-- Shifted barycentric specialization `x_n ↦ (1/n) ∑_{i < n} x_i + (n + 1) / 2`, equivalently
setting the shifted variable `y_n = x_n - n` equal to the average `(1/n) ∑_{i < n} (x_i - i)`. -/
noncomputable def barySpec {K : Type*} [Field K] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (Fin.snoc (fun i : Fin n => X i)
    (C ((n : K)⁻¹) * ∑ i : Fin n, X i + C (((n + 1 : ℕ) : K) / 2)))

/-- The `k`-th centered shifted elementary symmetric polynomial
`e_k(y_0 - ȳ, ..., y_{n-1} - ȳ)` where `y_i = x_i - i` and `ȳ = (1/n) ∑_{j < n} y_j`. -/
noncomputable def centeredShiftedEsymm {K : Type*} [Field K] (n k : ℕ) :
    MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n =>
    (X i - C (i : K)) - C ((n : K)⁻¹) * ∑ j : Fin n, (X j - C (j : K))) (esymm (Fin n) K k)

/-- The `K`-algebra homomorphism sending `t_j` (`0 ≤ j < n - 1`) to the `(j + 2)`-nd centered
shifted elementary symmetric polynomial in `n` variables. -/
noncomputable def slBasisMap {K : Type*} [Field K] (n : ℕ) :
    MvPolynomial (Fin (n - 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun k : Fin (n - 1) => centeredShiftedEsymm n (k.val + 2))

theorem main :
    ∀ {K : Type} [Field K] [CharZero K],
    (∀ (n : ℕ) (a : K) (g : MvPolynomial (Fin n) K),
      isShiftedSymmetric g →
      ∃ f : MvPolynomial (Fin (n + 1)) K, isShiftedSymmetric f ∧ constSpec n a f = g) ∧
    (∀ (n : ℕ) (a : K) (f : MvPolynomial (Fin (n + 1)) K),
      isSlCenter f → isSlCenter (constSpec n a f) → ∃ c : K, f = C c) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      Function.Injective (slBasisMap (K := K) n) ∧
      ∀ f : MvPolynomial (Fin n) K,
        isSlCenter f ↔ ∃ P : MvPolynomial (Fin (n - 1)) K, slBasisMap n P = f) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      (∀ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f → isSlCenter (barySpec n f)) ∧
      (∀ g : MvPolynomial (Fin n) K, isSlCenter g →
        ∃ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f ∧ barySpec n f = g) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ n →
        barySpec n (centeredShiftedEsymm (K := K) (n + 1) k) = centeredShiftedEsymm n k) ∧
      barySpec n (centeredShiftedEsymm (K := K) (n + 1) (n + 1)) = 0) := by
  sorry

end OMA.S_mo_260723
