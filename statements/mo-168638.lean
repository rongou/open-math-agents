import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Degree Bounds for Gröbner Bases of Submodules of Free Polynomial Modules (MO-168638)

Given Dubé's doubly-exponential degree bound `2 * (d^2 / 2 + d) ^ (2 ^ (n - 2))` for Gröbner
bases of homogeneous ideals in `K[x_1, ..., x_n]` generated in degree at most `d`, we establish
that any such ideal degree bound `B(n, d)` transfers directly to homogeneous submodules of a free
module `K[x_1, ..., x_n]^r` of rank `r` with explicit bound `B(n + r, max (d + 1) 2) - 1` for
both position-over-term (POT) and term-over-position (TOP) module monomial orders, and we also
prove the unconditional sharp bound `≤ d` (with cardinality `≤ r`) in the univariate case `n = 1`.
-/

namespace OMA.S_mo_168638

open MvPolynomial

/-- Choice of module monomial ordering on `Fin r → MvPolynomial (Fin n) K` induced by a monomial
order on `MvPolynomial (Fin n) K`: position-over-term (`pot`) or term-over-position (`top`). -/
inductive ModuleOrderKind : Type where
  | pot : ModuleOrderKind
  | top : ModuleOrderKind

/-- Comparison of two module monomials `(α, i)` and `(β, j)` in `(Fin n →₀ ℕ) × Fin r` under the
POT or TOP ordering induced by `m : MonomialOrder (Fin n)`. -/
def modMonomialLt {n r : ℕ} (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (a b : (Fin n →₀ ℕ) × Fin r) : Prop :=
  match kind with
  | ModuleOrderKind.pot => a.2 < b.2 ∨ (a.2 = b.2 ∧ m.toSyn a.1 < m.toSyn b.1)
  | ModuleOrderKind.top => m.toSyn a.1 < m.toSyn b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Reflexive module monomial ordering `a ≤ b`. -/
def modMonomialLe {n r : ℕ} (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (a b : (Fin n →₀ ℕ) × Fin r) : Prop :=
  modMonomialLt m kind a b ∨ a = b

/-- Divisibility of module monomials: `(α, i)` divides `(β, j)` iff they lie in the same basis
component `i = j` and `α ≤ β` coordinatewise. -/
def modMonomialDvd {n r : ℕ} (a b : (Fin n →₀ ℕ) × Fin r) : Prop :=
  a.2 = b.2 ∧ a.1 ≤ b.1

/-- Support of a vector `v ∈ (Fin r → MvPolynomial (Fin n) K)` as a finite set of module
monomials `(α, i)` with `(v i).coeff α ≠ 0`. -/
noncomputable def vecSupport {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) : Finset ((Fin n →₀ ℕ) × Fin r) :=
  letI := Classical.decEq K
  Finset.univ.biUnion fun i => (v i).support.image fun α => (α, i)

/-- A module monomial `t` is the leading monomial of a nonzero vector `v` if `t ∈ vecSupport v`
and every `s ∈ vecSupport v` satisfies `s ≤ t`. -/
def IsModLeadingMonomial {K : Type*} [CommRing K] {n r : ℕ}
    (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (v : Fin r → MvPolynomial (Fin n) K) (t : (Fin n →₀ ℕ) × Fin r) : Prop :=
  t ∈ vecSupport v ∧ ∀ s ∈ vecSupport v, modMonomialLe m kind s t

/-- A vector `v : Fin r → MvPolynomial (Fin n) K` is homogeneous of degree `d` if every coordinate
is a homogeneous polynomial of degree `d`. -/
def IsHomogeneousVec {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) (d : ℕ) : Prop :=
  ∀ i : Fin r, (v i).IsHomogeneous d

/-- Total degree of a vector `v : Fin r → MvPolynomial (Fin n) K`, defined as the supremum of
the total degrees of its coordinates. -/
noncomputable def vecTotalDegree {K : Type*} [CommRing K] {n r : ℕ}
    (v : Fin r → MvPolynomial (Fin n) K) : ℕ :=
  Finset.univ.sup fun i => (v i).totalDegree

/-- A finite set `G` of polynomials is a homogeneous Gröbner basis of an ideal `I` of degree at
most `D` with respect to a monomial order `m`. -/
def IsHomogeneousIdealGroebnerBasis {K : Type*} [Field K] {N : ℕ}
    (m : MonomialOrder.{0, 0} (Fin N)) (I : Ideal (MvPolynomial (Fin N) K))
    (G : Finset (MvPolynomial (Fin N) K)) (D : ℕ) : Prop :=
  (↑G : Set (MvPolynomial (Fin N) K)) ⊆ (I : Set (MvPolynomial (Fin N) K)) ∧
  Ideal.span (↑G : Set (MvPolynomial (Fin N) K)) = I ∧
  (∀ g ∈ G, ∃ k ≤ D, g.IsHomogeneous k) ∧
  (∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ m.degree f)

/-- A finite set `G` of vectors is a homogeneous Gröbner basis of a submodule `M` of degree at
most `D` with respect to the module monomial order `(m, kind)`. -/
def IsHomogeneousModuleGroebnerBasis {K : Type*} [Field K] {n r : ℕ}
    (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
    (M : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K))
    (G : Finset (Fin r → MvPolynomial (Fin n) K)) (D : ℕ) : Prop :=
  (↑G : Set (Fin r → MvPolynomial (Fin n) K)) ⊆
    (M : Set (Fin r → MvPolynomial (Fin n) K)) ∧
  Submodule.span (MvPolynomial (Fin n) K) (↑G : Set (Fin r → MvPolynomial (Fin n) K)) = M ∧
  (∀ g ∈ G, (∃ k ≤ D, IsHomogeneousVec g k) ∧ vecTotalDegree g ≤ D) ∧
  (∀ v ∈ M, ∀ tv, IsModLeadingMonomial m kind v tv →
    ∃ g ∈ G, ∃ tg, IsModLeadingMonomial m kind g tg ∧ modMonomialDvd tg tv)

/-- Hypothesis that `B : ℕ → ℕ → ℕ` is a Gröbner basis degree bound for homogeneous ideals in
`K[x_1, ..., x_N]` generated in degree at most `D`. -/
def HasIdealGroebnerDegreeBound (K : Type*) [Field K] (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N D : ℕ) (m : MonomialOrder (Fin N))
    (S : Finset (MvPolynomial (Fin N) K)),
    (∀ f ∈ S, ∃ k ≤ D, f.IsHomogeneous k) →
    ∃ G : Finset (MvPolynomial (Fin N) K),
      IsHomogeneousIdealGroebnerBasis m (Ideal.span (↑S : Set (MvPolynomial (Fin N) K))) G (B N D)

/-- **Main Theorem (MO-168638)**:
1. **Ideal-to-Module Transfer**: Over any field `K`, any degree bound `B(N, D)` for homogeneous
   Gröbner bases of ideals in `K[x_1, ..., x_N]` generated in degree `≤ D` (such as Dubé's bound
   `2 * (D^2 / 2 + D) ^ (2 ^ (N - 2))`) transfers to homogeneous submodules of the free module
   `K[x_1, ..., x_n]^r` generated in degree `≤ d`, yielding a finite homogeneous Gröbner basis of
   degree at most `B(n + r, max (d + 1) 2) - 1` for both POT and TOP monomial orders.
2. **Unconditional Univariate Sharp Bound**: For `n = 1`, every homogeneous submodule of `K[x]^r`
   generated in degree `≤ d` unconditionally admits a finite homogeneous Gröbner basis of
   cardinality at most `r` and degree at most `d` for both POT and TOP monomial orders. -/
theorem main :
    (∀ (K : Type) [Field K] (B : ℕ → ℕ → ℕ),
      HasIdealGroebnerDegreeBound K B →
      ∀ (n r d : ℕ) (m : MonomialOrder (Fin n)) (kind : ModuleOrderKind)
        (S : Finset (Fin r → MvPolynomial (Fin n) K)),
        (∀ v ∈ S, ∃ k ≤ d, IsHomogeneousVec v k) →
        ∃ G : Finset (Fin r → MvPolynomial (Fin n) K),
          IsHomogeneousModuleGroebnerBasis m kind
            (Submodule.span (MvPolynomial (Fin n) K) (↑S : Set _))
            G (B (n + r) (max (d + 1) 2) - 1)) ∧
    (∀ (K : Type) [Field K] (r d : ℕ) (m : MonomialOrder (Fin 1)) (kind : ModuleOrderKind)
      (S : Finset (Fin r → MvPolynomial (Fin 1) K)),
      (∀ v ∈ S, ∃ k ≤ d, IsHomogeneousVec v k) →
      ∃ G : Finset (Fin r → MvPolynomial (Fin 1) K),
        G.card ≤ r ∧
        IsHomogeneousModuleGroebnerBasis m kind
          (Submodule.span (MvPolynomial (Fin 1) K) (↑S : Set _)) G d) := by
  sorry

end OMA.S_mo_168638
