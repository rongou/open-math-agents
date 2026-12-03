import Mathlib

/-!
# Quotient of quasi-isomorphic nonpositively graded cdga's

Source: https://mathoverflow.net/questions/314916
Credit: @futurum-dev

Question (MathOverflow 314916, 2018). "Let `A`, `B` be two cdga's (commutative differential
`ℤ`-graded algebras) concentrated in nonpositive degree, and `m ⊂ A`, `n ⊂ B` be maximal ideals
which are closed under differentials. Suppose `φ : A → B` is a quasi-isomorphism of cdga's and
`φ(m) ⊂ n`. Is the induced map `φ : A/m² → B/n²` still a quasi-isomorphism?"

`main` states the negative answer, over every base field `k`: it is not true that for all such
`A`, `B`, `m`, `n`, `φ` the induced map `A/m² → B/n²` is a quasi-isomorphism.

Conventions. A cdga is cohomologically graded (differential of degree `+1`, as the nonpositive
grading indicates) and graded commutative. An ideal of a cdga is taken to be a homogeneous
two-sided ideal, which is what makes `A/m²` a cdga; "maximal" is read in the strongest sense,
maximal among all proper left ideals of the underlying ring. Each of these requirements is a
hypothesis of the statement that `main` refutes, so the answer "no" holds under every weaker
reading of "maximal ideal" as well.
-/

namespace OMA.S_mo_314916

/-- A commutative differential graded algebra (cdga) over a field `k`, graded by `ℤ`
cohomologically: the differential `d` has degree `+1`, satisfies `d ∘ d = 0` and the graded Leibniz
rule, and the product is graded commutative (`a b = (-1)^{|a||b|} b a`, and `a² = 0` for `a` of odd
degree, which is automatic when `2` is invertible). -/
structure CDGA (k : Type) [Field k] where
  /-- The underlying `k`-algebra. -/
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  /-- The homogeneous component of each degree. -/
  deg : ℤ → Submodule k carrier
  [graded : GradedAlgebra deg]
  /-- The differential. -/
  d : carrier →ₗ[k] carrier
  d_mem : ∀ (i : ℤ) (a : carrier), a ∈ deg i → d a ∈ deg (i + 1)
  d_d : ∀ a : carrier, d (d a) = 0
  leibniz : ∀ (i : ℤ) (a b : carrier), a ∈ deg i →
    d (a * b) = d a * b + ((i.negOnePow : ℤˣ) : ℤ) • (a * d b)
  comm : ∀ (i j : ℤ) (a b : carrier), a ∈ deg i → b ∈ deg j →
    a * b = (((i * j).negOnePow : ℤˣ) : ℤ) • (b * a)
  sq_zero : ∀ (i : ℤ) (a : carrier), a ∈ deg i → Odd i → a * a = 0

instance {k : Type} [Field k] (A : CDGA k) : Ring A.carrier := A.ring

instance {k : Type} [Field k] (A : CDGA k) : Algebra k A.carrier := A.algebra

instance {k : Type} [Field k] (A : CDGA k) : GradedAlgebra A.deg := A.graded

/-- The square `m²` of a two-sided ideal `m` of a `k`-algebra: the `k`-linear span of the products
`a * b` with `a, b ∈ m`. -/
def sq {k : Type} [Field k] {A : Type} [Ring A] [Algebra k A] (m : Ideal A) : Submodule k A :=
  Submodule.span k {x | ∃ a ∈ m, ∃ b ∈ m, a * b = x}

/-- Let `(M, dM)` and `(N, dN)` be complexes, `f : M → N` a chain map, and `M' ⊆ M`, `N' ⊆ N`
subcomplexes with `f(M') ⊆ N'`. `InducesQuasiIso dM dN f M' N'` says that the induced map of
quotient complexes `M/M' → N/N'` is a quasi-isomorphism (a bijection on cohomology), spelled out on
representatives: a class of `M/M'` is a cocycle iff a representative `x` has `dM x ∈ M'`, and a
coboundary iff `x ∈ dM(M) + M'`. The first clause is surjectivity on cohomology, the second is
injectivity. With `M' = ⊥` and `N' = ⊥` it says that `f` itself is a quasi-isomorphism. -/
def InducesQuasiIso {k : Type} [Field k] {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (dM : M →ₗ[k] M) (dN : N →ₗ[k] N) (f : M →ₗ[k] N)
    (M' : Submodule k M) (N' : Submodule k N) : Prop :=
  (∀ y, dN y ∈ N' → ∃ x, dM x ∈ M' ∧ ∃ z, f x - y - dN z ∈ N') ∧
  (∀ x, dM x ∈ M' → (∃ z, f x - dN z ∈ N') → ∃ w, x - dM w ∈ M')

/-- The induced map `A/m² → B/n²` need not be a quasi-isomorphism. -/
theorem main :
    ∀ (k : Type) [Field k],
      ¬ ∀ (A B : CDGA k) (m : Ideal A.carrier) (n : Ideal B.carrier)
          (φ : A.carrier →ₐ[k] B.carrier),
        (∀ i : ℤ, 0 < i → A.deg i = ⊥) → (∀ i : ℤ, 0 < i → B.deg i = ⊥) →
        m.IsMaximal → m.IsTwoSided → Ideal.IsHomogeneous A.deg m → (∀ a ∈ m, A.d a ∈ m) →
        n.IsMaximal → n.IsTwoSided → Ideal.IsHomogeneous B.deg n → (∀ b ∈ n, B.d b ∈ n) →
        (∀ (i : ℤ) (a : A.carrier), a ∈ A.deg i → φ a ∈ B.deg i) →
        (∀ a : A.carrier, φ (A.d a) = B.d (φ a)) →
        InducesQuasiIso A.d B.d φ.toLinearMap ⊥ ⊥ →
        (∀ a ∈ m, φ a ∈ n) →
        InducesQuasiIso A.d B.d φ.toLinearMap (sq m) (sq n) := by
  sorry

end OMA.S_mo_314916
