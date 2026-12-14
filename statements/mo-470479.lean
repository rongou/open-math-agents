import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Generic behavior of the degree of a projective variety (MO-470479)

In Smith et al., *An Invitation to Algebraic Geometry*, the degree of a projective
variety $V \subset \mathbb{P}^n$ of codimension $k$ is defined as the maximal finite
cardinality of $V \cap L$ as $L$ ranges over $k$-planes in $\mathrm{Gr}(k+1, n+1)$,
and it is claimed that this maximum is attained on a dense open subset of the
Grassmannian. The question asks why the generic finite fiber cardinality of the
incidence projection $\pi : X \to \mathrm{Gr}(k+1, n+1)$ is at least every finite
fiber cardinality without assuming flatness.

We formalize the four algebraic-geometric pillars resolving this question:
1. **Non-normal counterexample**: the normalization $\nu : \mathbb{A}^1 \to C$ of the
   nodal cubic $y^2 = x^2(x+1)$ ($\mathrm{char} \neq 2$) is finite and surjective with
   generic fiber cardinality $1$ on $C \setminus \{(0, 0)\}$, yet finite fiber
   cardinality $2$ at the node $(0, 0)$, showing normality of the target is essential.
2. **Normal-base fiber-cardinality bound without flatness**: over an infinite field $k$,
   for any ring homomorphism $\iota : A \to B$ such that every $b \in B$ satisfies a
   monic polynomial in $A[T]$ of degree $\le d$ (as holds for any finite integral
   extension of generic degree $d$ over a normal base such as $\mathrm{Gr}(k+1, n+1)$),
   every fiber of $k$-algebra points $B \to \Omega$ over $A$ has cardinality $\le d$.
3. **Linear-section bound and exact-$d$ separability criterion**: any nonzero
   polynomial of degree $\le d$ over a field has at most $d$ roots, and a split
   degree-$d$ polynomial attains $d$ distinct roots if and only if it is coprime to
   its formal derivative.
4. **Explicit Zariski-open locus on the Fermat curve**: for $x^d + y^d = 1$ with
   $(d : K) \neq 0$, the horizontal line $y = c$ on the open locus $c^d \neq 1$ has
   derivative-coprime slice polynomial and (given a $d$-th root of $1 - c^d$ and a
   primitive $d$-th root of unity) exactly $d$ distinct intersection points, whereas
   on the closed complement $c^d = 1$ ($d \ge 2$) the finite intersection drops to
   the single point $x = 0$.
-/

namespace OMA.S_mo_470479

/-- The affine nodal cubic $y^2 = x^2 (x + 1)$ over a commutative ring $K$. -/
def nodalCubic (K : Type*) [CommRing K] (p : K × K) : Prop :=
  p.2 ^ 2 = p.1 ^ 2 * (p.1 + 1)

/-- The normalization morphism $\nu : \mathbb{A}^1_K \to C_K$, $t \mapsto (t^2 - 1, t(t^2 - 1))$. -/
def nodalNorm {K : Type*} [CommRing K] (t : K) : K × K :=
  (t ^ 2 - 1, t * (t ^ 2 - 1))

/-- Every element of $B$ satisfies a monic polynomial over $A$ of degree at most $d$,
the key property of finite integral extensions of generic degree $d$ over a normal base. -/
def SatisfiesMonicBound {A B : Type*} [CommRing A] [CommRing B]
    (ι : A →+* B) (d : ℕ) : Prop :=
  ∀ b : B, ∃ P : Polynomial A, P.Monic ∧ P.natDegree ≤ d ∧ Polynomial.eval₂ ι b P = 0

/-- A split polynomial $c \prod_{i=0}^{d-1} (X - r_i)$ of degree $d$ over a field $K$. -/
noncomputable def splitPoly {K : Type*} [CommRing K] {d : ℕ}
    (c : K) (r : Fin d → K) : Polynomial K :=
  Polynomial.C c * ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))

/-- Bézout coprimality of two polynomials in $K[X]$. -/
def AreCoprimePoly {K : Type*} [CommRing K] (f g : Polynomial K) : Prop :=
  ∃ U V : Polynomial K, U * f + V * g = 1

/-- Restriction of the degree-$d$ Fermat curve $x^d + y^d = 1$ to the horizontal line $y = c$. -/
noncomputable def fermatSlice {K : Type*} [CommRing K] (d : ℕ) (c : K) : Polynomial K :=
  Polynomial.X ^ d - Polynomial.C (1 - c ^ d)

theorem main :
    -- 1. Non-normal target counterexample (nodal cubic normalization)
    (∀ (K : Type*) [Field K], (2 : K) ≠ 0 →
      (∀ t : K, nodalCubic K (nodalNorm t)) ∧
      (∀ p : K × K, nodalCubic K p → p ≠ (0, 0) → ∃! t : K, nodalNorm t = p) ∧
      (∀ t : K, nodalNorm t = (0, 0) ↔ t = 1 ∨ t = -1) ∧
      (1 : K) ≠ -1) ∧
    -- 2. Normal-base fiber-cardinality bound without flatness
    (∀ (k A B Ω : Type*) [Field k] [Infinite k] [CommRing A] [CommRing B] [Field Ω]
      (ι : A →+* B) (sB : k →+* B) (sΩ : k →+* Ω) (d : ℕ),
      SatisfiesMonicBound ι d →
      ∀ (S : Finset (B →+* Ω)),
        (∀ φ ∈ S, φ.comp sB = sΩ) →
        (∀ φ ∈ S, ∀ ψ ∈ S, φ.comp ι = ψ.comp ι) →
        S.card ≤ d) ∧
    -- 3. Linear-section root bound and exact-d separability via derivative coprimality
    (∀ (K : Type*) [Field K] [DecidableEq K] (d : ℕ),
      (∀ (f : Polynomial K), f ≠ 0 → f.natDegree ≤ d →
        ∀ (R : Finset K), (∀ x ∈ R, f.eval x = 0) → R.card ≤ d) ∧
      (∀ (c : K), c ≠ 0 → ∀ (r : Fin d → K),
        (Finset.univ.image r).card = d ↔
          AreCoprimePoly (splitPoly c r) (Polynomial.derivative (splitPoly c r)))) ∧
    -- 4. Explicit Zariski-open locus of lines for the degree-d Fermat curve
    (∀ (K : Type*) [Field K] [DecidableEq K] (d : ℕ), 1 ≤ d → (d : K) ≠ 0 →
      (∀ (c : K), c ^ d ≠ 1 →
        AreCoprimePoly (fermatSlice d c) (Polynomial.derivative (fermatSlice d c)) ∧
        ∀ (u ζ : K), u ^ d = 1 - c ^ d → ζ ^ d = 1 →
          (∀ m : ℕ, 0 < m → m < d → ζ ^ m ≠ 1) →
          (∀ x : K, (fermatSlice d c).eval x = 0 ↔
            ∃ i : Fin d, x = u * ζ ^ (i : ℕ)) ∧
          (Finset.univ.image (fun i : Fin d => u * ζ ^ (i : ℕ))).card = d) ∧
      (2 ≤ d → ∀ (c : K), c ^ d = 1 →
        fermatSlice d c ≠ 0 ∧ ∀ x : K, (fermatSlice d c).eval x = 0 ↔ x = 0)) := by
  sorry

end OMA.S_mo_470479
