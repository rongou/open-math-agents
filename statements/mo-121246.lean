import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Weight Decomposition and Eigenspaces of the Euler Vector Field on Affine Cones over Grassmannians

Formalization of MathOverflow 121246:
Given a projective variety X embedded in projective space (in particular a Grassmannian
X = G(k, V) via the Plücker embedding into ℙ(Λ^k V)) with punctured affine cone Xˣ → X,
we ask whether there is a globally defined differential operator E on Xˣ whose eigenspaces
on the global sections Γ(Xˣ, π*M) = ⨁_{l ∈ ℤ} Γ(Xˣ, π*M)^l of any ℂˣ-equivariant D-module
coincide precisely with the weight spaces Γ(Xˣ, π*M)^l.

The answer is YES over characteristic 0:
1. The ambient Euler vector field E = ∑_i X_i ∂/∂X_i on MvPolynomial σ K satisfies Euler's
   homogeneous function theorem E(f) = d · f for every homogeneous polynomial f of degree d.
2. For every homogeneous ideal I ◁ MvPolynomial σ K (in particular the Plücker ideal of any
   Grassmannian G(k, V)), E preserves I and descends to a globally defined K-derivation
   D : Derivation K (MvPolynomial σ K ⧸ I) (MvPolynomial σ K ⧸ I) on the coordinate ring of
   the affine cone.
3. Explicitly for G(2, 4) ⊂ ℙ⁵, the Plücker quadric Q = X₀X₅ - X₁X₄ + X₂X₃ is homogeneous
   of degree 2, generates a homogeneous ideal, and satisfies E(Q) = 2 · Q ∈ (Q).
4. For any ℤ-graded K-module ⨁_{l ∈ ℤ} M l over a characteristic 0 field K (encoding the
   weight decomposition Γ(Xˣ, π*M) = ⨁_{l ∈ ℤ} Γ(Xˣ, π*M)^l), the induced global Euler
   operator satisfies:
   - Exact eigenspace = weight space: ker(E - l · id) = range(DirectSum.of M l) for every l ∈ ℤ;
   - Leibniz compatibility with the cone Euler derivation on any graded module action;
   - Uniqueness among K-linear operators acting by scalar l on each weight-l summand.
5. Characteristic 0 is essential: over any field K of prime characteristic p, X₀^p ∈ K[X₀]
   lies in ker(E) (eigenvalue 0) yet is not homogeneous of degree 0.
-/

namespace OMA.S_mo_121246

open MvPolynomial DirectSum

/-- Ambient Euler vector field E = ∑_{i : σ} X_i ∂/∂X_i as a K-derivation on MvPolynomial σ K. -/
noncomputable def eulerDeriv (K : Type*) [CommRing K] (σ : Type*) [Fintype σ] :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  ∑ i : σ, (X i : MvPolynomial σ K) • pderiv i

/-- An ideal I ◁ MvPolynomial σ K is homogeneous if it contains every homogeneous component
    of each of its elements. -/
def IsHomogeneousIdeal {K : Type*} [CommRing K] {σ : Type*}
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∀ f ∈ I, ∀ d : ℕ, homogeneousComponent d f ∈ I

/-- The Plücker quadric Q = p₁₂p₃₄ - p₁₃p₂₄ + p₁₄p₂₃ defining the Grassmannian G(2, 4) ⊂ ℙ⁵. -/
noncomputable def pluckerQuadric24 (K : Type*) [CommRing K] : MvPolynomial (Fin 6) K :=
  X 0 * X 5 - X 1 * X 4 + X 2 * X 3

/-- Infinitesimal 𝔾_m-action (Euler operator) on a ℤ-graded K-module ⨁_{l : ℤ} M l,
    acting as multiplication by (l : K) on the l-th weight summand. -/
noncomputable def weightEulerOp (K : Type*) [CommRing K]
    (M : ℤ → Type*) [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)] :
    (⨁ l : ℤ, M l) →ₗ[K] (⨁ l : ℤ, M l) :=
  DirectSum.toModule K ℤ (⨁ l : ℤ, M l)
    (fun l => (l : K) • DirectSum.lof K ℤ M l)

/-- Compatibility of a polynomial-ring scalar action on a ℤ-graded K-module with degrees:
    acting by a d-homogeneous polynomial shifts weight l to weight l + d. -/
def IsGradedAction {K : Type*} [CommRing K] {σ : Type*}
    {M : ℤ → Type*} [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)]
    (act : MvPolynomial σ K → (⨁ l : ℤ, M l) → (⨁ l : ℤ, M l)) : Prop :=
  (∀ f g m, act (f + g) m = act f m + act g m) ∧
  (∀ f m₁ m₂, act f (m₁ + m₂) = act f m₁ + act f m₂) ∧
  (∀ (c : K) f m, act (c • f) m = c • act f m) ∧
  (∀ (d : ℕ) (f : MvPolynomial σ K), f.IsHomogeneous d →
    ∀ (l : ℤ) (x : M l), ∃ y : M (l + d), act f (DirectSum.of M l x) = DirectSum.of M (l + d) y)

/-- Main theorem for MO-121246:
    (1) Euler's homogeneous function theorem: E(f) = d · f for every d-homogeneous f.
    (2) Global Euler vector field on any affine cone: for every homogeneous ideal I,
        E preserves I and descends to a global K-derivation D on MvPolynomial σ K ⧸ I.
    (3) Explicit Grassmannian G(2, 4) Plücker quadric Q: homogeneous of degree 2,
        E(Q) = 2 · Q, and Ideal.span {Q} is a homogeneous ideal.
    (4) Characteristic 0 exact eigenspace = weight space theorem, Leibniz compatibility,
        and uniqueness for the global Euler operator on ⨁_{l : ℤ} M l.
    (5) Positive characteristic counterexample: in char p > 0, X₀^p ∈ ker(E) is not of
        degree 0. -/
theorem main :
    (∀ (K : Type) [CommRing K] (σ : Type) [Fintype σ]
      (d : ℕ) (f : MvPolynomial σ K),
      f.IsHomogeneous d → eulerDeriv K σ f = (d : K) • f) ∧
    (∀ (K : Type) [CommRing K] (σ : Type) [Fintype σ]
      (I : Ideal (MvPolynomial σ K)),
      IsHomogeneousIdeal I →
      (∀ f ∈ I, eulerDeriv K σ f ∈ I) ∧
      ∃ D : Derivation K (MvPolynomial σ K ⧸ I) (MvPolynomial σ K ⧸ I),
        ∀ f : MvPolynomial σ K,
          D (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (eulerDeriv K σ f)) ∧
    (∀ (K : Type) [CommRing K],
      (pluckerQuadric24 K).IsHomogeneous 2 ∧
      eulerDeriv K (Fin 6) (pluckerQuadric24 K) = (2 : K) • pluckerQuadric24 K ∧
      IsHomogeneousIdeal (Ideal.span {pluckerQuadric24 K})) ∧
    (∀ (K : Type) [Field K] [CharZero K]
      (M : ℤ → Type) [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)],
      (∀ (l : ℤ) (m : ⨁ j : ℤ, M j),
        weightEulerOp K M m = (l : K) • m ↔ ∃ x : M l, m = DirectSum.of M l x) ∧
      (∀ (T : (⨁ j : ℤ, M j) →ₗ[K] (⨁ j : ℤ, M j)),
        (∀ (l : ℤ) (x : M l), T (DirectSum.of M l x) = (l : K) • DirectSum.of M l x) →
        T = weightEulerOp K M) ∧
      (∀ (σ : Type) [Fintype σ]
        (act : MvPolynomial σ K → (⨁ j : ℤ, M j) → (⨁ j : ℤ, M j)),
        IsGradedAction act →
        ∀ (f : MvPolynomial σ K) (m : ⨁ j : ℤ, M j),
          weightEulerOp K M (act f m) =
            act (eulerDeriv K σ f) m + act f (weightEulerOp K M m))) ∧
    (∀ (K : Type) [Field K] (p : ℕ) [CharP K p],
      Nat.Prime p →
      eulerDeriv K (Fin 1) ((X 0 : MvPolynomial (Fin 1) K) ^ p) = 0 ∧
      ¬ ((X 0 : MvPolynomial (Fin 1) K) ^ p).IsHomogeneous 0) := by
  sorry

end OMA.S_mo_121246
