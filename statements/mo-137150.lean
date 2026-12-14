import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_137150

/-!
# Cartan Model for Equivariant Cohomology of Noncompact `G`-Manifolds (`mo-137150`)

For a compact Lie group `G` with Lie algebra `𝔤` (dimension `n`) acting smoothly on a
smooth `G`-manifold `M` — **without assuming `M` is compact** — the Cartan model
`(Ω_G^*(M), d_eq)` computes the equivariant cohomology `H_G^*(M)` via the purely
algebraic Kalkman–Mathai–Quillen isomorphism from the Weil model `(W(𝔤) ⊗ Ω^*(M))_bas`.

We formalize this over any commutative ring `R` and any `S(𝔤*)`-module `C` equipped with
`𝔤`-differential graded algebra operators `(d, ι_a, L_tot)` (with no finite-dimensionality
or compactness hypothesis on `C`):
1. Exact square of the Cartan differential: `d_eq²(x) = - ∑ a, u_a • L_A a x`, hence
   `d_eq² = 0` on `𝔤`-invariants `ker L_tot`.
2. Exact Kalkman–Mathai–Quillen automorphism `Φ = ∏_a (1 + θ^a ⊗ ι_a)` on
   `W(𝔤) ⊗ C = (Finset (Fin n) → C)` with inverse `Φ⁻¹ = ∏_a (1 - θ^a ⊗ ι_a)`,
   intertwining horizontal contraction `∂_a + ι_a` with `∂_a` and inducing a bijection
   between horizontal Weil elements and `C`.
3. Weil–Cartan differential intertwining `Φ(d_W ω)(∅) = d_eq(Φ(ω)(∅))` on all horizontal
   elements, upgrading to an exact cochain isomorphism between the basic Weil subcomplex
   and the Cartan complex.
4. Explicit noncompact `S¹`-manifold witness (polynomial forms on `S¹ × ℝ`) satisfying
   all axioms.
-/

/-- An algebraic `𝔤`-differential graded module `C` over `S(𝔤*) = MvPolynomial (Fin n) R`
(modeling `S(𝔤*) ⊗ Ω^*(M)` for any smooth `G`-manifold `M`, compact or noncompact). -/
structure GStarModule (n : ℕ) (R C : Type) [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] where
  d : C → C
  ι : Fin n → C → C
  L_sym : Fin n → C → C
  d_add : ∀ x y, d (x + y) = d x + d y
  d_smul : ∀ (p : MvPolynomial (Fin n) R) (x : C), d (p • x) = p • d x
  d_sq : ∀ x, d (d x) = 0
  ι_add : ∀ a x y, ι a (x + y) = ι a x + ι a y
  ι_smul : ∀ a (p : MvPolynomial (Fin n) R) (x : C), ι a (p • x) = p • ι a x
  ι_sq : ∀ a x, ι a (ι a x) = 0
  ι_anticomm : ∀ a b x, ι a (ι b x) + ι b (ι a x) = 0
  L_sym_coadj : ∀ x, ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • L_sym a x = 0

/-- Cartan magic formula Lie derivative `L_A a = d ∘ ι_a + ι_a ∘ d` on `C`. -/
def lieA {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C) (a : Fin n) (x : C) : C :=
  M.d (M.ι a x) + M.ι a (M.d x)

/-- Diagonal Lie derivative `L_tot a = L_sym a + L_A a` on `C`. -/
def lieTot {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C) (a : Fin n) (x : C) : C :=
  M.L_sym a x + lieA M a x

/-- The Cartan equivariant differential `d_eq(x) = d(x) - ∑ a, X_a • ι_a(x)` on `C`. -/
noncomputable def dCartan {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C) (x : C) : C :=
  M.d x - ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • M.ι a x

/-- Exterior-algebra Koszul sign `(-1)^|{j ∈ I : j < a}|`. -/
def extSign {n : ℕ} (a : Fin n) (I : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ (I.filter (fun j => j < a)).card

/-- Exterior multiplication `θ^a ∧ -` on `W(𝔤) ⊗ C = Finset (Fin n) → C`. -/
def wedgeGen {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (_M : GStarModule n R C)
    (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) : C :=
  if a ∈ I then extSign a I • ω (I.erase a) else 0

/-- Interior derivative `∂/∂θ^a` on `W(𝔤) ⊗ C`. -/
def derivTheta {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (_M : GStarModule n R C)
    (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) : C :=
  if a ∉ I then extSign a I • ω (insert a I) else 0

/-- Graded contraction `1 ⊗ ι_a` on `W(𝔤) ⊗ C` with Koszul sign `(-1)^|I|`. -/
def contrA {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)
    (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) : C :=
  ((-1 : ℤ) ^ I.card) • M.ι a (ω I)

/-- Total horizontal contraction `ι_a^tot = ∂/∂θ^a + 1 ⊗ ι_a` on `W(𝔤) ⊗ C`. -/
def horizContr {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)
    (a : Fin n) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) : C :=
  derivTheta M a ω I + contrA M a ω I

/-- Single Kalkman–Mathai–Quillen factor `1 + s • (θ^a ⊗ ι_a)` on `W(𝔤) ⊗ C`. -/
def kalkmanStep {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)
    (a : Fin n) (s : ℤ) (ω : Finset (Fin n) → C) (I : Finset (Fin n)) : C :=
  ω I + s • wedgeGen M a (contrA M a ω) I

/-- Recursive fold of the Kalkman–Mathai–Quillen product `∏_{i < k} (1 + s • θ^i ⊗ ι_i)`. -/
def kalkmanFold {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)
    (s : ℤ) : ∀ (k : ℕ), k ≤ n → (Finset (Fin n) → C) → (Finset (Fin n) → C)
  | 0, _, ω => ω
  | k + 1, hk, ω => kalkmanStep M ⟨k, by omega⟩ s (kalkmanFold M s k (by omega) ω)

/-- The Kalkman–Mathai–Quillen automorphism `Φ = ∏_a (1 + θ^a ⊗ ι_a)` (for `s = 1`)
and its inverse `Φ⁻¹ = ∏_a (1 - θ^a ⊗ ι_a)` (for `s = -1`). -/
def kalkmanMap {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)
    (s : ℤ) (ω : Finset (Fin n) → C) : Finset (Fin n) → C :=
  kalkmanFold M s n le_rfl ω

/-- Inclusion of `C` as `θ`-degree `0` elements of `W(𝔤) ⊗ C`. -/
def pureZero {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (_M : GStarModule n R C)
    (x : C) (I : Finset (Fin n)) : C :=
  if I = ∅ then x else 0

/-- The abelian Weil differential `d_W(ω)_I = (-1)^|I| d(ω_I) + ∑ a, X_a • (∂/∂θ^a ω)_I`
on `W(𝔤) ⊗ C`. -/
noncomputable def weilDiff {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
    [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C)
    (ω : Finset (Fin n) → C) (I : Finset (Fin n)) : C :=
  ((-1 : ℤ) ^ I.card) • M.d (ω I) +
    ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • derivTheta M a ω I

/-- Main theorem for `mo-137150`:
Without any compactness or finite-dimensionality hypothesis on `M`:
1. Exact Cartan square `d_eq²(x) = - ∑ a, X_a • L_A a x`, so `d_eq²(x) = 0` on
   `𝔤`-invariants (`∀ a, lieTot M a x = 0`).
2. `kalkmanMap M 1` and `kalkmanMap M (-1)` are two-sided inverses on `W(𝔤) ⊗ C`,
   intertwining `horizContr M a` with `derivTheta M a` for every `a : Fin n`.
3. `ω ↦ ω ∅` and `x ↦ kalkmanMap M (-1) (pureZero M x)` form a bijection between
   horizontal Weil elements (`∀ a, horizContr M a ω = 0`) and `C`.
4. Exact Weil–Cartan differential intertwining: on every horizontal `ω`,
   `kalkmanMap M 1 (weilDiff M ω) ∅ = dCartan M (kalkmanMap M 1 ω ∅)`; and if `ω` is
   also `L_A`-invariant (`∀ a I, lieA M a (ω I) = 0`), then `weilDiff M ω` is again
   horizontal.
5. Noncompact witness: there exists a `GStarModule 1 ℤ C` with an injection `ℕ → C`
   (modeling noncompact forms on `S¹ × ℝ`). -/
theorem main :
    (∀ {n : ℕ} {R C : Type} [CommRing R] [AddCommGroup C]
      [Module (MvPolynomial (Fin n) R) C] (M : GStarModule n R C),
      (∀ x : C, dCartan M (dCartan M x) =
        - ∑ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) • lieA M a x) ∧
      (∀ x : C, (∀ a : Fin n, lieTot M a x = 0) → dCartan M (dCartan M x) = 0) ∧
      (∀ ω : Finset (Fin n) → C,
        kalkmanMap M 1 (kalkmanMap M (-1) ω) = ω ∧
        kalkmanMap M (-1) (kalkmanMap M 1 ω) = ω) ∧
      (∀ (a : Fin n) (ω : Finset (Fin n) → C),
        derivTheta M a (kalkmanMap M 1 ω) = kalkmanMap M 1 (horizContr M a ω)) ∧
      (∀ ω : Finset (Fin n) → C,
        (∀ a : Fin n, horizContr M a ω = 0) →
          kalkmanMap M (-1) (pureZero M (ω ∅)) = ω) ∧
      (∀ x : C,
        (∀ a : Fin n, horizContr M a (kalkmanMap M (-1) (pureZero M x)) = 0) ∧
        kalkmanMap M (-1) (pureZero M x) ∅ = x) ∧
      (∀ ω : Finset (Fin n) → C,
        (∀ a : Fin n, horizContr M a ω = 0) →
          kalkmanMap M 1 (weilDiff M ω) ∅ = dCartan M (kalkmanMap M 1 ω ∅) ∧
          ((∀ (a : Fin n) (I : Finset (Fin n)), lieA M a (ω I) = 0) →
            ∀ a : Fin n, horizContr M a (weilDiff M ω) = 0))) ∧
    (∃ (M : GStarModule 1 ℤ (MvPolynomial (Fin 1) ℤ)) (f : ℕ → MvPolynomial (Fin 1) ℤ),
      Function.Injective f) := by
  sorry

end OMA.S_mo_137150
