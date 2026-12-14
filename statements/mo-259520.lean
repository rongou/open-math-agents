import Mathlib

/-!
# Topological invariance of the relative multiplicities

Source: https://mathoverflow.net/questions/259520
Asker: user103279

In every complex ambient dimension greater than two, do embedded homeomorphic
reduced hypersurface germs at the origin have the same relative multiplicities
after reindexing their tangent-cone components?

The sentence introducing two reduced complex analytic functions gives analytic
representatives near zero with value zero. Reducedness means that no square of
an analytic nonunit divides the germ. Germ equality is equality on some
neighborhood of zero, and an analytic germ is a unit exactly when its value
at zero is nonzero.

The sentence defining the homeomorphism of triples uses open neighborhoods of
zero in the ambient spaces, a homeomorphism fixing zero, and equivalence of
membership in the two zero loci. The target occurrence of V(f) is read as
V(g), as the same sentence compares the components for f with those for g.

The homogeneous expansion with first nonzero term f_m is represented by
evaluating the Taylor multilinear coefficients on the diagonal. The displayed
factorization of f_m is taken up to a nonzero scalar, with pairwise
nonassociated irreducible factors and positive exponents. Its factors index the
irreducible components of the tangent cone. The phrase about reordering indices
is represented by a bijection preserving the exponents.

The polynomial check for the dimension-three family in Sampaio,
Proposition 2.8 (https://arxiv.org/pdf/1911.08346#page=6), confirmed that
the least total degree is five at t = 0 and t = 1. The degree-five
coefficients agree with y³(xz + y²) and y²(xyz + x³ + y³), respectively.
The cofactors are linear in z with coprime coefficients in ℂ[x,y],
so the exponent multisets are {3, 1} and {2, 1}. The same factorization
pattern holds for sufficiently small nonzero t, where the cited result
provides the ambient homeomorphism of the reduced hypersurface germs.
-/

namespace OMA.S_mo_259520

open Filter Topology
open scoped BigOperators

abbrev Ambient (n : ℕ) := Fin n → ℂ

abbrev Polynomial (n : ℕ) := MvPolynomial (Fin n) ℂ

def IsReducedGerm {n : ℕ} (f : Ambient n → ℂ) : Prop :=
  ∀ (h q : Ambient n → ℂ), AnalyticAt ℂ h 0 → AnalyticAt ℂ q 0 →
    (f =ᶠ[𝓝 0] fun x => h x ^ 2 * q x) → h 0 ≠ 0

def EmbeddedHomeomorphic {n : ℕ} (f g : Ambient n → ℂ) : Prop :=
  ∃ (U V : Set (Ambient n)) (hU : 0 ∈ U) (hV : 0 ∈ V) (e : U ≃ₜ V),
    IsOpen U ∧ IsOpen V ∧ e ⟨0, hU⟩ = ⟨0, hV⟩ ∧
      ∀ x : U, f x = 0 ↔ g (e x) = 0

def IsInitialForm {n : ℕ} (f : Ambient n → ℂ) (P : Polynomial n) : Prop :=
  ∃ (m : ℕ) (p : FormalMultilinearSeries ℂ (Ambient n) ℂ),
    HasFPowerSeriesAt f p 0 ∧ P ≠ 0 ∧ P.IsHomogeneous m ∧
      (∀ k < m, ∀ x : Ambient n, p k (fun _ => x) = 0) ∧
      ∀ x : Ambient n, p m (fun _ => x) = MvPolynomial.eval x P

structure TangentFactorization {n : ℕ} (P : Polynomial n) where
  size : ℕ
  factor : Fin size → Polynomial n
  exponent : Fin size → ℕ
  irreducible : ∀ i, Irreducible (factor i)
  distinct : ∀ i j, i ≠ j → ¬ Associated (factor i) (factor j)
  positive : ∀ i, 0 < exponent i
  product : Associated P (∏ i, factor i ^ exponent i)

theorem main :
    ∀ (n : ℕ), 2 < n → ∀ (f g : Ambient n → ℂ),
    f 0 = 0 → g 0 = 0 → IsReducedGerm f → IsReducedGerm g →
    EmbeddedHomeomorphic f g →
    ∀ (P Q : Polynomial n), IsInitialForm f P → IsInitialForm g Q →
    ∀ (F : TangentFactorization P) (G : TangentFactorization Q),
    ∃ σ : Fin F.size ≃ Fin G.size, ∀ i, F.exponent i = G.exponent (σ i) := by
  sorry

end OMA.S_mo_259520
