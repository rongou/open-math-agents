import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

/-!
# Holomorphic bilinear metrics and the Dolbeault connection

https://mathoverflow.net/questions/64264

The connection in the compatibility equation is the canonical (0,1) connection,
as in Laurent-Gengoux, Stiénon and Xu, Lemma 4.7 (arXiv:0707.4253).
The two conditions are written on a covering by holomorphic coordinate and
bundle charts. In these frames a pairing defines the sheaf morphism exactly
when it sends pairs of local holomorphic sections to holomorphic functions:
linearity over holomorphic functions and compatibility with restriction follow
from pointwise complex bilinearity. The local operator below is the
antilinear derivative, with a common nonzero scalar factor suppressed.
-/

namespace OMA.S_mo_64264

open scoped BigOperators Bundle ContDiff Manifold

abbrev Model (n : ℕ) := Fin n → ℂ

noncomputable def antiDeriv {n : ℕ} (f : Model n → ℂ) (x w : Model n) : ℂ :=
  fderiv ℝ f x (Complex.I • w) - Complex.I * fderiv ℝ f x w

noncomputable def pairing {m r : ℕ} (g : Fin r → Fin r → Model m → ℂ)
    (s t : Fin r → Model m → ℂ) (x : Model m) : ℂ :=
  ∑ i, ∑ j, g i j x * s i x * t j x

section Bundle

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model m) M]
  (V : M → Type*) [∀ b, AddCommMonoid (V b)] [∀ b, Module ℂ (V b)]
  [TopologicalSpace (Bundle.TotalSpace (Model r) V)] [∀ b, TopologicalSpace (V b)]
  [FiberBundle (Model r) V]

def domain (a : M) : Set (Model m) :=
  (chartAt (Model m) a).target ∩
    (chartAt (Model m) a).symm ⁻¹' (trivializationAt (Model r) V a).baseSet

noncomputable def coefficients (g : ∀ b, LinearMap.BilinForm ℂ (V b))
    (a : M) (i j : Fin r) (x : Model m) : ℂ :=
  let b := (chartAt (Model m) a).symm x
  let e := trivializationAt (Model r) V a
  g b (e.symm b (Pi.single i 1)) (e.symm b (Pi.single j 1))

end Bundle

universe u v

theorem main :
    ∀ (m r : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model m) M]
      [IsManifold 𝓘(ℂ, Model m) ω M] (V : M → Type v)
      [∀ b, AddCommMonoid (V b)] [∀ b, Module ℂ (V b)]
      [TopologicalSpace (Bundle.TotalSpace (Model r) V)] [∀ b, TopologicalSpace (V b)]
      [FiberBundle (Model r) V] [VectorBundle ℂ (Model r) V]
      [ContMDiffVectorBundle ω (Model r) V 𝓘(ℂ, Model m)]
      (g : ∀ b, LinearMap.BilinForm ℂ (V b)),
      (∀ b v w, g b v w = g b w v) →
      (∀ b v, (∀ w, g b v w = 0) → v = 0) →
      (∀ a i j, ContDiffOn ℝ ∞ (coefficients (m := m) (r := r) V g a i j) (domain (m := m) (r := r) V a)) →
      ((∀ a (s t : Fin r → Model m → ℂ),
          (∀ i, DifferentiableOn ℂ (s i) (domain (m := m) (r := r) V a)) →
          (∀ j, DifferentiableOn ℂ (t j) (domain (m := m) (r := r) V a)) →
          DifferentiableOn ℂ (pairing (coefficients (m := m) (r := r) V g a) s t) (domain (m := m) (r := r) V a)) ↔
        (∀ a (s t : Fin r → Model m → ℂ),
          (∀ i, ContDiffOn ℝ ∞ (s i) (domain (m := m) (r := r) V a)) →
          (∀ j, ContDiffOn ℝ ∞ (t j) (domain (m := m) (r := r) V a)) →
          ∀ x ∈ domain (m := m) (r := r) V a, ∀ w : Model m,
            antiDeriv (pairing (coefficients (m := m) (r := r) V g a) s t) x w =
              pairing (coefficients (m := m) (r := r) V g a) (fun i _ => antiDeriv (s i) x w) t x +
              pairing (coefficients (m := m) (r := r) V g a) s (fun j _ => antiDeriv (t j) x w) x)) := by
  sorry

end OMA.S_mo_64264
