import Mathlib

/-!
# Finite quadrature for Haar tensor moments
Source: https://mathoverflow.net/questions/372522

Use the defining complex matrix representation of any compact group, in
particular U(d), O(d) in complex coordinates, or the compact symplectic
group in its even-dimensional complex representation. Haar mass is one.
The formula works for arbitrary X. Tensor indices are words of length n.

For each entry choose a maximal independent list of right differences and
a maximal independent list of evaluation functionals on their span enlarged
by constants. Solve the finite linear system below. For any such spanning lists the
coefficients are just sampled values and differences. The answer is the
weighted sum of the sampled entries. The formula allows arbitrary spanning
lists and does not prescribe a deterministic search for them.
-/

noncomputable section
open MeasureTheory Module Matrix
open scoped Kronecker
namespace OMA.S_mo_372522

abbrev Idx (d : ℕ) := Fin d × Fin d

def entry {d n : ℕ} (X : Matrix (Idx d) (Idx d) ℂ)
    (i j : Fin n → Idx d) (U : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∏ k, ((U ⊗ₖ U.map star) * X * (Uᴴ ⊗ₖ Uᵀ)) (i k) (j k)

variable {G : Type} [Group G]

def diffRow (f : G → ℂ) (h : G) : G → ℂ := fun g => f (g * h) - f g

def space (f : G → ℂ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range (diffRow f)) ⊔ Submodule.span ℂ {(1 : G → ℂ)}

def point (f : G → ℂ) (g : G) : Dual ℂ (space f) :=
  (LinearMap.proj g).comp (space f).subtype

def grid (f : G → ℂ) {I J : Type} (x : I → G) (h : J → G) : Prop :=
  Submodule.span ℂ (Set.range (diffRow f ∘ h)) =
    Submodule.span ℂ (Set.range (diffRow f)) ∧
  Submodule.span ℂ (Set.range (point f ∘ x)) = ⊤

def weights (f : G → ℂ) {I J : Type} [Fintype I]
    (x : I → G) (h : J → G) (w : I → ℂ) : Prop :=
  (∑ i, w i) = 1 ∧ ∀ j, ∑ i, w i * (f (x i * h j) - f (x i)) = 0

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
      (d n : ℕ) (U : G →* Matrix (Fin d) (Fin d) ℂ) (_ : Continuous U)
      (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d),
      let f := fun g => entry X i j (U g)
      (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : I → G) (h : J → G),
        grid f x h) ∧
      ∀ (I J : Type) [Fintype I] [Fintype J] (x : I → G) (h : J → G),
        grid f x h → (∃ w, weights f x h w) ∧
          ∀ w, weights f x h w → (∫ g, f g ∂μ) = ∑ a, w a * f (x a) := by sorry

end OMA.S_mo_372522
