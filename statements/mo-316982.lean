import Mathlib

/-!
# Does the pure Frobenius polynomial determine the filtered module?

https://mathoverflow.net/questions/316982

We answer the question stated in terms of triples. Over the local field
ℚ₃ the unramified base Frobenius is the identity. The filtration is W in
degrees at most zero, V in degree one and zero thereafter. Thus on every
stable subspace S its Hodge number is dim(S ∩ V). We require the Newton
inequality for every S and equality on W. Simplicity even before imposing
the filtration implies irreducibility in the weakly admissible category.
Both triples use the same Frobenius. Purity is tested on every complex
root of the common integral characteristic polynomial.
-/

noncomputable section
namespace OMA.S_mo_316982
open scoped Padic
open Module Polynomial
abbrev K := ℚ_[3]
abbrev W := Fin 4 → K

def Weak (f : Module.End K W) (V : Submodule K W) : Prop :=
  Padic.valuation (LinearMap.det f) = (finrank K V : ℤ) ∧
  ∀ (S : Submodule K W) (h : ∀ x ∈ S, f x ∈ S),
    (finrank K ↥(S ⊓ V) : ℤ) ≤ Padic.valuation (LinearMap.det (f.restrict h))

theorem main :
    ∃ (f : Module.End K W) (V U : Submodule K W) (P : ℤ[X]),
      Function.Bijective f ∧
      f.charpoly = P.map (Int.castRingHom K) ∧
      (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ^ 2 = (3 : ℝ)) ∧
      finrank K V = 2 ∧ finrank K U = 2 ∧ Weak f V ∧ Weak f U ∧
      (∀ S : Submodule K W, (∀ x ∈ S, f x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      ¬ ∃ e : W ≃ₗ[K] W, (∀ x, e (f x) = f (e x)) ∧ (∀ x, x ∈ V ↔ e x ∈ U) := by
  sorry

end OMA.S_mo_316982
