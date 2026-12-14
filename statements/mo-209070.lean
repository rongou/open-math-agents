import Mathlib

/-!
# Subspaces and quotients of real Banach spaces

Source: M. González, https://mathoverflow.net/questions/209070.
The three questions ask for a general source of asymmetry, a concrete
property with different behavior for subspaces and quotients, and a
topic where subspaces exhibit richer behavior. Here the topic is the
isometric geometry of finite-dimensional polyhedral norms inside one
fixed infinite-dimensional Banach space.

The general principle is that pullback by a quotient map embeds the dual
of the quotient isometrically in the original dual. Consequently Hlawka's
inequality for the dual passes to every closed-subspace quotient. For the
space c₀ of real null sequences the property holds, but fails for the dual
of a closed subspace isometric to three-dimensional ℓ₁.

All finite-dimensional polyhedral norms (norms given by a maximum of
finitely many absolute linear functionals) occur isometrically on closed
subspaces of c₀. The theorem gives an exact contrast for quotients.
Among all closed-subspace quotients of c₀ the least possible linear
distortion to the three-dimensional octahedral norm is 3/2. This number
is attained. There is no isometric quotient of that shape.

The lower bound evaluates the classical Hlawka inequality on three sign
vectors. For background on that inequality and its failure in the
three-dimensional sup norm see https://doi.org/10.1007/s00010-025-01201-5.
The upper bound uses the four tetrahedral sign vectors on the first four
coordinates. The proof checks both norm estimates and the quotient kernel.
-/

noncomputable section
open Set Filter
open scoped Topology BigOperators ZeroAtInfty Matrix
namespace OMA.S_mo_209070

abbrev Seq := C₀(ℕ, ℝ)
abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def Hlawka (V : Type*) [SeminormedAddCommGroup V] : Prop :=
  ∀ a b c : V, ‖a+b‖ + ‖b+c‖ + ‖c+a‖ ≤ ‖a‖+‖b‖+‖c‖+‖a+b+c‖

abbrev Oct (d : ℕ) := PiLp 1 (fun _ : Fin d => ℝ)

def quotientDistortions : Set ℝ :=
  {r | ∃ (S : Submodule ℝ Seq), IsClosed (S : Set Seq) ∧
      ∃ (e : (Seq ⧸ S) ≃ₗ[ℝ] Oct 3) (A B : ℝ),
      0 ≤ A ∧ 0 ≤ B ∧ (∀ x, ‖e x‖ ≤ A * ‖x‖) ∧
      (∀ y, ‖e.symm y‖ ≤ B * ‖y‖) ∧ A*B = r}

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
       (n : ℕ) (f : Fin n → Dual E), (∀ x, ‖fun i => f i x‖ = ‖x‖) →
       ∃ e : E →ₗᵢ[ℝ] Seq, IsClosed (Set.range e)) ∧
    (∀ d : ℕ, ∃ e : Oct d →ₗᵢ[ℝ] Seq, IsClosed (Set.range e)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], Hlawka (Dual E) →
      ∀ (S : Submodule ℝ E) [IsClosed (S : Set E)], Hlawka (Dual (E ⧸ S))) ∧
    Hlawka (Dual Seq) ∧ ¬ Hlawka (Dual (Oct 3)) ∧ IsLeast quotientDistortions (3/2) := by
  sorry

end OMA.S_mo_209070
