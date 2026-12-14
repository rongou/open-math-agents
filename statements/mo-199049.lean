import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Germ.Basic

/-!
# Stalk versus fiber for the pullback of the sheaf of holomorphic sections

Source: https://mathoverflow.net/questions/199049 (question body quoting Baston and Eastwood,
*Penrose transform - its interaction with representation theory*, p. 69, claiming that sections
of `η⁻¹ 𝒪_E` are sections of `η^* E` locally constant along fibers of `η`, together with the
question's point-inclusion counterexample `η : {y} ↪ Z`).
Credit: @yhay81

For the complex manifold `Z = ℂ`, the trivial holomorphic line bundle `E = ℂ × ℂ`, and the
point inclusion `η : {0} ↪ ℂ`:
* Global sections of `η^* E` locally constant along fibers of `η` are elements of the fiber
  `E_0 = ℂ`.
* Global sections of `η⁻¹ 𝒪_E` are elements of the stalk `𝒪_{ℂ, 0}`, represented here by
  `HolomorphicGermAtZero` (germs at `0 : ℂ` of entire holomorphic functions `Differentiable ℂ f`,
  a subobject of the full stalk).

We state the specialization of the Baston–Eastwood claim that the natural evaluation map
`evalAtZero : HolomorphicGermAtZero → ℂ` sending a germ `[f]_0` to `f 0` is bijective (which
is false and proved as `OMA.disproof`).

Not stated here: general topological conditions on `η : Y → Z` or homogeneous space fibrations
`G / P → G / Q` under which the Baston–Eastwood claim holds (the question's open inquiry).
-/

namespace OMA.S_mo_199049

/-- Germs at `0 : ℂ` represented by entire holomorphic functions `f : ℂ → ℂ`. -/
def HolomorphicGermAtZero : Type :=
  {g : Filter.Germ (nhds (0 : ℂ)) ℂ // ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (f : Filter.Germ (nhds (0 : ℂ)) ℂ) = g}

/-- Evaluation at `0 : ℂ` mapping a germ in the stalk at `0` to the fiber `ℂ`. -/
noncomputable def evalAtZero (g : HolomorphicGermAtZero) : ℂ :=
  g.1.liftOn (fun f => f 0) (fun _ _ h => h.self_of_nhds)

theorem main : Function.Bijective evalAtZero := by
  sorry

end OMA.S_mo_199049
