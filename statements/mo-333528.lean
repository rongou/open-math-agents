import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# A cohomology associated to a vector field on a Riemannian manifold

Source: https://mathoverflow.net/questions/333528

For a 1-form `β` on a Riemannian manifold `M`, the question considers the subcomplex
`C*(M, β) = { α ∈ Ω*(M) | dα = α ∧ β }` of the de Rham complex and asks whether its
cohomology is always finite-dimensional. On `M = ℝ` with `β = dx`, we have
`C⁰(ℝ, dx) = { f ∈ C^∞(ℝ) | f' = f }` and `C¹(ℝ, dx) = C^∞(ℝ)` (as all 2-forms on `ℝ`
vanish), with differential `d : C⁰ → C¹`, `f ↦ f'`. We formalize the claim that the
first cohomology `H¹(ℝ, dx) = C¹(ℝ, dx) / d(C⁰(ℝ, dx))` is finite-dimensional over `ℝ`
and disprove it: `d(C⁰) = ℝ · exp`, while the polynomial functions `{x ↦ xⁿ | n ∈ ℕ}` are
linearly independent modulo `ℝ · exp`.

Credit: @yhay81
-/

namespace OMA.S_mo_333528

/-- Smooth functions `ℝ → ℝ` (modeling `C¹(ℝ, dx) = Ω¹(ℝ)`). -/
def C1 : Submodule ℝ (ℝ → ℝ) where
  carrier := { g : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) g }
  add_mem' ha hb := by
    have ha' : ContDiff ℝ (⊤ : ℕ∞) _ := ha
    have hb' : ContDiff ℝ (⊤ : ℕ∞) _ := hb
    exact ha'.add hb'
  zero_mem' := by
    show ContDiff ℝ (⊤ : ℕ∞) (fun _ => (0 : ℝ))
    exact contDiff_const
  smul_mem' c {g} hg := by
    have hg' : ContDiff ℝ (⊤ : ℕ∞) g := hg
    show ContDiff ℝ (⊤ : ℕ∞) (fun x => c * g x)
    exact contDiff_const.mul hg'

/-- Smooth functions `f : ℝ → ℝ` satisfying `df = f dx` (i.e. `deriv f = f`),
modeling `C⁰(ℝ, dx)`. -/
def C0 : Submodule ℝ (ℝ → ℝ) where
  carrier := { f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧ deriv f = f }
  add_mem' {a b} ha hb := by
    refine ⟨ha.1.add hb.1, ?_⟩
    funext x
    have hda : DifferentiableAt ℝ a x := ha.1.differentiable (by simp) x
    have hdb : DifferentiableAt ℝ b x := hb.1.differentiable (by simp) x
    rw [deriv_add hda hdb, congrFun ha.2 x, congrFun hb.2 x]
    rfl
  zero_mem' := ⟨contDiff_const, by funext x; exact deriv_const x 0⟩
  smul_mem' c {f} hf := by
    refine ⟨contDiff_const.mul hf.1, ?_⟩
    funext x
    have hdf : DifferentiableAt ℝ f x := hf.1.differentiable (by simp) x
    change deriv (fun y => c * f y) x = c * f x
    rw [deriv_const_mul c hdf, congrFun hf.2 x]

/-- The exterior derivative `d : C⁰(ℝ, dx) → C¹(ℝ, dx)` sending `f ↦ deriv f`. -/
noncomputable def d0 : C0 →ₗ[ℝ] C1 where
  toFun f := ⟨deriv f.1, by rw [f.2.2]; exact f.2.1⟩
  map_add' f g := by
    apply Subtype.ext
    change deriv (f.1 + g.1) = deriv f.1 + deriv g.1
    funext x
    exact deriv_add (f.2.1.differentiable (by simp) x) (g.2.1.differentiable (by simp) x)
  map_smul' c f := by
    apply Subtype.ext
    change deriv (fun x => c * f.1 x) = fun x => c * deriv f.1 x
    funext x
    exact deriv_const_mul c (f.2.1.differentiable (by simp) x)

/-- Is the first cohomology `H¹(ℝ, dx) = C¹(ℝ, dx) / d(C⁰(ℝ, dx))` finite-dimensional? -/
theorem main : FiniteDimensional ℝ (C1 ⧸ LinearMap.range d0) := by
  sorry

end OMA.S_mo_333528
