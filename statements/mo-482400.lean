import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_482400

/--
MathOverflow 482400: Nonabelian Hodge correspondence for `𝔾_m` on a smooth complex
projective curve `X`.

Let `V` be a complex vector space (modeling `H¹(X, ℂ)`) with an `ℝ`-linear
conjugation involution `c : V →ₗ[ℝ] V` and a Hodge decomposition `V = W ⊕ W'`
(`IsCompl W W'`, modeling `H^{1,0}(X) ⊕ H^{0,1}(X)`) swapped by `c`
(`∀ w ∈ W, c w ∈ W'`). Let `V_ℝ = {v ∈ V | c v = v}` (modeling `H¹(X, ℝ)`, the
flat unitary `U(1)`-connections) and let `π₀₁ : V →ₗ[ℝ] W'` be the projection
onto `W'` along `W`. Then:
1. The restriction of `π₀₁` to `V_ℝ` is an `ℝ`-linear isomorphism `e : V_ℝ ≃ₗ[ℝ] W'`
   with inverse `w ↦ w + c w`.
2. For every integral lattice `Λ : Submodule ℤ V_ℝ` (modeling `H¹(X, ℤ)`), `e`
   descends to a `ℤ`-linear isomorphism
   `(V_ℝ ⧸ Λ) ≃ₗ[ℤ] (W' ⧸ Λ.map e.toLinearMap.restrictScalars ℤ)`,
   giving the canonical bijection `Hom(π₁(X), U(1)) ≅ Jac(X)`.
3. Every `v ∈ V` (flat connection) decomposes uniquely as `v = v_ℝ + φ` with
   `v_ℝ ∈ V_ℝ` (unique unitary connection) and `φ ∈ W` (Higgs field in `H⁰(X, Ω¹)`),
   with `π₀₁ v = π₀₁ v_ℝ`.

Credit: @yhay81
-/
theorem main :
    ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
      (c : V →ₗ[ℝ] V)
      (_hc_inv : ∀ v : V, c (c v) = v)
      (W W' : Submodule ℂ V)
      (_hcompl : IsCompl W W')
      (_hc_swap : ∀ w ∈ W, c w ∈ W')
      (_hc_swap' : ∀ w' ∈ W', c w' ∈ W)
      (π₀₁ : V →ₗ[ℝ] W')
      (_hπ_W : ∀ w ∈ W, π₀₁ w = 0)
      (_hπ_W' : ∀ w' : W', π₀₁ w'.1 = w'),
      let V_R : Submodule ℝ V :=
        { carrier := {v | c v = v}
          add_mem' := fun {x y} hx hy => by
            show c (x + y) = x + y
            rw [map_add, hx, hy]
          zero_mem' := map_zero c
          smul_mem' := fun r {x} hx => by
            show c (r • x) = r • x
            rw [map_smul, hx] }
      ∃ e : V_R ≃ₗ[ℝ] W',
        (∀ v : V_R, e v = π₀₁ v.1) ∧
        (∀ w' : W', (e.symm w').1 = w'.1 + c w'.1) ∧
        (∀ Λ : Submodule ℤ V_R,
          Nonempty ((V_R ⧸ Λ) ≃ₗ[ℤ] (W' ⧸ Λ.map (e.toLinearMap.restrictScalars ℤ)))) ∧
        (∀ v : V, ∃! p : V_R × W, v = p.1.1 + p.2.1) := by
  sorry

end OMA.S_mo_482400
