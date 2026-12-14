import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ultrapowers Preserve Complemented Subspaces

Source: https://mathoverflow.net/questions/161863, question body ("It is not difficult to
see that if $Y$ is complemented in $X$ then the natural copy of the ultrapower $Y_{\mathcal{U}}$
in $X_{\mathcal{U}}$ is complemented. Indeed, if $P$ is a projection on $X$ onto $Y$ then
$P_{\mathcal{U}}([x_i]) := [Px_i]$ defines a projection on $X_{\mathcal{U}}$ onto
$Y_{\mathcal{U}}$.").

For a real normed space `X`, a filter `𝒰` on `ℕ`, and a continuous linear projection
`P : X →L[ℝ] X` (`P.comp P = P`), we define the bounded-sequence module `boundedSeq X`,
the `𝒰`-null submodule `nullSeq X 𝒰`, and the ultrapower quotient
`ultrapower X 𝒰 := boundedSeq X ⧸ nullSeq X 𝒰`. We state that `x ↦ P ∘ x` descends to a
well-defined idempotent linear map `P_𝒰` on `ultrapower X 𝒰` whose range is precisely the
natural copy of the ultrapower of `range P` inside `ultrapower X 𝒰`.

Credit: @yhay81

Not stated here: the open converse question Q₁ or whether `(c₀)_𝒰` is complemented in
`(ℓ_∞)_𝒰` (Q₂).
-/

namespace OMA.S_mo_161863

/-- The real vector space of norm-bounded sequences in a real normed space `X`. -/
def boundedSeq (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Submodule ℝ (ℕ → X) where
  carrier := {x : ℕ → X | ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := by
    rintro x y ⟨Cx, hx⟩ ⟨Cy, hy⟩
    exact ⟨Cx + Cy, fun n => (norm_add_le (x n) (y n)).trans (add_le_add (hx n) (hy n))⟩
  smul_mem' := by
    rintro c x ⟨Cx, hx⟩
    exact ⟨‖c‖ * Cx, fun n => by
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg c)⟩

/-- The submodule of bounded sequences whose norms converge to `0` along `𝒰`. -/
def nullSeq (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] (𝒰 : Filter ℕ) :
    Submodule ℝ (boundedSeq X) where
  carrier := {x : boundedSeq X | Filter.Tendsto (fun n => ‖x.1 n‖) 𝒰 (nhds 0)}
  zero_mem' := by
    change Filter.Tendsto (fun _ : ℕ => ‖(0 : X)‖) 𝒰 (nhds 0)
    simpa using tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    change Filter.Tendsto (fun n => ‖x.1 n + y.1 n‖) 𝒰 (nhds 0)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_add_le (x.1 n) (y.1 n))
      (by simpa using hx.add hy)
  smul_mem' := by
    intro c x hx
    change Filter.Tendsto (fun n => ‖c • x.1 n‖) 𝒰 (nhds 0)
    have h : Filter.Tendsto (fun n => ‖c‖ * ‖x.1 n‖) 𝒰 (nhds (‖c‖ * 0)) :=
      hx.const_mul ‖c‖
    simpa [norm_smul] using h

/-- The algebraic Banach ultrapower quotient of `X` along a filter `𝒰` on `ℕ`. -/
abbrev ultrapower (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] (𝒰 : Filter ℕ) :
    Type _ :=
  boundedSeq X ⧸ nullSeq X 𝒰

/-- If `P : X →L[ℝ] X` is a continuous linear projection (`P ∘ P = P`), then `[x_n] ↦ [P x_n]`
defines a linear projection `P_𝒰` on `ultrapower X 𝒰` whose range equals the natural copy
of the ultrapower of `range P` in `ultrapower X 𝒰`. -/
theorem main :
    ∀ {X : Type} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
      (𝒰 : Filter ℕ) (P : X →L[ℝ] X),
      P.comp P = P →
      ∃ P_U : ultrapower X 𝒰 →ₗ[ℝ] ultrapower X 𝒰,
        (∀ x : boundedSeq X, ∃ y : boundedSeq X,
          (∀ n, y.1 n = P (x.1 n)) ∧
          P_U (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
        P_U.comp P_U = P_U ∧
        (∀ q : ultrapower X 𝒰,
          q ∈ LinearMap.range P_U ↔
            ∃ x : boundedSeq X,
              (∀ n, x.1 n ∈ LinearMap.range P.toLinearMap) ∧
              Submodule.Quotient.mk x = q) := by
  sorry

end OMA.S_mo_161863
