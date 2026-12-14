import OMAStatements.S_aist_ovals_problem_benguria_loss
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reduction R1 for the Benguria-Loss Ovals Conjecture (Eq. 11 vector formulation)

For a smooth `2π`-periodic unit-speed curve `γ : ℝ → ℝ^m` (`‖γ'‖ = 1`) and a smooth
`2π`-periodic test function `φ : ℝ → ℝ`, set `T = γ'` and `Ψ(s) = φ(s) • T(s)`.
Differentiating `‖T(s)‖² = 1` gives `⟨T(s), T'(s)⟩ = 0`, hence the Benguria-Loss /
Burchard-Thomas / Suragan (arXiv:2611.31665, Eq. 11) vector identity:
  `‖Ψ'(s)‖² = (φ'(s))² + ‖γ''(s)‖² * (φ(s))²`  and  `‖Ψ(s)‖² = (φ(s))²`,
together with the closure constraint `∫_0^{2π} T(s) ds = γ(2π) - γ(0) = 0`.

This eliminates `γ` in favor of its unit tangent `T` and splits the conjecture into:
- `H1`: Vector Wirtinger inequality for smooth `2π`-periodic mean-zero maps `Ψ : ℝ → ℝ^m`
  (settles all `φ` with `∫_0^{2π} φ • T = 0`).
- `H2`: The constrained unit-tangent Rayleigh quotient inequality when `∫_0^{2π} φ • T ≠ 0`
  (Suragan arXiv:2611.31665, Eq. 11 core).

Credit: @pix3l-p33p3r
-/

namespace OMA.R_aist_ovals_problem_benguria_loss_R1

/-- Vector Wirtinger inequality on `ℝ / 2πℤ`: every smooth `2π`-periodic mean-zero map
`Ψ : ℝ → ℝ^m` satisfies `∫_0^{2π} ‖Ψ‖² ≤ ∫_0^{2π} ‖Ψ'‖²`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (Ψ : ℝ → EuclideanSpace ℝ (Fin m)),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ →
    Function.Periodic Ψ (2 * Real.pi) →
    (∫ s in (0 : ℝ)..2 * Real.pi, Ψ s) = 0 →
    ∫ s in (0 : ℝ)..2 * Real.pi, ‖Ψ s‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv Ψ s‖ ^ 2

/-- Constrained unit-tangent Rayleigh quotient (Benguria-Loss / Suragan Eq. 11) for nonzero
vector mean `∫_0^{2π} φ • T ≠ 0`: eliminates `γ` in favor of a smooth `2π`-periodic unit
tangent `T : ℝ → S^{m-1}` satisfying the closure condition `∫_0^{2π} T = 0`. -/
def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (T : ℝ → EuclideanSpace ℝ (Fin m)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T →
      Function.Periodic T (2 * Real.pi) →
      (∀ s : ℝ, ‖T s‖ = 1) →
      (∫ s in (0 : ℝ)..2 * Real.pi, T s) = 0 →
      ∀ (φ : ℝ → ℝ),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
        Function.Periodic φ (2 * Real.pi) →
        (∫ s in (0 : ℝ)..2 * Real.pi, φ s • T s) ≠ 0 →
        ∫ s in (0 : ℝ)..2 * Real.pi, ‖φ s • T s‖ ^ 2 ≤
          ∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv (fun t : ℝ => φ t • T t) s‖ ^ 2

lemma inner_deriv_eq_zero_of_norm_eq_one {m : ℕ}
    {T : ℝ → EuclideanSpace ℝ (Fin m)}
    (hTdiff : Differentiable ℝ T) (hnorm : ∀ s : ℝ, ‖T s‖ = 1) (s : ℝ) :
    inner ℝ (T s) (deriv T s) = 0 := by
  have hsq : (fun t : ℝ => inner ℝ (T t) (T t)) = fun _ => (1 : ℝ) := by
    ext t
    rw [real_inner_self_eq_norm_sq, hnorm t, one_pow]
  have hd : HasDerivAt (fun t : ℝ => inner ℝ (T t) (T t))
      (inner ℝ (T s) (deriv T s) + inner ℝ (deriv T s) (T s)) s :=
    (hTdiff s).hasDerivAt.inner ℝ (hTdiff s).hasDerivAt
  rw [hsq] at hd
  have h0 : inner ℝ (T s) (deriv T s) + inner ℝ (deriv T s) (T s) = 0 :=
    hd.unique (hasDerivAt_const s (1 : ℝ))
  have hcomm : inner ℝ (deriv T s) (T s) = inner ℝ (T s) (deriv T s) :=
    real_inner_comm (T s) (deriv T s)
  linarith

lemma norm_sq_smul_eq {m : ℕ}
    {T : ℝ → EuclideanSpace ℝ (Fin m)} (hnorm : ∀ s : ℝ, ‖T s‖ = 1)
    (φ : ℝ → ℝ) (s : ℝ) :
    ‖φ s • T s‖ ^ 2 = (φ s) ^ 2 := by
  rw [norm_smul, hnorm s, mul_one, Real.norm_eq_abs, sq_abs]

lemma norm_sq_deriv_smul_eq {m : ℕ}
    {T : ℝ → EuclideanSpace ℝ (Fin m)}
    (hTdiff : Differentiable ℝ T) (hnorm : ∀ s : ℝ, ‖T s‖ = 1)
    {φ : ℝ → ℝ} (hφdiff : Differentiable ℝ φ) (s : ℝ) :
    ‖deriv (fun t : ℝ => φ t • T t) s‖ ^ 2 =
      (deriv φ s) ^ 2 + ‖deriv T s‖ ^ 2 * (φ s) ^ 2 := by
  have hderiv : deriv (fun t : ℝ => φ t • T t) s =
      φ s • deriv T s + deriv φ s • T s :=
    ((hφdiff s).hasDerivAt.smul (hTdiff s).hasDerivAt).deriv
  rw [hderiv, ← real_inner_self_eq_norm_sq]
  have horth : inner ℝ (T s) (deriv T s) = 0 :=
    inner_deriv_eq_zero_of_norm_eq_one hTdiff hnorm s
  have horth' : inner ℝ (deriv T s) (T s) = 0 := by
    rw [real_inner_comm]; exact horth
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, horth, horth', real_inner_self_eq_norm_sq, hnorm s]
  ring

lemma periodic_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {p : ℝ} (hf : Function.Periodic f p) (hdiff : Differentiable ℝ f) :
    Function.Periodic (deriv f) p := by
  intro x
  have hcomp : (fun t : ℝ => f (t + p)) = f := funext hf
  have h1 : HasDerivAt (fun t : ℝ => f (t + p)) (deriv f (x + p)) x := by
    simpa [Function.comp_def] using (hdiff (x + p)).hasDerivAt.scomp x ((hasDerivAt_id x).add_const p)
  rw [hcomp] at h1
  exact h1.unique (hdiff x).hasDerivAt

theorem main : H1 → H2 → type_of% @OMA.S_aist_ovals_problem_benguria_loss.main := by
  intro h1 h2 m hm γ hγ hγper hγunit φ hφ hφper
  let T : ℝ → EuclideanSpace ℝ (Fin m) := deriv γ
  have hγdiff : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hTcont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T :=
    (contDiff_infty_iff_deriv.mp hγ).2
  have hTdiff : Differentiable ℝ T := hTcont.differentiable (by simp)
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hTper : Function.Periodic T (2 * Real.pi) := periodic_deriv hγper hγdiff
  have hTclose : (∫ s in (0 : ℝ)..2 * Real.pi, T s) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hγdiff s).hasDerivAt)
      (hTcont.continuous.intervalIntegrable 0 (2 * Real.pi))
    have hper0 : γ (2 * Real.pi) = γ 0 := by
      simpa using hγper 0
    rw [hftc, hper0, sub_self]
  let Ψ : ℝ → EuclideanSpace ℝ (Fin m) := fun s => φ s • T s
  have hΨcont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ := hφ.smul hTcont
  have hΨper : Function.Periodic Ψ (2 * Real.pi) := fun s => by
    simp only [Ψ, hφper s, hTper s]
  have hlhs : (∫ s in (0 : ℝ)..2 * Real.pi, (φ s) ^ 2) =
      ∫ s in (0 : ℝ)..2 * Real.pi, ‖Ψ s‖ ^ 2 :=
    intervalIntegral.integral_congr fun s _ => (norm_sq_smul_eq hγunit φ s).symm
  have hrhs : (∫ s in (0 : ℝ)..2 * Real.pi, ((deriv φ s) ^ 2 + ‖deriv T s‖ ^ 2 * (φ s) ^ 2)) =
      ∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv Ψ s‖ ^ 2 :=
    intervalIntegral.integral_congr fun s _ => (norm_sq_deriv_smul_eq hTdiff hγunit hφdiff s).symm
  rw [hlhs, hrhs]
  by_cases hmean : (∫ s in (0 : ℝ)..2 * Real.pi, Ψ s) = 0
  · exact h1 m Ψ hΨcont hΨper hmean
  · exact h2 m hm T hTcont hTper hγunit hTclose φ hφ hφper hmean

end OMA.R_aist_ovals_problem_benguria_loss_R1
