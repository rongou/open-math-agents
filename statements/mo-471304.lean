import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# MathOverflow 471304: Inequality of Lübke and projective flatness of $\mathrm{End}(E)$

In Kobayashi's *Differential Geometry of Complex Vector Bundles* (Chapter IV, §4), Lübke's
inequality states that for a Hermitian vector bundle $(E, h)$ of rank $r > 0$ over a compact
Hermitian manifold $(M, g)$ of dimension $n$ with Kähler form $\Phi$ satisfying the weak
Hermitian–Einstein condition $\sum_{\alpha=1}^{n} R_{\alpha\bar\alpha} = \lambda I_r$,
$$\int_M \bigl((r - 1) c_1(E, h)^2 - 2 r c_2(E, h)\bigr) \wedge \Phi^{n - 2} \le 0,$$
with equality if and only if $(E, h)$ is projectively flat, i.e.,
$R^i_{j\alpha\bar\beta} = \frac{1}{r} \delta^i_j R_{\alpha\bar\beta}$, which is in turn
equivalent to the flatness of $\mathrm{End}(E) = E^* \otimes E$ (vanishing of the adjoint
curvature $\mathrm{ad}(R_{\alpha\bar\beta})(X) = [R_{\alpha\bar\beta}, X]$).

Working directly on concrete complex curvature matrices
$R_{\alpha\bar\beta} \in M_r(\mathbb{C})$ (`Matrix (Fin r) (Fin r) ℂ`) with zero custom
structures, `lubkeIntegrand R` defines the exact pointwise integrand of
$\bigl((r - 1) c_1^2 - 2 r c_2\bigr) \wedge \Phi^{n - 2}$ (up to the positive Chern–Weil
normalization constant), and `OMA.S_mo_471304.main` proves:
1. **Lübke's inequality**: `lubkeIntegrand R` is real and non-positive;
2. **Equality characterization**: `lubkeIntegrand R = 0` if and only if every curvature matrix
   satisfies $R_{\alpha\bar\beta} = \frac{1}{r} \mathrm{tr}(R_{\alpha\bar\beta}) I_r$;
3. **Projective flatness $\iff$ flatness of $\mathrm{End}(E)$**: $R_{\alpha\bar\beta} =
   \frac{1}{r} \mathrm{tr}(R_{\alpha\bar\beta}) I_r$ for all $\alpha, \beta$ if and only if
   the induced curvature on $\mathrm{End}(E) \cong M_r(\mathbb{C})$ vanishes identically,
   i.e., $R_{\alpha\bar\beta} X - X R_{\alpha\bar\beta} = 0$ for all $X \in M_r(\mathbb{C})$.
-/

namespace OMA.S_mo_471304

open scoped Matrix

/-- Pointwise Chern–Weil integrand of $((r - 1) c_1(E, h)^2 - 2 r c_2(E, h)) \wedge \Phi^{n - 2}$
    (up to a positive dimensional constant) for a rank-$r$ Hermitian curvature tensor
    $R_{\alpha\bar\beta} \in M_r(\mathbb{C})$. -/
def lubkeIntegrand {r n : ℕ} (R : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ((r : ℂ) * ∑ α : Fin n, ∑ β : Fin n, (R α α * R β β).trace -
    ∑ α : Fin n, ∑ β : Fin n, (R α α).trace * (R β β).trace) -
  ((r : ℂ) * ∑ α : Fin n, ∑ β : Fin n, (R α β * R β α).trace -
    ∑ α : Fin n, ∑ β : Fin n, (R α β).trace * (R β α).trace)

/-- **Main Theorem (MathOverflow 471304 — Lübke's Inequality & Projective Flatness):**
    Let $R_{\alpha\bar\beta} \in M_r(\mathbb{C})$ ($r > 0$, $1 \le \alpha, \beta \le n$) be a
    Hermitian curvature tensor ($R_{\beta\bar\alpha} = R_{\alpha\bar\beta}^*$) satisfying the
    weak Hermitian–Einstein condition $\sum_{\alpha} R_{\alpha\bar\alpha} = \lambda I_r$ for
    some $\lambda \in \mathbb{R}$. Then:
    1. `lubkeIntegrand R` is real and $\le 0$;
    2. `lubkeIntegrand R = 0` iff $R_{\alpha\bar\beta} = \frac{1}{r} \mathrm{tr}(R_{\alpha\bar\beta}) I_r$
       for all $\alpha, \beta$ (projective flatness);
    3. Projective flatness holds iff the induced curvature on $\mathrm{End}(E)$ vanishes, i.e.,
       $R_{\alpha\bar\beta} X - X R_{\alpha\bar\beta} = 0$ for all $\alpha, \beta$ and all
       $X \in M_r(\mathbb{C})$. -/
theorem main :
    ∀ (r n : ℕ), 0 < r →
      ∀ (R : Fin n → Fin n → Matrix (Fin r) (Fin r) ℂ),
      (∀ α β : Fin n, R β α = (R α β)ᴴ) →
      ∀ (lam : ℝ),
      (∑ α : Fin n, R α α) = (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) →
      ((lubkeIntegrand R).im = 0 ∧ (lubkeIntegrand R).re ≤ 0) ∧
      (lubkeIntegrand R = 0 ↔
        ∀ α β : Fin n, R α β = ((R α β).trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
      ((∀ α β : Fin n, R α β = ((R α β).trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ)) ↔
        ∀ α β : Fin n, ∀ X : Matrix (Fin r) (Fin r) ℂ, R α β * X - X * R α β = 0) := by
  sorry

end OMA.S_mo_471304
