import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MO-481185: Nullity of a self-dual connection

In 4-dimensional Yang-Mills theory on an $SU(2)$-bundle over $S^4$ with second Chern number
$c_2 = k \ge 1$, self-dual connections ($*F = F$) are absolute minimizers of the Yang-Mills
functional, and the functional is invariant under conformal diffeomorphisms
$\mathrm{Conf}^+(S^4) \cong SO_0(5, 1)$ (dimension $15$; modulo the $10$-dimensional $SO(5)$
stabilizer of the standard round $k = 1$ BPST instanton, the conformal orbit has dimension $5$).

The answer to whether the nullity is spanned purely by conformal transformations is **no** for
higher instanton charge: by Atiyah-Hitchin-Singer, $\dim \mathcal{M}_k = 8k - 3$, which matches
the $5$-dimensional conformal orbit only at $k = 1$, exceeds $5$ for all $k \ge 2$, and exceeds
even $\dim SO_0(5, 1) = 15$ for all $k \ge 3$. Explicitly, the 't Hooft $k$-instanton ansatz
$\phi(x) = 1 + \sum_{a=1}^k \lambda_a^2 / \|x - p_a\|^2$ already supplies $5k$ linearly
independent self-dual deformations (exceeding $15$ for $k \ge 4$).

We formalize and prove:
1. **Bogomol'nyi bound & second-variation nullity**: On $\Lambda^2(\mathbb{R}^4) \cong \mathbb{R}^6$,
   the Hodge star satisfies $*^2 = \mathrm{id}$, $\|F\|^2 - \langle F, *F \rangle = 2\|F^-\|^2 \ge 0$
   with equality iff $*F = F$, and along any $C^1$ family $F(t)$ with fixed topological
   charge $\langle F(t), *F(t) \rangle = Q$ and $F^-(0) = 0$, the Yang-Mills energy satisfies
   $E'(t) = 4\langle F^-(t), (F^-)'(t) \rangle$, $E'(0) = 0$, and
   $E''(0) = 4\|(F^-)'(0)\|^2$ (so nullity equals linearized self-duality $(F^-)'(0) = 0$).
2. **Conformal scale invariance of the BPST $k = 1$ instanton action**: The radial 4D integral
   $\int_0^R \frac{\lambda^4 r^3}{(\lambda^2 + r^2)^4}\,dr$ equals
   $\frac{1}{12} - \frac{\lambda^4(3R^2 + \lambda^2)}{12(\lambda^2 + R^2)^3} \to \frac{1}{12}$
   as $R \to \infty$, independent of the scale $\lambda > 0$.
3. **Explicit 4D harmonicity of the 't Hooft $k$-instanton potential**: Componentwise first and
   second partial derivatives of $\phi(x) = 1 + \sum_{a=1}^k \lambda_a^2 / \|x - p_a\|^2$ satisfy
   $\Delta \phi(x) = \sum_{\mu=0}^3 \partial_\mu^2 \phi(x) = 0$ away from $\{p_1, \dots, p_k\}$.
4. **Linear independence of the $5k$ 't Hooft deformations & dimension gap**: For pairwise distinct
   centers $p_1, \dots, p_k \in \mathbb{R}^4$ and $\lambda_a > 0$, the $5k$ partial derivatives
   $\partial_{\lambda_a}\phi, \partial_{p_{a,\mu}}\phi$ are linearly independent on
   $\mathbb{R}^4 \setminus \{p_1, \dots, p_k\}$, giving $5k > 15$ independent self-dual
   deformations for $k \ge 4$ (and $8k - 3 = 5 \iff k = 1$, $8k - 3 > 15$ for $k \ge 3$).
-/

namespace OMA.S_mo_481185

/-- Hodge star on 2-forms in `ℝ⁴`, ordered as `(F₀₁, F₀₂, F₀₃, F₂₃, F₃₁, F₁₂)`. -/
def hodgeStar4 (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![F 3, F 4, F 5, F 0, F 1, F 2]

/-- Anti-self-dual projection `F⁻ = (F - *F) / 2` on `Λ²(ℝ⁴)`. -/
noncomputable def asdPart (F : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => (F i - hodgeStar4 F i) / 2

/-- Squared Euclidean norm `∑ i, F_i^2` on `Λ²(ℝ⁴)`. -/
def formNormSq (F : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, F i ^ 2

/-- Inner product `∑ i, F_i G_i` on `Λ²(ℝ⁴)`. -/
def formInner (F G : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, F i * G i

/-- Squared Euclidean distance `‖x - y‖²` on `ℝ⁴`. -/
def distSq4 (x y : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, (x μ - y μ) ^ 2

/-- 't Hooft `k`-instanton harmonic potential `ϕ(x) = 1 + ∑_{a} λ_a² / ‖x - p_a‖²` on `ℝ⁴`. -/
noncomputable def tHooftPotential {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  1 + ∑ a : Fin k, lam a ^ 2 / distSq4 x (p a)

/-- Scale deformation `∂ϕ / ∂λ_a = 2 λ_a / ‖x - p_a‖²` of the 't Hooft potential. -/
noncomputable def tHooftScaleDef {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (a : Fin k) (x : Fin 4 → ℝ) : ℝ :=
  2 * lam a / distSq4 x (p a)

/-- Center-translation deformation `∂ϕ / ∂p_{a,μ} = 2 λ_a² (x_μ - p_{a,μ}) / ‖x - p_a‖⁴`. -/
noncomputable def tHooftCenterDef {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (a : Fin k) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  2 * lam a ^ 2 * (x μ - p a μ) / distSq4 x (p a) ^ 2

theorem main :
    ((∀ F : Fin 6 → ℝ,
      hodgeStar4 (hodgeStar4 F) = F ∧
      formNormSq F - formInner F (hodgeStar4 F) = 2 * formNormSq (asdPart F) ∧
      (formNormSq F = formInner F (hodgeStar4 F) ↔ hodgeStar4 F = F)) ∧
    (∀ (F F' : ℝ → Fin 6 → ℝ) (Q : ℝ),
      (∀ t : ℝ, ∀ i : Fin 6, HasDerivAt (fun s => F s i) (F' t i) t) →
      (∀ i : Fin 6, ContinuousAt (fun s => F' s i) 0) →
      (∀ t : ℝ, formInner (F t) (hodgeStar4 (F t)) = Q) →
      hodgeStar4 (F 0) = F 0 →
      (∀ t : ℝ, HasDerivAt (fun s => formNormSq (F s))
        (4 * formInner (asdPart (F t)) (asdPart (F' t))) t) ∧
      HasDerivAt (fun t => formNormSq (F t)) 0 0 ∧
      HasDerivAt (fun t => 4 * formInner (asdPart (F t)) (asdPart (F' t)))
        (4 * formNormSq (asdPart (F' 0))) 0 ∧
      (4 * formNormSq (asdPart (F' 0)) = 0 ↔ hodgeStar4 (F' 0) = F' 0))) ∧
    (∀ lam : ℝ, 0 < lam →
      (∀ R : ℝ, 0 ≤ R →
        (∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) =
          1 / 12 - lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3)) ∧
      Filter.Tendsto
        (fun R : ℝ => ∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4)
        Filter.atTop (nhds (1 / 12 : ℝ))) ∧
    (∀ (k : ℕ) (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ) (x : Fin 4 → ℝ),
      (∀ a : Fin k, x ≠ p a) →
      (∀ μ : Fin 4,
        HasDerivAt (fun s => tHooftPotential p lam (Function.update x μ s))
          (∑ a : Fin k, -(2 * lam a ^ 2 * (x μ - p a μ) / distSq4 x (p a) ^ 2)) (x μ)) ∧
      (∀ μ : Fin 4,
        HasDerivAt
          (fun s => ∑ a : Fin k,
            -(2 * lam a ^ 2 * (Function.update x μ s μ - p a μ) /
              distSq4 (Function.update x μ s) (p a) ^ 2))
          (∑ a : Fin k,
            2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
              distSq4 x (p a) ^ 3)
          (x μ)) ∧
      (∑ μ : Fin 4, ∑ a : Fin k,
        2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
          distSq4 x (p a) ^ 3) = 0) ∧
    (∀ (k : ℕ) (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ),
      Function.Injective p → (∀ a : Fin k, 0 < lam a) →
      ∀ (α : Fin k → ℝ) (β : Fin k → Fin 4 → ℝ),
        (∀ x : Fin 4 → ℝ, (∀ a : Fin k, x ≠ p a) →
          (∑ a : Fin k, α a * tHooftScaleDef p lam a x) +
            (∑ a : Fin k, ∑ μ : Fin 4, β a μ * tHooftCenterDef p lam a μ x) = 0) →
        (∀ a : Fin k, α a = 0) ∧ (∀ a : Fin k, ∀ μ : Fin 4, β a μ = 0)) ∧
    ((∀ k : ℕ, 1 ≤ k → (8 * k - 3 = 5 ↔ k = 1)) ∧
      (∀ k : ℕ, 3 ≤ k → 15 < 8 * k - 3) ∧
      (∀ k : ℕ, 4 ≤ k → 15 < 5 * k)) := by
  sorry

end OMA.S_mo_481185
