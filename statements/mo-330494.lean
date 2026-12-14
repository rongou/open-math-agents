import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

namespace OMA.S_mo_330494

/--
Subspace of $\Gamma$-invariant vectors in a real vector space $V$ under a linear group action
$\rho : \Gamma \to \operatorname{End}_{\mathbb{R}}(V)$.
-/
def invariantSubspace {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Γ →* (V →ₗ[ℝ] V)) : Submodule ℝ V where
  carrier := {v : V | ∀ g : Γ, ρ g v = v}
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero (ρ g)
  smul_mem' c {a} ha g := by rw [map_smul, ha g]

/--
Reynolds (group-averaging) operator $\operatorname{avg}(v) = \frac{1}{|\Gamma|}\sum_{g \in \Gamma} \rho(g) v$
for a finite group $\Gamma$ acting linearly on a real vector space $V$.
-/
noncomputable def groupAverage {Γ : Type*} [Group Γ] [Fintype Γ]
    {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : Γ →* (V →ₗ[ℝ] V)) : V →ₗ[ℝ] V :=
  ((Fintype.card Γ : ℝ)⁻¹) • ∑ g : Γ, ρ g

/--
In MathOverflow question 330494 ("Spectrum of the Laplacian on the quotient of $3$-sphere"),
the asker asks for the spectrum of the Laplacian $\Delta h + \lambda h = 0$ on
transverse-traceless (TT) symmetric $2$-tensors on a spherical space form $S^3 / \Gamma$
(for a finite subgroup $\Gamma \le O(4)$ acting freely on $S^3$), given that on $S^3$ itself
the eigenvalues are $\{m^2 + 2m - 2 : m \ge 2\}$.

As answered on MathOverflow, identifying TT symmetric $2$-tensors on $S^3/\Gamma$ with
$\Gamma$-invariant TT symmetric $2$-tensors on $S^3$, we formalize the general equivariant
spectral characterization for any finite group $\Gamma$ acting linearly via $\rho$ on a real
vector space $V$ and commuting with a linear operator $\Delta : V \to V$:
1. The Reynolds operator `groupAverage ρ` is an idempotent projection onto `invariantSubspace ρ`
   that commutes with $\Delta$ and maps $\ker(\Delta + \lambda I)$ onto
   $\ker(\Delta + \lambda I) \cap V^\Gamma$.
2. A scalar $\lambda \in \mathbb{R}$ is an eigenvalue of $\Delta$ on $V^\Gamma$
   (i.e. $\exists h \in V^\Gamma,\ h \ne 0 \land \Delta h + \lambda h = 0$) if and only if
   there exists an eigenfunction $h \in \ker(\Delta + \lambda I)$ with nonzero $\Gamma$-average
   `groupAverage ρ h ≠ 0`.
3. In particular, if every eigenvalue of $\Delta$ on $V$ belongs to
   $\{m^2 + 2m - 2 : m \ge 2\}$, then every eigenvalue of $\Delta$ on $V^\Gamma$ also belongs
   to $\{m^2 + 2m - 2 : m \ge 2\}$.

Credit: @yhay81
-/
theorem main :
    ∀ {Γ : Type*} [Group Γ] [Fintype Γ]
      {V : Type*} [AddCommGroup V] [Module ℝ V]
      (ρ : Γ →* (V →ₗ[ℝ] V)) (Δ : V →ₗ[ℝ] V),
      (∀ g : Γ, Δ.comp (ρ g) = (ρ g).comp Δ) →
      (∀ v : V, groupAverage ρ v ∈ invariantSubspace ρ) ∧
      (∀ v : V, v ∈ invariantSubspace ρ → groupAverage ρ v = v) ∧
      (∀ v : V, Δ (groupAverage ρ v) = groupAverage ρ (Δ v)) ∧
      (∀ lam : ℝ,
        (∃ h : V, h ∈ invariantSubspace ρ ∧ h ≠ 0 ∧ Δ h + lam • h = 0) ↔
        (∃ h : V, Δ h + lam • h = 0 ∧ groupAverage ρ h ≠ 0)) ∧
      ((∀ lam : ℝ, (∃ h : V, h ≠ 0 ∧ Δ h + lam • h = 0) →
          ∃ m : ℕ, 2 ≤ m ∧ lam = (m : ℝ) ^ 2 + 2 * (m : ℝ) - 2) →
        ∀ lam : ℝ, (∃ h : V, h ∈ invariantSubspace ρ ∧ h ≠ 0 ∧ Δ h + lam • h = 0) →
          ∃ m : ℕ, 2 ≤ m ∧ lam = (m : ℝ) ^ 2 + 2 * (m : ℝ) - 2) := by
  sorry

end OMA.S_mo_330494
