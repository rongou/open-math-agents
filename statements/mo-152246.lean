import Mathlib

namespace OMA.S_mo_152246

/--
For a complex projective K3 surface $S$, the transcendental lattice $T(S) \subset H^2(S, \mathbb{Q})$
carries a rational Hodge structure of weight $2$ and a non-zero intersection quadratic form $q$.
Any automorphism of $S$ induces an isometry of $(T(S), q)$.
This theorem shows that there exists an automorphism of the rational Hodge structure on $T(S)$
(preserving the Hodge decomposition $V \otimes_{\mathbb{Q}} \mathbb{C} = V^{2,0} \oplus V^{1,1} \oplus V^{0,2}$)
which is not an isometry of $q$, and therefore cannot be induced by an automorphism of $S$.
-/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V]
      (V20 V11 V02 : Submodule ℂ (TensorProduct ℚ ℂ V))
      (q : QuadraticForm ℚ V), (∃ v : V, q v ≠ 0) →
    ∃ φ : V ≃ₗ[ℚ] V,
      (∀ x ∈ V20, TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.toLinearMap x ∈ V20) ∧
      (∀ x ∈ V11, TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.toLinearMap x ∈ V11) ∧
      (∀ x ∈ V02, TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) φ.toLinearMap x ∈ V02) ∧
      ¬ (∀ v : V, q (φ v) = q v) := by
  sorry

end OMA.S_mo_152246
