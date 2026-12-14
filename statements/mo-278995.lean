import Mathlib

/-! # Which differential forms commute with the curvature form?

Source: https://mathoverflow.net/questions/278995

We work with the graded vector spaces of forms abstractly: `V k` models
E-valued k-forms, `d k` the exterior covariant derivative, and `curv k`
wedge action by F. The assumed identity is the curvature identity.
-/
namespace OMA.S_mo_278995

theorem main : ∀ {K : Type*} [Field K] {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    (d : ∀ k, V k →ₗ[K] V (k+1)) (curv : ∀ k, V k →ₗ[K] V (k+2)),
    (∀ k, curv k = (d (k+1)).comp (d k)) →
    (∀ k, ∀ x ∈ LinearMap.ker (curv k), d k x ∈ LinearMap.ker (curv (k+1))) ∧
    (∀ k, ∀ x ∈ LinearMap.ker (curv k), d (k+1) (d k x) = 0) ∧
    (∀ S : ∀ k, Submodule K (V k),
      (∀ k, ∀ x ∈ S k, d k x ∈ S (k+1)) →
      (∀ k, ∀ x ∈ S k, d (k+1) (d k x) = 0) →
      ∀ k, S k ≤ LinearMap.ker (curv k)) := by sorry

end OMA.S_mo_278995
