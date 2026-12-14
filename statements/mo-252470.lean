import Mathlib

/-! # Geometrical meaning of admissible hermitian metric on a line bundle
https://mathoverflow.net/questions/252470

Tangent-space formulation: `F` is the real first Chern form, `J` the complex
structure, and the Kähler form is `g(Ju,v)`. A real (1,1)-form is alternating
and J-invariant. The theorem says that proportionality to the Kähler form is
exactly constant curvature per unit area on every complex tangent line.
-/
namespace OMA.S_mo_252470

theorem main : ∀ {X : Type*} {T : X → Type*} [∀ x, AddCommGroup (T x)]
    [∀ x, Module ℝ (T x)] (J : ∀ x, T x →ₗ[ℝ] T x)
    (g F : ∀ x, T x →ₗ[ℝ] T x →ₗ[ℝ] ℝ)
    (_hJ : ∀ x u, J x (J x u) = -u)
    (_hg : ∀ x u v, g x u v = g x v u)
    (_hiso : ∀ x u v, g x (J x u) (J x v) = g x u v)
    (_pos : ∀ x (u : T x), u ≠ 0 → 0 < g x u u)
    (_halt : ∀ x u v, F x u v = - F x v u)
    (_htype : ∀ x u v, F x (J x u) (J x v) = F x u v) (a : ℝ),
    (∀ x u v, F x u v = a * g x (J x u) v) ↔
    (∀ x (u : T x), u ≠ 0 → F x u (J x u) / g x u u = a) := by sorry

end OMA.S_mo_252470
