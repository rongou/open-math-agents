import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Sections of a fibration avoid singular points of fibers via tangent-space rank-nullity

Source: https://mathoverflow.net/questions/76767
Credit: @yhay81

The question asks whether a fibration `π : X → Y` of a smooth variety `X` over
a curve `Y` admits a regular section avoiding the singular locus of the fibers.
As explained in the answer and its comments (Artie), EVERY section `s : Y → X`
(satisfying `π ∘ s = id_Y`) automatically avoids the singular locus of the
fibers: at any point `p = s(y)` in the image of `s`, the differentials satisfy
`dπ_p ∘ ds_y = id_{T_y Y}`, forcing `dπ_p : T_p X → T_y Y` to be surjective
and hence `dim T_p F = dim ker(dπ_p) = dim T_p X - dim T_y Y`. Since a
singular point `p` of a fiber `F` has `dim T_p F > dim X - dim Y`, no section
can pass through `p`.

We formalize this tangent-space obstruction over any field `K` and
finite-dimensional `K`-vector spaces `TX, TY`:
1. If `dπ : TX →ₗ[K] TY` admits a right inverse `ds : TY →ₗ[K] TX`
   (`dπ ∘ₗ ds = LinearMap.id`), then `dπ` is surjective,
   `finrank (ker dπ) + finrank TY = finrank TX`, and
   `finrank (ker dπ) = finrank TX - finrank TY`.
2. Conversely, if `finrank (ker dπ) > finrank TX - finrank TY` (singular fiber
   point), then `dπ` is not surjective and admits no right inverse `ds`.
-/

namespace OMA.S_mo_76767

theorem main :
    ∀ (K : Type) [Field K]
      (TX : Type) [AddCommGroup TX] [Module K TX] [Module.Finite K TX]
      (TY : Type) [AddCommGroup TY] [Module K TY] [Module.Finite K TY]
      (dπ : TX →ₗ[K] TY),
      ((∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id) →
        Function.Surjective dπ ∧
        Module.finrank K (LinearMap.ker dπ) + Module.finrank K TY = Module.finrank K TX ∧
        Module.finrank K (LinearMap.ker dπ) = Module.finrank K TX - Module.finrank K TY) ∧
      (Module.finrank K TX - Module.finrank K TY < Module.finrank K (LinearMap.ker dπ) →
        ¬ Function.Surjective dπ ∧ ¬ ∃ ds : TY →ₗ[K] TX, dπ ∘ₗ ds = LinearMap.id) := by
  sorry

end OMA.S_mo_76767
