import OMAStatements.S_mo_489088

/- References:
Boris Bilich, MathOverflow answer on the commutator for a Hilbert C-star module, 2025,
https://mathoverflow.net/a/489180 (using a supplied left action).
-/

open CStarModule

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q _ hQ D Dadj hAdj a _
  constructor
  · intro x hx
    have inner_smul (u v : E) : inner A (a • u) v = inner A u v * star a := by
      rw [← CStarModule.star_inner v (a • u), CStarModule.inner_op_smul_right,
        star_mul, CStarModule.star_inner]
    let z : E := D ⟨a • (x : E), hx⟩ - a • D x
    have hz : Set.EqOn (fun y : E => inner A z y) (fun _ => (0 : A)) (Q : Set E) := by
      intro y hy
      change inner A (D ⟨a • (x : E), hx⟩ - a • D x) y = 0
      rw [CStarModule.inner_sub_left, hAdj ⟨a • (x : E), hx⟩ ⟨y, hy⟩,
        inner_smul, inner_smul, hAdj x ⟨y, hy⟩, sub_self]
    have hcont : Continuous (fun y : E => inner A z y) :=
      CStarModule.continuous_inner.comp (continuous_const.prodMk continuous_id)
    have hall := hz.closure hcont continuous_const
    rw [hQ.closure_eq] at hall
    exact sub_eq_zero.mp (CStarModule.inner_self.mp (hall (Set.mem_univ z)))
  · intro L
    let T := (L a).toLinearMap
    let R := P.comap T ⊓ P
    let toP : R →ₗ[ℂ] P := Submodule.inclusion inf_le_right
    let throughT : R →ₗ[ℂ] P := T.restrict (fun _ hx => hx.1)
    let C := D.comp throughT - T.comp (D.comp toP)
    refine ⟨C, fun _ => rfl, ?_⟩
    intro C' hC'
    ext x
    exact hC' x
