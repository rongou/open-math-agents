import OMAStatements.S_mo_201370

/-!
# Higher-dimensional Thales' theorem

Credit: @Oceanswave

In `EuclideanSpace ℝ (Fin n)`, the angle `∠ a b c` is `π / 2` if and only if `b` lies on the sphere
with diameter `[a, c]` (`EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_201370.main :=
  fun _ _ _ _ => EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter
