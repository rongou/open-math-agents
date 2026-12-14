import OMAStatements.S_mo_57701
import Mathlib
-- Credit: @pankajarm

namespace OMA.X199w3A

open OMA.S_mo_57701

theorem anti {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x y : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
      -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) := by
  rw [eq_neg_iff_add_eq_zero]
  exact ExteriorAlgebra.ι_add_mul_swap x y

theorem wl_cons {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : M) (xs : List M) :
    wedgeList R (x :: xs) = ExteriorAlgebra.ι R x * wedgeList R xs := by
  simp [wedgeList]

theorem single {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : M) (ys : List M) :
    ExteriorAlgebra.ι R x * wedgeList R ys =
      (-1 : R) ^ ys.length • (wedgeList R ys * ExteriorAlgebra.ι R x) := by
  induction ys with
  | nil => simp [wedgeList]
  | cons y ys ih =>
    rw [wl_cons, ← mul_assoc, anti, neg_mul, mul_assoc, ih, mul_smul_comm, List.length_cons,
      pow_succ, mul_neg_one, neg_smul, ← mul_assoc]

theorem lists {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (xs ys : List M) :
    wedgeList R xs * wedgeList R ys =
      (-1 : R) ^ (xs.length * ys.length) • (wedgeList R ys * wedgeList R xs) := by
  induction xs with
  | nil => simp [wedgeList]
  | cons x xs ih =>
    rw [wl_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, single, smul_mul_assoc, smul_smul,
      List.length_cons, ← pow_add, mul_assoc]
    congr 2
    ring

end OMA.X199w3A

theorem OMA.solution : type_of% @OMA.S_mo_57701.main :=
  fun {_ _} _ _ _ => ⟨OMA.X199w3A.anti, OMA.X199w3A.lists⟩
