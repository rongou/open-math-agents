import OMAStatements.S_mo_234331
import Mathlib

namespace OMA.LP

open OMA.S_mo_234331

universe u v

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

def lop (B : L →ₗ[R] L →ₗ[R] L) (x : L) : Module.End R (R × L) :=
  (LinearMap.inr R R L).comp ((B x).comp (LinearMap.snd R R L))

def rop (x : L) : Module.End R (R × L) :=
  (LinearMap.inr R R L).comp ((LinearMap.toSpanSingleton R L x).comp (LinearMap.fst R R L))

@[simp] lemma lop_apply (B : L →ₗ[R] L →ₗ[R] L) (x : L) (p : R × L) :
    lop B x p = (0, B x p.2) := rfl

@[simp] lemma rop_apply (x : L) (p : R × L) : rop x p = ((0 : R), p.1 • x) := rfl

lemma respects (B : L →ₗ[R] L →ₗ[R] L)
    (hB : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) :
    ∀ ⦃a b : F R L⦄, Rel B a b →
      FreeAlgebra.lift R (Sum.elim (lop B) (rop (R := R) (L := L))) a =
        FreeAlgebra.lift R (Sum.elim (lop B) (rop (R := R) (L := L))) b := by
  have hB' : ∀ x y z, B (B x y) z = B x (B y z) - B y (B x z) := by
    intro x y z
    rw [hB x y z]
    abel
  intro a b h
  cases h <;>
    simp only [l, r, map_add, map_sub, map_mul, map_smul, map_zero, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, Sum.elim_inr] <;>
    refine LinearMap.ext fun ⟨c, z⟩ => ?_ <;>
    simp [Module.End.mul_apply, hB', smul_smul, mul_comm]

noncomputable def rep (B : L →ₗ[R] L →ₗ[R] L)
    (hB : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) :
    U B →ₐ[R] Module.End R (R × L) :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (Sum.elim (lop B) (rop (R := R) (L := L))), respects B hB⟩

lemma rep_right (B : L →ₗ[R] L →ₗ[R] L)
    (hB : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) (x : L) :
    rep B hB (rightGen B x) = rop x := by
  unfold rep rightGen
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [r]

end OMA.LP

open OMA.LP OMA.S_mo_234331 in
theorem OMA.solution : type_of% @OMA.S_mo_234331.main := by
  intro R _ L _ _ B hB
  refine ⟨?_, ?_⟩
  · refine ⟨{ toFun := rightGen B
              map_add' := fun x y =>
                (RingQuot.mkAlgHom_rel R (Rel.ra x y)).trans (map_add _ _ _)
              map_smul' := fun a x =>
                (RingQuot.mkAlgHom_rel R (Rel.rs a x)).trans (map_smul _ _ _) },
      { toFun := fun w => (rep B hB w (1, 0)).2
        map_add' := fun w w' => by simp
        map_smul' := fun a w => by simp }, fun x => rfl, ?_, ?_⟩
    · intro x
      show (rep B hB (rightGen B x) (1, 0)).2 = x
      rw [rep_right]
      simp
    · intro x y
      refine (RingQuot.mkAlgHom_rel R (Rel.lr x y)).trans ?_
      rw [map_sub, map_mul, map_mul]
      rfl
  · rintro ⟨x, hx⟩ ⟨j, hj, hjB⟩
    apply hx
    apply hj
    rw [hjB, sub_self, map_zero]
