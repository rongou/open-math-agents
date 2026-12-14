import OMAStatements.S_mo_489474
import Mathlib

-- Disproof: the two groups are isomorphic. The map (g, s, u) to ([g, s], u / s) kills (-1, -1, -1)
-- and induces a continuous isomorphism (Spin(3) x T^2)/<(-1,-1,-1)> to (Spin(3) x T)/<(-1,-1)> x T.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_489474
open OMA.S_mo_489474

/-- `<(-1,-1)>` in `Spin(3) x T`. -/
noncomputable abbrev N1 : Subgroup (Spin3 × Circle) :=
  Subgroup.normalClosure {((-1 : Spin3), (-1 : Circle))}

/-- `<(-1,-1,-1)>` in `Spin(3) x T^2`. -/
noncomputable abbrev N2 : Subgroup (Spin3 × Circle × Circle) :=
  Subgroup.normalClosure {((-1 : Spin3), (-1 : Circle), (-1 : Circle))}

/-- `(g, s, u) ↦ ([g, s], u / s)`. -/
noncomputable def g0 : Spin3 × Circle × Circle →* G4 where
  toFun x := ((QuotientGroup.mk (x.1, x.2.1) : (Spin3 × Circle) ⧸ N1), x.2.2 * x.2.1⁻¹)
  map_one' := by
    refine Prod.ext ?_ ?_
    · exact (QuotientGroup.eq_one_iff _).mpr (one_mem _)
    · exact mul_inv_cancel _
  map_mul' x y := by
    refine Prod.ext ?_ ?_
    · show (QuotientGroup.mk ((x * y).1, (x * y).2.1) : (Spin3 × Circle) ⧸ N1) = _
      rw [show ((x * y).1, (x * y).2.1) = (x.1, x.2.1) * (y.1, y.2.1) from rfl,
        QuotientGroup.mk_mul]
      rfl
    · show x.2.2 * y.2.2 * (x.2.1 * y.2.1)⁻¹ = x.2.2 * x.2.1⁻¹ * (y.2.2 * y.2.1⁻¹)
      rw [mul_inv, mul_mul_mul_comm]

lemma g0_le : N2 ≤ g0.ker := by
  apply Subgroup.normalClosure_le_normal
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  refine Prod.ext ?_ ?_
  · show (QuotientGroup.mk ((-1 : Spin3), (-1 : Circle)) : (Spin3 × Circle) ⧸ N1) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure rfl
  · show (-1 : Circle) * (-1 : Circle)⁻¹ = 1
    exact mul_inv_cancel _

/-- `(g, s) ↦ [g, s, s]`. -/
noncomputable def f1 : Spin3 × Circle →* G5 where
  toFun x := QuotientGroup.mk (x.1, x.2, x.2)
  map_one' := rfl
  map_mul' x y := by rw [← QuotientGroup.mk_mul]; rfl

lemma f1_le : N1 ≤ f1.ker := by
  apply Subgroup.normalClosure_le_normal
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  show (QuotientGroup.mk ((-1 : Spin3), (-1 : Circle), (-1 : Circle)) : G5) = 1
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure rfl

noncomputable def Gm : G5 →* G4 := QuotientGroup.lift N2 g0 g0_le

noncomputable def F1 : ((Spin3 × Circle) ⧸ N1) →* G5 := QuotientGroup.lift N1 f1 f1_le

noncomputable def Finv (y : G4) : G5 :=
  F1 y.1 * (QuotientGroup.mk ((1 : Spin3), (1 : Circle), y.2) : G5)

lemma Finv_mk (p : Spin3 × Circle) (t : Circle) :
    Finv ((QuotientGroup.mk p : (Spin3 × Circle) ⧸ N1), t) =
      (QuotientGroup.mk (p.1, p.2, p.2 * t) : G5) := by
  unfold Finv F1
  rw [QuotientGroup.lift_mk]
  show (QuotientGroup.mk (p.1, p.2, p.2) : G5) * QuotientGroup.mk ((1 : Spin3), (1 : Circle), t) = _
  rw [← QuotientGroup.mk_mul]
  simp

lemma left_inv' : Function.LeftInverse Finv Gm := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H z =>
    obtain ⟨g, s, u⟩ := z
    unfold Gm
    rw [QuotientGroup.lift_mk]
    show Finv ((QuotientGroup.mk (g, s) : (Spin3 × Circle) ⧸ N1), u * s⁻¹) = _
    rw [Finv_mk]
    congr 2
    simp

lemma right_inv' : Function.RightInverse Finv Gm := by
  intro y
  obtain ⟨q, t⟩ := y
  induction q using QuotientGroup.induction_on with
  | H p =>
    rw [Finv_mk]
    unfold Gm
    rw [QuotientGroup.lift_mk]
    show ((QuotientGroup.mk (p.1, p.2) : (Spin3 × Circle) ⧸ N1), p.2 * t * p.2⁻¹) = _
    refine Prod.ext ?_ ?_
    · rfl
    · show p.2 * t * p.2⁻¹ = t
      rw [mul_comm p.2 t, mul_assoc, mul_inv_cancel, mul_one]

noncomputable def e : G5 ≃ₜ* G4 where
  toFun := Gm
  invFun := Finv
  left_inv := left_inv'
  right_inv := right_inv'
  map_mul' := Gm.map_mul
  continuous_toFun := by
    rw [(QuotientGroup.isQuotientMap_mk N2).continuous_iff]
    have : (Gm ∘ (QuotientGroup.mk : Spin3 × Circle × Circle → G5)) = fun x =>
        ((QuotientGroup.mk (x.1, x.2.1) : (Spin3 × Circle) ⧸ N1), x.2.2 * x.2.1⁻¹) := by
      funext x; rfl
    rw [this]
    fun_prop
  continuous_invFun := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    have : (Finv ∘ Prod.map (QuotientGroup.mk : Spin3 × Circle → (Spin3 × Circle) ⧸ N1)
        (id : Circle → Circle)) = fun x =>
        (QuotientGroup.mk (x.1.1, x.1.2, x.1.2 * x.2) : G5) := by
      funext x; exact Finv_mk x.1 x.2
    rw [this]
    fun_prop

end OMA.P_mo_489474

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489474.main) :=
  fun h => h.false OMA.P_mo_489474.e.symm
