import OMAStatements.S_mo_222430
import Mathlib
open NumberField OMA.S_mo_222430

private noncomputable def conjugation : C ≃ₐ[ℚ] C := by
  let c := Complex.conjAe.restrictScalars ℚ
  let f : C → C := fun x => ⟨c x.val, (show IsIntegral ℚ x.val from x.property).map c.toAlgHom⟩
  exact { toFun := f, invFun := f, left_inv := fun x => Subtype.ext (Complex.conj_conj _), right_inv := fun x => Subtype.ext (Complex.conj_conj _), map_mul' := fun x y => Subtype.ext (map_mul c _ _), map_add' := fun x y => Subtype.ext (map_add c _ _), commutes' := fun r => Subtype.ext (c.commutes r) }

theorem OMA.solution : type_of% @OMA.S_mo_222430.main := by
  have hi : Complex.I ∈ algebraicClosure ℚ ℂ := by
    exact Complex.isIntegral_rat_I
  let i : C := ⟨_,hi⟩
  have hg : conjugation ≠ 1 := by
    intro he
    have hh := congrArg (fun f : C ≃ₐ[ℚ] C => ((f i : C) : ℂ)) he
    change starRingEnd ℂ Complex.I = Complex.I at hh
    norm_num at hh
    have := congrArg Complex.im hh
    norm_num at this
  refine ⟨conjugation,hg,?_⟩
  intro K _ _ h x
  have hk : Module.finrank ℚ K = 1 := by
    have hp := Module.finrank_pos (R := ℚ) (M := K)
    by_contra ht
    have hd := NumberField.abs_discr_gt_two (K := K) (by omega)
    rcases Int.isUnit_iff.mp h with h | h <;> norm_num [h] at hd
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).mp hk x
  rw [← hr]
  simp
