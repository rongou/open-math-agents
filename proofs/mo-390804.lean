import OMAStatements.S_mo_390804
import Mathlib

open OMA.S_mo_390804

namespace OMA.P_mo_390804

lemma diagonal {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (u : FreeGroup (Fin 2)) :
    (u, u) ∈ (mikhailovaHom R).range := by
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨1, map_one _⟩
  | of i =>
    refine ⟨FreeGroup.of ⟨i.val, by omega⟩, ?_⟩
    simp [mikhailovaHom, mikhailovaGen, i.isLt]
  | inv_of i ih => exact (mikhailovaHom R).range.inv_mem ih
  | mul x y hx hy => exact (mikhailovaHom R).range.mul_mem hx hy

lemma relator {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (i : Fin m) :
    (1, R i) ∈ (mikhailovaHom R).range := by
  refine ⟨FreeGroup.of ⟨2 + i.val, by omega⟩, ?_⟩
  simp [mikhailovaHom, mikhailovaGen] <;> omega

lemma fiber {m : Nat} (R : Fin m → FreeGroup (Fin 2)) (u v : FreeGroup (Fin 2)) :
    (∃ g, mikhailovaHom R g = (u,v)) ↔
      u⁻¹ * v ∈ Subgroup.normalClosure (Set.range R) := by
  let N := Subgroup.normalClosure (Set.range R)
  let q := QuotientGroup.mk' N
  let f := mikhailovaHom R
  have heq : q.comp ((MonoidHom.fst _ _).comp f) =
      q.comp ((MonoidHom.snd _ _).comp f) := by
    apply FreeGroup.ext_hom
    intro i
    change q (f (FreeGroup.of i)).1 = q (f (FreeGroup.of i)).2
    unfold f mikhailovaHom
    rw [FreeGroup.lift_apply_of]
    unfold mikhailovaGen
    split
    · rfl
    · simp only [map_one]
      symm
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨_, rfl⟩)
  constructor
  · rintro ⟨g, hg⟩
    have h := DFunLike.congr_fun heq g
    change q (f g).1 = q (f g).2 at h
    change f g = (u,v) at hg
    rw [hg] at h
    apply (QuotientGroup.eq_one_iff _).1
    change q (u⁻¹ * v) = 1
    rw [map_mul, map_inv, h]
    simp
  · intro h
    let K : Subgroup (FreeGroup (Fin 2)) :=
      { carrier := {w | (1,w) ∈ f.range}
        one_mem' := f.range.one_mem
        mul_mem' := by
          intro a b ha hb
          simpa using f.range.mul_mem ha hb
        inv_mem' := by
          intro a ha
          simpa using f.range.inv_mem ha }
    letI : K.Normal := ⟨by
      intro n hn g
      change (1,n) ∈ f.range at hn
      change (1, g * n * g⁻¹) ∈ f.range
      have hg := diagonal R g
      have hh := f.range.mul_mem (f.range.mul_mem hg hn) (f.range.inv_mem hg)
      simpa using hh⟩
    have hNK : N ≤ K := Subgroup.normalClosure_le_normal (by
      rintro _ ⟨i, rfl⟩
      exact relator R i)
    have hw : (1, u⁻¹ * v) ∈ f.range := hNK h
    have hh := f.range.mul_mem (diagonal R u) hw
    apply MonoidHom.mem_range.mp
    simpa using hh

lemma a_not_mem : FreeGroup.of (0 : Fin 2) ∉
    Subgroup.normalClosure (Set.range commRelator) := by
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  have h : Subgroup.normalClosure (Set.range commRelator) ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    change f (commRelator i) = 1
    simp [commRelator, f, mul_assoc]
  intro ha
  have hh := h ha
  change f (FreeGroup.of 0) = 1 at hh
  simp only [f, FreeGroup.lift_apply_of] at hh
  exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) hh

end OMA.P_mo_390804

open OMA.P_mo_390804

theorem OMA.solution : type_of% @OMA.S_mo_390804.main := by
  refine ⟨fun m => ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩, fun m R => fiber R, ?_, ?_⟩
  · intro m R
    have hw (w : FreeGroup (Fin 2)) := fiber R 1 w
    simp only [inv_one, one_mul] at hw
    refine ⟨hw, fun u v => (fiber R u v).trans (hw _).symm, ?_⟩
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨fun w => d (1,w), fun w => (hd _).trans (hw w)⟩
    · rintro ⟨d, hd⟩
      refine ⟨fun h => d (h.1⁻¹ * h.2), ?_⟩
      rintro ⟨u,v⟩
      exact (hd _).trans (fiber R u v).symm
  · refine ⟨relator commRelator 0, ?_, ?_⟩
    · refine ⟨(FreeGroup.of 2)⁻¹ * FreeGroup.of 0, ?_⟩
      simp [mikhailovaHom, mikhailovaGen, commRelator, mul_assoc]
    · intro h
      have hw := (fiber commRelator 1 (FreeGroup.of 0)).mp h
      simp only [inv_one, one_mul] at hw
      exact a_not_mem hw
