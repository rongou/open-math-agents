import OMAStatements.S_mo_404215
import Mathlib.GroupTheory.GroupAction.ConjAct

open OMA.S_mo_404215

namespace OMA.P_mo_404215

theorem inn_normal (K : Type) [Group K] : (innSubgroup K).Normal where
  conj_mem f hf a := by
    obtain ⟨k, rfl⟩ := MonoidHom.mem_range.mp hf
    apply MonoidHom.mem_range.mpr
    refine ⟨a k, MulEquiv.ext fun x => ?_⟩
    simp only [MulAut.mul_apply, MulAut.conj_apply, MulEquiv.map_mul,
      map_inv, MulAut.apply_inv_self]

theorem conjOn_eq {G : Type} [Group G] (N : Subgroup G) [N.Normal] (g : G) :
    conjOn N g = MulAut.conjNormal g := by
  exact MulEquiv.ext fun x => Subtype.ext (MulAut.conjNormal_apply g x).symm

end OMA.P_mo_404215

open OMA.P_mo_404215

theorem OMA.solution : type_of% @OMA.S_mo_404215.main := by
  intro G _ N _ h
  letI : (innSubgroup N).Normal := inn_normal N
  refine ⟨inferInstance, ?_⟩
  intro g₁ g₂ h₁ h₂
  have hs := Subgroup.sq_mem_of_index_two h g₁
  have hd : g₁⁻¹ * g₂ ∈ N := by
    rw [Subgroup.mul_mem_iff_of_index_two h, Subgroup.inv_mem_iff]
    exact ⟨fun hx => (h₁ hx).elim, fun hx => (h₂ hx).elim⟩
  let f : G →* MulAut N ⧸ innSubgroup N :=
    (QuotientGroup.mk' (innSubgroup N)).comp MulAut.conjNormal
  have trivial_on_N (g : G) (hg : g ∈ N) : f g = 1 := by
    change QuotientGroup.mk (MulAut.conjNormal g : MulAut N) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact MonoidHom.mem_range.mpr ⟨⟨g, hg⟩, MulAut.conjNormal_val.symm⟩
  refine ⟨hs, hd, ?_, ?_⟩ <;> simp only [conjOn_eq]
  · change f g₁ = f g₂
    have he := trivial_on_N _ hd
    rw [map_mul, map_inv] at he
    calc
      f g₁ = f g₁ * ((f g₁)⁻¹ * f g₂) := by rw [he, mul_one]
      _ = f g₂ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  · change f g₁ ^ 2 = 1
    rw [← map_pow]
    exact trivial_on_N _ hs
