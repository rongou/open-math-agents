import OMAStatements.S_mo_227711
import Mathlib

namespace OMA.P_mo_227711
open OMA.S_mo_227711

theorem card_signs (n : ℕ) : (signs n).card = 2 ^ n := by
  unfold signs; rw [Fintype.card_piFinset]; simp

theorem ent_inj (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (h : Set.InjOn M.mulVec (signs n)) :
    entropy M = n := by
  have hprob : ∀ y ∈ (signs n).image M.mulVec, prob M y = 1 / 2 ^ n := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    unfold prob
    have : (signs n).filter (fun w => M.mulVec w = M.mulVec v) = {v} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, he⟩; exact h hw hv he
      · rintro rfl; exact ⟨hv, rfl⟩
    rw [this]; simp
  unfold entropy
  rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 ^ n : ℝ) * Real.logb 2 (1 / 2 ^ n))
    (fun y hy => by rw [hprob y hy]), Finset.sum_const, Finset.card_image_of_injOn h, card_signs]
  have hl : Real.logb 2 (1 / 2 ^ n) = -n := by
    rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  rw [hl, nsmul_eq_mul]; push_cast; field_simp

def M5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,-1,-1,-1,1; -1,1,-1,-1,1; -1,-1,1,-1,1; -1,-1,-1,1,1; -1,1,1,1,-1]

theorem M5_card : ((signs 5).image M5.mulVec).card = (signs 5).card := by
  decide +kernel

theorem M5_ker : M5.mulVec ![1,1,1,1,2] = 0 := by decide +kernel

theorem M5_sign : IsSign M5 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [M5]

end OMA.P_mo_227711

open OMA.S_mo_227711 OMA.P_mo_227711 in
theorem OMA.solution : type_of% @OMA.S_mo_227711.main := by
  refine ⟨?_, M5, M5_sign, ?_, ?_⟩
  · intro n M _ hdet
    apply ent_inj
    intro v _ w _ hvw
    have h0 : M.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  · rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨![1,1,1,1,2], by decide +kernel, M5_ker⟩
  · rw [ent_inj 5 M5 (Finset.card_image_iff.mp M5_card)]; norm_num
