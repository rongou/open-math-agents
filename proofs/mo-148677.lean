import OMAStatements.S_mo_148677
open Finset

open Matrix

namespace OMA.P_mo_148677


lemma recover {F : Type} [Field F] {n : ℕ} (G : Matrix (Fin n) (Fin n) F) (hG : IsUnit G)
    (a : Fin n → F) : G⁻¹ *ᵥ (G *ᵥ a) = a := by
  obtain hd := (isUnit_iff_isUnit_det G).mp hG
  rw [mulVec_mulVec, nonsing_inv_mul G hd, one_mulVec]

end OMA.P_mo_148677

theorem OMA.solution : type_of% @OMA.S_mo_148677.main := by
  intro F _ n G hG
  refine ⟨fun i j k => ∑ m, G i m * G⁻¹ m j * G⁻¹ m k, ?_⟩
  intro a b i
  have ha := OMA.P_mo_148677.recover G hG a
  have hb := OMA.P_mo_148677.recover G hG b
  set x := G *ᵥ a
  set y := G *ᵥ b
  have key : (G *ᵥ (a * b)) i = ∑ m, G i m * ((G⁻¹ *ᵥ x) m * (G⁻¹ *ᵥ y) m) := by
    rw [ha, hb]
    simp [mulVec, dotProduct]
  rw [key]
  simp only [mulVec, dotProduct, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun m _ => by ring

