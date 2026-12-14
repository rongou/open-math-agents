import OMAStatements.S_mo_212440

open OMA.S_mo_212440

namespace OMA_Helpers

private lemma mul_mem_shiftedDiag_of_right {H : Type} [Ring H]
    (H_gr : ℕ × ℕ → AddSubgroup H) [SetLike.GradedMonoid H_gr]
    (i j q₂ : ℕ) {x y : H}
    (hx : x ∈ shiftedDiag H_gr i) (hy : y ∈ H_gr (q₂, q₂ + j)) :
    x * y ∈ shiftedDiag H_gr (i + j) := by
  let S : AddSubgroup H :=
    { carrier := {x | x * y ∈ shiftedDiag H_gr (i + j)}
      add_mem' := fun ha hb => by
        change (_ + _) * y ∈ shiftedDiag H_gr (i + j)
        rw [add_mul]
        exact (shiftedDiag H_gr (i + j)).add_mem ha hb
      zero_mem' := by
        change 0 * y ∈ shiftedDiag H_gr (i + j)
        rw [zero_mul]
        exact (shiftedDiag H_gr (i + j)).zero_mem
      neg_mem' := fun ha => by
        change (-_) * y ∈ shiftedDiag H_gr (i + j)
        rw [neg_mul]
        exact (shiftedDiag H_gr (i + j)).neg_mem ha }
  have hle : shiftedDiag H_gr i ≤ S := by
    refine iSup_le fun q₁ z hz => ?_
    change z * y ∈ shiftedDiag H_gr (i + j)
    have hmul : z * y ∈ H_gr ((q₁, q₁ + i) + (q₂, q₂ + j)) :=
      SetLike.GradedMul.mul_mem hz hy
    have heq : (q₁, q₁ + i) + (q₂, q₂ + j) = (q₁ + q₂, (q₁ + q₂) + (i + j)) := by
      ext <;> dsimp <;> omega
    rw [heq] at hmul
    exact le_iSup (fun q => H_gr (q, q + (i + j))) (q₁ + q₂) hmul
  exact hle hx

private lemma mul_mem_shiftedDiag {H : Type} [Ring H]
    (H_gr : ℕ × ℕ → AddSubgroup H) [SetLike.GradedMonoid H_gr]
    (i j : ℕ) {x y : H}
    (hx : x ∈ shiftedDiag H_gr i) (hy : y ∈ shiftedDiag H_gr j) :
    x * y ∈ shiftedDiag H_gr (i + j) := by
  let T : AddSubgroup H :=
    { carrier := {y | x * y ∈ shiftedDiag H_gr (i + j)}
      add_mem' := fun ha hb => by
        change x * (_ + _) ∈ shiftedDiag H_gr (i + j)
        rw [mul_add]
        exact (shiftedDiag H_gr (i + j)).add_mem ha hb
      zero_mem' := by
        change x * 0 ∈ shiftedDiag H_gr (i + j)
        rw [mul_zero]
        exact (shiftedDiag H_gr (i + j)).zero_mem
      neg_mem' := fun ha => by
        change x * (-_) ∈ shiftedDiag H_gr (i + j)
        rw [mul_neg]
        exact (shiftedDiag H_gr (i + j)).neg_mem ha }
  have hle : shiftedDiag H_gr j ≤ T :=
    iSup_le fun q₂ z hz => mul_mem_shiftedDiag_of_right H_gr i j q₂ hx hz
  exact hle hy

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_212440.main := by
  intro H _ H_gr _
  refine ⟨fun i j x y hx hy => OMA_Helpers.mul_mem_shiftedDiag H_gr i j hx hy, ?_, ?_⟩
  · refine ⟨{
      toAddSubgroup := shiftedDiag H_gr 0
      one_mem' := by
        have h1 : (1 : H) ∈ H_gr (0, 0) := SetLike.GradedOne.one_mem
        exact le_iSup (fun q => H_gr (q, q + 0)) 0 h1
      mul_mem' := fun hx hy => OMA_Helpers.mul_mem_shiftedDiag H_gr 0 0 hx hy
    }, rfl⟩
  · intro j a x ha hx
    constructor
    · simpa [zero_add] using OMA_Helpers.mul_mem_shiftedDiag H_gr 0 j ha hx
    · simpa [add_zero] using OMA_Helpers.mul_mem_shiftedDiag H_gr j 0 hx ha
