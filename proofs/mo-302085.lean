import OMAStatements.S_mo_302085

namespace OMA.X_mo_302085
open Matrix OMA.S_mo_302085

def r2 : Quad := ⟨0, 1⟩

def G1 : Matrix I₂ I₂ Quad := !![1, 1; 0, 1]
def G2 : Matrix I₂ I₂ Quad := !![1, 0; 1, 1]
def G3 : Matrix I₂ I₂ Quad := !![1, r2; 0, 1]

theorem d1 : G1.det = 1 := by simp [G1, det_fin_two]
theorem d2 : G2.det = 1 := by simp [G2, det_fin_two]
theorem d3 : G3.det = 1 := by simp [G3, det_fin_two]

end OMA.X_mo_302085

open Matrix OMA.S_mo_302085 OMA.X_mo_302085 in
theorem OMA.solution : type_of% @OMA.S_mo_302085.main := by
  intro M
  constructor
  · intro h
    have h1 := h G1 d1
    have h2 := h G2 d2
    have h3 := h G3 d3
    have e : ∀ (G : Matrix I₂ I₂ Quad), M * tau G = tau G * M → ∀ i j, (M * tau G) i j = (tau G * M) i j :=
      fun G hG i j => by rw [hG]
    have k1 := e _ h1
    have k2 := e _ h2
    have k3 := e _ h3
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, tau, fromBlocks,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, G1, G2, G3, r2, Sum.forall, Fin.forall_fin_two,
      and_assoc] at k1 k2 k3
    refine ⟨M (Sum.inl 0) (Sum.inl 0), M (Sum.inr 0) (Sum.inl 0), ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := k1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := k2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := k3
    clear h1 h2 h3 h e
    simp at *
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks, scal, diagonal] <;> linarith
  · rintro ⟨a, b, rfl⟩ G _
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, tau, fromBlocks, scal,
        diagonal_apply] <;> fin_cases i <;> fin_cases j <;> simp <;> ring
