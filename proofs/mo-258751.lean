import OMAStatements.S_mo_258751

open OMA.S_mo_258751

namespace OMA.P_mo_258751

def N : SU2 :=
  ⟨!![(-1 : ℂ), 0; 0, -1], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · simp [Matrix.det_fin_two]⟩

noncomputable def G : SU2 :=
  ⟨!![(⟨1/2, 1/2⟩ : ℂ), ⟨1/2, 1/2⟩; ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff] <;> norm_num
    · simp [Matrix.det_fin_two, Complex.ext_iff] <;> norm_num⟩

lemma NN : N * N = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]

lemma N_ne : N ≠ 1 := by
  intro h
  have := congrArg (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp [N] at this
  norm_num at this

lemma GA : G * A = X * G := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G, A, X, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

def psiF : QuaternionGroup 2 → SU2
  | QuaternionGroup.a _ => 1
  | QuaternionGroup.xa _ => N

def psi : QuaternionGroup 2 →* SU2 where
  toFun := psiF
  map_one' := rfl
  map_mul' := by
    intro x y
    cases x <;> cases y <;> simp [psiF, NN]

end OMA.P_mo_258751

open OMA.P_mo_258751 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258751.main) := by
  intro h
  obtain ⟨φ, -, hφ⟩ := h psi
  have hA : φ A = 1 := by
    have := hφ (QuaternionGroup.a 1)
    have h1 : (1 : ZMod (2 * 2)).val = 1 := rfl
    simp only [iota, h1, pow_one] at this
    exact this.symm
  have hX : φ X = N := by
    have := hφ (QuaternionGroup.xa 0)
    simp only [iota, ZMod.val_zero, pow_zero, mul_one] at this
    exact this.symm
  have := congrArg φ GA
  rw [map_mul, map_mul, hA, hX, mul_one] at this
  apply N_ne
  have h2 : N * φ G = 1 * φ G := by rw [← this, one_mul]
  exact mul_right_cancel h2
