import OMAStatements.S_mo_331142

open scoped MatrixGroups
open Matrix OMA.S_mo_331142 in
theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  have hmul : ∀ A B : SL(2,k), block (A*B) = block A * block B := by
    intro A B
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [block, Matrix.mul_apply, Fin.sum_univ_succ]
  have hone : block (1 : SL(2,k)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block]
  have rmul : ∀ x y : k, root (x + y) = root x * root y := by
    intro x y
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [root, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]
  have rzero : root (0 : k) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [root]
  let i : SL(2, k) →* SL(3, k) :=
    { toFun := block, map_one' := hone, map_mul' := hmul }
  let u : Multiplicative k →* SL(3, k) :=
    { toFun := fun x => root (Multiplicative.toAdd x), map_one' := rzero,
      map_mul' := fun x y => rmul _ _ }
  refine ⟨i, u, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro A B h
    have h' : block A = block B := h
    ext a b
    have := congrArg (fun M : SL(3,k) => (M : Matrix (Fin 3) (Fin 3) k)
      (if a = 0 then 0 else 2) (if b = 0 then 0 else 2)) h'
    fin_cases a <;> fin_cases b <;> simpa [block] using this
  · intro x y h
    have h' : root (Multiplicative.toAdd x) = root (Multiplicative.toAdd y) := h
    have := congrArg (fun M : SL(3,k) => (M : Matrix (Fin 3) (Fin 3) k) 0 2) h'
    simpa [root] using this
  · intro M
    have hU : ∀ N : SL(3,k), upper k * N * (upper k)⁻¹ = M ↔ upper k * N = M * upper k := by
      intro N
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [h]; group
    constructor
    · rintro ⟨⟨A, rfl⟩, ⟨B, hB⟩⟩
      rw [hU] at hB
      have hB' : upper k * block B = block A * upper k := hB
      have e : ∀ a b, ((upper k * block B : SL(3,k)) : Matrix (Fin 3) (Fin 3) k) a b
          = ((block A * upper k : SL(3,k)) : Matrix (Fin 3) (Fin 3) k) a b := by
        intro a b; rw [hB']
      have e00 := e 0 1
      have e20 := e 2 1
      have e01 := e 1 0
      have e12 := e 1 2
      have e02 := e 0 2
      have e22 := e 2 2
      simp only [Matrix.SpecialLinearGroup.coe_mul] at e00 e20 e01 e12 e02 e22
      simp [upper, block, Matrix.mul_apply, Fin.sum_univ_succ] at e00 e20 e01 e12 e02 e22
      have h11 : (A : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := e22.symm.trans e12
      refine ⟨Multiplicative.ofAdd (A 0 1), ?_⟩
      show root _ = block A
      ext a b
      fin_cases a <;> fin_cases b <;> simp [root, block, ← e00, ← e20, h11]
    · rintro ⟨x, rfl⟩
      refine ⟨⟨⟨!![1, Multiplicative.toAdd x; 0, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩,
        ⟨⟨!![1, Multiplicative.toAdd x; 0, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩⟩
      · show block _ = root _
        ext a b
        fin_cases a <;> fin_cases b <;> simp [root, block]
      · rw [hU]
        show _ * block _ = root _ * _
        ext a b
        simp only [Matrix.SpecialLinearGroup.coe_mul]
        fin_cases a <;> fin_cases b <;>
          simp [root, block, upper, Matrix.mul_apply, Fin.sum_univ_succ]
