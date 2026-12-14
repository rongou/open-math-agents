import OMAStatements.S_mo_418225
open Matrix

namespace OMA.S_mo_418225
private theorem soCompact : IsCompact (G : Set M) := by
  have box : IsCompact {g : M | ∀ i j, g i j ∈ Set.Icc (-1 : ℝ) 1} := isCompact_pi_infinite fun i => isCompact_pi_infinite fun j => isCompact_Icc
  apply box.of_isClosed_subset
  · change IsClosed {g : M | g ∈ specialOrthogonalGroup (Fin 3) ℝ}
    simp only [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, Set.ofPred_and]
    exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)
  · intro g hg i j
    have h := ((mem_orthogonalGroup_iff (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hg).1)
    have he := congrFun (congrFun h i) i
    simp only [mul_apply, transpose_apply, one_apply_eq] at he
    have hle := Finset.single_le_sum (f := fun k => g i k * g i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [he] at hle
    constructor <;> nlinarith [abs_le_one_iff_mul_self_le_one.mpr hle]
end OMA.S_mo_418225

open OMA.S_mo_418225

theorem OMA.solution : type_of% @OMA.S_mo_418225.main := by
  let x : M := !![0,-1,0;1,0,0;0,0,0]
  let d : M := !![1,0,0;0,-1,0;0,0,-1]
  have hx : x.transpose = -x := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [x, of_apply]
  have dt : d.transpose = d := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [d, of_apply]
  have dd : d * d = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [d, mul_apply, Fin.sum_univ_three, of_apply, cons_val_two, vecHead, vecTail]
  have hd : d ∈ G := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff, dt]
    refine ⟨dd, ?_⟩
    norm_num [d, det_fin_three, of_apply, cons_val_two, vecHead, vecTail]
  have dx : d * x * d.transpose = -x := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [d, x, mul_apply, Fin.sum_univ_three, of_apply, cons_val_two, vecHead, vecTail]
  have ne : x ≠ -x := by
    intro h
    have hh := congrFun (congrFun h 0) 1
    norm_num [x, of_apply] at hh
  have mem : x ∈ orbit x := ⟨1, G.one_mem, by simp⟩
  have negmem : -x ∈ orbit x := ⟨d, hd, dx⟩
  refine ⟨x, d, hx, (soCompact.image ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose)).isClosed, hd, dd, ⟨x, hx, by rw [dx]; exact ne.symm⟩, ?_⟩
  intro θ hθ
  rcases hθ with rfl | h
  · refine ⟨(x,0), (-x,0), ?_, ?_, ?_, by simp, by simp⟩
    · simpa [represents, hx] using mem
    · simpa [represents, hx] using negmem
    · exact fun e => ne (congrArg Prod.fst e)
  · obtain rfl := Set.mem_singleton_iff.mp h
    refine ⟨(0,x), (0,-x), ?_, ?_, ?_, by simp, by simp⟩
    · simpa [represents, hx, dx] using mem
    · simpa [represents, hx, dx] using negmem
    · exact fun e => ne (congrArg Prod.snd e)
