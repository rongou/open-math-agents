import OMAStatements.S_mo_302657
import Mathlib

-- Problem: mo-302657
-- Upstream: https://mathoverflow.net/questions/302657
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_302657

open OMA.S_mo_302657

private theorem chartOfPositive {m n : ℕ} (Z : Lifts m n) (hZ : Positive Z) :
    AdmitsChart Z := by
  classical
  let first := Fin.castLEOrderEmb hZ.1
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Z.submatrix first id
  let rowDet (k : Fin (m + 1)) :=
    Matrix.detRowAlternating.toMultilinearMap.toLinearMap A k
  have rowDet_apply (k : Fin (m + 1)) (v : Fin (m + 1) → ℝ) :
      rowDet k v = (A.updateRow k v).det := rfl
  have onFirst (k l : Fin (m + 1)) :
      rowDet k (Z (first l)) = if k = l then A.det else 0 := by
    rw [rowDet_apply]
    change (A.updateRow k (A l)).det = _
    split_ifs with h
    · subst l
      rw [Matrix.updateRow_eq_self]
    · exact Matrix.det_updateRow_eq_zero (Ne.symm h)
  let g := ∑ k, rowDet k
  have gFirst (l : Fin (m + 1)) : 0 < g (Z (first l)) := by
    simpa [g, LinearMap.sum_apply, onFirst] using hZ.2 first
  let d := rowDet (Fin.last m)
  have dZero (i : Fin n) (hi : i.val < m) : d (Z i) = 0 := by
    let l : Fin (m + 1) := ⟨i.val, by omega⟩
    have hl : first l = i := rfl
    have hne : Fin.last m ≠ l := by
      intro he
      have hv := congrArg Fin.val he
      change m = i.val at hv
      omega
    rw [← hl]
    simp [d, onFirst, hne]
  have dPos (i : Fin n) (hi : m ≤ i.val) : 0 < d (Z i) := by
    let extend (k : Fin (m + 1)) : Fin n :=
      if k.val < m then first k else i
    have extendMono : StrictMono extend := by
      intro k l hkl
      have hkl' : k.val < l.val := hkl
      have hl := l.isLt
      have hk : k.val < m := by omega
      by_cases h : l.val < m
      · simpa only [extend, if_pos hk, if_pos h] using first.strictMono hkl
      · simpa only [extend, if_pos hk, if_neg h] using
          (show first k < i from by
            change k.val < i.val
            omega)
    let e := OrderEmbedding.ofStrictMono extend extendMono
    have he : A.updateRow (Fin.last m) (Z i) = Z.submatrix e id := by
      ext k j
      by_cases hk : k = Fin.last m
      · subst k
        simp [e, extend]
      · have hk' : k.val < m := by
          have hle := k.isLt
          have hne : k.val ≠ m := fun h => hk (Fin.ext h)
          omega
        simp [A, e, extend, hk', Matrix.updateRow_ne hk]
    rw [show d (Z i) = (A.updateRow (Fin.last m) (Z i)).det from rowDet_apply _ _, he]
    exact hZ.2 e
  let bound (i : Fin n) : ℝ := |g (Z i)| / |d (Z i)|
  let K : ℝ := 1 + ∑ i, bound i
  have hbound (i : Fin n) : bound i < K := by
    have hs : bound i ≤ ∑ j, bound j :=
      Finset.single_le_sum (f := bound) (fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ i)
    dsimp [K]
    linarith
  refine ⟨g + K • d, fun i => ?_⟩
  change 0 < g (Z i) + K * d (Z i)
  by_cases hi : i.val < m
  · let l : Fin (m + 1) := ⟨i.val, by omega⟩
    have hl : first l = i := rfl
    rw [dZero i hi, mul_zero, add_zero, ← hl]
    exact gFirst l
  · have hd := dPos i (Nat.le_of_not_gt hi)
    have hlt : |g (Z i)| < K * d (Z i) := by
      apply (div_lt_iff₀ hd).mp
      simpa [bound, abs_of_pos hd] using hbound i
    linarith [neg_abs_le (g (Z i))]

private theorem convexOfCyclic {m n : ℕ} (Z : Lifts m n) (hZ : Cyclic Z) :
    ConvexProjective Z := by
  obtain ⟨hv, order, scale, hs, hp⟩ := hZ
  obtain ⟨f, hf⟩ := chartOfPositive _ hp
  refine ⟨hv, f, fun i => ?_⟩
  have h := hf (order.symm i)
  rw [map_smul, Equiv.apply_symm_apply, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left (hs _)).mp h

private def pyramid : Lifts 3 5 :=
  !![1, 0, 0, 0;
     1, 1, 0, 0;
     1, 0, 1, 0;
     1, 1, 1, 0;
     1, 0, 0, 1]

private theorem pyramidConvex : ConvexProjective pyramid := by
  constructor
  · intro i c hc hc0 he
    have coordinate (j : Fin 4) :
        (∑ k : Fin 5, c k * pyramid k j) = pyramid i j := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he j
    have h₀ := coordinate 0
    have h₁ := coordinate 1
    have h₂ := coordinate 2
    have h₃ := coordinate 3
    have hc₀ := hc 0
    have hc₁ := hc 1
    have hc₂ := hc 2
    have hc₃ := hc 3
    have hc₄ := hc 4
    fin_cases i
    all_goals
      first
      | change c 0 = 0 at hc0
      | change c 1 = 0 at hc0
      | change c 2 = 0 at hc0
      | change c 3 = 0 at hc0
      | change c 4 = 0 at hc0
      norm_num [Fin.sum_univ_five, pyramid, Matrix.cons_val', Matrix.vecHead, Matrix.vecTail,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at h₀ h₁ h₂ h₃
      linarith
  · refine ⟨LinearMap.proj 0, fun i => ?_⟩
    fin_cases i <;> change (0 : ℝ) < 1 <;> exact zero_lt_one

private theorem pyramidFull : ∃ e : Fin 4 ↪o Fin 5, (pyramid.submatrix e id).det ≠ 0 := by
  let e : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb 3
  refine ⟨e, ?_⟩
  have hA : pyramid.submatrix e id =
      (!![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1] :
        Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hA, Matrix.det_of_isLowerTriangular]
  · norm_num [Fin.prod_univ_succ]
  · intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> (first | rfl | exact False.elim (not_lt_of_ge (by decide) h))

private theorem pyramidNotCyclic : ¬ Cyclic pyramid := by
  rintro ⟨_, order, scale, _, _, hp⟩
  let e : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb (order.symm 4)
  have hdet : (Matrix.submatrix ((fun i => scale i • pyramid (order i)) : Lifts 3 5) e id).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero 3
    intro i
    have hne : order (e i) ≠ 4 := by
      intro h
      have he : e i = order.symm 4 := (order.eq_symm_apply).2 h
      exact Fin.succAbove_ne _ _ he
    have hz (k : Fin 5) (hk : k ≠ 4) : pyramid k 3 = 0 := by
      fin_cases k <;> (first | rfl | exact (hk rfl).elim)
    change scale (e i) * pyramid (order (e i)) 3 = 0
    rw [hz _ hne, mul_zero]
  exact (ne_of_gt (hp e)) hdet

end OMA.Aux_mo_302657

theorem OMA.solution : type_of% @OMA.S_mo_302657.main := by
  exact ⟨fun Z => OMA.Aux_mo_302657.chartOfPositive Z,
    fun Z => OMA.Aux_mo_302657.convexOfCyclic Z,
    OMA.Aux_mo_302657.pyramid, OMA.Aux_mo_302657.pyramidConvex,
    OMA.Aux_mo_302657.pyramidFull, OMA.Aux_mo_302657.pyramidNotCyclic⟩
