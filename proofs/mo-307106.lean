import OMAStatements.S_mo_307106
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_307106.Pf
open OMA.S_mo_307106

theorem cyc3 (a0 a1 a2 : ℂ) (h : a0 + a1 + a2 = 0) :
    (a0 * (starRingEnd ℂ) a1).im = (a1 * (starRingEnd ℂ) a2).im ∧
    (a1 * (starRingEnd ℂ) a2).im = (a2 * (starRingEnd ℂ) a0).im := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at hr hi
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  constructor
  · have e1 : a2.re = -a0.re - a1.re := by linarith
    have e2 : a2.im = -a0.im - a1.im := by linarith
    rw [e1, e2]; ring
  · have e1 : a1.re = -a0.re - a2.re := by linarith
    have e2 : a1.im = -a0.im - a2.im := by linarith
    rw [e1, e2]; ring

theorem rowform (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) :
    J U i j k l = ((U i k * (starRingEnd ℂ) (U j k)) *
      (starRingEnd ℂ) (U i l * (starRingEnd ℂ) (U j l))).im := by
  unfold J; congr 1; simp only [map_mul, Complex.conj_conj]; ring

theorem colform (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) :
    J U i j k l = ((U i k * (starRingEnd ℂ) (U i l)) *
      (starRingEnd ℂ) (U j k * (starRingEnd ℂ) (U j l))).im := by
  unfold J; congr 1; simp only [map_mul, Complex.conj_conj]; ring

theorem ar (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) : J U j i k l = -J U i j k l := by
  unfold J; rw [← Complex.conj_im]; congr 1; simp only [map_mul, Complex.conj_conj]; ring

theorem ac (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) : J U i j l k = -J U i j k l := by
  unfold J; rw [← Complex.conj_im]; congr 1; simp only [map_mul, Complex.conj_conj]; ring

theorem rowcyc (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (i j : Fin 3) (hij : i ≠ j) : J U i j 0 1 = J U i j 1 2 ∧ J U i j 1 2 = J U i j 2 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_ne hij] at h
  simp only [Matrix.star_apply, RCLike.star_def] at h
  rw [rowform, rowform, rowform]
  exact cyc3 _ _ _ h

theorem colcyc (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (k l : Fin 3) (hkl : k ≠ l) : J U 0 1 k l = J U 1 2 k l ∧ J U 1 2 k l = J U 2 0 k l := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) l) k
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_ne (Ne.symm hkl)] at h
  simp only [Matrix.star_apply, RCLike.star_def] at h
  rw [colform, colform, colform]
  apply cyc3
  rw [← h]; ring

noncomputable def s (i j : Fin 3) : ℝ := if j = i + 1 then 1 else -1

theorem sv00 : s 0 0 = -1 := by
  unfold s; split_ifs with h
  · exact absurd h (by decide)
  · rfl

theorem sv01 : s 0 1 = 1 := by
  unfold s; split_ifs with h
  · rfl
  · exact absurd (by decide) h

theorem sv02 : s 0 2 = -1 := by
  unfold s; split_ifs with h
  · exact absurd h (by decide)
  · rfl

theorem sv10 : s 1 0 = -1 := by
  unfold s; split_ifs with h
  · exact absurd h (by decide)
  · rfl

theorem sv11 : s 1 1 = -1 := by
  unfold s; split_ifs with h
  · exact absurd h (by decide)
  · rfl

theorem sv12 : s 1 2 = 1 := by
  unfold s; split_ifs with h
  · rfl
  · exact absurd (by decide) h

theorem sv20 : s 2 0 = 1 := by
  unfold s; split_ifs with h
  · rfl
  · exact absurd (by decide) h

theorem sv21 : s 2 1 = -1 := by
  unfold s; split_ifs with h
  · exact absurd h (by decide)
  · rfl

theorem sv22 : s 2 2 = -1 := by
  unfold s; split_ifs with h
  · exact absurd h (by decide)
  · rfl

theorem key (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l) :
    J U i j k l = s i j * s k l * J U 0 1 0 1 := by
  have r0 := rowcyc U hU 0 1 (by decide)
  have r1 := rowcyc U hU 1 2 (by decide)
  have r2 := rowcyc U hU 2 0 (by decide)
  have c0 := colcyc U hU 0 1 (by decide)
  have e1 : J U 0 1 1 2 = J U 0 1 0 1 := r0.1.symm
  have e2 : J U 0 1 2 0 = J U 0 1 0 1 := (r0.1.trans r0.2).symm
  have e3 : J U 1 2 0 1 = J U 0 1 0 1 := c0.1.symm
  have e4 : J U 1 2 1 2 = J U 0 1 0 1 := (c0.1.trans r1.1).symm
  have e5 : J U 1 2 2 0 = J U 0 1 0 1 := (c0.1.trans (r1.1.trans r1.2)).symm
  have e6 : J U 2 0 0 1 = J U 0 1 0 1 := (c0.1.trans c0.2).symm
  have e7 : J U 2 0 1 2 = J U 0 1 0 1 := ((c0.1.trans c0.2).trans r2.1).symm
  have e8 : J U 2 0 2 0 = J U 0 1 0 1 := ((c0.1.trans c0.2).trans (r2.1.trans r2.2)).symm
  have f1 : ∀ k l, J U 1 0 k l = -J U 0 1 k l := fun k l => ar U 0 1 k l
  have f2 : ∀ k l, J U 2 1 k l = -J U 1 2 k l := fun k l => ar U 1 2 k l
  have f3 : ∀ k l, J U 0 2 k l = -J U 2 0 k l := fun k l => ar U 2 0 k l
  have g1 : ∀ i j, J U i j 1 0 = -J U i j 0 1 := fun i j => ac U i j 0 1
  have g2 : ∀ i j, J U i j 2 1 = -J U i j 1 2 := fun i j => ac U i j 1 2
  have g3 : ∀ i j, J U i j 0 2 = -J U i j 2 0 := fun i j => ac U i j 2 0
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl <;>
    rcases h3 k with rfl | rfl | rfl <;> rcases h3 l with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hkl
    | (simp only [sv00, sv01, sv02, sv10, sv11, sv12, sv20, sv21, sv22, f1, f2, f3, g1, g2, g3, e1, e2, e3, e4, e5,
          e6, e7, e8, neg_neg]
       norm_num)

theorem s_swap (i j : Fin 3) (h : i ≠ j) : s j i = -s i j := by
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl <;>
    first | exact absurd rfl h | (simp only [sv00, sv01, sv02, sv10, sv11, sv12, sv20, sv21, sv22] <;> norm_num)

theorem s_tr (i j t : Fin 3) : s (i + t) (j + t) = s i j := by
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl <;>
    rcases h3 t with rfl | rfl | rfl <;> rfl

theorem full : type_of% @OMA.S_mo_307106.main := by
  intro U hU i j k l hij hkl
  have hji : j ≠ i := Ne.symm hij
  have hlk : l ≠ k := Ne.symm hkl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [key U hU j i k l hji hkl, key U hU i j k l hij hkl, s_swap i j hij]; ring
  · rw [key U hU i j l k hij hlk, key U hU i j k l hij hkl, s_swap k l hkl]; ring
  · rw [key U hU k l i j hkl hij, key U hU i j k l hij hkl]; ring
  · intro t
    rw [key U hU (i + t) (j + t) k l (by simpa using hij) hkl, key U hU i j k l hij hkl, s_tr]
  · intro t
    rw [key U hU i j (k + t) (l + t) hij (by simpa using hkl), key U hU i j k l hij hkl, s_tr]

end OMA.S_mo_307106.Pf

theorem OMA.solution : type_of% @OMA.S_mo_307106.main := OMA.S_mo_307106.Pf.full
