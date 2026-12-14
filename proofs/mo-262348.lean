import OMAStatements.S_mo_262348
import Mathlib

open OMA.S_mo_262348

theorem OMA262348.nilsq (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det = 1) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hMv : M.mulVec v = v) : (M - 1) * (M - 1) = 0 := by
  rw [Matrix.det_fin_two] at hdet
  have e0 := congrFun hMv 0
  have e1 := congrFun hMv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  have hdN : (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 = 0 := by
    by_contra hne
    apply hv
    funext i
    fin_cases i
    · have : ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) * v 0 = 0 := by
        linear_combination (M 1 1 - 1) * e0 - M 0 1 * e1
      exact (mul_eq_zero.mp this).resolve_left hne
    · have : ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) * v 1 = 0 := by
        linear_combination (M 0 0 - 1) * e1 - M 1 0 * e0
      exact (mul_eq_zero.mp this).resolve_left hne
  have htr : M 0 0 + M 1 1 = 2 := by linear_combination hdet - hdN
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply] <;>
    first
    | linear_combination M 0 0 * htr - hdet
    | linear_combination M 0 1 * htr
    | linear_combination M 1 0 * htr
    | linear_combination M 1 1 * htr - hdet

theorem OMA262348.pow_formula (M : Matrix (Fin 2) (Fin 2) ℂ) (hN : (M - 1) * (M - 1) = 0) (n : ℕ) :
    M ^ n = 1 + (n : ℂ) • (M - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have : (1 + (k : ℂ) • (M - 1)) * M = (1 + (k : ℂ) • (M - 1)) * (1 + (M - 1)) := by
      congr 1; abel
    rw [this, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hN, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul]
    abel

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  intro G hfin hne
  rintro ⟨S, hS, hcl⟩
  obtain ⟨s, hsS⟩ : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Subgroup.closure_empty] at hcl
    exact hne hcl.symm
  have hsG : s ∈ G := hcl ▸ Subgroup.subset_closure hsS
  obtain ⟨hs1, v, hv, hsv⟩ := hS s hsS
  have hN := OMA262348.nilsq (s : Matrix (Fin 2) (Fin 2) ℂ) s.2 v hv hsv
  have hfo : IsOfFinOrder (⟨s, hsG⟩ : G) := isOfFinOrder_of_finite _
  obtain ⟨k, hk, hpow⟩ := hfo.exists_pow_eq_one
  have hpow' : s ^ k = 1 := by
    have := congrArg Subtype.val hpow
    simpa using this
  have hmat := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ)) hpow'
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] at hmat
  rw [OMA262348.pow_formula _ hN k] at hmat
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hz : (k : ℂ) • ((s : Matrix (Fin 2) (Fin 2) ℂ) - 1) = 0 := by
    have := congrArg (fun X => X - 1) hmat
    simpa using this
  rw [smul_eq_zero] at hz
  rcases hz with hz | hz
  · exact hk0 hz
  · apply hs1
    ext i j
    have := congrFun (congrFun hz i) j
    simp only [Matrix.sub_apply, Matrix.zero_apply] at this
    simpa [sub_eq_zero] using this