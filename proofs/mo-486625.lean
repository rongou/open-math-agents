import OMAStatements.S_mo_486625

-- Problem: Is $\bigotimes_{i=1}^l \mathsf{SO}(2) \rtimes S_l$ a maximal subgroup of $\mathsf{SO}(2^l)$?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_486625.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo486625

open Matrix

/-- The `l`-fold Kronecker product of `2 × 2` matrices. -/
def T {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
  Matrix.of fun i j => ∏ k : Fin l, A k (i k) (j k)

theorem T_apply {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin l → Fin 2) :
    T A i j = ∏ k : Fin l, A k (i k) (j k) := rfl

theorem T_mul {l : ℕ} (A B : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    T A * T B = T (fun k => A k * B k) := by
  ext i j
  simp only [Matrix.mul_apply, T_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]

theorem T_one {l : ℕ} : T (fun _ : Fin l => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext i j
  rw [T_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

theorem T_transpose {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (T A)ᵀ = T (fun k => (A k)ᵀ) := by
  ext i j
  simp [T_apply, Matrix.transpose_apply]

theorem T_smul {l : ℕ} (c : Fin l → ℝ) (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    T (fun k => c k • A k) = (∏ k, c k) • T A := by
  ext i j
  simp [T_apply, Finset.prod_mul_distrib]

/-- Rank-one exchange identity in the coordinate with value `0`. -/
theorem T_swap {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ)
    (i j i' j' m n m' n' : Fin l → Fin 2)
    (h0 : ∀ k : Fin l, k.val = 0 → m k = i' k ∧ n k = j' k ∧ m' k = i k ∧ n' k = j k)
    (h1 : ∀ k : Fin l, k.val ≠ 0 → m k = i k ∧ n k = j k ∧ m' k = i' k ∧ n' k = j' k) :
    T A i j * T A i' j' = T A m n * T A m' n' := by
  simp only [T_apply]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k.val = 0
  · obtain ⟨a, b, c, d⟩ := h0 k hk
    rw [a, b, c, d, mul_comm]
  · obtain ⟨a, b, c, d⟩ := h1 k hk
    rw [a, b, c, d]

theorem T_single {l : ℕ} (X : Matrix (Fin 2) (Fin 2) ℝ) (k0 : Fin l) (i j : Fin l → Fin 2)
    (h : ∀ k, k ≠ k0 → i k = j k) :
    T (fun k => if k = k0 then X else 1) i j = X (i k0) (j k0) := by
  rw [T_apply, Finset.prod_eq_single k0]
  · simp
  · intro k _ hk
    show (if k = k0 then X else 1) (i k) (j k) = 1
    rw [if_neg hk, h k hk, Matrix.one_apply_eq]
  · intro hk
    exact absurd (Finset.mem_univ k0) hk

/-- The square of an orthogonal matrix is special orthogonal. -/
theorem sq_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hV : V * Vᵀ = 1) :
    V * V ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · rw [Matrix.transpose_mul]
    calc V * V * (Vᵀ * Vᵀ) = V * (V * Vᵀ) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hV]
  · have h := congrArg Matrix.det hV
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    rw [Matrix.det_mul, h]

def sqSO {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hV : V * Vᵀ = 1) :
    Matrix.specialOrthogonalGroup ι ℝ := ⟨V * V, sq_mem V hV⟩

def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

noncomputable def Rm : Matrix (Fin 2) (Fin 2) ℝ := !![3/5, -4/5; 4/5, 3/5]

noncomputable def R2 : Matrix (Fin 2) (Fin 2) ℝ := !![-7/25, -24/25; 24/25, -7/25]

theorem Rm_orth : Rm * Rmᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rm, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem Rm_sq : Rm * Rm = R2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rm, R2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem J_sq : J * J = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

theorem J_transpose : Jᵀ = (-1 : ℝ) • J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

theorem J_comm (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) : J * A = A * J := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hA
  obtain ⟨h1, h2⟩ := hA
  rw [Matrix.det_fin_two] at h2
  have e00 := congrFun (congrFun h1 0) 0
  have e11 := congrFun (congrFun h1 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11
  have hs : (A 0 0 - A 1 1) ^ 2 + (A 0 1 + A 1 0) ^ 2 = 0 := by nlinarith
  have ha : (A 0 0 - A 1 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
  have hb : (A 0 1 + A 1 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
  have ha' : A 0 0 - A 1 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp ha
  have hb' : A 0 1 + A 1 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- The point of `{0,1}^(n+3)` with first three coordinates `a b c` and zeros after. -/
def pt {n : ℕ} (a b c : Fin 2) : Fin (n + 3) → Fin 2 :=
  fun k => if k.val = 0 then a else if k.val = 1 then b else if k.val = 2 then c else 0

def k0 {n : ℕ} : Fin (n + 3) := ⟨0, by omega⟩
def k1 {n : ℕ} : Fin (n + 3) := ⟨1, by omega⟩
def k2 {n : ℕ} : Fin (n + 3) := ⟨2, by omega⟩

/-- Sign pattern: `-1` exactly when the first two coordinates vanish. -/
noncomputable def dsign {n : ℕ} (i : Fin (n + 3) → Fin 2) : ℝ :=
  if i k0 = 0 ∧ i k1 = 0 then -1 else 1

theorem dsign_sq {n : ℕ} (i : Fin (n + 3) → Fin 2) : dsign i * dsign i = 1 := by
  unfold dsign
  split_ifs <;> norm_num

theorem dsign_prod {n : ℕ} : ∏ i : Fin (n + 3) → Fin 2, dsign i = 1 := by
  have hflip : ∀ x : Fin 2, x + 1 + 1 = x := by decide
  have hne : ∀ x : Fin 2, x + 1 ≠ x := by decide
  have h02 : (k0 : Fin (n + 3)) ≠ k2 := by simp [k0, k2, Fin.ext_iff]
  have h12 : (k1 : Fin (n + 3)) ≠ k2 := by simp [k1, k2, Fin.ext_iff]
  refine Finset.prod_involution (fun i _ => Function.update i k2 (i k2 + 1)) ?_ ?_ ?_ ?_
  · intro i _
    have : dsign (Function.update i k2 (i k2 + 1)) = dsign i := by
      simp [dsign, Function.update_of_ne h02, Function.update_of_ne h12]
    rw [this, dsign_sq]
  · intro i _ _ h
    have := congrFun h k2
    simp at this
  · intro i _
    exact Finset.mem_univ _
  · intro i _
    ext k
    by_cases hk : k = k2
    · subst hk
      simp [hflip]
    · simp [Function.update_of_ne hk]

noncomputable def gD (n : ℕ) : Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ :=
  ⟨Matrix.diagonal dsign, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      exact dsign_sq i
    · rw [Matrix.det_diagonal, dsign_prod]⟩

theorem gD_mul_self (n : ℕ) : gD n * gD n = 1 := by
  apply Subtype.ext
  change Matrix.diagonal dsign * Matrix.diagonal dsign = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact dsign_sq i

noncomputable def Bx {n : ℕ} : Fin (n + 3) → Matrix (Fin 2) (Fin 2) ℝ := fun k => if k = k0 then Rm else 1

theorem Bx_orth {n : ℕ} (k : Fin (n + 3)) : Bx k * (Bx k)ᵀ = 1 := by
  unfold Bx
  split_ifs
  · exact Rm_orth
  · simp

theorem TBx_orth {n : ℕ} : T (Bx (n := n)) * (T Bx)ᵀ = 1 := by
  rw [T_transpose, T_mul]
  simp only [Bx_orth]
  exact T_one

noncomputable def x0 (n : ℕ) : Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ :=
  sqSO (T Bx) TBx_orth

theorem x0_val (n : ℕ) :
    ((x0 n : Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ) :
      Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) =
      T (fun k => if k = k0 then R2 else 1) := by
  change T Bx * T Bx = _
  rw [T_mul]
  congr 1
  funext k
  unfold Bx
  split_ifs
  · exact Rm_sq
  · simp

theorem x0_mem (n : ℕ) : x0 n ∈ OMA.S_mo_486625.tensorSO2Set (n + 3) := by
  refine ⟨fun k => sqSO (Bx k) (Bx_orth k), ?_⟩
  change T Bx * T Bx = T (fun k => Bx k * Bx k)
  rw [T_mul]

theorem pt_ne {n : ℕ} (a b c a' b' c' : Fin 2) (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c') :
    (pt a b c : Fin (n + 3) → Fin 2) ≠ pt a' b' c' := by
  intro e
  have e0 := congrFun e k0
  have e1 := congrFun e k1
  have e2 := congrFun e k2
  simp [pt, k0, k1, k2] at e0 e1 e2
  tauto

/-- Conjugating `x0` by the sign matrix leaves the Kronecker torus. -/
theorem conj_not_mem (n : ℕ) :
    gD n * x0 n * gD n ∉ OMA.S_mo_486625.tensorSO2Set (n + 3) := by
  rintro ⟨A, hA⟩
  have hA' : Matrix.diagonal dsign * T (fun k => if k = k0 then R2 else 1) * Matrix.diagonal dsign
      = T (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [← x0_val]
    exact hA
  have hsw := T_swap (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ))
    (pt 0 0 0) (pt 1 0 0) (pt 0 1 0) (pt 0 1 0) (pt 0 0 0) (pt 0 0 0) (pt 0 1 0) (pt 1 1 0)
    (by intro k hk; simp [pt, hk]) (by intro k hk; simp [pt, hk])
  rw [← hA'] at hsw
  have hk : ∀ a b c a' : Fin 2, ∀ k : Fin (n + 3), k ≠ k0 →
      (pt a b c : Fin (n + 3) → Fin 2) k = pt a' b c k := by
    intro a b c a' k hk
    have : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [pt, this]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hsw
  rw [T_single R2 k0 _ _ (hk 0 0 0 1), T_single R2 k0 _ _ (hk 0 1 0 0),
    T_single R2 k0 _ _ (hk 0 0 0 0), T_single R2 k0 _ _ (hk 0 1 0 1)] at hsw
  simp [dsign, pt, k0, k1, R2] at hsw
  norm_num at hsw

def wJ {n : ℕ} : Fin (n + 3) → Matrix (Fin 2) (Fin 2) ℝ := fun k => if k.val < 3 then J else 1

def sgn {n : ℕ} : Fin (n + 3) → ℝ := fun k => if k.val < 3 then -1 else 1

theorem sgn_prod {n : ℕ} : ∏ k : Fin (n + 3), sgn k = -1 := by
  have h : ∀ x : Fin n, ¬ ((x : ℕ) + 1 + 1 + 1 < 3) := by
    intro x
    omega
  simp [sgn, Fin.prod_univ_succ, h]

def W (n : ℕ) : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ := T wJ

theorem W_sq (n : ℕ) : W n * W n = -1 := by
  unfold W
  rw [T_mul]
  have : (fun k : Fin (n + 3) => wJ k * wJ k) =
      fun k => sgn k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext k
    unfold wJ sgn
    split_ifs
    · exact J_sq
    · simp
  rw [this, T_smul, sgn_prod, T_one]
  simp

theorem W_transpose (n : ℕ) : (W n)ᵀ = -W n := by
  unfold W
  rw [T_transpose]
  have : (fun k : Fin (n + 3) => (wJ k)ᵀ) = fun k => sgn k • wJ k := by
    funext k
    unfold wJ sgn
    split_ifs
    · exact J_transpose
    · simp
  rw [this, T_smul, sgn_prod]
  simp

theorem W_comm (n : ℕ) (A : Fin (n + 3) → Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    W n * T (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) =
      T (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) * W n := by
  unfold W
  rw [T_mul, T_mul]
  congr 1
  funext k
  unfold wJ
  split_ifs
  · exact J_comm _ (A k).2
  · simp

noncomputable def vM (n : ℕ) (t : ℝ) : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ :=
  Real.cos t • 1 + Real.sin t • W n

theorem vM_orth (n : ℕ) (t : ℝ) : vM n t * (vM n t)ᵀ = 1 := by
  unfold vM
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    W_transpose]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_neg, W_sq,
    smul_neg]
  have h := Real.cos_sq_add_sin_sq t
  refine Eq.trans ?_ (show (Real.cos t ^ 2 + Real.sin t ^ 2) •
    (1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) = 1 by rw [h, one_smul])
  module

theorem vM_sq (n : ℕ) (t : ℝ) : vM n t * vM n t =
    (Real.cos t ^ 2 - Real.sin t ^ 2) • 1 + (2 * Real.cos t * Real.sin t) • W n := by
  unfold vM
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, W_sq,
    smul_neg]
  module

noncomputable def uS (n : ℕ) (t : ℝ) : Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ :=
  sqSO (vM n t) (vM_orth n t)

theorem uS_zero (n : ℕ) : uS n 0 = 1 := by
  apply Subtype.ext
  change vM n 0 * vM n 0 = 1
  simp [vM]

theorem uS_continuous (n : ℕ) : Continuous (uS n) := by
  have hv : Continuous (vM n) :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  exact Continuous.subtype_mk (hv.mul hv) _

theorem uS_comm (n : ℕ) (t : ℝ) (x : Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ)
    (hx : x ∈ OMA.S_mo_486625.tensorSO2Set (n + 3)) : uS n t * x = x * uS n t := by
  obtain ⟨A, hA⟩ := hx
  apply Subtype.ext
  change vM n t * vM n t * (x : Matrix _ _ ℝ) = (x : Matrix _ _ ℝ) * (vM n t * vM n t)
  have hA' : (x : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) =
      T (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) := hA
  have hc : vM n t * (x : Matrix _ _ ℝ) = (x : Matrix _ _ ℝ) * vM n t := by
    rw [hA']
    unfold vM
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, W_comm]
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]

theorem W_entries (n : ℕ) :
    W n (pt 0 0 0) (pt 0 0 0) = 0 ∧ W n (pt 1 1 1) (pt 0 0 0) = 1 ∧
      W n (pt 1 0 0) (pt 0 0 0) = 0 := by
  unfold W
  simp only [T_apply]
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [wJ, pt, k0, J])
  · refine Finset.prod_eq_one fun k _ => ?_
    by_cases hk : k.val < 3
    · have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases this with h | h | h <;> simp [wJ, pt, h, J]
    · have h0 : k.val ≠ 0 := by omega
      have h1 : k.val ≠ 1 := by omega
      have h2 : k.val ≠ 2 := by omega
      have e : (pt 1 1 1 : Fin (n + 3) → Fin 2) k = pt 0 0 0 k := by simp [pt, h0, h1, h2]
      simp only [wJ, if_neg hk]
      rw [e, Matrix.one_apply_eq]
  · exact Finset.prod_eq_zero (Finset.mem_univ k1) (by simp [wJ, pt, k1, J])

theorem uS_not_mem (n : ℕ) :
    uS n (Real.pi / 6) ∉ OMA.S_mo_486625.tensorSO2Set (n + 3) := by
  rintro ⟨A, hA⟩
  have hA' : vM n (Real.pi / 6) * vM n (Real.pi / 6) =
      T (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) := hA
  have hsw := T_swap (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ))
    (pt 0 0 0) (pt 0 0 0) (pt 1 1 1) (pt 0 0 0) (pt 1 0 0) (pt 0 0 0) (pt 0 1 1) (pt 0 0 0)
    (by intro k hk; simp [pt, hk]) (by intro k hk; simp [pt, hk])
  rw [← hA', vM_sq, Real.cos_pi_div_six, Real.sin_pi_div_six] at hsw
  obtain ⟨w1, w2, w3⟩ := W_entries n
  have o1 : (1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) (pt 1 1 1) (pt 0 0 0) = 0 :=
    Matrix.one_apply_ne (pt_ne _ _ _ _ _ _ (by decide))
  have o2 : (1 : Matrix (Fin (n + 3) → Fin 2) (Fin (n + 3) → Fin 2) ℝ) (pt 1 0 0) (pt 0 0 0) = 0 :=
    Matrix.one_apply_ne (pt_ne _ _ _ _ _ _ (by decide))
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, w1, w2, w3, o1, o2,
    Matrix.one_apply_eq] at hsw
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

end Mo486625

theorem OMA.solution : type_of% @OMA.S_mo_486625.main := by
  intro l hl
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 3 := ⟨l - 3, by omega⟩
  rintro ⟨H, hcl, -, hmax, hcc⟩
  set G := OMA.S_mo_486625.tensorSO2Set (n + 3) with hG
  have hGH : G ⊆ (H : Set _) := hcc ▸ connectedComponentIn_subset _ _
  have h1G : (1 : Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ) ∈ G := by
    rw [← hcc]
    exact mem_connectedComponentIn H.one_mem
  have hGconn : IsPreconnected G := hcc ▸ isPreconnected_connectedComponentIn
  -- `G` is closed
  have hGcl : IsClosed G := by
    refine closure_subset_iff_isClosed.mp ?_
    rw [← hcc]
    refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_
    · rw [hcc]
      exact hGconn.closure
    · rw [hcc]
      exact subset_closure h1G
    · rw [hcc]
      exact closure_minimal hGH hcl
  have hinv : Continuous
      (fun g : Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ => g⁻¹) := by
    have hs : Continuous (fun g : Matrix.specialOrthogonalGroup
        (Fin (n + 3) → Fin 2) ℝ => star g.1) :=
      continuous_subtype_val.matrix_conjTranspose
    exact Continuous.subtype_mk hs _
  -- the normalizer of `G`
  let N : Subgroup (Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ) :=
    { carrier := {g | ∀ x ∈ G, g * x * g⁻¹ ∈ G ∧ g⁻¹ * x * g ∈ G}
      mul_mem' := by
        intro a b ha hb x hx
        constructor
        · have := (ha _ (hb x hx).1).1
          simpa [mul_assoc] using this
        · have := (hb _ (ha x hx).2).2
          simpa [mul_assoc] using this
      one_mem' := by
        intro x hx
        simpa using hx
      inv_mem' := by
        intro a ha x hx
        have := ha x hx
        simpa using this.symm }
  have hNmem : ∀ g, g ∈ N ↔ ∀ x ∈ G, g * x * g⁻¹ ∈ G ∧ g⁻¹ * x * g ∈ G := fun g => Iff.rfl
  have hNcl : IsClosed (N : Set (Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ)) := by
    have : (N : Set (Matrix.specialOrthogonalGroup (Fin (n + 3) → Fin 2) ℝ)) =
        ⋂ x ∈ G, ((fun g => g * x * g⁻¹) ⁻¹' G ∩ (fun g => g⁻¹ * x * g) ⁻¹' G) := by
      ext g
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      exact hNmem g
    rw [this]
    refine isClosed_biInter fun x _ => IsClosed.inter ?_ ?_
    · exact hGcl.preimage ((continuous_id.mul continuous_const).mul hinv)
    · exact hGcl.preimage ((hinv.mul continuous_const).mul continuous_id)
  have hconj : ∀ h ∈ H, ∀ x ∈ G, h * x * h⁻¹ ∈ G := by
    intro h hh x hx
    have himg : (fun y => h * y * h⁻¹) '' G ⊆ connectedComponentIn (H : Set _) 1 := by
      refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_
      · exact hGconn.image _
          ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      · exact ⟨1, h1G, by simp⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact H.mul_mem (H.mul_mem hh (hGH hy)) (H.inv_mem hh)
    rw [hcc] at himg
    exact himg ⟨x, hx, rfl⟩
  have hHN : H ≤ N := by
    intro h hh x hx
    refine ⟨hconj h hh x hx, ?_⟩
    have := hconj h⁻¹ (H.inv_mem hh) x hx
    simpa using this
  rcases hmax N hNcl hHN with hN | hN
  · -- `N = H`: a circle in the centralizer leaves `G`
    have hrange : Set.range (Mo486625.uS n) ⊆ connectedComponentIn (H : Set _) 1 := by
      refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_
      · exact isPreconnected_range (Mo486625.uS_continuous n)
      · exact ⟨0, Mo486625.uS_zero n⟩
      · rintro _ ⟨t, rfl⟩
        change Mo486625.uS n t ∈ H
        rw [← hN, hNmem]
        intro x hx
        have hc := Mo486625.uS_comm n t x hx
        constructor
        · rw [hc, mul_inv_cancel_right]
          exact hx
        · rw [mul_assoc, ← hc, inv_mul_cancel_left]
          exact hx
    rw [hcc] at hrange
    exact Mo486625.uS_not_mem n (hrange ⟨_, rfl⟩)
  · -- `N = ⊤`: but a sign matrix does not normalize `G`
    have hg : Mo486625.gD n ∈ N := by
      rw [hN]
      exact Subgroup.mem_top _
    have h2 := ((hNmem _).mp hg (Mo486625.x0 n) (Mo486625.x0_mem n)).1
    have hginv : (Mo486625.gD n)⁻¹ = Mo486625.gD n :=
      inv_eq_of_mul_eq_one_right (Mo486625.gD_mul_self n)
    rw [hginv] at h2
    exact Mo486625.conj_not_mem n h2
