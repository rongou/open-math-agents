import OMAStatements.S_mo_145752

open OMA.S_mo_145752

namespace MO145752

noncomputable section

abbrev V := ℕ →₀ ℚ
abbrev R := Module.End ℚ V

/-! ### Part 1: R does not have matrix completion -/

private def aEnd : R :=
  Finsupp.lsum ℚ fun m => if m % 2 = 0 then Finsupp.lsingle (m / 2) else 0

private def bEnd : R :=
  Finsupp.lsum ℚ fun m => if m % 2 = 1 then Finsupp.lsingle (m / 2) else 0

private def xEnd : R :=
  Finsupp.lsum ℚ fun m => Finsupp.lsingle (2 * m)

private def yEnd : R :=
  Finsupp.lsum ℚ fun m => Finsupp.lsingle (2 * m + 1)

private lemma aEnd_single (m : ℕ) (c : ℚ) :
    aEnd (Finsupp.single m c) = if m % 2 = 0 then Finsupp.single (m / 2) c else 0 := by
  simp [aEnd]
  split_ifs <;> rfl

private lemma bEnd_single (m : ℕ) (c : ℚ) :
    bEnd (Finsupp.single m c) = if m % 2 = 1 then Finsupp.single (m / 2) c else 0 := by
  simp [bEnd]
  split_ifs <;> rfl

private lemma xEnd_single (m : ℕ) (c : ℚ) :
    xEnd (Finsupp.single m c) = Finsupp.single (2 * m) c := by
  simp [xEnd]

private lemma yEnd_single (m : ℕ) (c : ℚ) :
    yEnd (Finsupp.single m c) = Finsupp.single (2 * m + 1) c := by
  simp [yEnd]

private lemma x_mul_a_add_y_mul_b : xEnd * aEnd + yEnd * bEnd = 1 := by
  apply Finsupp.lhom_ext
  intro m c
  simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply,
    aEnd_single, bEnd_single]
  by_cases h : m % 2 = 0
  · have h2 : 2 * (m / 2) = m := by omega
    simp [h, xEnd_single, h2]
  · have h1 : m % 2 = 1 := by omega
    have h2 : 2 * (m / 2) + 1 = m := by omega
    simp [h1, yEnd_single, h2]

private lemma a_mul_x : aEnd * xEnd = 1 := by
  apply Finsupp.lhom_ext
  intro m c
  simp [Module.End.mul_apply, xEnd_single, aEnd_single]

private lemma b_mul_x : bEnd * xEnd = 0 := by
  apply Finsupp.lhom_ext
  intro m c
  simp [Module.End.mul_apply, xEnd_single, bEnd_single]

private lemma a_mul_y : aEnd * yEnd = 0 := by
  apply Finsupp.lhom_ext
  intro m c
  simp [Module.End.mul_apply, yEnd_single, aEnd_single]

private lemma b_mul_y : bEnd * yEnd = 1 := by
  apply Finsupp.lhom_ext
  intro m c
  have h1 : (2 * m + 1) / 2 = m := by omega
  simp [Module.End.mul_apply, yEnd_single, bEnd_single, h1]

private lemma one_ne_zero_R : (1 : R) ≠ 0 := by
  intro h
  have h0 : (1 : R) (Finsupp.single 0 (1 : ℚ)) = (0 : R) (Finsupp.single 0 (1 : ℚ)) := by
    rw [h]
  simp only [Module.End.one_apply, LinearMap.zero_apply] at h0
  have h1 : (Finsupp.single (0 : ℕ) (1 : ℚ)) 0 = 0 := by rw [h0]; rfl
  simp at h1

private lemma not_hasMatrixCompletion : ¬ HasMatrixCompletion R := by
  intro hmc
  have hv : ∃ w : Fin 2 → R, ∑ i : Fin 2, w i * ![aEnd, bEnd] i = 1 :=
    ⟨![xEnd, yEnd], by simpa [Fin.sum_univ_two] using x_mul_a_add_y_mul_b⟩
  obtain ⟨A, j, hAj⟩ := hmc 2 (by norm_num) ![aEnd, bEnd] hv
  let B : Matrix (Fin 2) (Fin 2) R := (A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R)
  have hBA : B * (A : Matrix (Fin 2) (Fin 2) R) = 1 := by
    change ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) * A : Matrix (Fin 2) (Fin 2) R) = 1
    simp
  let k : Fin 2 := if j = 0 then 1 else 0
  have hkj : k ≠ j := by
    fin_cases j <;> simp [k]
  have h0 : (B * (A : Matrix (Fin 2) (Fin 2) R)) k j = 0 := by
    rw [hBA, Matrix.one_apply_ne hkj]
  rw [Matrix.mul_apply, Fin.sum_univ_two, hAj 0, hAj 1] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  have hBk0 : B k 0 = 0 := by
    have := congrArg (· * xEnd) h0
    simp only [add_mul, mul_assoc, a_mul_x, b_mul_x, mul_one, mul_zero, add_zero, zero_mul] at this
    exact this
  have hBk1 : B k 1 = 0 := by
    have := congrArg (· * yEnd) h0
    simp only [add_mul, mul_assoc, a_mul_y, b_mul_y, mul_one, mul_zero, zero_add, zero_mul] at this
    exact this
  have h1 : (B * (A : Matrix (Fin 2) (Fin 2) R)) k k = 1 := by
    rw [hBA, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Fin.sum_univ_two, hBk0, hBk1] at h1
  simp only [zero_mul, add_zero] at h1
  exact one_ne_zero_R h1.symm

/-! ### Part 2: Elementary matrix helpers for any ring -/

section ElemHelpers

variable {S : Type*} [Ring S]

private lemma elem_zero {n : ℕ} (i j : Fin n) : elem i j (0 : S) = 1 := by
  apply Matrix.ext
  intro p q
  simp only [elem, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> rfl

private lemma elem_mul_elem {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r s : S) :
    elem i j r * elem i j s = elem i j (r + s) := by
  apply Matrix.ext
  intro p q
  rw [Matrix.mul_apply]
  simp only [elem, Matrix.of_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [Finset.sum_eq_single p]
    · simp
    · intro k _ hkp
      simp only [Ne.symm hkp, hkp, ↓reduceIte]
      split_ifs with h1 h2
      · exact absurd (h1.2.symm.trans h2.1) hij.symm
      · simp
      · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ p) h
  · rw [Finset.sum_eq_add p q hpq]
    · simp only [hpq, ↓reduceIte, mul_one, one_mul]
      by_cases hpi : p = i
      · subst hpi
        by_cases hqj : q = j
        · subst hqj
          simp [add_comm]
        · simp [hqj]
      · simp [hpi]
    · rintro k _ ⟨hkp, hkq⟩
      simp only [Ne.symm hkp, hkq, ↓reduceIte]
      split_ifs with h1 h2
      · exact absurd (h1.2.symm.trans h2.1) hij.symm
      · simp
      · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ p) h
    · intro h; exact absurd (Finset.mem_univ q) h

private def elemGL {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r : S) :
    Matrix.GeneralLinearGroup (Fin n) S where
  val := elem i j r
  inv := elem i j (-r)
  val_inv := by rw [elem_mul_elem i j hij, add_neg_cancel, elem_zero]
  inv_val := by rw [elem_mul_elem i j hij, neg_add_cancel, elem_zero]

private lemma elemGL_mem_En {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r : S) :
    elemGL i j hij r ∈ En S n :=
  Subgroup.subset_closure ⟨i, j, hij, r, rfl⟩

/-- Batch row-0 elementary matrix: adds ∑ j, r j * row (j+1) to row 0. -/
private def row0Mat {n : ℕ} (r : Fin n → S) : Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  Matrix.of fun p q => if p = q then 1 else if p = 0 then Fin.cases 0 r q else 0

private lemma row0Mat_zero {n : ℕ} : row0Mat (0 : Fin n → S) = 1 := by
  apply Matrix.ext
  intro p q
  simp only [row0Mat, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h1 h2
  · rfl
  · cases q using Fin.cases <;> simp
  · rfl

private lemma row0Mat_mul {n : ℕ} (r s : Fin n → S) :
    row0Mat r * row0Mat s = row0Mat (r + s) := by
  apply Matrix.ext
  intro p q
  rw [Matrix.mul_apply]
  cases p using Fin.cases with
  | zero =>
    cases q using Fin.cases with
    | zero =>
      rw [Finset.sum_eq_single 0]
      · simp [row0Mat]
      · intro k _ hk0
        simp [row0Mat, hk0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    | succ j =>
      rw [Finset.sum_eq_add 0 j.succ (Fin.succ_ne_zero j).symm]
      · simp [row0Mat, (Fin.succ_ne_zero j).symm, add_comm]
      · rintro k _ ⟨hk0, hkj⟩
        simp [row0Mat, hk0, hkj, Ne.symm hk0]
      · intro h; exact absurd (Finset.mem_univ 0) h
      · intro h; exact absurd (Finset.mem_univ j.succ) h
  | succ i =>
    rw [Finset.sum_eq_single i.succ]
    · simp [row0Mat, Fin.succ_ne_zero]
    · intro k _ hki
      simp [row0Mat, Fin.succ_ne_zero, Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ i.succ) h

private def row0GL {n : ℕ} (r : Fin n → S) : Matrix.GeneralLinearGroup (Fin (n + 1)) S where
  val := row0Mat r
  inv := row0Mat (-r)
  val_inv := by rw [row0Mat_mul, add_neg_cancel, row0Mat_zero]
  inv_val := by rw [row0Mat_mul, neg_add_cancel, row0Mat_zero]

private lemma row0GL_add {n : ℕ} (r s : Fin n → S) :
    row0GL (r + s) = row0GL r * row0GL s := by
  apply Units.ext
  exact (row0Mat_mul r s).symm

private lemma row0GL_zero {n : ℕ} : row0GL (0 : Fin n → S) = 1 := by
  apply Units.ext
  exact row0Mat_zero

private lemma row0GL_single {n : ℕ} (j : Fin n) (c : S) :
    row0GL (Pi.single j c) = elemGL 0 j.succ (Fin.succ_ne_zero j).symm c := by
  apply Units.ext
  apply Matrix.ext
  intro p q
  simp only [row0GL, elemGL, row0Mat, elem, Matrix.of_apply]
  by_cases hpq : p = q
  · simp [hpq]
  · simp only [hpq, ↓reduceIte]
    by_cases hp0 : p = 0
    · subst hp0
      cases q using Fin.cases with
      | zero => exact absurd rfl hpq
      | succ k =>
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]
    · simp [hp0]

private lemma row0GL_mem_En {n : ℕ} (r : Fin n → S) : row0GL r ∈ En S (n + 1) := by
  have hr : r = ∑ j : Fin n, Pi.single j (r j) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hr]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty =>
    simp [row0GL_zero]
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, row0GL_add, row0GL_single]
    exact (En S (n + 1)).mul_mem (elemGL_mem_En 0 j.succ (Fin.succ_ne_zero j).symm (r j)) ih

private lemma row0Mat_mul_apply_zero {n : ℕ} (r : Fin n → S)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (q : Fin (n + 1)) :
    (row0Mat r * M) 0 q = M 0 q + ∑ j : Fin n, r j * M j.succ q := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [row0Mat, (Fin.succ_ne_zero _).symm]

private lemma row0Mat_mul_apply_succ {n : ℕ} (r : Fin n → S)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (i : Fin n) (q : Fin (n + 1)) :
    (row0Mat r * M) i.succ q = M i.succ q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.succ]
  · simp [row0Mat]
  · intro k _ hki
    simp [row0Mat, Fin.succ_ne_zero, Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ i.succ) h

/-- Batch col-0 elementary matrix: adds s i * row 0 to row (i+1). -/
private def col0Mat {n : ℕ} (s : Fin n → S) : Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  Matrix.of fun p q => if p = q then 1 else if q = 0 then Fin.cases 0 s p else 0

private lemma col0Mat_zero {n : ℕ} : col0Mat (0 : Fin n → S) = 1 := by
  apply Matrix.ext
  intro p q
  simp only [col0Mat, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h1 h2
  · rfl
  · cases p using Fin.cases <;> simp
  · rfl

private lemma col0Mat_mul {n : ℕ} (s1 s2 : Fin n → S) :
    col0Mat s1 * col0Mat s2 = col0Mat (s1 + s2) := by
  apply Matrix.ext
  intro p q
  rw [Matrix.mul_apply]
  cases p using Fin.cases with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp [col0Mat]
    · intro k _ hk0
      simp [col0Mat, Ne.symm hk0]
    · intro h; exact absurd (Finset.mem_univ 0) h
  | succ i =>
    cases q using Fin.cases with
    | zero =>
      rw [Finset.sum_eq_add 0 i.succ (Fin.succ_ne_zero i).symm]
      · simp [col0Mat, Fin.succ_ne_zero]
      · rintro k _ ⟨hk0, hki⟩
        simp [col0Mat, hk0, Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ 0) h
      · intro h; exact absurd (Finset.mem_univ i.succ) h
    | succ j =>
      rw [Finset.sum_eq_single i.succ]
      · simp [col0Mat, Fin.succ_ne_zero]
      · intro k _ hki
        by_cases hk0 : k = 0
        · subst hk0
          simp [col0Mat, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
        · simp [col0Mat, hk0, Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i.succ) h

private def col0GL {n : ℕ} (s : Fin n → S) : Matrix.GeneralLinearGroup (Fin (n + 1)) S where
  val := col0Mat s
  inv := col0Mat (-s)
  val_inv := by rw [col0Mat_mul, add_neg_cancel, col0Mat_zero]
  inv_val := by rw [col0Mat_mul, neg_add_cancel, col0Mat_zero]

private lemma col0GL_add {n : ℕ} (s1 s2 : Fin n → S) :
    col0GL (s1 + s2) = col0GL s1 * col0GL s2 := by
  apply Units.ext
  exact (col0Mat_mul s1 s2).symm

private lemma col0GL_zero {n : ℕ} : col0GL (0 : Fin n → S) = 1 := by
  apply Units.ext
  exact col0Mat_zero

private lemma col0GL_single {n : ℕ} (i : Fin n) (c : S) :
    col0GL (Pi.single i c) = elemGL i.succ 0 (Fin.succ_ne_zero i) c := by
  apply Units.ext
  apply Matrix.ext
  intro p q
  simp only [col0GL, elemGL, col0Mat, elem, Matrix.of_apply]
  by_cases hpq : p = q
  · simp [hpq]
  · simp only [hpq, ↓reduceIte]
    by_cases hq0 : q = 0
    · subst hq0
      cases p using Fin.cases with
      | zero => exact absurd rfl hpq
      | succ k =>
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
    · simp [hq0]

private lemma col0GL_mem_En {n : ℕ} (s : Fin n → S) : col0GL s ∈ En S (n + 1) := by
  have hs : s = ∑ i : Fin n, Pi.single i (s i) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hs]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty =>
    simp [col0GL_zero]
  | @insert i t hit ih =>
    rw [Finset.sum_insert hit, col0GL_add, col0GL_single]
    exact (En S (n + 1)).mul_mem (elemGL_mem_En i.succ 0 (Fin.succ_ne_zero i) (s i)) ih

private lemma col0Mat_mul_apply_zero {n : ℕ} (s : Fin n → S)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (q : Fin (n + 1)) :
    (col0Mat s * M) 0 q = M 0 q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [col0Mat]
  · intro k _ hk0
    simp [col0Mat, Ne.symm hk0]
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma col0Mat_mul_apply_succ {n : ℕ} (s : Fin n → S)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (i : Fin n) (q : Fin (n + 1)) :
    (col0Mat s * M) i.succ q = s i * M 0 q + M i.succ q := by
  rw [Matrix.mul_apply, Finset.sum_eq_add 0 i.succ (Fin.succ_ne_zero i).symm]
  · simp [col0Mat, Fin.succ_ne_zero]
  · rintro k _ ⟨hk0, hki⟩
    simp [col0Mat, hk0, Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ 0) h
  · intro h; exact absurd (Finset.mem_univ i.succ) h

/-- Block-diagonal lift of an n x n matrix to (n+1) x (n+1) with 1 in the (0,0) entry. -/
private def liftMat {n : ℕ} (M : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  Matrix.of fun p q =>
    Fin.cases (Fin.cases 1 (fun _ => 0) q) (fun i => Fin.cases 0 (fun j => M i j) q) p

private lemma liftMat_one {n : ℕ} : liftMat (1 : Matrix (Fin n) (Fin n) S) = 1 := by
  apply Matrix.ext
  intro p q
  cases p using Fin.cases <;> cases q using Fin.cases <;>
    simp [liftMat, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private lemma liftMat_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) S) :
    liftMat (M * N) = liftMat M * liftMat N := by
  apply Matrix.ext
  intro p q
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases p using Fin.cases <;> cases q using Fin.cases <;>
    simp [liftMat, Matrix.mul_apply]

private lemma liftMat_elem {n : ℕ} (i j : Fin n) (r : S) :
    liftMat (elem i j r) = elem i.succ j.succ r := by
  apply Matrix.ext
  intro p q
  cases p using Fin.cases <;> cases q using Fin.cases <;>
    simp [liftMat, elem, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private def liftGL {n : ℕ} :
    Matrix.GeneralLinearGroup (Fin n) S →* Matrix.GeneralLinearGroup (Fin (n + 1)) S where
  toFun A := {
    val := liftMat (A : Matrix (Fin n) (Fin n) S)
    inv := liftMat ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) S) : Matrix (Fin n) (Fin n) S)
    val_inv := by rw [← liftMat_mul]; simp [liftMat_one]
    inv_val := by rw [← liftMat_mul]; simp [liftMat_one]
  }
  map_one' := by apply Units.ext; exact liftMat_one
  map_mul' A B := by apply Units.ext; exact liftMat_mul _ _

private lemma liftGL_mem_En {n : ℕ} {E : Matrix.GeneralLinearGroup (Fin n) S}
    (hE : E ∈ En S n) : liftGL E ∈ En S (n + 1) := by
  induction hE using Subgroup.closure_induction with
  | mem A hA =>
    rcases hA with ⟨i, j, hij, r, hr⟩
    apply Subgroup.subset_closure
    refine ⟨i.succ, j.succ, fun h => hij (Fin.succ_injective _ h), r, ?_⟩
    change liftMat (A : Matrix (Fin n) (Fin n) S) = elem i.succ j.succ r
    rw [hr, liftMat_elem]
  | one =>
    rw [map_one]
    exact (En S (n + 1)).one_mem
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact (En S (n + 1)).mul_mem hx hy
  | inv x _ hx =>
    rw [map_inv]
    exact (En S (n + 1)).inv_mem hx

end ElemHelpers

/-! ### Part 3: Linear algebra key lemma for R = End_ℚ(V) -/

private lemma rank_V : Module.rank ℚ V = Cardinal.aleph0 := by
  simp

private lemma rank_fin_V {n : ℕ} (hn : 1 ≤ n) :
    Module.rank ℚ (Fin n → V) = Cardinal.aleph0 := by
  rw [rank_pi, Cardinal.sum_const, Cardinal.mk_fintype, Fintype.card_fin, rank_V]
  simp only [Cardinal.lift_id]
  have hne : (n : Cardinal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : (n : Cardinal) ≤ Cardinal.aleph0 := (Cardinal.natCast_lt_aleph0 (n := n)).le
  exact Cardinal.mul_eq_right le_rfl hle hne

private lemma nonempty_linearEquiv_of_rank_eq {M N : Type}
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (h : Module.rank ℚ M = Module.rank ℚ N) : Nonempty (M ≃ₗ[ℚ] N) := by
  let bM := Module.Basis.ofVectorSpace ℚ M
  let bN := Module.Basis.ofVectorSpace ℚ N
  have hcard : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℚ M) =
      Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℚ N) := by
    rw [bM.mk_eq_rank'', bN.mk_eq_rank'', h]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  exact ⟨bM.equiv bN e⟩

private lemma rank_add_rank_of_isCompl {M : Type} [AddCommGroup M] [Module ℚ M]
    {p q : Submodule ℚ M} (h : IsCompl p q) :
    Module.rank ℚ p + Module.rank ℚ q = Module.rank ℚ M := by
  rw [← rank_prod', (Submodule.prodEquivOfIsCompl p q h).rank_eq]

private lemma isUnit_of_bijective {f : R} (hf : Function.Bijective f) : IsUnit f := by
  let e : V ≃ₗ[ℚ] V := LinearEquiv.ofBijective f hf
  refine ⟨⟨e.toLinearMap, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · apply LinearMap.ext; intro u; exact e.apply_symm_apply u
  · apply LinearMap.ext; intro u; exact e.symm_apply_apply u

private lemma key_lemma {n : ℕ} (hn : 1 ≤ n) (A : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
    ∃ E ∈ En R (n + 1), IsUnit (((E * A : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 0) := by
  let Y := Fin n → V
  let Am : Matrix (Fin (n + 1)) (Fin (n + 1)) R := A
  let Bm : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) R)
  have hAB : Am * Bm = 1 := by
    change ((A * A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1
    simp
  have hBA : Bm * Am = 1 := by
    change ((A⁻¹ * A : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1
    simp
  -- Action of A and A⁻¹ on V × Y ≃ (Fin (n+1) → V)
  let act (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : (V × Y) →ₗ[ℚ] (V × Y) :=
    { toFun := fun xy =>
        (M 0 0 xy.1 + ∑ j : Fin n, M 0 j.succ (xy.2 j),
         fun i => M i.succ 0 xy.1 + ∑ j : Fin n, M i.succ j.succ (xy.2 j))
      map_add' := fun xy1 xy2 => by
        apply Prod.ext
        · change (M 0 0) (xy1.1 + xy2.1) + ∑ j, (M 0 j.succ) (xy1.2 j + xy2.2 j) =
            ((M 0 0) xy1.1 + ∑ j, (M 0 j.succ) (xy1.2 j)) +
            ((M 0 0) xy2.1 + ∑ j, (M 0 j.succ) (xy2.2 j))
          simp only [map_add, Finset.sum_add_distrib]
          abel
        · funext i
          change (M i.succ 0) (xy1.1 + xy2.1) + ∑ j, (M i.succ j.succ) (xy1.2 j + xy2.2 j) =
            ((M i.succ 0) xy1.1 + ∑ j, (M i.succ j.succ) (xy1.2 j)) +
            ((M i.succ 0) xy2.1 + ∑ j, (M i.succ j.succ) (xy2.2 j))
          simp only [map_add, Finset.sum_add_distrib]
          abel
      map_smul' := fun c xy => by
        apply Prod.ext
        · change (M 0 0) (c • xy.1) + ∑ j, (M 0 j.succ) (c • xy.2 j) =
            c • ((M 0 0) xy.1 + ∑ j, (M 0 j.succ) (xy.2 j))
          simp only [map_smul, Finset.smul_sum, smul_add]
        · funext i
          change (M i.succ 0) (c • xy.1) + ∑ j, (M i.succ j.succ) (c • xy.2 j) =
            c • ((M i.succ 0) xy.1 + ∑ j, (M i.succ j.succ) (xy.2 j))
          simp only [map_smul, Finset.smul_sum, smul_add] }
  have act_mul : ∀ M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
      (act M).comp (act N) = act (M * N) := by
    intro M N
    apply LinearMap.ext
    intro xy
    apply Prod.ext
    · simp only [LinearMap.comp_apply, act, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mul_apply, Fin.sum_univ_succ, LinearMap.add_apply, LinearMap.sum_apply,
        Module.End.mul_apply, map_add, map_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      abel
    · funext i
      simp only [LinearMap.comp_apply, act, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mul_apply, Fin.sum_univ_succ, LinearMap.add_apply, LinearMap.sum_apply,
        Module.End.mul_apply, map_add, map_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      abel
  have act_one : act (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = LinearMap.id := by
    apply LinearMap.ext
    intro xy
    apply Prod.ext
    · simp [act, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
    · funext i
      simp only [act, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Matrix.one_apply,
        Fin.succ_ne_zero, ↓reduceIte, LinearMap.zero_apply, zero_add, Fin.succ_inj]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
  let actEquiv : (V × Y) ≃ₗ[ℚ] (V × Y) :=
    LinearEquiv.ofLinearMap (act Am) (act Bm)
      (by rw [act_mul, hAB, act_one])
      (by rw [act_mul, hBA, act_one])
  -- First column map Φ : V →ₗ[ℚ] V × Y
  let PhiX : V →ₗ[ℚ] V := Am 0 0
  let PhiY : V →ₗ[ℚ] Y := LinearMap.pi fun i => Am i.succ 0
  let Phi : V →ₗ[ℚ] (V × Y) := PhiX.prod PhiY
  have hPhi_eq : Phi = (act Am).comp (LinearMap.inl ℚ V Y) := by
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · simp [Phi, PhiX, act, Y]
    · funext i
      simp [Phi, PhiY, act, Y]
  have hPhi_inj : Function.Injective Phi := by
    rw [hPhi_eq]
    exact actEquiv.injective.comp LinearMap.inl_injective
  let Z : Submodule ℚ (V × Y) := LinearMap.range Phi
  -- Complement W of Z in V × Y is image of 0 × Y under actEquiv
  let W : Submodule ℚ (V × Y) := LinearMap.range ((act Am).comp (LinearMap.inr ℚ V Y))
  have hZW : IsCompl Z W := by
    constructor
    · rw [Submodule.disjoint_def]
      intro z hz1 hz2
      rcases hz1 with ⟨u, rfl⟩
      rcases hz2 with ⟨y, hy⟩
      rw [hPhi_eq] at hy
      have heq : (LinearMap.inl ℚ V Y) u = (LinearMap.inr ℚ V Y) y :=
        actEquiv.injective hy.symm
      have hu : u = 0 := congrArg Prod.fst heq
      subst hu
      simp
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      let w := actEquiv.symm z
      have hz : z = actEquiv (w.1, 0) + actEquiv (0, w.2) := by
        rw [← map_add]
        simp [w]
      rw [hz]
      refine Submodule.add_mem_sup ?_ ?_
      · exact ⟨w.1, by simp [hPhi_eq, actEquiv]⟩
      · exact ⟨w.2, by simp [actEquiv]⟩
  have hrankZ : Module.rank ℚ Z = Cardinal.aleph0 := by
    have eZ : V ≃ₗ[ℚ] Z := LinearEquiv.ofInjective Phi hPhi_inj
    rw [← eZ.rank_eq, rank_V]
  have hrankW : Module.rank ℚ W = Cardinal.aleph0 := by
    have hW_inj : Function.Injective ((act Am).comp (LinearMap.inr ℚ V Y)) :=
      actEquiv.injective.comp LinearMap.inr_injective
    have eW : Y ≃ₗ[ℚ] W := LinearEquiv.ofInjective _ hW_inj
    rw [← eW.rank_eq, rank_fin_V hn]
  -- Define I = π_X(Z) ⊆ V and K = {y ∈ Y | (0, y) ∈ Z} ⊆ Y
  let I : Submodule ℚ V := Z.map (LinearMap.fst ℚ V Y)
  let K : Submodule ℚ Y := Z.comap (LinearMap.inr ℚ V Y)
  obtain ⟨I', hI⟩ := Submodule.exists_isCompl I
  obtain ⟨K', hK⟩ := Submodule.exists_isCompl K
  -- Rank of K + rank of I = rank of Z = ℵ₀
  have hrank_KI : Module.rank ℚ K + Module.rank ℚ I = Cardinal.aleph0 := by
    let projI : Z →ₗ[ℚ] I :=
      { toFun := fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hprojI_surj : Function.Surjective projI := by
      rintro ⟨x, ⟨⟨x', y'⟩, hz, rfl⟩⟩
      exact ⟨⟨(x', y'), hz⟩, rfl⟩
    let inclK : K →ₗ[ℚ] Z :=
      { toFun := fun y => ⟨(0, y.1), y.2⟩
        map_add' := fun _ _ => Subtype.ext (by simp)
        map_smul' := fun _ _ => Subtype.ext (by simp) }
    have hker_eq : LinearMap.ker projI = LinearMap.range inclK := by
      ext ⟨⟨x, y⟩, hz⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, projI, inclK, LinearMap.coe_mk,
        AddHom.coe_mk, Subtype.ext_iff, ZeroMemClass.coe_zero, Prod.mk.injEq]
      constructor
      · intro hx
        subst hx
        exact ⟨⟨y, hz⟩, ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨y', hy'⟩, hx, _⟩
        exact hx.symm
    have hK_eq_ker : Module.rank ℚ K = Module.rank ℚ (LinearMap.ker projI) := by
      have hinclK_inj : Function.Injective inclK := by
        intro y1 y2 h
        exact Subtype.ext (congrArg (fun z : Z => z.1.2) h)
      rw [hker_eq]
      exact (LinearEquiv.ofInjective inclK hinclK_inj).rank_eq
    have hrange_eq : LinearMap.range projI = ⊤ := LinearMap.range_eq_top.mpr hprojI_surj
    have hrr := LinearMap.rank_range_add_rank_ker projI
    rw [hrange_eq, rank_top, ← hK_eq_ker, hrankZ] at hrr
    rw [add_comm]
    exact hrr
  -- Rank of K' + rank of I' = rank of W = ℵ₀
  have hrank_K'I' : Module.rank ℚ K' + Module.rank ℚ I' = Cardinal.aleph0 := by
    let q : (V × Y) →ₗ[ℚ] (V × Y) ⧸ Z := Submodule.mkQ Z
    have hq_rank : Module.rank ℚ ((V × Y) ⧸ Z) = Cardinal.aleph0 := by
      rw [← hrankW]
      exact (Submodule.quotientEquivOfIsCompl Z W hZW).rank_eq
    let g : ((V × Y) ⧸ Z) →ₗ[ℚ] (V ⧸ I) :=
      Submodule.liftQ Z ((Submodule.mkQ I).comp (LinearMap.fst ℚ V Y)) (by
        intro z hz
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨z, hz, rfl⟩)
    have hg_surj : Function.Surjective g := by
      intro x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective I x
      exact ⟨Submodule.Quotient.mk (v, 0), rfl⟩
    let jK' : K' →ₗ[ℚ] ((V × Y) ⧸ Z) := q.comp ((LinearMap.inr ℚ V Y).comp K'.subtype)
    have hjK'_inj : Function.Injective jK' := by
      intro y1 y2 h
      have h0 : jK' (y1 - y2) = 0 := by rw [map_sub, h, sub_self]
      have hmem : ((0 : V), (y1 - y2 : Y)) ∈ Z :=
        (Submodule.Quotient.mk_eq_zero Z).mp h0
      have hKmem : (y1 - y2 : Y) ∈ K := hmem
      have hK'mem : (y1 - y2 : Y) ∈ K' := (y1 - y2).2
      have hzero : (y1 - y2 : Y) = 0 := Submodule.disjoint_def.mp hK.disjoint _ hKmem hK'mem
      exact sub_eq_zero.mp (Subtype.ext hzero)
    have hker_g : LinearMap.ker g = LinearMap.range jK' := by
      ext z
      obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective Z z
      simp only [LinearMap.mem_ker, LinearMap.mem_range, g, Submodule.liftQ_apply,
        LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hxI
        rcases hxI with ⟨⟨x', y'⟩, hz', hxx'⟩
        dsimp at hxx'
        subst hxx'
        have hy_decomp : y - y' ∈ K ⊔ K' := by rw [hK.codisjoint.eq_top]; trivial
        rcases Submodule.mem_sup.mp hy_decomp with ⟨yK, hyK, yK', hyK', hy_eq⟩
        refine ⟨⟨yK', hyK'⟩, ?_⟩
        change Submodule.Quotient.mk (0, yK') = Submodule.Quotient.mk (x', y)
        rw [Submodule.Quotient.eq]
        have hyK'_eq : yK' = y - y' - yK := eq_sub_of_add_eq' hy_eq
        have hsub : ((0, yK') : V × Y) - (x', y) = -((x', y') + (0, yK)) := by
          apply Prod.ext
          · simp
          · simp only [Prod.snd_sub, Prod.snd_neg, Prod.snd_add, hyK'_eq]
            abel
        rw [hsub]
        exact Z.neg_mem (Z.add_mem hz' hyK)
      · rintro ⟨⟨y', hy'⟩, heq⟩
        have hsub : ((0, y') : V × Y) - (x, y) ∈ Z := (Submodule.Quotient.eq Z).mp heq
        have hneg : (x, y - y') ∈ Z := by
          have : (x, y - y') = -(((0, y') : V × Y) - (x, y)) := by
            apply Prod.ext <;> simp
          rw [this]
          exact Z.neg_mem hsub
        exact ⟨(x, y - y'), hneg, rfl⟩
    have hI'_rank : Module.rank ℚ (V ⧸ I) = Module.rank ℚ I' :=
      (Submodule.quotientEquivOfIsCompl I I' hI).rank_eq
    have hK'_rank : Module.rank ℚ K' = Module.rank ℚ (LinearMap.ker g) := by
      rw [hker_g]
      exact (LinearEquiv.ofInjective jK' hjK'_inj).rank_eq
    have hrr := LinearMap.rank_range_add_rank_ker g
    rw [LinearMap.range_eq_top.mpr hg_surj, rank_top, hI'_rank, ← hK'_rank, hq_rank] at hrr
    rw [add_comm]
    exact hrr
  have hrank_II' : Module.rank ℚ I + Module.rank ℚ I' = Cardinal.aleph0 := by
    rw [rank_add_rank_of_isCompl hI, rank_V]
  have hrank_KK' : Module.rank ℚ K + Module.rank ℚ K' = Cardinal.aleph0 := by
    rw [rank_add_rank_of_isCompl hK, rank_fin_V hn]
  -- Split into Case 1 (rank K = rank I') and Case 2 (rank I = ℵ₀ ∧ rank K' = ℵ₀)
  by_cases hcase : Module.rank ℚ K = Module.rank ℚ I'
  · -- Case 1: rank K = rank I', one row0GL suffices
    obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq hcase
    let rMap : Y →ₗ[ℚ] V :=
      I'.subtype.comp (e.toLinearMap.comp (Submodule.projectionOnto K K' hK))
    let rVec : Fin n → R := fun j => rMap.comp (LinearMap.single ℚ (fun _ : Fin n => V) j)
    have hrVec_sum : ∀ y : Y, ∑ j : Fin n, rVec j (y j) = rMap y := by
      intro y
      have hy : y = ∑ j : Fin n, LinearMap.single ℚ (fun _ : Fin n => V) j (y j) := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy]
      rw [map_sum]
      rfl
    refine ⟨row0GL rVec, row0GL_mem_En rVec, ?_⟩
    apply isUnit_of_bijective
    have h00 : (((row0GL rVec * A : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 0) = PhiX + rMap.comp PhiY := by
      apply LinearMap.ext
      intro u
      change (row0Mat rVec * Am) 0 0 u = PhiX u + rMap (PhiY u)
      rw [row0Mat_mul_apply_zero, LinearMap.add_apply, LinearMap.sum_apply]
      congr 1
      exact hrVec_sum (PhiY u)
    rw [h00]
    constructor
    · -- Injective
      intro u1 u2 h
      have hsub : (PhiX + rMap.comp PhiY) (u1 - u2) = 0 := by rw [map_sub, h, sub_self]
      set u := u1 - u2 with hu_def
      simp only [LinearMap.add_apply, LinearMap.comp_apply] at hsub
      have h1 : PhiX u ∈ I := ⟨Phi u, ⟨u, rfl⟩, rfl⟩
      have h2 : rMap (PhiY u) ∈ I' := (e (Submodule.projectionOnto K K' hK (PhiY u))).2
      have hPhiX0 : PhiX u = 0 := by
        have hmem : PhiX u ∈ I' := by
          have : PhiX u = -rMap (PhiY u) := eq_neg_of_add_eq_zero_left hsub
          rw [this]
          exact I'.neg_mem h2
        exact Submodule.disjoint_def.mp hI.disjoint _ h1 hmem
      have hr0 : rMap (PhiY u) = 0 := by simpa [hPhiX0] using hsub
      have hPhiY_K : PhiY u ∈ K := by
        change ((0 : V), PhiY u) ∈ Z
        rw [← hPhiX0]
        exact ⟨u, rfl⟩
      have hproj : Submodule.projectionOnto K K' hK (PhiY u) = ⟨PhiY u, hPhiY_K⟩ :=
        Submodule.projectionOnto_apply_left hK ⟨PhiY u, hPhiY_K⟩
      have he0 : e ⟨PhiY u, hPhiY_K⟩ = 0 := by
        apply Subtype.ext
        simpa [rMap, hproj] using hr0
      have hPhiY0 : PhiY u = 0 := by
        have : (⟨PhiY u, hPhiY_K⟩ : K) = 0 := e.injective (by simpa using he0)
        exact congrArg Subtype.val this
      have hPhiu : Phi u = 0 := Prod.ext hPhiX0 hPhiY0
      exact sub_eq_zero.mp (hPhi_inj (by rw [← hu_def, hPhiu, map_zero]))
    · -- Surjective
      intro x
      have hx_mem : x ∈ I ⊔ I' := by rw [hI.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hx_mem with ⟨x1, hx1, x2, hx2, hx_eq⟩
      rcases hx1 with ⟨⟨x1', y1⟩, ⟨u1, hu1⟩, hxx1⟩
      dsimp at hxx1
      subst hxx1
      have hPhiX1 : PhiX u1 = x1' := congrArg Prod.fst hu1
      have hPhiY1 : PhiY u1 = y1 := congrArg Prod.snd hu1
      have hy1_mem : y1 ∈ K ⊔ K' := by rw [hK.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hy1_mem with ⟨yK, hyK, yK', hyK', hy1_eq⟩
      let y2 : K := e.symm ⟨x2, hx2⟩ - ⟨yK, hyK⟩
      have hy2_Z : ((0 : V), (y2 : Y)) ∈ Z := y2.2
      rcases hy2_Z with ⟨u2, hu2⟩
      refine ⟨u1 + u2, ?_⟩
      have hPhiX2 : PhiX u2 = 0 := congrArg Prod.fst hu2
      have hPhiY2 : PhiY u2 = y2 := congrArg Prod.snd hu2
      rw [LinearMap.add_apply, map_add, hPhiX1, hPhiX2, add_zero, LinearMap.comp_apply,
        map_add, hPhiY1, hPhiY2]
      have hy_sum : y1 + (y2 : Y) = (e.symm ⟨x2, hx2⟩ : Y) + yK' := by
        rw [← hy1_eq]
        change yK + yK' + ((e.symm ⟨x2, hx2⟩ : Y) - yK) = (e.symm ⟨x2, hx2⟩ : Y) + yK'
        abel
      rw [hy_sum, map_add]
      have hr1 : rMap (e.symm ⟨x2, hx2⟩ : Y) = x2 := by
        simp [rMap, Submodule.projectionOnto_apply_left hK]
      have hr2 : rMap yK' = 0 := by
        simp [rMap, hyK']
      rw [hr1, hr2, add_zero, hx_eq]
  · -- Case 2: rank K ≠ rank I', so rank I = ℵ₀ and rank K' = ℵ₀
    have hrankI : Module.rank ℚ I = Cardinal.aleph0 := by
      by_contra hlt
      have hI_lt : Module.rank ℚ I < Cardinal.aleph0 :=
        lt_of_le_of_ne (by rw [← hrank_II']; exact le_self_add) hlt
      have hK_eq : Module.rank ℚ K = Cardinal.aleph0 := by
        by_contra hKne
        have hK_lt : Module.rank ℚ K < Cardinal.aleph0 :=
          lt_of_le_of_ne (by rw [← hrank_KI]; exact le_self_add) hKne
        have := Cardinal.add_lt_of_lt le_rfl hK_lt hI_lt
        rw [hrank_KI] at this
        exact lt_irrefl _ this
      have hI'_eq : Module.rank ℚ I' = Cardinal.aleph0 := by
        by_contra hI'ne
        have hI'_lt : Module.rank ℚ I' < Cardinal.aleph0 :=
          lt_of_le_of_ne (by rw [← hrank_II']; exact le_add_self) hI'ne
        have := Cardinal.add_lt_of_lt le_rfl hI_lt hI'_lt
        rw [hrank_II'] at this
        exact lt_irrefl _ this
      exact hcase (hK_eq.trans hI'_eq.symm)
    have hrankK' : Module.rank ℚ K' = Cardinal.aleph0 := by
      by_contra hlt
      have hK'_lt : Module.rank ℚ K' < Cardinal.aleph0 :=
        lt_of_le_of_ne (by rw [← hrank_KK']; exact le_add_self) hlt
      have hK_eq : Module.rank ℚ K = Cardinal.aleph0 := by
        by_contra hKne
        have hK_lt : Module.rank ℚ K < Cardinal.aleph0 :=
          lt_of_le_of_ne (by rw [← hrank_KK']; exact le_self_add) hKne
        have := Cardinal.add_lt_of_lt le_rfl hK_lt hK'_lt
        rw [hrank_KK'] at this
        exact lt_irrefl _ this
      have hI'_eq : Module.rank ℚ I' = Cardinal.aleph0 := by
        by_contra hI'ne
        have hI'_lt : Module.rank ℚ I' < Cardinal.aleph0 :=
          lt_of_le_of_ne (by rw [← hrank_K'I']; exact le_add_self) hI'ne
        have := Cardinal.add_lt_of_lt le_rfl hK'_lt hI'_lt
        rw [hrank_K'I'] at this
        exact lt_irrefl _ this
      exact hcase (hK_eq.trans hI'_eq.symm)
    -- Construct a section f : I →ₗ[ℚ] Y such that (x, f x) ∈ Z for all x ∈ I
    let projI : Z →ₗ[ℚ] I :=
      { toFun := fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hprojI_surj : Function.Surjective projI := by
      rintro ⟨x, ⟨⟨x', y'⟩, hz, rfl⟩⟩
      exact ⟨⟨(x', y'), hz⟩, rfl⟩
    obtain ⟨sec, hsec⟩ := projI.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hprojI_surj)
    let fMap : I →ₗ[ℚ] Y := (LinearMap.snd ℚ V Y).comp (Z.subtype.comp sec)
    have hfMap_mem : ∀ x : I, ((x : V), fMap x) ∈ Z := by
      intro x
      have hx : projI (sec x) = x := LinearMap.congr_fun hsec x
      have h1 : (sec x).1.1 = (x : V) := congrArg Subtype.val hx
      have h2 : ((x : V), fMap x) = (sec x).1 := Prod.ext h1.symm rfl
      rw [h2]
      exact (sec x).2
    -- Equivalence e : I ≃ₗ[ℚ] K'
    obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq (hrankI.trans hrankK'.symm)
    let sMap : V →ₗ[ℚ] Y :=
      (K'.subtype.comp e.toLinearMap - fMap).comp (Submodule.projectionOnto I I' hI)
    let sVec : Fin n → R := fun i => (LinearMap.proj i).comp sMap
    -- Show Psi = PhiY + sMap ∘ PhiX : V →ₗ[ℚ] Y is bijective
    let Psi : V →ₗ[ℚ] Y := PhiY + sMap.comp PhiX
    have hPsi_bij : Function.Bijective Psi := by
      constructor
      · intro u1 u2 h
        have hsub : Psi (u1 - u2) = 0 := by rw [map_sub, h, sub_self]
        set u := u1 - u2 with hu_def
        have huI : PhiX u ∈ I := ⟨Phi u, ⟨u, rfl⟩, rfl⟩
        have hproj : Submodule.projectionOnto I I' hI (PhiX u) = ⟨PhiX u, huI⟩ :=
          Submodule.projectionOnto_apply_left hI ⟨PhiX u, huI⟩
        have hs_val : sMap (PhiX u) = (e ⟨PhiX u, huI⟩ : Y) - fMap ⟨PhiX u, huI⟩ := by
          simp [sMap, hproj]
        have hdiff_K : PhiY u - fMap ⟨PhiX u, huI⟩ ∈ K := by
          change ((0 : V), PhiY u - fMap ⟨PhiX u, huI⟩) ∈ Z
          have hsubZ : Phi u - (PhiX u, fMap ⟨PhiX u, huI⟩) ∈ Z :=
            Z.sub_mem ⟨u, rfl⟩ (hfMap_mem ⟨PhiX u, huI⟩)
          simpa [Phi] using hsubZ
        have hsum0 : (PhiY u - fMap ⟨PhiX u, huI⟩) + (e ⟨PhiX u, huI⟩ : Y) = 0 := by
          have hPsi_u : Psi u = PhiY u + ((e ⟨PhiX u, huI⟩ : Y) - fMap ⟨PhiX u, huI⟩) := by
            simp [Psi, hs_val]
          rw [hPsi_u] at hsub
          rw [← hsub]; abel
        have he_K : (e ⟨PhiX u, huI⟩ : Y) ∈ K := by
          have : (e ⟨PhiX u, huI⟩ : Y) = -(PhiY u - fMap ⟨PhiX u, huI⟩) :=
            eq_neg_of_add_eq_zero_right hsum0
          rw [this]
          exact K.neg_mem hdiff_K
        have he0 : (e ⟨PhiX u, huI⟩ : Y) = 0 :=
          Submodule.disjoint_def.mp hK.disjoint _ he_K (e ⟨PhiX u, huI⟩).2
        have hPhiX0 : PhiX u = 0 := by
          have : (⟨PhiX u, huI⟩ : I) = 0 := e.injective (Subtype.ext (by simpa using he0))
          exact congrArg Subtype.val this
        have hPhiY0 : PhiY u = 0 := by
          have hdiff0 : PhiY u - fMap ⟨PhiX u, huI⟩ = 0 := by simpa [he0] using hsum0
          have hf0 : fMap ⟨PhiX u, huI⟩ = 0 := by
            have : (⟨PhiX u, huI⟩ : I) = 0 := Subtype.ext hPhiX0
            rw [this, map_zero]
          simpa [hf0] using hdiff0
        have hPhiu : Phi u = 0 := Prod.ext hPhiX0 hPhiY0
        exact sub_eq_zero.mp (hPhi_inj (by rw [← hu_def, hPhiu, map_zero]))
      · intro y
        have hy_mem : y ∈ K ⊔ K' := by rw [hK.codisjoint.eq_top]; trivial
        rcases Submodule.mem_sup.mp hy_mem with ⟨yK, hyK, yK', hyK', hy_eq⟩
        let xI : I := e.symm ⟨yK', hyK'⟩
        have hz_mem : ((xI : V), fMap xI + yK) ∈ Z := by
          have h1 : ((xI : V), fMap xI) ∈ Z := hfMap_mem xI
          have h2 : ((0 : V), yK) ∈ Z := hyK
          simpa using Z.add_mem h1 h2
        rcases hz_mem with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have hPhiX_u : PhiX u = (xI : V) := congrArg Prod.fst hu
        have hPhiY_u : PhiY u = fMap xI + yK := congrArg Prod.snd hu
        have hproj : Submodule.projectionOnto I I' hI (PhiX u) = xI := by
          rw [hPhiX_u]
          exact Submodule.projectionOnto_apply_left hI xI
        simp only [Psi, LinearMap.add_apply, LinearMap.comp_apply, sMap, hproj,
          LinearMap.sub_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, hPhiY_u]
        have he_xI : (e xI : Y) = yK' := congrArg Subtype.val (e.apply_symm_apply ⟨yK', hyK'⟩)
        rw [he_xI, ← hy_eq]
        abel
    -- Now Psi : V ≃ₗ[ℚ] Y is an equivalence
    let PsiEquiv : V ≃ₗ[ℚ] Y := LinearEquiv.ofBijective Psi hPsi_bij
    let rMap : Y →ₗ[ℚ] V := (LinearMap.id - PhiX).comp PsiEquiv.symm.toLinearMap
    let rVec : Fin n → R := fun j => rMap.comp (LinearMap.single ℚ (fun _ : Fin n => V) j)
    have hrVec_sum : ∀ y : Y, ∑ j : Fin n, rVec j (y j) = rMap y := by
      intro y
      have hy : y = ∑ j : Fin n, LinearMap.single ℚ (fun _ : Fin n => V) j (y j) := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy]
      rw [map_sum]
      rfl
    refine ⟨row0GL rVec * col0GL sVec,
      (En R (n + 1)).mul_mem (row0GL_mem_En rVec) (col0GL_mem_En sVec), ?_⟩
    have h00 : (((row0GL rVec * col0GL sVec * A : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 0) = 1 := by
      apply LinearMap.ext
      intro u
      have hmat : (((row0GL rVec * col0GL sVec * A : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) R)) = row0Mat rVec * (col0Mat sVec * Am) := by
        rw [mul_assoc]
        rfl
      rw [hmat, row0Mat_mul_apply_zero, col0Mat_mul_apply_zero, LinearMap.add_apply,
        LinearMap.sum_apply]
      have hcol : ∀ j : Fin n, (col0Mat sVec * Am) j.succ 0 u = Psi u j := by
        intro j
        rw [col0Mat_mul_apply_succ]
        simp only [Psi, PhiX, PhiY, sVec, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, LinearMap.pi_apply, Module.End.mul_apply, Pi.add_apply]
        rw [add_comm]
      have hsum : (∑ j : Fin n, (rVec j * (col0Mat sVec * Am) j.succ 0) u) = rMap (Psi u) := by
        rw [← hrVec_sum (Psi u)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Module.End.mul_apply, hcol j]
      rw [hsum]
      change PhiX u + (((LinearMap.id : V →ₗ[ℚ] V) - PhiX) (PsiEquiv.symm (PsiEquiv u))) = u
      rw [PsiEquiv.symm_apply_apply]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, add_sub_cancel]
    rw [h00]
    exact isUnit_one

/-! ### Part 4: Induction on n proving IsGE R -/

private lemma isGE_aux : ∀ n : ℕ, 1 ≤ n →
    ∀ A : Matrix.GeneralLinearGroup (Fin n) R,
      ∃ E ∈ En R n, ∃ D ∈ Dn R n, A = E * D := by
  intro n
  induction n with
  | zero =>
    intro h; omega
  | succ m ih =>
    intro _ A
    by_cases hm : m = 0
    · subst hm
      refine ⟨1, (En R 1).one_mem, A, ?_, (one_mul A).symm⟩
      intro p q hpq
      exact absurd ((Fin.eq_zero p).trans (Fin.eq_zero q).symm) hpq
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      -- Step A: Get unit in (0, 0) via E1 ∈ En R (m+1)
      obtain ⟨E1, hE1, hu⟩ := key_lemma hm1 A
      let B := E1 * A
      let Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) R := B
      obtain ⟨u, hu_eq⟩ := hu
      have hBm00 : Bm 0 0 = u := hu_eq.symm
      -- Step B: Clear column 0 below row 0 via E2 = col0GL s
      let s : Fin m → R := fun i => -Bm i.succ 0 * ↑u⁻¹
      let E2 := col0GL s
      have hE2 : E2 ∈ En R (m + 1) := col0GL_mem_En s
      let C := E2 * B
      let Cm : Matrix (Fin (m + 1)) (Fin (m + 1)) R := C
      have hCm_eq : Cm = col0Mat s * Bm := rfl
      have hC00 : Cm 0 0 = u := by
        rw [hCm_eq, col0Mat_mul_apply_zero, hBm00]
      have hCi0 : ∀ i : Fin m, Cm i.succ 0 = 0 := by
        intro i
        rw [hCm_eq, col0Mat_mul_apply_succ]
        change (-Bm i.succ 0 * ↑u⁻¹) * Bm 0 0 + Bm i.succ 0 = 0
        rw [hBm00]
        simp [mul_assoc]
      -- Step C: Bottom-right m x m block C' is invertible
      let Cinv : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
        (C⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) R)
      have hCCinv : Cm * Cinv = 1 := by
        change ((C * C⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) R) = 1
        simp
      have hCinvC : Cinv * Cm = 1 := by
        change ((C⁻¹ * C : Matrix.GeneralLinearGroup (Fin (m + 1)) R) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) R) = 1
        simp
      have hCinvi0 : ∀ i : Fin m, Cinv i.succ 0 = 0 := by
        intro i
        have h0 : (Cinv * Cm) i.succ 0 = 0 := by
          rw [hCinvC, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
        rw [Matrix.mul_apply, Fin.sum_univ_succ] at h0
        have hsum0 : ∑ j : Fin m, Cinv i.succ j.succ * Cm j.succ 0 = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hCi0 j, mul_zero]
        rw [hsum0, add_zero, hC00] at h0
        have := congrArg (· * (↑u⁻¹ : R)) h0
        simpa [mul_assoc] using this
      let C'm : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => Cm i.succ j.succ
      let C'inv : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => Cinv i.succ j.succ
      let C' : Matrix.GeneralLinearGroup (Fin m) R :=
        { val := C'm
          inv := C'inv
          val_inv := by
            apply Matrix.ext
            intro i j
            have h1 := congrFun (congrFun hCCinv i.succ) j.succ
            rw [Matrix.mul_apply, Fin.sum_univ_succ, hCi0 i, zero_mul, zero_add] at h1
            simpa [C'm, C'inv, Matrix.mul_apply, Matrix.one_apply] using h1
          inv_val := by
            apply Matrix.ext
            intro i j
            have h1 := congrFun (congrFun hCinvC i.succ) j.succ
            rw [Matrix.mul_apply, Fin.sum_univ_succ, hCinvi0 i, zero_mul, zero_add] at h1
            simpa [C'm, C'inv, Matrix.mul_apply, Matrix.one_apply] using h1 }
      -- Step D: Apply IH to C'
      obtain ⟨E', hE', D', hD', hC'_eq⟩ := ih hm1 C'
      let Etilde := liftGL E'⁻¹
      have hEtilde : Etilde ∈ En R (m + 1) := liftGL_mem_En ((En R m).inv_mem hE')
      let F := Etilde * C
      let Fm : Matrix (Fin (m + 1)) (Fin (m + 1)) R := F
      let E'invm : Matrix (Fin m) (Fin m) R := (E'⁻¹ : Matrix.GeneralLinearGroup (Fin m) R)
      have hFm_eq : Fm = liftMat E'invm * Cm := rfl
      have hFi0 : ∀ i : Fin m, Fm i.succ 0 = 0 := by
        intro i
        rw [hFm_eq, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [liftMat, hCi0]
      have hFij : ∀ i j : Fin m,
          Fm i.succ j.succ = (D' : Matrix (Fin m) (Fin m) R) i j := by
        intro i j
        have hE'invC' : ((E'⁻¹ * C' : Matrix.GeneralLinearGroup (Fin m) R) :
            Matrix (Fin m) (Fin m) R) = (D' : Matrix (Fin m) (Fin m) R) := by
          rw [hC'_eq, inv_mul_cancel_left]
        have h1 := congrFun (congrFun hE'invC' i) j
        rw [hFm_eq, Matrix.mul_apply, Fin.sum_univ_succ]
        simpa [liftMat, C', C'm, E'invm, Matrix.mul_apply] using h1
      -- Step E: Clear row 0 using diagonal entries of D'
      have hD'inv_left : ∀ j : Fin m,
          ((D'⁻¹ : Matrix.GeneralLinearGroup (Fin m) R) : Matrix (Fin m) (Fin m) R) j j *
            (D' : Matrix (Fin m) (Fin m) R) j j = 1 := by
        intro j
        have h1 : ((D'⁻¹ * D' : Matrix.GeneralLinearGroup (Fin m) R) :
            Matrix (Fin m) (Fin m) R) j j = 1 := by simp
        rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j] at h1
        · exact h1
        · intro k _ hkj
          rw [hD' k j hkj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      let r : Fin m → R := fun j =>
        -Fm 0 j.succ *
          ((D'⁻¹ : Matrix.GeneralLinearGroup (Fin m) R) : Matrix (Fin m) (Fin m) R) j j
      let E3 := row0GL r
      have hE3 : E3 ∈ En R (m + 1) := row0GL_mem_En r
      let D := E3 * F
      have hD_mem : D ∈ Dn R (m + 1) := by
        intro p q hpq
        have hDm_eq : (D : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = row0Mat r * Fm := rfl
        rw [hDm_eq]
        cases p using Fin.cases with
        | zero =>
          cases q using Fin.cases with
          | zero => exact absurd rfl hpq
          | succ k =>
            rw [row0Mat_mul_apply_zero, Finset.sum_eq_single k]
            · rw [hFij k k]
              simp only [r, mul_assoc, hD'inv_left k, mul_one, add_neg_cancel]
            · intro j _ hjk
              rw [hFij j k, hD' j k hjk, mul_zero]
            · intro h; exact absurd (Finset.mem_univ k) h
        | succ i =>
          rw [row0Mat_mul_apply_succ]
          cases q using Fin.cases with
          | zero => exact hFi0 i
          | succ k =>
            rw [hFij i k]
            exact hD' i k (fun h => hpq (congrArg Fin.succ h))
      refine ⟨(E3 * Etilde * E2 * E1)⁻¹, ?_, D, hD_mem, ?_⟩
      · exact (En R (m + 1)).inv_mem
          ((En R (m + 1)).mul_mem ((En R (m + 1)).mul_mem ((En R (m + 1)).mul_mem hE3 hEtilde) hE2) hE1)
      · simp only [D, F, C, B, mul_assoc]
        group

private lemma isGE_R : IsGE R := by
  intro n hn A
  exact isGE_aux n (by omega) A

end

end MO145752

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145752.main) := by
  intro h
  exact MO145752.not_hasMatrixCompletion (h MO145752.R MO145752.isGE_R)
