import OMAStatements.S_arxiv_1802_00248

namespace OMA.P_arxiv_1802_00248

open scoped BigOperators Matrix
open OMA.S_arxiv_1802_00248

/-! ### Section 1: Z[sqrt 2] for fast exact arithmetic -/

structure ZSqrt2 where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace ZSqrt2

def q4 : ZSqrt2 := ⟨0, 0⟩
def q5 : ZSqrt2 := ⟨1, 0⟩
def q6 : ZSqrt2 := ⟨0, 1⟩
def q7 (n : ℤ) : ZSqrt2 := ⟨n, 0⟩
def q8 (x y : ZSqrt2) : ZSqrt2 := ⟨x.re + y.re, x.im + y.im⟩
def q9 (x : ZSqrt2) : ZSqrt2 := ⟨-x.re, -x.im⟩
def q10 (x y : ZSqrt2) : ZSqrt2 := ⟨x.re - y.re, x.im - y.im⟩
def q11 (x y : ZSqrt2) : ZSqrt2 := ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩

instance : Zero ZSqrt2 := ⟨q4⟩
instance : One ZSqrt2 := ⟨q5⟩
instance : Add ZSqrt2 := ⟨q8⟩
instance : Neg ZSqrt2 := ⟨q9⟩
instance : Sub ZSqrt2 := ⟨q10⟩
instance : Mul ZSqrt2 := ⟨q11⟩

instance : AddCommGroup ZSqrt2 where
  add_assoc a q85 c := by rcases a with ⟨a1, a2⟩; rcases q85 with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩; exact congrArg₂ ZSqrt2.mk (add_assoc a1 b1 c1) (add_assoc a2 b2 c2)
  zero_add a := by rcases a with ⟨a1, a2⟩; exact congrArg₂ ZSqrt2.mk (zero_add a1) (zero_add a2)
  add_zero a := by rcases a with ⟨a1, a2⟩; exact congrArg₂ ZSqrt2.mk (add_zero a1) (add_zero a2)
  add_comm a q85 := by rcases a with ⟨a1, a2⟩; rcases q85 with ⟨b1, b2⟩; exact congrArg₂ ZSqrt2.mk (add_comm a1 b1) (add_comm a2 b2)
  neg_add_cancel a := by rcases a with ⟨a1, a2⟩; exact congrArg₂ ZSqrt2.mk (neg_add_cancel a1) (neg_add_cancel a2)
  sub_eq_add_neg a q85 := by rcases a with ⟨a1, a2⟩; rcases q85 with ⟨b1, b2⟩; exact congrArg₂ ZSqrt2.mk (sub_eq_add_neg a1 b1) (sub_eq_add_neg a2 b2)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable def q12 (x : ZSqrt2) : ℝ := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2

lemma q13 : q12 0 = 0 := by
  change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 = 0; norm_num

lemma q14 : q12 1 = 1 := by
  change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 = 1; norm_num

lemma q15 (n : ℤ) : q12 (q7 n) = (n : ℝ) := by
  simp [q12, q7]

lemma q16 : q12 q6 = Real.sqrt 2 := by
  simp [q12, q6]

lemma q17 (x y : ZSqrt2) : q12 (x + y) = q12 x + q12 y := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  change ((x1 + y1 : ℤ) : ℝ) + ((x2 + y2 : ℤ) : ℝ) * Real.sqrt 2 = _
  simp only [q12, Int.cast_add]; ring

lemma q18 (x : ZSqrt2) : q12 (-x) = -q12 x := by
  rcases x with ⟨x1, x2⟩
  change ((-x1 : ℤ) : ℝ) + ((-x2 : ℤ) : ℝ) * Real.sqrt 2 = _
  simp only [q12, Int.cast_neg]; ring

lemma q19 (x y : ZSqrt2) : q12 (x - y) = q12 x - q12 y := by
  rw [sub_eq_add_neg, q17, q18, sub_eq_add_neg]

lemma q20 (x y : ZSqrt2) : q12 (x * y) = q12 x * q12 y := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  change ((x1 * y1 + 2 * x2 * y2 : ℤ) : ℝ) + ((x1 * y2 + x2 * y1 : ℤ) : ℝ) * Real.sqrt 2 = _
  simp only [q12, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -(x2 : ℝ) * (y2 : ℝ) * h2

lemma q21 {ι : Type*} (s : Finset ι) (f : ι → ZSqrt2) :
    q12 (∑ i ∈ s, f i) = ∑ i ∈ s, q12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q13]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, q17, ih]

end ZSqrt2

/-! ### Section 2: Quaternionic 4x4 matrices and 8x8 / 7x7 block matrices -/

def q22 : Mat 4 := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
def q23 : Mat 4 := !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]
def q24 : Mat 4 := !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

def q25 : Mat 4 := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
def q26 : Mat 4 := !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

def q27 (q0 q1 q2 q3 : ℝ) : Mat 4 :=
  q0 • (1 : Mat 4) + q1 • q22 + q2 • q23 + q3 • q24

lemma q28 (q0 q1 q2 q3 : ℝ) :
    (q27 q0 q1 q2 q3)ᵀ = q27 q0 (-q1) (-q2) (-q3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q27, q22, q23, q24]

lemma q29 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    q27 a0 a1 a2 a3 * q27 b0 b1 b2 b3 =
      q27 (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3)
           (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2)
           (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1)
           (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [q27, q22, q23, q24, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma q30 (q0 q1 q2 q3 : ℝ) :
    (q27 q0 q1 q2 q3)ᵀ * q27 q0 q1 q2 q3 = (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) • (1 : Mat 4) := by
  rw [q28, q29]
  ext i j; fin_cases i <;> fin_cases j <;> simp [q27, q22, q23, q24] <;> ring

lemma q31 (q0 q1 q2 q3 : ℝ) : q27 q0 q1 q2 q3 * q25 = q25 * q27 q0 q1 q2 q3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [q27, q22, q23, q24, q25, Matrix.mul_apply, Fin.sum_univ_four]

lemma q32 (q0 q1 q2 q3 : ℝ) : q27 q0 q1 q2 q3 * q26 = q26 * q27 q0 q1 q2 q3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [q27, q22, q23, q24, q26, Matrix.mul_apply, Fin.sum_univ_four]

lemma q33 : q25ᵀ = -q25 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q25]

lemma q34 : q26ᵀ = -q26 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q26]

lemma q35 (A : Mat 4) (h1 : A * q25 = q25 * A) (h2 : A * q26 = q26 * A) :
    A = q27 (A 0 0) (A 1 0) (A 2 0) (A 3 0) := by
  have e1 : ∀ i j : Fin 4, (A * q25) i j = (q25 * A) i j := fun i j =>
    congr_fun (congr_fun h1 i) j
  have e2 : ∀ i j : Fin 4, (A * q26) i j = (q26 * A) i j := fun i j =>
    congr_fun (congr_fun h2 i) j
  have h10 := e1 0 0; have h11 := e1 1 0; have h12 := e1 2 0; have h13 := e1 3 0
  have h14 := e1 0 1; have h15 := e1 1 1; have h16 := e1 2 1; have h17 := e1 3 1
  have h18 := e1 0 2; have h19 := e1 1 2; have h1a := e1 2 2; have h1b := e1 3 2
  have h1c := e1 0 3; have h1d := e1 1 3; have h1e := e1 2 3; have h1f := e1 3 3
  have k10 := e2 0 0; have k11 := e2 1 0; have k12 := e2 2 0; have k13 := e2 3 0
  have k14 := e2 0 1; have k15 := e2 1 1; have k16 := e2 2 1; have k17 := e2 3 1
  have k18 := e2 0 2; have k19 := e2 1 2; have k1a := e2 2 2; have k1b := e2 3 2
  have k1c := e2 0 3; have k1d := e2 1 3; have k1e := e2 2 3; have k1f := e2 3 3
  simp [q25, q26, Matrix.mul_apply, Fin.sum_univ_four] at h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h1a h1b h1c h1d h1e h1f k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k1a k1b k1c k1d k1e k1f
  ext i j; fin_cases i <;> fin_cases j <;> simp [q27, q22, q23, q24] <;> linarith

lemma q36 : q27 0 0 0 0 = 0 := by simp [q27]
lemma q37 : q27 1 0 0 0 = 1 := by simp [q27]

lemma q38 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    q27 a0 a1 a2 a3 + q27 b0 b1 b2 b3 = q27 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q27, q22, q23, q24] <;> ring

lemma q39 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    q27 a0 a1 a2 a3 - q27 b0 b1 b2 b3 = q27 (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q27, q22, q23, q24] <;> ring

lemma q40 (c q0 q1 q2 q3 : ℝ) :
    c • q27 q0 q1 q2 q3 = q27 (c * q0) (c * q1) (c * q2) (c * q3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [q27, q22, q23, q24]

lemma q41 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    q27 a0 a1 a2 a3 = q27 b0 b1 b2 b3 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congr_fun (congr_fun h 0) 0; simpa [q27, q22, q23, q24] using this
    · have := congr_fun (congr_fun h 1) 0; simpa [q27, q22, q23, q24] using this
    · have := congr_fun (congr_fun h 2) 0; simpa [q27, q22, q23, q24] using this
    · have := congr_fun (congr_fun h 3) 0; simpa [q27, q22, q23, q24] using this
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma q42 {α : Type*} [TopologicalSpace α]
    {q0 q1 q2 q3 : α → ℝ} (h0 : Continuous q0) (h1 : Continuous q1)
    (h2 : Continuous q2) (h3 : Continuous q3) :
    Continuous (fun t => q27 (q0 t) (q1 t) (q2 t) (q3 t)) := by
  unfold q27; fun_prop

def q43 (A B q101 D : Mat 4) : Mat 8 :=
  Matrix.of fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - 4, by omega⟩
    else
      if hj : j.val < 4 then q101 ⟨i.val - 4, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩

def q44 (M : Mat 8) : Mat 4 := Matrix.of fun i j => M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
def q45 (M : Mat 8) : Mat 4 := Matrix.of fun i j => M ⟨i.val, by omega⟩ ⟨j.val + 4, by omega⟩
def q46 (M : Mat 8) : Mat 4 := Matrix.of fun i j => M ⟨i.val + 4, by omega⟩ ⟨j.val, by omega⟩
def q47 (M : Mat 8) : Mat 4 := Matrix.of fun i j => M ⟨i.val + 4, by omega⟩ ⟨j.val + 4, by omega⟩

lemma q48 (M : Mat 8) : M = q43 (q44 M) (q45 M) (q46 M) (q47 M) := by
  ext i j
  simp only [q43, q44, q45, q46, q47, Matrix.of_apply]
  split_ifs with hi hj hj <;> congr 1 <;> (ext; dsimp; omega)

lemma q49 (A B q101 D : Mat 4) : q44 (q43 A B q101 D) = A := by ext i j; simp [q44, q43]
lemma q50 (A B q101 D : Mat 4) : q45 (q43 A B q101 D) = B := by ext i j; simp [q45, q43]
lemma q51 (A B q101 D : Mat 4) : q46 (q43 A B q101 D) = q101 := by ext i j; simp [q46, q43]
lemma q52 (A B q101 D : Mat 4) : q47 (q43 A B q101 D) = D := by ext i j; simp [q47, q43]

lemma q53 (A B q101 D A' B' C' D' : Mat 4) :
    q43 A B q101 D = q43 A' B' C' D' ↔ A = A' ∧ B = B' ∧ q101 = C' ∧ D = D' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← q49 A B q101 D, h, q49]
    · rw [← q50 A B q101 D, h, q50]
    · rw [← q51 A B q101 D, h, q51]
    · rw [← q52 A B q101 D, h, q52]
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma q54 : q43 0 0 0 0 = 0 := by ext i j; simp [q43]

lemma q55 : q43 1 0 0 1 = 1 := by
  ext i j
  simp only [q43, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h1 h2 h3 h4 h5 <;> (simp_all [Fin.ext_iff]; try omega)

lemma q56 (A B q101 D A' B' C' D' : Mat 4) :
    q43 A B q101 D + q43 A' B' C' D' = q43 (A + A') (B + B') (q101 + C') (D + D') := by
  ext i j; simp only [Matrix.add_apply, q43, Matrix.of_apply]; split_ifs <;> rfl

lemma q57 (A B q101 D A' B' C' D' : Mat 4) :
    q43 A B q101 D - q43 A' B' C' D' = q43 (A - A') (B - B') (q101 - C') (D - D') := by
  ext i j; simp only [Matrix.sub_apply, q43, Matrix.of_apply]; split_ifs <;> rfl

lemma q58 (A B q101 D : Mat 4) :
    -q43 A B q101 D = q43 (-A) (-B) (-q101) (-D) := by
  ext i j; simp only [Matrix.neg_apply, q43, Matrix.of_apply]; split_ifs <;> rfl

lemma q59 (c : ℝ) (A B q101 D : Mat 4) :
    c • q43 A B q101 D = q43 (c • A) (c • B) (c • q101) (c • D) := by
  ext i j; simp only [Matrix.smul_apply, q43, Matrix.of_apply]; split_ifs <;> rfl

lemma q60 (A B q101 D : Mat 4) :
    (q43 A B q101 D)ᵀ = q43 Aᵀ q101ᵀ Bᵀ Dᵀ := by
  ext i j; simp only [Matrix.transpose_apply, q43, Matrix.of_apply]; split_ifs <;> rfl

lemma q61 (A B q101 D A' B' C' D' : Mat 4) :
    q43 A B q101 D * q43 A' B' C' D' =
      q43 (A * A' + B * C') (A * B' + B * D') (q101 * A' + D * C') (q101 * B' + D * D') := by
  ext i j
  simp only [Matrix.mul_apply, q43, Matrix.of_apply, Matrix.add_apply]
  have hsum : ∀ f : Fin 8 → ℝ, ∑ k : Fin 8, f k =
      (∑ k : Fin 4, f ⟨k.val, by omega⟩) + ∑ k : Fin 4, f ⟨k.val + 4, by omega⟩ := by
    intro f; simp [Fin.sum_univ_eight, Fin.sum_univ_four]; ring
  rw [hsum]
  split_ifs with hi hj hj <;> congr 1

lemma q62 {α : Type*} [TopologicalSpace α]
    {A B q101 D : α → Mat 4} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous q101) (hD : Continuous D) :
    Continuous (fun t => q43 (A t) (B t) (q101 t) (D t)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [q43, Matrix.of_apply]
  split_ifs
  · exact ((continuous_apply _).comp ((continuous_apply _).comp hA))
  · exact ((continuous_apply _).comp ((continuous_apply _).comp hB))
  · exact ((continuous_apply _).comp ((continuous_apply _).comp hC))
  · exact ((continuous_apply _).comp ((continuous_apply _).comp hD))

/-- 7x7 block-diagonal matrix: 3x3 upper-left and 4x4 lower-right. -/
def q63 (M3 : Mat 3) (M4 : Mat 4) : Mat 7 :=
  Matrix.of fun i j =>
    if hi : i.val < 3 then
      if hj : j.val < 3 then M3 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 3 then 0 else M4 ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩

lemma q64 : q63 1 1 = 1 := by
  ext i j
  simp only [q63, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h1 h2 h3 h4 h5 <;> (simp_all [Fin.ext_iff]; try omega)

lemma q65 (M3 : Mat 3) (M4 : Mat 4) : (q63 M3 M4)ᵀ = q63 M3ᵀ M4ᵀ := by
  ext i j; simp only [Matrix.transpose_apply, q63, Matrix.of_apply]; split_ifs <;> rfl

lemma q66 (M3 N3 : Mat 3) (M4 N4 : Mat 4) :
    q63 M3 M4 * q63 N3 N4 = q63 (M3 * N3) (M4 * N4) := by
  ext i j
  simp only [Matrix.mul_apply, q63, Matrix.of_apply]
  have hsum : ∀ f : Fin 7 → ℝ, ∑ k : Fin 7, f k =
      (∑ k : Fin 3, f ⟨k.val, by omega⟩) + ∑ k : Fin 4, f ⟨k.val + 3, by omega⟩ := by
    intro f; simp [Fin.sum_univ_seven, Fin.sum_univ_three, Fin.sum_univ_four]; ring
  rw [hsum]
  split_ifs with hi hj hj <;> simp

/-! ### Section 3: Groups q70 = Sp(2) and q71 = Sp(1) -/

def q67 : Mat 8 := q43 q25 0 0 q25
def q68 : Mat 8 := q43 q26 0 0 q26
def q69 : Mat 8 := q43 1 0 0 0

def q70 : Set (Mat 8) :=
  {A | Aᵀ * A = 1 ∧ A * q67 = q67 * A ∧ A * q68 = q68 * A}

def q71 : Set (Mat 8) :=
  {A | A ∈ q70 ∧ A * q69 = q69}

lemma q72 : q67ᵀ = -q67 := by
  rw [q67, q60, q33, q58]; simp

lemma q73 : q68ᵀ = -q68 := by
  rw [q68, q60, q34, q58]; simp

lemma q74 : ClosedOrthogonalGroup q70 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : IsClosed {A : Mat 8 | Aᵀ * A = 1} :=
      isClosed_eq ((continuous_id.matrix_transpose).mul continuous_id) continuous_const
    have h2 : IsClosed {A : Mat 8 | A * q67 = q67 * A} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    have h3 : IsClosed {A : Mat 8 | A * q68 = q68 * A} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    exact h1.inter (h2.inter h3)
  · exact ⟨by simp, by simp, by simp⟩
  · intro A ⟨hA1, hA2, hA3⟩
    have hAAt : A * Aᵀ = 1 := mul_eq_one_comm.mp hA1
    refine ⟨hA1, ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa using hAAt
    · have := congr_arg Matrix.transpose hA2
      simp only [Matrix.transpose_mul, q72, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at this
      exact this.symm
    · have := congr_arg Matrix.transpose hA3
      simp only [Matrix.transpose_mul, q73, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at this
      exact this.symm
    · intro B ⟨hB1, hB2, hB3⟩
      refine ⟨?_, ?_, ?_⟩
      · calc (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hA1, Matrix.mul_one, hB1]
      · calc A * B * q67 = A * (B * q67) := by rw [Matrix.mul_assoc]
          _ = A * (q67 * B) := by rw [hB2]
          _ = (A * q67) * B := by rw [← Matrix.mul_assoc]
          _ = (q67 * A) * B := by rw [hA2]
          _ = q67 * (A * B) := by rw [Matrix.mul_assoc]
      · calc A * B * q68 = A * (B * q68) := by rw [Matrix.mul_assoc]
          _ = A * (q68 * B) := by rw [hB3]
          _ = (A * q68) * B := by rw [← Matrix.mul_assoc]
          _ = (q68 * A) * B := by rw [hA3]
          _ = q68 * (A * B) := by rw [Matrix.mul_assoc]

lemma q75 : ClosedOrthogonalGroup q71 := by
  refine ⟨?_, ?_, ?_⟩
  · exact q74.1.inter (isClosed_eq (continuous_id.mul continuous_const) continuous_const)
  · exact ⟨q74.2.1, by simp⟩
  · intro A ⟨hAG, hAP⟩
    have ⟨hA1, hAtG, hAmul⟩ := q74.2.2 A hAG
    refine ⟨hA1, ⟨hAtG, ?_⟩, ?_⟩
    · calc Aᵀ * q69 = Aᵀ * (A * q69) := by rw [hAP]
        _ = (Aᵀ * A) * q69 := by rw [← Matrix.mul_assoc]
        _ = q69 := by rw [hA1, Matrix.one_mul]
    · intro B ⟨hBG, hBP⟩
      exact ⟨hAmul B hBG, by rw [Matrix.mul_assoc, hBP, hAP]⟩

section FrobeniusSection
open scoped Matrix.Norms.Frobenius

lemma q76 : IsCompact q70 := by
  have hsub : q70 ⊆ Metric.closedBall (0 : Mat 8) 8 := by
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.frobenius_norm_def]
    have hcol : ∀ j : Fin 8, ∑ i : Fin 8, (A i j) ^ 2 = 1 := by
      intro j
      have := congr_fun (congr_fun hA.1 j) j
      simpa [Matrix.mul_apply, sq] using this
    have hsum : ∑ i : Fin 8, ∑ j : Fin 8, ‖A i j‖ ^ (2 : ℝ) = 8 := by
      rw [Finset.sum_comm]
      have hsq : ∀ i j : Fin 8, ‖A i j‖ ^ (2 : ℝ) = (A i j) ^ 2 := by
        intro i j; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      simp_rw [hsq, hcol]
      simp
    rw [hsum]
    calc (8 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 8 := by rw [Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt 64 := Real.sqrt_le_sqrt (by norm_num)
      _ = 8 := by norm_num
  exact (isCompact_closedBall (0 : Mat 8) 8).of_isClosed_subset q74.1 hsub

end FrobeniusSection

lemma q77 {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : ℝ}
    (h1 : (q43 (q27 a0 a1 a2 a3) (q27 b0 b1 b2 b3) (q27 c0 c1 c2 c3) (q27 d0 d1 d2 d3))ᵀ *
          q43 (q27 a0 a1 a2 a3) (q27 b0 b1 b2 b3) (q27 c0 c1 c2 c3) (q27 d0 d1 d2 d3) = 1) :
    q43 (q27 a0 a1 a2 a3) (q27 b0 b1 b2 b3) (q27 c0 c1 c2 c3) (q27 d0 d1 d2 d3) ∈ q70 := by
  refine ⟨h1, ?_, ?_⟩
  · simp [q67, q61, q31]
  · simp [q68, q61, q32]

lemma q78 {M : Mat 8} (hM : M ∈ q70) :
    ∃ a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : ℝ,
      M = q43 (q27 a0 a1 a2 a3) (q27 b0 b1 b2 b3) (q27 c0 c1 c2 c3) (q27 d0 d1 d2 d3) := by
  have h1 := hM.2.1
  have h2 := hM.2.2
  rw [q48 M, q67, q61, q61, q53] at h1
  rw [q48 M, q68, q61, q61, q53] at h2
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h1 h2
  refine ⟨q44 M 0 0, q44 M 1 0, q44 M 2 0, q44 M 3 0,
          q45 M 0 0, q45 M 1 0, q45 M 2 0, q45 M 3 0,
          q46 M 0 0, q46 M 1 0, q46 M 2 0, q46 M 3 0,
          q47 M 0 0, q47 M 1 0, q47 M 2 0, q47 M 3 0, ?_⟩
  conv_lhs => rw [q48 M]
  rw [q53]
  exact ⟨q35 _ h1.1 h2.1, q35 _ h1.2.1 h2.2.1,
         q35 _ h1.2.2.1 h2.2.2.1, q35 _ h1.2.2.2 h2.2.2.2⟩

lemma q79 {M : Mat 8} (hM : M ∈ q71) :
    ∃ q0 q1 q2 q3 : ℝ, q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1 ∧
      M = q43 1 0 0 (q27 q0 q1 q2 q3) := by
  rcases q78 hM.1 with ⟨_, _, _, _, x0, x1, x2, x3, _, _, _, _, w0, w1, w2, w3, hblk⟩
  have hP := hM.2
  rw [q48 M, q69, q61, q53] at hP
  have hul1 : q44 M = 1 := by simpa using hP.1
  have hll0 : q46 M = 0 := by simpa using hP.2.2.1
  have hur : q45 M = q27 x0 x1 x2 x3 := by rw [hblk, q50]
  have hlr : q47 M = q27 w0 w1 w2 w3 := by rw [hblk, q52]
  have hM_eq : M = q43 1 (q27 x0 x1 x2 x3) 0 (q27 w0 w1 w2 w3) := by
    rw [q48 M, hul1, hur, hll0, hlr]
  have horth := hM.1.1
  rw [hM_eq, q60, q61, ← q55, q53] at horth
  have hx0 : q27 x0 x1 x2 x3 = 0 := by
    have h12 := horth.2.1
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.transpose_zero, Matrix.zero_mul, add_zero] at h12
    exact h12
  have hw_norm : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 1 := by
    have h22 := horth.2.2.2
    rw [hx0, Matrix.transpose_zero, Matrix.zero_mul, zero_add, q30] at h22
    have h00 := congr_fun (congr_fun h22 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at h00
    exact h00
  exact ⟨w0, w1, w2, w3, hw_norm, by rw [hM_eq, hx0]⟩

lemma q80 (q0 q1 q2 q3 : ℝ) (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    ∃ γ : ℝ → Mat 4, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = q27 q0 q1 q2 q3 ∧
      ∀ t, (γ t)ᵀ * γ t = 1 ∧ γ t * q25 = q25 * γ t ∧ γ t * q26 = q26 * γ t := by
  by_cases hr : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 0
  · have hq1 : q1 = 0 := by nlinarith
    have hq2 : q2 = 0 := by nlinarith
    have hq3 : q3 = 0 := by nlinarith
    have hq0sq : q0 ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hq0sq with rfl | rfl
    · refine ⟨fun _ => q27 1 0 0 0, continuous_const, q37, by simp [hq1, hq2, hq3], fun _ => ?_⟩
      exact ⟨by rw [q30]; norm_num, q31 _ _ _ _, q32 _ _ _ _⟩
    · refine ⟨fun t => q27 (Real.cos (Real.pi * t)) (Real.sin (Real.pi * t)) 0 0, ?_, ?_, ?_, fun t => ?_⟩
      · exact q42 (by fun_prop) (by fun_prop) continuous_const continuous_const
      · simp [q37]
      · simp [hq1, hq2, hq3]
      · refine ⟨?_, q31 _ _ _ _, q32 _ _ _ _⟩
        rw [q30]
        have hcs : Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq _
        simp [hcs]
  · have hr_pos : 0 < q1 ^ 2 + q2 ^ 2 + q3 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hr)
    set r := Real.sqrt (q1 ^ 2 + q2 ^ 2 + q3 ^ 2)
    have hr_gt : 0 < r := Real.sqrt_pos.mpr hr_pos
    have hr_sq : r ^ 2 = q1 ^ 2 + q2 ^ 2 + q3 ^ 2 := Real.sq_sqrt (le_of_lt hr_pos)
    set θ := Real.arccos q0
    have hq0_ge : -1 ≤ q0 := by nlinarith
    have hq0_le : q0 ≤ 1 := by nlinarith
    have hcos : Real.cos θ = q0 := Real.cos_arccos hq0_ge hq0_le
    have hsin : Real.sin θ = r := by rw [Real.sin_arccos]; congr 1; linarith
    refine ⟨fun t => q27 (Real.cos (t * θ))
        (Real.sin (t * θ) * (q1 / r))
        (Real.sin (t * θ) * (q2 / r))
        (Real.sin (t * θ) * (q3 / r)), ?_, ?_, ?_, fun t => ?_⟩
    · exact q42 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · simp [q37]
    · simp only [one_mul, hcos, hsin]
      have hrne : r ≠ 0 := ne_of_gt hr_gt
      simp [mul_div_cancel₀ _ hrne]
    · refine ⟨?_, q31 _ _ _ _, q32 _ _ _ _⟩
      rw [q30]
      have hrne : r ≠ 0 := ne_of_gt hr_gt
      have hcs : Real.cos (t * θ) ^ 2 + Real.sin (t * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      have hnorm : Real.cos (t * θ) ^ 2 + (Real.sin (t * θ) * (q1 / r)) ^ 2 +
          (Real.sin (t * θ) * (q2 / r)) ^ 2 + (Real.sin (t * θ) * (q3 / r)) ^ 2 = 1 := by
        field_simp [hrne]
        nlinarith [hr_sq, hcs]
      rw [hnorm, one_smul]

lemma q81 {A B : Mat 8} (γ : ℝ → Mat 8) (hc : Continuous γ)
    (h0 : γ 0 = A) (h1 : γ 1 = B) (hG : ∀ t, γ t ∈ q70) : JoinedIn q70 A B := by
  refine ⟨⟨⟨fun t => γ t.1, hc.comp continuous_subtype_val⟩, h0, h1⟩, fun t => hG t.1⟩

lemma q82 {A B M : Mat 8} (hM : M ∈ q70) (h : JoinedIn q70 A B) :
    JoinedIn q70 (A * M) (B * M) := by
  rcases h with ⟨p, hp⟩
  refine ⟨⟨⟨fun t => p t * M, p.continuous.mul continuous_const⟩, by simp [p.source], by simp [p.target]⟩,
    fun t => (q74.2.2 _ (hp t)).2.2 M hM⟩

lemma q83 (u0 u1 u2 u3 v0 v1 v2 v3 : ℝ)
    (hu : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1)
    (hv : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 1) :
    JoinedIn q70 1 (q43 (q27 u0 u1 u2 u3) 0 0 (q27 v0 v1 v2 v3)) := by
  rcases q80 u0 u1 u2 u3 hu with ⟨γu, hcu, hu0, hu1, hgu⟩
  rcases q80 v0 v1 v2 v3 hv with ⟨γv, hcv, hv0, hv1, hgv⟩
  refine q81 (fun t => q43 (γu t) 0 0 (γv t))
    (q62 hcu continuous_const continuous_const hcv)
    (by rw [hu0, hv0, q55]) (by rw [hu1, hv1]) (fun t => ?_)
  refine ⟨?_, ?_, ?_⟩
  · rw [q60, q61]; simp [(hgu t).1, (hgv t).1, q55]
  · simp [q67, q61, (hgu t).2.1, (hgv t).2.1]
  · simp [q68, q61, (hgu t).2.2, (hgv t).2.2]

lemma q84 : IsConnected q70 := by
  refine IsPathConnected.isConnected ⟨1, q74.2.1, ?_⟩
  intro M hM
  suffices h : JoinedIn q70 M 1 from h.symm
  rcases q78 hM with ⟨a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3, hMeq⟩
  have hcol1 : (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) = 1 := by
    have h1 := hM.1
    rw [hMeq, q60, q61, ← q55, q53] at h1
    have hul := h1.1
    rw [q30, q30] at hul
    have := congr_fun (congr_fun hul 0) 0
    simpa [Matrix.add_apply, Matrix.smul_apply] using this
  set ra := Real.sqrt (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)
  set rc := Real.sqrt (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2)
  have hra_sq : ra ^ 2 = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := Real.sq_sqrt (by positivity)
  have hrc_sq : rc ^ 2 = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := Real.sq_sqrt (by positivity)
  have hra_nn : 0 ≤ ra := Real.sqrt_nonneg _
  have hrc_nn : 0 ≤ rc := Real.sqrt_nonneg _
  have h_u : ∃ u0 u1 u2 u3 : ℝ, u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1 ∧
      q27 u0 u1 u2 u3 * q27 a0 a1 a2 a3 = q27 ra 0 0 0 := by
    by_cases h0 : ra = 0
    · have ha0 : a0 = 0 := by nlinarith
      have ha1 : a1 = 0 := by nlinarith
      have ha2 : a2 = 0 := by nlinarith
      have ha3 : a3 = 0 := by nlinarith
      exact ⟨1, 0, 0, 0, by norm_num, by simp [h0, ha0, ha1, ha2, ha3, q37, q36]⟩
    · refine ⟨a0 / ra, -a1 / ra, -a2 / ra, -a3 / ra, ?_, ?_⟩
      · field_simp [h0]; linarith
      · rw [q29, q41]; refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [h0] <;> nlinarith
  have h_v : ∃ v0 v1 v2 v3 : ℝ, v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 1 ∧
      q27 v0 v1 v2 v3 * q27 c0 c1 c2 c3 = q27 rc 0 0 0 := by
    by_cases h0 : rc = 0
    · have hc0 : c0 = 0 := by nlinarith
      have hc1 : c1 = 0 := by nlinarith
      have hc2 : c2 = 0 := by nlinarith
      have hc3 : c3 = 0 := by nlinarith
      exact ⟨1, 0, 0, 0, by norm_num, by simp [h0, hc0, hc1, hc2, hc3, q37, q36]⟩
    · refine ⟨c0 / rc, -c1 / rc, -c2 / rc, -c3 / rc, ?_, ?_⟩
      · field_simp [h0]; linarith
      · rw [q29, q41]; refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [h0] <;> nlinarith
  rcases h_u with ⟨u0, u1, u2, u3, hu, hua⟩
  rcases h_v with ⟨v0, v1, v2, v3, hv, hvc⟩
  set U := q43 (q27 u0 u1 u2 u3) 0 0 (q27 v0 v1 v2 v3)
  have hU_join : JoinedIn q70 1 U := q83 u0 u1 u2 u3 v0 v1 v2 v3 hu hv
  have hUG : U ∈ q70 := hU_join.target_mem
  have hstep1 : JoinedIn q70 M (U * M) := by
    simpa [Matrix.one_mul] using q82 hM hU_join
  set φ := Real.arccos ra
  have hra_le : ra ≤ 1 := by nlinarith
  have hcosφ : Real.cos φ = ra := Real.cos_arccos (by linarith) hra_le
  have hsinφ : Real.sin φ = rc := by
    rw [Real.sin_arccos]
    have : 1 - ra ^ 2 = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := by linarith
    rw [this]
  set Rmat : ℝ → Mat 8 := fun t =>
    q43 (q27 (Real.cos (t * φ)) 0 0 0) (q27 (Real.sin (t * φ)) 0 0 0)
         (q27 (-Real.sin (t * φ)) 0 0 0) (q27 (Real.cos (t * φ)) 0 0 0)
  have hR_join : JoinedIn q70 1 (Rmat 1) := by
    refine q81 Rmat
      (q62
        (q42 (by fun_prop) continuous_const continuous_const continuous_const)
        (q42 (by fun_prop) continuous_const continuous_const continuous_const)
        (q42 (by fun_prop) continuous_const continuous_const continuous_const)
        (q42 (by fun_prop) continuous_const continuous_const continuous_const))
      (by simp [Rmat, q37, q36, q55]) rfl (fun t => ?_)
    refine q77 ?_
    rw [q60, q61, ← q55, q53]
    have hcs : Real.cos (t * φ) ^ 2 + Real.sin (t * φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [q28, q28, q29, q29, q38]
       first | (rw [← q37, q41]; refine ⟨by linarith, by ring, by ring, by ring⟩)
             | (rw [← q36, q41]; refine ⟨by ring, by ring, by ring, by ring⟩))
  have hUM_G : U * M ∈ q70 := (q74.2.2 U hUG).2.2 M hM
  have hstep2 : JoinedIn q70 (U * M) (Rmat 1 * (U * M)) := by
    simpa [Matrix.one_mul] using q82 hUM_G hR_join
  have hM2_H : Rmat 1 * (U * M) ∈ q71 := by
    refine ⟨(q74.2.2 _ hR_join.target_mem).2.2 _ hUM_G, ?_⟩
    have hUM_eq : U * M = q43 (q27 ra 0 0 0) (q27 u0 u1 u2 u3 * q27 b0 b1 b2 b3)
                               (q27 rc 0 0 0) (q27 v0 v1 v2 v3 * q27 d0 d1 d2 d3) := by
      rw [hMeq]
      simp only [U, q61, Matrix.zero_mul, add_zero, zero_add, hua, hvc]
    rw [hUM_eq]
    simp only [Rmat, one_mul, hcosφ, hsinφ, q69, q61, Matrix.mul_one, Matrix.mul_zero, add_zero]
    rw [q53]
    refine ⟨?_, rfl, ?_, rfl⟩
    · rw [q29, q29, q38, ← q37, q41]
      exact ⟨by nlinarith, by ring, by ring, by ring⟩
    · rw [q29, q29, q38, ← q36, q41]
      exact ⟨by ring, by ring, by ring, by ring⟩
  rcases q79 hM2_H with ⟨w0, w1, w2, w3, hw_norm, hM2_eq⟩
  have hstep3 : JoinedIn q70 (Rmat 1 * (U * M)) 1 := by
    rw [hM2_eq, ← q37]
    exact (q83 1 0 0 0 w0 w1 w2 w3 (by norm_num) hw_norm).symm
  exact (hstep1.trans hstep2).trans hstep3

/-! ### Section 4: Basis q85, Lie algebras of q70 and q71, and structure constants q101 -/

noncomputable def q85 : Fin 3 ⊕ Fin 7 → Mat 8
  | Sum.inl 0 => q43 0 0 0 q22
  | Sum.inl 1 => q43 0 0 0 q23
  | Sum.inl 2 => q43 0 0 0 q24
  | Sum.inr 0 => q43 (Real.sqrt 2 • q22) 0 0 0
  | Sum.inr 1 => q43 (Real.sqrt 2 • q23) 0 0 0
  | Sum.inr 2 => q43 q24 0 0 0
  | Sum.inr 3 => q43 0 (-(Real.sqrt 2 • (1 : Mat 4))) (Real.sqrt 2 • (1 : Mat 4)) 0
  | Sum.inr 4 => q43 0 (Real.sqrt 2 • q22) (Real.sqrt 2 • q22) 0
  | Sum.inr 5 => q43 0 (Real.sqrt 2 • q23) (Real.sqrt 2 • q23) 0
  | Sum.inr 6 => q43 0 (Real.sqrt 2 • q24) (Real.sqrt 2 • q24) 0

lemma q86 : LinearIndependent ℝ q85 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hentry : ∀ i j : Fin 8, (∑ k : Fin 3 ⊕ Fin 7, c k • q85 k) i j = 0 := by
    intro i j; rw [hc]; rfl
  have hsum_split : ∀ i j : Fin 8, (∑ k : Fin 3 ⊕ Fin 7, c k • q85 k) i j =
      c (Sum.inl 0) * q85 (Sum.inl 0) i j + c (Sum.inl 1) * q85 (Sum.inl 1) i j +
      c (Sum.inl 2) * q85 (Sum.inl 2) i j + c (Sum.inr 0) * q85 (Sum.inr 0) i j +
      c (Sum.inr 1) * q85 (Sum.inr 1) i j + c (Sum.inr 2) * q85 (Sum.inr 2) i j +
      c (Sum.inr 3) * q85 (Sum.inr 3) i j + c (Sum.inr 4) * q85 (Sum.inr 4) i j +
      c (Sum.inr 5) * q85 (Sum.inr 5) i j + c (Sum.inr 6) * q85 (Sum.inr 6) i j := by
    intro i j
    rw [Matrix.sum_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_seven]
    simp [Matrix.smul_apply]
    ring
  intro k
  rcases k with k | k <;> fin_cases k
  · have h := hentry 5 4; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24] at h; exact h
  · have h := hentry 6 4; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24] at h; exact h
  · have h := hentry 7 4; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24] at h; exact h
  · have h := hentry 1 0; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24] at h; exact h
  · have h := hentry 2 0; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24] at h; exact h
  · have h := hentry 3 0; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24] at h; exact h
  · have h := hentry 4 0; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24, Matrix.one_apply] at h; exact h
  · have h := hentry 5 0; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24] at h; exact h
  · have h := hentry 6 0; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24] at h; exact h
  · have h := hentry 7 0; rw [hsum_split] at h; simp [q85, q43, q22, q23, q24] at h; exact h

section LieAlgebraSection
open scoped Matrix.Norms.Frobenius

lemma q87 (X : Mat 8) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X)) (NormedSpace.exp (t • X) * X) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℝ) (𝔸 := Mat 8) X t

lemma q88 (X : Mat 8) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • X))ᵀ) (NormedSpace.exp (t • Xᵀ) * Xᵀ) t := by
  have h : (fun u : ℝ => (NormedSpace.exp (u • X))ᵀ) = fun u : ℝ => NormedSpace.exp (u • Xᵀ) := by
    ext u i j
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [h]
  exact q87 Xᵀ t

lemma q89 (X : Mat 8) :
    LieAlgebraMember q70 X ↔ Xᵀ + X = 0 ∧ X * q67 = q67 * X ∧ X * q68 = q68 * X := by
  constructor
  · intro hX
    have h1 : ∀ t : ℝ, (NormedSpace.exp (t • X))ᵀ * NormedSpace.exp (t • X) = 1 := fun t => (hX t).1
    have h2 : ∀ t : ℝ, NormedSpace.exp (t • X) * q67 = q67 * NormedSpace.exp (t • X) := fun t => (hX t).2.1
    have h3 : ∀ t : ℝ, NormedSpace.exp (t • X) * q68 = q68 * NormedSpace.exp (t • X) := fun t => (hX t).2.2
    refine ⟨?_, ?_, ?_⟩
    · have ha := q88 X 0
      have hb := q87 X 0
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at ha hb
      have hmul := ha.mul hb
      have hfun : (fun u : ℝ => (NormedSpace.exp (u • X))ᵀ) * (fun u : ℝ => NormedSpace.exp (u • X)) =
          fun _ => (1 : Mat 8) := by ext t i j; exact congr_fun (congr_fun (h1 t) i) j
      rw [hfun] at hmul
      have heq := hmul.unique (hasDerivAt_const (0 : ℝ) (1 : Mat 8))
      simpa [NormedSpace.exp_zero] using heq
    · have ha := q87 X 0
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at ha
      have hdL := ha.mul_const q67
      have hdR := ha.const_mul q67
      have hfun : (fun t : ℝ => NormedSpace.exp (t • X) * q67) =
          fun t : ℝ => q67 * NormedSpace.exp (t • X) := funext h2
      rw [hfun] at hdL
      exact hdL.unique hdR
    · have ha := q87 X 0
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at ha
      have hdL := ha.mul_const q68
      have hdR := ha.const_mul q68
      have hfun : (fun t : ℝ => NormedSpace.exp (t • X) * q68) =
          fun t : ℝ => q68 * NormedSpace.exp (t • X) := funext h3
      rw [hfun] at hdL
      exact hdL.unique hdR
  · rintro ⟨hskew, hJ1, hJ2⟩ t
    have hXt : Xᵀ = -X := eq_neg_of_add_eq_zero_left hskew
    refine ⟨?_, ?_, ?_⟩
    · rw [← Matrix.exp_transpose, Matrix.transpose_smul, hXt, smul_neg]
      rw [← Matrix.exp_add_of_commute (-(t • X)) (t • X) (Commute.neg_left rfl)]
      simp
    · exact ((Commute.smul_right hJ1.symm t).exp_right).symm
    · exact ((Commute.smul_right hJ2.symm t).exp_right).symm

lemma q90 (X : Mat 8) :
    LieAlgebraMember q71 X ↔ LieAlgebraMember q70 X ∧ X * q69 = 0 := by
  constructor
  · intro hX
    refine ⟨fun t => (hX t).1, ?_⟩
    have hP : ∀ t : ℝ, NormedSpace.exp (t • X) * q69 = q69 := fun t => (hX t).2
    have ha := q87 X 0
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at ha
    have hd1 := ha.mul_const q69
    have hfun : (fun t : ℝ => NormedSpace.exp (t • X) * q69) = fun _ => q69 := funext hP
    rw [hfun] at hd1
    exact hd1.unique (hasDerivAt_const (0 : ℝ) q69)
  · rintro ⟨hG, hXP⟩ t
    refine ⟨hG t, ?_⟩
    have hderiv0 : ∀ u : ℝ, deriv (fun s : ℝ => NormedSpace.exp (s • X) * q69) u = 0 := by
      intro u
      have hd := (q87 X u).mul_const q69
      rw [Matrix.mul_assoc, hXP, Matrix.mul_zero] at hd
      exact hd.deriv
    have hconst := is_const_of_deriv_eq_zero (fun u => ((q87 X u).mul_const q69).differentiableAt) hderiv0 t 0
    simpa using hconst

end LieAlgebraSection

lemma q91 (k : Fin 3 ⊕ Fin 7) :
    (q85 k)ᵀ + q85 k = 0 ∧ q85 k * q67 = q67 * q85 k ∧ q85 k * q68 = q68 * q85 k := by
  have hqi_t : q22ᵀ = -q22 := by ext i j; fin_cases i <;> fin_cases j <;> simp [q22]
  have hqj_t : q23ᵀ = -q23 := by ext i j; fin_cases i <;> fin_cases j <;> simp [q23]
  have hqk_t : q24ᵀ = -q24 := by ext i j; fin_cases i <;> fin_cases j <;> simp [q24]
  have hqi_ri : q22 * q25 = q25 * q22 := by simpa [q27] using q31 0 1 0 0
  have hqj_ri : q23 * q25 = q25 * q23 := by simpa [q27] using q31 0 0 1 0
  have hqk_ri : q24 * q25 = q25 * q24 := by simpa [q27] using q31 0 0 0 1
  have hqi_rj : q22 * q26 = q26 * q22 := by simpa [q27] using q32 0 1 0 0
  have hqj_rj : q23 * q26 = q26 * q23 := by simpa [q27] using q32 0 0 1 0
  have hqk_rj : q24 * q26 = q26 * q24 := by simpa [q27] using q32 0 0 0 1
  rcases k with k | k <;> fin_cases k <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [q85, q67, q68, q60, q56, q61, q54,
      hqi_t, hqj_t, hqk_t, hqi_ri, hqj_ri, hqk_ri, hqi_rj, hqj_rj, hqk_rj]

lemma q92 (X : Mat 8) :
    LieAlgebraMember q70 X ↔ X ∈ Submodule.span ℝ (Set.range q85) := by
  rw [q89]
  constructor
  · rintro ⟨hskew, hJ1, hJ2⟩
    have h1 := hJ1; have h2 := hJ2
    rw [q48 X, q67, q61, q61, q53] at h1
    rw [q48 X, q68, q61, q61, q53] at h2
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h1 h2
    have hul := q35 (q44 X) h1.1 h2.1
    have hur := q35 (q45 X) h1.2.1 h2.2.1
    have hll := q35 (q46 X) h1.2.2.1 h2.2.2.1
    have hlr := q35 (q47 X) h1.2.2.2 h2.2.2.2
    have hsk := hskew
    rw [q48 X, q60, q56, ← q54, q53] at hsk
    have ha0 : q44 X 0 0 = 0 := by
      have := congr_fun (congr_fun hsk.1 0) 0; simp at this; linarith
    have hd0 : q47 X 0 0 = 0 := by
      have := congr_fun (congr_fun hsk.2.2.2 0) 0; simp at this; linarith
    have hur_ll : q45 X = -(q46 X)ᵀ := eq_neg_of_add_eq_zero_right hsk.2.1
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hX_eq : X =
        q47 X 1 0 • q85 (Sum.inl 0) + q47 X 2 0 • q85 (Sum.inl 1) + q47 X 3 0 • q85 (Sum.inl 2) +
        (q44 X 1 0 / Real.sqrt 2) • q85 (Sum.inr 0) + (q44 X 2 0 / Real.sqrt 2) • q85 (Sum.inr 1) +
        q44 X 3 0 • q85 (Sum.inr 2) +
        (q46 X 0 0 / Real.sqrt 2) • q85 (Sum.inr 3) + (q46 X 1 0 / Real.sqrt 2) • q85 (Sum.inr 4) +
        (q46 X 2 0 / Real.sqrt 2) • q85 (Sum.inr 5) + (q46 X 3 0 / Real.sqrt 2) • q85 (Sum.inr 6) := by
      conv_lhs => rw [q48 X, hul, hur_ll, hll, hlr, ha0, hd0, q28]
      simp only [q85, q59, q56, q53, smul_zero, add_zero, zero_add,
        smul_neg, smul_smul, div_mul_cancel₀ _ hs2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [q27, add_assoc]
      · simp only [q27, neg_smul, neg_add, neg_neg]
      · simp [q27, add_assoc]
      · simp [q27, add_assoc]
    rw [hX_eq]
    have hmem : ∀ k, q85 k ∈ Submodule.span ℝ (Set.range q85) :=
      fun k => Submodule.subset_span ⟨k, rfl⟩
    repeat apply Submodule.add_mem
    all_goals exact Submodule.smul_mem _ _ (hmem _)
  · intro hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨k, rfl⟩; exact q91 k
    · exact ⟨by simp, by simp, by simp⟩
    · intro x y _ _ ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.transpose_add]; calc xᵀ + yᵀ + (x + y) = (xᵀ + x) + (yᵀ + y) := by abel
          _ = 0 := by rw [hx1, hy1, add_zero]
      · rw [Matrix.add_mul, Matrix.mul_add, hx2, hy2]
      · rw [Matrix.add_mul, Matrix.mul_add, hx3, hy3]
    · intro c x _ ⟨hx1, hx2, hx3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.transpose_smul, ← smul_add, hx1, smul_zero]
      · rw [Matrix.smul_mul, Matrix.mul_smul, hx2]
      · rw [Matrix.smul_mul, Matrix.mul_smul, hx3]

lemma q93 (X : Mat 8) :
    LieAlgebraMember q71 X ↔
      X ∈ Submodule.span ℝ (Set.range (fun i : Fin 3 => q85 (Sum.inl i))) := by
  rw [q90, q89]
  constructor
  · rintro ⟨⟨hskew, hJ1, hJ2⟩, hXP⟩
    have h1 := hJ1; have h2 := hJ2
    rw [q48 X, q67, q61, q61, q53] at h1
    rw [q48 X, q68, q61, q61, q53] at h2
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h1 h2
    have hlr := q35 (q47 X) h1.2.2.2 h2.2.2.2
    have hsk := hskew
    rw [q48 X, q60, q56, ← q54, q53] at hsk
    have hd0 : q47 X 0 0 = 0 := by
      have := congr_fun (congr_fun hsk.2.2.2 0) 0; simp at this; linarith
    have hP := hXP
    rw [q48 X, q69, q61, ← q54, q53] at hP
    have hul0 : q44 X = 0 := by simpa using hP.1
    have hll0 : q46 X = 0 := by simpa using hP.2.2.1
    have hur0 : q45 X = 0 := by
      have := hsk.2.1; rw [hll0, Matrix.transpose_zero, zero_add] at this; exact this
    have hX_eq : X =
        q47 X 1 0 • q85 (Sum.inl 0) + q47 X 2 0 • q85 (Sum.inl 1) + q47 X 3 0 • q85 (Sum.inl 2) := by
      conv_lhs => rw [q48 X, hul0, hur0, hll0, hlr, hd0]
      simp [q85, q59, q56, q27, add_assoc]
    rw [hX_eq]
    have hmem : ∀ i : Fin 3, q85 (Sum.inl i) ∈ Submodule.span ℝ (Set.range (fun i : Fin 3 => q85 (Sum.inl i))) :=
      fun i => Submodule.subset_span ⟨i, rfl⟩
    apply Submodule.add_mem; apply Submodule.add_mem
    all_goals exact Submodule.smul_mem _ _ (hmem _)
  · intro hX
    have hsub : Submodule.span ℝ (Set.range (fun i : Fin 3 => q85 (Sum.inl i))) ≤
        Submodule.span ℝ (Set.range q85) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
    refine ⟨(q89 X).mp ((q92 X).mpr (hsub hX)), ?_⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [q85, q69, q61, q54]
    · simp
    · intro x y _ _ hx hy; rw [Matrix.add_mul, hx, hy, add_zero]
    · intro c x _ hx; rw [Matrix.smul_mul, hx, smul_zero]

/-! ### Section 4b: Structure constants q101 and Lie bracket verification via Z[sqrt 2] -/

structure QuatZ where
  q0 : ZSqrt2
  q1 : ZSqrt2
  q2 : ZSqrt2
  q3 : ZSqrt2
  deriving DecidableEq

namespace QuatZ
def q4 : QuatZ := ⟨0, 0, 0, 0⟩
def q8 (x y : QuatZ) : QuatZ := ⟨x.q0 + y.q0, x.q1 + y.q1, x.q2 + y.q2, x.q3 + y.q3⟩
def q10 (x y : QuatZ) : QuatZ := ⟨x.q0 - y.q0, x.q1 - y.q1, x.q2 - y.q2, x.q3 - y.q3⟩
def q94 (c : ZSqrt2) (x : QuatZ) : QuatZ := ⟨c * x.q0, c * x.q1, c * x.q2, c * x.q3⟩
def q11 (a q85 : QuatZ) : QuatZ :=
  ⟨a.q0 * q85.q0 - a.q1 * q85.q1 - a.q2 * q85.q2 - a.q3 * q85.q3,
   a.q0 * q85.q1 + a.q1 * q85.q0 + a.q2 * q85.q3 - a.q3 * q85.q2,
   a.q0 * q85.q2 - a.q1 * q85.q3 + a.q2 * q85.q0 + a.q3 * q85.q1,
   a.q0 * q85.q3 + a.q1 * q85.q2 - a.q2 * q85.q1 + a.q3 * q85.q0⟩

noncomputable def q12 (x : QuatZ) : Mat 4 :=
  q27 (ZSqrt2.q12 x.q0) (ZSqrt2.q12 x.q1) (ZSqrt2.q12 x.q2) (ZSqrt2.q12 x.q3)

lemma q13 : q12 q4 = 0 := by simp [q12, q4, ZSqrt2.q13, q36]
lemma q17 (x y : QuatZ) : q12 (q8 x y) = q12 x + q12 y := by
  simp [q12, q8, ZSqrt2.q17, q38]
lemma q19 (x y : QuatZ) : q12 (q10 x y) = q12 x - q12 y := by
  simp [q12, q10, ZSqrt2.q19, q39]
lemma q95 (c : ZSqrt2) (x : QuatZ) : q12 (q94 c x) = ZSqrt2.q12 c • q12 x := by
  simp [q12, q94, ZSqrt2.q20, q40]
lemma q20 (x y : QuatZ) : q12 (q11 x y) = q12 x * q12 y := by
  simp [q12, q11, ZSqrt2.q20, ZSqrt2.q17, ZSqrt2.q19, q29]
end QuatZ

structure BlkZ where
  a : QuatZ
  q85 : QuatZ
  c : QuatZ
  d : QuatZ
  deriving DecidableEq

namespace BlkZ
def q4 : BlkZ := ⟨QuatZ.q4, QuatZ.q4, QuatZ.q4, QuatZ.q4⟩
def q8 (x y : BlkZ) : BlkZ := ⟨QuatZ.q8 x.a y.a, QuatZ.q8 x.q85 y.q85, QuatZ.q8 x.c y.c, QuatZ.q8 x.d y.d⟩
def q10 (x y : BlkZ) : BlkZ := ⟨QuatZ.q10 x.a y.a, QuatZ.q10 x.q85 y.q85, QuatZ.q10 x.c y.c, QuatZ.q10 x.d y.d⟩
def q94 (s : ZSqrt2) (x : BlkZ) : BlkZ := ⟨QuatZ.q94 s x.a, QuatZ.q94 s x.q85, QuatZ.q94 s x.c, QuatZ.q94 s x.d⟩
def q11 (x y : BlkZ) : BlkZ :=
  ⟨QuatZ.q8 (QuatZ.q11 x.a y.a) (QuatZ.q11 x.q85 y.c),
   QuatZ.q8 (QuatZ.q11 x.a y.q85) (QuatZ.q11 x.q85 y.d),
   QuatZ.q8 (QuatZ.q11 x.c y.a) (QuatZ.q11 x.d y.c),
   QuatZ.q8 (QuatZ.q11 x.c y.q85) (QuatZ.q11 x.d y.d)⟩

noncomputable def q12 (x : BlkZ) : Mat 8 :=
  q43 (QuatZ.q12 x.a) (QuatZ.q12 x.q85) (QuatZ.q12 x.c) (QuatZ.q12 x.d)

lemma q13 : q12 q4 = 0 := by simp [q12, q4, QuatZ.q13, q54]
lemma q17 (x y : BlkZ) : q12 (q8 x y) = q12 x + q12 y := by
  simp [q12, q8, QuatZ.q17, q56]
lemma q19 (x y : BlkZ) : q12 (q10 x y) = q12 x - q12 y := by
  simp [q12, q10, QuatZ.q19, q57]
lemma q95 (s : ZSqrt2) (x : BlkZ) : q12 (q94 s x) = ZSqrt2.q12 s • q12 x := by
  simp [q12, q94, QuatZ.q95, q59]
lemma q20 (x y : BlkZ) : q12 (q11 x y) = q12 x * q12 y := by
  simp [q12, q11, QuatZ.q17, QuatZ.q20, q61]
end BlkZ

def q96 : Fin 3 ⊕ Fin 7 → Fin 10
  | Sum.inl i => ⟨i.val, by omega⟩
  | Sum.inr j => ⟨j.val + 3, by omega⟩

def q97 : Fin 3 ⊕ Fin 7 → BlkZ
  | Sum.inl 0 => ⟨QuatZ.q4, QuatZ.q4, QuatZ.q4, ⟨0, 1, 0, 0⟩⟩
  | Sum.inl 1 => ⟨QuatZ.q4, QuatZ.q4, QuatZ.q4, ⟨0, 0, 1, 0⟩⟩
  | Sum.inl 2 => ⟨QuatZ.q4, QuatZ.q4, QuatZ.q4, ⟨0, 0, 0, 1⟩⟩
  | Sum.inr 0 => ⟨⟨0, ZSqrt2.q6, 0, 0⟩, QuatZ.q4, QuatZ.q4, QuatZ.q4⟩
  | Sum.inr 1 => ⟨⟨0, 0, ZSqrt2.q6, 0⟩, QuatZ.q4, QuatZ.q4, QuatZ.q4⟩
  | Sum.inr 2 => ⟨⟨0, 0, 0, 1⟩, QuatZ.q4, QuatZ.q4, QuatZ.q4⟩
  | Sum.inr 3 => ⟨QuatZ.q4, ⟨-ZSqrt2.q6, 0, 0, 0⟩, ⟨ZSqrt2.q6, 0, 0, 0⟩, QuatZ.q4⟩
  | Sum.inr 4 => ⟨QuatZ.q4, ⟨0, ZSqrt2.q6, 0, 0⟩, ⟨0, ZSqrt2.q6, 0, 0⟩, QuatZ.q4⟩
  | Sum.inr 5 => ⟨QuatZ.q4, ⟨0, 0, ZSqrt2.q6, 0⟩, ⟨0, 0, ZSqrt2.q6, 0⟩, QuatZ.q4⟩
  | Sum.inr 6 => ⟨QuatZ.q4, ⟨0, 0, 0, ZSqrt2.q6⟩, ⟨0, 0, 0, ZSqrt2.q6⟩, QuatZ.q4⟩

lemma q98 (k : Fin 3 ⊕ Fin 7) : q85 k = BlkZ.q12 (q97 k) := by
  rcases k with k | k <;> fin_cases k <;>
    simp [q85, q97, BlkZ.q12, QuatZ.q12, QuatZ.q4, q27,
      ZSqrt2.q13, ZSqrt2.q14, ZSqrt2.q16, ZSqrt2.q18, neg_smul]

def q99 (i j k : ℕ) : ZSqrt2 :=
  match i, j, k with
  | 0, 1, 2 => ZSqrt2.q7 2
  | 0, 2, 1 => ZSqrt2.q7 (-2)
  | 0, 6, 7 => ZSqrt2.q7 1
  | 0, 7, 6 => ZSqrt2.q7 (-1)
  | 0, 8, 9 => ZSqrt2.q7 1
  | 0, 9, 8 => ZSqrt2.q7 (-1)
  | 1, 2, 0 => ZSqrt2.q7 2
  | 1, 6, 8 => ZSqrt2.q7 1
  | 1, 7, 9 => ZSqrt2.q7 (-1)
  | 1, 8, 6 => ZSqrt2.q7 (-1)
  | 1, 9, 7 => ZSqrt2.q7 1
  | 2, 6, 9 => ZSqrt2.q7 1
  | 2, 7, 8 => ZSqrt2.q7 1
  | 2, 8, 7 => ZSqrt2.q7 (-1)
  | 2, 9, 6 => ZSqrt2.q7 (-1)
  | 3, 4, 5 => ZSqrt2.q7 4
  | 3, 5, 4 => ZSqrt2.q7 (-2)
  | 3, 6, 7 => -ZSqrt2.q6
  | 3, 7, 6 => ZSqrt2.q6
  | 3, 8, 9 => ZSqrt2.q6
  | 3, 9, 8 => -ZSqrt2.q6
  | 4, 5, 3 => ZSqrt2.q7 2
  | 4, 6, 8 => -ZSqrt2.q6
  | 4, 7, 9 => -ZSqrt2.q6
  | 4, 8, 6 => ZSqrt2.q6
  | 4, 9, 7 => ZSqrt2.q6
  | 5, 6, 9 => ZSqrt2.q7 (-1)
  | 5, 7, 8 => ZSqrt2.q7 1
  | 5, 8, 7 => ZSqrt2.q7 (-1)
  | 5, 9, 6 => ZSqrt2.q7 1
  | 6, 7, 0 => ZSqrt2.q7 4
  | 6, 7, 3 => ⟨0, -2⟩
  | 6, 8, 1 => ZSqrt2.q7 4
  | 6, 8, 4 => ⟨0, -2⟩
  | 6, 9, 2 => ZSqrt2.q7 4
  | 6, 9, 5 => ZSqrt2.q7 (-4)
  | 7, 8, 2 => ZSqrt2.q7 4
  | 7, 8, 5 => ZSqrt2.q7 4
  | 7, 9, 1 => ZSqrt2.q7 (-4)
  | 7, 9, 4 => ⟨0, -2⟩
  | 8, 9, 0 => ZSqrt2.q7 4
  | 8, 9, 3 => ⟨0, 2⟩
  | _, _, _ => 0

def q100 (i j k : Fin 3 ⊕ Fin 7) : ZSqrt2 :=
  let ni := (q96 i).val
  let nj := (q96 j).val
  let nk := (q96 k).val
  if ni < nj then q99 ni nj nk
  else if nj < ni then -q99 nj ni nk
  else 0

noncomputable def q101 : Coeff 3 := fun i j k => ZSqrt2.q12 (q100 i j k)

def q102 (f : Fin 3 ⊕ Fin 7 → BlkZ) : BlkZ :=
  BlkZ.q8 (BlkZ.q8 (BlkZ.q8 (f (Sum.inl 0)) (f (Sum.inl 1)))
    (BlkZ.q8 (f (Sum.inl 2)) (f (Sum.inr 0))))
    (BlkZ.q8 (BlkZ.q8 (BlkZ.q8 (f (Sum.inr 1)) (f (Sum.inr 2)))
      (BlkZ.q8 (f (Sum.inr 3)) (f (Sum.inr 4))))
      (BlkZ.q8 (f (Sum.inr 5)) (f (Sum.inr 6))))

lemma q103 (f : Fin 3 ⊕ Fin 7 → BlkZ) :
    BlkZ.q12 (q102 f) = ∑ k : Fin 3 ⊕ Fin 7, BlkZ.q12 (f k) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_seven]
  simp only [q102, BlkZ.q17]
  abel

lemma q104 :
    ∀ i j : Fin 3 ⊕ Fin 7,
      BlkZ.q10 (BlkZ.q11 (q97 i) (q97 j)) (BlkZ.q11 (q97 j) (q97 i)) =
        q102 (fun k => BlkZ.q94 (q100 i j k) (q97 k)) := by
  decide

lemma q105 (i j : Fin 3 ⊕ Fin 7) :
    q85 i * q85 j - q85 j * q85 i = ∑ k : Fin 3 ⊕ Fin 7, q101 i j k • q85 k := by
  rw [q98 i, q98 j, ← BlkZ.q20, ← BlkZ.q20, ← BlkZ.q19,
    q104 i j, q103]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [BlkZ.q95, ← q98 k]; rfl

/-! ### Section 5: The 3-form q109, non-genericity, and q71-invariance -/

def q106 (x y : Fin 7) : ℤ := if x = y then 1 else 0

def q107 (i j k : Fin 7) (a : Fin 3 → Fin 7) : ℤ :=
  q106 i (a 0) * (q106 j (a 1) * q106 k (a 2) - q106 j (a 2) * q106 k (a 1)) -
  q106 i (a 1) * (q106 j (a 0) * q106 k (a 2) - q106 j (a 2) * q106 k (a 0)) +
  q106 i (a 2) * (q106 j (a 0) * q106 k (a 1) - q106 j (a 1) * q106 k (a 0))

lemma q108 (i j k : Fin 7) (a : Fin 3 → Fin 7) :
    triple i j k a = (q107 i j k a : ℝ) := by
  have hM : (Matrix.of (fun r s : Fin 3 => if (![i,j,k] : Fin 3 → Fin 7) r = a s then (1 : ℝ) else 0)) =
      Matrix.of (fun r s : Fin 3 => (q106 (![i,j,k] r) (a s) : ℝ)) := by
    ext r s; simp [q106]
  unfold triple q107
  rw [hM, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring

noncomputable def q109 : Form 3 :=
  fun a => 4 * (triple 0 3 4 a - triple 0 5 6 a - triple 1 3 5 a - triple 1 4 6 a)

def q110 (a : Fin 3 → Fin 7) : ℤ :=
  4 * (q107 0 3 4 a - q107 0 5 6 a - q107 1 3 5 a - q107 1 4 6 a)

lemma q111 (a : Fin 3 → Fin 7) : q109 a = (q110 a : ℝ) := by
  simp only [q109, q110, q108, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]

lemma q112 (i j k : Fin 7) : IsAlternating (triple i j k) := by
  constructor
  · intro a hni
    have hex : ∃ r s : Fin 3, r ≠ s ∧ a r = a s := by
      by_contra h
      push Not at h
      exact hni fun r s hrs => by_contra fun hne => h r s hne hrs
    rcases hex with ⟨r, s, hrs, hars⟩
    exact Matrix.det_zero_of_column_eq hrs (fun t => by simp [hars])
  · intro a s
    unfold triple signR
    have hsub : Matrix.of (fun r t : Fin 3 => if (![i, j, k] : Fin 3 → Fin 7) r = (a ∘ s) t then (1 : ℝ) else 0) =
        (Matrix.of (fun r t : Fin 3 => if (![i, j, k] : Fin 3 → Fin 7) r = a t then (1 : ℝ) else 0)).submatrix id s := by
      ext r t; rfl
    rw [hsub, Matrix.det_permute']

lemma q113 : IsAlternating q109 := by
  have h1 := q112 0 3 4
  have h2 := q112 0 5 6
  have h3 := q112 1 3 5
  have h4 := q112 1 4 6
  constructor
  · intro a hni; simp [q109, h1.1 a hni, h2.1 a hni, h3.1 a hni, h4.1 a hni]
  · intro a s; simp [q109, h1.2 a s, h2.2 a s, h3.2 a s, h4.2 a s]; ring

lemma q114 : q109 ≠ 0 := by
  intro h
  have h0 : q109 ![0, 3, 4] = 0 := congr_fun h ![0, 3, 4]
  simp [q109, triple, Matrix.det_fin_three] at h0

lemma q115 (j k : Fin 7) : q109 ![2, j, k] = 0 := by
  have ht : ∀ p q r : Fin 7, p ≠ 2 → q ≠ 2 → r ≠ 2 → triple p q r ![2, j, k] = 0 := by
    intro p q r hp hq hr
    apply Matrix.det_eq_zero_of_column_eq_zero (0 : Fin 3)
    intro t
    fin_cases t <;> simp [hp, hq, hr]
  simp [q109, ht 0 3 4 (by decide) (by decide) (by decide),
    ht 0 5 6 (by decide) (by decide) (by decide),
    ht 1 3 5 (by decide) (by decide) (by decide),
    ht 1 4 6 (by decide) (by decide) (by decide)]

lemma q116 (x : Fin 7) : canonical ![x, 1, 6] = if x = 0 then 1 else 0 := by
  fin_cases x <;> simp [canonical, triple, Matrix.det_fin_three]
lemma q117 (x : Fin 7) : canonical ![x, 0, 6] = if x = 1 then -1 else 0 := by
  fin_cases x <;> simp [canonical, triple, Matrix.det_fin_three]
lemma q118 (x : Fin 7) : canonical ![x, 3, 6] = if x = 2 then 1 else 0 := by
  fin_cases x <;> simp [canonical, triple, Matrix.det_fin_three]
lemma q119 (x : Fin 7) : canonical ![x, 2, 6] = if x = 3 then -1 else 0 := by
  fin_cases x <;> simp [canonical, triple, Matrix.det_fin_three]
lemma q120 (x : Fin 7) : canonical ![x, 5, 6] = if x = 4 then 1 else 0 := by
  fin_cases x <;> simp [canonical, triple, Matrix.det_fin_three]
lemma q121 (x : Fin 7) : canonical ![x, 4, 6] = if x = 5 then -1 else 0 := by
  fin_cases x <;> simp [canonical, triple, Matrix.det_fin_three]
lemma q122 (x : Fin 7) : canonical ![x, 0, 1] = if x = 6 then 1 else 0 := by
  fin_cases x <;> simp [canonical, triple, Matrix.det_fin_three]

lemma q123 : ¬ IsGeneric q109 := by
  rintro ⟨A, hdet, hwA⟩
  set B := A⁻¹
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have hAB_entry : ∀ r s : Fin 7, ∑ t : Fin 7, A r t * B t s = if r = s then 1 else 0 := by
    intro r s
    have := congr_fun (congr_fun hAB r) s
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hkey : ∀ p q : Fin 7, ∑ x : Fin 7, canonical ![x, p, q] * A x 2 = 0 := by
    intro p q
    have h0 : ∑ j : Fin 7, ∑ k : Fin 7, q109 ![2, j, k] * B j p * B k q = 0 := by
      simp [q115]
    have h1 : ∑ j : Fin 7, ∑ k : Fin 7, q109 ![2, j, k] * B j p * B k q =
        ∑ f : Fin 3 → Fin 7, canonical f * A (f 0) 2 *
          (∑ j : Fin 7, A (f 1) j * B j p) * (∑ k : Fin 7, A (f 2) k * B k q) := by
      have hstep : ∀ j k : Fin 7, q109 ![2, j, k] * B j p * B k q =
          ∑ f : Fin 3 → Fin 7, canonical f * A (f 0) 2 * (A (f 1) j * B j p) * (A (f 2) k * B k q) := by
        intro j k
        rw [hwA, pullback, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      simp_rw [hstep]
      trans ∑ j : Fin 7, ∑ f : Fin 3 → Fin 7, ∑ k : Fin 7,
          canonical f * A (f 0) 2 * (A (f 1) j * B j p) * (A (f 2) k * B k q)
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
    rw [h1] at h0
    simp_rw [hAB_entry] at h0
    have hsum_eq : ∑ f : Fin 3 → Fin 7, (canonical f * A (f 0) 2 *
        (if f 1 = p then (1 : ℝ) else 0)) * (if f 2 = q then (1 : ℝ) else 0) =
        ∑ x : Fin 7, canonical ![x, p, q] * A x 2 := by
      let e : (Fin 3 → Fin 7) ≃ Fin 7 × Fin 7 × Fin 7 :=
        { toFun := fun f => (f 0, f 1, f 2)
          invFun := fun t => ![t.1, t.2.1, t.2.2]
          left_inv := fun f => by ext r; fin_cases r <;> rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← Equiv.sum_comp e.symm]
      simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, mul_one]
        · intro y _ hy; simp only [hy, ↓reduceIte, mul_zero]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      · intro y _ hy
        refine Finset.sum_eq_zero fun z _ => ?_
        simp only [hy, ↓reduceIte, mul_zero, zero_mul]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hsum_eq] at h0
    exact h0
  have hcol2 : ∀ x : Fin 7, A x 2 = 0 := by
    intro x; fin_cases x
    · have := hkey 1 6; simp [q116] at this; exact this
    · have := hkey 0 6; simp [q117] at this; exact this
    · have := hkey 3 6; simp [q118] at this; exact this
    · have := hkey 2 6; simp [q119] at this; exact this
    · have := hkey 5 6; simp [q120] at this; exact this
    · have := hkey 4 6; simp [q121] at this; exact this
    · have := hkey 0 1; simp [q122] at this; exact this
  exact hdet (Matrix.det_eq_zero_of_column_eq_zero 2 hcol2)

/-! ### Section 5b: q71-invariance of m and q109 -/

def q124 (q0 q1 q2 q3 : ℝ) : Mat 7 := q63 1 (q27 q0 q1 q2 q3)

def q125 : Mat 4 := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
def q126 : Mat 4 := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

def q127 : Mat 7 := q63 0 q125
def q128 : Mat 7 := q63 0 q126

lemma q129 (q0 q1 q2 q3 : ℝ) (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    (q124 q0 q1 q2 q3)ᵀ * q124 q0 q1 q2 q3 = 1 := by
  rw [q124, q65, q66, Matrix.transpose_one, Matrix.one_mul,
    q30, hq, one_smul, q64]

lemma q130 (q0 q1 q2 q3 : ℝ) :
    (q27 q0 q1 q2 q3).det = (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  simp [q27, q22, q23, q24]
  ring

lemma q131 (q0 q1 q2 q3 : ℝ) (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    (q124 q0 q1 q2 q3).det = 1 := by
  have hstep : ∀ (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      M 0 0 = 1 → (∀ j : Fin n, M 0 j.succ = 0) →
      M.det = (M.submatrix Fin.succ Fin.succ).det := by
    intro n M h00 h0s
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [h00, h0s]
  have h1 : (q124 q0 q1 q2 q3).det = ((q124 q0 q1 q2 q3).submatrix Fin.succ Fin.succ).det := by
    apply hstep; · simp [q124, q63]
    · intro j; fin_cases j <;> simp [q124, q63]
  have h2 : ((q124 q0 q1 q2 q3).submatrix Fin.succ Fin.succ).det =
      (((q124 q0 q1 q2 q3).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
    apply hstep; · simp [q124, q63]
    · intro j; fin_cases j <;> simp [q124, q63]
  have h3 : (((q124 q0 q1 q2 q3).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det =
      ((((q124 q0 q1 q2 q3).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
    apply hstep; · simp [q124, q63]
    · intro j; fin_cases j <;> simp [q124, q63]
  have h4 : ((((q124 q0 q1 q2 q3).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ) =
      q27 q0 q1 q2 q3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q124, q63]
  rw [h1, h2, h3, h4, q130, hq]; norm_num

lemma q132 (q0 q1 q2 q3 : ℝ) (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    (q27 q0 q1 q2 q3)ᵀ * q125 * q27 q0 q1 q2 q3 = q125 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q27, q125, q22, q23, q24, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith

lemma q133 (q0 q1 q2 q3 : ℝ) (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    (q27 q0 q1 q2 q3)ᵀ * q126 * q27 q0 q1 q2 q3 = q126 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q27, q126, q22, q23, q24, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith

lemma q134 (q0 q1 q2 q3 : ℝ) (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    (q124 q0 q1 q2 q3)ᵀ * q127 * q124 q0 q1 q2 q3 = q127 := by
  rw [q124, q127, q65, q66, q66, q132 q0 q1 q2 q3 hq]
  simp

lemma q135 (q0 q1 q2 q3 : ℝ) (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    (q124 q0 q1 q2 q3)ᵀ * q128 * q124 q0 q1 q2 q3 = q128 := by
  rw [q124, q128, q65, q66, q66, q133 q0 q1 q2 q3 hq]
  simp

def q136 (i j : Fin 7) : ℤ :=
  if (i = 3 ∧ j = 4) ∨ (i = 6 ∧ j = 5) then 1
  else if (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 6) then -1
  else 0

def q137 (i j : Fin 7) : ℤ :=
  if (i = 3 ∧ j = 5) ∨ (i = 4 ∧ j = 6) then 1
  else if (i = 5 ∧ j = 3) ∨ (i = 6 ∧ j = 4) then -1
  else 0

lemma q138 (i j : Fin 7) : q127 i j = (q136 i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [q127, q63, q125, q136]

lemma q139 (i j : Fin 7) : q128 i j = (q137 i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [q128, q63, q126, q137]

lemma q140 :
    ∀ i j k : Fin 7, q110 ![i, j, k] =
      4 * (q106 i 0 * q136 j k - q106 j 0 * q136 i k + q106 k 0 * q136 i j -
           q106 i 1 * q137 j k + q106 j 1 * q137 i k - q106 k 1 * q137 i j) := by
  decide

lemma q141 (a : Fin 3 → Fin 7) :
    q109 a = 4 * ((if a 0 = 0 then (1 : ℝ) else 0) * q127 (a 1) (a 2) -
               (if a 1 = 0 then 1 else 0) * q127 (a 0) (a 2) +
               (if a 2 = 0 then 1 else 0) * q127 (a 0) (a 1) -
               (if a 0 = 1 then 1 else 0) * q128 (a 1) (a 2) +
               (if a 1 = 1 then 1 else 0) * q128 (a 0) (a 2) -
               (if a 2 = 1 then 1 else 0) * q128 (a 0) (a 1)) := by
  have ha : a = ![a 0, a 1, a 2] := by ext t; fin_cases t <;> rfl
  rw [q111]
  conv_lhs => rw [ha]
  rw [q140]
  simp only [q138, q139, q106, Int.cast_mul, Int.cast_sub, Int.cast_add,
    Int.cast_ofNat, apply_ite Int.cast, Int.cast_one, Int.cast_zero]

lemma q142 {A : Mat 7} (u : Fin 7 → ℝ) (Ω : Mat 7) (a0 a1 a2 : Fin 7) :
    ∑ f : Fin 3 → Fin 7, u (f 0) * Ω (f 1) (f 2) * (A (f 0) a0 * A (f 1) a1 * A (f 2) a2) =
      (∑ x : Fin 7, u x * A x a0) * (Aᵀ * Ω * A) a1 a2 := by
  let e : (Fin 3 → Fin 7) ≃ Fin 7 × Fin 7 × Fin 7 :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun f => by ext t; fin_cases t <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

lemma q143 (q0 q1 q2 q3 : ℝ) (hq : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    pullback (q124 q0 q1 q2 q3) q109 = q109 := by
  set A := q124 q0 q1 q2 q3
  have hO0 : Aᵀ * q127 * A = q127 := q134 q0 q1 q2 q3 hq
  have hO1 : Aᵀ * q128 * A = q128 := q135 q0 q1 q2 q3 hq
  have hA0 : ∀ i : Fin 7, A 0 i = if i = 0 then 1 else 0 := by
    intro i; fin_cases i <;> simp [A, q124, q63]
  have hA1 : ∀ i : Fin 7, A 1 i = if i = 1 then 1 else 0 := by
    intro i; fin_cases i <;> simp [A, q124, q63]
  have hterm : ∀ (c0 : Fin 7) (Ω : Mat 7) (_ : Aᵀ * Ω * A = Ω)
      (_ : ∀ i : Fin 7, A c0 i = if i = c0 then 1 else 0) (p q r : Fin 7),
      ∑ f : Fin 3 → Fin 7, (if f 0 = c0 then (1 : ℝ) else 0) * Ω (f 1) (f 2) *
        (A (f 0) p * A (f 1) q * A (f 2) r) = (if p = c0 then 1 else 0) * Ω q r := by
    intro c0 Ω hΩ hAc p q r
    rw [q142 (fun x => if x = c0 then 1 else 0) Ω p q r, hΩ]
    simp [hAc]
  have hperm1 : ∀ (c0 : Fin 7) (Ω : Mat 7) (_ : Aᵀ * Ω * A = Ω)
      (_ : ∀ i : Fin 7, A c0 i = if i = c0 then 1 else 0) (p q r : Fin 7),
      ∑ f : Fin 3 → Fin 7, (if f 1 = c0 then (1 : ℝ) else 0) * Ω (f 0) (f 2) *
        (A (f 0) p * A (f 1) q * A (f 2) r) = (if q = c0 then 1 else 0) * Ω p r := by
    intro c0 Ω hΩ hAc p q r
    let sw : (Fin 3 → Fin 7) ≃ (Fin 3 → Fin 7) :=
      { toFun := fun f => ![f 1, f 0, f 2]
        invFun := fun f => ![f 1, f 0, f 2]
        left_inv := fun f => by ext t; fin_cases t <;> rfl
        right_inv := fun f => by ext t; fin_cases t <;> rfl }
    rw [← Equiv.sum_comp sw]
    have hsw : ∀ f : Fin 3 → Fin 7,
        (if sw f 1 = c0 then (1 : ℝ) else 0) * Ω (sw f 0) (sw f 2) *
          (A (sw f 0) p * A (sw f 1) q * A (sw f 2) r) =
        (if f 0 = c0 then (1 : ℝ) else 0) * Ω (f 1) (f 2) *
          (A (f 0) q * A (f 1) p * A (f 2) r) := by
      intro f
      have h0 : sw f 0 = f 1 := rfl
      have h1 : sw f 1 = f 0 := rfl
      have h2 : sw f 2 = f 2 := rfl
      rw [h0, h1, h2]; ring
    simp_rw [hsw]
    exact hterm c0 Ω hΩ hAc q p r
  have hperm2 : ∀ (c0 : Fin 7) (Ω : Mat 7) (_ : Aᵀ * Ω * A = Ω)
      (_ : ∀ i : Fin 7, A c0 i = if i = c0 then 1 else 0) (p q r : Fin 7),
      ∑ f : Fin 3 → Fin 7, (if f 2 = c0 then (1 : ℝ) else 0) * Ω (f 0) (f 1) *
        (A (f 0) p * A (f 1) q * A (f 2) r) = (if r = c0 then 1 else 0) * Ω p q := by
    intro c0 Ω hΩ hAc p q r
    let cyc : (Fin 3 → Fin 7) ≃ (Fin 3 → Fin 7) :=
      { toFun := fun f => ![f 1, f 2, f 0]
        invFun := fun f => ![f 2, f 0, f 1]
        left_inv := fun f => by ext t; fin_cases t <;> rfl
        right_inv := fun f => by ext t; fin_cases t <;> rfl }
    rw [← Equiv.sum_comp cyc]
    have hsw : ∀ f : Fin 3 → Fin 7,
        (if cyc f 2 = c0 then (1 : ℝ) else 0) * Ω (cyc f 0) (cyc f 1) *
          (A (cyc f 0) p * A (cyc f 1) q * A (cyc f 2) r) =
        (if f 0 = c0 then (1 : ℝ) else 0) * Ω (f 1) (f 2) *
          (A (f 0) r * A (f 1) p * A (f 2) q) := by
      intro f
      have h0 : cyc f 0 = f 1 := rfl
      have h1 : cyc f 1 = f 2 := rfl
      have h2 : cyc f 2 = f 0 := rfl
      rw [h0, h1, h2]; ring
    simp_rw [hsw]
    exact hterm c0 Ω hΩ hAc r p q
  ext a
  unfold pullback
  simp_rw [Fin.prod_univ_three, q141]
  have hdist : ∀ f : Fin 3 → Fin 7,
      4 * ((if f 0 = 0 then (1 : ℝ) else 0) * q127 (f 1) (f 2) -
           (if f 1 = 0 then 1 else 0) * q127 (f 0) (f 2) +
           (if f 2 = 0 then 1 else 0) * q127 (f 0) (f 1) -
           (if f 0 = 1 then 1 else 0) * q128 (f 1) (f 2) +
           (if f 1 = 1 then 1 else 0) * q128 (f 0) (f 2) -
           (if f 2 = 1 then 1 else 0) * q128 (f 0) (f 1)) *
      (A (f 0) (a 0) * A (f 1) (a 1) * A (f 2) (a 2)) =
      4 * ((if f 0 = 0 then (1 : ℝ) else 0) * q127 (f 1) (f 2) * (A (f 0) (a 0) * A (f 1) (a 1) * A (f 2) (a 2)) -
           (if f 1 = 0 then 1 else 0) * q127 (f 0) (f 2) * (A (f 0) (a 0) * A (f 1) (a 1) * A (f 2) (a 2)) +
           (if f 2 = 0 then 1 else 0) * q127 (f 0) (f 1) * (A (f 0) (a 0) * A (f 1) (a 1) * A (f 2) (a 2)) -
           (if f 0 = 1 then 1 else 0) * q128 (f 1) (f 2) * (A (f 0) (a 0) * A (f 1) (a 1) * A (f 2) (a 2)) +
           (if f 1 = 1 then 1 else 0) * q128 (f 0) (f 2) * (A (f 0) (a 0) * A (f 1) (a 1) * A (f 2) (a 2)) -
           (if f 2 = 1 then 1 else 0) * q128 (f 0) (f 1) * (A (f 0) (a 0) * A (f 1) (a 1) * A (f 2) (a 2))) := by
    intro f; ring
  simp_rw [hdist, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hterm 0 q127 hO0 hA0, hperm1 0 q127 hO0 hA0, hperm2 0 q127 hO0 hA0,
      hterm 1 q128 hO1 hA1, hperm1 1 q128 hO1 hA1, hperm2 1 q128 hO1 hA1]

lemma q144 : ∀ h ∈ q71, ∃ A : Mat 7, A.transpose * A = 1 ∧ A.det = 1 ∧
    (∀ j : Fin 7, h * q85 (Sum.inr j) * h.transpose = ∑ i : Fin 7, A i j • q85 (Sum.inr i)) ∧
    pullback A q109 = q109 := by
  intro h hh
  rcases q79 hh with ⟨q0, q1, q2, q3, hq, hheq⟩
  refine ⟨q124 q0 q1 q2 q3, q129 q0 q1 q2 q3 hq, q131 q0 q1 q2 q3 hq, ?_,
    q143 q0 q1 q2 q3 hq⟩
  have hqi_eq : q22 = q27 0 1 0 0 := by simp [q27]
  have hqj_eq : q23 = q27 0 0 1 0 := by simp [q27]
  have hqk_eq : q24 = q27 0 0 0 1 := by simp [q27]
  have h1_eq : (1 : Mat 4) = q27 1 0 0 0 := q37.symm
  have hLneg : ∀ c0 c1 c2 c3 : ℝ, -q27 c0 c1 c2 c3 = q27 (-c0) (-c1) (-c2) (-c3) := by
    intro c0 c1 c2 c3; ext r s; simp [q27]; ring
  have hblk_comb : ∀ c0 c1 c2 c3 : ℝ,
      c0 • q85 (Sum.inr 3) + c1 • q85 (Sum.inr 4) + c2 • q85 (Sum.inr 5) + c3 • q85 (Sum.inr 6) =
      q43 0 (Real.sqrt 2 • (-(q27 c0 c1 c2 c3)ᵀ)) (Real.sqrt 2 • q27 c0 c1 c2 c3) 0 := by
    intro c0 c1 c2 c3
    rw [q28]
    simp only [q85, q59, q56, smul_zero, add_zero, q27]
    rw [q53]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · ext r s; simp [smul_neg]; ring
    · ext r s; simp; ring
  intro j
  rw [hheq, Fin.sum_univ_seven]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
    fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [q124, q63, q85, q60, q61]
  · simp [q124, q63, q85, q60, q61]
  · simp [q124, q63, q85, q60, q61]
  · have hA : q124 q0 q1 q2 q3 0 3 = 0 ∧ q124 q0 q1 q2 q3 1 3 = 0 ∧ q124 q0 q1 q2 q3 2 3 = 0 ∧
        q124 q0 q1 q2 q3 3 3 = q0 ∧ q124 q0 q1 q2 q3 4 3 = q1 ∧
        q124 q0 q1 q2 q3 5 3 = q2 ∧ q124 q0 q1 q2 q3 6 3 = q3 := by
      refine ⟨by simp [q124, q63], by simp [q124, q63], by simp [q124, q63],
        by simp [q124, q63, q27, q22, q23, q24], by simp [q124, q63, q27, q22, q23, q24],
        by simp [q124, q63, q27, q22, q23, q24], by simp [q124, q63, q27, q22, q23, q24]⟩
    simp only [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2,
      zero_smul, zero_add, hblk_comb]
    simp [q85, q60, q61]
  · have hA : q124 q0 q1 q2 q3 0 4 = 0 ∧ q124 q0 q1 q2 q3 1 4 = 0 ∧ q124 q0 q1 q2 q3 2 4 = 0 ∧
        q124 q0 q1 q2 q3 3 4 = -q1 ∧ q124 q0 q1 q2 q3 4 4 = q0 ∧
        q124 q0 q1 q2 q3 5 4 = q3 ∧ q124 q0 q1 q2 q3 6 4 = -q2 := by
      refine ⟨by simp [q124, q63], by simp [q124, q63], by simp [q124, q63],
        by simp [q124, q63, q27, q22, q23, q24], by simp [q124, q63, q27, q22, q23, q24],
        by simp [q124, q63, q27, q22, q23, q24], by simp [q124, q63, q27, q22, q23, q24]⟩
    simp only [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2,
      zero_smul, zero_add, hblk_comb]
    simp only [q85, q60, q61, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, smul_zero]
    rw [q53]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · rw [hqi_eq, q28, q28, q29, hLneg]
      simp only [q40, q41]; refine ⟨by ring, by ring, by ring, by ring⟩
    · rw [hqi_eq, q29]
      simp only [q40, q41]; refine ⟨by ring, by ring, by ring, by ring⟩
  · have hA : q124 q0 q1 q2 q3 0 5 = 0 ∧ q124 q0 q1 q2 q3 1 5 = 0 ∧ q124 q0 q1 q2 q3 2 5 = 0 ∧
        q124 q0 q1 q2 q3 3 5 = -q2 ∧ q124 q0 q1 q2 q3 4 5 = -q3 ∧
        q124 q0 q1 q2 q3 5 5 = q0 ∧ q124 q0 q1 q2 q3 6 5 = q1 := by
      refine ⟨by simp [q124, q63], by simp [q124, q63], by simp [q124, q63],
        by simp [q124, q63, q27, q22, q23, q24], by simp [q124, q63, q27, q22, q23, q24],
        by simp [q124, q63, q27, q22, q23, q24], by simp [q124, q63, q27, q22, q23, q24]⟩
    simp only [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2,
      zero_smul, zero_add, hblk_comb]
    simp only [q85, q60, q61, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, smul_zero]
    rw [q53]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · rw [hqj_eq, q28, q28, q29, hLneg]
      simp only [q40, q41]; refine ⟨by ring, by ring, by ring, by ring⟩
    · rw [hqj_eq, q29]
      simp only [q40, q41]; refine ⟨by ring, by ring, by ring, by ring⟩
  · have hA : q124 q0 q1 q2 q3 0 6 = 0 ∧ q124 q0 q1 q2 q3 1 6 = 0 ∧ q124 q0 q1 q2 q3 2 6 = 0 ∧
        q124 q0 q1 q2 q3 3 6 = -q3 ∧ q124 q0 q1 q2 q3 4 6 = q2 ∧
        q124 q0 q1 q2 q3 5 6 = -q1 ∧ q124 q0 q1 q2 q3 6 6 = q0 := by
      refine ⟨by simp [q124, q63], by simp [q124, q63], by simp [q124, q63],
        by simp [q124, q63, q27, q22, q23, q24], by simp [q124, q63, q27, q22, q23, q24],
        by simp [q124, q63, q27, q22, q23, q24], by simp [q124, q63, q27, q22, q23, q24]⟩
    simp only [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2,
      zero_smul, zero_add, hblk_comb]
    simp only [q85, q60, q61, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, smul_zero]
    rw [q53]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · rw [hqk_eq, q28, q28, q29, hLneg]
      simp only [q40, q41]; refine ⟨by ring, by ring, by ring, by ring⟩
    · rw [hqk_eq, q29]
      simp only [q40, q41]; refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### Section 6: Hodge star, differential, Maxwell, closedness, and Einstein -/

noncomputable def q145 (p q r s : Fin 7) : Form 4 :=
  fun a => (Matrix.of (fun u v : Fin 4 => if (![p, q, r, s] : Fin 4 → Fin 7) u = a v
    then (1 : ℝ) else 0)).det

def q146 (p q r s : Fin 7) (a : Fin 4 → Fin 7) : ℤ :=
  q106 p (a 0) * q107 q r s ![a 1, a 2, a 3] -
  q106 p (a 1) * q107 q r s ![a 0, a 2, a 3] +
  q106 p (a 2) * q107 q r s ![a 0, a 1, a 3] -
  q106 p (a 3) * q107 q r s ![a 0, a 1, a 2]

lemma q147 (p q r s : Fin 7) (a : Fin 4 → Fin 7) :
    q145 p q r s a = (q146 p q r s a : ℝ) := by
  unfold q145 q146
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hsub : ∀ v : Fin 4, ∀ f : Fin 3 → Fin 7, (∀ t, a (v.succAbove t) = f t) →
      (Matrix.of (fun u t : Fin 4 => if (![p, q, r, s] : Fin 4 → Fin 7) u = a t then (1 : ℝ) else 0)).submatrix
        Fin.succ v.succAbove =
      Matrix.of (fun u t : Fin 3 => if (![q, r, s] : Fin 3 → Fin 7) u = f t then (1 : ℝ) else 0) := by
    intro v f hf; ext u t; simp only [Matrix.submatrix_apply, Matrix.of_apply, hf]; fin_cases u <;> rfl
  have h0 := hsub 0 ![a 1, a 2, a 3] (fun t => by fin_cases t <;> rfl)
  have h1 := hsub 1 ![a 0, a 2, a 3] (fun t => by fin_cases t <;> rfl)
  have h2 := hsub 2 ![a 0, a 1, a 3] (fun t => by fin_cases t <;> rfl)
  have h3 := hsub 3 ![a 0, a 1, a 2] (fun t => by fin_cases t <;> rfl)
  rw [h0, h1, h2, h3]
  change (-1 : ℝ) ^ (0 : Fin 4).val * (if p = a 0 then 1 else 0) * triple q r s ![a 1, a 2, a 3] +
    (-1 : ℝ) ^ (1 : Fin 4).val * (if p = a 1 then 1 else 0) * triple q r s ![a 0, a 2, a 3] +
    (-1 : ℝ) ^ (2 : Fin 4).val * (if p = a 2 then 1 else 0) * triple q r s ![a 0, a 1, a 3] +
    (-1 : ℝ) ^ (3 : Fin 4).val * (if p = a 3 then 1 else 0) * triple q r s ![a 0, a 1, a 2] = _
  simp only [q108, q106, Int.cast_sub, Int.cast_add, Int.cast_mul,
    apply_ite Int.cast, Int.cast_one, Int.cast_zero]
  split_ifs <;> norm_num <;> ring

lemma q148 (p q r s : Fin 7) : IsAlternating (q145 p q r s) := by
  constructor
  · intro a hni
    have hex : ∃ u v : Fin 4, u ≠ v ∧ a u = a v := by
      by_contra h; push Not at h
      exact hni fun u v huv => by_contra fun hne => h u v hne huv
    rcases hex with ⟨u, v, huv, hauv⟩
    exact Matrix.det_zero_of_column_eq huv (fun t => by simp [hauv])
  · intro a σ
    unfold q145 signR
    have hsub : Matrix.of (fun u t : Fin 4 => if (![p, q, r, s] : Fin 4 → Fin 7) u = (a ∘ σ) t then (1 : ℝ) else 0) =
        (Matrix.of (fun u t : Fin 4 => if (![p, q, r, s] : Fin 4 → Fin 7) u = a t then (1 : ℝ) else 0)).submatrix id σ := by
      ext u t; rfl
    rw [hsub, Matrix.det_permute']

lemma q149 {k : ℕ} (s t : Equiv.Perm (Fin k)) : signR (s * t) = signR s * signR t := by
  simp [signR, map_mul]

lemma q150 {k : ℕ} (s : Equiv.Perm (Fin k)) : signR s * signR s = 1 := by
  have h : (Equiv.Perm.sign s : ℤ) * (Equiv.Perm.sign s : ℤ) = 1 := by
    cases Int.units_eq_one_or (Equiv.Perm.sign s) with
    | inl h => simp [h]
    | inr h => simp [h]
  unfold signR
  exact_mod_cast h

lemma q151 {k : ℕ} (s : Equiv.Perm (Fin k)) : signR s⁻¹ = signR s := by
  simp [signR, Equiv.Perm.sign_inv]

lemma q152 (a : Fin 7 → Fin 7) (σ : Equiv.Perm (Fin 7)) :
    epsilon (a ∘ σ) = signR σ * epsilon a := by
  unfold epsilon signR
  have hsub : Matrix.of (fun i j : Fin 7 => if i = (a ∘ σ) j then (1 : ℝ) else 0) =
      (Matrix.of (fun i j : Fin 7 => if i = a j then (1 : ℝ) else 0)).submatrix id σ := by
    ext i j; rfl
  rw [hsub, Matrix.det_permute']

/-- Extend a permutation of Fin 3 to Fin 7 by fixing {3,4,5,6}. -/
def q153 (s : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 7) where
  toFun i := if h : i.val < 3 then ⟨(s ⟨i.val, h⟩).val, by omega⟩ else i
  invFun i := if h : i.val < 3 then ⟨(s.symm ⟨i.val, h⟩).val, by omega⟩ else i
  left_inv i := by
    by_cases h : i.val < 3
    · have h2 : (s ⟨i.val, h⟩).val < 3 := (s ⟨i.val, h⟩).isLt
      simp [h, h2]
    · simp [h]
  right_inv i := by
    by_cases h : i.val < 3
    · have h2 : (s.symm ⟨i.val, h⟩).val < 3 := (s.symm ⟨i.val, h⟩).isLt
      simp [h, h2]
    · simp [h]

lemma q154 (s : Equiv.Perm (Fin 3)) : Equiv.Perm.sign (q153 s) = Equiv.Perm.sign s := by
  revert s; decide

lemma q155 (t : Fin 3 → Fin 7) (a : Fin 4 → Fin 7) (s : Equiv.Perm (Fin 3)) :
    Fin.append (t ∘ s) a = Fin.append t a ∘ q153 s := by
  ext i
  simp only [Function.comp_apply, Fin.append, Fin.addCases, q153, Equiv.coe_fn_mk]
  by_cases hi : i.val < 3
  · have hs : (s ⟨i.val, hi⟩).val < 3 := (s ⟨i.val, hi⟩).isLt
    simp [hi, hs, Fin.castLT]
  · simp [hi]

lemma q156 {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : Fin 4 → Fin 7) :
    star3 (triple i j k) a = epsilon (Fin.append ![i, j, k] a) := by
  unfold star3
  have hinj_t : Function.Injective (![i, j, k] : Fin 3 → Fin 7) := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all
  let emb : Equiv.Perm (Fin 3) → (Fin 3 → Fin 7) := fun s => ![i, j, k] ∘ s
  have hemb_inj : Function.Injective emb := by
    intro s1 s2 h
    ext r
    exact congr_arg Fin.val (hinj_t (congr_fun h r))
  have hout : ∀ f : Fin 3 → Fin 7, f ∉ Finset.image emb Finset.univ →
      epsilon (Fin.append f a) * triple i j k f = 0 := by
    intro f hf
    suffices h0 : triple i j k f = 0 by rw [h0, mul_zero]
    by_cases hfi : Function.Injective f
    · by_cases hrange : ∀ r : Fin 3, f r ∈ ({i, j, k} : Finset (Fin 7))
      · -- Then f is a permutation of ![i, j, k], contradicting hf!
        exfalso
        have hsurj : ∀ r : Fin 3, ∃ t : Fin 3, f t = ![i, j, k] r := by
          have himg : Finset.image f Finset.univ = ({i, j, k} : Finset (Fin 7)) := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hrange r
            · rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin]
              rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
                  Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
          intro r
          have hmem : ![i, j, k] r ∈ Finset.image f Finset.univ := by
            rw [himg]; fin_cases r <;> simp
          rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
          exact ⟨t, ht⟩
        -- Build s : Fin 3 → Fin 3 with ![i,j,k] (s t) = f t
        have hpre : ∀ t : Fin 3, ∃ r : Fin 3, ![i, j, k] r = f t := by
          intro t
          have hmem := hrange t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact ⟨0, h.symm⟩
          · exact ⟨1, h.symm⟩
          · exact ⟨2, h.symm⟩
        choose s hs using hpre
        have hs_inj : Function.Injective s := fun t1 t2 ht =>
          hfi (by rw [← hs t1, ← hs t2, ht])
        have hs_bij : Function.Bijective s := (Finite.injective_iff_bijective).mp hs_inj
        let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective s hs_bij
        apply hf
        exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, funext hs⟩
      · push Not at hrange
        rcases hrange with ⟨t, ht⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        apply Matrix.det_eq_zero_of_column_eq_zero t
        intro r; fin_cases r <;> simp [Ne.symm ht.1, Ne.symm ht.2.1, Ne.symm ht.2.2]
    · exact (q112 i j k).1 f hfi
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image emb Finset.univ)) (fun f _ hf => hout f hf)]
  rw [Finset.sum_image (fun s1 _ s2 _ h => hemb_inj h)]
  have hterm : ∀ s : Equiv.Perm (Fin 3),
      epsilon (Fin.append (emb s) a) * triple i j k (emb s) = epsilon (Fin.append ![i, j, k] a) := by
    intro s
    have ht1 : triple i j k ![i, j, k] = 1 := by
      unfold triple
      have hM : Matrix.of (fun r t : Fin 3 => if (![i, j, k] : Fin 3 → Fin 7) r = ![i, j, k] t then (1 : ℝ) else 0) = 1 := by
        ext r t; simp [Matrix.one_apply, hinj_t.eq_iff]
      rw [hM, Matrix.det_one]
    have hts : triple i j k (emb s) = signR s := by
      rw [(q112 i j k).2 ![i, j, k] s, ht1, mul_one]
    have hes : epsilon (Fin.append (emb s) a) = signR s * epsilon (Fin.append ![i, j, k] a) := by
      change epsilon (Fin.append (![i, j, k] ∘ s) a) = _
      rw [q155, q152]
      simp [signR, q154]
    rw [hes, hts]
    calc signR s * epsilon (Fin.append ![i, j, k] a) * signR s
        = (signR s * signR s) * epsilon (Fin.append ![i, j, k] a) := by ring
      _ = epsilon (Fin.append ![i, j, k] a) := by rw [q150, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

lemma q157 (t : Fin 3 → Fin 7) (q : Fin 4 → Fin 7) (σ : Equiv.Perm (Fin 7))
    (ht : ∀ r : Fin 3, σ ⟨r.val, by omega⟩ = t r)
    (hq : ∀ r : Fin 4, σ ⟨r.val + 3, by omega⟩ = q r)
    (a : Fin 4 → Fin 7) :
    epsilon (Fin.append t a) =
      signR σ * (Matrix.of fun r s : Fin 4 => if q r = a s then (1 : ℝ) else 0).det := by
  unfold epsilon
  set M : Mat 7 := Matrix.of fun i j : Fin 7 => if i = Fin.append t a j then (1 : ℝ) else 0
  have hperm : (M.submatrix σ id).det = signR σ * M.det := by
    rw [Matrix.det_permute]; rfl
  have hMdet : M.det = signR σ * (M.submatrix σ id).det := by
    rw [hperm, ← mul_assoc, q150, one_mul]
  rw [hMdet]
  congr 1
  -- M.submatrix σ id has entries (i, j) ↦ if σ i = Fin.append t a j then 1 else 0.
  -- Columns 0, 1, 2 are standard basis vectors e_0, e_1, e_2!
  have hcol : ∀ (n : ℕ) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      N 0 0 = 1 → (∀ i : Fin n, N i.succ 0 = 0) →
      N.det = (N.submatrix Fin.succ Fin.succ).det := by
    intro n N h00 hi0
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [h00, hi0]
  set N0 : Mat 7 := M.submatrix σ id
  have hN0_col0 : N0 0 0 = 1 ∧ ∀ i : Fin 6, N0 i.succ 0 = 0 := by
    constructor
    · simp only [N0, M, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      have h1 : σ 0 = t 0 := ht 0
      have h2 : Fin.append t a 0 = t 0 := rfl
      simp [h1, h2]
    · intro i
      simp only [N0, M, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      have h2 : Fin.append t a 0 = σ 0 := (ht 0).symm
      rw [h2, if_neg (fun heq => by have := σ.injective heq; exact Fin.succ_ne_zero i this)]
  set N1 := N0.submatrix Fin.succ Fin.succ
  have hN1_col0 : N1 0 0 = 1 ∧ ∀ i : Fin 5, N1 i.succ 0 = 0 := by
    constructor
    · simp only [N1, N0, M, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      have h1 : σ 1 = t 1 := ht 1
      have h2 : Fin.append t a 1 = t 1 := rfl
      simp [h1, h2]
    · intro i
      simp only [N1, N0, M, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      have h2 : Fin.append t a (Fin.succ 0) = σ (Fin.succ 0) := (ht 1).symm
      rw [h2, if_neg (fun heq => by
        have := σ.injective heq
        exact Fin.succ_ne_zero i (Fin.succ_injective _ this))]
  set N2 := N1.submatrix Fin.succ Fin.succ
  have hN2_col0 : N2 0 0 = 1 ∧ ∀ i : Fin 4, N2 i.succ 0 = 0 := by
    constructor
    · simp only [N2, N1, N0, M, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      have h1 : σ 2 = t 2 := ht 2
      have h2 : Fin.append t a 2 = t 2 := rfl
      simp [h1, h2]
    · intro i
      simp only [N2, N1, N0, M, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      have h2 : Fin.append t a (Fin.succ (Fin.succ 0)) = σ (Fin.succ (Fin.succ 0)) := (ht 2).symm
      rw [h2, if_neg (fun heq => by
        have := σ.injective heq
        exact Fin.succ_ne_zero i (Fin.succ_injective _ (Fin.succ_injective _ this)))]
  have hN3 : N2.submatrix Fin.succ Fin.succ =
      Matrix.of fun r s : Fin 4 => if q r = a s then (1 : ℝ) else 0 := by
    ext r s
    simp only [N2, N1, N0, M, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    have hr : σ r.succ.succ.succ = q r := hq r
    have hs : Fin.append t a s.succ.succ.succ = a s := by
      fin_cases s <;> rfl
    rw [hr, hs]
  rw [hcol 6 N0 hN0_col0.1 hN0_col0.2,
      hcol 5 N1 hN1_col0.1 hN1_col0.2,
      hcol 4 N2 hN2_col0.1 hN2_col0.2, hN3]

def q158 (f g : Fin 7 → Fin 7) (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) :
    Equiv.Perm (Fin 7) := ⟨f, g, hfg, hgf⟩

lemma q159 (a : Fin 4 → Fin 7) :
    star3 q109 a = 4 * (q145 1 2 5 6 a - q145 1 2 3 4 a - q145 0 2 4 6 a - q145 0 2 3 5 a) := by
  have hlin : star3 q109 a = 4 * (star3 (triple 0 3 4) a - star3 (triple 0 5 6) a -
      star3 (triple 1 3 5) a - star3 (triple 1 4 6) a) := by
    unfold star3 q109
    have hsplit : ∀ f : Fin 3 → Fin 7,
        epsilon (Fin.append f a) * (4 * (triple 0 3 4 f - triple 0 5 6 f - triple 1 3 5 f - triple 1 4 6 f)) =
        4 * (epsilon (Fin.append f a) * triple 0 3 4 f - epsilon (Fin.append f a) * triple 0 5 6 f -
             epsilon (Fin.append f a) * triple 1 3 5 f - epsilon (Fin.append f a) * triple 1 4 6 f) := by
      intro f; ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hlin,
    q156 (by decide) (by decide) (by decide),
    q156 (by decide) (by decide) (by decide),
    q156 (by decide) (by decide) (by decide),
    q156 (by decide) (by decide) (by decide)]
  let σ1 := q158 ![0, 3, 4, 1, 2, 5, 6] ![0, 3, 4, 1, 2, 5, 6] (by decide) (by decide)
  let σ2 := q158 ![0, 5, 6, 1, 2, 3, 4] ![0, 3, 4, 5, 6, 1, 2] (by decide) (by decide)
  let σ3 := q158 ![1, 3, 5, 0, 2, 4, 6] ![3, 0, 4, 1, 5, 2, 6] (by decide) (by decide)
  let σ4 := q158 ![1, 4, 6, 0, 2, 3, 5] ![3, 0, 4, 5, 1, 6, 2] (by decide) (by decide)
  have h1 := q157 ![0, 3, 4] ![1, 2, 5, 6] σ1 (by decide) (by decide) a
  have h2 := q157 ![0, 5, 6] ![1, 2, 3, 4] σ2 (by decide) (by decide) a
  have h3 := q157 ![1, 3, 5] ![0, 2, 4, 6] σ3 (by decide) (by decide) a
  have h4 := q157 ![1, 4, 6] ![0, 2, 3, 5] σ4 (by decide) (by decide) a
  have hs1 : Equiv.Perm.sign σ1 = 1 := by decide
  have hs2 : Equiv.Perm.sign σ2 = 1 := by decide
  have hs3 : Equiv.Perm.sign σ3 = 1 := by decide
  have hs4 : Equiv.Perm.sign σ4 = 1 := by decide
  change 4 * (epsilon (Fin.append ![0, 3, 4] a) - epsilon (Fin.append ![0, 5, 6] a) -
      epsilon (Fin.append ![1, 3, 5] a) - epsilon (Fin.append ![1, 4, 6] a)) = _
  rw [h1, h2, h3, h4]
  simp only [signR, hs1, hs2, hs3, hs4, Units.val_one, Int.cast_one]
  change 4 * (1 * q145 1 2 5 6 a - 1 * q145 1 2 3 4 a - 1 * q145 0 2 4 6 a - 1 * q145 0 2 3 5 a) = _
  ring

def q160 (a : Fin 4 → Fin 7) : ℤ :=
  4 * (q146 1 2 5 6 a - q146 1 2 3 4 a - q146 0 2 4 6 a - q146 0 2 3 5 a)

lemma q161 (a : Fin 4 → Fin 7) : star3 q109 a = (q160 a : ℝ) := by
  rw [q159]
  simp only [q160, q147, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]

lemma q162 : IsAlternating (star3 q109) := by
  have h1 := q148 1 2 5 6
  have h2 := q148 1 2 3 4
  have h3 := q148 0 2 4 6
  have h4 := q148 0 2 3 5
  constructor
  · intro a hni; simp [q159, h1.1 a hni, h2.1 a hni, h3.1 a hni, h4.1 a hni]
  · intro a s; simp [q159, h1.2 a s, h2.2 a s, h3.2 a s, h4.2 a s]; ring

/-! ### Section 6b: Alternating forms and differential reduction to pairs -/

lemma q163 {k : ℕ} {u v : Form k}
    (hu : IsAlternating u) (hv : IsAlternating v)
    (h : ∀ a : Fin k → Fin 7, StrictMono a → u a = v a) : ∀ a, u a = v a := by
  intro a
  by_cases hinj : Function.Injective a
  · -- Sort a by an order isomorphism onto its image!
    let S : Finset (Fin 7) := Finset.image a Finset.univ
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let eS : Fin k ≃o S := S.orderIsoOfFin hcard
    have hmem : ∀ i : Fin k, a i ∈ S := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    let g : Fin k → Fin k := fun i => eS.symm ⟨a i, hmem i⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have h1 := congr_arg eS hij
      simp only [g, OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1
      exact hinj h1
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg_inj)
    have hcomp : a ∘ σ.symm = fun i => (eS i : Fin 7) := by
      ext i
      have h1 : g (σ.symm i) = i := σ.apply_symm_apply i
      have h2 := congr_arg eS h1
      simp only [g, OrderIso.apply_symm_apply] at h2
      exact congr_arg Fin.val (congr_arg Subtype.val h2)
    have hsm : StrictMono (a ∘ σ.symm) := by
      rw [hcomp]
      intro i j hij
      exact eS.strictMono hij
    have h1 := hu.2 a σ.symm
    have h2 := hv.2 a σ.symm
    have heq := h (a ∘ σ.symm) hsm
    rw [h1, h2] at heq
    have hmul := congr_arg (fun x => signR σ.symm * x) heq
    simp only [← mul_assoc, q150, one_mul] at hmul
    exact hmul
  · rw [hu.1 a hinj, hv.1 a hinj]

lemma q164 {k : ℕ} (c : Fin 7 → Fin 7 → Fin 7 → ℝ) (u : Form (k + 1)) :
    IsAlternating (differential c u) := by
  constructor
  · intro a hni
    have hex : ∃ p q : Fin (k + 2), p ≠ q ∧ a p = a q := by
      by_contra h; push Not at h
      exact hni fun p q hpq => by_contra fun hne => h p q hne hpq
    rcases hex with ⟨p, q, hpq, hapq⟩
    unfold differential
    set F : Equiv.Perm (Fin (k + 2)) → ℝ := fun s =>
      signR s * ∑ j : Fin 7, c (a (s 0)) (a (s 1)) j *
        u (Fin.cons j (fun r : Fin k => a (s ⟨r.val + 2, by omega⟩)))
    suffices hsum : ∑ s : Equiv.Perm (Fin (k + 2)), F s = 0 by simp [hsum]
    let τ : Equiv.Perm (Fin (k + 2)) := Equiv.swap p q
    have hτa : ∀ x : Fin (k + 2), a (τ x) = a x := by
      intro x
      by_cases hxp : x = p
      · subst hxp; simp [τ, hapq]
      · by_cases hxq : x = q
        · subst hxq; simp [τ, hapq]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hxp hxq]
    have hF : ∀ s : Equiv.Perm (Fin (k + 2)), F (τ * s) = -F s := by
      intro s
      simp only [F, q149, Equiv.Perm.mul_apply, hτa]
      have hsign : signR τ = -1 := by simp [signR, τ, Equiv.Perm.sign_swap hpq]
      rw [hsign]; ring
    have hbij : ∑ s : Equiv.Perm (Fin (k + 2)), F (τ * s) = ∑ s : Equiv.Perm (Fin (k + 2)), F s :=
      Equiv.sum_comp (Equiv.mulLeft τ) F
    have hneg : ∑ s : Equiv.Perm (Fin (k + 2)), F (τ * s) = -∑ s : Equiv.Perm (Fin (k + 2)), F s := by
      simp_rw [hF, Finset.sum_neg_distrib]
    linarith
  · intro a τ
    unfold differential
    set F : (Fin (k + 2) → Fin 7) → Equiv.Perm (Fin (k + 2)) → ℝ := fun q85 s =>
      signR s * ∑ j : Fin 7, c (q85 (s 0)) (q85 (s 1)) j *
        u (Fin.cons j (fun r : Fin k => q85 (s ⟨r.val + 2, by omega⟩)))
    have hsum : ∑ s : Equiv.Perm (Fin (k + 2)), F (a ∘ τ) s =
        signR τ * ∑ s : Equiv.Perm (Fin (k + 2)), F a s := by
      rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹) (F (a ∘ τ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcancel : ∀ x : Fin (k + 2), τ ((τ⁻¹ * s) x) = s x := by
        intro x; simp
      change signR (τ⁻¹ * s) * ∑ j : Fin 7,
          c (a (τ ((τ⁻¹ * s) 0))) (a (τ ((τ⁻¹ * s) 1))) j *
          u (Fin.cons j (fun r : Fin k => a (τ ((τ⁻¹ * s) ⟨r.val + 2, by omega⟩)))) = _
      simp_rw [hcancel, q149, q151]
      ring
    rw [hsum]; ring

/-- Reduction of differential to ordered pairs for any k. -/
def q165 {k : ℕ} (p q : Fin (k + 2)) (r : Fin k) : Fin (k + 2) :=
  if h1 : r.val < p.val then ⟨r.val, by omega⟩
  else if h2 : r.val + 1 < q.val then ⟨r.val + 1, by omega⟩
  else ⟨r.val + 2, by omega⟩

lemma q166 {k : ℕ} {p q : Fin (k + 2)} (_hpq : p < q) (r : Fin k) : q165 p q r ≠ p := by
  unfold q165
  split_ifs with h1 h2 <;> intro h <;> have := congr_arg Fin.val h <;> dsimp at this <;> omega

lemma q167 {k : ℕ} {p q : Fin (k + 2)} (hpq : p < q) (r : Fin k) : q165 p q r ≠ q := by
  unfold q165
  have hpq' : p.val < q.val := hpq
  split_ifs with h1 h2 <;> intro h <;> have := congr_arg Fin.val h <;> dsimp at this <;> omega

lemma q168 {k : ℕ} {p q : Fin (k + 2)} (hpq : p < q) : StrictMono (q165 p q) := by
  intro r1 r2 hr
  have hpq' : p.val < q.val := hpq
  have hr' : r1.val < r2.val := hr
  change (q165 p q r1).val < (q165 p q r2).val
  unfold q165
  split_ifs <;> dsimp <;> omega

def q169 {k : ℕ} (p q : Fin (k + 2)) (i : Fin (k + 2)) : Fin (k + 2) :=
  if h0 : i.val = 0 then p
  else if h1 : i.val = 1 then q
  else q165 p q ⟨i.val - 2, by omega⟩

def q170 {k : ℕ} (p q : Fin (k + 2)) (hpq : p < q) (x : Fin (k + 2)) : Fin (k + 2) :=
  if x = p then 0
  else if x = q then 1
  else if h1 : x.val < p.val then ⟨x.val + 2, by have := hpq; have := q.isLt; omega⟩
  else if h2 : x.val < q.val then ⟨x.val + 1, by have := q.isLt; omega⟩
  else x

def q171 {k : ℕ} (p q : Fin (k + 2)) (hpq : p < q) : Equiv.Perm (Fin (k + 2)) where
  toFun := q169 p q
  invFun := q170 p q hpq
  left_inv i := by
    have hpq' : p.val < q.val := hpq
    have hpqne : p ≠ q := ne_of_lt hpq
    have hi := i.isLt; have hp := p.isLt; have hq := q.isLt
    unfold q169 q170
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte]; ext; simp [h0]
    · by_cases h1 : i.val = 1
      · simp only [h0, ↓reduceDIte]
        simp only [h1, ↓reduceDIte, Ne.symm hpqne, ↓reduceIte]
        ext; simp [h1]
      · simp only [h0, h1, ↓reduceDIte]
        have hnep := q166 hpq ⟨i.val - 2, by omega⟩
        have hneq := q167 hpq ⟨i.val - 2, by omega⟩
        simp only [hnep, hneq, ↓reduceIte]
        unfold q165
        by_cases ha : i.val - 2 < p.val
        · simp only [ha, ↓reduceDIte]; ext; dsimp; omega
        · by_cases hb : i.val - 2 + 1 < q.val
          · have hb1 : ¬ (⟨i.val - 2 + 1, by omega⟩ : Fin (k + 2)).val < p.val := by dsimp; omega
            simp only [ha, hb, ↓reduceDIte, hb1]; ext; dsimp; omega
          · have hc1 : ¬ (⟨i.val - 2 + 2, by omega⟩ : Fin (k + 2)).val < p.val := by dsimp; omega
            have hc2 : ¬ (⟨i.val - 2 + 2, by omega⟩ : Fin (k + 2)).val < q.val := by dsimp; omega
            simp only [ha, hb, ↓reduceDIte, hc1, hc2]; ext; dsimp; omega
  right_inv x := by
    have hpq' : p.val < q.val := hpq
    have hpqne : p ≠ q := ne_of_lt hpq
    have hx := x.isLt; have hp := p.isLt; have hq := q.isLt
    unfold q170 q169
    by_cases hxp : x = p
    · subst hxp; simp
    · by_cases hxq : x = q
      · subst hxq; simp [Ne.symm hpqne]
      · have hvne_p : x.val ≠ p.val := Fin.val_ne_of_ne hxp
        have hvne_q : x.val ≠ q.val := Fin.val_ne_of_ne hxq
        simp only [hxp, hxq, ↓reduceIte]
        by_cases h1 : x.val < p.val
        · have hne0 : (⟨x.val + 2, by omega⟩ : Fin (k + 2)).val ≠ 0 := by dsimp; omega
          have hne1 : (⟨x.val + 2, by omega⟩ : Fin (k + 2)).val ≠ 1 := by dsimp; omega
          simp only [h1, ↓reduceDIte, hne0, hne1, q165]
          have hlt : x.val + 2 - 2 < p.val := by omega
          simp only [hlt, ↓reduceDIte]; ext; dsimp; omega
        · by_cases h2 : x.val < q.val
          · have hne0 : (⟨x.val + 1, by omega⟩ : Fin (k + 2)).val ≠ 0 := by dsimp; omega
            have hne1 : (⟨x.val + 1, by omega⟩ : Fin (k + 2)).val ≠ 1 := by dsimp; omega
            simp only [h1, h2, ↓reduceDIte, hne0, hne1, q165]
            have hlt1 : ¬ (x.val + 1 - 2 < p.val) := by omega
            have hlt2 : x.val + 1 - 2 + 1 < q.val := by omega
            simp only [hlt1, hlt2, ↓reduceDIte]; ext; dsimp; omega
          · have hne0 : x.val ≠ 0 := by omega
            have hne1 : x.val ≠ 1 := by omega
            simp only [h1, h2, ↓reduceDIte, hne0, hne1, q165]
            have hlt1 : ¬ (x.val - 2 < p.val) := by omega
            have hlt2 : ¬ (x.val - 2 + 1 < q.val) := by omega
            simp only [hlt1, hlt2, ↓reduceDIte]; ext; dsimp; omega

def q172 {k : ℕ} (σ : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin (k + 2)) where
  toFun i := if h : i.val < 2 then ⟨(σ ⟨i.val, h⟩).val, by omega⟩ else i
  invFun i := if h : i.val < 2 then ⟨(σ.symm ⟨i.val, h⟩).val, by omega⟩ else i
  left_inv i := by
    by_cases h : i.val < 2
    · have h2 : (σ ⟨i.val, h⟩).val < 2 := (σ ⟨i.val, h⟩).isLt; simp [h, h2]
    · simp [h]
  right_inv i := by
    by_cases h : i.val < 2
    · have h2 : (σ.symm ⟨i.val, h⟩).val < 2 := (σ.symm ⟨i.val, h⟩).isLt; simp [h, h2]
    · simp [h]

def q173 {k : ℕ} (ρ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 2)) where
  toFun i := if h : i.val < 2 then i else ⟨(ρ ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
  invFun i := if h : i.val < 2 then i else ⟨(ρ.symm ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
  left_inv i := by
    by_cases h : i.val < 2
    · simp [h]
    · have h2 : ¬ ((ρ ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
      ext; simp [h, h2]; omega
  right_inv i := by
    by_cases h : i.val < 2
    · simp [h]
    · have h2 : ¬ ((ρ.symm ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
      ext; simp [h, h2]; omega

def q174 {k : ℕ} (ρ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun i := if h : i.val = 0 then 0 else ⟨(ρ ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
  invFun i := if h : i.val = 0 then 0 else ⟨(ρ.symm ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
  left_inv i := by
    by_cases h : i.val = 0
    · ext; simp [h]
    · ext; simp [h]; omega
  right_inv i := by
    by_cases h : i.val = 0
    · ext; simp [h]
    · ext; simp [h]; omega

lemma q175 {k : ℕ} (σ : Equiv.Perm (Fin 2)) :
    Equiv.Perm.sign (q172 (k := k) σ) = Equiv.Perm.sign σ := by
  by_cases h : σ = 1
  · subst h
    have : q172 (k := k) 1 = 1 := by ext i; unfold q172; simp
    rw [this, map_one, map_one]
  · have hσ : σ = Equiv.swap 0 1 := by
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
      have hne : σ 0 ≠ σ 1 := fun heq => absurd (σ.injective heq) (by decide)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · exfalso; apply h; ext i; fin_cases i <;> simp [h0, h1]
      · ext i; fin_cases i <;> simp [h0, h1]
      · exact absurd (h0.trans h1.symm) hne
    subst hσ
    have hsw : q172 (k := k) (Equiv.swap 0 1) = Equiv.swap (0 : Fin (k + 2)) 1 := by
      ext i
      unfold q172
      simp only [Equiv.coe_fn_mk]
      by_cases h0 : i = 0
      · subst h0; simp
      · by_cases h1 : i = 1
        · subst h1; simp
        · have hi2 : ¬ i.val < 2 := by
            have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h1
            have : (0 : Fin (k + 2)).val = 0 := rfl
            have : (1 : Fin (k + 2)).val = 1 := rfl
            omega
          simp [hi2, Equiv.swap_apply_of_ne_of_ne h0 h1]
    have h01_ne : (0 : Fin (k + 2)) ≠ 1 := by
      intro h; have := congr_arg Fin.val h; change 0 = 1 at this; omega
    rw [hsw, Equiv.Perm.sign_swap h01_ne, Equiv.Perm.sign_swap (by decide)]

lemma q176 {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (q173 ρ) = Equiv.Perm.sign (q174 ρ) := by
  let h1 : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k + 2)) :=
    { toFun := q173
      map_one' := by
        ext i; unfold q173; simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
        split_ifs
        · rfl
        · dsimp; omega
      map_mul' := fun a q85 => by
        ext i; unfold q173; simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
        by_cases hi : i.val < 2
        · simp [hi]
        · have hge : ¬ ((q85 ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
          simp [hi, hge] }
  let h2 : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k + 1)) :=
    { toFun := q174
      map_one' := by
        ext i; unfold q174; simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
        split_ifs
        · simp_all
        · dsimp; omega
      map_mul' := fun a q85 => by
        ext i; unfold q174; simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
        by_cases hi : i.val = 0
        · simp [hi]
        · simp [hi] }
  change Equiv.Perm.sign (h1 ρ) = Equiv.Perm.sign (h2 ρ)
  induction ρ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih]
    congr 1
    have hs1 : h1 (Equiv.swap x y) = Equiv.swap ⟨x.val + 2, by omega⟩ ⟨y.val + 2, by omega⟩ := by
      ext i; simp only [h1, MonoidHom.coe_mk, OneHom.coe_mk, q173, Equiv.coe_fn_mk]
      have hxlt := x.isLt; have hylt := y.isLt; have hilt := i.isLt
      by_cases hi : i.val < 2
      · have hne1 : i ≠ ⟨x.val + 2, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        have hne2 : i ≠ ⟨y.val + 2, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        simp [hi, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · simp only [hi, ↓reduceDIte]
        by_cases hix : i = ⟨x.val + 2, by omega⟩
        · have hsub : (⟨i.val - 2, by omega⟩ : Fin k) = x := by
            ext; dsimp; have := congr_arg Fin.val hix; dsimp at this; omega
          simp [hix]
        · by_cases hiy : i = ⟨y.val + 2, by omega⟩
          · have hsub : (⟨i.val - 2, by omega⟩ : Fin k) = y := by
              ext; dsimp; have := congr_arg Fin.val hiy; dsimp at this; omega
            simp [hiy]
          · have hnx : (⟨i.val - 2, by omega⟩ : Fin k) ≠ x := by
              intro h; apply hix; ext; dsimp; have := congr_arg Fin.val h; dsimp at this; omega
            have hny : (⟨i.val - 2, by omega⟩ : Fin k) ≠ y := by
              intro h; apply hiy; ext; dsimp; have := congr_arg Fin.val h; dsimp at this; omega
            simp [Equiv.swap_apply_of_ne_of_ne hnx hny, Equiv.swap_apply_of_ne_of_ne hix hiy]
            omega
    have hs2 : h2 (Equiv.swap x y) = Equiv.swap ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ := by
      ext i; simp only [h2, MonoidHom.coe_mk, OneHom.coe_mk, q174, Equiv.coe_fn_mk]
      have hxlt := x.isLt; have hylt := y.isLt; have hilt := i.isLt
      by_cases hi : i.val = 0
      · have hne1 : i ≠ ⟨x.val + 1, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        have hne2 : i ≠ ⟨y.val + 1, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        simp [hi, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · simp only [hi, ↓reduceDIte]
        by_cases hix : i = ⟨x.val + 1, by omega⟩
        · have hsub : (⟨i.val - 1, by omega⟩ : Fin k) = x := by
            ext; dsimp; have := congr_arg Fin.val hix; dsimp at this; omega
          simp [hix]
        · by_cases hiy : i = ⟨y.val + 1, by omega⟩
          · have hsub : (⟨i.val - 1, by omega⟩ : Fin k) = y := by
              ext; dsimp; have := congr_arg Fin.val hiy; dsimp at this; omega
            simp [hiy]
          · have hnx : (⟨i.val - 1, by omega⟩ : Fin k) ≠ x := by
              intro h; apply hix; ext; dsimp; have := congr_arg Fin.val h; dsimp at this; omega
            have hny : (⟨i.val - 1, by omega⟩ : Fin k) ≠ y := by
              intro h; apply hiy; ext; dsimp; have := congr_arg Fin.val h; dsimp at this; omega
            simp [Equiv.swap_apply_of_ne_of_ne hnx hny, Equiv.swap_apply_of_ne_of_ne hix hiy]
            omega
    have hxy2 : (⟨x.val + 2, by omega⟩ : Fin (k + 2)) ≠ ⟨y.val + 2, by omega⟩ :=
      fun h => hxy (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    have hxy1 : (⟨x.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨y.val + 1, by omega⟩ :=
      fun h => hxy (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    rw [hs1, hs2, Equiv.Perm.sign_swap hxy2, Equiv.Perm.sign_swap hxy1]

lemma q177 {k : ℕ} (c : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hc : ∀ i j l, c i j l = -c j i l) (u : Form (k + 1)) (hu : IsAlternating u)
    (hcard_eq : Fintype.card {pq : Fin (k + 2) × Fin (k + 2) // pq.1 < pq.2} * (2 * Nat.factorial k) =
      Nat.factorial (k + 2))
    (a : Fin (k + 2) → Fin 7) :
    differential c u a =
      -∑ pq : {pq : Fin (k + 2) × Fin (k + 2) // pq.1 < pq.2},
        signR (q171 pq.1.1 pq.1.2 pq.2) *
          ∑ j : Fin 7, c (a pq.1.1) (a pq.1.2) j *
            u (Fin.cons j (fun r : Fin k => a (q165 pq.1.1 pq.1.2 r))) := by
  let P := {pq : Fin (k + 2) × Fin (k + 2) // pq.1 < pq.2}
  let φ : P × Equiv.Perm (Fin 2) × Equiv.Perm (Fin k) → Equiv.Perm (Fin (k + 2)) :=
    fun x => q171 x.1.1.1 x.1.1.2 x.1.2 * (q172 x.2.1 * q173 x.2.2)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨⟨p1, q1⟩, hpq1⟩, σ1, ρ1⟩ ⟨⟨⟨p2, q2⟩, hpq2⟩, σ2, ρ2⟩ h
    have h01 : ∀ (pq : P) (σ : Equiv.Perm (Fin 2)) (ρ : Equiv.Perm (Fin k)),
        φ (pq, σ, ρ) 0 = (if σ 0 = 0 then pq.1.1 else pq.1.2) ∧
        φ (pq, σ, ρ) 1 = (if σ 1 = 0 then pq.1.1 else pq.1.2) := by
      intro ⟨⟨p, q⟩, hpq⟩ σ ρ
      constructor
      · simp only [φ, Equiv.Perm.mul_apply, q173, q172, q171,
          q169, Equiv.coe_fn_mk, Fin.val_zero]
        have hlt : (0 : ℕ) < 2 := by omega
        simp only [hlt, ↓reduceDIte]
        have h0or1 : σ 0 = 0 ∨ σ 0 = 1 := by omega
        rcases h0or1 with hσ0 | hσ0 <;> simp [hσ0]
      · simp only [φ, Equiv.Perm.mul_apply, q173, q172, q171,
          q169, Equiv.coe_fn_mk, Fin.val_one]
        have hlt : (1 : ℕ) < 2 := by omega
        simp only [hlt, ↓reduceDIte]
        have h0or1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
        rcases h0or1 with hσ1 | hσ1 <;> simp [hσ1]
    have h0 := congr_arg (fun f => f 0) h
    have h1 := congr_arg (fun f => f 1) h
    rw [(h01 _ _ _).1, (h01 _ _ _).1] at h0
    rw [(h01 _ _ _).2, (h01 _ _ _).2] at h1
    dsimp only at h0 h1
    have hpq_eq : p1 = p2 ∧ q1 = q2 := by
      have hne1 : σ1 0 ≠ σ1 1 := fun heq => absurd (σ1.injective heq) (by decide)
      have hne2 : σ2 0 ≠ σ2 1 := fun heq => absurd (σ2.injective heq) (by decide)
      have ha : σ1 0 = 0 ∨ σ1 0 = 1 := by omega
      have hb : σ1 1 = 0 ∨ σ1 1 = 1 := by omega
      have hc' : σ2 0 = 0 ∨ σ2 0 = 1 := by omega
      have hd : σ2 1 = 0 ∨ σ2 1 = 1 := by omega
      have hp1q1 : p1.val < q1.val := hpq1
      have hp2q2 : p2.val < q2.val := hpq2
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rcases hc' with hc' | hc' <;> rcases hd with hd | hd <;>
        simp only [ha, hb, hc', hd, ↓reduceIte, zero_ne_one, one_ne_zero, ne_eq, not_true_eq_false] at h0 h1 hne1 hne2 <;>
        first
        | exact False.elim (hne1 rfl)
        | exact False.elim (hne2 rfl)
        | exact ⟨h0, h1⟩
        | exact ⟨h1, h0⟩
        | (exfalso; have hv0 := congr_arg Fin.val h0; have hv1 := congr_arg Fin.val h1; omega)
    rcases hpq_eq with ⟨rfl, rfl⟩
    have hprod : q172 (k := k) σ1 * q173 ρ1 = q172 (k := k) σ2 * q173 ρ2 :=
      mul_left_cancel h
    have hσ_eq : σ1 = σ2 := by
      ext i
      have hi := congr_arg (fun f => f ⟨i.val, by omega⟩) hprod
      simp only [Equiv.Perm.mul_apply, q173, q172, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte] at hi
      have hval := congr_arg Fin.val hi
      dsimp at hval
      exact hval
    subst hσ_eq
    have hρ_eq : ρ1 = ρ2 := by
      have hrest : q173 ρ1 = q173 ρ2 := mul_left_cancel hprod
      ext r
      have hr := congr_arg (fun f => f ⟨r.val + 2, by omega⟩) hrest
      simp only [q173, Equiv.coe_fn_mk] at hr
      have hge : ¬ (r.val + 2 < 2) := by omega
      simp only [hge, ↓reduceDIte] at hr
      have hval := congr_arg Fin.val hr
      dsimp at hval
      have hsub : (⟨r.val + 2 - 2, by omega⟩ : Fin k) = r := by ext; dsimp; omega
      rw [hsub] at hval
      omega
    subst hρ_eq
    rfl
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hφ_inj, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    have h2 : Nat.factorial 2 = 2 := rfl
    rw [h2]
    exact hcard_eq
  let e := Equiv.ofBijective φ hφ_bij
  unfold differential
  rw [← Equiv.sum_comp e]
  have hinv : ∀ (pq : P) (σ : Equiv.Perm (Fin 2)) (ρ : Equiv.Perm (Fin k)),
      signR (φ (pq, σ, ρ)) *
        ∑ j : Fin 7, c (a (φ (pq, σ, ρ) 0)) (a (φ (pq, σ, ρ) 1)) j *
          u (Fin.cons j (fun r : Fin k => a (φ (pq, σ, ρ) ⟨r.val + 2, by omega⟩))) =
      signR (q171 pq.1.1 pq.1.2 pq.2) *
        ∑ j : Fin 7, c (a pq.1.1) (a pq.1.2) j *
          u (Fin.cons j (fun r : Fin k => a (q165 pq.1.1 pq.1.2 r))) := by
    intro ⟨⟨p, q⟩, hpq⟩ σ ρ
    set ψ : Equiv.Perm (Fin (k + 2)) := q171 p q hpq * (q172 (k := k) σ * q173 ρ)
    change signR ψ * ∑ j : Fin 7, c (a (ψ 0)) (a (ψ 1)) j *
        u (Fin.cons j (fun r : Fin k => a (ψ ⟨r.val + 2, by omega⟩))) = _
    have harg01 : ∀ j : Fin 7, c (a (ψ 0)) (a (ψ 1)) j = signR σ * c (a p) (a q) j := by
      intro j
      have h0 : ψ 0 = if σ 0 = 0 then p else q := by
        simp only [ψ, Equiv.Perm.mul_apply, q173, q172, q171,
          q169, Equiv.coe_fn_mk, Fin.val_zero]
        have hlt : (0 : ℕ) < 2 := by omega
        simp only [hlt, ↓reduceDIte]
        have h0or1 : σ 0 = 0 ∨ σ 0 = 1 := by omega
        rcases h0or1 with hσ0 | hσ0 <;> simp [hσ0]
      have h1 : ψ 1 = if σ 1 = 0 then p else q := by
        simp only [ψ, Equiv.Perm.mul_apply, q173, q172, q171,
          q169, Equiv.coe_fn_mk, Fin.val_one]
        have hlt : (1 : ℕ) < 2 := by omega
        simp only [hlt, ↓reduceDIte]
        have h0or1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
        rcases h0or1 with hσ1 | hσ1 <;> simp [hσ1]
      rw [h0, h1]
      by_cases hσid : σ = 1
      · subst hσid; simp [signR]
      · have hσsw : σ = Equiv.swap 0 1 := by
          have ha : σ 0 = 0 ∨ σ 0 = 1 := by omega
          have hb : σ 1 = 0 ∨ σ 1 = 1 := by omega
          have hne : σ 0 ≠ σ 1 := fun heq => absurd (σ.injective heq) (by decide)
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact absurd (ha.trans hb.symm) hne
          · exfalso; apply hσid; ext i; fin_cases i <;> simp [ha, hb]
          · ext i; fin_cases i <;> simp [ha, hb]
          · exact absurd (ha.trans hb.symm) hne
        subst hσsw
        have hsws : signR (Equiv.swap (0 : Fin 2) 1) = -1 := by
          simp [signR, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]
        simp [hsws, hc (a q) (a p) j]
    have hargRest : ∀ j : Fin 7,
        u (Fin.cons j (fun r : Fin k => a (ψ ⟨r.val + 2, by omega⟩))) =
        signR (q174 ρ) * u (Fin.cons j (fun r : Fin k => a (q165 p q r))) := by
      intro j
      have hcomp : (Fin.cons j (fun r : Fin k => a (ψ ⟨r.val + 2, by omega⟩)) : Fin (k + 1) → Fin 7) =
          (Fin.cons j (fun r : Fin k => a (q165 p q r))) ∘ q174 ρ := by
        ext t
        by_cases ht : t.val = 0
        · have ht0 : t = 0 := Fin.ext ht
          subst ht0; simp [q174]
        · have hts : t = Fin.succ ⟨t.val - 1, by omega⟩ := by ext; simp; omega
          rw [hts]
          simp only [Function.comp_apply, Fin.cons_succ, q174, Equiv.coe_fn_mk,
            Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          have hstep : ψ ⟨t.val - 1 + 2, by omega⟩ = q165 p q (ρ ⟨t.val - 1, by omega⟩) := by
            simp only [ψ, Equiv.Perm.mul_apply, q173, q172, q171, q169, Equiv.coe_fn_mk]
            have hge1 : ¬ (t.val - 1 + 2 < 2) := by omega
            have hge2 : ¬ ((ρ ⟨t.val - 1, by omega⟩).val + 2 < 2) := by omega
            have hne1' : (ρ ⟨t.val - 1, by omega⟩).val + 2 ≠ 1 := by omega
            simp [hge1, hge2, hne1']
          rw [hstep]
          have hcons : (Fin.cons j (fun r : Fin k => a (q165 p q r)) : Fin (k + 1) → Fin 7)
              ⟨(ρ ⟨t.val - 1, by omega⟩).val + 1, by omega⟩ =
              a (q165 p q (ρ ⟨t.val - 1, by omega⟩)) := by
            have : (⟨(ρ ⟨t.val - 1, by omega⟩).val + 1, by omega⟩ : Fin (k + 1)) =
                Fin.succ (ρ ⟨t.val - 1, by omega⟩) := rfl
            rw [this, Fin.cons_succ]
          exact congr_arg Fin.val hcons.symm
      rw [hcomp, hu.2]
    simp_rw [harg01, hargRest]
    have hsignψ : signR ψ = signR (q171 p q hpq) * (signR σ * signR (q174 ρ)) := by
      show signR (q171 p q hpq * (q172 (k := k) σ * q173 ρ)) = _
      rw [q149, q149]
      simp only [signR, q175, q176]
    rw [hsignψ]
    have hpull : ∑ j : Fin 7, signR σ * c (a p) (a q) j *
        (signR (q174 ρ) * u (Fin.cons j (fun r : Fin k => a (q165 p q r)))) =
        signR σ * signR (q174 ρ) * ∑ j : Fin 7, c (a p) (a q) j *
          u (Fin.cons j (fun r : Fin k => a (q165 p q r))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]
    calc signR (q171 p q hpq) * (signR σ * signR (q174 ρ)) *
          (signR σ * signR (q174 ρ) * ∑ j, c (a p) (a q) j * u (Fin.cons j (fun r => a (q165 p q r))))
        = signR (q171 p q hpq) * (signR σ * signR σ) * (signR (q174 ρ) * signR (q174 ρ)) *
          ∑ j, c (a p) (a q) j * u (Fin.cons j (fun r => a (q165 p q r))) := by ring
      _ = signR (q171 p q hpq) *
          ∑ j, c (a p) (a q) j * u (Fin.cons j (fun r => a (q165 p q r))) := by
        rw [q150, q150, mul_one, mul_one]
  simp only [e, Equiv.ofBijective_apply, Fintype.sum_prod_type]
  simp_rw [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hne : (2 * (Nat.factorial k : ℝ)) ≠ 0 := by positivity
  simp only [nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  field_simp [hne]
  ring

/-! ### Section 6c: Maxwell equation dw = 4 * star3 q109, closedness d(star3 q109) = 0, and Einstein -/

def q178 (i j k : Fin 7) : ZSqrt2 := q100 (Sum.inr i) (Sum.inr j) (Sum.inr k)

lemma q179 (i j k : Fin 7) : mBracket q101 i j k = ZSqrt2.q12 (q178 i j k) := rfl

lemma q180 : ∀ i j l : Fin 7, q178 i j l = -q178 j i l := by decide

lemma q181 (i j l : Fin 7) : mBracket q101 i j l = -mBracket q101 j i l := by
  rw [q179, q179, q180 i j l, ZSqrt2.q18]

def q182 (a0 a1 a2 a3 : Fin 7) : ZSqrt2 :=
  ∑ j : Fin 7,
    (-(q178 a0 a1 j * ZSqrt2.q7 (q110 ![j, a2, a3])) +
      q178 a0 a2 j * ZSqrt2.q7 (q110 ![j, a1, a3]) -
      q178 a0 a3 j * ZSqrt2.q7 (q110 ![j, a1, a2]) -
      q178 a1 a2 j * ZSqrt2.q7 (q110 ![j, a0, a3]) +
      q178 a1 a3 j * ZSqrt2.q7 (q110 ![j, a0, a2]) -
      q178 a2 a3 j * ZSqrt2.q7 (q110 ![j, a0, a1]))

lemma q183 (a : Fin 4 → Fin 7) :
    differential (mBracket q101) q109 a = ZSqrt2.q12 (q182 (a 0) (a 1) (a 2) (a 3)) := by
  rw [q177 (mBracket q101) q181 q109 q113 (by decide) a]
  have hpairs : (Finset.univ : Finset {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
       ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  rw [hpairs,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs01 : signR (q171 (0 : Fin 4) 1 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (0 : Fin 4) 1 (by decide)) = 1 := by decide
    simp [signR, h]
  have hs02 : signR (q171 (0 : Fin 4) 2 (by decide)) = -1 := by
    have h : Equiv.Perm.sign (q171 (0 : Fin 4) 2 (by decide)) = -1 := by decide
    simp [signR, h]
  have hs03 : signR (q171 (0 : Fin 4) 3 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (0 : Fin 4) 3 (by decide)) = 1 := by decide
    simp [signR, h]
  have hs12 : signR (q171 (1 : Fin 4) 2 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (1 : Fin 4) 2 (by decide)) = 1 := by decide
    simp [signR, h]
  have hs13 : signR (q171 (1 : Fin 4) 3 (by decide)) = -1 := by
    have h : Equiv.Perm.sign (q171 (1 : Fin 4) 3 (by decide)) = -1 := by decide
    simp [signR, h]
  have hs23 : signR (q171 (2 : Fin 4) 3 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (2 : Fin 4) 3 (by decide)) = 1 := by decide
    simp [signR, h]
  have hr01 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 2 => a (q165 (0 : Fin 4) 1 r)) : Fin 3 → Fin 7) = ![j, a 2, a 3] := fun j => by ext t; fin_cases t <;> rfl
  have hr02 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 2 => a (q165 (0 : Fin 4) 2 r)) : Fin 3 → Fin 7) = ![j, a 1, a 3] := fun j => by ext t; fin_cases t <;> rfl
  have hr03 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 2 => a (q165 (0 : Fin 4) 3 r)) : Fin 3 → Fin 7) = ![j, a 1, a 2] := fun j => by ext t; fin_cases t <;> rfl
  have hr12 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 2 => a (q165 (1 : Fin 4) 2 r)) : Fin 3 → Fin 7) = ![j, a 0, a 3] := fun j => by ext t; fin_cases t <;> rfl
  have hr13 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 2 => a (q165 (1 : Fin 4) 3 r)) : Fin 3 → Fin 7) = ![j, a 0, a 2] := fun j => by ext t; fin_cases t <;> rfl
  have hr23 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 2 => a (q165 (2 : Fin 4) 3 r)) : Fin 3 → Fin 7) = ![j, a 0, a 1] := fun j => by ext t; fin_cases t <;> rfl
  simp only [hs01, hs02, hs03, hs12, hs13, hs23, hr01, hr02, hr03, hr12, hr13, hr23]
  simp only [q182, ZSqrt2.q21, ZSqrt2.q17, ZSqrt2.q19, ZSqrt2.q18,
    ZSqrt2.q20, ZSqrt2.q15, q179, q111]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

lemma q184 :
    ∀ a0 a1 : Fin 7, a0 < a1 → ∀ a2 : Fin 7, a1 < a2 → ∀ a3 : Fin 7, a2 < a3 →
      q182 a0 a1 a2 a3 = ZSqrt2.q7 (4 * q160 ![a0, a1, a2, a3]) := by
  decide

lemma q185 (a : Fin 4 → Fin 7) :
    differential (mBracket q101) q109 a = 4 * star3 q109 a := by
  have halt_rhs : IsAlternating (fun x => 4 * star3 q109 x) :=
    ⟨fun x hx => by simp [q162.1 x hx],
     fun x s => by simp only [q162.2 x s]; ring⟩
  refine q163 (q164 _ _) halt_rhs ?_ a
  intro x hx
  have hxeq : x = ![x 0, x 1, x 2, x 3] := by ext t; fin_cases t <;> rfl
  rw [q183,
    q184 (x 0) (x 1) (hx (by decide)) (x 2) (hx (by decide)) (x 3) (hx (by decide)),
    ZSqrt2.q15, q161, ← hxeq]
  push_cast; ring

def q186 (a0 a1 a2 a3 a4 : Fin 7) : ZSqrt2 :=
  ∑ j : Fin 7,
    (-(q178 a0 a1 j * ZSqrt2.q7 (q160 ![j, a2, a3, a4])) +
      q178 a0 a2 j * ZSqrt2.q7 (q160 ![j, a1, a3, a4]) -
      q178 a0 a3 j * ZSqrt2.q7 (q160 ![j, a1, a2, a4]) +
      q178 a0 a4 j * ZSqrt2.q7 (q160 ![j, a1, a2, a3]) -
      q178 a1 a2 j * ZSqrt2.q7 (q160 ![j, a0, a3, a4]) +
      q178 a1 a3 j * ZSqrt2.q7 (q160 ![j, a0, a2, a4]) -
      q178 a1 a4 j * ZSqrt2.q7 (q160 ![j, a0, a2, a3]) -
      q178 a2 a3 j * ZSqrt2.q7 (q160 ![j, a0, a1, a4]) +
      q178 a2 a4 j * ZSqrt2.q7 (q160 ![j, a0, a1, a3]) -
      q178 a3 a4 j * ZSqrt2.q7 (q160 ![j, a0, a1, a2]))

lemma q187 (a : Fin 5 → Fin 7) :
    differential (mBracket q101) (star3 q109) a = ZSqrt2.q12 (q186 (a 0) (a 1) (a 2) (a 3) (a 4)) := by
  rw [q177 (mBracket q101) q181 (star3 q109) q162 (by decide) a]
  have hpairs : (Finset.univ : Finset {pq : Fin 5 × Fin 5 // pq.1 < pq.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(0, 4), by decide⟩,
       ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩,
       ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(3, 4), by decide⟩} := by decide
  rw [hpairs,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hs01 : signR (q171 (0 : Fin 5) 1 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (0 : Fin 5) 1 (by decide)) = 1 := by decide
    simp [signR, h]
  have hs02 : signR (q171 (0 : Fin 5) 2 (by decide)) = -1 := by
    have h : Equiv.Perm.sign (q171 (0 : Fin 5) 2 (by decide)) = -1 := by decide
    simp [signR, h]
  have hs03 : signR (q171 (0 : Fin 5) 3 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (0 : Fin 5) 3 (by decide)) = 1 := by decide
    simp [signR, h]
  have hs04 : signR (q171 (0 : Fin 5) 4 (by decide)) = -1 := by
    have h : Equiv.Perm.sign (q171 (0 : Fin 5) 4 (by decide)) = -1 := by decide
    simp [signR, h]
  have hs12 : signR (q171 (1 : Fin 5) 2 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (1 : Fin 5) 2 (by decide)) = 1 := by decide
    simp [signR, h]
  have hs13 : signR (q171 (1 : Fin 5) 3 (by decide)) = -1 := by
    have h : Equiv.Perm.sign (q171 (1 : Fin 5) 3 (by decide)) = -1 := by decide
    simp [signR, h]
  have hs14 : signR (q171 (1 : Fin 5) 4 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (1 : Fin 5) 4 (by decide)) = 1 := by decide
    simp [signR, h]
  have hs23 : signR (q171 (2 : Fin 5) 3 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (2 : Fin 5) 3 (by decide)) = 1 := by decide
    simp [signR, h]
  have hs24 : signR (q171 (2 : Fin 5) 4 (by decide)) = -1 := by
    have h : Equiv.Perm.sign (q171 (2 : Fin 5) 4 (by decide)) = -1 := by decide
    simp [signR, h]
  have hs34 : signR (q171 (3 : Fin 5) 4 (by decide)) = 1 := by
    have h : Equiv.Perm.sign (q171 (3 : Fin 5) 4 (by decide)) = 1 := by decide
    simp [signR, h]
  have hr01 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (0 : Fin 5) 1 r)) : Fin 4 → Fin 7) = ![j, a 2, a 3, a 4] := fun j => by ext t; fin_cases t <;> rfl
  have hr02 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (0 : Fin 5) 2 r)) : Fin 4 → Fin 7) = ![j, a 1, a 3, a 4] := fun j => by ext t; fin_cases t <;> rfl
  have hr03 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (0 : Fin 5) 3 r)) : Fin 4 → Fin 7) = ![j, a 1, a 2, a 4] := fun j => by ext t; fin_cases t <;> rfl
  have hr04 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (0 : Fin 5) 4 r)) : Fin 4 → Fin 7) = ![j, a 1, a 2, a 3] := fun j => by ext t; fin_cases t <;> rfl
  have hr12 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (1 : Fin 5) 2 r)) : Fin 4 → Fin 7) = ![j, a 0, a 3, a 4] := fun j => by ext t; fin_cases t <;> rfl
  have hr13 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (1 : Fin 5) 3 r)) : Fin 4 → Fin 7) = ![j, a 0, a 2, a 4] := fun j => by ext t; fin_cases t <;> rfl
  have hr14 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (1 : Fin 5) 4 r)) : Fin 4 → Fin 7) = ![j, a 0, a 2, a 3] := fun j => by ext t; fin_cases t <;> rfl
  have hr23 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (2 : Fin 5) 3 r)) : Fin 4 → Fin 7) = ![j, a 0, a 1, a 4] := fun j => by ext t; fin_cases t <;> rfl
  have hr24 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (2 : Fin 5) 4 r)) : Fin 4 → Fin 7) = ![j, a 0, a 1, a 3] := fun j => by ext t; fin_cases t <;> rfl
  have hr34 : ∀ j : Fin 7, (Fin.cons j (fun r : Fin 3 => a (q165 (3 : Fin 5) 4 r)) : Fin 4 → Fin 7) = ![j, a 0, a 1, a 2] := fun j => by ext t; fin_cases t <;> rfl
  simp only [hs01, hs02, hs03, hs04, hs12, hs13, hs14, hs23, hs24, hs34,
    hr01, hr02, hr03, hr04, hr12, hr13, hr14, hr23, hr24, hr34]
  simp only [q186, ZSqrt2.q21, ZSqrt2.q17, ZSqrt2.q19, ZSqrt2.q18,
    ZSqrt2.q20, ZSqrt2.q15, q179, q161]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

lemma q188 :
    ∀ a0 a1 : Fin 7, a0 < a1 → ∀ a2 : Fin 7, a1 < a2 → ∀ a3 : Fin 7, a2 < a3 →
      ∀ a4 : Fin 7, a3 < a4 → q186 a0 a1 a2 a3 a4 = 0 := by
  decide

lemma q189 (a : Fin 5 → Fin 7) :
    differential (mBracket q101) (star3 q109) a = 0 := by
  have halt_zero : IsAlternating (fun _ : Fin 5 → Fin 7 => (0 : ℝ)) :=
    ⟨fun _ _ => rfl, fun _ _ => by ring⟩
  refine q163 (q164 _ _) halt_zero ?_ a
  intro x hx
  rw [q187,
    q188 (x 0) (x 1) (hx (by decide)) (x 2) (hx (by decide))
      (x 3) (hx (by decide)) (x 4) (hx (by decide)),
    ZSqrt2.q13]

/-! ### Section 6d: normSq, contraction, ricci, and Einstein equation -/

lemma q190 : (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, q110 ![i, j, k] ^ 2) = 384 := by decide

lemma q191 : normSq q109 = 64 := by
  unfold normSq
  let e : (Fin 3 → Fin 7) ≃ Fin 7 × Fin 7 × Fin 7 :=
    { toFun := fun f => (f 0, f 1, f 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun f => by ext r; fin_cases r <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, q111]
  have h : (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, (q110 ![i, j, k] : ℝ) ^ 2) =
      ((∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, q110 ![i, j, k] ^ 2 : ℤ) : ℝ) := by
    push_cast; rfl
  rw [h, q190]; norm_num

lemma q192 :
    ∀ i j : Fin 7, (∑ r : Fin 7, ∑ s : Fin 7, q110 ![i, r, s] * q110 ![j, r, s]) =
      if i = j then (if i = 2 then 0 else 64) else 0 := by
  decide

lemma q193 (i j : Fin 7) :
    contraction q109 i j = if i = j then (if i = 2 then 0 else 32) else 0 := by
  unfold contraction
  let e : (Fin 2 → Fin 7) ≃ Fin 7 × Fin 7 :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun t => ![t.1, t.2]
      left_inv := fun f => by ext r; fin_cases r <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  have hcons : ∀ (x r s : Fin 7), Fin.cons x ![r, s] = ![x, r, s] := fun x r s => by
    ext t; fin_cases t <;> rfl
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, hcons, q111]
  have h : (∑ r : Fin 7, ∑ s : Fin 7, (q110 ![i, r, s] : ℝ) * (q110 ![j, r, s] : ℝ)) =
      ((∑ r : Fin 7, ∑ s : Fin 7, q110 ![i, r, s] * q110 ![j, r, s] : ℤ) : ℝ) := by
    push_cast; rfl
  rw [h, q192]
  split_ifs <;> norm_num

def q194 (i j k : Fin 7) : ZSqrt2 :=
  q178 i j k - q178 j k i + q178 k i j

lemma q195 (i j k : Fin 7) :
    2 * connection q101 i j k = ZSqrt2.q12 (q194 i j k) := by
  unfold connection q194
  rw [ZSqrt2.q17, ZSqrt2.q19, q179, q179, q179]
  ring

def q196 (j k : Fin 7) : ZSqrt2 :=
  ∑ i : Fin 7,
    ((∑ l : Fin 7,
      (q194 j k l * q194 i l i - q194 i k l * q194 j l i -
       (ZSqrt2.q7 2 * q178 i j l) * q194 l k i)) -
     ZSqrt2.q7 4 * ∑ a : Fin 3,
       q100 (Sum.inr i) (Sum.inr j) (Sum.inl a) * q100 (Sum.inl a) (Sum.inr k) (Sum.inr i))

lemma q197 (j k : Fin 7) :
    4 * ricci q101 j k = ZSqrt2.q12 (q196 j k) := by
  unfold ricci q196
  rw [Finset.mul_sum, ZSqrt2.q21]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ZSqrt2.q19, ZSqrt2.q21,
    ZSqrt2.q20, ZSqrt2.q15, ZSqrt2.q21]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [ZSqrt2.q19, ZSqrt2.q19, ZSqrt2.q20, ZSqrt2.q20, ZSqrt2.q20,
      ZSqrt2.q20, ZSqrt2.q15, ← q195, ← q195,
      ← q195, ← q195, ← q195, ← q179]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ZSqrt2.q20]; rfl

lemma q198 :
    ∀ j k : Fin 7, q196 j k =
      if j = k then ZSqrt2.q7 (if j = 2 then 96 else 32) else 0 := by
  decide

lemma q199 (j k : Fin 7) :
    ricci q101 j k = if j = k then (if j = 2 then 24 else 8) else 0 := by
  have h := q197 j k
  rw [q198 j k] at h
  split_ifs at h ⊢
  · rw [ZSqrt2.q15] at h; norm_num at h; linarith
  · rw [ZSqrt2.q15] at h; norm_num at h; linarith
  · rw [ZSqrt2.q13] at h; linarith

lemma q200 (i j : Fin 7) :
    ricci q101 i j = (4 ^ 2 + 2 * normSq q109) / 6 * (if i = j then 1 else 0) -
      contraction q109 i j / 2 := by
  rw [q199, q191, q193]
  split_ifs <;> norm_num

end OMA.P_arxiv_1802_00248

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_00248.main :=
  ⟨8, 3, OMA.P_arxiv_1802_00248.q70, OMA.P_arxiv_1802_00248.q71,
   OMA.P_arxiv_1802_00248.q85, OMA.P_arxiv_1802_00248.q101,
   OMA.P_arxiv_1802_00248.q109, 4,
   OMA.P_arxiv_1802_00248.q74,
   OMA.P_arxiv_1802_00248.q76,
   OMA.P_arxiv_1802_00248.q84,
   OMA.P_arxiv_1802_00248.q75,
   fun _ h => h.1,
   OMA.P_arxiv_1802_00248.q86,
   OMA.P_arxiv_1802_00248.q92,
   OMA.P_arxiv_1802_00248.q93,
   OMA.P_arxiv_1802_00248.q105,
   OMA.P_arxiv_1802_00248.q113,
   OMA.P_arxiv_1802_00248.q114,
   OMA.P_arxiv_1802_00248.q123,
   by norm_num,
   OMA.P_arxiv_1802_00248.q144,
   OMA.P_arxiv_1802_00248.q185,
   OMA.P_arxiv_1802_00248.q189,
   OMA.P_arxiv_1802_00248.q200⟩
