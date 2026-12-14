import OMAStatements.S_mo_89880
import Mathlib

/-!
# mo-89880: the two largest singular values of a traceless Kronecker sum

For traceless `4 × 4` complex matrices `A, B` with `‖A‖² + ‖B‖² = 1/4` and orthonormal `u, v`,
`‖C u‖² + ‖C v‖² ≤ 1/2` where `C = A ⊗ I + I ⊗ B`.

The proof follows Z. Song and L. Chen, A partial-trace matrix inequality and Werner-state
distillability, arXiv:2607.23416 (2026), Lemmas 3 and 4, Theorem 5 and Corollary 6:

* `L3`: for `z` in the range of the doubly antisymmetric projection `Pmm` and a rank-two
  projection `Q`, `‖Q z‖² ≤ ‖z‖² / 2` (Ky Fan bound for the top two eigenvalues of `z zᴴ`, a
  top-two Takagi pair built from the eigenvectors, and positivity of the exchange form on
  `h ⊗ k + k ⊗ h`, which splits as a sum of four squared Frobenius norms).
* `lemma4`: the projection estimate `‖Q ξ₀ Qᵀ‖² ≤ 2 ‖Ppp ξ‖²`.
* `thm5`: the rank-two partial-trace inequality, via an exact algebraic identity.
* `main_proof`: Corollary 6 for `d = 4`, by Cauchy-Schwarz against the traceless parts.
-/

open Matrix Finset
open scoped ComplexOrder Kronecker

namespace MO89880

section HS

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Hilbert-Schmidt pairing of two matrices. -/
def hs (X Y : Matrix m n ℂ) : ℂ := ∑ i, ∑ j, star (X i j) * Y i j

/-- Squared Frobenius norm. -/
def fn (X : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)

theorem fn_nonneg (X : Matrix m n ℂ) : 0 ≤ fn X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem hs_self (X : Matrix m n ℂ) : hs X X = (fn X : ℂ) := by
  unfold hs fn
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

theorem hs_add_left (X Y Z : Matrix m n ℂ) : hs (X + Y) Z = hs X Z + hs Y Z := by
  simp only [hs, ← Finset.sum_add_distrib, Matrix.add_apply, star_add, add_mul]

theorem hs_add_right (X Y Z : Matrix m n ℂ) : hs X (Y + Z) = hs X Y + hs X Z := by
  simp only [hs, ← Finset.sum_add_distrib, Matrix.add_apply, mul_add]

theorem hs_sub_left (X Y Z : Matrix m n ℂ) : hs (X - Y) Z = hs X Z - hs Y Z := by
  simp only [hs, ← Finset.sum_sub_distrib, Matrix.sub_apply, star_sub, sub_mul]

theorem hs_sub_right (X Y Z : Matrix m n ℂ) : hs X (Y - Z) = hs X Y - hs X Z := by
  simp only [hs, ← Finset.sum_sub_distrib, Matrix.sub_apply, mul_sub]

theorem hs_smul_left (c : ℂ) (X Y : Matrix m n ℂ) : hs (c • X) Y = star c * hs X Y := by
  simp only [hs, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, star_mul', mul_assoc]

theorem hs_smul_right (c : ℂ) (X Y : Matrix m n ℂ) : hs X (c • Y) = c * hs X Y := by
  simp only [hs, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem hs_zero_right (X : Matrix m n ℂ) : hs X 0 = 0 := by
  simp [hs]

theorem hs_conj (X Y : Matrix m n ℂ) : hs Y X = star (hs X Y) := by
  simp only [hs, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem hs_eq_trace (X Y : Matrix m n ℂ) : hs X Y = trace (Xᴴ * Y) := by
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem hs_mul_left {k : Type*} [Fintype k] (X : Matrix m n ℂ) (A : Matrix m k ℂ)
    (Y : Matrix k n ℂ) : hs X (A * Y) = hs (Aᴴ * X) Y := by
  rw [hs_eq_trace, hs_eq_trace, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem hs_mul_right {k : Type*} [Fintype k] (X : Matrix m n ℂ) (Y : Matrix m k ℂ)
    (B : Matrix k n ℂ) : hs X (Y * B) = hs (X * Bᴴ) Y := by
  rw [hs_eq_trace, hs_eq_trace, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    trace_mul_comm, ← Matrix.mul_assoc]

theorem hs_transpose (X Y : Matrix m m ℂ) : hs X Yᵀ = hs Xᵀ Y := by
  simp only [hs, transpose_apply]
  rw [Finset.sum_comm]

theorem fn_transpose (X : Matrix m m ℂ) : fn Xᵀ = fn X := by
  show ∑ i, ∑ j, Complex.normSq (X j i) = ∑ i, ∑ j, Complex.normSq (X i j)
  exact Finset.sum_comm

theorem norm_hs_le (X Y : Matrix m n ℂ) : ‖hs X Y‖ ^ 2 ≤ fn X * fn Y := by
  have h1 : ‖hs X Y‖ ≤ ∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖ := by
    unfold hs
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)))
    rw [norm_mul, norm_star]
  have h2 : (∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖) ^ 2 ≤ fn X * fn Y := by
    have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
      (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
    have e1 : ∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖ = ∑ p : m × n, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ :=
      (Fintype.sum_prod_type' (fun i j => ‖X i j‖ * ‖Y i j‖)).symm
    have e2 : ∀ Z : Matrix m n ℂ, fn Z = ∑ p : m × n, ‖Z p.1 p.2‖ ^ 2 := by
      intro Z
      rw [fn, ← Fintype.sum_prod_type' (fun i j => Complex.normSq (Z i j))]
      simp only [Complex.normSq_eq_norm_sq]
    rw [e1, e2 X, e2 Y]
    exact key
  calc ‖hs X Y‖ ^ 2 ≤ (∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖) ^ 2 := by
        gcongr
    _ ≤ fn X * fn Y := h2

theorem re_hs_sq_le (X Y : Matrix m n ℂ) : (hs X Y).re ^ 2 ≤ fn X * fn Y := by
  have h := norm_hs_le X Y
  have h2 : |(hs X Y).re| ≤ ‖hs X Y‖ := Complex.abs_re_le_norm _
  have h3 : (hs X Y).re ^ 2 ≤ ‖hs X Y‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

end HS

section Swap

variable {α β : Type*}

/-- Exchange of the two `α` factors. -/
def FA (X : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun i j => X (j.1, i.2) (i.1, j.2)

/-- Exchange of the two `β` factors. -/
def FB (X : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun i j => X (i.1, j.2) (j.1, i.2)

@[simp] theorem FA_apply (X : Matrix (α × β) (α × β) ℂ) (i j : α × β) :
    FA X i j = X (j.1, i.2) (i.1, j.2) := rfl

@[simp] theorem FB_apply (X : Matrix (α × β) (α × β) ℂ) (i j : α × β) :
    FB X i j = X (i.1, j.2) (j.1, i.2) := rfl

theorem FA_add (X Y : Matrix (α × β) (α × β) ℂ) : FA (X + Y) = FA X + FA Y := by
  ext; simp

theorem FA_sub (X Y : Matrix (α × β) (α × β) ℂ) : FA (X - Y) = FA X - FA Y := by
  ext; simp

theorem FA_smul (c : ℂ) (X : Matrix (α × β) (α × β) ℂ) : FA (c • X) = c • FA X := by
  ext; simp

theorem FB_add (X Y : Matrix (α × β) (α × β) ℂ) : FB (X + Y) = FB X + FB Y := by
  ext; simp

theorem FB_sub (X Y : Matrix (α × β) (α × β) ℂ) : FB (X - Y) = FB X - FB Y := by
  ext; simp

theorem FB_smul (c : ℂ) (X : Matrix (α × β) (α × β) ℂ) : FB (c • X) = c • FB X := by
  ext; simp

theorem FB_transpose (X : Matrix (α × β) (α × β) ℂ) : FB Xᵀ = FA X := by
  ext; simp

theorem FA_transpose (X : Matrix (α × β) (α × β) ℂ) : FA Xᵀ = FB X := by
  ext; simp

/-- Projection onto vectors antisymmetric under both partial exchanges. -/
noncomputable def Pmm (X : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  (1 / 4 : ℂ) • (X - FA X - FB X + Xᵀ)

/-- Projection onto vectors symmetric under both partial exchanges. -/
noncomputable def Ppp (X : Matrix (α × β) (α × β) ℂ) : Matrix (α × β) (α × β) ℂ :=
  (1 / 4 : ℂ) • (X + FA X + FB X + Xᵀ)

theorem Pmm_Pmm (X : Matrix (α × β) (α × β) ℂ) : Pmm (Pmm X) = Pmm X := by
  ext i j; simp [Pmm]; ring

theorem Ppp_Pmm (X : Matrix (α × β) (α × β) ℂ) : Ppp (Pmm X) = 0 := by
  ext i j; simp [Pmm, Ppp]; ring

theorem Pmm_transpose (X : Matrix (α × β) (α × β) ℂ) : (Pmm X)ᵀ = Pmm X := by
  ext i j; simp [Pmm]; ring

theorem Pmm_of_transpose (X : Matrix (α × β) (α × β) ℂ) : Pmm Xᵀ = Pmm X := by
  ext i j; simp [Pmm]; ring

theorem Ppp_of_transpose (X : Matrix (α × β) (α × β) ℂ) : Ppp Xᵀ = Ppp X := by
  ext i j; simp [Ppp]; ring

theorem Ppp_add_Pmm (X : Matrix (α × β) (α × β) ℂ) :
    Ppp X + Pmm X = (1 / 2 : ℂ) • (X + Xᵀ) := by
  ext i j; simp [Pmm, Ppp]; ring

theorem Ppp_Ppp (X : Matrix (α × β) (α × β) ℂ) : Ppp (Ppp X) = Ppp X := by
  ext i j; simp [Ppp]; ring

variable [Fintype α] [Fintype β]

/-- The coordinate involution behind `FA`. -/
def swA : (α × β) × (α × β) ≃ (α × β) × (α × β) where
  toFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  invFun p := ((p.2.1, p.1.2), (p.1.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinate involution behind `FB`. -/
def swB : (α × β) × (α × β) ≃ (α × β) × (α × β) where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem hs_FA (X Y : Matrix (α × β) (α × β) ℂ) : hs X (FA Y) = hs (FA X) Y := by
  unfold hs
  rw [← Fintype.sum_prod_type' (fun i j => star (X i j) * FA Y i j),
    ← Fintype.sum_prod_type' (fun i j => star (FA X i j) * Y i j)]
  exact Fintype.sum_equiv swA _ _ fun _ => rfl

theorem hs_FB (X Y : Matrix (α × β) (α × β) ℂ) : hs X (FB Y) = hs (FB X) Y := by
  unfold hs
  rw [← Fintype.sum_prod_type' (fun i j => star (X i j) * FB Y i j),
    ← Fintype.sum_prod_type' (fun i j => star (FB X i j) * Y i j)]
  exact Fintype.sum_equiv swB _ _ fun _ => rfl

theorem hs_Pmm (X Y : Matrix (α × β) (α × β) ℂ) : hs X (Pmm Y) = hs (Pmm X) Y := by
  simp only [Pmm, hs_smul_left, hs_smul_right, hs_add_left, hs_add_right, hs_sub_left,
    hs_sub_right, hs_FA, hs_FB, hs_transpose]
  congr 1
  simp

theorem hs_Ppp (X Y : Matrix (α × β) (α × β) ℂ) : hs X (Ppp Y) = hs (Ppp X) Y := by
  simp only [Ppp, hs_smul_left, hs_smul_right, hs_add_left, hs_add_right, hs_FA, hs_FB,
    hs_transpose]
  congr 1
  simp

theorem fn_Pmm (X : Matrix (α × β) (α × β) ℂ) : (fn (Pmm X) : ℂ) = hs X (Pmm X) := by
  rw [← hs_self, ← hs_Pmm, Pmm_Pmm]

theorem hs_Ppp_Pmm (X Y : Matrix (α × β) (α × β) ℂ) : hs (Ppp X) (Pmm Y) = 0 := by
  rw [← hs_Ppp, Ppp_Pmm, hs_zero_right]

end Swap


theorem star_half : star (1 / 2 : ℂ) = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.star_def,
    Complex.conj_ofReal]

section Lemma4

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem lemma4 (Q ξ : Matrix (α × β) (α × β) ℂ) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hL3 : ∀ z : Matrix (α × β) (α × β) ℂ, Pmm z = z → fn (Q * z) ≤ fn z / 2)
    (hξ : (1 - Q) * ξ = 0) :
    fn (Q * ((1 / 2 : ℂ) • (ξ + ξᵀ)) * Qᵀ) / 2 ≤ fn (Ppp ξ) := by
  have hQTh : Qᵀᴴ = Qᵀ := by
    rw [transpose_conjTranspose, ← conjTranspose_transpose, hQh]
  have hQTQT : Qᵀ * Qᵀ = Qᵀ := by rw [← transpose_mul, hQQ]
  have hξQ : Q * ξ = ξ := by
    have h0 : ξ - Q * ξ = 0 := by rw [← hξ, Matrix.sub_mul, Matrix.one_mul]
    exact (sub_eq_zero.mp h0).symm
  have hξTQ : ξᵀ * Qᵀ = ξᵀ := by rw [← transpose_mul, hξQ]
  set ξ₀ : Matrix (α × β) (α × β) ℂ := (1 / 2 : ℂ) • (ξ + ξᵀ) with hξ₀
  set z := Pmm ξ with hz
  set y := Q * ξ₀ * Qᵀ with hy
  set η := ξ₀ - (1 / 2 : ℂ) • y with hη
  have hzz : Pmm z = z := Pmm_Pmm ξ
  have hzT : zᵀ = z := Pmm_transpose ξ
  have hξ₀T : ξ₀ᵀ = ξ₀ := by
    rw [hξ₀, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hPξ₀ : Pmm ξ₀ = z := by
    ext i j; simp [hξ₀, hz, Pmm]; ring
  have hPPξ₀ : Ppp ξ₀ = Ppp ξ := by
    ext i j; simp [hξ₀, Ppp]; ring
  have hsplit : Ppp ξ₀ + Pmm ξ₀ = ξ₀ := by
    rw [Ppp_add_Pmm, hξ₀T]; ext i j; simp; ring
  have hfn : fn ξ₀ = fn (Ppp ξ) + fn z := by
    have h : hs ξ₀ ξ₀ = hs (Ppp ξ₀) (Ppp ξ₀) + hs (Pmm ξ₀) (Pmm ξ₀) := by
      conv_lhs => rw [← hsplit]
      rw [hs_add_left, hs_add_right, hs_add_right, hs_Ppp_Pmm, hs_conj (Ppp ξ₀) (Pmm ξ₀),
        hs_Ppp_Pmm]
      simp
    rw [hs_self, hs_self, hs_self, hPPξ₀, hPξ₀] at h
    exact_mod_cast h
  have hQperp : Q * ξ₀ + ξ₀ * Qᵀ - y = ξ₀ := by
    rw [hy, hξ₀]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    rw [hξQ, hξTQ, Matrix.mul_assoc Q ξᵀ Qᵀ, hξTQ]
    module
  have hQy : Q * y = y := by rw [hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
  have hyQ : y * Qᵀ = y := by rw [hy, Matrix.mul_assoc, hQTQT]
  have hηeq : Q * η + η * Qᵀ = ξ₀ := by
    have e : Q * η + η * Qᵀ = Q * ξ₀ + ξ₀ * Qᵀ - y := by
      rw [hη, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul Q (1 / 2 : ℂ) y,
        Matrix.smul_mul (1 / 2 : ℂ) y Qᵀ, hQy, hyQ]
      module
    rw [e, hQperp]
  have hzξ₀ : hs z ξ₀ = (fn z : ℂ) := by
    rw [← hPξ₀, ← hs_Pmm, fn_Pmm]
  have h1 : hs z ξ₀ = hs (Q * z) (Q * η) + hs (z * Qᵀ) (η * Qᵀ) := by
    have e1 : hs (Q * z) (Q * η) = hs z (Q * η) := by
      rw [hs_mul_left (Q * z) Q η, hs_mul_left z Q η, hQh, ← Matrix.mul_assoc, hQQ]
    have e2 : hs (z * Qᵀ) (η * Qᵀ) = hs z (η * Qᵀ) := by
      rw [hs_mul_right (z * Qᵀ) η Qᵀ, hs_mul_right z η Qᵀ, hQTh, Matrix.mul_assoc, hQTQT]
    rw [e1, e2, ← hs_add_right, hηeq]
  have h2 : fn (z * Qᵀ) = fn (Q * z) := by
    rw [← fn_transpose (z * Qᵀ), transpose_mul, transpose_transpose, hzT]
  have h3 : fn (Q * η) + fn (η * Qᵀ) = fn ξ₀ - fn y / 2 := by
    have e1 : (fn (Q * η) : ℂ) = hs η (Q * η) := by
      rw [← hs_self, hs_mul_left (Q * η) Q η, hs_mul_left η Q η, hQh, ← Matrix.mul_assoc, hQQ]
    have e2 : (fn (η * Qᵀ) : ℂ) = hs η (η * Qᵀ) := by
      rw [← hs_self, hs_mul_right (η * Qᵀ) η Qᵀ, hs_mul_right η η Qᵀ, hQTh, Matrix.mul_assoc,
        hQTQT]
    have e3 : (fn y : ℂ) = hs y ξ₀ := by
      rw [← hs_self]
      show hs y (Q * ξ₀ * Qᵀ) = hs y ξ₀
      rw [hs_mul_right, hQTh, hyQ, hs_mul_left, hQh, hQy]
    have e4 : hs η ξ₀ = hs ξ₀ ξ₀ - (1 / 2 : ℂ) * hs y ξ₀ := by
      rw [hη, hs_sub_left, hs_smul_left (1 / 2 : ℂ) y ξ₀, star_half]
    have e5 : ((fn (Q * η) + fn (η * Qᵀ) : ℝ) : ℂ) = ((fn ξ₀ - fn y / 2 : ℝ) : ℂ) := by
      push_cast
      rw [e1, e2, ← hs_add_right, hηeq, e3, e4, hs_self]
      ring
    exact_mod_cast e5
  have hCS1 := re_hs_sq_le (Q * z) (Q * η)
  have hCS2 := re_hs_sq_le (z * Qᵀ) (η * Qᵀ)
  have hL := hL3 z hzz
  have hre : fn z = (hs (Q * z) (Q * η)).re + (hs (z * Qᵀ) (η * Qᵀ)).re := by
    have h := congrArg Complex.re (hzξ₀.symm.trans h1)
    simpa using h
  rw [h2] at hCS2
  have hn : 0 ≤ fn z := fn_nonneg _
  have hp : 0 ≤ fn (Q * η) := fn_nonneg _
  have hq : 0 ≤ fn (η * Qᵀ) := fn_nonneg _
  have key : fn z * fn z ≤ fn z * (fn (Q * η) + fn (η * Qᵀ)) := by
    nlinarith [sq_nonneg ((hs (Q * z) (Q * η)).re - (hs (z * Qᵀ) (η * Qᵀ)).re),
      mul_le_mul_of_nonneg_right hL (add_nonneg hp hq)]
  have hnpq : fn z ≤ fn (Q * η) + fn (η * Qᵀ) := by
    rcases hn.lt_or_eq with h | h
    · exact le_of_mul_le_mul_left key h
    · rw [← h]; positivity
  linarith [hfn, h3]

end Lemma4


section Atoms

variable {α β : Type*} [Fintype α] [Fintype β]

theorem hs_vmv {ι : Type*} [Fintype ι] (a b c d : ι → ℂ) :
    hs (vecMulVec a b) (vecMulVec c d) = (star a ⬝ᵥ c) * (star b ⬝ᵥ d) := by
  simp only [hs, vecMulVec_apply, dotProduct, Pi.star_apply, Finset.sum_mul_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem hs_vmv_T {ι : Type*} [Fintype ι] (a b c d : ι → ℂ) :
    hs (vecMulVec a b) (vecMulVec c d)ᵀ = (star a ⬝ᵥ d) * (star b ⬝ᵥ c) := by
  rw [transpose_vecMulVec, hs_vmv]

theorem hs_vmv_left {ι : Type*} [Fintype ι] (a b : ι → ℂ) (Z : Matrix ι ι ℂ) :
    hs (vecMulVec a b) Z = star a ⬝ᵥ (Z *ᵥ star b) := by
  simp only [hs, vecMulVec_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem atomA (h k : α × β → ℂ) : hs (vecMulVec h k) (FA (vecMulVec h k)) =
    ((∑ b₁, ∑ b₂, Complex.normSq (∑ a, star (k (a, b₂)) * h (a, b₁)) : ℝ) : ℂ) := by
  push_cast
  simp_rw [Complex.normSq_eq_conj_mul_self]
  simp only [hs, FA_apply, vecMulVec_apply, Fintype.sum_prod_type, map_sum, map_mul,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  calc ∑ a₁, ∑ a₂, ∑ b₂, star (h (a₁, b₁) * k (a₂, b₂)) * (h (a₂, b₁) * k (a₁, b₂))
      = ∑ a₁, ∑ b₂, ∑ a₂, star (h (a₁, b₁) * k (a₂, b₂)) * (h (a₂, b₁) * k (a₁, b₂)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₂, ∑ a₁, ∑ a₂, star (h (a₁, b₁) * k (a₂, b₂)) * (h (a₂, b₁) * k (a₁, b₂)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_conj]
        ring

theorem atomB (h k : α × β → ℂ) : hs (vecMulVec h k) (FA (vecMulVec k h)) =
    ((∑ a₁, ∑ a₂, Complex.normSq (∑ b, k (a₂, b) * star (h (a₁, b))) : ℝ) : ℂ) := by
  push_cast
  simp_rw [Complex.normSq_eq_conj_mul_self]
  simp only [hs, FA_apply, vecMulVec_apply, Fintype.sum_prod_type, map_sum, map_mul,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  calc ∑ b₁, ∑ a₂, ∑ b₂, star (h (a₁, b₁) * k (a₂, b₂)) * (k (a₂, b₁) * h (a₁, b₂))
      = ∑ a₂, ∑ b₁, ∑ b₂, star (h (a₁, b₁) * k (a₂, b₂)) * (k (a₂, b₁) * h (a₁, b₂)) :=
        Finset.sum_comm
    _ = ∑ a₂, ∑ b₂, ∑ b₁, star (h (a₁, b₁) * k (a₂, b₂)) * (k (a₂, b₁) * h (a₁, b₂)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ =>
          Finset.sum_congr rfl fun b₁ _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_conj]
        ring

theorem re_hs_FA_sym_nonneg (h k : α × β → ℂ) :
    0 ≤ (hs (vecMulVec h k + vecMulVec k h) (FA (vecMulVec h k + vecMulVec k h))).re := by
  rw [FA_add, hs_add_left, hs_add_right, hs_add_right, atomA, atomB, atomB k h, atomA k h]
  simp only [Complex.add_re, Complex.ofReal_re]
  refine add_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_) <;>
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end Atoms


section Takagi

variable {α β : Type*} [Fintype α] [Fintype β]

theorem takagi_bound (z : Matrix (α × β) (α × β) ℂ) (hz : Pmm z = z) (g₀ g₁ : α × β → ℂ)
    (s₀ s₁ : ℝ) (h00 : star g₀ ⬝ᵥ g₀ = s₀) (h11 : star g₁ ⬝ᵥ g₁ = s₁) (h01 : star g₀ ⬝ᵥ g₁ = 0)
    (hT0 : z *ᵥ star g₀ = (s₀ : ℂ) • g₀) (hT1 : z *ᵥ star g₁ = (s₁ : ℂ) • g₁) :
    s₀ ^ 2 + s₁ ^ 2 ≤ fn z / 2 := by
  have h10 : star g₁ ⬝ᵥ g₀ = 0 := by rw [star_dotProduct, h01, star_zero]
  have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  set h := g₀ + Complex.I • g₁ with hh
  set k := g₀ - Complex.I • g₁ with hk
  have hsh : star h = star g₀ + (-Complex.I) • star g₁ := by rw [hh, star_add, star_smul, hI]
  have hsk : star k = star g₀ - (-Complex.I) • star g₁ := by rw [hk, star_sub, star_smul, hI]
  have ihh : star h ⬝ᵥ h = (s₀ : ℂ) + s₁ := by
    rw [hsh, hh]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h00, h11, h01, h10]
    linear_combination (-(s₁ : ℂ)) * Complex.I_sq
  have ikk : star k ⬝ᵥ k = (s₀ : ℂ) + s₁ := by
    rw [hsk, hk]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h00, h11, h01, h10]
    linear_combination (-(s₁ : ℂ)) * Complex.I_sq
  have ihk : star h ⬝ᵥ k = (s₀ : ℂ) - s₁ := by
    rw [hsh, hk]
    simp only [add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h00, h11, h01, h10]
    linear_combination ((s₁ : ℂ)) * Complex.I_sq
  have ikh : star k ⬝ᵥ h = (s₀ : ℂ) - s₁ := by
    rw [hsk, hh]
    simp only [sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h00, h11, h01, h10]
    linear_combination ((s₁ : ℂ)) * Complex.I_sq
  have hTh : z *ᵥ star h = (s₀ : ℂ) • g₀ + (-Complex.I) • ((s₁ : ℂ) • g₁) := by
    rw [hsh, mulVec_add, mulVec_smul, hT0, hT1]
  have hTk : z *ᵥ star k = (s₀ : ℂ) • g₀ - (-Complex.I) • ((s₁ : ℂ) • g₁) := by
    rw [hsk, mulVec_sub, mulVec_smul, hT0, hT1]
  set ζ := vecMulVec h k + vecMulVec k h with hζ
  have hζz : hs ζ z = 2 * ((s₀ : ℂ) ^ 2 + s₁ ^ 2) := by
    rw [hζ, hs_add_left, hs_vmv_left, hs_vmv_left, hTk, hTh, hsh, hsk]
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h00, h11, h01, h10]
    linear_combination (-2 * (s₁ : ℂ) ^ 2) * Complex.I_sq
  have hζζ : (fn ζ : ℂ) = 4 * ((s₀ : ℂ) ^ 2 + s₁ ^ 2) := by
    rw [← hs_self, hζ, hs_add_left, hs_add_right, hs_add_right, hs_vmv, hs_vmv, hs_vmv, hs_vmv,
      ihh, ikk, ihk, ikh]
    ring
  have hζT : ζᵀ = ζ := by
    rw [hζ, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]
  have hFB : FB ζ = FA ζ := by
    conv_lhs => rw [← hζT]
    exact FB_transpose ζ
  have hpos : 0 ≤ (hs ζ (FA ζ)).re := re_hs_FA_sym_nonneg h k
  have hPζ : fn (Pmm ζ) ≤ fn ζ / 2 := by
    have e : (fn (Pmm ζ) : ℂ) = (1 / 2 : ℂ) * (hs ζ ζ - hs ζ (FA ζ)) := by
      rw [fn_Pmm, Pmm, hs_smul_right, hs_add_right, hs_sub_right, hs_sub_right, hFB, hζT]
      ring
    have e2 := congrArg Complex.re e
    rw [hs_self] at e2
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_im,
      Complex.sub_im] at e2
    norm_num at e2
    linarith
  have hCS : (hs ζ z).re ^ 2 ≤ fn (Pmm ζ) * fn z := by
    rw [← hz, hs_Pmm, hz]
    exact re_hs_sq_le _ _
  have hre : (hs ζ z).re = 2 * (s₀ ^ 2 + s₁ ^ 2) := by
    rw [hζz]; simp; norm_cast
  have hfζ : fn ζ = 4 * (s₀ ^ 2 + s₁ ^ 2) := by exact_mod_cast hζζ
  rw [hre] at hCS
  have hfz : 0 ≤ fn z := fn_nonneg z
  have hS : 0 ≤ s₀ ^ 2 + s₁ ^ 2 := by positivity
  have key : (2 * (s₀ ^ 2 + s₁ ^ 2)) ^ 2 ≤ 2 * (s₀ ^ 2 + s₁ ^ 2) * fn z := by
    nlinarith [mul_le_mul_of_nonneg_right hPζ hfz]
  rcases hS.lt_or_eq with hpos' | hzero
  · nlinarith
  · rw [← hzero]; linarith

end Takagi


section Vec

variable {ι : Type*} [Fintype ι]

theorem star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

theorem normSq_star (c : ℂ) : Complex.normSq (star c) = Complex.normSq c := Complex.normSq_conj c

theorem dot_self_eq (y : ι → ℂ) : star y ⬝ᵥ y = ((∑ i, Complex.normSq (y i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

theorem sum_normSq_pos (y : ι → ℂ) (hy : y ≠ 0) : 0 < ∑ i, Complex.normSq (y i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

theorem ne_zero_of_dot_one (y : ι → ℂ) (h : star y ⬝ᵥ y = 1) : y ≠ 0 := by
  rintro rfl
  simp at h

theorem T_smul (z : Matrix ι ι ℂ) (c : ℂ) (v : ι → ℂ) :
    z *ᵥ star (c • v) = star c • (z *ᵥ star v) := by
  rw [star_smul, mulVec_smul]

theorem T_add (z : Matrix ι ι ℂ) (v w : ι → ℂ) :
    z *ᵥ star (v + w) = z *ᵥ star v + z *ᵥ star w := by
  rw [star_add, mulVec_add]

theorem T_T (z : Matrix ι ι ℂ) (hzT : zᵀ = z) (v : ι → ℂ) :
    z *ᵥ star (z *ᵥ star v) = (z * zᴴ) *ᵥ v := by
  have hsym : ∀ i j, z j i = z i j := fun i j => congrFun (congrFun hzT i) j
  have h1 : star (z *ᵥ star v) = zᴴ *ᵥ v := by
    ext i
    simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', star_star,
      conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym]
  rw [h1, mulVec_mulVec]

theorem T_symm (z : Matrix ι ι ℂ) (hzT : zᵀ = z) (u v : ι → ℂ) :
    star u ⬝ᵥ (z *ᵥ star v) = star v ⬝ᵥ (z *ᵥ star u) := by
  have hsym : ∀ i j, z j i = z i j := fun i j => congrFun (congrFun hzT i) j
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym]
  ring

theorem tfix (z : Matrix ι ι ℂ) (hzT : zᵀ = z) (lam : ℝ) (hlam : 0 ≤ lam) (v : ι → ℂ)
    (hv : v ≠ 0) (hMv : (z * zᴴ) *ᵥ v = (lam : ℂ) • v) :
    ∃ g : ι → ℂ, star g ⬝ᵥ g = (Real.sqrt lam : ℂ) ∧ z *ᵥ star g = (Real.sqrt lam : ℂ) • g ∧
      ∀ w : ι → ℂ, star w ⬝ᵥ v = 0 → star w ⬝ᵥ (z *ᵥ star v) = 0 → star w ⬝ᵥ g = 0 := by
  rcases hlam.lt_or_eq with hpos | hzero
  swap
  · refine ⟨0, ?_, ?_, ?_⟩ <;> simp [← hzero]
  set σ := Real.sqrt lam with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hpos
  have hσσ : σ * σ = lam := Real.mul_self_sqrt hpos.le
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσpos.ne'
  have hTv : z *ᵥ star (z *ᵥ star v) = (lam : ℂ) • v := by rw [T_T z hzT, hMv]
  obtain ⟨y, hy0, hTy, hyw⟩ : ∃ y : ι → ℂ, y ≠ 0 ∧ z *ᵥ star y = (σ : ℂ) • y ∧
      ∀ w : ι → ℂ, star w ⬝ᵥ v = 0 → star w ⬝ᵥ (z *ᵥ star v) = 0 → star w ⬝ᵥ y = 0 := by
    by_cases hw1 : v + ((σ : ℂ)⁻¹) • (z *ᵥ star v) = 0
    · have hTv' : z *ᵥ star v = -((σ : ℂ) • v) := by
        have e1 : ((σ : ℂ)⁻¹) • (z *ᵥ star v) = -v := eq_neg_of_add_eq_zero_right hw1
        have e2 := congrArg (fun x => (σ : ℂ) • x) e1
        simp only [smul_smul, mul_inv_cancel₀ hσc, one_smul, smul_neg] at e2
        exact e2
      refine ⟨Complex.I • v, ?_, ?_, ?_⟩
      · intro h
        apply hv
        have := congrArg (fun x => (-Complex.I) • x) h
        simpa [smul_smul] using this
      · rw [T_smul, hTv', Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg,
          smul_smul, smul_smul, mul_comm]
      · intro w h1 _
        rw [dotProduct_smul, h1, smul_zero]
    · refine ⟨_, hw1, ?_, ?_⟩
      · rw [T_add, T_smul, hTv, star_inv₀, star_ofReal_eq, smul_add, smul_smul, smul_smul]
        have e : (σ : ℂ)⁻¹ * (lam : ℂ) = (σ : ℂ) := by
          rw [← hσσ]; push_cast; field_simp
        rw [e, mul_inv_cancel₀ hσc, one_smul, add_comm]
      · intro w h1 h2
        rw [dotProduct_add, dotProduct_smul, h1, h2, smul_zero, add_zero]
  set N := ∑ i, Complex.normSq (y i) with hN
  have hNpos : 0 < N := sum_normSq_pos y hy0
  set c := Real.sqrt (σ / N) with hc
  have hcc : c * c = σ / N := Real.mul_self_sqrt (div_nonneg hσpos.le hNpos.le)
  refine ⟨(c : ℂ) • y, ?_, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, dot_self_eq, star_ofReal_eq, smul_smul,
      smul_eq_mul, ← hN]
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have : ((c : ℂ) * c) * (N : ℂ) = σ := by
      rw [← Complex.ofReal_mul, hcc]; push_cast; exact div_mul_cancel₀ _ hNc
    exact this
  · rw [T_smul, hTy, star_ofReal_eq, smul_smul, smul_smul, mul_comm]
  · intro w h1 h2
    rw [dotProduct_smul, hyw w h1 h2, smul_zero]

theorem second_vec (M : Matrix ι ι ℂ) (hM : Mᴴ = M) (g₀ v₀ v₁ : ι → ℂ) (l₀ l₁ : ℝ) (s : ℂ)
    (hs : s ≠ 0) (hg : star g₀ ⬝ᵥ g₀ = s) (hMg : M *ᵥ g₀ = (l₀ : ℂ) • g₀)
    (hv0 : M *ᵥ v₀ = (l₀ : ℂ) • v₀) (hv1 : M *ᵥ v₁ = (l₁ : ℂ) • v₁)
    (h00 : star v₀ ⬝ᵥ v₀ = 1) (h11 : star v₁ ⬝ᵥ v₁ = 1) (h01 : star v₀ ⬝ᵥ v₁ = 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = (l₁ : ℂ) • v ∧ star g₀ ⬝ᵥ v = 0 := by
  have herm : ∀ x y : ι → ℂ, star x ⬝ᵥ (M *ᵥ y) = star (M *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [star_mulVec, hM, dotProduct_mulVec]
  set c := star g₀ ⬝ᵥ v₁ with hcdef
  have hc : ((l₀ : ℂ) - l₁) * c = 0 := by
    have e := herm g₀ v₁
    rw [hv1, hMg, dotProduct_smul, star_smul, star_ofReal_eq, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← hcdef] at e
    linear_combination -e
  by_cases hv' : v₁ - (c / s) • g₀ = 0
  · have hv1eq : v₁ = (c / s) • g₀ := sub_eq_zero.mp hv'
    have hc0 : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_div, zero_smul] at hv1eq
      exact ne_zero_of_dot_one v₁ h11 hv1eq
    have hl : (l₀ : ℂ) = l₁ := by
      have := (mul_eq_zero.mp hc).resolve_right hc0
      exact sub_eq_zero.mp this
    refine ⟨v₀, ne_zero_of_dot_one v₀ h00, ?_, ?_⟩
    · rw [hv0, hl]
    · have e : star v₀ ⬝ᵥ v₁ = (c / s) * (star v₀ ⬝ᵥ g₀) := by
        rw [hv1eq, dotProduct_smul, smul_eq_mul]
      rw [h01] at e
      have hcs : c / s ≠ 0 := div_ne_zero hc0 hs
      have e2 : star v₀ ⬝ᵥ g₀ = 0 := by
        rcases mul_eq_zero.mp e.symm with h | h
        · exact absurd h hcs
        · exact h
      rw [star_dotProduct, e2, star_zero]
  · refine ⟨v₁ - (c / s) • g₀, hv', ?_, ?_⟩
    · rw [mulVec_sub, mulVec_smul, hv1, hMg, smul_sub, smul_smul, smul_smul]
      congr 2
      have : (c / s) * (l₀ : ℂ) = c * l₀ / s := by ring
      rw [this, show (l₁ : ℂ) * (c / s) = c * l₁ / s by ring]
      congr 1
      linear_combination hc
    · rw [dotProduct_sub, dotProduct_smul, hg, ← hcdef, smul_eq_mul]
      field_simp
      ring

theorem bessel2 (e₁ e₂ x : ι → ℂ) (h11 : star e₁ ⬝ᵥ e₁ = 1) (h22 : star e₂ ⬝ᵥ e₂ = 1)
    (h12 : star e₁ ⬝ᵥ e₂ = 0) :
    Complex.normSq (star e₁ ⬝ᵥ x) + Complex.normSq (star e₂ ⬝ᵥ x) ≤ (star x ⬝ᵥ x).re := by
  have h21 : star e₂ ⬝ᵥ e₁ = 0 := by rw [star_dotProduct, h12, star_zero]
  set c₁ := star e₁ ⬝ᵥ x with hc₁
  set c₂ := star e₂ ⬝ᵥ x with hc₂
  have hx1 : star x ⬝ᵥ e₁ = star c₁ := by rw [star_dotProduct]
  have hx2 : star x ⬝ᵥ e₂ = star c₂ := by rw [star_dotProduct]
  set r := x - c₁ • e₁ - c₂ • e₂ with hr
  have hrr : star r ⬝ᵥ r = star x ⬝ᵥ x - star c₁ * c₁ - star c₂ * c₂ := by
    rw [hr]
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h11, h22, h12, h21, hx1, hx2, ← hc₁, ← hc₂]
    ring
  have hnn : 0 ≤ (star r ⬝ᵥ r).re := by
    rw [dot_self_eq]
    simp only [Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [hrr] at hnn
  have e1 : (star c₁ * c₁).re = Complex.normSq c₁ := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have e2 : (star c₂ * c₂).re = Complex.normSq c₂ := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  simp only [Complex.sub_re] at hnn
  linarith

theorem lp_bound (lam w : ι → ℝ) (i₀ i₁ : ι) [DecidableEq ι] (hne : i₁ ≠ i₀)
    (h0 : ∀ i, lam i ≤ lam i₀) (h1 : ∀ i, i ≠ i₀ → lam i ≤ lam i₁)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hsum : ∑ i, w i = 2) :
    ∑ i, lam i * w i ≤ lam i₀ + lam i₁ := by
  have hpt : ∀ i, lam i * w i ≤ lam i₁ * w i + (if i = i₀ then (lam i₀ - lam i₁) * w i else 0) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp only [if_true]; exact le_of_eq (by ring)
    · rw [if_neg hi, add_zero]
      exact mul_le_mul_of_nonneg_right (h1 i hi) (hw0 i)
  calc ∑ i, lam i * w i
      ≤ ∑ i, (lam i₁ * w i + (if i = i₀ then (lam i₀ - lam i₁) * w i else 0)) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = lam i₁ * 2 + (lam i₀ - lam i₁) * w i₀ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_ite_eq']
        simp
    _ ≤ lam i₀ + lam i₁ := by
        have := h0 i₁
        nlinarith [hw1 i₀]

end Vec


section KyFan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eig_facts (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    (∀ i j, star (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis j).ofLp =
      if i = j then 1 else 0) ∧
    (∀ f g : ι → ℂ, ∑ k, (star f ⬝ᵥ (hM.eigenvectorBasis k).ofLp) *
      (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ g) = star f ⬝ᵥ g) ∧
    (∀ k, M *ᵥ (hM.eigenvectorBasis k).ofLp =
      (hM.eigenvalues k : ℂ) • (hM.eigenvectorBasis k).ofLp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have h := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  · intro f g
    have h := hM.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 f) (WithLp.toLp 2 g)
    simp only [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [dotProduct_comm (star f) g, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_comm (star f), dotProduct_comm (star _) g]
  · intro k
    rw [hM.mulVec_eigenvectorBasis k]
    ext i
    simp [Complex.real_smul]

theorem kyfan (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (e₁ e₂ : ι → ℂ)
    (h11 : star e₁ ⬝ᵥ e₁ = 1) (h22 : star e₂ ⬝ᵥ e₂ = 1) (h12 : star e₁ ⬝ᵥ e₂ = 0)
    (i₀ i₁ : ι) (hne : i₁ ≠ i₀) (h0 : ∀ i, hM.eigenvalues i ≤ hM.eigenvalues i₀)
    (h1 : ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ hM.eigenvalues i₁) :
    (star e₁ ⬝ᵥ (M *ᵥ e₁)).re + (star e₂ ⬝ᵥ (M *ᵥ e₂)).re ≤
      hM.eigenvalues i₀ + hM.eigenvalues i₁ := by
  obtain ⟨horth, hcomp, hev⟩ := eig_facts M hM
  have hherm : ∀ k (f : ι → ℂ), star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (M *ᵥ f) =
      (hM.eigenvalues k : ℂ) * (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ f) := by
    intro k f
    have e : star (hM.eigenvectorBasis k).ofLp ᵥ* M = star (M *ᵥ (hM.eigenvectorBasis k).ofLp) := by
      rw [star_mulVec, hM.eq]
    rw [dotProduct_mulVec, e, hev k, star_smul, star_ofReal_eq, smul_dotProduct, smul_eq_mul]
  have hquad : ∀ f : ι → ℂ, (star f ⬝ᵥ (M *ᵥ f)).re =
      ∑ k, hM.eigenvalues k * Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ f) := by
    intro f
    have e : star f ⬝ᵥ (M *ᵥ f) =
        ∑ k, ((hM.eigenvalues k * Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ f) : ℝ) : ℂ) := by
      rw [← hcomp f (M *ᵥ f)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hherm, star_dotProduct f, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
        Complex.star_def]
      ring
    rw [e, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hsum : ∀ f : ι → ℂ, ∑ k, Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ f) =
      (star f ⬝ᵥ f).re := by
    intro f
    have e : star f ⬝ᵥ f = ∑ k, ((Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ f) : ℝ) : ℂ) := by
      rw [← hcomp f f]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_dotProduct f, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    rw [e, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hbess : ∀ k, Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ e₁) +
      Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ e₂) ≤ 1 := by
    intro k
    have hb := bessel2 e₁ e₂ (hM.eigenvectorBasis k).ofLp h11 h22 h12
    rw [horth k k, if_pos rfl, Complex.one_re] at hb
    rw [star_dotProduct, normSq_star, star_dotProduct (hM.eigenvectorBasis k).ofLp e₂,
      normSq_star]
    exact hb
  rw [hquad, hquad, ← Finset.sum_add_distrib]
  have hrw : ∀ k, hM.eigenvalues k * Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ e₁) +
      hM.eigenvalues k * Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ e₂) =
      hM.eigenvalues k * (Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ e₁) +
      Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ e₂)) := fun k => by ring
  simp only [hrw]
  refine lp_bound _ _ i₀ i₁ hne h0 h1 (fun k => add_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _)) hbess ?_
  rw [Finset.sum_add_distrib, hsum, hsum, h11, h22]
  norm_num

omit [DecidableEq ι] in
theorem fn_Qz (z : Matrix ι ι ℂ) (e₁ e₂ : ι → ℂ) (h11 : star e₁ ⬝ᵥ e₁ = 1)
    (h22 : star e₂ ⬝ᵥ e₂ = 1) (h12 : star e₁ ⬝ᵥ e₂ = 0) :
    fn ((vecMulVec e₁ (star e₁) + vecMulVec e₂ (star e₂)) * z) =
      (star e₁ ⬝ᵥ ((z * zᴴ) *ᵥ e₁)).re + (star e₂ ⬝ᵥ ((z * zᴴ) *ᵥ e₂)).re := by
  have h21 : star e₂ ⬝ᵥ e₁ = 0 := by rw [star_dotProduct, h12, star_zero]
  have key : ∀ e : ι → ℂ, star (star e ᵥ* z) ⬝ᵥ (star e ᵥ* z) = star e ⬝ᵥ ((z * zᴴ) *ᵥ e) := by
    intro e
    rw [star_vecMul, star_star, ← mulVec_mulVec, dotProduct_mulVec, dotProduct_comm]
  have e1 : (fn ((vecMulVec e₁ (star e₁) + vecMulVec e₂ (star e₂)) * z) : ℂ) =
      star e₁ ⬝ᵥ ((z * zᴴ) *ᵥ e₁) + star e₂ ⬝ᵥ ((z * zᴴ) *ᵥ e₂) := by
    rw [← hs_self, Matrix.add_mul, vecMulVec_mul, vecMulVec_mul, hs_add_left, hs_add_right,
      hs_add_right, hs_vmv, hs_vmv, hs_vmv, hs_vmv, h11, h22, h12, h21, key, key]
    ring
  have e2 := congrArg Complex.re e1
  simpa using e2

end KyFan

section L3

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem L3 [Nontrivial (α × β)] (e₁ e₂ : α × β → ℂ) (h11 : star e₁ ⬝ᵥ e₁ = 1)
    (h22 : star e₂ ⬝ᵥ e₂ = 1) (h12 : star e₁ ⬝ᵥ e₂ = 0)
    (z : Matrix (α × β) (α × β) ℂ) (hz : Pmm z = z) :
    fn ((vecMulVec e₁ (star e₁) + vecMulVec e₂ (star e₂)) * z) ≤ fn z / 2 := by
  have hzT : zᵀ = z := by rw [← hz, Pmm_transpose]
  have hM : (z * zᴴ).IsHermitian := isHermitian_mul_conjTranspose_self z
  have hpsd : (z * zᴴ).PosSemidef := posSemidef_self_mul_conjTranspose z
  have hnn : ∀ i, 0 ≤ hM.eigenvalues i := fun i => hpsd.eigenvalues_nonneg i
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues Finset.univ_nonempty
  obtain ⟨j, hj⟩ := exists_ne i₀
  obtain ⟨i₁, hi₁mem, hi₁⟩ := Finset.exists_max_image (Finset.univ.erase i₀) hM.eigenvalues
    ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
  have hne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁mem).1
  have h0 : ∀ i, hM.eigenvalues i ≤ hM.eigenvalues i₀ := fun i => hi₀ i (Finset.mem_univ _)
  have h1 : ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ hM.eigenvalues i₁ := fun i hi =>
    hi₁ i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  rw [fn_Qz z e₁ e₂ h11 h22 h12]
  have hKF := kyfan (z * zᴴ) hM e₁ e₂ h11 h22 h12 i₀ i₁ hne h0 h1
  suffices hS : hM.eigenvalues i₀ + hM.eigenvalues i₁ ≤ fn z / 2 by linarith
  rcases (hnn i₀).lt_or_eq with hl₀ | hl₀
  swap
  · have hz1 : hM.eigenvalues i₁ = 0 := le_antisymm (by rw [hl₀]; exact h0 i₁) (hnn i₁)
    rw [← hl₀, hz1]
    linarith [fn_nonneg z]
  obtain ⟨horth, -, hev⟩ := eig_facts (z * zᴴ) hM
  have h00 : star (hM.eigenvectorBasis i₀).ofLp ⬝ᵥ (hM.eigenvectorBasis i₀).ofLp = 1 := by
    rw [horth, if_pos rfl]
  have h11' : star (hM.eigenvectorBasis i₁).ofLp ⬝ᵥ (hM.eigenvectorBasis i₁).ofLp = 1 := by
    rw [horth, if_pos rfl]
  have h01 : star (hM.eigenvectorBasis i₀).ofLp ⬝ᵥ (hM.eigenvectorBasis i₁).ofLp = 0 := by
    rw [horth, if_neg hne.symm]
  obtain ⟨g₀, hg₀n, hg₀T, -⟩ := tfix z hzT (hM.eigenvalues i₀) (hnn i₀)
    (hM.eigenvectorBasis i₀).ofLp (ne_zero_of_dot_one _ h00) (hev i₀)
  have hσ₀ : 0 < Real.sqrt (hM.eigenvalues i₀) := Real.sqrt_pos.mpr hl₀
  have hMg₀ : (z * zᴴ) *ᵥ g₀ = (hM.eigenvalues i₀ : ℂ) • g₀ := by
    rw [← T_T z hzT, hg₀T, T_smul, hg₀T, star_ofReal_eq, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hnn i₀)]
  obtain ⟨v, hv0, hMv, hg₀v⟩ := second_vec (z * zᴴ) hM.eq g₀ (hM.eigenvectorBasis i₀).ofLp
    (hM.eigenvectorBasis i₁).ofLp (hM.eigenvalues i₀) (hM.eigenvalues i₁)
    (Real.sqrt (hM.eigenvalues i₀) : ℂ) (by exact_mod_cast hσ₀.ne') hg₀n hMg₀ (hev i₀) (hev i₁)
    h00 h11' h01
  obtain ⟨g₁, hg₁n, hg₁T, hg₁w⟩ := tfix z hzT (hM.eigenvalues i₁) (hnn i₁) v hv0 hMv
  have hg01 : star g₀ ⬝ᵥ g₁ = 0 := by
    apply hg₁w g₀ hg₀v
    rw [T_symm z hzT, hg₀T, dotProduct_smul, star_dotProduct, hg₀v, star_zero, smul_zero]
  have hT := takagi_bound z hz g₀ g₁ (Real.sqrt (hM.eigenvalues i₀))
    (Real.sqrt (hM.eigenvalues i₁)) hg₀n hg₁n hg01 hg₀T hg₁T
  rw [Real.sq_sqrt (hnn i₀), Real.sq_sqrt (hnn i₁)] at hT
  exact hT

end L3


section Thm5

variable {α β : Type*} [Fintype α] [Fintype β]

/-- One summand of the partial trace over `β`, as an `α × α` matrix. -/
def Mm (e x : α × β → ℂ) : Matrix α α ℂ :=
  Matrix.of fun a' a => ∑ b, e (a', b) * star (x (a, b))

/-- One summand of the partial trace over `α`, as a `β × β` matrix. -/
def Nm (e x : α × β → ℂ) : Matrix β β ℂ :=
  Matrix.of fun b b' => ∑ a, star (x (a, b)) * e (a, b')

theorem hs_Mm (e x e' x' : α × β → ℂ) :
    hs (Mm e x) (Mm e' x') = hs (vecMulVec e x') (FB (vecMulVec e' x)) := by
  simp only [hs, Mm, of_apply, FB_apply, vecMulVec_apply, Fintype.sum_prod_type, star_sum,
    star_mul', star_star, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun b₂ _ => ?_
  ring

theorem hs_Nm (e x e' x' : α × β → ℂ) :
    hs (Nm e x) (Nm e' x') = hs (vecMulVec e x') (FA (vecMulVec e' x)) := by
  simp only [hs, Nm, of_apply, FA_apply, vecMulVec_apply, Fintype.sum_prod_type, star_sum,
    star_mul', star_star, Finset.sum_mul_sum]
  symm
  calc ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂, star (e (a₁, b₁)) * star (x' (a₂, b₂)) * (e' (a₂, b₁) * x (a₁, b₂))
      = ∑ a₁, ∑ b₁, ∑ b₂, ∑ a₂, star (e (a₁, b₁)) * star (x' (a₂, b₂)) * (e' (a₂, b₁) * x (a₁, b₂)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a₁, ∑ b₂, ∑ b₁, ∑ a₂, star (e (a₁, b₁)) * star (x' (a₂, b₂)) * (e' (a₂, b₁) * x (a₁, b₂)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₂, ∑ a₁, ∑ b₁, ∑ a₂, star (e (a₁, b₁)) * star (x' (a₂, b₂)) * (e' (a₂, b₁) * x (a₁, b₂)) :=
        Finset.sum_comm
    _ = ∑ b₂, ∑ b₁, ∑ a₁, ∑ a₂, star (e (a₁, b₁)) * star (x' (a₂, b₂)) * (e' (a₂, b₁) * x (a₁, b₂)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        ring

theorem trace_Mm (e x : α × β → ℂ) : ∑ a, Mm e x a a = star x ⬝ᵥ e := by
  simp only [Mm, of_apply, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem trace_Nm (e x : α × β → ℂ) : ∑ b, Nm e x b b = star x ⬝ᵥ e := by
  simp only [Nm, of_apply, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

end Thm5


section Thm5b

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem fn_Ppp (X : Matrix (α × β) (α × β) ℂ) : (fn (Ppp X) : ℂ) = hs X (Ppp X) := by
  rw [← hs_self, ← hs_Ppp, Ppp_Ppp]

theorem vmv_mulVec {ι : Type*} [Fintype ι] (a b v : ι → ℂ) :
    vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem star_star_dot {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    star (star v ⬝ᵥ w) = star w ⬝ᵥ v := (star_dotProduct w v).symm

theorem hs_proj {ι : Type*} [Fintype ι] (Q X : Matrix ι ι ℂ) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) :
    hs (Q * X * Qᵀ) (Q * X * Qᵀ) = hs X (Q * X * Qᵀ) := by
  have hQTh : Qᵀᴴ = Qᵀ := by
    rw [transpose_conjTranspose, ← conjTranspose_transpose, hQh]
  have hQTQT : Qᵀ * Qᵀ = Qᵀ := by rw [← transpose_mul, hQQ]
  calc hs (Q * X * Qᵀ) (Q * X * Qᵀ) = hs (Q * X * Qᵀ * Qᵀ) (Q * X) := by
        rw [hs_mul_right (Q * X * Qᵀ) (Q * X) Qᵀ, hQTh]
    _ = hs (Q * X * Qᵀ) (Q * X) := by rw [Matrix.mul_assoc (Q * X) Qᵀ Qᵀ, hQTQT]
    _ = hs (Q * (Q * X * Qᵀ)) X := by rw [hs_mul_left (Q * X * Qᵀ) Q X, hQh]
    _ = hs (Q * X * Qᵀ) X := by
        rw [← Matrix.mul_assoc Q (Q * X) Qᵀ, ← Matrix.mul_assoc Q Q X, hQQ]
    _ = hs X (Q * X * Qᵀ) := by
        rw [hs_mul_right X (Q * X) Qᵀ, hQTh, hs_mul_left (X * Qᵀ) Q X, hQh,
          ← Matrix.mul_assoc Q X Qᵀ]

theorem thm5 [Nontrivial (α × β)] (e₁ e₂ x₁ x₂ : α × β → ℂ) (h11 : star e₁ ⬝ᵥ e₁ = 1)
    (h22 : star e₂ ⬝ᵥ e₂ = 1) (h12 : star e₁ ⬝ᵥ e₂ = 0) :
    fn (Mm e₁ x₁ + Mm e₂ x₂) + fn (Nm e₁ x₁ + Nm e₂ x₂) ≤
      2 * ((star x₁ ⬝ᵥ x₁).re + (star x₂ ⬝ᵥ x₂).re) +
        Complex.normSq (star x₁ ⬝ᵥ e₁ + star x₂ ⬝ᵥ e₂) / 2 := by
  have h21 : star e₂ ⬝ᵥ e₁ = 0 := by rw [star_dotProduct, h12, star_zero]
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (α × β) (α × β) ℂ,
      Q = vecMulVec e₁ (star e₁) + vecMulVec e₂ (star e₂) := ⟨_, rfl⟩
  have hQv : ∀ v, Q *ᵥ v = (star e₁ ⬝ᵥ v) • e₁ + (star e₂ ⬝ᵥ v) • e₂ := by
    intro v; rw [hQ, add_mulVec, vmv_mulVec, vmv_mulVec]
  have hQe1 : Q *ᵥ e₁ = e₁ := by rw [hQv, h11, h21]; simp
  have hQe2 : Q *ᵥ e₂ = e₂ := by rw [hQv, h12, h22]; simp
  have hQdot : ∀ v u : α × β → ℂ, star v ⬝ᵥ (Q *ᵥ u) =
      (star v ⬝ᵥ e₁) * (star e₁ ⬝ᵥ u) + (star v ⬝ᵥ e₂) * (star e₂ ⬝ᵥ u) := by
    intro v u
    rw [hQv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hQh : Qᴴ = Q := by
    rw [hQ, conjTranspose_add, conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star,
      star_star]
  have hQQ : Q * Q = Q := by
    nth_rewrite 2 [hQ]
    rw [Matrix.mul_add, mul_vecMulVec, mul_vecMulVec, hQe1, hQe2, hQ]
  have hQvmvQ : ∀ a b : α × β → ℂ, Q * vecMulVec a b * Qᵀ = vecMulVec (Q *ᵥ a) (Q *ᵥ b) := by
    intro a b
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  have hQw : (1 - Q) * (vecMulVec e₁ x₂ - vecMulVec e₂ x₁) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, mul_vecMulVec, mul_vecMulVec, hQe1, hQe2,
      sub_self]
  have hL3 : ∀ z : Matrix (α × β) (α × β) ℂ, Pmm z = z → fn (Q * z) ≤ fn z / 2 := by
    intro z hz
    rw [hQ]
    exact L3 e₁ e₂ h11 h22 h12 z hz
  have hL4 := lemma4 Q (vecMulVec e₁ x₂ - vecMulVec e₂ x₁) hQh hQQ hL3 hQw
  obtain ⟨w, hw⟩ : ∃ w : Matrix (α × β) (α × β) ℂ, w = vecMulVec e₁ x₂ - vecMulVec e₂ x₁ :=
    ⟨_, rfl⟩
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : Matrix (α × β) (α × β) ℂ, ξ₀ = (1 / 2 : ℂ) • (w + wᵀ) := ⟨_, rfl⟩
  rw [← hw, ← hξ₀] at hL4
  have hYexp : Q * ξ₀ * Qᵀ = (1 / 2 : ℂ) • (vecMulVec e₁ (Q *ᵥ x₂) - vecMulVec e₂ (Q *ᵥ x₁) +
      (vecMulVec (Q *ᵥ x₂) e₁ - vecMulVec (Q *ᵥ x₁) e₂)) := by
    rw [hξ₀, hw, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.sub_mul, hQvmvQ, hQvmvQ, hQvmvQ, hQvmvQ, hQe1, hQe2]
  have hYY : hs (Q * ξ₀ * Qᵀ) (Q * ξ₀ * Qᵀ) = hs ξ₀ (Q * ξ₀ * Qᵀ) := hs_proj Q ξ₀ hQh hQQ
  have hid : (star x₁ ⬝ᵥ x₁ + star x₂ ⬝ᵥ x₂)
      - (1 / 2 : ℂ) * hs (Mm e₁ x₁ + Mm e₂ x₂) (Mm e₁ x₁ + Mm e₂ x₂)
      - (1 / 2 : ℂ) * hs (Nm e₁ x₁ + Nm e₂ x₂) (Nm e₁ x₁ + Nm e₂ x₂)
      + (1 / 4 : ℂ) * (star (star x₁ ⬝ᵥ e₁ + star x₂ ⬝ᵥ e₂) * (star x₁ ⬝ᵥ e₁ + star x₂ ⬝ᵥ e₂))
      = 2 * hs (vecMulVec e₁ x₁) (Pmm (vecMulVec e₁ x₁))
      + 2 * hs (vecMulVec e₂ x₂) (Pmm (vecMulVec e₂ x₂))
      + hs (vecMulVec e₁ x₂ + vecMulVec e₂ x₁) (Pmm (vecMulVec e₁ x₂ + vecMulVec e₂ x₁))
      + hs w (Ppp w) - (1 / 2 : ℂ) * hs (Q * ξ₀ * Qᵀ) (Q * ξ₀ * Qᵀ) := by
    rw [hYY, hYexp, hξ₀, hw]
    simp only [hs_add_left, hs_add_right, hs_sub_left, hs_sub_right, hs_smul_left, hs_smul_right,
      hs_Mm, hs_Nm, Pmm, Ppp, FA_add, FA_sub, FB_add, FB_sub, transpose_add, transpose_sub,
      transpose_vecMulVec, hs_vmv, hQdot, h11, h22, h12, h21, star_add, star_star_dot, star_half]
    ring
  have hdx : ∀ y : α × β → ℂ, star y ⬝ᵥ y = ((star y ⬝ᵥ y).re : ℂ) := by
    intro y; rw [dot_self_eq, Complex.ofReal_re]
  have hsm : ∀ c : ℂ, star c * c = (Complex.normSq c : ℂ) :=
    fun c => (Complex.normSq_eq_conj_mul_self).symm
  rw [hsm, hdx x₁, hdx x₂, hs_self, hs_self, hs_self, ← fn_Pmm, ← fn_Pmm, ← fn_Pmm,
    ← fn_Ppp] at hid
  have hreal : (star x₁ ⬝ᵥ x₁).re + (star x₂ ⬝ᵥ x₂).re - 1 / 2 * fn (Mm e₁ x₁ + Mm e₂ x₂)
      - 1 / 2 * fn (Nm e₁ x₁ + Nm e₂ x₂)
      + 1 / 4 * Complex.normSq (star x₁ ⬝ᵥ e₁ + star x₂ ⬝ᵥ e₂)
      = 2 * fn (Pmm (vecMulVec e₁ x₁)) + 2 * fn (Pmm (vecMulVec e₂ x₂))
      + fn (Pmm (vecMulVec e₁ x₂ + vecMulVec e₂ x₁)) + fn (Ppp w)
      - 1 / 2 * fn (Q * ξ₀ * Qᵀ) := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination hid
  have p1 := fn_nonneg (Pmm (vecMulVec e₁ x₁))
  have p2 := fn_nonneg (Pmm (vecMulVec e₂ x₂))
  have p3 := fn_nonneg (Pmm (vecMulVec e₁ x₂ + vecMulVec e₂ x₁))
  linarith

end Thm5b


section Kron

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem kronA_mulVec (A : Matrix α α ℂ) (e : α × β → ℂ) :
    (A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ e = fun p => ∑ a', A p.1 a' * e (a', p.2) := by
  ext ⟨a, b⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [DecidableEq β] in
theorem kronB_mulVec (B : Matrix β β ℂ) (e : α × β → ℂ) :
    ((1 : Matrix α α ℂ) ⊗ₖ B) *ᵥ e = fun p => ∑ b', B p.2 b' * e (p.1, b') := by
  ext ⟨a, b⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [Ne.symm ha']
  · simp

theorem kron_dot (A : Matrix α α ℂ) (B : Matrix β β ℂ) (e x : α × β → ℂ) :
    star x ⬝ᵥ ((A ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B) *ᵥ e) =
      (∑ a, ∑ a', A a a' * Mm e x a' a) + ∑ b, ∑ b', B b b' * Nm e x b b' := by
  rw [add_mulVec, dotProduct_add, kronA_mulVec, kronB_mulVec]
  congr 1
  · simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Mm, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Nm, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ => ?_
    ring

end Kron

section Final

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem norm_sum_mul_le {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ) :
    ‖∑ i, ∑ j, X i j * Y i j‖ ^ 2 ≤ fn X * fn Y := by
  have h := norm_hs_le (X.map star) Y
  have e1 : hs (X.map star) Y = ∑ i, ∑ j, X i j * Y i j := by
    simp only [hs, map_apply, star_star]
  have e2 : fn (X.map star) = fn X := by
    simp only [fn, map_apply, normSq_star]
  rw [e1, e2] at h
  exact h

theorem hs_one_left (M : Matrix α α ℂ) : hs 1 M = trace M := by
  simp only [hs, one_apply, Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem fn_shift (M : Matrix α α ℂ) (c : ℂ) :
    (fn (M - c • 1) : ℂ) = fn M - c * star (trace M) - star c * trace M +
      star c * c * (Fintype.card α : ℂ) := by
  have e1 : hs M (c • 1) = c * star (trace M) := by
    rw [hs_smul_right, hs_conj 1 M, hs_one_left]
  have e2 : hs (c • 1) M = star c * trace M := by
    rw [hs_smul_left, hs_one_left]
  have e3 : hs (c • (1 : Matrix α α ℂ)) (c • 1) = star c * c * (Fintype.card α : ℂ) := by
    rw [hs_smul_left, hs_smul_right, hs_one_left, Matrix.trace_one]
    ring
  rw [← hs_self, ← hs_self, hs_sub_left, hs_sub_right, hs_sub_right, e1, e2, e3]
  ring

omit [DecidableEq α] in
theorem fn_conjTranspose_trace (A : Matrix α α ℂ) : (Aᴴ * A).trace = (fn A : ℂ) := by
  rw [← hs_eq_trace, hs_self]

theorem sum_shiftT (A M : Matrix α α ℂ) (c : ℂ) :
    ∑ a, ∑ a', A a a' * (M - c • 1)ᵀ a a' = ∑ a, ∑ a', A a a' * M a' a - c * trace A := by
  simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp only [if_true]; ring
  · intro a' _ ha'
    simp [ha']
  · simp

theorem sum_shift (B N : Matrix α α ℂ) (c : ℂ) :
    ∑ b, ∑ b', B b b' * (N - c • 1) b b' = ∑ b, ∑ b', B b b' * N b b' - c * trace B := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [if_true]; ring
  · intro b' _ hb'
    simp [Ne.symm hb']
  · simp

theorem main_proof (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.trace = 0) (hB : B.trace = 0)
    (hAB : (A.conjTranspose * A + B.conjTranspose * B).trace = 1 / 4)
    (u v : Fin 4 × Fin 4 → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (huv : star u ⬝ᵥ v = 0) :
    (star ((A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ) + (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) *ᵥ u) ⬝ᵥ
        ((A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ) + (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) *ᵥ u)).re +
      (star ((A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ) + (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) *ᵥ v) ⬝ᵥ
        ((A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ) + (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) *ᵥ v)).re
      ≤ 1 / 2 := by
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
      K = A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ) + (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = K *ᵥ u := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x, x = K *ᵥ v := ⟨_, rfl⟩
  rw [← hx₁, ← hx₂]
  have hk1 : star x₁ ⬝ᵥ x₁ = (∑ a, ∑ a', A a a' * Mm u x₁ a' a) + ∑ b, ∑ b', B b b' * Nm u x₁ b b' := by
    have h := kron_dot A B u x₁
    rw [← hK, ← hx₁] at h
    exact h
  have hk2 : star x₂ ⬝ᵥ x₂ = (∑ a, ∑ a', A a a' * Mm v x₂ a' a) + ∑ b, ∑ b', B b b' * Nm v x₂ b b' := by
    have h := kron_dot A B v x₂
    rw [← hK, ← hx₂] at h
    exact h
  set t := star x₁ ⬝ᵥ u + star x₂ ⬝ᵥ v with ht
  set M := Mm u x₁ + Mm v x₂ with hM
  set N := Nm u x₁ + Nm v x₂ with hN
  have htrM : trace M = t := by
    rw [hM, trace_add]
    simp only [Matrix.trace, Matrix.diag]
    rw [trace_Mm, trace_Mm]
  have htrN : trace N = t := by
    rw [hN, trace_add]
    simp only [Matrix.trace, Matrix.diag]
    rw [trace_Nm, trace_Nm]
  set M' := M - (t / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) with hM'
  set N' := N - (t / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) with hN'
  have hXA : ∑ a, ∑ a', A a a' * M'ᵀ a a' =
      (∑ a, ∑ a', A a a' * Mm u x₁ a' a) + (∑ a, ∑ a', A a a' * Mm v x₂ a' a) := by
    rw [hM', sum_shiftT, hA, mul_zero, sub_zero, hM]
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hXB : ∑ b, ∑ b', B b b' * N' b b' =
      (∑ b, ∑ b', B b b' * Nm u x₁ b b') + (∑ b, ∑ b', B b b' * Nm v x₂ b b') := by
    rw [hN', sum_shift, hB, mul_zero, sub_zero, hN]
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hSc : star x₁ ⬝ᵥ x₁ + star x₂ ⬝ᵥ x₂ =
      (∑ a, ∑ a', A a a' * M'ᵀ a a') + ∑ b, ∑ b', B b b' * N' b b' := by
    rw [hXA, hXB, hk1, hk2]
    ring
  have hCSA := norm_sum_mul_le A M'ᵀ
  have hCSB := norm_sum_mul_le B N'
  rw [fn_transpose] at hCSA
  have hfAB : fn A + fn B = 1 / 4 := by
    have e : ((fn A + fn B : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
      push_cast
      rw [← fn_conjTranspose_trace, ← fn_conjTranspose_trace, ← trace_add]
      exact hAB
    exact_mod_cast e
  have hst : star (t / 4) = star t / 4 := by
    rw [star_div₀]
    congr 1
    exact star_ofNat 4
  have hns : (Complex.normSq t : ℂ) = star t * t := Complex.normSq_eq_conj_mul_self
  have hfM' : fn M' = fn M - Complex.normSq t / 4 := by
    apply Complex.ofReal_injective
    push_cast
    rw [hM', fn_shift, htrM, hst, Fintype.card_fin, hns]
    push_cast
    ring
  have hfN' : fn N' = fn N - Complex.normSq t / 4 := by
    apply Complex.ofReal_injective
    push_cast
    rw [hN', fn_shift, htrN, hst, Fintype.card_fin, hns]
    push_cast
    ring
  have h5 := thm5 u v x₁ x₂ hu hv huv
  rw [← hM, ← hN, ← ht] at h5
  set S := (star x₁ ⬝ᵥ x₁).re + (star x₂ ⬝ᵥ x₂).re with hS
  have hS0 : 0 ≤ S := by
    have e1 := dot_self_eq x₁
    have e2 := dot_self_eq x₂
    rw [hS, e1, e2, Complex.ofReal_re, Complex.ofReal_re]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  set XA := ∑ a, ∑ a', A a a' * M'ᵀ a a' with hXAdef
  set XB := ∑ b, ∑ b', B b b' * N' b b' with hXBdef
  have hSle : S ≤ ‖XA‖ + ‖XB‖ := by
    have e : S = (XA + XB).re := by rw [hS, ← hSc, Complex.add_re]
    rw [e, Complex.add_re]
    exact add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
  have hmn : fn M' + fn N' ≤ 2 * S := by
    rw [hfM', hfN']
    linarith
  have ha := fn_nonneg A
  have hb := fn_nonneg B
  have hm := fn_nonneg M'
  have hn := fn_nonneg N'
  have hp := norm_nonneg XA
  have hq := norm_nonneg XB
  have h1 : (‖XA‖ * ‖XB‖) ^ 2 ≤ (fn A * fn N') * (fn B * fn M') := by
    have := mul_le_mul hCSA hCSB (sq_nonneg _) (mul_nonneg ha hm)
    nlinarith [this]
  have h2 : 2 * (‖XA‖ * ‖XB‖) ≤ fn A * fn N' + fn B * fn M' := by
    nlinarith [sq_nonneg (fn A * fn N' - fn B * fn M'), mul_nonneg ha hn, mul_nonneg hb hm,
      mul_nonneg hp hq]
  have h3 : (‖XA‖ + ‖XB‖) ^ 2 ≤ (fn A + fn B) * (fn M' + fn N') := by
    nlinarith [hCSA, hCSB, h2]
  have h4 : S ^ 2 ≤ S / 2 := by
    have : S ^ 2 ≤ (‖XA‖ + ‖XB‖) ^ 2 := pow_le_pow_left₀ hS0 hSle 2
    rw [hfAB] at h3
    nlinarith
  nlinarith

end Final

end MO89880

theorem OMA.solution : type_of% @OMA.S_mo_89880.main := by
  intro A B hA hB hAB u v hu hv huv
  exact MO89880.main_proof A B hA hB hAB u v hu hv huv
