import OMAReductions.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of step H3 (Alekseev-Liu-Thom Proposition 3.5, orthogonalization of covering projections).
-/

namespace OMA.Proof_Green100_H3_R1_H1

open Filter Matrix
open scoped Topology ComplexOrder


/- ### Section 1: Polymorphic Hilbert-Schmidt norm, operator bounds, spectral calculus, and SVD -/

noncomputable def ss {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

lemma ss_nonneg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) : 0 ≤ ss A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma ss_zero {α β : Type*} [Fintype α] [Fintype β] : ss (0 : Matrix α β ℂ) = 0 := by
  simp [ss]

lemma ss_neg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) : ss (-A) = ss A := by
  simp [ss]


lemma ss_conjTranspose {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ss Aᴴ = ss A := by
  unfold ss
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]


lemma ss_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ss A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h1 : ∀ a ∈ (Finset.univ : Finset α), (∑ b, ‖A a b‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h
    have h2 : ∀ b ∈ (Finset.univ : Finset β), ‖A i b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (h1 i (Finset.mem_univ _))
    simpa using h2 j (Finset.mem_univ _)
  · rintro rfl
    exact ss_zero

lemma trace_conjTranspose_mul_self_eq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    (Aᴴ * A).trace = ((ss A : ℝ) : ℂ) := by
  simp only [ss, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma re_trace_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ((Aᴴ * A).trace).re = ss A := by
  rw [trace_conjTranspose_mul_self_eq, Complex.ofReal_re]


lemma re_trace_conjTranspose_mul_comm {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ((Aᴴ * B).trace).re = ((Bᴴ * A).trace).re := by
  have h : star (Aᴴ * B).trace = (Bᴴ * A).trace := by
    rw [Matrix.trace, star_sum, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, star_sum, star_mul', Matrix.conjTranspose_apply,
      star_star, mul_comm]
  rw [← Complex.conj_re, ← Complex.star_def, h]

lemma ss_add_eq' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ss (A + B) = ss A + 2 * ((Aᴴ * B).trace).re + ss B := by
  rw [← re_trace_conjTranspose_mul_self, ← re_trace_conjTranspose_mul_self,
    ← re_trace_conjTranspose_mul_self]
  have h : (A + B)ᴴ * (A + B) = Aᴴ * A + Aᴴ * B + Bᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [h, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Complex.add_re, Complex.add_re, Complex.add_re, re_trace_conjTranspose_mul_comm B A]
  ring

lemma ss_sub_eq' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ss (A - B) = ss A - 2 * ((Aᴴ * B).trace).re + ss B := by
  rw [← re_trace_conjTranspose_mul_self, ← re_trace_conjTranspose_mul_self,
    ← re_trace_conjTranspose_mul_self]
  have h : (A - B)ᴴ * (A - B) = Aᴴ * A - Aᴴ * B - Bᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [h, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, Complex.sub_re, re_trace_conjTranspose_mul_comm B A]
  ring

lemma ss_add_le' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ss (A + B) ≤ 2 * ss A + 2 * ss B := by
  have h1 := ss_add_eq' A B
  have h2 := ss_sub_eq' A B
  have h3 := ss_nonneg (A - B)
  linarith

lemma ss_sub_le' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ss (A - B) ≤ 2 * ss A + 2 * ss B := by
  rw [sub_eq_add_neg, ← ss_neg B]
  exact ss_add_le' A (-B)






def OpBound {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v : β → ℂ, ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2




lemma opBound_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : Matrix α β ℂ} {B : Matrix β γ ℂ} {C1 C2 : ℝ}
    (hA : OpBound A C1) (hB : OpBound B C2) : OpBound (A * B) (C1 * C2) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, mul_pow, mul_assoc]
  exact (hA.2 (B.mulVec v)).trans (mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg C1))




lemma vec_norm_sq_eq_dot {α : Type*} [Fintype α] (v : α → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma opBound_conjTranspose {α β : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℂ} {C : ℝ}
    (hM : OpBound M C) : OpBound Mᴴ C := by
  refine ⟨hM.1, fun u => ?_⟩
  let w : β → ℂ := Mᴴ.mulVec u
  have hdot : (star w ⬝ᵥ w) = star u ⬝ᵥ (M.mulVec w) := by
    symm
    rw [Matrix.dotProduct_mulVec]
    have hvm : star u ᵥ* M = star (Mᴴ.mulVec u) := by
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hvm]
  have hcs : ‖star u ⬝ᵥ (M.mulVec w)‖ ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖(M.mulVec w) i‖ ^ 2) := by
    let eu : EuclideanSpace ℂ α := WithLp.toLp 2 u
    let em : EuclideanSpace ℂ α := WithLp.toLp 2 (M.mulVec w)
    have h1 : @inner ℂ _ _ eu em = star u ⬝ᵥ M.mulVec w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, eu, em]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : ‖eu‖ = Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg eu), EuclideanSpace.norm_sq_eq]
    have h3 : ‖em‖ = Real.sqrt (∑ i, ‖(M.mulVec w) i‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg em), EuclideanSpace.norm_sq_eq]
    rw [← h1, ← h2, ← h3]
    exact norm_inner_le_norm eu em
  have hw_nn : 0 ≤ ∑ j, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu_nn : 0 ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm_w : ∑ j, ‖w j‖ ^ 2 = ‖star w ⬝ᵥ w‖ := by
    rw [← vec_norm_sq_eq_dot, Complex.norm_real, Real.norm_of_nonneg hw_nn]
  have hbound : ∑ j, ‖w j‖ ^ 2 ≤ C * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ j, ‖w j‖ ^ 2) := by
    calc ∑ j, ‖w j‖ ^ 2 = ‖star u ⬝ᵥ M.mulVec w‖ := by rw [hnorm_w, hdot]
      _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖(M.mulVec w) i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (C ^ 2 * ∑ j, ‖w j‖ ^ 2) := by
          gcongr; exact hM.2 w
      _ = C * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ j, ‖w j‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hM.1]; ring
  by_cases hw0 : ∑ j, ‖w j‖ ^ 2 = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < Real.sqrt (∑ j, ‖w j‖ ^ 2) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne hw_nn (Ne.symm hw0))
    have hsq : Real.sqrt (∑ j, ‖w j‖ ^ 2) ≤ C * Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
      have hmul : Real.sqrt (∑ j, ‖w j‖ ^ 2) * Real.sqrt (∑ j, ‖w j‖ ^ 2) ≤
          (C * Real.sqrt (∑ i, ‖u i‖ ^ 2)) * Real.sqrt (∑ j, ‖w j‖ ^ 2) := by
        rw [Real.mul_self_sqrt hw_nn]; exact hbound
      exact le_of_mul_le_mul_right hmul hw_pos
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    rw [Real.sq_sqrt hw_nn, mul_pow, Real.sq_sqrt hu_nn] at hpow
    exact hpow

lemma ss_mul_left_le' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {Y : Matrix α β ℂ} {C : ℝ} (hY : OpBound Y C) (A : Matrix β γ ℂ) :
    ss (Y * A) ≤ C ^ 2 * ss A := by
  unfold ss
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖A i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hY.2 (fun i => A i j)

lemma ss_mul_right_le' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℂ) {Y : Matrix β γ ℂ} {C : ℝ} (hY : OpBound Y C) :
    ss (A * Y) ≤ C ^ 2 * ss A := by
  have h := ss_mul_left_le' (opBound_conjTranspose hY) Aᴴ
  rw [← Matrix.conjTranspose_mul, ss_conjTranspose, ss_conjTranspose] at h
  exact h

lemma opBound_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : OpBound U 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  have h : ((∑ i, ‖(U.mulVec v) i‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [vec_norm_sq_eq_dot, vec_norm_sq_eq_dot]
    have hs : star (U.mulVec v) = star v ᵥ* Uᴴ := by
      ext i
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hs, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU, Matrix.vecMul_one]
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hr
  rw [hr]; ring_nf; exact le_rfl

lemma ss_unitary_mul' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (A : Matrix α β ℂ) :
    ss (U * A) = ss A := by
  apply le_antisymm
  · simpa using ss_mul_left_le' (opBound_unitary hU) A
  · calc ss A = ss (star U * (U * A)) := by
          rw [← Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, Matrix.one_mul]
      _ ≤ 1 ^ 2 * ss (U * A) := ss_mul_left_le' (opBound_unitary (Unitary.star_mem hU)) _
      _ = ss (U * A) := by ring

lemma ss_mul_unitary' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {U : Matrix β β ℂ} (hU : U ∈ Matrix.unitaryGroup β ℂ) (A : Matrix α β ℂ) :
    ss (A * U) = ss A := by
  rw [← ss_conjTranspose, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
    ss_unitary_mul' (Unitary.star_mem hU), ss_conjTranspose]



lemma opBound_of_conjTranspose_mul_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {M : Matrix α β ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ((C ^ 2 : ℂ) • (1 : Matrix β β ℂ) - Mᴴ * M).PosSemidef) : OpBound M C := by
  refine ⟨hC, fun v => ?_⟩
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 h).2 v
  have hre : 0 ≤ (star v ⬝ᵥ (((C ^ 2 : ℂ) • (1 : Matrix β β ℂ) - Mᴴ * M).mulVec v)).re :=
    (Complex.le_def.1 h1).1
  have hcalc : star v ⬝ᵥ (((C ^ 2 : ℂ) • (1 : Matrix β β ℂ) - Mᴴ * M).mulVec v) =
      ((C ^ 2 * ∑ j, ‖v j‖ ^ 2 - ∑ i, ‖(M.mulVec v) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
    have hs : star v ⬝ᵥ (Mᴴ.mulVec (M.mulVec v)) = star (M.mulVec v) ⬝ᵥ (M.mulVec v) := by
      rw [Matrix.dotProduct_mulVec]
      have hvm : star v ᵥ* Mᴴ = star (M.mulVec v) := by
        ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [hvm]
    rw [hs, ← vec_norm_sq_eq_dot, ← vec_norm_sq_eq_dot]
    push_cast; ring
  rw [hcalc, Complex.ofReal_re] at hre
  linarith

/- Functional calculus on Hermitian matrices -/

noncomputable def hermFn {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix α α ℂ :=
  (hA.eigenvectorUnitary : Matrix α α ℂ) *
    Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix α α ℂ)

lemma hermFn_eq_of_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    hermFn A hA f = hermFn B hB f := by
  subst hAB; rfl

lemma hermFn_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFn A hA f).IsHermitian := by
  change (hermFn A hA f)ᴴ = hermFn A hA f
  rw [← Matrix.star_eq_conjTranspose]
  unfold hermFn
  rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.star_apply]
  · simp [Matrix.star_apply, h, Ne.symm h]

lemma hermFn_id {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) : hermFn A hA id = A := by
  have h := hA.spectral_theorem
  simpa [hermFn, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id] using h.symm

lemma hermFn_const {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (c : ℝ) :
    hermFn A hA (fun _ => c) = (c : ℂ) • (1 : Matrix α α ℂ) := by
  unfold hermFn
  have hd : Matrix.diagonal (fun _ : α => (c : ℂ)) = (c : ℂ) • (1 : Matrix α α ℂ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2]

lemma hermFn_one {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) :
    hermFn A hA (fun _ => 1) = (1 : Matrix α α ℂ) := by
  simpa using hermFn_const A hA 1

lemma hermFn_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn A hA f * hermFn A hA g = hermFn A hA (fun t => f t * g t) := by
  unfold hermFn
  let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  calc U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * star U *
        (U * diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * star U)
      = U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * (star U * U) *
        diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
        diagonal (fun i => (g (hA.eigenvalues i) : ℂ))) * star U := by
        rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => ((f (hA.eigenvalues i) * g (hA.eigenvalues i) : ℝ) : ℂ)) * star U := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i; push_cast; rfl

lemma hermFn_add {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn A hA f + hermFn A hA g = hermFn A hA (fun t => f t + g t) := by
  unfold hermFn
  rw [← add_mul, ← mul_add]
  congr 2
  ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp

lemma hermFn_sub {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn A hA f - hermFn A hA g = hermFn A hA (fun t => f t - g t) := by
  unfold hermFn
  rw [← sub_mul, ← mul_sub]
  congr 2
  ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp

lemma hermFn_smul {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    (c : ℂ) • hermFn A hA f = hermFn A hA (fun t => c * f t) := by
  unfold hermFn
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j; simp [Matrix.diagonal_apply]

lemma hermFn_congr {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    hermFn A hA f = hermFn A hA g := by
  unfold hermFn
  congr 2
  ext i j; simp [Matrix.diagonal_apply, h]

lemma hermFn_trace {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFn A hA f).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  unfold hermFn
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, Matrix.one_mul, Matrix.trace_diagonal]

lemma hermFn_re_trace {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ((hermFn A hA f).trace).re = ∑ i, f (hA.eigenvalues i) := by
  rw [hermFn_trace, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma hermFn_ss {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ss (hermFn A hA f) = ∑ i, f (hA.eigenvalues i) ^ 2 := by
  rw [← re_trace_conjTranspose_mul_self, (hermFn_isHermitian A hA f).eq, hermFn_mul, hermFn_re_trace]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hermFn_posSemidef_of_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (hermFn A hA f).PosSemidef := by
  unfold hermFn
  have hd : (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.le_def.2 ⟨hf i, rfl⟩
  have h1 := hd.conjTranspose_mul_mul_same (star (hA.eigenvectorUnitary : Matrix α α ℂ))
  rwa [← Matrix.star_eq_conjTranspose, star_star] at h1

lemma diag_intertwine_fn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {μ : α → ℝ} {ν : β → ℝ} {Q : Matrix α β ℂ}
    (hQ : Matrix.diagonal (fun i => (μ i : ℂ)) * Q = Q * Matrix.diagonal (fun j => (ν j : ℂ)))
    (f : ℝ → ℝ) :
    Matrix.diagonal (fun i => (f (μ i) : ℂ)) * Q = Q * Matrix.diagonal (fun j => (f (ν j) : ℂ)) := by
  ext i j
  have hij := congrFun (congrFun hQ i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
  by_cases h0 : Q i j = 0
  · simp [h0]
  · have heq : (μ i : ℂ) = (ν j : ℂ) := by
      have : ((μ i : ℂ) - (ν j : ℂ)) * Q i j = 0 := by linear_combination hij
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0)
    have hre : μ i = ν j := Complex.ofReal_injective heq
    rw [hre, mul_comm]

lemma hermFn_intertwine {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {B : Matrix β β ℂ} (hB : B.IsHermitian)
    {X : Matrix α β ℂ} (hX : A * X = X * B) (f : ℝ → ℝ) :
    hermFn A hA f * X = X * hermFn B hB f := by
  let UA := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let UB := (hB.eigenvectorUnitary : Matrix β β ℂ)
  let Q := star UA * X * UB
  have hUA1 : star UA * UA = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hUA2 : UA * star UA = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hUB1 : star UB * UB = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hUB2 : UB * star UB = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
  have hQ : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Q =
      Q * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
    have hAeq : A = UA * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star UA :=
      (hermFn_id A hA).symm
    have hBeq : B = UB * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) * star UB :=
      (hermFn_id B hB).symm
    have h1 : star UA * (A * X) * UB = star UA * (X * B) * UB := congrArg (fun M => star UA * M * UB) hX
    rw [hAeq, hBeq] at h1
    have lhs_eq : star UA * (UA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star UA * X) * UB =
        diagonal (fun i => (hA.eigenvalues i : ℂ)) * Q := by
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star UA) UA, hUA1, Matrix.one_mul]
    have rhs_eq : star UA * (X * (UB * diagonal (fun j => (hB.eigenvalues j : ℂ)) * star UB)) * UB =
        Q * diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
      simp only [Q, Matrix.mul_assoc, hUB1, Matrix.mul_one]
    rw [lhs_eq, rhs_eq] at h1
    exact h1
  have hQf := diag_intertwine_fn hQ f
  have h2 : UA * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Q) * star UB =
      UA * (Q * diagonal (fun j => (f (hB.eigenvalues j) : ℂ))) * star UB :=
    congrArg (fun M => UA * M * star UB) hQf
  have lhs2 : UA * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Q) * star UB =
      hermFn A hA f * X := by
    unfold hermFn
    simp only [Q, UA, UB, Matrix.mul_assoc, hUB2, Matrix.mul_one]
  have rhs2 : UA * (Q * diagonal (fun j => (f (hB.eigenvalues j) : ℂ))) * star UB =
      X * hermFn B hB f := by
    unfold hermFn
    simp only [Q, UA, UB, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc UA (star UA), hUA2, Matrix.one_mul]
  rw [lhs2, rhs2] at h2
  exact h2

lemma hermFn_comm_of_comm {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {X : Matrix α α ℂ} (hX : A * X = X * A) (f : ℝ → ℝ) :
    hermFn A hA f * X = X * hermFn A hA f :=
  hermFn_intertwine hA hA hX f

lemma hermFn_indep_diag {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (μ : α → ℝ)
    (hdiag : A = U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U) (f : ℝ → ℝ) :
    hermFn A hA f = U * Matrix.diagonal (fun i => (f (μ i) : ℂ)) * star U := by
  let D : Matrix α α ℂ := Matrix.diagonal (fun i => (μ i : ℂ))
  have hD : D.IsHermitian := by
    change Dᴴ = D; ext i j
    by_cases h : i = j
    · subst h; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hUA : A * U = U * D := by
    rw [hdiag, Matrix.mul_assoc, Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, Matrix.mul_one]
  have hinter := hermFn_intertwine hA hD hUA f
  have hDf : hermFn D hD f = Matrix.diagonal (fun i => (f (μ i) : ℂ)) := by
    let UD := (hD.eigenvectorUnitary : Matrix α α ℂ)
    have hUD1 : star UD * UD = 1 := Unitary.star_mul_self_of_mem hD.eigenvectorUnitary.2
    have hUD2 : UD * star UD = 1 := Unitary.mul_star_self_of_mem hD.eigenvectorUnitary.2
    have hQ : D * UD = UD * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
      have h1 : D = UD * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * star UD :=
        (hermFn_id D hD).symm
      calc D * UD = UD * diagonal (fun i => (hD.eigenvalues i : ℂ)) * (star UD * UD) := by
            conv_lhs => rw [h1]
            simp only [Matrix.mul_assoc]
        _ = UD * diagonal (fun i => (hD.eigenvalues i : ℂ)) := by rw [hUD1, Matrix.mul_one]
    have hQf := diag_intertwine_fn hQ f
    calc hermFn D hD f = UD * diagonal (fun i => (f (hD.eigenvalues i) : ℂ)) * star UD := rfl
      _ = diagonal (fun i => (f (μ i) : ℂ)) * UD * star UD := by rw [← hQf]
      _ = diagonal (fun i => (f (μ i) : ℂ)) := by rw [Matrix.mul_assoc, hUD2, Matrix.mul_one]
  rw [hDf] at hinter
  calc hermFn A hA f = hermFn A hA f * U * star U := by
        rw [Matrix.mul_assoc, Unitary.mul_star_self_of_mem hU, Matrix.mul_one]
    _ = U * diagonal (fun i => (f (μ i) : ℂ)) * star U := by rw [hinter]

lemma hermFn_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {V : Matrix α α ℂ}
    (hV : V ∈ Matrix.unitaryGroup α ℂ) (f : ℝ → ℝ) :
    have hB : (V * A * star V).IsHermitian := by
      change (V * A * star V)ᴴ = V * A * star V
      rw [← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
        Matrix.star_eq_conjTranspose, hA.eq, Matrix.mul_assoc]
    hermFn (V * A * star V) hB f = V * hermFn A hA f * star V := by
  intro hB
  have hVU : V * (hA.eigenvectorUnitary : Matrix α α ℂ) ∈ Matrix.unitaryGroup α ℂ :=
    Submonoid.mul_mem _ hV hA.eigenvectorUnitary.2
  have hdiag : V * A * star V =
      (V * (hA.eigenvectorUnitary : Matrix α α ℂ)) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        star (V * (hA.eigenvectorUnitary : Matrix α α ℂ)) := by
    have hAeq : A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix α α ℂ) := (hermFn_id A hA).symm
    conv_lhs => rw [hAeq]
    rw [star_mul]; simp only [Matrix.mul_assoc]
  rw [hermFn_indep_diag hB hVU hA.eigenvalues hdiag f]
  unfold hermFn
  rw [star_mul]; simp only [Matrix.mul_assoc]

lemma hermFn_comp {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn (hermFn A hA f) (hermFn_isHermitian A hA f) g = hermFn A hA (g ∘ f) :=
  hermFn_indep_diag (hermFn_isHermitian A hA f) hA.eigenvectorUnitary.2 (f ∘ hA.eigenvalues) rfl g


lemma hermFn_eig_upper_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {b : ℝ}
    (h : ((b : ℂ) • (1 : Matrix α α ℂ) - A).PosSemidef) (i : α) :
    hA.eigenvalues i ≤ b := by
  have hsub : (b : ℂ) • (1 : Matrix α α ℂ) - A = hermFn A hA (fun t => b - t) := by
    rw [← hermFn_sub, hermFn_const, show hermFn A hA (fun t => t) = A from hermFn_id A hA]
  let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hd : (Matrix.diagonal (fun j => ((b - hA.eigenvalues j : ℝ) : ℂ))).PosSemidef := by
    have h2 := h.conjTranspose_mul_mul_same U
    have heq : Uᴴ * ((b : ℂ) • 1 - A) * U =
        Matrix.diagonal (fun j => ((b - hA.eigenvalues j : ℝ) : ℂ)) := by
      rw [hsub, ← Matrix.star_eq_conjTranspose]
      unfold hermFn
      simp only [U, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h2
  have hi := (Matrix.posSemidef_diagonal_iff.1 hd) i
  have hre := (Complex.le_def.1 hi).1
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

lemma posSemidef_re_trace_nonneg {α : Type*} [Fintype α] {A : Matrix α α ℂ}
    (hA : A.PosSemidef) : 0 ≤ (A.trace).re :=
  (Complex.le_def.1 hA.trace_nonneg).1

lemma posSemidef_trace_mul_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ((A * B).trace).re := by
  have hAeig : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i :=
    hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.1 hA
  let S := hermFn A hA.isHermitian Real.sqrt
  have hSsa : Sᴴ = S := (hermFn_isHermitian A hA.isHermitian Real.sqrt).eq
  have hSsq : S * S = A := by
    rw [hermFn_mul]
    calc hermFn A hA.isHermitian (fun t => Real.sqrt t * Real.sqrt t)
        = hermFn A hA.isHermitian id :=
          hermFn_congr A hA.isHermitian fun i => Real.mul_self_sqrt (hAeig i)
      _ = A := hermFn_id A hA.isHermitian
  have htr : (A * B).trace = (Sᴴ * B * S).trace := by
    rw [hSsa, Matrix.trace_mul_comm (S * B) S, ← Matrix.mul_assoc, hSsq]
  rw [htr]
  exact posSemidef_re_trace_nonneg (hB.conjTranspose_mul_mul_same S)

lemma posSemidef_trace_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Matrix α α ℂ} (hA : A.PosSemidef) (hBC : (C - B).PosSemidef) :
    ((A * B).trace).re ≤ ((A * C).trace).re := by
  have h := posSemidef_trace_mul_nonneg hA hBC
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

lemma posSemidef_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β ℂ) : (Aᴴ * A).PosSemidef := by
  have h1 := (Matrix.PosSemidef.one (n := α) (R := ℂ)).conjTranspose_mul_mul_same A
  simpa using h1

theorem hs_lipschitz {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {g : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L) (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    ss (hermFn A hA g - hermFn B hB g) ≤ L ^ 2 * ss (A - B) := by
  let UA := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let UB := (hB.eigenvectorUnitary : Matrix α α ℂ)
  let Q := star UA * UB
  have hUA1 : star UA * UA = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hUB1 : star UB * UB = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hss_gen : ∀ (f : ℝ → ℝ),
      ss (hermFn A hA f - hermFn B hB f) =
        ∑ i, ∑ j, ‖Q i j‖ ^ 2 * (f (hA.eigenvalues i) - f (hB.eigenvalues j)) ^ 2 := fun f => by
    have hconj : star UA * (hermFn A hA f - hermFn B hB f) * UB =
        Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Q -
          Q * Matrix.diagonal (fun j => (f (hB.eigenvalues j) : ℂ)) := by
      rw [mul_sub, sub_mul]
      congr 1
      · unfold hermFn
        simp only [Q, UA, UB, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star UA) UA, hUA1, Matrix.one_mul]
      · unfold hermFn
        simp only [Q, UA, UB, Matrix.mul_assoc, hUB1, Matrix.mul_one]
    rw [← ss_unitary_mul' (Unitary.star_mem hA.eigenvectorUnitary.2),
      ← ss_mul_unitary' hB.eigenvectorUnitary.2, hconj]
    unfold ss
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hfac : (f (hA.eigenvalues i) : ℂ) * Q i j - Q i j * (f (hB.eigenvalues j) : ℂ) =
        Q i j * ((f (hA.eigenvalues i) - f (hB.eigenvalues j) : ℝ) : ℂ) := by push_cast; ring
    rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hss_gen g]
  have hid : ss (A - B) = ss (hermFn A hA id - hermFn B hB id) := by
    rw [hermFn_id A hA, hermFn_id B hB]
  rw [hid, hss_gen id, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := hg (hA.eigenvalues i) (hB.eigenvalues j)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  calc ‖Q i j‖ ^ 2 * (g (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2
      ≤ ‖Q i j‖ ^ 2 * (L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = L ^ 2 * (‖Q i j‖ ^ 2 * (id (hA.eigenvalues i) - id (hB.eigenvalues j)) ^ 2) := by
        dsimp only [id]; ring

/- Orthogonal projections, rank, join, and partial order -/

def IsProj {α : Type*} [Fintype α] [DecidableEq α] (P : Matrix α α ℂ) : Prop :=
  star P = P ∧ P * P = P

lemma IsProj.isHermitian {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : P.IsHermitian := hP.1

lemma IsProj.conjTranspose_eq {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : Pᴴ = P := hP.1

lemma IsProj.posSemidef {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [hP.conjTranspose_eq, hP.2] at h

lemma IsProj.zero {α : Type*} [Fintype α] [DecidableEq α] : IsProj (0 : Matrix α α ℂ) :=
  ⟨star_zero _, zero_mul _⟩

lemma IsProj.one {α : Type*} [Fintype α] [DecidableEq α] : IsProj (1 : Matrix α α ℂ) :=
  ⟨star_one _, one_mul _⟩

lemma IsProj.one_sub {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : IsProj (1 - P) := by
  refine ⟨by rw [star_sub, star_one, hP.1], ?_⟩
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP.2]
  abel

lemma IsProj.opBound {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : OpBound P 1 := by
  refine opBound_of_conjTranspose_mul_le (by norm_num) ?_
  rw [hP.conjTranspose_eq, hP.2]
  have h1 : ((1 : ℝ) : ℂ) ^ 2 • (1 : Matrix α α ℂ) - P = 1 - P := by simp
  rw [h1]; exact hP.one_sub.posSemidef

lemma IsProj.ss_eq_re_trace {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : ss P = (P.trace).re := by
  rw [← re_trace_conjTranspose_mul_self, hP.conjTranspose_eq, hP.2]

lemma IsProj.trace_real {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : P.trace = ((P.trace).re : ℂ) := by
  have h := trace_conjTranspose_mul_self_eq P
  rw [hP.conjTranspose_eq, hP.2, hP.ss_eq_re_trace] at h
  exact h

lemma IsProj.eigenvalues_zero_or_one {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) (i : α) : hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 := by
  have hsq : hermFn P hP.isHermitian (fun t => t * t) = hermFn P hP.isHermitian id := by
    rw [← hermFn_mul, show hermFn P hP.isHermitian (fun t => t) = P from hermFn_id P hP.isHermitian,
      hermFn_id, hP.2]
  have hdiff : ss (hermFn P hP.isHermitian (fun t => t * t - t)) = 0 := by
    rw [← hermFn_sub, hsq, show hermFn P hP.isHermitian (fun t => t) = hermFn P hP.isHermitian id from rfl,
      sub_self, ss_zero]
  rw [hermFn_ss] at hdiff
  have hi : (hP.isHermitian.eigenvalues i * hP.isHermitian.eigenvalues i -
      hP.isHermitian.eigenvalues i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hdiff i (Finset.mem_univ _)
  have h0 : hP.isHermitian.eigenvalues i * (hP.isHermitian.eigenvalues i - 1) = 0 := by
    have := sq_eq_zero_iff.1 hi; linarith
  rcases mul_eq_zero.1 h0 with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

noncomputable def projRank {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℂ) (hP : IsProj P) : ℕ :=
  (Finset.univ.filter (fun i => hP.isHermitian.eigenvalues i = 1)).card

lemma projRank_cast {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ} (hP : IsProj P) :
    (projRank P hP : ℝ) = (P.trace).re := by
  have htr := hermFn_re_trace P hP.isHermitian id
  rw [hermFn_id] at htr
  rw [htr, projRank, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hP.eigenvalues_zero_or_one i with h0 | h1
  · simp [h0]
  · simp [h1]


lemma projRank_le_card {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : projRank P hP ≤ Fintype.card α :=
  Finset.card_le_univ _

lemma IsProj.hermFn_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    IsProj (hermFn A hA (fun t => if p t then 1 else 0)) := by
  refine ⟨hermFn_isHermitian _ _ _, ?_⟩
  rw [hermFn_mul]
  refine hermFn_congr A hA fun i => ?_
  split_ifs <;> ring


lemma proj_le_symm {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) (h : P * Q = P) : Q * P = P := by
  have := congrArg star h; rwa [star_mul, hP.1, hQ.1] at this

lemma proj_sub_isProj {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) (h : P * Q = P) : IsProj (Q - P) := by
  have hQP := proj_le_symm hP hQ h
  exact ⟨by rw [star_sub, hQ.1, hP.1], by rw [sub_mul, mul_sub, mul_sub, hQ.2, hP.2, h, hQP]; abel⟩

lemma proj_dist_sq {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) :
    ss (P - Q) = (P.trace).re + (Q.trace).re - 2 * ((P * Q).trace).re := by
  rw [ss_sub_eq', hP.ss_eq_re_trace, hQ.ss_eq_re_trace, hP.conjTranspose_eq]; ring

lemma proj_trace_mul_le_left {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) : ((P * Q).trace).re ≤ (P.trace).re := by
  have h := posSemidef_trace_mul_nonneg hP.posSemidef hQ.one_sub.posSemidef
  rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re] at h
  linarith

lemma proj_trace_mul_le_right {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) : ((P * Q).trace).re ≤ (Q.trace).re := by
  rw [Matrix.trace_mul_comm]
  exact proj_trace_mul_le_left hQ hP

lemma proj_abs_trace_sub_le_dist_sq {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) :
    |(P.trace).re - (Q.trace).re| ≤ ss (P - Q) := by
  rw [proj_dist_sq hP hQ, abs_le]
  constructor <;> linarith [proj_trace_mul_le_left hP hQ, proj_trace_mul_le_right hP hQ]

lemma proj_orth_add {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) (hPQ : P * Q = 0) : IsProj (P + Q) := by
  have hQP : Q * P = 0 := by
    have := congrArg star hPQ; rwa [star_mul, hP.1, hQ.1, star_zero] at this
  exact ⟨by rw [star_add, hP.1, hQ.1],
    by rw [add_mul, mul_add, mul_add, hP.2, hQ.2, hPQ, hQP, add_zero, zero_add]⟩

lemma proj_finset_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (P : ι → Matrix α α ℂ)
    (hP : ∀ i ∈ s, IsProj (P i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    IsProj (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsProj.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hPa := hP a (Finset.mem_insert_self a s)
    have hPs := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    refine proj_orth_add hPa hPs ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi =>
      horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))



lemma hermFn_posPart_trace_le {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hAB : (B - A).PosSemidef) :
    ((hermFn A hA (fun t => max t 0)).trace).re ≤ (B.trace).re := by
  let P := hermFn A hA (fun t => if 0 < t then 1 else 0)
  have hP : IsProj P := IsProj.hermFn_indicator A hA (fun t => 0 < t)
  have hPA : P * A = hermFn A hA (fun t => max t 0) := by
    dsimp only [P]
    conv_lhs => arg 2; rw [← hermFn_id A hA]
    rw [hermFn_mul]
    refine hermFn_congr A hA fun i => ?_
    by_cases hi : 0 < hA.eigenvalues i
    · simp [hi, max_eq_left hi.le]
    · simp [hi, max_eq_right (not_lt.1 hi)]
  calc ((hermFn A hA (fun t => max t 0)).trace).re
      = ((P * A).trace).re := by rw [hPA]
    _ ≤ ((P * B).trace).re := posSemidef_trace_mul_le hP.posSemidef hAB
    _ ≤ ((1 * B).trace).re := by
        rw [Matrix.trace_mul_comm P B, Matrix.trace_mul_comm 1 B]
        exact posSemidef_trace_mul_le hB hP.one_sub.posSemidef
    _ = (B.trace).re := by rw [one_mul]

/- Rectangular SVD, Araki-Yamagami, singular-value functional calculus, and completions -/

/-- Self-adjoint dilation of a rectangular matrix `X : Matrix β α ℂ` on `α ⊕ β`. -/
def saDilation {α β : Type*} (X : Matrix β α ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks 0 Xᴴ X 0

lemma saDilation_isHermitian {α β : Type*} (X : Matrix β α ℂ) :
    (saDilation X).IsHermitian := by
  change (saDilation X)ᴴ = saDilation X
  unfold saDilation
  ext i j
  cases i <;> cases j <;> simp [Matrix.conjTranspose_apply]

lemma ss_saDilation {α β : Type*} [Fintype α] [Fintype β] (X : Matrix β α ℂ) :
    ss (saDilation X) = 2 * ss X := by
  unfold ss saDilation
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero,
    sq, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  have h1 : (∑ i : α, ∑ j : β, ‖Xᴴ i j‖ * ‖Xᴴ i j‖) = ss Xᴴ := by simp [ss, sq]
  have h2 : (∑ i : β, ∑ j : α, ‖X i j‖ * ‖X i j‖) = ss X := by simp [ss, sq]
  rw [h1, h2, ss_conjTranspose]; ring

lemma saDilation_sub {α β : Type*} (X Y : Matrix β α ℂ) :
    saDilation X - saDilation Y = saDilation (X - Y) := by
  ext i j; cases i <;> cases j <;> simp [saDilation, Matrix.conjTranspose_apply]

/-- Even functional calculus on `saDilation X`: top-left block is `hermFn (Xᴴ * X) _ (fun s => f (√s))`. -/
lemma saDilation_even_fn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Matrix β α ℂ) {f : ℝ → ℝ} (hf : ∀ t, f (-t) = f t) :
    let A := saDilation X
    let hA := saDilation_isHermitian X
    let hXX := (posSemidef_conjTranspose_mul_self X).isHermitian
    (hermFn A hA f).toBlocks₁₁ = hermFn (Xᴴ * X) hXX (fun s => f (Real.sqrt s)) := by
  intro A hA hXX
  let g : ℝ → ℝ := fun s => f (Real.sqrt s)
  have hfg : ∀ t : ℝ, f t = g (t * t) := fun t => by
    dsimp only [g]
    rw [← sq, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, hf]
  have hA2 : A * A = Matrix.fromBlocks (Xᴴ * X) 0 0 (X * Xᴴ) := by
    simp [A, saDilation, Matrix.fromBlocks_multiply]
  have hA2_fn : A * A = hermFn A hA (fun t => t * t) := by
    rw [← hermFn_mul, show hermFn A hA (fun t => t) = A from hermFn_id A hA]
  have hA2_herm : (A * A).IsHermitian := by
    rw [hA2_fn]; exact hermFn_isHermitian _ _ _
  have hfn_eq : hermFn A hA f = hermFn (A * A) hA2_herm g := by
    calc hermFn A hA f = hermFn A hA (g ∘ fun t => t * t) :=
          hermFn_congr A hA fun i => hfg _
      _ = hermFn (hermFn A hA (fun t => t * t)) (hermFn_isHermitian _ _ _) g :=
          (hermFn_comp A hA _ g).symm
      _ = hermFn (A * A) hA2_herm g := hermFn_eq_of_eq hA2_fn.symm _ _ g
  let ιL : Matrix (α ⊕ β) α ℂ := Matrix.of fun p j => match p with
    | Sum.inl i => if i = j then 1 else 0
    | Sum.inr _ => 0
  have hint : (A * A) * ιL = ιL * (Xᴴ * X) := by
    rw [hA2]
    ext p j
    cases p with
    | inl i =>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ιL, Matrix.of_apply, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    | inr i =>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, ιL, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  have hint_g := hermFn_intertwine hA2_herm hXX hint g
  rw [← hfn_eq] at hint_g
  ext i j
  have hij := congrFun (congrFun hint_g (Sum.inl i)) j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, ιL, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq'] at hij
  exact hij

lemma saDilation_odd_fn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Matrix β α ℂ) {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) :
    let hXX := (posSemidef_conjTranspose_mul_self X).isHermitian
    let Y := X * hermFn (Xᴴ * X) hXX (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0)
    hermFn (saDilation X) (saDilation_isHermitian X) f = saDilation Y := by
  intro hXX Y
  let A := saDilation X
  have hA := saDilation_isHermitian X
  have hf0 : f 0 = 0 := by have := hf 0; rw [neg_zero] at this; linarith
  let h : ℝ → ℝ := fun t => if t = 0 then 0 else f t / t
  have hh_even : ∀ t, h (-t) = h t := fun t => by
    dsimp only [h]
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht, hf t, div_neg, neg_div]
  have hfh : ∀ t, f t = t * h t := fun t => by
    dsimp only [h]
    by_cases ht : t = 0
    · simp [ht, hf0]
    · simp [ht, mul_div_cancel₀ _ ht]
  have hstep1 : hermFn A hA f = A * hermFn A hA h := by
    conv_rhs => arg 1; rw [← hermFn_id A hA]
    rw [hermFn_mul]
    exact hermFn_congr A hA fun i => hfh _
  let J : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks 1 0 0 (-1)
  have hJs : star J = J := by
    ext i j; cases i <;> cases j <;> simp [J, Matrix.star_apply, Matrix.one_apply, eq_comm]
  have hJ_unit : J ∈ Matrix.unitaryGroup (α ⊕ β) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', hJs]
    ext i j; cases i <;> cases j <;> simp [J, Matrix.fromBlocks_multiply, Matrix.one_apply]
  have hJAJ : J * A * star J = -A := by
    rw [hJs]
    ext i j; cases i <;> cases j <;> simp [J, A, saDilation, Matrix.fromBlocks_multiply]
  have hnegh : (-A).IsHermitian := by
    change (-A)ᴴ = -A; rw [Matrix.conjTranspose_neg, hA.eq]
  have hJcomm : J * hermFn A hA h * star J = hermFn A hA h := by
    have h1 := hermFn_conj_unitary hA hJ_unit h
    have hnegA : -A = hermFn A hA (fun t => -t) := by
      have hsm := hermFn_smul A hA (-1) id
      rw [hermFn_id] at hsm
      simpa using hsm
    have hneg : hermFn (-A) hnegh h = hermFn A hA h := by
      calc hermFn (-A) hnegh h
          = hermFn (hermFn A hA (fun t => -t)) (hermFn_isHermitian _ _ _) h :=
            hermFn_eq_of_eq hnegA _ _ h
        _ = hermFn A hA (h ∘ fun t => -t) := hermFn_comp A hA _ h
        _ = hermFn A hA h := hermFn_congr A hA fun i => hh_even _
    rw [← h1]
    exact (hermFn_eq_of_eq hJAJ _ hnegh h).trans hneg
  have hJcomm' : J * hermFn A hA h = hermFn A hA h * J := by
    calc J * hermFn A hA h = (J * hermFn A hA h * star J) * J := by
          rw [Matrix.mul_assoc, Unitary.star_mul_self_of_mem hJ_unit, Matrix.mul_one]
      _ = hermFn A hA h * J := by rw [hJcomm]
  have hoff12 : (hermFn A hA h).toBlocks₁₂ = 0 := by
    ext i j
    have hij := congrFun (congrFun hJcomm' (Sum.inl i)) (Sum.inr j)
    have hlhs : (J * hermFn A hA h) (Sum.inl i) (Sum.inr j) =
        hermFn A hA h (Sum.inl i) (Sum.inr j) := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, J, Matrix.one_apply]
    have hrhs : (hermFn A hA h * J) (Sum.inl i) (Sum.inr j) =
        -hermFn A hA h (Sum.inl i) (Sum.inr j) := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, J, Matrix.one_apply]
    rw [hlhs, hrhs] at hij
    have h2 : (2 : ℂ) * hermFn A hA h (Sum.inl i) (Sum.inr j) = 0 := by linear_combination hij
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have hoff21 : (hermFn A hA h).toBlocks₂₁ = 0 := by
    have hH := hermFn_isHermitian A hA h
    ext i j
    have h1 := congrFun (congrFun hH.eq (Sum.inr i)) (Sum.inl j)
    have h2 : hermFn A hA h (Sum.inl j) (Sum.inr i) = 0 := congrFun (congrFun hoff12 j) i
    simp only [Matrix.conjTranspose_apply] at h1
    change hermFn A hA h (Sum.inr i) (Sum.inl j) = 0
    rw [← h1, h2, star_zero]
  have h11 : (hermFn A hA h).toBlocks₁₁ =
      hermFn (Xᴴ * X) hXX (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0) := by
    rw [saDilation_even_fn X hh_even]
    refine hermFn_congr _ _ fun i => ?_
    have hnn : 0 ≤ hXX.eigenvalues i :=
      hXX.posSemidef_iff_eigenvalues_nonneg.1 (posSemidef_conjTranspose_mul_self X) i
    dsimp only [h]
    by_cases hpos : 0 < hXX.eigenvalues i
    · have hs : Real.sqrt (hXX.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
      simp [hpos, hs]
    · have h0 : hXX.eigenvalues i = 0 := le_antisymm (not_lt.1 hpos) hnn
      simp [h0]
  have hHh : hermFn A hA h = Matrix.fromBlocks (hermFn A hA h).toBlocks₁₁ 0 0 (hermFn A hA h).toBlocks₂₂ := by
    rw [← hoff12, ← hoff21]; exact (Matrix.fromBlocks_toBlocks _).symm
  have hprod : A * hermFn A hA h =
      Matrix.fromBlocks 0 (Xᴴ * (hermFn A hA h).toBlocks₂₂) (X * (hermFn A hA h).toBlocks₁₁) 0 := by
    conv_lhs => rw [hHh]
    simp [A, saDilation, Matrix.fromBlocks_multiply]
  have hYeq : X * (hermFn A hA h).toBlocks₁₁ = Y := by rw [h11]
  have hstar_eq : Xᴴ * (hermFn A hA h).toBlocks₂₂ = Yᴴ := by
    have hHf : (hermFn A hA f).IsHermitian := hermFn_isHermitian A hA f
    have h1 := hHf.eq
    rw [hstep1, hprod] at h1
    ext i j
    have hij := congrFun (congrFun h1 (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.conjTranspose_apply, hYeq] using hij.symm
  rw [hstep1, hprod, hYeq, hstar_eq]
  rfl

/-- Odd functional calculus on `X : Matrix β α ℂ`: applies `f` to singular values. -/
noncomputable def rectOddFn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Matrix β α ℂ) (f : ℝ → ℝ) : Matrix β α ℂ :=
  X * hermFn (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).isHermitian
    (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0)

lemma rectOddFn_lipschitz {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X Y : Matrix β α ℂ) {f : ℝ → ℝ} (hf_odd : ∀ t, f (-t) = -f t)
    {L : ℝ} (hL : 0 ≤ L) (hf_lip : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    ss (rectOddFn X f - rectOddFn Y f) ≤ L ^ 2 * ss (X - Y) := by
  have h1 := hs_lipschitz (saDilation_isHermitian X) (saDilation_isHermitian Y) hL hf_lip
  rw [saDilation_odd_fn X hf_odd, saDilation_odd_fn Y hf_odd, saDilation_sub, saDilation_sub,
    ss_saDilation, ss_saDilation] at h1
  have h2 : 2 * ss (rectOddFn X f - rectOddFn Y f) ≤ 2 * (L ^ 2 * ss (X - Y)) := by
    calc 2 * ss (rectOddFn X f - rectOddFn Y f) ≤ L ^ 2 * (2 * ss (X - Y)) := h1
      _ = 2 * (L ^ 2 * ss (X - Y)) := by ring
  linarith

lemma rectOddFn_mul_unitary {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Matrix β α ℂ) (f : ℝ → ℝ) {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    {V : Matrix β β ℂ} (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    rectOddFn (V * X * U) f = V * rectOddFn X f * U := by
  unfold rectOddFn
  have h1 : (V * X * U)ᴴ * (V * X * U) = star U * (Xᴴ * X) * star (star U) := by
    rw [star_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star V) V, Unitary.star_mul_self_of_mem hV, Matrix.one_mul]
  have h2 := hermFn_conj_unitary (posSemidef_conjTranspose_mul_self X).isHermitian
    (Unitary.star_mem hU) (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0)
  have hB : (star U * (Xᴴ * X) * star (star U)).IsHermitian := by
    rw [← h1]; exact (posSemidef_conjTranspose_mul_self (V * X * U)).isHermitian
  have h3 : hermFn ((V * X * U)ᴴ * (V * X * U)) (posSemidef_conjTranspose_mul_self _).isHermitian
      (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0) =
      star U * hermFn (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).isHermitian
        (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0) * U := by
    have h4 : hermFn ((V * X * U)ᴴ * (V * X * U)) (posSemidef_conjTranspose_mul_self _).isHermitian
        (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0) =
        star U * hermFn (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).isHermitian
          (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0) * star (star U) :=
      (hermFn_eq_of_eq h1 _ hB _).trans h2
    rwa [star_star] at h4
  rw [h3]
  calc V * X * U * (star U * hermFn (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).isHermitian
        (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0) * U)
      = V * X * (U * star U) * hermFn (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).isHermitian
        (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0) * U := by
        simp only [Matrix.mul_assoc]
    _ = V * (X * hermFn (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).isHermitian
        (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0)) * U := by
        rw [Unitary.mul_star_self_of_mem hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma rectOddFn_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : Matrix β α ℂ) (f : ℝ → ℝ) :
    (rectOddFn X f)ᴴ * rectOddFn X f =
      hermFn (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).isHermitian
        (fun s => if 0 < s then f (Real.sqrt s) ^ 2 else 0) := by
  unfold rectOddFn
  let hXX := (posSemidef_conjTranspose_mul_self X).isHermitian
  rw [Matrix.conjTranspose_mul, (hermFn_isHermitian _ _ _).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᴴ X]
  conv_lhs =>
    arg 2; arg 1; rw [← hermFn_id (Xᴴ * X) hXX]
  rw [hermFn_mul, hermFn_mul]
  refine hermFn_congr _ hXX fun i => ?_
  dsimp only [id]
  split_ifs with hi
  · have hs : Real.sqrt (hXX.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hi)
    field_simp [hs]
    rw [Real.sq_sqrt hi.le]
  · ring

/-- Completing the polar part of a contraction `M : P → Q` between equal-rank projections to a
partial isometry `Z` with `Zᴴ Z = P`, `Z Zᴴ = Q`, `Zᴴ M = |M|`, and `ss (Z - M) ≤ ss P - ss M`. -/
lemma isometry_completion_of_eq_rank {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {P : Matrix α α ℂ} (hP : IsProj P) {Q : Matrix β β ℂ} (hQ : IsProj Q)
    (hrank : projRank P hP = projRank Q hQ)
    (M : Matrix β α ℂ) (hMP : M * P = M) (hQM : Q * M = M) (hM_op : OpBound M 1) :
    ∃ Z : Matrix β α ℂ,
      Zᴴ * Z = P ∧ Z * Zᴴ = Q ∧
      Z * P = Z ∧ Q * Z = Z ∧
      Zᴴ * M = hermFn (Mᴴ * M) (posSemidef_conjTranspose_mul_self M).isHermitian Real.sqrt ∧
      ss (Z - M) ≤ ss P - ss M := by
  let hMM := (posSemidef_conjTranspose_mul_self M).isHermitian
  have hMM_psd := posSemidef_conjTranspose_mul_self M
  have hMM_eig_nn : ∀ i, 0 ≤ hMM.eigenvalues i :=
    hMM.posSemidef_iff_eigenvalues_nonneg.1 hMM_psd
  have hMM_eig_le1 : ∀ i, hMM.eigenvalues i ≤ 1 := by
    have hpsd : (1 - Mᴴ * M).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by change (1 - Mᴴ * M)ᴴ = 1 - Mᴴ * M
                 rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
                   Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], fun v => ?_⟩
      have hv : ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := by simpa using hM_op.2 v
      have hcalc : star v ⬝ᵥ ((1 - Mᴴ * M).mulVec v) =
          ((∑ j, ‖v j‖ ^ 2 - ∑ i, ‖(M.mulVec v) i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
        have hs : star v ⬝ᵥ (Mᴴ.mulVec (M.mulVec v)) = star (M.mulVec v) ⬝ᵥ (M.mulVec v) := by
          rw [Matrix.dotProduct_mulVec]
          have hvm : star v ᵥ* Mᴴ = star (M.mulVec v) := by
            ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
          rw [hvm]
        rw [hs, ← vec_norm_sq_eq_dot, ← vec_norm_sq_eq_dot]
        push_cast; ring
      rw [hcalc]
      exact Complex.le_def.2 ⟨sub_nonneg.2 hv, rfl⟩
    exact hermFn_eig_upper_of_posSemidef hMM (by simpa using hpsd)
  let sgn : ℝ → ℝ := fun t => if t = 0 then 0 else if 0 < t then 1 else -1
  let W0 := rectOddFn M sgn
  let P0 := W0ᴴ * W0
  let Q0 := W0 * W0ᴴ
  have hP0_eq : P0 = hermFn (Mᴴ * M) hMM (fun s => if 0 < s then 1 else 0) := by
    dsimp only [P0, W0]
    rw [rectOddFn_conjTranspose_mul_self]
    refine hermFn_congr _ hMM fun i => ?_
    split_ifs with hi
    · have hs : 0 < Real.sqrt (hMM.eigenvalues i) := Real.sqrt_pos.2 hi
      simp [sgn, ne_of_gt hs, hs]
    · rfl
  have hP0 : IsProj P0 := by rw [hP0_eq]; exact IsProj.hermFn_indicator _ _ _
  have hW0_P0 : W0 * P0 = W0 := by
    dsimp only [W0]
    rw [hP0_eq, rectOddFn, Matrix.mul_assoc, hermFn_mul]
    congr 1
    refine hermFn_congr _ hMM fun i => by split_ifs <;> ring
  have hQ0 : IsProj Q0 := by
    refine ⟨by change (W0 * W0ᴴ)ᴴ = W0 * W0ᴴ
               rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], ?_⟩
    dsimp only [Q0]
    calc W0 * W0ᴴ * (W0 * W0ᴴ) = W0 * P0 * W0ᴴ := by
          dsimp only [P0]; simp only [Matrix.mul_assoc]
      _ = W0 * W0ᴴ := by rw [hW0_P0]
  have hP0_le : P0 * P = P0 := by
    have h0 : (Mᴴ * M) * (1 - P) = 0 := by
      rw [mul_sub, mul_one, Matrix.mul_assoc, hMP, sub_self]
    let Sinv := hermFn (Mᴴ * M) hMM (fun s => if 0 < s then s⁻¹ else 0)
    have hP0_fac : P0 = Sinv * (Mᴴ * M) := by
      rw [hP0_eq]
      conv_rhs => arg 2; rw [← hermFn_id (Mᴴ * M) hMM]
      rw [hermFn_mul]
      refine hermFn_congr _ hMM fun i => ?_
      split_ifs with hi
      · exact (inv_mul_cancel₀ (ne_of_gt hi)).symm
      · simp
    have hmul0 : P0 * (1 - P) = 0 := by rw [hP0_fac, Matrix.mul_assoc, h0, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at hmul0
    exact hmul0.symm
  have hQ0_le : Q0 * Q = Q0 := by
    have hQW0 : Q * W0 = W0 := by dsimp only [W0, rectOddFn]; rw [← Matrix.mul_assoc, hQM]
    have hW0Q : W0ᴴ * Q = W0ᴴ := by
      have := congrArg Matrix.conjTranspose hQW0
      rwa [Matrix.conjTranspose_mul, hQ.conjTranspose_eq] at this
    dsimp only [Q0]; rw [Matrix.mul_assoc, hW0Q]
  let P1 := P - P0
  let Q1 := Q - Q0
  have hP1 : IsProj P1 := proj_sub_isProj hP0 hP hP0_le
  have hQ1 : IsProj Q1 := proj_sub_isProj hQ0 hQ hQ0_le
  have hrank0 : projRank P0 hP0 = projRank Q0 hQ0 := by
    have htr : (P0.trace).re = (Q0.trace).re := by
      dsimp only [P0, Q0]; rw [Matrix.trace_mul_comm]
    have : (projRank P0 hP0 : ℝ) = (projRank Q0 hQ0 : ℝ) := by
      rw [projRank_cast, projRank_cast, htr]
    exact_mod_cast this
  have hrank1 : projRank P1 hP1 = projRank Q1 hQ1 := by
    have htrP : (P1.trace).re = (P.trace).re - (P0.trace).re := by
      dsimp only [P1]; rw [Matrix.trace_sub, Complex.sub_re]
    have htrQ : (Q1.trace).re = (Q.trace).re - (Q0.trace).re := by
      dsimp only [Q1]; rw [Matrix.trace_sub, Complex.sub_re]
    have h1 : (projRank P1 hP1 : ℝ) = (projRank Q1 hQ1 : ℝ) := by
      rw [projRank_cast, projRank_cast, htrP, htrQ, ← projRank_cast hP, ← projRank_cast hQ,
        ← projRank_cast hP0, ← projRank_cast hQ0, hrank, hrank0]
    exact_mod_cast h1
  let SP1 : Finset α := Finset.univ.filter (fun i => hP1.isHermitian.eigenvalues i = 1)
  let SQ1 : Finset β := Finset.univ.filter (fun j => hQ1.isHermitian.eigenvalues j = 1)
  have hcard : SP1.card = SQ1.card := hrank1
  let e1 : SP1 ≃ SQ1 := Fintype.equivOfCardEq (by simp [hcard])
  let UP1 := (hP1.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let UQ1 := (hQ1.isHermitian.eigenvectorUnitary : Matrix β β ℂ)
  let J1 : Matrix β α ℂ := Matrix.of fun j i =>
    if hi : i ∈ SP1 then if (e1 ⟨i, hi⟩ : β) = j then 1 else 0 else 0
  let W1 : Matrix β α ℂ := UQ1 * J1 * star UP1
  have hJ1_star_mul : J1ᴴ * J1 = Matrix.diagonal (fun i => (hP1.isHermitian.eigenvalues i : ℂ)) := by
    ext i1 i2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J1, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h1 : i1 ∈ SP1
    · by_cases h2 : i2 ∈ SP1
      · simp only [dif_pos h1, dif_pos h2]
        have hsum : ∑ x : β, star (if (e1 ⟨i1, h1⟩ : β) = x then (1 : ℂ) else 0) *
            (if (e1 ⟨i2, h2⟩ : β) = x then 1 else 0) =
            if e1 ⟨i1, h1⟩ = e1 ⟨i2, h2⟩ then 1 else 0 := by
          rw [Finset.sum_eq_single (e1 ⟨i1, h1⟩ : β)]
          · simp only [↓reduceIte, star_one, one_mul]
            by_cases he : e1 ⟨i1, h1⟩ = e1 ⟨i2, h2⟩
            · simp [he]
            · have hne : (e1 ⟨i2, h2⟩ : β) ≠ (e1 ⟨i1, h1⟩ : β) := fun hv =>
                he (Subtype.ext hv.symm)
              simp [he, hne]
          · intro b _ hb; simp [Ne.symm hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsum]
        by_cases he : i1 = i2
        · subst he
          have hi1 : hP1.isHermitian.eigenvalues i1 = 1 := (Finset.mem_filter.1 h1).2
          simp [hi1]
        · have hne : e1 ⟨i1, h1⟩ ≠ e1 ⟨i2, h2⟩ := fun h => he (congrArg Subtype.val (e1.injective h))
          simp [he, hne]
      · simp only [dif_pos h1, dif_neg h2, mul_zero, Finset.sum_const_zero]
        by_cases he : i1 = i2
        · exact (h2 (he ▸ h1)).elim
        · simp [he]
    · simp only [dif_neg h1, star_zero, zero_mul, Finset.sum_const_zero]
      by_cases he : i1 = i2
      · subst he
        rcases hP1.eigenvalues_zero_or_one i1 with h0 | h1'
        · simp [h0]
        · exact (h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'⟩)).elim
      · simp [he]
  have hJ1_mul_star : J1 * J1ᴴ = Matrix.diagonal (fun j => (hQ1.isHermitian.eigenvalues j : ℂ)) := by
    ext j1 j2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J1, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h1 : j1 ∈ SQ1
    · by_cases h2 : j2 ∈ SQ1
      · let i1 := e1.symm ⟨j1, h1⟩
        have hsum : ∑ x : α, (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : β) = j1 then (1 : ℂ) else 0 else 0) *
            star (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : β) = j2 then 1 else 0 else 0) =
            if j1 = j2 then 1 else 0 := by
          rw [Finset.sum_eq_single (i1 : α)]
          · have hi1 : (e1 i1 : β) = j1 := by simp [i1]
            simp only [dif_pos i1.2, hi1, ↓reduceIte, one_mul]
            split_ifs with heq <;> simp
          · intro b _ hb
            by_cases hbm : b ∈ SP1
            · rw [dif_pos hbm]
              by_cases heq : (e1 ⟨b, hbm⟩ : β) = j1
              · exfalso; apply hb
                have : (⟨b, hbm⟩ : SP1) = i1 := by
                  apply e1.injective; ext; simpa [i1] using heq
                exact congrArg Subtype.val this
              · simp [heq]
            · simp [dif_neg hbm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsum]
        by_cases he : j1 = j2
        · subst he
          have hj1 : hQ1.isHermitian.eigenvalues j1 = 1 := (Finset.mem_filter.1 h1).2
          simp [hj1]
        · simp [he]
      · have hzero : ∀ x : α, (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : β) = j2 then (1 : ℂ) else 0 else 0) = 0 := by
          intro x
          split_ifs with hx heq
          · exact (h2 (heq ▸ (e1 ⟨x, hx⟩).2)).elim
          · rfl
          · rfl
        simp_rw [hzero, star_zero, mul_zero, Finset.sum_const_zero]
        by_cases he : j1 = j2
        · exact (h2 (he ▸ h1)).elim
        · simp [he]
    · have hzero : ∀ x : α, (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : β) = j1 then (1 : ℂ) else 0 else 0) = 0 := by
        intro x
        split_ifs with hx heq
        · exact (h1 (heq ▸ (e1 ⟨x, hx⟩).2)).elim
        · rfl
        · rfl
      simp_rw [hzero, zero_mul, Finset.sum_const_zero]
      by_cases he : j1 = j2
      · subst he
        rcases hQ1.eigenvalues_zero_or_one j1 with h0 | h1'
        · simp [h0]
        · exact (h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'⟩)).elim
      · simp [he]
  have hW1_P1 : W1ᴴ * W1 = P1 := by
    dsimp only [W1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, star_star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star UQ1) UQ1,
      Unitary.star_mul_self_of_mem hQ1.isHermitian.eigenvectorUnitary.2, Matrix.one_mul,
      ← Matrix.mul_assoc J1ᴴ J1, hJ1_star_mul, ← Matrix.mul_assoc UP1]
    exact hermFn_id P1 hP1.isHermitian
  have hW1_Q1 : W1 * W1ᴴ = Q1 := by
    dsimp only [W1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, star_star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star UP1) UP1,
      Unitary.star_mul_self_of_mem hP1.isHermitian.eigenvectorUnitary.2, Matrix.one_mul,
      ← Matrix.mul_assoc J1 J1ᴴ, hJ1_mul_star, ← Matrix.mul_assoc UQ1]
    exact hermFn_id Q1 hQ1.isHermitian
  have hP0P1 : P0 * P1 = 0 := by dsimp only [P1]; rw [mul_sub, hP0_le, hP0.2, sub_self]
  have hQ0Q1 : Q0 * Q1 = 0 := by dsimp only [Q1]; rw [mul_sub, hQ0_le, hQ0.2, sub_self]
  have hW0_W1_l : W0ᴴ * W1 = 0 := by
    have hss : ss (W0ᴴ * W1) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have : W1ᴴ * W0 * (W0ᴴ * W1) = W1ᴴ * Q0 * W1 := by dsimp only [Q0]; simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm (W1ᴴ * Q0) W1, ← Matrix.mul_assoc, hW1_Q1,
        Matrix.trace_mul_comm Q1 Q0, hQ0Q1, Matrix.trace_zero, Complex.zero_re]
    exact (ss_eq_zero_iff _).1 hss
  have hW1_W0_l : W1ᴴ * W0 = 0 := by
    have := congrArg Matrix.conjTranspose hW0_W1_l
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have hW0_W1_r : W0 * W1ᴴ = 0 := by
    have hss : ss (W0 * W1ᴴ) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have : W1 * W0ᴴ * (W0 * W1ᴴ) = W1 * P0 * W1ᴴ := by dsimp only [P0]; simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm (W1 * P0) W1ᴴ, ← Matrix.mul_assoc, hW1_P1,
        Matrix.trace_mul_comm P1 P0, hP0P1, Matrix.trace_zero, Complex.zero_re]
    exact (ss_eq_zero_iff _).1 hss
  have hW1_W0_r : W1 * W0ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hW0_W1_r
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have hZ_star_mul : (W0 + W1)ᴴ * (W0 + W1) = P := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hW0_W1_l, hW1_W0_l, hW1_P1]
    change P0 + 0 + (0 + (P - P0)) = P; abel
  have hZ_mul_star : (W0 + W1) * (W0 + W1)ᴴ = Q := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hW0_W1_r, hW1_W0_r, hW1_Q1]
    change Q0 + 0 + (0 + (Q - Q0)) = Q; abel
  have hZP : (W0 + W1) * P = W0 + W1 := by
    have hss0 : ss ((W0 + W1) * (1 - P)) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hP.one_sub.conjTranspose_eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (W0 + W1)ᴴ (W0 + W1), hZ_star_mul,
        Matrix.trace_mul_comm (1 - P), Matrix.mul_assoc, hP.one_sub.2]
      have : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.2, sub_self]
      rw [this, Matrix.trace_zero, Complex.zero_re]
    have h0 := (ss_eq_zero_iff _).1 hss0
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0; exact h0.symm
  have hQZ : Q * (W0 + W1) = W0 + W1 := by
    have hss0 : ss ((1 - Q) * (W0 + W1)) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hQ.one_sub.conjTranspose_eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q) (1 - Q), hQ.one_sub.2,
        Matrix.trace_mul_comm (W0 + W1)ᴴ, Matrix.mul_assoc, hZ_mul_star]
      have : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQ.2, sub_self]
      rw [this, Matrix.trace_zero, Complex.zero_re]
    have h0 := (ss_eq_zero_iff _).1 hss0
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0; exact h0.symm
  have hW0M : W0ᴴ * M = hermFn (Mᴴ * M) hMM Real.sqrt := by
    dsimp only [W0, rectOddFn]
    rw [Matrix.conjTranspose_mul, (hermFn_isHermitian _ _ _).eq, Matrix.mul_assoc]
    conv_lhs => arg 2; rw [← hermFn_id (Mᴴ * M) hMM]
    rw [hermFn_mul]
    refine hermFn_congr _ hMM fun i => ?_
    split_ifs with hi
    · have hs : 0 < Real.sqrt (hMM.eigenvalues i) := Real.sqrt_pos.2 hi
      simp only [sgn, ne_of_gt hs, ↓reduceIte, hs, id]
      rw [one_div, inv_mul_eq_div, div_eq_iff (ne_of_gt hs), Real.mul_self_sqrt hi.le]
    · have h0 : hMM.eigenvalues i = 0 := le_antisymm (not_lt.1 hi) (hMM_eig_nn i)
      simp [h0]
  have hW1M : W1ᴴ * M = 0 := by
    have hss : ss (W1ᴴ * M) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hM_P0 : M * (1 - P0) = 0 := by
        have h1 : ss (M * (1 - P0)) = 0 := by
          rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hP0.one_sub.conjTranspose_eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M, Matrix.trace_mul_comm (1 - P0),
            Matrix.mul_assoc, hP0.one_sub.2]
          have hzero : (Mᴴ * M) * (1 - P0) = 0 := by
            have h1P0 : 1 - P0 = hermFn (Mᴴ * M) hMM (fun s => if 0 < s then 0 else 1) := by
              rw [hP0_eq, ← hermFn_one (Mᴴ * M) hMM, hermFn_sub]
              refine hermFn_congr _ hMM fun i => by split_ifs <;> ring
            rw [h1P0]
            conv_lhs => arg 1; rw [← hermFn_id (Mᴴ * M) hMM]
            rw [hermFn_mul]
            calc hermFn (Mᴴ * M) hMM (fun t => id t * if 0 < t then 0 else 1)
                = hermFn (Mᴴ * M) hMM (fun _ => 0) := by
                  refine hermFn_congr _ hMM fun i => ?_
                  split_ifs with hi
                  · simp
                  · have h0 : hMM.eigenvalues i = 0 := le_antisymm (not_lt.1 hi) (hMM_eig_nn i)
                    simp [h0]
              _ = 0 := by rw [hermFn_const]; simp
          rw [hzero, Matrix.trace_zero, Complex.zero_re]
        exact (ss_eq_zero_iff _).1 h1
      have hMP0 : M * P0 = M := by
        rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hM_P0; exact hM_P0.symm
      have hQ0M : Q0 * M = M := by
        dsimp only [Q0]
        rw [Matrix.mul_assoc, hW0M]
        dsimp only [W0, rectOddFn]
        rw [Matrix.mul_assoc, hermFn_mul]
        have h3 : hermFn (Mᴴ * M) hMM
            (fun t => (if 0 < t then sgn (Real.sqrt t) / Real.sqrt t else 0) * Real.sqrt t) = P0 := by
          rw [hP0_eq]
          refine hermFn_congr _ hMM fun i => ?_
          split_ifs with hi
          · have hs : 0 < Real.sqrt (hMM.eigenvalues i) := Real.sqrt_pos.2 hi
            simp only [sgn, ne_of_gt hs, ↓reduceIte, hs]
            exact div_mul_cancel₀ 1 (ne_of_gt hs)
          · simp
        rw [h3, hMP0]
      have hQ1M : Q1 * M = 0 := by dsimp only [Q1]; rw [Matrix.sub_mul, hQM, hQ0M, sub_self]
      calc ((Mᴴ * W1 * (W1ᴴ * M)).trace).re
          = ((Mᴴ * (W1 * W1ᴴ) * M).trace).re := by simp only [Matrix.mul_assoc]
        _ = ((Mᴴ * (Q1 * M)).trace).re := by rw [hW1_Q1, Matrix.mul_assoc]
        _ = 0 := by rw [hQ1M, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    exact (ss_eq_zero_iff _).1 hss
  have hZM : (W0 + W1)ᴴ * M = hermFn (Mᴴ * M) hMM Real.sqrt := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, hW0M, hW1M, add_zero]
  have hssZ : ss (W0 + W1) = ss P := by
    rw [← re_trace_conjTranspose_mul_self, hZ_star_mul, hP.ss_eq_re_trace]
  have htr_ge : ss M ≤ (((W0 + W1)ᴴ * M).trace).re := by
    have htr_M : ss M = ∑ i, hMM.eigenvalues i := by
      rw [← re_trace_conjTranspose_mul_self]
      have h1 := hermFn_re_trace (Mᴴ * M) hMM id
      rwa [hermFn_id] at h1
    rw [hZM, hermFn_re_trace, htr_M]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := hMM_eig_nn i
    have h1 := hMM_eig_le1 i
    have hsq : Real.sqrt (hMM.eigenvalues i) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    calc hMM.eigenvalues i = Real.sqrt (hMM.eigenvalues i) * Real.sqrt (hMM.eigenvalues i) :=
          (Real.mul_self_sqrt h0).symm
      _ ≤ Real.sqrt (hMM.eigenvalues i) * 1 :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = Real.sqrt (hMM.eigenvalues i) := mul_one _
  refine ⟨W0 + W1, hZ_star_mul, hZ_mul_star, hZP, hQZ, hZM, ?_⟩
  rw [ss_sub_eq', hssZ]
  linarith

/-- Off-diagonal energy identity for a projection `q` and a unitary `u`. -/
lemma proj_unitary_offdiag_eq {α : Type*} [Fintype α] [DecidableEq α]
    {q : Matrix α α ℂ} (hq : IsProj q) {u : Matrix α α ℂ} (hu : u ∈ Matrix.unitaryGroup α ℂ) :
    ss ((1 - q) * u * q) = ss (q * u * (1 - q)) ∧
    ss (u * q - q * u) = ss ((1 - q) * u * q) + ss (q * u * (1 - q)) ∧
    ss (q * u * q) + ss ((1 - q) * u * q) = ss q := by
  have h1 : ss (q * u * q) + ss ((1 - q) * u * q) = ss q := by
    have hsplit : u * q = q * u * q + (1 - q) * u * q := by
      rw [sub_mul, one_mul, sub_mul, add_sub_cancel]
    have horth : ((q * u * q)ᴴ * ((1 - q) * u * q)).trace = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hq.conjTranspose_eq]
      have h0 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq.2, sub_self]
      have hprod : q * (uᴴ * q) * ((1 - q) * u * q) = q * uᴴ * (q * (1 - q)) * u * q := by
        simp only [Matrix.mul_assoc]
      rw [hprod, h0]; simp
    have hss := congrArg ss hsplit
    rw [ss_unitary_mul' hu, ss_add_eq', horth, Complex.zero_re, mul_zero, add_zero] at hss
    exact hss.symm
  have h2 : ss (q * u * q) + ss (q * u * (1 - q)) = ss q := by
    have hsplit : q * u = q * u * q + q * u * (1 - q) := by
      rw [mul_sub, mul_one, add_sub_cancel]
    have horth : ((q * u * q)ᴴ * (q * u * (1 - q))).trace = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hq.conjTranspose_eq, ← Matrix.mul_assoc (1 - q) q]
      have h0 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      rw [h0]; simp
    have hss := congrArg ss hsplit
    rw [ss_mul_unitary' hu, ss_add_eq', horth, Complex.zero_re, mul_zero, add_zero] at hss
    exact hss.symm
  have h3 : ss (u * q - q * u) = ss ((1 - q) * u * q) + ss (q * u * (1 - q)) := by
    have hsplit : u * q - q * u = (1 - q) * u * q - q * u * (1 - q) := by
      rw [sub_mul, one_mul, sub_mul, mul_sub, mul_one]; abel
    have horth : (((1 - q) * u * q)ᴴ * (q * u * (1 - q))).trace = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hq.conjTranspose_eq, hq.one_sub.conjTranspose_eq,
        ← Matrix.mul_assoc (1 - q) q]
      have h0 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      rw [h0]; simp
    rw [hsplit, ss_sub_eq', horth, Complex.zero_re, mul_zero, sub_zero]
  exact ⟨by linarith, h3, h1⟩

/-- Unitary completion of a corner compression `q * u * q` (eq. (3.12)). -/
lemma unitary_completion_proj {α : Type*} [Fintype α] [DecidableEq α]
    {q : Matrix α α ℂ} (hq : IsProj q) {u : Matrix α α ℂ} (hu : u ∈ Matrix.unitaryGroup α ℂ) :
    ∃ v : Matrix α α ℂ,
      star v * v = q ∧ v * star v = q ∧ v * q = v ∧ q * v = v ∧
      ss (v - q * u * q) ≤ ss ((1 - q) * u * q) ∧
      ss (v - q * u) ≤ ss (u * q - q * u) ∧
      ss (u * q - v) ≤ ss (u * q - q * u) := by
  let b := q * u * q
  have hbP : b * q = b := by dsimp only [b]; rw [Matrix.mul_assoc, hq.2]
  have hQb : q * b = b := by dsimp only [b]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hq.2]
  have hb_op : OpBound b 1 := by
    have h1 := opBound_mul (opBound_mul hq.opBound (opBound_unitary hu)) hq.opBound
    simpa using h1
  obtain ⟨v, hvv1, hvv2, hvq, hqv, _, hvb⟩ :=
    isometry_completion_of_eq_rank hq hq rfl b hbP hQb hb_op
  obtain ⟨hoff_eq, hcomm_eq, hdiag_eq⟩ := proj_unitary_offdiag_eq hq hu
  have hvb' : ss (v - b) ≤ ss ((1 - q) * u * q) := by linarith
  have hv_qu : ss (v - q * u) ≤ ss (u * q - q * u) := by
    have hsplit : v - q * u = (v - b) - q * u * (1 - q) := by
      dsimp only [b]; rw [mul_sub, mul_one]; abel
    have horth : ((v - b)ᴴ * (q * u * (1 - q))).trace = 0 := by
      have h1 : (v - b) * q = v - b := by rw [sub_mul, hvq, hbP]
      rw [← h1, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.conjTranspose_mul,
        hq.conjTranspose_eq, ← Matrix.mul_assoc (1 - q) q]
      have h0 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      rw [h0]; simp
    rw [hsplit, ss_sub_eq', horth, Complex.zero_re, mul_zero, sub_zero]
    linarith
  have huq_v : ss (u * q - v) ≤ ss (u * q - q * u) := by
    have hsplit : u * q - v = (1 - q) * u * q + (b - v) := by
      dsimp only [b]; rw [sub_mul, one_mul, sub_mul]; abel
    have horth : (((1 - q) * u * q)ᴴ * (b - v)).trace = 0 := by
      have h1 : q * (b - v) = b - v := by rw [mul_sub, hQb, hqv]
      rw [← h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hq.conjTranspose_eq,
        hq.one_sub.conjTranspose_eq]
      have h0 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      have hprod : q * (uᴴ * (1 - q)) * (q * (b - v)) = q * uᴴ * ((1 - q) * q) * (b - v) := by
        simp only [Matrix.mul_assoc]
      rw [hprod, h0]; simp
    rw [hsplit, ss_add_eq', horth, Complex.zero_re, mul_zero, add_zero]
    have hbv : ss (b - v) = ss (v - b) := by rw [← ss_neg, neg_sub]
    linarith
  exact ⟨v, hvv1, hvv2, hvq, hqv, hvb', hv_qu, huq_v⟩

/- ### Section 2: Boundary energy, discrete spectral coarea, polar coarea, and quantum Cheeger -/

noncomputable def energy {α ι : Type*} [Fintype α] [Fintype ι]
    (u : ι → Matrix α α ℂ) (x : Matrix α α ℂ) : ℝ :=
  (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
    ∑ a : ι, ss (u a * x - x * u a)

noncomputable def interDefect {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (u : ι → Matrix α α ℂ) (v : ι → Matrix β β ℂ) (Y : Matrix β α ℂ) : ℝ :=
  (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
    ∑ a : ι, ss (v a * Y - Y * u a)





lemma interDefect_le_ss_div {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [Nonempty ι] [Nonempty α]
    {u : ι → Matrix α α ℂ} (hu : ∀ a, u a ∈ Matrix.unitaryGroup α ℂ)
    {v : ι → Matrix β β ℂ} (hv : ∀ a, v a ∈ Matrix.unitaryGroup β ℂ) (Y : Matrix β α ℂ) :
    interDefect u v Y ≤ ss Y / (Fintype.card α : ℝ) := by
  have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  unfold interDefect
  have hsum : ∑ a : ι, ss (v a * Y - Y * u a) ≤ ∑ _a : ι, 4 * ss Y := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc ss (v a * Y - Y * u a) ≤ 2 * ss (v a * Y) + 2 * ss (Y * u a) := ss_sub_le' _ _
      _ = 4 * ss Y := by rw [ss_unitary_mul' (hv a), ss_mul_unitary' (hu a)]; ring
  calc (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) * ∑ a : ι, ss (v a * Y - Y * u a)
      ≤ (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) * ∑ _a : ι, 4 * ss Y :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ss Y / (Fintype.card α : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hι.ne', hα.ne']

lemma energy_add_le {α ι : Type*} [Fintype α] [Fintype ι]
    (u : ι → Matrix α α ℂ) (x y : Matrix α α ℂ) :
    energy u (x + y) ≤ 2 * energy u x + 2 * energy u y := by
  unfold energy
  have h : ∑ a : ι, ss (u a * (x + y) - (x + y) * u a) ≤
      2 * (∑ a : ι, ss (u a * x - x * u a)) + 2 * (∑ a : ι, ss (u a * y - y * u a)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have heq : u a * (x + y) - (x + y) * u a = (u a * x - x * u a) + (u a * y - y * u a) := by
      rw [mul_add, add_mul]; abel
    rw [heq]; exact ss_add_le' _ _
  have hpos : (0 : ℝ) ≤ 1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ)) := by positivity
  nlinarith

lemma interDefect_add_le {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (u : ι → Matrix α α ℂ) (v : ι → Matrix β β ℂ) (X Y : Matrix β α ℂ) :
    interDefect u v (X + Y) ≤ 2 * interDefect u v X + 2 * interDefect u v Y := by
  unfold interDefect
  have h : ∑ a : ι, ss (v a * (X + Y) - (X + Y) * u a) ≤
      2 * (∑ a : ι, ss (v a * X - X * u a)) + 2 * (∑ a : ι, ss (v a * Y - Y * u a)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have heq : v a * (X + Y) - (X + Y) * u a = (v a * X - X * u a) + (v a * Y - Y * u a) := by
      rw [Matrix.mul_add, Matrix.add_mul]; abel
    rw [heq]; exact ss_add_le' _ _
  have hpos : (0 : ℝ) ≤ 1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ)) := by positivity
  nlinarith


lemma energy_hermFn_formula {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    {u : ι → Matrix α α ℂ} (_hu : ∀ a, u a ∈ Matrix.unitaryGroup α ℂ)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
    let c : α → α → ℝ := fun i j =>
      (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ a : ι, ‖(star U * u a * U) i j‖ ^ 2
    energy u (hermFn A hA f) = ∑ i, ∑ j, c i j * (f (hA.eigenvalues i) - f (hA.eigenvalues j)) ^ 2 := by
  intro U c
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  unfold energy
  have hterm : ∀ a : ι, ss (u a * hermFn A hA f - hermFn A hA f * u a) =
      ∑ i, ∑ j, ‖(star U * u a * U) i j‖ ^ 2 * (f (hA.eigenvalues i) - f (hA.eigenvalues j)) ^ 2 := by
    intro a
    let W := star U * u a * U
    have hconj : star U * (u a * hermFn A hA f - hermFn A hA f * u a) * U =
        W * Matrix.diagonal (fun j => (f (hA.eigenvalues j) : ℂ)) -
          Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W := by
      rw [mul_sub, sub_mul]
      congr 1
      · unfold hermFn
        simp only [W, U, Matrix.mul_assoc, hU1, Matrix.mul_one]
      · unfold hermFn
        simp only [W, U, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
    rw [← ss_unitary_mul' (Unitary.star_mem hA.eigenvectorUnitary.2),
      ← ss_mul_unitary' hA.eigenvectorUnitary.2, hconj]
    unfold ss
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hfac : W i j * (f (hA.eigenvalues j) : ℂ) - (f (hA.eigenvalues i) : ℂ) * W i j =
        -(W i j * ((f (hA.eigenvalues i) - f (hA.eigenvalues j) : ℝ) : ℂ)) := by push_cast; ring
    rw [hfac, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset α))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [c]
  rw [← Finset.sum_mul, ← mul_assoc]

lemma energy_weights_sums {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [Nonempty ι] [Nonempty α]
    {u : ι → Matrix α α ℂ} (hu : ∀ a, u a ∈ Matrix.unitaryGroup α ℂ)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    let c : α → α → ℝ := fun i j =>
      (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ a : ι, ‖(star U * u a * U) i j‖ ^ 2
    (∀ i j, 0 ≤ c i j) ∧
    (∀ i, ∑ j, c i j = 1 / (4 * (Fintype.card α : ℝ))) ∧
    (∀ j, ∑ i, c i j = 1 / (4 * (Fintype.card α : ℝ))) ∧
    (∑ i, ∑ j, c i j = 1 / 4) := by
  intro c
  have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hW_unit : ∀ a, star U * u a * U ∈ Matrix.unitaryGroup α ℂ := fun a =>
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hU) (hu a)) hU
  have hrow : ∀ a (i : α), ∑ j, ‖(star U * u a * U) i j‖ ^ 2 = 1 := by
    intro a i
    let W := star U * u a * U
    have hWW : W * star W = 1 := Unitary.mul_star_self_of_mem (hW_unit a)
    have hii := congrFun (congrFun hWW i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hii
    have hre := congrArg Complex.re hii
    have hlhs : (∑ j, W i j * star (W i j)).re = ∑ j, ‖W i j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hlhs, Complex.one_re] at hre
    exact hre
  have hcol : ∀ a (j : α), ∑ i, ‖(star U * u a * U) i j‖ ^ 2 = 1 := by
    intro a j
    let W := star U * u a * U
    have hWW : star W * W = 1 := Unitary.star_mul_self_of_mem (hW_unit a)
    have hjj := congrFun (congrFun hWW j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hjj
    have hre := congrArg Complex.re hjj
    have hlhs : (∑ i, star (W i j) * W i j).re = ∑ i, ‖W i j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hlhs, Complex.one_re] at hre
    exact hre
  have h1 : ∀ i j, 0 ≤ c i j := fun i j =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : ∀ i, ∑ j, c i j = 1 / (4 * (Fintype.card α : ℝ)) := fun i => by
    dsimp only [c]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [hι.ne', hα.ne']
  have h3 : ∀ j, ∑ i, c i j = 1 / (4 * (Fintype.card α : ℝ)) := fun j => by
    dsimp only [c]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [hι.ne', hα.ne']
  have h4 : ∑ i, ∑ j, c i j = 1 / 4 := by
    simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hα.ne']
  exact ⟨h1, h2, h3, h4⟩

/-- Discrete coarea grid on `[a, b]` avoiding a finite breakpoint set `S`:
produces midpoints `s k ∈ (a, b) \ S` and positive weights `w k` summing to `b - a`
such that for all `x, y ∈ S`, `∑ k, w k * (if (s k ≤ x) ≠ (s k ≤ y) then 1 else 0) ≤ |x - y|`,
and for all `x ∈ S ∩ [a, b]`, `∑ k, w k * (if s k ≤ x then 1 else 0) = x - a`. -/
lemma discrete_coarea_grid {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ (m : ℕ) (_hm : 0 < m) (s : Fin m → ℝ) (w : Fin m → ℝ),
      (∀ k, a < s k ∧ s k < b ∧ s k ∉ S) ∧
      (∀ k, 0 < w k) ∧
      (∑ k, w k = b - a) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ∑ k, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤ |x - y|) ∧
      (∀ x ∈ S, a ≤ x → x ≤ b →
        ∑ k, w k * (if s k ≤ x then (1 : ℝ) else 0) = x - a) := by
  classical
  let T : Finset ℝ := insert a (insert b (S.filter (fun z => a < z ∧ z < b)))
  let L : List ℝ := T.sort (· ≤ ·)
  have haT : a ∈ T := Finset.mem_insert_self _ _
  have hbT : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hL_sorted_lt : L.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.2 fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.1 hL_sorted_le i j hi hj hij)
        (fun heq => ne_of_lt hij (by
          have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ :=
            List.nodup_iff_injective_getElem.1 hL_nodup heq
          exact congrArg Fin.val hfin))
  have hL_mem : ∀ z, z ∈ L ↔ z ∈ T := fun z => Finset.mem_sort _
  have hT_bounds : ∀ z ∈ T, a ≤ z ∧ z ≤ b := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_filter] at hz
    rcases hz with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨h1.le, h2.le⟩
  have hL_len : 2 ≤ L.length := by
    have hcard : 2 ≤ T.card := by
      have hsub : ({a, b} : Finset ℝ) ⊆ T := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact haT; exact hbT
      have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hab)
      exact h2 ▸ Finset.card_le_card hsub
    simpa [L, Finset.length_sort] using hcard
  let m := L.length - 1
  have hm : 0 < m := by omega
  have hm1 : m + 1 = L.length := by omega
  let t : Fin (m + 1) → ℝ := fun r => L[r.1]'(by omega)
  have ht_strict : StrictMono t := fun r1 r2 h =>
    List.pairwise_iff_getElem.1 hL_sorted_lt r1.1 r2.1 (by omega) (by omega) h
  have ht0 : t ⟨0, by omega⟩ = a := by
    have hmem0 : t ⟨0, by omega⟩ ∈ T := (hL_mem _).1 (List.getElem_mem _)
    have hge : a ≤ t ⟨0, by omega⟩ := (hT_bounds _ hmem0).1
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 ((hL_mem a).2 haT)
    have hle : t ⟨0, by omega⟩ ≤ a := by
      have h1 : t ⟨0, by omega⟩ ≤ t ⟨idx, by omega⟩ :=
        ht_strict.monotone (show (⟨0, by omega⟩ : Fin (m + 1)) ≤ ⟨idx, by omega⟩ from Nat.zero_le idx)
      exact h1.trans (le_of_eq hidx_eq)
    exact le_antisymm hle hge
  have htm : t ⟨m, by omega⟩ = b := by
    have hmemm : t ⟨m, by omega⟩ ∈ T := (hL_mem _).1 (List.getElem_mem _)
    have hle : t ⟨m, by omega⟩ ≤ b := (hT_bounds _ hmemm).2
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 ((hL_mem b).2 hbT)
    have hge : b ≤ t ⟨m, by omega⟩ := by
      have h1 : t ⟨idx, by omega⟩ ≤ t ⟨m, by omega⟩ :=
        ht_strict.monotone (show (⟨idx, by omega⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ by change idx ≤ m; omega)
      exact (le_of_eq hidx_eq.symm).trans h1
    exact le_antisymm hle hge
  have ht_no_between : ∀ (k : Fin m) (z : ℝ), z ∈ T → ¬ (t ⟨k.1, by omega⟩ < z ∧ z < t ⟨k.1 + 1, by omega⟩) := by
    intro k z hz hbt
    obtain ⟨h1, h2⟩ := hbt
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 ((hL_mem z).2 hz)
    have hk1 : k.1 < idx := by
      by_contra hle; push Not at hle
      have hle' : t ⟨idx, by omega⟩ ≤ t ⟨k.1, by omega⟩ :=
        ht_strict.monotone (show (⟨idx, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ from hle)
      have hze : z ≤ t ⟨k.1, by omega⟩ := (le_of_eq hidx_eq.symm).trans hle'
      linarith
    have hk2 : idx < k.1 + 1 := by
      by_contra hle; push Not at hle
      have hle' : t ⟨k.1 + 1, by omega⟩ ≤ t ⟨idx, by omega⟩ :=
        ht_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨idx, by omega⟩ from hle)
      have hze : t ⟨k.1 + 1, by omega⟩ ≤ z := hle'.trans (le_of_eq hidx_eq)
      linarith
    omega
  let s : Fin m → ℝ := fun k => (t ⟨k.1, by omega⟩ + t ⟨k.1 + 1, by omega⟩) / 2
  let w : Fin m → ℝ := fun k => t ⟨k.1 + 1, by omega⟩ - t ⟨k.1, by omega⟩
  have htk_lt : ∀ k : Fin m, t ⟨k.1, by omega⟩ < t ⟨k.1 + 1, by omega⟩ := fun k =>
    ht_strict (by simp [Fin.lt_def])
  have hs_between : ∀ k : Fin m, t ⟨k.1, by omega⟩ < s k ∧ s k < t ⟨k.1 + 1, by omega⟩ := fun k => by
    have h := htk_lt k; dsimp only [s]; constructor <;> linarith
  have hs_props : ∀ k : Fin m, a < s k ∧ s k < b ∧ s k ∉ S := by
    intro k
    have h0 : a ≤ t ⟨k.1, by omega⟩ :=
      (le_of_eq ht0.symm).trans (ht_strict.monotone (show (⟨0, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ from Nat.zero_le _))
    have hb' : t ⟨k.1 + 1, by omega⟩ ≤ b :=
      (ht_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ from k.2)).trans (le_of_eq htm)
    have ha_lt : a < s k := lt_of_le_of_lt h0 (hs_between k).1
    have hb_lt : s k < b := lt_of_lt_of_le (hs_between k).2 hb'
    refine ⟨ha_lt, hb_lt, fun hmem => ?_⟩
    have hT : s k ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨hmem, ha_lt, hb_lt⟩))
    exact ht_no_between k (s k) hT (hs_between k)
  have hw_pos : ∀ k : Fin m, 0 < w k := fun k => sub_pos.2 (htk_lt k)
  have htelescope : ∀ (c : Fin (m + 1) → ℝ),
      ∑ k : Fin m, (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) = c ⟨m, by omega⟩ - c ⟨0, by omega⟩ := by
    intro c
    let f : ℕ → ℝ := fun n => if h : n < m + 1 then c ⟨n, h⟩ else 0
    have h1 : ∑ k : Fin m, (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) =
        ∑ k ∈ Finset.range m, (f (k + 1) - f k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) m]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, dif_pos (show k.1 + 1 < m + 1 by omega), dif_pos (show k.1 < m + 1 by omega)]
    rw [h1, Finset.sum_range_sub f m]
    simp [f]
  have hw_sum : ∑ k : Fin m, w k = b - a := by
    rw [show ∑ k : Fin m, w k = ∑ k : Fin m, (t ⟨k.1 + 1, by omega⟩ - t ⟨k.1, by omega⟩) from rfl,
      htelescope t, htm, ht0]
  have hs_le_iff : ∀ z ∈ S, ∀ k : Fin m, s k ≤ z ↔ t ⟨k.1 + 1, by omega⟩ ≤ z := by
    intro z hz k
    constructor
    · intro hle
      by_contra hlt; push Not at hlt
      have hlt_a : a < z := lt_of_lt_of_le (hs_props k).1 hle
      have hlt_b : z < b := lt_of_lt_of_le hlt
        ((ht_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ from k.2)).trans (le_of_eq htm))
      have hzT : z ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hz, hlt_a, hlt_b⟩))
      exact ht_no_between k z hzT ⟨lt_of_lt_of_le (hs_between k).1 hle, hlt⟩
    · intro hle; exact (hs_between k).2.le.trans hle
  have hnot_le_iff : ∀ z ∈ S, ∀ k : Fin m, ¬ (s k ≤ z) ↔ z ≤ t ⟨k.1, by omega⟩ := by
    intro z hz k
    rw [not_le]
    constructor
    · intro hlt
      by_contra hgt; push Not at hgt
      have hlt_a : a < z := lt_of_le_of_lt
        ((le_of_eq ht0.symm).trans (ht_strict.monotone (show (⟨0, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ from Nat.zero_le _))) hgt
      have hlt_b : z < b := lt_trans hlt (hs_props k).2.1
      have hzT : z ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hz, hlt_a, hlt_b⟩))
      exact ht_no_between k z hzT ⟨hgt, lt_trans hlt (hs_between k).2⟩
    · intro hle; exact lt_of_le_of_lt hle (hs_between k).1
  have hpair_le : ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
      ∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤ y - x := by
    intro x hx y hy hxy
    let c : Fin (m + 1) → ℝ := fun r => max x (min y (t r))
    have hc_mono : ∀ k : Fin m, c ⟨k.1, by omega⟩ ≤ c ⟨k.1 + 1, by omega⟩ := fun k =>
      max_le_max_left x (min_le_min_left y (htk_lt k).le)
    have hterm : ∀ k : Fin m,
        w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤
          c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ := by
      intro k
      by_cases hne : (s k ≤ x) ≠ (s k ≤ y)
      · rw [if_pos hne, mul_one]
        have h1 : ¬ (s k ≤ x) := by
          intro hx'; exact hne (propext ⟨fun _ => hx'.trans hxy, fun _ => hx'⟩)
        have h2 : s k ≤ y := by
          by_contra hy'; exact hne (propext ⟨fun hx' => (h1 hx').elim, fun hy'' => (hy' hy'').elim⟩)
        have hxt : x ≤ t ⟨k.1, by omega⟩ := (hnot_le_iff x hx k).1 h1
        have hty : t ⟨k.1 + 1, by omega⟩ ≤ y := (hs_le_iff y hy k).1 h2
        have hc1 : c ⟨k.1, by omega⟩ = t ⟨k.1, by omega⟩ := by
          dsimp only [c]; rw [min_eq_right ((htk_lt k).le.trans hty), max_eq_right hxt]
        have hc2 : c ⟨k.1 + 1, by omega⟩ = t ⟨k.1 + 1, by omega⟩ := by
          dsimp only [c]; rw [min_eq_right hty, max_eq_right (hxt.trans (htk_lt k).le)]
        rw [hc1, hc2]
      · rw [if_neg hne, mul_zero]; linarith [hc_mono k]
    calc ∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0)
        ≤ ∑ k : Fin m, (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = c ⟨m, by omega⟩ - c ⟨0, by omega⟩ := htelescope c
      _ ≤ y - x := by
          have hcm : c ⟨m, by omega⟩ ≤ y := max_le hxy (min_le_left _ _)
          have hc0 : x ≤ c ⟨0, by omega⟩ := le_max_left _ _
          linarith
  have hpair : ∀ x ∈ S, ∀ y ∈ S,
      ∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤ |x - y| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
      exact hpair_le x hx y hy hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
      have heq : ∀ k : Fin m, ((s k ≤ x) ≠ (s k ≤ y)) ↔ ((s k ≤ y) ≠ (s k ≤ x)) :=
        fun _ => ne_comm
      simpa only [heq] using hpair_le y hy x hx hyx
  have hexact : ∀ x ∈ S, a ≤ x → x ≤ b →
      ∑ k : Fin m, w k * (if s k ≤ x then (1 : ℝ) else 0) = x - a := by
    intro x hx hax hxb
    let c : Fin (m + 1) → ℝ := fun r => min x (t r)
    have hterm : ∀ k : Fin m,
        w k * (if s k ≤ x then (1 : ℝ) else 0) = c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ := by
      intro k
      by_cases hsx : s k ≤ x
      · rw [if_pos hsx, mul_one]
        have htx : t ⟨k.1 + 1, by omega⟩ ≤ x := (hs_le_iff x hx k).1 hsx
        have hc1 : c ⟨k.1, by omega⟩ = t ⟨k.1, by omega⟩ := min_eq_right ((htk_lt k).le.trans htx)
        have hc2 : c ⟨k.1 + 1, by omega⟩ = t ⟨k.1 + 1, by omega⟩ := min_eq_right htx
        rw [hc1, hc2]
      · rw [if_neg hsx, mul_zero]
        have hxt : x ≤ t ⟨k.1, by omega⟩ := (hnot_le_iff x hx k).1 hsx
        have hc1 : c ⟨k.1, by omega⟩ = x := min_eq_left hxt
        have hc2 : c ⟨k.1 + 1, by omega⟩ = x := min_eq_left (hxt.trans (htk_lt k).le)
        rw [hc1, hc2, sub_self]
    simp_rw [hterm]
    rw [htelescope c]
    dsimp only [c]
    rw [htm, ht0, min_eq_left hxb, min_eq_right hax]
  exact ⟨m, hm, s, w, hs_props, hw_pos, hw_sum, hpair, hexact⟩

lemma polar_coarea {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [Nonempty ι] [Nonempty α]
    (hdim : Fintype.card β ≤ 3 * Fintype.card α)
    {u : ι → Matrix α α ℂ} (hu : ∀ r, u r ∈ Matrix.unitaryGroup α ℂ)
    {v : ι → Matrix β β ℂ} (hv : ∀ r, v r ∈ Matrix.unitaryGroup β ℂ)
    (C : Matrix β α ℂ) {a : ℝ} (ha : 0 < a) (ha_le : a ≤ 1 / 4) :
    ∃ b ∈ Set.Ioo a (2 * a),
      let f_b : ℝ → ℝ := fun t => if b ≤ t then 1 else if t ≤ -b then -1 else 0
      let Y := rectOddFn C f_b
      Yᴴ * Y = hermFn (Cᴴ * C) (posSemidef_conjTranspose_mul_self C).isHermitian
        (fun s => if b ^ 2 ≤ s then 1 else 0) ∧
      interDefect u v Y ≤ 2 * Real.sqrt (interDefect u v C) / a := by
  classical
  let A := saDilation C
  have hA := saDilation_isHermitian C
  let W : ι → Matrix (α ⊕ β) (α ⊕ β) ℂ := fun r => Matrix.fromBlocks (u r) 0 0 (v r)
  have hW : ∀ r, W r ∈ Matrix.unitaryGroup (α ⊕ β) ℂ := fun r => by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have hu1 : (u r)ᴴ * u r = 1 := Unitary.star_mul_self_of_mem (hu r)
    have hv1 : (v r)ᴴ * v r = 1 := Unitary.star_mul_self_of_mem (hv r)
    have hWs : star (W r) = Matrix.fromBlocks (u r)ᴴ 0 0 (v r)ᴴ := by
      ext p q; cases p <;> cases q <;> simp [W, Matrix.star_apply, Matrix.conjTranspose_apply]
    rw [hWs]
    cases i <;> cases j <;>
      simp [W, Matrix.fromBlocks_multiply, hu1, hv1, Matrix.one_apply]
  have hcomm_dil : ∀ (X : Matrix β α ℂ) (r : ι),
      W r * saDilation X - saDilation X * W r =
        Matrix.fromBlocks 0 (u r * Xᴴ - Xᴴ * v r) (v r * X - X * u r) 0 := by
    intro X r
    ext i j; cases i <;> cases j <;> simp [W, saDilation, Matrix.fromBlocks_multiply]
  have hss_comm_dil : ∀ (X : Matrix β α ℂ) (r : ι),
      ss (W r * saDilation X - saDilation X * W r) = 2 * ss (v r * X - X * u r) := by
    intro X r
    rw [hcomm_dil]
    have htop : u r * Xᴴ - Xᴴ * v r = u r * (v r * X - X * u r)ᴴ * v r := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      have hu2 : u r * (u r)ᴴ = 1 := Unitary.mul_star_self_of_mem (hu r)
      have hv1 : (v r)ᴴ * v r = 1 := Unitary.star_mul_self_of_mem (hv r)
      have h1 : u r * (Xᴴ * (v r)ᴴ) * v r = u r * Xᴴ := by
        simp only [Matrix.mul_assoc, hv1, Matrix.mul_one]
      have h2 : u r * ((u r)ᴴ * Xᴴ) * v r = Xᴴ * v r := by
        rw [← Matrix.mul_assoc (u r) (u r)ᴴ, hu2, Matrix.one_mul]
      rw [h1, h2]
    have hss_top : ss (u r * Xᴴ - Xᴴ * v r) = ss (v r * X - X * u r) := by
      rw [htop, ss_mul_unitary' (hv r), ss_unitary_mul' (hu r), ss_conjTranspose]
    unfold ss
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add, add_zero]
    change ss (u r * Xᴴ - Xᴴ * v r) + ss (v r * X - X * u r) = 2 * ss (v r * X - X * u r)
    rw [hss_top]; ring
  have hα : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hαβ : (0 : ℝ) < (Fintype.card (α ⊕ β) : ℝ) := by
    rw [Fintype.card_sum]; push_cast; positivity
  have henergy_dil : ∀ X : Matrix β α ℂ,
      energy W (saDilation X) =
        (2 * (Fintype.card α : ℝ) / (Fintype.card (α ⊕ β) : ℝ)) * interDefect u v X := fun X => by
    unfold energy interDefect
    simp_rw [hss_comm_dil]
    rw [← Finset.mul_sum]
    field_simp [hα.ne', hι.ne', hαβ.ne']
  -- Build discrete coarea grid on `[a, 2 * a]` avoiding `{0} ∪ {|λ_i|}`!
  let S : Finset ℝ := insert 0 (Finset.univ.image (fun i : α ⊕ β => |hA.eigenvalues i|))
  have h0S_mem : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  obtain ⟨m, hm, s, w, hs, hw_pos, hw_sum, hpair, _⟩ :=
    discrete_coarea_grid (show a < 2 * a by linarith) S
  let U := (hA.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℂ)
  let cW : (α ⊕ β) → (α ⊕ β) → ℝ := fun i j =>
    (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card (α ⊕ β) : ℝ))) *
      ∑ r : ι, ‖(star U * W r * U) i j‖ ^ 2
  obtain ⟨hcW_nn, _, _, hcW_sum⟩ := energy_weights_sums hW hA.eigenvectorUnitary.2
  have hEA : energy W A = ∑ i, ∑ j, cW i j * (hA.eigenvalues i - hA.eigenvalues j) ^ 2 := by
    have h := energy_hermFn_formula hW hA id
    rwa [hermFn_id] at h
  let fOf : ℝ → ℝ → ℝ := fun b t => if b ≤ t then 1 else if t ≤ -b then -1 else 0
  have hf_odd : ∀ b > 0, ∀ t, fOf b (-t) = -fOf b t := fun b hb t => by
    dsimp only [fOf]
    by_cases h1 : b ≤ -t
    · have h2 : ¬ (b ≤ t) := by linarith
      have h3 : t ≤ -b := by linarith
      simp [h1, h2, h3]
    · by_cases h2 : -t ≤ -b
      · have h3 : b ≤ t := by linarith
        simp [h1, h2, h3]
      · have h3 : ¬ (b ≤ t) := by linarith
        have h4 : ¬ (t ≤ -b) := by linarith
        simp [h1, h2, h3, h4]
  have hYk_le : ∀ k : Fin m,
      energy W (saDilation (rectOddFn C (fOf (s k)))) ≤
        2 * energy W (hermFn A hA (fun t => if s k ≤ t then 1 else 0)) +
        2 * energy W (hermFn A hA (fun t => if -s k ≤ t then 1 else 0)) := by
    intro k
    have hsk_pos : 0 < s k := lt_trans ha (hs k).1
    have hsk_ne : ∀ i, |hA.eigenvalues i| ≠ s k := fun i hi =>
      (hs k).2.2 (Finset.mem_insert_of_mem (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hdil : saDilation (rectOddFn C (fOf (s k))) =
        hermFn A hA (fun t => if s k ≤ t then 1 else 0) +
        hermFn A hA (fun t => if -s k ≤ t then 1 else 0) - 1 := by
      have hodd : saDilation (rectOddFn C (fOf (s k))) = hermFn A hA (fOf (s k)) :=
        (saDilation_odd_fn C (hf_odd (s k) hsk_pos)).symm
      rw [hodd, hermFn_add, ← hermFn_one A hA, hermFn_sub]
      refine hermFn_congr A hA fun i => ?_
      dsimp only [fOf]
      have hne_pos : hA.eigenvalues i ≠ s k := fun h =>
        hsk_ne i (by rw [h, abs_of_pos hsk_pos])
      have hne_neg : hA.eigenvalues i ≠ -s k := fun h =>
        hsk_ne i (by rw [h, abs_neg, abs_of_pos hsk_pos])
      by_cases h1 : s k ≤ hA.eigenvalues i
      · have h2 : -s k ≤ hA.eigenvalues i := by linarith
        simp [h1, h2]
      · by_cases h2 : -s k ≤ hA.eigenvalues i
        · have h3 : ¬ (hA.eigenvalues i ≤ -s k) := fun h => hne_neg (le_antisymm h h2)
          simp [h1, h2, h3]
        · have h3 : hA.eigenvalues i ≤ -s k := le_of_not_ge h2
          simp [h1, h2, h3]
    have hsub1 : energy W (saDilation (rectOddFn C (fOf (s k)))) =
        energy W (hermFn A hA (fun t => if s k ≤ t then 1 else 0) +
          hermFn A hA (fun t => if -s k ≤ t then 1 else 0)) := by
      rw [hdil]
      unfold energy; congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hc : W r * (hermFn A hA (fun t => if s k ≤ t then 1 else 0) +
            hermFn A hA (fun t => if -s k ≤ t then 1 else 0) - 1) -
          (hermFn A hA (fun t => if s k ≤ t then 1 else 0) +
            hermFn A hA (fun t => if -s k ≤ t then 1 else 0) - 1) * W r =
          W r * (hermFn A hA (fun t => if s k ≤ t then 1 else 0) +
            hermFn A hA (fun t => if -s k ≤ t then 1 else 0)) -
          (hermFn A hA (fun t => if s k ≤ t then 1 else 0) +
            hermFn A hA (fun t => if -s k ≤ t then 1 else 0)) * W r := by
        rw [mul_sub, sub_mul, mul_one, one_mul]; abel
      rw [hc]
    rw [hsub1]
    exact energy_add_le W _ _
  have hdisjoint_pair : ∀ (x y : ℝ), |x| ∈ S → |y| ∈ S →
      (∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0)) +
      (∑ k : Fin m, w k * (if (-s k ≤ x) ≠ (-s k ≤ y) then (1 : ℝ) else 0)) ≤ |x - y| := by
    intro x y hxS hyS
    have hpos_only : ∀ z : ℝ, z ≤ 0 → ∀ k : Fin m, ¬ (s k ≤ z) := fun z hz k h => by
      linarith [ha, (hs k).1]
    have hneg_only : ∀ z : ℝ, 0 ≤ z → ∀ k : Fin m, -s k ≤ z := fun z hz k => by
      linarith [ha, (hs k).1]
    have hflip : ∀ k : Fin m, ((-s k ≤ x) ≠ (-s k ≤ y)) ↔ ((s k ≤ -x) ≠ (s k ≤ -y)) := by
      intro k
      have hxne : x ≠ -s k := fun h => (hs k).2.2 (by
        have : |x| = s k := by rw [h, abs_neg, abs_of_pos (lt_trans ha (hs k).1)]
        rwa [← this])
      have hyne : y ≠ -s k := fun h => (hs k).2.2 (by
        have : |y| = s k := by rw [h, abs_neg, abs_of_pos (lt_trans ha (hs k).1)]
        rwa [← this])
      have h1 : (-s k ≤ x) ↔ ¬ (s k ≤ -x) := by
        constructor
        · intro h h'; exact hxne (by linarith)
        · intro h; linarith [not_le.1 h]
      have h2 : (-s k ≤ y) ↔ ¬ (s k ≤ -y) := by
        constructor
        · intro h h'; exact hyne (by linarith)
        · intro h; linarith [not_le.1 h]
      by_cases ha1 : s k ≤ -x <;> by_cases hb1 : s k ≤ -y <;> simp [h1, h2, ha1, hb1]
    have hsum_le_nonneg : ∀ z : ℝ, 0 ≤ z → z ∈ S →
        ∑ k : Fin m, w k * (if s k ≤ z then (1 : ℝ) else 0) ≤ z := by
      intro z hz hzS
      have h1 := hpair z hzS 0 h0S_mem
      rw [sub_zero, abs_of_nonneg hz] at h1
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl fun k _ => ?_
      have h0 : ¬ (s k ≤ 0) := hpos_only 0 le_rfl k
      congr 1; by_cases hsz : s k ≤ z <;> simp [hsz, h0]
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · have h2 : ∑ k : Fin m, w k * (if (-s k ≤ x) ≠ (-s k ≤ y) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [hneg_only x hx k, hneg_only y hy k]
      rw [h2, add_zero]
      rw [abs_of_nonneg hx] at hxS; rw [abs_of_nonneg hy] at hyS
      exact hpair x hxS y hyS
    · rw [abs_of_nonneg hx] at hxS; rw [abs_of_neg hy] at hyS
      have h1 : ∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤ x := by
        have heq : ∀ k : Fin m, ((s k ≤ x) ≠ (s k ≤ y)) ↔ (s k ≤ x) := fun k => by
          simp [hpos_only y hy.le k]
        simp_rw [heq]
        exact hsum_le_nonneg x hx hxS
      have h2 : ∑ k : Fin m, w k * (if (-s k ≤ x) ≠ (-s k ≤ y) then (1 : ℝ) else 0) ≤ -y := by
        simp_rw [hflip]
        have heq : ∀ k : Fin m, ((s k ≤ -x) ≠ (s k ≤ -y)) ↔ (s k ≤ -y) := fun k => by
          simp [hpos_only (-x) (by linarith) k]
        simp_rw [heq]
        exact hsum_le_nonneg (-y) (by linarith) hyS
      rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]; linarith
    · rw [abs_of_neg hx] at hxS; rw [abs_of_nonneg hy] at hyS
      have h1 : ∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤ y := by
        have heq : ∀ k : Fin m, ((s k ≤ x) ≠ (s k ≤ y)) ↔ (s k ≤ y) := fun k => by
          simp [hpos_only x hx.le k]
        simp_rw [heq]
        exact hsum_le_nonneg y hy hyS
      have h2 : ∑ k : Fin m, w k * (if (-s k ≤ x) ≠ (-s k ≤ y) then (1 : ℝ) else 0) ≤ -x := by
        simp_rw [hflip]
        have heq : ∀ k : Fin m, ((s k ≤ -x) ≠ (s k ≤ -y)) ↔ (s k ≤ -x) := fun k => by
          simp [hpos_only (-y) (by linarith) k]
        simp_rw [heq]
        exact hsum_le_nonneg (-x) (by linarith) hxS
      rw [abs_of_neg (by linarith : x - y < 0)]; linarith
    · have h1 : ∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [hpos_only x hx.le k, hpos_only y hy.le k]
      rw [h1, zero_add]
      simp_rw [hflip]
      rw [abs_of_neg hx] at hxS; rw [abs_of_neg hy] at hyS
      have h2 := hpair (-x) hxS (-y) hyS
      rwa [show -x - -y = -(x - y) by ring, abs_neg] at h2
  have havg_W : ∑ k : Fin m, w k * energy W (saDilation (rectOddFn C (fOf (s k)))) ≤
      Real.sqrt (energy W A) := by
    have hE_ind : ∀ (r : ℝ), energy W (hermFn A hA (fun t => if r ≤ t then 1 else 0)) =
        ∑ i, ∑ j, cW i j * (if (r ≤ hA.eigenvalues i) ≠ (r ≤ hA.eigenvalues j) then (1 : ℝ) else 0) := by
      intro r; rw [energy_hermFn_formula hW hA]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1; by_cases hi : r ≤ hA.eigenvalues i <;> by_cases hj : r ≤ hA.eigenvalues j <;> simp [hi, hj]
    calc ∑ k : Fin m, w k * energy W (saDilation (rectOddFn C (fOf (s k))))
        ≤ ∑ k : Fin m, w k * (2 * energy W (hermFn A hA (fun t => if s k ≤ t then 1 else 0)) +
            2 * energy W (hermFn A hA (fun t => if -s k ≤ t then 1 else 0))) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hYk_le k) (hw_pos k).le
      _ = 2 * ∑ i, ∑ j, cW i j *
            ((∑ k : Fin m, w k * (if (s k ≤ hA.eigenvalues i) ≠ (s k ≤ hA.eigenvalues j) then (1 : ℝ) else 0)) +
             (∑ k : Fin m, w k * (if (-s k ≤ hA.eigenvalues i) ≠ (-s k ≤ hA.eigenvalues j) then (1 : ℝ) else 0))) := by
          have hswap : ∀ (P : Fin m → (α ⊕ β) → (α ⊕ β) → Prop) [∀ k i j, Decidable (P k i j)],
              ∑ k : Fin m, w k * ∑ i, ∑ j, cW i j * (if P k i j then (1 : ℝ) else 0) =
              ∑ i, ∑ j, cW i j * ∑ k : Fin m, w k * (if P k i j then (1 : ℝ) else 0) := by
            intro P _
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
          have hsplit : ∑ k : Fin m, w k * (2 * energy W (hermFn A hA (fun t => if s k ≤ t then 1 else 0)) +
              2 * energy W (hermFn A hA (fun t => if -s k ≤ t then 1 else 0))) =
              2 * (∑ k : Fin m, w k * energy W (hermFn A hA (fun t => if s k ≤ t then 1 else 0))) +
              2 * (∑ k : Fin m, w k * energy W (hermFn A hA (fun t => if -s k ≤ t then 1 else 0))) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hsplit, ← mul_add]
          congr 1
          simp_rw [hE_ind]
          rw [hswap, hswap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * ∑ i, ∑ j, cW i j * |hA.eigenvalues i - hA.eigenvalues j| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left
            (hdisjoint_pair _ _
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
            (hcW_nn i j)
      _ ≤ 2 * (Real.sqrt (∑ i, ∑ j, cW i j) * Real.sqrt (energy W A)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [hEA]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((α ⊕ β) × (α ⊕ β)))
            (fun p => Real.sqrt (cW p.1 p.2))
            (fun p => Real.sqrt (cW p.1 p.2) * |hA.eigenvalues p.1 - hA.eigenvalues p.2|)
          have hlhs : (∑ p : (α ⊕ β) × (α ⊕ β), Real.sqrt (cW p.1 p.2) *
              (Real.sqrt (cW p.1 p.2) * |hA.eigenvalues p.1 - hA.eigenvalues p.2|)) =
              ∑ i, ∑ j, cW i j * |hA.eigenvalues i - hA.eigenvalues j| := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [← mul_assoc, Real.mul_self_sqrt (hcW_nn i j)]
          have hr1 : (∑ p : (α ⊕ β) × (α ⊕ β), Real.sqrt (cW p.1 p.2) ^ 2) = ∑ i, ∑ j, cW i j := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Real.sq_sqrt (hcW_nn i j)
          have hr2 : (∑ p : (α ⊕ β) × (α ⊕ β), (Real.sqrt (cW p.1 p.2) *
              |hA.eigenvalues p.1 - hA.eigenvalues p.2|) ^ 2) =
              ∑ i, ∑ j, cW i j * (hA.eigenvalues i - hA.eigenvalues j) ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [mul_pow, Real.sq_sqrt (hcW_nn i j), sq_abs]
          rw [hlhs, hr1, hr2] at hcs
          have hsum_nn : 0 ≤ ∑ i, ∑ j, cW i j * |hA.eigenvalues i - hA.eigenvalues j| :=
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
              mul_nonneg (hcW_nn i j) (abs_nonneg _)
          have hsq := Real.sqrt_le_sqrt hcs
          rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun j _ => hcW_nn i j)] at hsq
          exact hsq
      _ = Real.sqrt (energy W A) := by
          rw [hcW_sum, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num]; ring
  -- Rescale `energy W` back to `interDefect u v`!
  let ρ : ℝ := 2 * (Fintype.card α : ℝ) / (Fintype.card (α ⊕ β) : ℝ)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_inv_le : 1 / ρ ≤ 2 := by
    dsimp only [ρ]
    rw [one_div_div, div_le_iff₀ (by positivity)]
    have hcard_le : (Fintype.card (α ⊕ β) : ℝ) ≤ 4 * (Fintype.card α : ℝ) := by
      rw [Fintype.card_sum]; push_cast
      have hdim' : (Fintype.card β : ℝ) ≤ 3 * (Fintype.card α : ℝ) := by exact_mod_cast hdim
      linarith
    linarith
  have havg_I : ∑ k : Fin m, w k * interDefect u v (rectOddFn C (fOf (s k))) ≤
      2 * Real.sqrt (interDefect u v C) := by
    have h1 : ρ * ∑ k : Fin m, w k * interDefect u v (rectOddFn C (fOf (s k))) ≤
        Real.sqrt (ρ * interDefect u v C) := by
      rw [Finset.mul_sum]
      calc ∑ k : Fin m, ρ * (w k * interDefect u v (rectOddFn C (fOf (s k))))
          = ∑ k : Fin m, w k * energy W (saDilation (rectOddFn C (fOf (s k)))) := by
            refine Finset.sum_congr rfl fun k _ => by rw [henergy_dil]; ring
        _ ≤ Real.sqrt (energy W A) := havg_W
        _ = Real.sqrt (ρ * interDefect u v C) := by rw [henergy_dil]
    rw [Real.sqrt_mul hρ_pos.le] at h1
    have hdiv : ∑ k : Fin m, w k * interDefect u v (rectOddFn C (fOf (s k))) ≤
        Real.sqrt (1 / ρ) * Real.sqrt (interDefect u v C) := by
      have hsq : Real.sqrt ρ * Real.sqrt (1 / ρ) = 1 := by
        rw [← Real.sqrt_mul hρ_pos.le, mul_one_div_cancel hρ_pos.ne', Real.sqrt_one]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / ρ)
      have hl : (1 / ρ) * (ρ * ∑ k : Fin m, w k * interDefect u v (rectOddFn C (fOf (s k)))) =
          ∑ k : Fin m, w k * interDefect u v (rectOddFn C (fOf (s k))) := by
        field_simp [hρ_pos.ne']
      have hr : (1 / ρ) * (Real.sqrt ρ * Real.sqrt (interDefect u v C)) =
          Real.sqrt (1 / ρ) * Real.sqrt (interDefect u v C) := by
        rw [← mul_assoc]
        congr 1
        have h3 : (1 / ρ) * Real.sqrt ρ = Real.sqrt (1 / ρ) := by
          calc (1 / ρ) * Real.sqrt ρ
              = (Real.sqrt (1 / ρ) * Real.sqrt (1 / ρ)) * Real.sqrt ρ := by
                rw [Real.mul_self_sqrt (by positivity)]
            _ = Real.sqrt (1 / ρ) * (Real.sqrt ρ * Real.sqrt (1 / ρ)) := by ring
            _ = Real.sqrt (1 / ρ) := by rw [hsq, mul_one]
        exact h3
      rwa [hl, hr] at h2
    have hsqrt_le : Real.sqrt (1 / ρ) ≤ 2 := by
      calc Real.sqrt (1 / ρ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by norm_num
    exact hdiv.trans (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨k0, _, hk0⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin m => interDefect u v (rectOddFn C (fOf (s k)))) hne
  refine ⟨s k0, ⟨(hs k0).1, (hs k0).2.1⟩, ?_, ?_⟩
  · change (rectOddFn C (fOf (s k0)))ᴴ * rectOddFn C (fOf (s k0)) = _
    rw [rectOddFn_conjTranspose_mul_self]
    refine hermFn_congr _ _ fun i => ?_
    have hsk_pos : 0 < s k0 := lt_trans ha (hs k0).1
    have hnn : 0 ≤ (posSemidef_conjTranspose_mul_self C).isHermitian.eigenvalues i :=
      (posSemidef_conjTranspose_mul_self C).isHermitian.posSemidef_iff_eigenvalues_nonneg.1
        (posSemidef_conjTranspose_mul_self C) i
    set ev := (posSemidef_conjTranspose_mul_self C).isHermitian.eigenvalues i
    by_cases hsq : s k0 ^ 2 ≤ ev
    · have hpos : 0 < ev := lt_of_lt_of_le (sq_pos_of_pos hsk_pos) hsq
      have hrt : s k0 ≤ Real.sqrt ev := by
        rw [← Real.sqrt_sq hsk_pos.le]; exact Real.sqrt_le_sqrt hsq
      simp [fOf, hpos, hsq, hrt]
    · by_cases hpos : 0 < ev
      · have hrt1 : ¬ (s k0 ≤ Real.sqrt ev) := fun h => by
          have := pow_le_pow_left₀ hsk_pos.le h 2
          rw [Real.sq_sqrt hpos.le] at this; exact hsq this
        have hrt2 : ¬ (Real.sqrt ev ≤ -s k0) := by linarith [Real.sqrt_nonneg ev]
        simp [fOf, hpos, hsq, hrt1, hrt2]
      · have hrt0 : Real.sqrt ev = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.1 hpos)
        simp [fOf, hsq, hrt0, not_le.2 hsk_pos, not_le.2 (neg_lt_zero.2 hsk_pos)]
  · have hmin : a * interDefect u v (rectOddFn C (fOf (s k0))) ≤
        2 * Real.sqrt (interDefect u v C) := by
      have ha_eq : 2 * a - a = a := by ring
      calc a * interDefect u v (rectOddFn C (fOf (s k0)))
          = (∑ k : Fin m, w k) * interDefect u v (rectOddFn C (fOf (s k0))) := by
            rw [hw_sum, ha_eq]
        _ = ∑ k : Fin m, w k * interDefect u v (rectOddFn C (fOf (s k0))) := Finset.sum_mul _ _ _
        _ ≤ ∑ k : Fin m, w k * interDefect u v (rectOddFn C (fOf (s k))) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk0 k (Finset.mem_univ k)) (hw_pos k).le
        _ ≤ 2 * Real.sqrt (interDefect u v C) := havg_I
    rwa [le_div_iff₀ ha, mul_comm]


/- ### Section 3: Proof of H3 (Alekseev-Liu-Thom Lemma 3.4 `pov:selection` + Prop 3.5 `pov:rounding`) -/

/-- Any natural `k ≤ ∑ i ∈ s, cap i` can be distributed as `take i ≤ cap i` summing to `k`. -/
lemma finset_split_nat {ι : Type*} [DecidableEq ι] (s : Finset ι) (cap : ι → ℕ) :
    ∀ k : ℕ, k ≤ ∑ i ∈ s, cap i → ∃ take : ι → ℕ, (∀ i ∈ s, take i ≤ cap i) ∧ ∑ i ∈ s, take i = k := by
  induction s using Finset.induction_on with
  | empty =>
    intro k hk; simp at hk; subst hk
    exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a t ha ih =>
    intro k hk
    rw [Finset.sum_insert ha] at hk
    let ta := min k (cap a)
    have hrem : k - ta ≤ ∑ i ∈ t, cap i := by omega
    obtain ⟨take', hle', hsum'⟩ := ih (k - ta) hrem
    refine ⟨Function.update take' a ta, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hit
      · simp [ta]
      · have hne : i ≠ a := fun h => ha (h ▸ hit)
        rw [Function.update_of_ne hne]; exact hle' i hit
    · rw [Finset.sum_insert ha, Function.update_self]
      have hsub : ∑ i ∈ t, Function.update take' a ta i = ∑ i ∈ t, take' i :=
        Finset.sum_congr rfl fun i hit => Function.update_of_ne (fun h => ha (by rwa [← h])) _ _
      rw [hsub, hsum']; omega

/-- Every projection `R` has a subprojection `F ≤ R` of any prescribed rank `r ≤ projRank R`. -/
lemma proj_sub_of_rank {α : Type*} [Fintype α] [DecidableEq α]
    {R : Matrix α α ℂ} (hR : IsProj R) {r : ℕ} (hr : r ≤ projRank R hR) :
    ∃ F : Matrix α α ℂ, ∃ hF : IsProj F, F * R = F ∧ projRank F hF = r := by
  classical
  let hRh := hR.isHermitian
  let U := (hRh.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hRh.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hRh.eigenvectorUnitary.2
  have heig01 : ∀ j, hRh.eigenvalues j = 0 ∨ hRh.eigenvalues j = 1 := fun j => by
    have hsq : hermFn R hRh (fun t => t * t) = hermFn R hRh id := by
      have hid : hermFn R hRh (fun t => t) = R := hermFn_id R hRh
      rw [← hermFn_mul, hid, hermFn_id, hR.2]
    have hdiag : Matrix.diagonal (fun k => ((hRh.eigenvalues k * hRh.eigenvalues k : ℝ) : ℂ)) =
        Matrix.diagonal (fun k => ((hRh.eigenvalues k : ℝ) : ℂ)) := by
      have h1 := congrArg (fun M => star U * M * U) hsq
      unfold hermFn at h1
      simp only [U, Matrix.mul_assoc] at h1
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one] at h1
      exact h1
    have hj : hRh.eigenvalues j * hRh.eigenvalues j = hRh.eigenvalues j :=
      Complex.ofReal_injective (by simpa [← Complex.ofReal_mul] using congrFun (congrFun hdiag j) j)
    have : hRh.eigenvalues j * (hRh.eigenvalues j - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  let S : Finset α := Finset.univ.filter (fun j => hRh.eigenvalues j = 1)
  have hR_diag : R = U * Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) * star U := by
    have hid := (hermFn_id R hRh).symm
    conv_lhs => rw [hid]
    unfold hermFn
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, id, S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases heig01 i with h | h <;> simp [h]
    · simp [Matrix.diagonal_apply_ne, hij]
  have hS_card : S.card = projRank R hR := by
    have htr : (R.trace).re = (S.card : ℝ) := by
      have h1 := hermFn_re_trace R hRh id
      rw [hermFn_id] at h1
      rw [h1]
      calc ∑ j : α, hRh.eigenvalues j = ∑ j : α, (if j ∈ S then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases heig01 j with h | h <;> simp [h]
        _ = (S.card : ℝ) := by simp
    rw [← projRank_cast hR] at htr
    exact_mod_cast htr.symm
  obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq (hS_card.symm ▸ hr)
  let D_T : Matrix α α ℂ := Matrix.diagonal (fun j => if j ∈ T then (1 : ℂ) else 0)
  let D_S : Matrix α α ℂ := Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0)
  let F := U * D_T * star U
  have hDT_sa : star D_T = D_T := by
    change D_Tᴴ = D_T; ext i j
    by_cases h : i = j
    · subst h; simp only [D_T, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
    · simp [D_T, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hDT_sq : D_T * D_T = D_T := by
    ext i j; simp only [D_T, Matrix.diagonal_mul_diagonal]
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
    · simp [Matrix.diagonal_apply_ne, h]
  have hDT_DS : D_T * D_S = D_T := by
    ext i j; simp only [D_T, D_S, Matrix.diagonal_mul_diagonal]
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]
      by_cases hi : i ∈ T
      · simp [hi, hTS hi]
      · simp [hi]
    · simp [Matrix.diagonal_apply_ne, h]
  have hF : IsProj F := by
    refine ⟨?_, ?_⟩
    · dsimp only [F]; rw [star_mul, star_mul, star_star, hDT_sa, Matrix.mul_assoc]
    · dsimp only [F]
      calc U * D_T * star U * (U * D_T * star U) = U * D_T * (star U * U) * D_T * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D_T * D_T) * star U := by rw [hU1, mul_one]; simp only [Matrix.mul_assoc]
        _ = U * D_T * star U := by rw [hDT_sq]
  have hFR : F * R = F := by
    rw [hR_diag]; dsimp only [F]
    calc U * D_T * star U * (U * D_S * star U) = U * D_T * (star U * U) * D_S * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D_T * D_S) * star U := by rw [hU1, mul_one]; simp only [Matrix.mul_assoc]
      _ = U * D_T * star U := by rw [hDT_DS]
  have hF_rank : projRank F hF = r := by
    have htr : (F.trace).re = (T.card : ℝ) := by
      dsimp only [F]
      rw [Matrix.trace_mul_comm (U * D_T) (star U), ← Matrix.mul_assoc (star U) U D_T, hU1, one_mul,
        Matrix.trace_diagonal, Complex.re_sum]
      calc ∑ j : α, ((if j ∈ T then (1 : ℂ) else 0)).re = ∑ j : α, (if j ∈ T then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        _ = (T.card : ℝ) := by simp
    rw [← projRank_cast hF, hT_card] at htr
    exact_mod_cast htr
  exact ⟨F, hF, hFR, hF_rank⟩

/-- Orthonormal frame `J : Fin d × Fin (projRank q)` with `Jᴴ * J = 1` and `J * Jᴴ = q`. -/
lemma proj_orthonormal_frame {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} (hq : IsProj q) :
    ∃ J : Matrix (Fin d) (Fin (projRank q hq)) ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = q := by
  classical
  let hqh := hq.isHermitian
  let U := (hqh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU1 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hqh.eigenvectorUnitary.2
  have heig01 : ∀ j, hqh.eigenvalues j = 0 ∨ hqh.eigenvalues j = 1 := fun j => by
    have hsq : hermFn q hqh (fun t => t * t) = hermFn q hqh id := by
      have hid : hermFn q hqh (fun t => t) = q := hermFn_id q hqh
      rw [← hermFn_mul, hid, hermFn_id, hq.2]
    have hdiag : Matrix.diagonal (fun k => ((hqh.eigenvalues k * hqh.eigenvalues k : ℝ) : ℂ)) =
        Matrix.diagonal (fun k => ((hqh.eigenvalues k : ℝ) : ℂ)) := by
      have h1 := congrArg (fun M => star U * M * U) hsq
      unfold hermFn at h1
      simp only [U, Matrix.mul_assoc] at h1
      have hU1' : star U * U = 1 := hU1
      rw [← Matrix.mul_assoc (star U) U, hU1', Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mul_assoc (star U) U, hU1', Matrix.one_mul, Matrix.mul_one] at h1
      exact h1
    have hj : hqh.eigenvalues j * hqh.eigenvalues j = hqh.eigenvalues j :=
      Complex.ofReal_injective (by simpa [← Complex.ofReal_mul] using congrFun (congrFun hdiag j) j)
    have : hqh.eigenvalues j * (hqh.eigenvalues j - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  let S : Finset (Fin d) := Finset.univ.filter (fun j => hqh.eigenvalues j = 1)
  have hS_card : Fintype.card {j : Fin d // j ∈ S} = projRank q hq := by
    rw [Fintype.card_coe]
    have htr : (q.trace).re = (S.card : ℝ) := by
      have h1 := hermFn_re_trace q hqh id
      rw [hermFn_id] at h1
      rw [h1]
      calc ∑ j : Fin d, hqh.eigenvalues j = ∑ j : Fin d, (if j ∈ S then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases heig01 j with h | h <;> simp [h]
        _ = (S.card : ℝ) := by simp
    rw [← projRank_cast hq] at htr
    exact_mod_cast htr.symm
  let eqv : Fin (projRank q hq) ≃ {j : Fin d // j ∈ S} := (Fintype.equivFinOfCardEq hS_card).symm
  let J : Matrix (Fin d) (Fin (projRank q hq)) ℂ := fun r c => U r (eqv c).1
  refine ⟨J, ?_, ?_⟩
  · ext c1 c2
    have h1 := congrFun (congrFun hU1 (eqv c1).1) (eqv c2).1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 ⊢
    dsimp only [J]
    rw [h1]
    by_cases h : c1 = c2
    · subst h; simp
    · have hne : (eqv c1).1 ≠ (eqv c2).1 := fun heq => h (eqv.injective (Subtype.ext heq))
      simp [h, hne]
  · have hq_diag : q = U * Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) * Uᴴ := by
      have hid := (hermFn_id q hqh).symm
      conv_lhs => rw [hid]
      unfold hermFn; rw [Matrix.star_eq_conjTranspose]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, id, S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases heig01 i with h | h <;> simp [h]
      · simp [Matrix.diagonal_apply_ne, hij]
    conv_rhs => rw [hq_diag]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.mul_diagonal]
    dsimp only [J]
    have hsum1 : ∑ k : Fin (projRank q hq), U r (eqv k).1 * star (U c (eqv k).1) =
        ∑ x : {j : Fin d // j ∈ S}, U r x.1 * star (U c x.1) :=
      Fintype.sum_equiv eqv _ _ fun _ => rfl
    rw [hsum1, Finset.univ_eq_attach, Finset.sum_attach (f := fun j : Fin d => U r j * star (U c j))]
    calc ∑ j ∈ S, U r j * star (U c j)
        = ∑ j : Fin d, if j ∈ S then U r j * star (U c j) else 0 := by simp
      _ = ∑ j : Fin d, U r j * (if j ∈ S then (1 : ℂ) else 0) * star (U c j) :=
            Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- Exact 1D discrete summation by parts on the `2N` midpoint grid of `[-1, 1]`. -/
lemma summation_by_parts_midpoints (N : ℕ) (hN : 0 < N) (g : Fin (2 * N) → ℝ) :
    let w : ℕ → ℝ := fun r => 1 - (-1 + (r : ℝ) / (N : ℝ)) ^ 2
    let x : Fin (2 * N) → ℝ := fun k => -1 + ((k.1 : ℝ) + 1 / 2) / (N : ℝ)
    ∑ k : Fin (2 * N), (if hk : k.1 + 1 < 2 * N then w (k.1 + 1) * (g ⟨k.1 + 1, hk⟩ - g k) else 0) =
      (2 / (N : ℝ)) * ∑ k : Fin (2 * N), x k * g k := by
  intro w x
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let G : ℕ → ℝ := fun r => if hr : r < 2 * N then g ⟨r, hr⟩ else 0
  have hind : ∀ n : ℕ, ∑ r ∈ Finset.range n, (w r - w (r + 1)) * G r =
      w 0 * G 0 - w n * G n + ∑ r ∈ Finset.range n, w (r + 1) * (G (r + 1) - G r) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have h2N := hind (2 * N)
  have hw0 : w 0 = 0 := by dsimp only [w]; norm_num
  have hw2N : w (2 * N) = 0 := by
    dsimp only [w]; push_cast; field_simp [hN'.ne']; ring
  rw [hw0, hw2N, zero_mul, zero_mul, sub_zero, zero_add] at h2N
  have hLHS : ∑ r ∈ Finset.range (2 * N), w (r + 1) * (G (r + 1) - G r) =
      ∑ k : Fin (2 * N), (if hk : k.1 + 1 < 2 * N then w (k.1 + 1) * (g ⟨k.1 + 1, hk⟩ - g k) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [G]
    by_cases hk : k.1 + 1 < 2 * N
    · rw [dif_pos hk, dif_pos k.2, dif_pos hk]
    · have hk_eq : k.1 + 1 = 2 * N := by omega
      rw [dif_neg hk, dif_neg hk, hk_eq, hw2N, zero_mul]
  have hRHS : ∑ r ∈ Finset.range (2 * N), (w r - w (r + 1)) * G r =
      (2 / (N : ℝ)) * ∑ k : Fin (2 * N), x k * g k := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [G]; rw [dif_pos k.2]
    have hdiff : w k.1 - w (k.1 + 1) = (2 / (N : ℝ)) * x k := by
      dsimp only [w, x]; push_cast; field_simp [hN'.ne']; ring
    rw [hdiff]; ring
  linarith

set_option maxHeartbeats 1200000 in
/-- Alekseev-Liu-Thom Lemma 3.4 (`pov:selection`), zero-calculus proof via discrete midpoint grid. -/
lemma lemma_selection {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty ι]
    (hdim : Fintype.card β ≤ 3 * Fintype.card α)
    {u : ι → Matrix α α ℂ} (hu : ∀ r, u r ∈ Matrix.unitaryGroup α ℂ)
    {v : ι → Matrix β β ℂ} (hv : ∀ r, v r ∈ Matrix.unitaryGroup β ℂ)
    {m : ℕ} (E : Fin m → Matrix β β ℂ)
    (hE : ∀ i, IsProj (E i))
    (hE_orth : ∀ i j, i ≠ j → E i * E j = 0)
    (hE_sum : ∑ i : Fin m, E i = 1)
    (hEv : ∀ r i, v r * E i = E i * v r)
    (Y : Matrix β α ℂ) (hY : IsProj (Yᴴ * Y))
    {t : ℝ} (ht : 1 ≤ t) :
    ∃ Z : Matrix β α ℂ,
      Zᴴ * Z = Yᴴ * Y ∧
      (∀ i : Fin m, (Z * Zᴴ) * E i = E i * (Z * Zᴴ)) ∧
      interDefect u v Z ≤ 2 * Real.exp (4 * t) * interDefect u v Y + 88 / Real.sqrt t := by
  classical
  have hd : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have ht_pos : 0 < t := by linarith
  let P := Yᴴ * Y
  have hYP : Y * P = Y := by
    have h0 : ss (Y * (1 - P)) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hY.one_sub.conjTranspose_eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ Y, show Yᴴ * Y = P from rfl,
        ← Matrix.mul_assoc (1 - P) P (1 - P)]
      have : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hY.2, sub_self]
      rw [this, zero_mul, Matrix.trace_zero, Complex.zero_re]
    have h1 := (ss_eq_zero_iff (Y * (1 - P))).1 h0
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1; exact h1.symm
  -- Step 1: Scaling map expA s, M s = expA s * Y, polar part Y_A s = rectOddFn (M s) g_clip, p_A s = Y_A s * (Y_A s)ᴴ
  let expA : (Fin m → ℝ) → Matrix β β ℂ := fun s =>
    ∑ i : Fin m, ((Real.exp (t * s i) : ℝ) : ℂ) • E i
  let g_clip : ℝ → ℝ := fun z => max (-1) (min 1 (Real.exp t * z))
  have hg_odd : ∀ z, g_clip (-z) = -g_clip z := fun z => by
    dsimp only [g_clip]; rw [mul_neg]
    rcases le_total (Real.exp t * z) (-1) with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num), min_eq_right (by linarith), max_eq_left h1]; norm_num
    · rcases le_total 1 (Real.exp t * z) with h2 | h2
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h2, max_eq_right (by norm_num)]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h2, max_eq_right h1]
  have hg_lip : ∀ a b, |g_clip a - g_clip b| ≤ Real.exp t * |a - b| := fun a b => by
    have h1 : |min 1 (Real.exp t * a) - min 1 (Real.exp t * b)| ≤ |Real.exp t * a - Real.exp t * b| := by
      rw [abs_le]
      have ha := (abs_le.1 (le_refl |Real.exp t * a - Real.exp t * b|)).1
      have hb := (abs_le.1 (le_refl |Real.exp t * a - Real.exp t * b|)).2
      constructor
      · have : min 1 (Real.exp t * b) - |Real.exp t * a - Real.exp t * b| ≤ min 1 (Real.exp t * a) :=
          le_min (by linarith [min_le_left 1 (Real.exp t * b), abs_nonneg (Real.exp t * a - Real.exp t * b)])
            (by linarith [min_le_right 1 (Real.exp t * b)])
        linarith
      · have : min 1 (Real.exp t * a) - |Real.exp t * a - Real.exp t * b| ≤ min 1 (Real.exp t * b) :=
          le_min (by linarith [min_le_left 1 (Real.exp t * a), abs_nonneg (Real.exp t * a - Real.exp t * b)])
            (by linarith [min_le_right 1 (Real.exp t * a)])
        linarith
    have h2 : |g_clip a - g_clip b| ≤ |min 1 (Real.exp t * a) - min 1 (Real.exp t * b)| := by
      dsimp only [g_clip]; rw [abs_le]
      have ha := (abs_le.1 (le_refl |min 1 (Real.exp t * a) - min 1 (Real.exp t * b)|)).1
      have hb := (abs_le.1 (le_refl |min 1 (Real.exp t * a) - min 1 (Real.exp t * b)|)).2
      constructor
      · have : max (-1) (min 1 (Real.exp t * b)) ≤ max (-1) (min 1 (Real.exp t * a)) + |min 1 (Real.exp t * a) - min 1 (Real.exp t * b)| :=
          max_le (by linarith [le_max_left (-1) (min 1 (Real.exp t * a)), abs_nonneg (min 1 (Real.exp t * a) - min 1 (Real.exp t * b))])
            (by linarith [le_max_right (-1) (min 1 (Real.exp t * a))])
        linarith
      · have : max (-1) (min 1 (Real.exp t * a)) ≤ max (-1) (min 1 (Real.exp t * b)) + |min 1 (Real.exp t * a) - min 1 (Real.exp t * b)| :=
          max_le (by linarith [le_max_left (-1) (min 1 (Real.exp t * b)), abs_nonneg (min 1 (Real.exp t * a) - min 1 (Real.exp t * b))])
            (by linarith [le_max_right (-1) (min 1 (Real.exp t * b))])
        linarith
    calc |g_clip a - g_clip b| ≤ |Real.exp t * a - Real.exp t * b| := h2.trans h1
      _ = |Real.exp t * (a - b)| := by ring_nf
      _ = Real.exp t * |a - b| := by rw [abs_mul, abs_of_pos (Real.exp_pos t)]
  let M : (Fin m → ℝ) → Matrix β α ℂ := fun s => expA s * Y
  let Y_A : (Fin m → ℝ) → Matrix β α ℂ := fun s => rectOddFn (M s) g_clip
  let p_A : (Fin m → ℝ) → Matrix β β ℂ := fun s => Y_A s * (Y_A s)ᴴ
  have hexpA_props : ∀ (s : Fin m → ℝ), (∀ i, |s i| ≤ 1) →
      (expA s).IsHermitian ∧
      expA s * expA s = ∑ i : Fin m, ((Real.exp (2 * t * s i) : ℝ) : ℂ) • E i ∧
      OpBound (expA s) (Real.exp t) ∧
      (expA s * expA s - ((Real.exp (-2 * t) : ℝ) : ℂ) • (1 : Matrix β β ℂ)).PosSemidef ∧
      (∀ r, v r * expA s = expA s * v r) := fun s hs => by
    have hsa : (expA s).IsHermitian := by
      change (expA s)ᴴ = expA s; dsimp only [expA]; rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hE i).conjTranspose_eq]
    have hsq : expA s * expA s = ∑ i : Fin m, ((Real.exp (2 * t * s i) : ℝ) : ℂ) • E i := by
      dsimp only [expA]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (hE i).2, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; ring
      · intro j _ hji; rw [Matrix.smul_mul, Matrix.mul_smul, hE_orth i j hji.symm, smul_zero, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hsum_psd : ∀ (c : Fin m → ℝ), (∀ i, 0 ≤ c i) → (∑ i : Fin m, ((c i : ℝ) : ℂ) • E i).PosSemidef := fun c hc => by
      have : ∀ S : Finset (Fin m), (∑ i ∈ S, ((c i : ℝ) : ℂ) • E i).PosSemidef := fun S => by
        induction S using Finset.induction_on with
        | empty => simp [Matrix.PosSemidef.zero]
        | insert a S' ha ih =>
          rw [Finset.sum_insert ha]
          exact ((hE a).posSemidef.smul (Complex.le_def.2 ⟨by simp [hc a], by simp⟩)).add ih
      exact this _
    have hup : (((Real.exp t : ℝ) : ℂ) ^ 2 • (1 : Matrix β β ℂ) - (expA s)ᴴ * expA s).PosSemidef := by
      rw [hsa.eq, hsq, ← hE_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      have hrew : ∑ i : Fin m, ((((Real.exp t : ℝ) : ℂ) ^ 2) • E i - ((Real.exp (2 * t * s i) : ℝ) : ℂ) • E i) =
          ∑ i : Fin m, (((Real.exp (2 * t) - Real.exp (2 * t * s i) : ℝ) : ℂ)) • E i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Real.exp_nat_mul, Nat.cast_ofNat]
      rw [hrew]
      exact hsum_psd _ fun i => by
        have := (abs_le.1 (hs i)).2
        linarith [Real.exp_le_exp.2 (by nlinarith : 2 * t * s i ≤ 2 * t)]
    have hlo : (expA s * expA s - ((Real.exp (-2 * t) : ℝ) : ℂ) • (1 : Matrix β β ℂ)).PosSemidef := by
      rw [hsq, ← hE_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      have hrew : ∑ i : Fin m, (((Real.exp (2 * t * s i) : ℝ) : ℂ) • E i - ((Real.exp (-2 * t) : ℝ) : ℂ) • E i) =
          ∑ i : Fin m, (((Real.exp (2 * t * s i) - Real.exp (-2 * t) : ℝ) : ℂ)) • E i := by
        refine Finset.sum_congr rfl fun i _ => by rw [← sub_smul, ← Complex.ofReal_sub]
      rw [hrew]
      exact hsum_psd _ fun i => by
        have := (abs_le.1 (hs i)).1
        linarith [Real.exp_le_exp.2 (by nlinarith : -2 * t ≤ 2 * t * s i)]
    have hcomm : ∀ r, v r * expA s = expA s * v r := fun r => by
      dsimp only [expA]; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, hEv r i]
    exact ⟨hsa, hsq, opBound_of_conjTranspose_mul_le (Real.exp_pos t).le hup, hlo, hcomm⟩
  have hYA_props : ∀ (s : Fin m → ℝ), (∀ i, |s i| ≤ 1) →
      (Y_A s)ᴴ * Y_A s = P ∧
      IsProj (p_A s) ∧
      p_A s * M s = M s ∧
      (p_A s).trace = P.trace ∧
      interDefect u v (Y_A s) ≤ Real.exp (4 * t) * interDefect u v Y := fun s hs => by
    obtain ⟨hexp_sa, _, hexp_op, hexp_lo, hexp_comm⟩ := hexpA_props s hs
    let G := (M s)ᴴ * M s
    have hG_psd : G.PosSemidef := posSemidef_conjTranspose_mul_self (M s)
    have hG_sa : G.IsHermitian := hG_psd.isHermitian
    have hGP : G * P = G := by
      dsimp only [G, M]; rw [Matrix.mul_assoc, Matrix.mul_assoc, hYP]
    have hPG : P * G = G := by
      have := congrArg Matrix.conjTranspose hGP
      rwa [Matrix.conjTranspose_mul, hY.conjTranspose_eq, hG_sa.eq] at this
    have hG_lo : (G - ((Real.exp (-2 * t) : ℝ) : ℂ) • P).PosSemidef := by
      have h1 := hexp_lo.conjTranspose_mul_mul_same Y
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
      have hGeq : Yᴴ * (expA s * expA s) * Y = G := by
        dsimp only [G, M]; rw [Matrix.conjTranspose_mul, hexp_sa.eq]; simp only [Matrix.mul_assoc]
      rwa [hGeq] at h1
    have hG_eig_gap : ∀ j, hG_sa.eigenvalues j = 0 ∨ Real.exp (-2 * t) ≤ hG_sa.eigenvalues j := fun j => by
      by_cases h0 : hG_sa.eigenvalues j = 0
      · exact Or.inl h0
      · right
        let U := (hG_sa.eigenvectorUnitary : Matrix α α ℂ)
        have hU1 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hG_sa.eigenvectorUnitary.2
        let vj : α → ℂ := fun k => U k j
        have hvj_norm : star vj ⬝ᵥ vj = 1 := by
          have h1 := congrFun (congrFun hU1 j) j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
          simpa [vj, dotProduct] using h1
        have hGv : G.mulVec vj = ((hG_sa.eigenvalues j : ℝ) : ℂ) • vj := by
          have hGU : G * U = U * Matrix.diagonal (fun k => (hG_sa.eigenvalues k : ℂ)) := by
            have hid := (hermFn_id G hG_sa).symm
            conv_lhs => rw [hid]
            unfold hermFn
            simp only [U, Matrix.mul_assoc, Unitary.star_mul_self_of_mem hG_sa.eigenvectorUnitary.2, Matrix.mul_one]
            rfl
          ext k
          have h1 := congrFun (congrFun hGU k) j
          rw [Matrix.mul_diagonal] at h1
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, vj, mul_comm] using h1
        have hPv : P.mulVec vj = vj := by
          have h1 : P.mulVec (G.mulVec vj) = G.mulVec vj := by rw [Matrix.mulVec_mulVec, hPG]
          rw [hGv, Matrix.mulVec_smul] at h1
          have hne : ((hG_sa.eigenvalues j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
          exact smul_right_injective (α → ℂ) hne h1
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hG_lo).2 vj
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hGv, hPv, dotProduct_sub, dotProduct_smul, dotProduct_smul,
          hvj_norm, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hq
        have hre := (Complex.le_def.1 hq).1
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith
    have hG_supp : hermFn G hG_sa (fun lam => if 0 < lam then 1 else 0) = P := by
      let Q := hermFn G hG_sa (fun lam => if 0 < lam then 1 else 0)
      have hQ : IsProj Q := IsProj.hermFn_indicator G hG_sa (fun lam => 0 < lam)
      have hQP : Q * P = Q := by
        let Ginv := hermFn G hG_sa (fun lam => if 0 < lam then lam⁻¹ else 0)
        have hQ_fac : Q = Ginv * G := by
          dsimp only [Q, Ginv]; conv_rhs => arg 2; rw [← hermFn_id G hG_sa]
          rw [hermFn_mul]; refine hermFn_congr G hG_sa fun j => ?_
          dsimp only [id]; split_ifs with h
          · exact (inv_mul_cancel₀ h.ne').symm
          · simp
        rw [hQ_fac, Matrix.mul_assoc, hGP]
      have h1Q_G : (1 - Q) * G * (1 - Q) = 0 := by
        have h1 : (1 - Q) * G = 0 := by
          dsimp only [Q]; rw [← hermFn_one G hG_sa, hermFn_sub]
          conv_lhs => arg 2; rw [← hermFn_id G hG_sa]
          rw [hermFn_mul]
          calc hermFn G hG_sa (fun t => (1 - if 0 < t then 1 else 0) * id t) = hermFn G hG_sa (fun _ => 0) :=
                hermFn_congr G hG_sa fun j => by
                  dsimp only [id]; have hj := hG_sa.posSemidef_iff_eigenvalues_nonneg.1 hG_psd j
                  split_ifs with h
                  · ring
                  · have : hG_sa.eigenvalues j = 0 := le_antisymm (le_of_not_gt h) hj; simp [this]
            _ = 0 := by rw [hermFn_const]; simp
        rw [h1, zero_mul]
      have h1Q_P : (1 - Q) * P * (1 - Q) = 0 := by
        have h1 := hG_lo.conjTranspose_mul_mul_same (1 - Q)
        rw [hQ.one_sub.conjTranspose_eq, Matrix.mul_sub (1 - Q) G, Matrix.sub_mul _ _ (1 - Q),
          Matrix.mul_smul, Matrix.smul_mul, h1Q_G, zero_sub] at h1
        have htr := posSemidef_re_trace_nonneg h1
        rw [Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, Complex.neg_re, Complex.re_ofReal_mul] at htr
        have hss0 : ss (P * (1 - Q)) = 0 := by
          have htr_ss : (((1 - Q) * P * (1 - Q)).trace).re = ss (P * (1 - Q)) := by
            rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hY.conjTranspose_eq, hQ.one_sub.conjTranspose_eq]
            congr 2
            calc (1 - Q) * P * (1 - Q) = (1 - Q) * (P * P) * (1 - Q) := by rw [hY.2]
              _ = (1 - Q) * P * (P * (1 - Q)) := by simp only [Matrix.mul_assoc]
          rw [htr_ss] at htr
          have hnn := ss_nonneg (P * (1 - Q))
          have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
          nlinarith
        have hP1Q := (ss_eq_zero_iff (P * (1 - Q))).1 hss0
        rw [Matrix.mul_assoc, hP1Q, mul_zero]
      have hP_le_Q : P * Q = P := by
        have hss0 : ss (P * (1 - Q)) = 0 := by
          rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hY.conjTranspose_eq, hQ.one_sub.conjTranspose_eq]
          have : (1 - Q) * P * (P * (1 - Q)) = (1 - Q) * P * (1 - Q) := by
            rw [Matrix.mul_assoc (1 - Q) P (P * (1 - Q)), ← Matrix.mul_assoc P P (1 - Q), hY.2, ← Matrix.mul_assoc]
          rw [this, h1Q_P, Matrix.trace_zero, Complex.zero_re]
        have h1 := (ss_eq_zero_iff (P * (1 - Q))).1 hss0
        rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
      calc Q = Q * P := hQP.symm
        _ = (P * Q)ᴴ := by rw [Matrix.conjTranspose_mul, hQ.conjTranspose_eq, hY.conjTranspose_eq]
        _ = P := by rw [hP_le_Q, hY.conjTranspose_eq]
    have hYA_init : (Y_A s)ᴴ * Y_A s = P := by
      dsimp only [Y_A]; rw [rectOddFn_conjTranspose_mul_self]
      rw [← hG_supp]
      refine hermFn_congr G hG_sa fun j => ?_
      rcases hG_eig_gap j with h0 | hlo
      · simp [h0]
      · have hpos : 0 < hG_sa.eigenvalues j := lt_of_lt_of_le (Real.exp_pos _) hlo
        have hrt : Real.exp (-t) ≤ Real.sqrt (hG_sa.eigenvalues j) := by
          have h1 := Real.sqrt_le_sqrt hlo
          have h2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
          rwa [h2, Real.sqrt_sq (Real.exp_pos _).le] at h1
        have hmul1 : 1 ≤ Real.exp t * Real.sqrt (hG_sa.eigenvalues j) := by
          have := mul_le_mul_of_nonneg_left hrt (Real.exp_pos t).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        simp only [hpos, ↓reduceIte, g_clip, min_eq_left hmul1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), one_pow]
    have hpA_proj : IsProj (p_A s) := by
      refine ⟨by dsimp only [p_A]; change (Y_A s * (Y_A s)ᴴ)ᴴ = _; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], ?_⟩
      dsimp only [p_A]
      have hYA_P : Y_A s * P = Y_A s := by
        have h0 : ss (Y_A s * (1 - P)) = 0 := by
          rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hY.one_sub.conjTranspose_eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc (Y_A s)ᴴ (Y_A s), hYA_init, ← Matrix.mul_assoc (1 - P) P (1 - P)]
          have : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hY.2, sub_self]
          rw [this, zero_mul, Matrix.trace_zero, Complex.zero_re]
        have h1 := (ss_eq_zero_iff (Y_A s * (1 - P))).1 h0
        rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1; exact h1.symm
      calc Y_A s * (Y_A s)ᴴ * (Y_A s * (Y_A s)ᴴ) = Y_A s * ((Y_A s)ᴴ * Y_A s) * (Y_A s)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (Y_A s * P) * (Y_A s)ᴴ := by rw [hYA_init]
        _ = Y_A s * (Y_A s)ᴴ := by rw [hYA_P]
    have hpA_M : p_A s * M s = M s := by
      let Gi := hermFn G hG_sa (fun lam => if 0 < lam then (Real.sqrt lam)⁻¹ else 0)
      have hYA_eq : Y_A s = M s * Gi := by
        dsimp only [Y_A, rectOddFn, Gi]; congr 1
        refine hermFn_congr G hG_sa fun j => ?_
        rcases hG_eig_gap j with h0 | hlo
        · simp [h0]
        · have hpos : 0 < hG_sa.eigenvalues j := lt_of_lt_of_le (Real.exp_pos _) hlo
          have hrt : Real.exp (-t) ≤ Real.sqrt (hG_sa.eigenvalues j) := by
            have h1 := Real.sqrt_le_sqrt hlo
            have h2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
            rwa [h2, Real.sqrt_sq (Real.exp_pos _).le] at h1
          have hmul1 : 1 ≤ Real.exp t * Real.sqrt (hG_sa.eigenvalues j) := by
            have := mul_le_mul_of_nonneg_left hrt (Real.exp_pos t).le
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          simp [hpos, g_clip, min_eq_left hmul1, one_div]
      have hGi_sq : Gi * Gi * G = P := by
        rw [← hG_supp]; dsimp only [Gi]
        conv_lhs => arg 2; rw [← hermFn_id G hG_sa]
        rw [hermFn_mul, hermFn_mul]
        refine hermFn_congr G hG_sa fun j => ?_
        dsimp only [id]; split_ifs with h
        · rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']
        · ring
      dsimp only [p_A]; rw [hYA_eq, Matrix.conjTranspose_mul, (hermFn_isHermitian _ _ _).eq]
      calc M s * Gi * (Gi * (M s)ᴴ) * M s = M s * (Gi * Gi * ((M s)ᴴ * M s)) := by simp only [Matrix.mul_assoc]
        _ = M s * P := by rw [hGi_sq]
        _ = M s := by dsimp only [M]; rw [Matrix.mul_assoc, hYP]
    have hpA_tr : (p_A s).trace = P.trace := by
      dsimp only [p_A]; rw [Matrix.trace_mul_comm, hYA_init]
    have hYA_I : interDefect u v (Y_A s) ≤ Real.exp (4 * t) * interDefect u v Y := by
      dsimp only [interDefect]
      conv_rhs => rw [← mul_assoc, mul_comm (Real.exp (4 * t)), mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_)
        (by positivity : (0 : ℝ) ≤ 1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ)))
      have h1 : ss (v r * Y_A s - Y_A s * u r) = ss (v r * Y_A s * star (u r) - Y_A s) := by
        rw [← ss_mul_unitary' (Unitary.star_mem (hu r)), Matrix.sub_mul, Matrix.mul_assoc (Y_A s) (u r) (star (u r)),
          Unitary.mul_star_self_of_mem (hu r), Matrix.mul_one]
      have h2 : ss (v r * M s - M s * u r) = ss (v r * M s * star (u r) - M s) := by
        rw [← ss_mul_unitary' (Unitary.star_mem (hu r)), Matrix.sub_mul, Matrix.mul_assoc (M s) (u r) (star (u r)),
          Unitary.mul_star_self_of_mem (hu r), Matrix.mul_one]
      rw [h1]
      dsimp only [Y_A]
      rw [← rectOddFn_mul_unitary (M s) g_clip (Unitary.star_mem (hu r)) (hv r)]
      have hlip := rectOddFn_lipschitz (v r * M s * star (u r)) (M s) hg_odd (Real.exp_pos t).le hg_lip
      rw [← h2] at hlip
      have hcomm_M : v r * M s - M s * u r = expA s * (v r * Y - Y * u r) := by
        dsimp only [M]; rw [← Matrix.mul_assoc, hexp_comm r, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub]
      rw [hcomm_M] at hlip
      have hop := ss_mul_left_le' hexp_op (v r * Y - Y * u r)
      have hexp4 : (Real.exp t) ^ 2 * (Real.exp t) ^ 2 = Real.exp (4 * t) := by
        rw [← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hop (sq_nonneg (Real.exp t))
      calc ss (rectOddFn (v r * M s * star (u r)) g_clip - rectOddFn (M s) g_clip)
          ≤ Real.exp t ^ 2 * ss (expA s * (v r * Y - Y * u r)) := hlip
        _ ≤ Real.exp t ^ 2 * (Real.exp t ^ 2 * ss (v r * Y - Y * u r)) := hmul
        _ = Real.exp (4 * t) * ss (v r * Y - Y * u r) := by rw [← mul_assoc, hexp4]
    exact ⟨hYA_init, hpA_proj, hpA_M, hpA_tr, hYA_I⟩
  -- Step 2: Finite-step exact lower bound for Re tr(E i * p_A (update s i (s i + h))) - Re tr(E i * p_A s)
  have hstep_pA : ∀ (s : Fin m → ℝ) (i : Fin m) (h : ℝ),
      (∀ j, |s j| ≤ 1) → 0 < h → |s i + h| ≤ 1 →
      let s' := Function.update s i (s i + h)
      (2 * h * t * Real.exp (-2 * h * t)) *
          (((E i * p_A s).trace).re - ((E i * p_A s * E i * (E i * p_A s * E i)).trace).re) ≤
        ((E i * p_A s').trace).re - ((E i * p_A s).trace).re := fun s i h hs hh hsh => by
    intro s'
    have hs' : ∀ j, |s' j| ≤ 1 := fun j => by
      dsimp only [s']; by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hsh
      · rw [Function.update_of_ne hj]; exact hs j
    obtain ⟨_, hp, hpM, hptr, _⟩ := hYA_props s hs
    obtain ⟨_, hp', hp'M, hp'tr, _⟩ := hYA_props s' hs'
    let p := p_A s
    let p' := p_A s'
    let B : Matrix β β ℂ := 1 + ((Real.exp (h * t) - 1 : ℝ) : ℂ) • E i
    have hB_sa : Bᴴ = B := by
      dsimp only [B]; rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, (hE i).conjTranspose_eq]
    have hB_exp : B * expA s = expA s' := by
      dsimp only [B, expA, s']; rw [add_mul, one_mul, Matrix.smul_mul, Finset.mul_sum]
      have hterm : ∑ j : Fin m, E i * (((Real.exp (t * s j) : ℝ) : ℂ) • E j) =
          ((Real.exp (t * s i) : ℝ) : ℂ) • E i := by
        rw [Finset.sum_eq_single i]
        · rw [Matrix.mul_smul, (hE i).2]
        · intro j _ hji; rw [Matrix.mul_smul, hE_orth i j hji.symm, smul_zero]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      rw [hterm, smul_smul, ← Complex.ofReal_mul]
      have hupd : ∑ j : Fin m, ((Real.exp (t * Function.update s i (s i + h) j) : ℝ) : ℂ) • E j -
          ∑ j : Fin m, ((Real.exp (t * s j) : ℝ) : ℂ) • E j =
          (((Real.exp (h * t) - 1) * Real.exp (t * s i) : ℝ) : ℂ) • E i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · rw [Function.update_self, ← sub_smul, ← Complex.ofReal_sub]
          congr 2; rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
        · intro j _ hji; rw [Function.update_of_ne hji, sub_self]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      rw [← hupd]; abel
    have hM' : M s' = B * M s := by dsimp only [M]; rw [← hB_exp, Matrix.mul_assoc]
    let c : ℝ := Real.exp (2 * h * t) - 1
    have hc_nn : 0 ≤ c := by
      dsimp only [c]; have : 0 ≤ 2 * h * t := by positivity
      linarith [Real.add_one_le_exp (2 * h * t)]
    have hB_sq : B * B = 1 + ((c : ℝ) : ℂ) • E i := by
      dsimp only [B, c]
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        (hE i).2, ← Complex.ofReal_mul]
      have h1 : (((Real.exp (h * t) - 1 : ℝ) : ℂ) • E i) + (((Real.exp (h * t) - 1 : ℝ) : ℂ) • E i) +
          (((Real.exp (h * t) - 1) * (Real.exp (h * t) - 1) : ℝ) : ℂ) • E i =
          ((Real.exp (2 * h * t) - 1 : ℝ) : ℂ) • E i := by
        rw [← add_smul, ← add_smul, ← Complex.ofReal_add, ← Complex.ofReal_add]
        congr 2
        have hexp2 : Real.exp (h * t) * Real.exp (h * t) = Real.exp (2 * h * t) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      calc 1 + (((Real.exp (h * t) - 1 : ℝ) : ℂ) • E i) +
            ((((Real.exp (h * t) - 1 : ℝ) : ℂ) • E i) + (((Real.exp (h * t) - 1) * (Real.exp (h * t) - 1) : ℝ) : ℂ) • E i)
          = 1 + ((((Real.exp (h * t) - 1 : ℝ) : ℂ) • E i) + (((Real.exp (h * t) - 1 : ℝ) : ℂ) • E i) +
              (((Real.exp (h * t) - 1) * (Real.exp (h * t) - 1) : ℝ) : ℂ) • E i) := by abel
        _ = 1 + ((Real.exp (2 * h * t) - 1 : ℝ) : ℂ) • E i := by rw [h1]
    let X := p * E i * p
    have hX_psd : X.PosSemidef := by
      have := (hE i).posSemidef.conjTranspose_mul_mul_same p; rwa [hp.conjTranspose_eq] at this
    have hX_sa : X.IsHermitian := hX_psd.isHermitian
    have hX_le1 : (1 - X).PosSemidef := by
      have h1 := (hE i).one_sub.posSemidef.conjTranspose_mul_mul_same p
      rw [hp.conjTranspose_eq, Matrix.mul_sub, Matrix.sub_mul, mul_one, hp.2] at h1
      have : (1 : Matrix β β ℂ) - X = (1 - p) + (p - X) := by abel
      rw [this]; exact hp.one_sub.posSemidef.add h1
    have hX_eig : ∀ j, 0 ≤ hX_sa.eigenvalues j ∧ hX_sa.eigenvalues j ≤ 1 := fun j =>
      ⟨hX_sa.posSemidef_iff_eigenvalues_nonneg.1 hX_psd j,
        hermFn_eig_upper_of_posSemidef hX_sa (b := 1) (by simpa using hX_le1) j⟩
    have hXp : X * p = X := by dsimp only [X]; rw [Matrix.mul_assoc, hp.2]
    have hpX : p * X = X := by
      dsimp only [X]; rw [← Matrix.mul_assoc p (p * E i) p, ← Matrix.mul_assoc p p (E i), hp.2]
    let Rfull := (1 : Matrix β β ℂ) + ((c : ℝ) : ℂ) • X
    have hRfull_eq : Rfull = hermFn X hX_sa (fun lam => 1 + c * lam) := by
      have hid_fn : hermFn X hX_sa (fun lam => lam) = X := hermFn_id X hX_sa
      dsimp only [Rfull]; rw [← hermFn_add, hermFn_one, ← hermFn_smul, hid_fn]
    let Rinv := hermFn X hX_sa (fun lam => (1 + c * lam)⁻¹)
    have hRinv_sa : Rinv.IsHermitian := hermFn_isHermitian _ _ _
    have hRinv_comm_p : Rinv * p = p * Rinv := hermFn_comm_of_comm hX_sa (by rw [hXp, hpX]) _
    have hRinv_mul : Rinv * Rfull = 1 := by
      dsimp only [Rinv]; rw [hRfull_eq, hermFn_mul]
      calc hermFn X hX_sa (fun lam => (1 + c * lam)⁻¹ * (1 + c * lam)) = hermFn X hX_sa (fun _ => 1) :=
            hermFn_congr X hX_sa fun j => inv_mul_cancel₀ (by have := (hX_eig j).1; nlinarith)
        _ = 1 := hermFn_one X hX_sa
    have hpBBp : p * B * B * p = p * Rfull * p := by
      rw [Matrix.mul_assoc p B B, hB_sq, mul_add, add_mul, mul_one, hp.2, Matrix.mul_smul, Matrix.smul_mul]
      dsimp only [Rfull]; rw [mul_add, add_mul, mul_one, hp.2, Matrix.mul_smul, Matrix.smul_mul, hpX, hXp]
    let P' := B * p * Rinv * p * B
    have hP'_proj : IsProj P' := by
      have hp_sa : pᴴ = p := hp.conjTranspose_eq
      refine ⟨?_, ?_⟩
      · change P'ᴴ = P'; dsimp only [P']
        rw [Matrix.conjTranspose_mul (B * p * Rinv * p) B, Matrix.conjTranspose_mul (B * p * Rinv) p,
          Matrix.conjTranspose_mul (B * p) Rinv, Matrix.conjTranspose_mul B p,
          hB_sa, hp_sa, hRinv_sa.eq]; simp only [Matrix.mul_assoc]
      · dsimp only [P']
        have hmid : p * Rinv * (p * B * B * p) * Rinv * p = p * Rinv * p := by
          rw [hpBBp]
          have h1 : p * Rinv * (p * Rfull * p) = p * (Rinv * Rfull) * p := by
            calc p * Rinv * (p * Rfull * p) = p * (Rinv * p) * Rfull * p := by simp only [Matrix.mul_assoc]
              _ = p * (p * Rinv) * Rfull * p := by rw [hRinv_comm_p]
              _ = (p * p) * (Rinv * Rfull) * p := by simp only [Matrix.mul_assoc]
              _ = p * (Rinv * Rfull) * p := by rw [hp.2]
          rw [h1, hRinv_mul, mul_one, hp.2]
        calc B * p * Rinv * p * B * (B * p * Rinv * p * B)
            = B * (p * Rinv * (p * B * B * p) * Rinv * p) * B := by simp only [Matrix.mul_assoc]
          _ = B * (p * Rinv * p) * B := by rw [hmid]
          _ = B * p * Rinv * p * B := by simp only [Matrix.mul_assoc]
    have hP'_M' : P' * M s' = M s' := by
      rw [hM', ← hpM]; dsimp only [P']
      have h1 : p * Rinv * (p * B * B * p) = p := by
        rw [hpBBp]
        calc p * Rinv * (p * Rfull * p) = p * (Rinv * p) * Rfull * p := by simp only [Matrix.mul_assoc]
          _ = p * (p * Rinv) * Rfull * p := by rw [hRinv_comm_p]
          _ = (p * p) * (Rinv * Rfull) * p := by simp only [Matrix.mul_assoc]
          _ = p := by rw [hp.2, hRinv_mul, mul_one, hp.2]
      calc B * p * Rinv * p * B * (B * (p * M s))
          = B * (p * Rinv * (p * B * B * p)) * M s := by simp only [Matrix.mul_assoc]
        _ = B * (p * M s) := by rw [h1, Matrix.mul_assoc]
    have hP'_p' : P' * p' = p' := by
      dsimp only [p', p_A, Y_A, rectOddFn]
      rw [← Matrix.mul_assoc P' (M s' * _) _, ← Matrix.mul_assoc P' (M s') _, hP'_M']
    have hP'_tr : P'.trace = p'.trace := by
      rw [hp'tr, ← hptr]
      dsimp only [P']
      rw [Matrix.trace_mul_comm (B * p * Rinv * p) B]
      have h1 : B * (B * p * Rinv * p) = (B * B) * p * Rinv * p := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm ((B * B) * p * Rinv) p]
      have h2 : p * (B * B * p * Rinv) = (p * B * B * p) * Rinv := by simp only [Matrix.mul_assoc]
      rw [h2, hpBBp]
      have h3 : (p * Rfull * p) * Rinv = p := by
        have hcomm : Rfull * p = p * Rfull := by
          dsimp only [Rfull]; rw [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hXp, hpX]
        have hmulR : Rfull * Rinv = 1 := by
          have := congrArg Matrix.conjTranspose hRinv_mul
          rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hRinv_sa.eq,
            show Rfullᴴ = Rfull from by dsimp only [Rfull]; rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX_sa.eq]] at this
        calc p * Rfull * p * Rinv = p * (Rfull * p) * Rinv := by simp only [Matrix.mul_assoc]
          _ = p * (p * Rfull) * Rinv := by rw [hcomm]
          _ = (p * p) * (Rfull * Rinv) := by simp only [Matrix.mul_assoc]
          _ = p := by rw [hp.2, hmulR, mul_one]
      rw [h3]
    have hP'_eq : P' = p' := by
      have hsub_proj : IsProj (P' - p') := proj_sub_isProj hp' hP'_proj (by
        have := congrArg Matrix.conjTranspose hP'_p'
        rwa [Matrix.conjTranspose_mul, hP'_proj.conjTranspose_eq, hp'.conjTranspose_eq] at this)
      have hss0 : ss (P' - p') = 0 := by
        rw [hsub_proj.ss_eq_re_trace, Matrix.trace_sub, hP'_tr, sub_self, Complex.zero_re]
      exact sub_eq_zero.1 ((ss_eq_zero_iff (P' - p')).1 hss0)
    -- Compute Re tr(E i * p') = exp(2ht) * Re tr(X * Rinv)
    have hEiB : E i * B = ((Real.exp (h * t) : ℝ) : ℂ) • E i := by
      dsimp only [B]; rw [mul_add, mul_one, Matrix.mul_smul, (hE i).2]
      calc E i + ((Real.exp (h * t) - 1 : ℝ) : ℂ) • E i = ((1 : ℝ) : ℂ) • E i + ((Real.exp (h * t) - 1 : ℝ) : ℂ) • E i := by simp
        _ = ((1 + (Real.exp (h * t) - 1) : ℝ) : ℂ) • E i := by rw [← add_smul, ← Complex.ofReal_add]
        _ = ((Real.exp (h * t) : ℝ) : ℂ) • E i := by ring_nf
    have hBEi : B * E i = ((Real.exp (h * t) : ℝ) : ℂ) • E i := by
      have := congrArg Matrix.conjTranspose hEiB
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hB_sa, (hE i).conjTranspose_eq,
        Complex.star_def, Complex.conj_ofReal] at this
    have htr_p' : (E i * p').trace = ((1 + c : ℝ) : ℂ) * (X * Rinv).trace := by
      rw [← hP'_eq]; dsimp only [P']
      calc (E i * (B * p * Rinv * p * B)).trace = (B * (E i * (B * p * Rinv * p))).trace := by
            rw [← Matrix.mul_assoc (E i) (B * p * Rinv * p) B, Matrix.trace_mul_comm _ B]
        _ = ((B * E i) * B * p * Rinv * p).trace := by simp only [Matrix.mul_assoc]
        _ = ((((Real.exp (h * t) : ℝ) : ℂ) • (E i * B)) * p * Rinv * p).trace := by
            rw [hBEi, Matrix.smul_mul]
        _ = ((((Real.exp (h * t) : ℝ) : ℂ) • (((Real.exp (h * t) : ℝ) : ℂ) • E i)) * p * Rinv * p).trace := by
            rw [hEiB]
        _ = ((1 + c : ℝ) : ℂ) * (E i * p * Rinv * p).trace := by
            rw [smul_smul, ← Complex.ofReal_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.trace_smul, smul_eq_mul]
            congr 2; dsimp only [c]; rw [← Real.exp_add]; ring_nf
        _ = ((1 + c : ℝ) : ℂ) * (X * Rinv).trace := by
            congr 1; rw [Matrix.trace_mul_comm (E i * p * Rinv) p]; dsimp only [X]; simp only [Matrix.mul_assoc]
    have htr_p : (E i * p).trace = X.trace := by
      dsimp only [X]; rw [Matrix.trace_mul_comm (p * E i) p, ← Matrix.mul_assoc p p (E i), hp.2, Matrix.trace_mul_comm]
    have htr_sq : (E i * p * E i * (E i * p * E i)).trace = (X * X).trace := by
      dsimp only [X]
      have h1 : E i * p * E i * (E i * p * E i) = E i * p * E i * p * E i := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (E i) (E i) (p * E i), (hE i).2]
      rw [h1, Matrix.trace_mul_comm (E i * p * E i * p) (E i)]
      have h2 : E i * (E i * p * E i * p) = E i * p * E i * p := by
        simp only [← Matrix.mul_assoc, (hE i).2]
      rw [h2, Matrix.trace_mul_comm (E i * p * E i) p]
      have h3 : p * (E i * p * E i) = p * E i * p * E i := by simp only [Matrix.mul_assoc]
      rw [h3, ← Matrix.mul_assoc (p * E i * p) (p * E i) p, Matrix.trace_mul_comm (p * E i * p * (p * E i)) p]
      have h4 : p * (p * E i * p * (p * E i)) = p * E i * p * E i := by
        simp only [← Matrix.mul_assoc]
        rw [hp.2, Matrix.mul_assoc (p * E i) p p, hp.2]
      rw [h4]
    have hdiff_psd : (((1 + c : ℝ) : ℂ) • (X * Rinv) - X - (((c / (1 + c) : ℝ) : ℂ)) • (X - X * X)).PosSemidef := by
      have hXR : X * Rinv = hermFn X hX_sa (fun lam => lam * (1 + c * lam)⁻¹) := by
        dsimp only [Rinv]; conv_lhs => arg 1; rw [← hermFn_id X hX_sa]
        rw [hermFn_mul]; rfl
      have hXX : X * X = hermFn X hX_sa (fun lam => lam * lam) := by
        conv_lhs => rw [← hermFn_id X hX_sa]
        rw [hermFn_mul]; rfl
      rw [hXR, hXX]
      have hcomb : ((1 + c : ℝ) : ℂ) • hermFn X hX_sa (fun lam => lam * (1 + c * lam)⁻¹) - X -
            ((c / (1 + c) : ℝ) : ℂ) • (X - hermFn X hX_sa (fun lam => lam * lam)) =
          hermFn X hX_sa (fun lam => (1 + c) * (lam * (1 + c * lam)⁻¹) - lam - (c / (1 + c)) * (lam - lam * lam)) := by
        conv_lhs =>
          arg 1; arg 2; rw [← hermFn_id X hX_sa]
        conv_lhs =>
          arg 2; arg 2; arg 1; rw [← hermFn_id X hX_sa]
        rw [hermFn_smul, hermFn_sub, hermFn_sub, hermFn_smul, hermFn_sub]; rfl
      rw [hcomb]
      refine hermFn_posSemidef_of_nonneg X hX_sa _ fun j => ?_
      have ⟨h0, h1⟩ := hX_eig j
      have hden1 : 0 < 1 + c * hX_sa.eigenvalues j := by nlinarith
      have hden2 : 0 < 1 + c := by linarith
      have hid : (1 + c) * (hX_sa.eigenvalues j * (1 + c * hX_sa.eigenvalues j)⁻¹) - hX_sa.eigenvalues j =
          c * (hX_sa.eigenvalues j * (1 - hX_sa.eigenvalues j)) / (1 + c * hX_sa.eigenvalues j) := by
        field_simp [hden1.ne']; ring
      rw [hid]
      have hle_den : 1 + c * hX_sa.eigenvalues j ≤ 1 + c := by nlinarith
      have hquot := div_le_div_of_nonneg_left (by nlinarith : 0 ≤ c * (hX_sa.eigenvalues j * (1 - hX_sa.eigenvalues j))) hden1 hle_den
      have hEq : c * (hX_sa.eigenvalues j * (1 - hX_sa.eigenvalues j)) / (1 + c) =
          (c / (1 + c)) * (hX_sa.eigenvalues j - hX_sa.eigenvalues j * hX_sa.eigenvalues j) := by ring
      linarith
    have htr_diff := posSemidef_re_trace_nonneg hdiff_psd
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.sub_re] at htr_diff
    rw [htr_p', htr_p, htr_sq, Complex.re_ofReal_mul]
    have hcoeff_ge : 2 * h * t * Real.exp (-2 * h * t) ≤ c / (1 + c) := by
      have h1c : 1 + c = Real.exp (2 * h * t) := by dsimp only [c]; ring
      rw [h1c, show -2 * h * t = -(2 * h * t) by ring, Real.exp_neg, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
      dsimp only [c]; linarith [Real.add_one_le_exp (2 * h * t)]
    have hX_sub_nn : 0 ≤ (X.trace).re - ((X * X).trace).re := by
      have h1 : (X - X * X).PosSemidef := by
        have hXX : X * X = hermFn X hX_sa (fun lam => lam * lam) := by
          conv_lhs => rw [← hermFn_id X hX_sa]
          rw [hermFn_mul]; rfl
        rw [hXX]
        conv => arg 1; arg 1; rw [← hermFn_id X hX_sa]
        rw [hermFn_sub]
        exact hermFn_posSemidef_of_nonneg X hX_sa _ fun j => by
          dsimp only [id]; have ⟨h0, h1⟩ := hX_eig j; nlinarith
      have := posSemidef_re_trace_nonneg h1
      rwa [Matrix.trace_sub, Complex.sub_re] at this
    have hmul := mul_le_mul_of_nonneg_right hcoeff_ge hX_sub_nn
    linarith
  -- Step 3: Discrete midpoint grid average over σ : Fin m → Fin (2 * N)
  let N : ℕ := Nat.ceil (4 * t) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : 4 * t < (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (4 * t)]
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  let Mg : ℕ := 2 * N
  have hMg_pos : 0 < Mg := by dsimp only [Mg]; omega
  let x : Fin Mg → ℝ := fun k => -1 + ((k.1 : ℝ) + 1 / 2) / (N : ℝ)
  let w : ℕ → ℝ := fun r => 1 - (-1 + (r : ℝ) / (N : ℝ)) ^ 2
  have hx_abs : ∀ k : Fin Mg, |x k| ≤ 1 := fun k => by
    dsimp only [x]; rw [abs_le]
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk1 : (k.1 : ℝ) + 1 ≤ (2 * N : ℝ) := by exact_mod_cast k.2
    constructor
    · have : (0 : ℝ) ≤ ((k.1 : ℝ) + 1 / 2) / (N : ℝ) := by positivity
      linarith
    · have : ((k.1 : ℝ) + 1 / 2) / (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hN_rpos]; linarith
      linarith
  have hw_nn : ∀ r, r ≤ Mg → 0 ≤ w r := fun r hr => by
    dsimp only [w]
    have h1 : (0 : ℝ) ≤ (r : ℝ) / (N : ℝ) := by positivity
    have h2 : (r : ℝ) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hN_rpos]; exact_mod_cast hr
    nlinarith
  let m_fn : (Fin m → Fin Mg) → Fin m → ℝ := fun σ i =>
    (((E i * p_A (x ∘ σ)).trace).re - ((E i * p_A (x ∘ σ) * E i * (E i * p_A (x ∘ σ) * E i)).trace).re)
  have hm_bounds : ∀ σ i, 0 ≤ m_fn σ i ∧ m_fn σ i ≤ ((E i).trace).re := fun σ i => by
    obtain ⟨_, hp, _, _, _⟩ := hYA_props (x ∘ σ) (fun j => hx_abs (σ j))
    let Y_i := E i * p_A (x ∘ σ) * E i
    have hYi_psd : Y_i.PosSemidef := by
      have := hp.posSemidef.conjTranspose_mul_mul_same (E i); rwa [(hE i).conjTranspose_eq] at this
    have hYi_le : (E i - Y_i).PosSemidef := by
      have := hp.one_sub.posSemidef.conjTranspose_mul_mul_same (E i)
      rwa [(hE i).conjTranspose_eq, Matrix.mul_sub, Matrix.sub_mul, mul_one, (hE i).2] at this
    have hYi_sa : Y_i.IsHermitian := hYi_psd.isHermitian
    have hYi_le1 : (1 - Y_i).PosSemidef := by
      have : (1 : Matrix β β ℂ) - Y_i = (1 - E i) + (E i - Y_i) := by abel
      rw [this]; exact (hE i).one_sub.posSemidef.add hYi_le
    have htr_eq : (E i * p_A (x ∘ σ)).trace = Y_i.trace := by
      dsimp only [Y_i]; rw [Matrix.trace_mul_comm (E i * p_A (x ∘ σ)) (E i), ← Matrix.mul_assoc (E i) (E i), (hE i).2]
    refine ⟨?_, ?_⟩
    · dsimp only [m_fn]; rw [htr_eq]
      have hpsd : (Y_i - Y_i * Y_i).PosSemidef := by
        have hsq : Y_i * Y_i = hermFn Y_i hYi_sa (fun lam => lam * lam) := by
          conv_lhs => rw [← hermFn_id Y_i hYi_sa]
          rw [hermFn_mul]; rfl
        rw [hsq]
        conv => arg 1; arg 1; rw [← hermFn_id Y_i hYi_sa]
        rw [hermFn_sub]
        exact hermFn_posSemidef_of_nonneg Y_i hYi_sa _ fun j => by
          dsimp only [id]
          have h0 := hYi_sa.posSemidef_iff_eigenvalues_nonneg.1 hYi_psd j
          have h1 := hermFn_eig_upper_of_posSemidef hYi_sa (b := 1) (by simpa using hYi_le1) j
          have h2 := mul_nonneg h0 (sub_nonneg.2 h1)
          linarith
      have := posSemidef_re_trace_nonneg hpsd; rwa [Matrix.trace_sub, Complex.sub_re] at this
    · dsimp only [m_fn]; rw [htr_eq]
      have h1 := posSemidef_re_trace_nonneg hYi_le
      rw [Matrix.trace_sub, Complex.sub_re] at h1
      have h2 : 0 ≤ ((Y_i * Y_i).trace).re := by
        have := posSemidef_conjTranspose_mul_self Y_i; rw [hYi_sa.eq] at this
        exact posSemidef_re_trace_nonneg this
      linarith
  -- Sum over all σ : Fin m → Fin Mg using 1D summation by parts along coordinate i
  have hsum_coord : ∀ i : Fin m,
      (t * Real.exp (-2 * t / (N : ℝ))) *
        ∑ σ : Fin m → Fin Mg, (if (σ i).1 + 1 < Mg then w ((σ i).1 + 1) * m_fn σ i else 0) ≤
      ∑ σ : Fin m → Fin Mg, x (σ i) * ((E i * p_A (x ∘ σ)).trace).re := fun i => by
    let splitEquiv : (Fin m → Fin Mg) ≃ (Fin Mg × ({j : Fin m // j ≠ i} → Fin Mg)) :=
      { toFun := fun σ => (σ i, fun j => σ j.1)
        invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
        left_inv := fun σ => by ext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun ⟨k, τ⟩ => by
          ext
          · simp
          · rename_i j; simp [j.2] }
    rw [Fintype.sum_equiv splitEquiv _ (fun p => if p.1.1 + 1 < Mg then w (p.1.1 + 1) * m_fn (splitEquiv.symm p) i else 0)
        (fun σ => by have h1 : splitEquiv.symm (splitEquiv σ) = σ := splitEquiv.left_inv σ; rw [h1]; rfl)]
    rw [Fintype.sum_equiv splitEquiv _ (fun p => x p.1 * ((E i * p_A (x ∘ splitEquiv.symm p)).trace).re)
        (fun σ => by have h1 : splitEquiv.symm (splitEquiv σ) = σ := splitEquiv.left_inv σ; rw [h1]; rfl)]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    let g : Fin Mg → ℝ := fun k => ((E i * p_A (x ∘ splitEquiv.symm (k, τ))).trace).re
    have hsbp := summation_by_parts_midpoints N hN_pos g
    have hpt : ∀ k : Fin Mg,
        (2 * (1 / (N : ℝ)) * t * Real.exp (-2 * (1 / (N : ℝ)) * t)) *
          (if k.1 + 1 < Mg then w (k.1 + 1) * m_fn (splitEquiv.symm (k, τ)) i else 0) ≤
        (if hk : k.1 + 1 < Mg then w (k.1 + 1) * (g ⟨k.1 + 1, hk⟩ - g k) else 0) := fun k => by
      split_ifs with hk
      · have hupd : x ∘ splitEquiv.symm (⟨k.1 + 1, hk⟩, τ) =
            Function.update (x ∘ splitEquiv.symm (k, τ)) i ((x ∘ splitEquiv.symm (k, τ)) i + 1 / (N : ℝ)) := by
          ext j; simp only [Function.comp_apply, splitEquiv, Equiv.coe_fn_symm_mk]
          by_cases hj : j = i
          · subst hj; simp only [↓reduceDIte, Function.update_self, x]; push_cast; field_simp [hN_rpos.ne']; ring
          · simp [hj]
        have hst := hstep_pA (x ∘ splitEquiv.symm (k, τ)) i (1 / (N : ℝ))
          (fun j => hx_abs _) (by positivity) (by
            have : (x ∘ splitEquiv.symm (k, τ)) i + 1 / (N : ℝ) = x ⟨k.1 + 1, hk⟩ := by
              simp only [Function.comp_apply, splitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, x]
              push_cast; field_simp [hN_rpos.ne']; ring
            rw [this]; exact hx_abs _)
        dsimp only [g, m_fn]
        rw [hupd]
        have hwk_nn : 0 ≤ w (k.1 + 1) := hw_nn _ hk.le
        have hmul := mul_le_mul_of_nonneg_left hst hwk_nn
        have heq_m : 2 * (1 / (N : ℝ)) * t * Real.exp (-2 * (1 / (N : ℝ)) * t) *
              (w (k.1 + 1) * (((E i * p_A (x ∘ splitEquiv.symm (k, τ))).trace).re -
                ((E i * p_A (x ∘ splitEquiv.symm (k, τ)) * E i * (E i * p_A (x ∘ splitEquiv.symm (k, τ)) * E i)).trace).re)) =
            w (k.1 + 1) * (2 * (1 / (N : ℝ)) * t * Real.exp (-2 * (1 / (N : ℝ)) * t) *
              (((E i * p_A (x ∘ splitEquiv.symm (k, τ))).trace).re -
                ((E i * p_A (x ∘ splitEquiv.symm (k, τ)) * E i * (E i * p_A (x ∘ splitEquiv.symm (k, τ)) * E i)).trace).re)) := by ring
        linarith
      · simp
    have hsum1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
    rw [← Finset.mul_sum, hsbp] at hsum1
    have hmul_N := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
    have hL : (N : ℝ) / 2 * (2 * (1 / (N : ℝ)) * t * Real.exp (-2 * (1 / (N : ℝ)) * t) *
        ∑ k : Fin Mg, (if k.1 + 1 < Mg then w (k.1 + 1) * m_fn (splitEquiv.symm (k, τ)) i else 0)) =
        t * Real.exp (-2 * t / (N : ℝ)) *
        ∑ k : Fin Mg, (if k.1 + 1 < Mg then w (k.1 + 1) * m_fn (splitEquiv.symm (k, τ)) i else 0) := by
      have hexp_eq : -2 * (1 / (N : ℝ)) * t = -2 * t / (N : ℝ) := by ring
      rw [hexp_eq]; field_simp [hN_rpos.ne']
    have hR : (N : ℝ) / 2 * (2 / (N : ℝ) * ∑ k : Fin Mg, x k * g k) = ∑ k : Fin Mg, x k * g k := by
      field_simp [hN_rpos.ne']
    linarith
  have hsum_all_w : (t * Real.exp (-2 * t / (N : ℝ))) *
      ∑ σ : Fin m → Fin Mg, ∑ i : Fin m, (if (σ i).1 + 1 < Mg then w ((σ i).1 + 1) * m_fn σ i else 0) ≤
      (Fintype.card (Fin m → Fin Mg) : ℝ) * (Fintype.card α : ℝ) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsum_coord i
    rw [← Finset.mul_sum, Finset.sum_comm (f := fun i σ => if (σ i).1 + 1 < Mg then w ((σ i).1 + 1) * m_fn σ i else 0),
      Finset.sum_comm (f := fun i σ => x (σ i) * ((E i * p_A (x ∘ σ)).trace).re)] at h1
    have h2 : ∑ σ : Fin m → Fin Mg, ∑ i : Fin m, x (σ i) * ((E i * p_A (x ∘ σ)).trace).re ≤
        ∑ _σ : Fin m → Fin Mg, (Fintype.card α : ℝ) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      obtain ⟨_, hp, _, hptr, _⟩ := hYA_props (x ∘ σ) (fun j => hx_abs (σ j))
      calc ∑ i : Fin m, x (σ i) * ((E i * p_A (x ∘ σ)).trace).re
          ≤ ∑ i : Fin m, 1 * ((E i * p_A (x ∘ σ)).trace).re := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (abs_le.1 (hx_abs (σ i))).2
              (posSemidef_trace_mul_nonneg (hE i).posSemidef hp.posSemidef)
        _ = ((p_A (x ∘ σ)).trace).re := by
            simp only [one_mul, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hE_sum, one_mul]
        _ ≤ (Fintype.card α : ℝ) := by
            rw [hptr, ← projRank_cast hY]; exact_mod_cast projRank_le_card hY
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    exact h1.trans h2
  -- Split into good |x k| ≤ 1 - ε and bad |x k| > 1 - ε with ε = 1 / (2 √t)
  let eps : ℝ := 1 / (2 * Real.sqrt t)
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have h1_2N_le : 1 / (2 * (N : ℝ)) ≤ eps / 4 := by
    dsimp only [eps]
    have hrt_le : Real.sqrt t ≤ t := by
      have h1 : Real.sqrt t * 1 ≤ Real.sqrt t * Real.sqrt t :=
        mul_le_mul_of_nonneg_left (by have := Real.sqrt_le_sqrt ht; rwa [Real.sqrt_one] at this) (Real.sqrt_nonneg _)
      rwa [mul_one, Real.mul_self_sqrt ht_pos.le] at h1
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hgood_w : ∀ k : Fin Mg, |x k| ≤ 1 - eps → k.1 + 1 < Mg ∧ eps / 2 ≤ w (k.1 + 1) := fun k hk => by
    have hlt : k.1 + 1 < Mg := by
      by_contra hnot
      have heq : k.1 + 1 = 2 * N := by dsimp only [Mg] at hnot; omega
      have hxk : x k = 1 - 1 / (2 * (N : ℝ)) := by
        dsimp only [x]
        have hk' : (k.1 : ℝ) = 2 * (N : ℝ) - 1 := by
          have : ((k.1 + 1 : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by exact_mod_cast heq
          push_cast at this; linarith
        rw [hk']; field_simp [hN_rpos.ne']; ring
      have hle := (abs_le.1 hk).2
      rw [hxk] at hle; linarith
    refine ⟨hlt, ?_⟩
    have hu : -1 + ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) = x k + 1 / (2 * (N : ℝ)) := by
      dsimp only [x]; push_cast; field_simp [hN_rpos.ne']; ring
    dsimp only [w]; rw [hu]
    have habs_u : |x k + 1 / (2 * (N : ℝ))| ≤ 1 - eps / 2 := by
      have h1 := (abs_le.1 hk).1
      have h2 := (abs_le.1 hk).2
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
    have hu_sq : (x k + 1 / (2 * (N : ℝ))) ^ 2 ≤ (1 - eps / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_u 2
    have heps_le1 : eps ≤ 1 := by
      dsimp only [eps]; rw [div_le_one (by positivity)]
      have : 1 ≤ Real.sqrt t := by have := Real.sqrt_le_sqrt ht; rwa [Real.sqrt_one] at this
      linarith
    nlinarith
  have hbad_card : ((Finset.univ.filter (fun k : Fin Mg => ¬ |x k| ≤ 1 - eps)).card : ℝ) ≤ (3 / 2 : ℝ) * eps * (Mg : ℝ) := by
    -- Any bad k satisfies k.1 < N * eps or 2 * N - 1 - k.1 < N * eps
    let B_lo : Finset (Fin Mg) := Finset.univ.filter (fun k : Fin Mg => (k.1 : ℝ) < (N : ℝ) * eps)
    let B_hi : Finset (Fin Mg) := Finset.univ.filter (fun k : Fin Mg => (2 * N : ℝ) - (N : ℝ) * eps - 1 < (k.1 : ℝ))
    have hsub : Finset.univ.filter (fun k : Fin Mg => ¬ |x k| ≤ 1 - eps) ⊆ B_lo ∪ B_hi := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
      rw [Finset.mem_union]; simp only [B_lo, B_hi, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_abs.1 hk with hpos | hneg
      · right; dsimp only [x] at hpos
        have h1 : 2 - eps < ((k.1 : ℝ) + 1 / 2) / (N : ℝ) := by linarith
        rw [lt_div_iff₀ hN_rpos] at h1; linarith
      · left; dsimp only [x] at hneg
        have h1 : ((k.1 : ℝ) + 1 / 2) / (N : ℝ) < eps := by linarith
        rw [div_lt_iff₀ hN_rpos] at h1; linarith
    have hcard_lo : (B_lo.card : ℝ) ≤ (N : ℝ) * eps + 1 := by
      let K0 := Nat.ceil ((N : ℝ) * eps)
      have hsub_r : B_lo.image Fin.val ⊆ Finset.range K0 := by
        intro r hr; rcases Finset.mem_image.1 hr with ⟨k, hk, rfl⟩
        simp only [Finset.mem_range]
        have hk' := (Finset.mem_filter.1 hk).2
        have hlt : (k.1 : ℝ) < (K0 : ℝ) := lt_of_lt_of_le hk' (Nat.le_ceil _)
        exact_mod_cast hlt
      have h1 : B_lo.card ≤ K0 := by
        rw [← Finset.card_image_of_injective B_lo Fin.val_injective]
        exact (Finset.card_le_card hsub_r).trans (by simp)
      have h2 : (K0 : ℝ) < (N : ℝ) * eps + 1 := Nat.ceil_lt_add_one (by positivity)
      exact (by exact_mod_cast h1 : (B_lo.card : ℝ) ≤ (K0 : ℝ)).trans h2.le
    have hcard_hi : (B_hi.card : ℝ) ≤ (N : ℝ) * eps + 1 := by
      let K0 := Nat.ceil ((N : ℝ) * eps)
      have hsub_r : B_hi.image (fun k : Fin Mg => Mg - 1 - k.1) ⊆ Finset.range K0 := by
        intro r hr; rcases Finset.mem_image.1 hr with ⟨k, hk, rfl⟩
        simp only [Finset.mem_range]
        have hk' := (Finset.mem_filter.1 hk).2
        have hlt : ((Mg - 1 - k.1 : ℕ) : ℝ) < (K0 : ℝ) := by
          have hk_le : k.1 ≤ Mg - 1 := by omega
          have hcast : ((Mg - 1 - k.1 : ℕ) : ℝ) = (2 * N : ℝ) - 1 - (k.1 : ℝ) := by
            dsimp only [Mg] at hk_le ⊢
            rw [Nat.cast_sub hk_le, Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring
          rw [hcast]; exact lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
        exact_mod_cast hlt
      have hinj : Set.InjOn (fun k : Fin Mg => Mg - 1 - k.1) B_hi := by
        intro a _ b _ hab; exact Fin.ext (by have := a.2; have := b.2; dsimp only [Mg] at *; omega)
      have h1 : B_hi.card ≤ K0 := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub_r).trans (by simp)
      have h2 : (K0 : ℝ) < (N : ℝ) * eps + 1 := Nat.ceil_lt_add_one (by positivity)
      exact (by exact_mod_cast h1 : (B_hi.card : ℝ) ≤ (K0 : ℝ)).trans h2.le
    have hunion : ((Finset.univ.filter (fun k : Fin Mg => ¬ |x k| ≤ 1 - eps)).card : ℝ) ≤ (B_lo.card : ℝ) + (B_hi.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B_lo B_hi)
    have hMg_cast : (Mg : ℝ) = 2 * (N : ℝ) := by dsimp only [Mg]; push_cast; rfl
    have h2le : (2 : ℝ) ≤ eps * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1_2N_le (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ))
      field_simp [hN_rpos.ne'] at this; linarith
    rw [hMg_cast]; linarith
  have hexp_2tN : Real.exp (2 * t / (N : ℝ)) ≤ 2 := by
    have hle_half : 2 * t / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN_rpos]; linarith
    have h1 := Real.exp_le_exp.2 hle_half
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact h1.trans h2
  have hsum_total : ∑ σ : Fin m → Fin Mg, ∑ i : Fin m, m_fn σ i ≤
      (Fintype.card (Fin m → Fin Mg) : ℝ) * ((11 / Real.sqrt t) * (Fintype.card α : ℝ)) := by
    -- Split m_fn σ i into good |x (σ i)| ≤ 1 - eps and bad |x (σ i)| > 1 - eps
    have hsplit_pt : ∀ σ i, m_fn σ i ≤
        (2 / eps) * (if (σ i).1 + 1 < Mg then w ((σ i).1 + 1) * m_fn σ i else 0) +
        (if ¬ |x (σ i)| ≤ 1 - eps then ((E i).trace).re else 0) := fun σ i => by
      by_cases hg : |x (σ i)| ≤ 1 - eps
      · obtain ⟨hlt, hwg⟩ := hgood_w (σ i) hg
        simp only [hlt, ↓reduceIte, hg, not_true_eq_false, add_zero]
        have h1 := mul_le_mul_of_nonneg_right hwg (hm_bounds σ i).1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / eps)
        have hcancel : 2 / eps * (eps / 2 * m_fn σ i) = m_fn σ i := by field_simp [heps_pos.ne']
        linarith
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ (2 / eps) * (if (σ i).1 + 1 < Mg then w ((σ i).1 + 1) * m_fn σ i else 0) := by
          split_ifs with hlt
          · exact mul_nonneg (by positivity) (mul_nonneg (hw_nn _ hlt.le) (hm_bounds σ i).1)
          · simp
        linarith [(hm_bounds σ i).2]
    have hsum_good : (2 / eps) * ∑ σ : Fin m → Fin Mg, ∑ i : Fin m,
          (if (σ i).1 + 1 < Mg then w ((σ i).1 + 1) * m_fn σ i else 0) ≤
        (Fintype.card (Fin m → Fin Mg) : ℝ) * ((8 / Real.sqrt t) * (Fintype.card α : ℝ)) := by
      let Ssum : ℝ := ∑ σ : Fin m → Fin Mg, ∑ i : Fin m, (if (σ i).1 + 1 < Mg then w ((σ i).1 + 1) * m_fn σ i else 0)
      have h1 := mul_le_mul_of_nonneg_left hsum_all_w (by positivity : (0 : ℝ) ≤ Real.exp (2 * t / (N : ℝ)) / t)
      have hcancel : Real.exp (2 * t / (N : ℝ)) / t * (t * Real.exp (-2 * t / (N : ℝ)) * Ssum) = Ssum := by
        have : Real.exp (2 * t / (N : ℝ)) * Real.exp (-2 * t / (N : ℝ)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc Real.exp (2 * t / (N : ℝ)) / t * (t * Real.exp (-2 * t / (N : ℝ)) * Ssum)
            = (Real.exp (2 * t / (N : ℝ)) * Real.exp (-2 * t / (N : ℝ))) * (t / t) * Ssum := by ring
          _ = Ssum := by rw [this, div_self ht_pos.ne', one_mul, one_mul]
      have h2 := mul_le_mul_of_nonneg_left (hcancel ▸ h1) (by positivity : (0 : ℝ) ≤ 2 / eps)
      have hcoeff : (2 / eps) * (Real.exp (2 * t / (N : ℝ)) / t) ≤ 8 / Real.sqrt t := by
        dsimp only [eps]
        have h1' : 2 / (1 / (2 * Real.sqrt t)) * (Real.exp (2 * t / (N : ℝ)) / t) =
            4 * Real.exp (2 * t / (N : ℝ)) / Real.sqrt t := by
          have hsq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
          conv_lhs => arg 2; arg 2; rw [hsq]
          field_simp [(Real.sqrt_pos.2 ht_pos).ne']; ring
        rw [h1']
        exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have h3 := mul_le_mul_of_nonneg_right hcoeff (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin m → Fin Mg) : ℝ) * (Fintype.card α : ℝ))
      linarith
    have hsum_bad : ∑ σ : Fin m → Fin Mg, ∑ i : Fin m, (if ¬ |x (σ i)| ≤ 1 - eps then ((E i).trace).re else 0) ≤
        (Fintype.card (Fin m → Fin Mg) : ℝ) * ((3 / Real.sqrt t) * (Fintype.card α : ℝ)) := by
      rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin m, ∑ σ : Fin m → Fin Mg, (if ¬ |x (σ i)| ≤ 1 - eps then ((E i).trace).re else 0) ≤
          (Fintype.card (Fin m → Fin Mg) : ℝ) * ((3 / 2 : ℝ) * eps) * ((E i).trace).re := fun i => by
        let splitEquiv : (Fin m → Fin Mg) ≃ (Fin Mg × ({j : Fin m // j ≠ i} → Fin Mg)) :=
          { toFun := fun σ => (σ i, fun j => σ j.1)
            invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
            left_inv := fun σ => by ext j; by_cases hj : j = i <;> simp [hj]
            right_inv := fun ⟨k, τ⟩ => by
              ext
              · simp
              · rename_i j; simp [j.2] }
        rw [Fintype.sum_equiv splitEquiv
            (fun σ => if ¬ |x (σ i)| ≤ 1 - eps then ((E i).trace).re else 0)
            (fun p => if ¬ |x p.1| ≤ 1 - eps then ((E i).trace).re else 0) (fun _ => rfl),
          Fintype.sum_prod_type]
        dsimp only
        have hinner : ∀ k : Fin Mg,
            (∑ _τ : {j : Fin m // j ≠ i} → Fin Mg, if ¬ |x k| ≤ 1 - eps then ((E i).trace).re else 0) =
            (Fintype.card ({j : Fin m // j ≠ i} → Fin Mg) : ℝ) * (if ¬ |x k| ≤ 1 - eps then ((E i).trace).re else 0) :=
          fun k => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [hinner]
        have hsum_f : ∑ k : Fin Mg, (Fintype.card ({j : Fin m // j ≠ i} → Fin Mg) : ℝ) *
              (if ¬ |x k| ≤ 1 - eps then ((E i).trace).re else 0) =
            (Fintype.card ({j : Fin m // j ≠ i} → Fin Mg) : ℝ) *
              ((Finset.univ.filter (fun k : Fin Mg => ¬ |x k| ≤ 1 - eps)).card : ℝ) * ((E i).trace).re := by
          rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hsum_f]
        have hcard_prod : (Fintype.card (Fin m → Fin Mg) : ℝ) =
            (Mg : ℝ) * (Fintype.card ({j : Fin m // j ≠ i} → Fin Mg) : ℝ) := by
          have := Fintype.card_congr splitEquiv
          rw [Fintype.card_prod, Fintype.card_fin] at this
          exact_mod_cast this
        rw [hcard_prod]
        have hE_nn : 0 ≤ ((E i).trace).re := posSemidef_re_trace_nonneg (hE i).posSemidef
        have h1 := mul_le_mul_of_nonneg_left hbad_card (Nat.cast_nonneg (Fintype.card ({j : Fin m // j ≠ i} → Fin Mg)))
        have h2 := mul_le_mul_of_nonneg_right h1 hE_nn
        linarith
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
      rw [← Finset.mul_sum] at h1
      have hsumE : ∑ i : Fin m, ((E i).trace).re ≤ 3 * (Fintype.card α : ℝ) := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, hE_sum, Matrix.trace_one, Complex.natCast_re]
        exact_mod_cast hdim
      have h2 := mul_le_mul_of_nonneg_left hsumE (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin m → Fin Mg) : ℝ) * ((3 / 2 : ℝ) * eps))
      have h3 : (Fintype.card (Fin m → Fin Mg) : ℝ) * ((3 / 2 : ℝ) * eps) * (3 * (Fintype.card α : ℝ)) ≤
          (Fintype.card (Fin m → Fin Mg) : ℝ) * ((3 / Real.sqrt t) * (Fintype.card α : ℝ)) := by
        dsimp only [eps]
        have hcoeff : (3 / 2 : ℝ) * (1 / (2 * Real.sqrt t)) * 3 ≤ 3 / Real.sqrt t := by
          have : (3 / 2 : ℝ) * (1 / (2 * Real.sqrt t)) * 3 = (9 / 4 : ℝ) / Real.sqrt t := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
        have := mul_le_mul_of_nonneg_right hcoeff (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin m → Fin Mg) : ℝ) * (Fintype.card α : ℝ))
        linarith
      exact h1.trans (h2.trans h3)
    calc ∑ σ : Fin m → Fin Mg, ∑ i : Fin m, m_fn σ i
        ≤ ∑ σ : Fin m → Fin Mg, ∑ i : Fin m,
            ((2 / eps) * (if (σ i).1 + 1 < Mg then w ((σ i).1 + 1) * m_fn σ i else 0) +
             (if ¬ |x (σ i)| ≤ 1 - eps then ((E i).trace).re else 0)) :=
          Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ => hsplit_pt σ i
      _ = (2 / eps) * (∑ σ : Fin m → Fin Mg, ∑ i : Fin m, (if (σ i).1 + 1 < Mg then w ((σ i).1 + 1) * m_fn σ i else 0)) +
          ∑ σ : Fin m → Fin Mg, ∑ i : Fin m, (if ¬ |x (σ i)| ≤ 1 - eps then ((E i).trace).re else 0) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (Fintype.card (Fin m → Fin Mg) : ℝ) * ((8 / Real.sqrt t) * (Fintype.card α : ℝ)) +
          (Fintype.card (Fin m → Fin Mg) : ℝ) * ((3 / Real.sqrt t) * (Fintype.card α : ℝ)) := by linarith
      _ = (Fintype.card (Fin m → Fin Mg) : ℝ) * ((11 / Real.sqrt t) * (Fintype.card α : ℝ)) := by ring
  -- Pigeonhole: pick σ₀ with ∑ i, m_fn σ₀ i ≤ (11 / √t) * d
  have : Nonempty (Fin Mg) := ⟨⟨0, hMg_pos⟩⟩
  have hne_univ : (Finset.univ : Finset (Fin m → Fin Mg)).Nonempty := Finset.univ_nonempty
  obtain ⟨σ0, _, hσ0⟩ := Finset.exists_le_of_sum_le hne_univ
    (show ∑ σ ∈ (Finset.univ : Finset (Fin m → Fin Mg)), ∑ i : Fin m, m_fn σ i ≤
        ∑ _σ ∈ (Finset.univ : Finset (Fin m → Fin Mg)), ((11 / Real.sqrt t) * (Fintype.card α : ℝ)) by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hsum_total)
  -- Step 4: Block-diagonal rounding, rank adjustment, and isometry completion
  let s0 := x ∘ σ0
  have hs0 : ∀ i, |s0 i| ≤ 1 := fun i => hx_abs (σ0 i)
  obtain ⟨hYA0_init, hp0, _, hp0_tr, hYA0_I⟩ := hYA_props s0 hs0
  let p := p_A s0
  let a : Matrix β β ℂ := ∑ i : Fin m, E i * p * E i
  have ha_comm : ∀ i, a * E i = E i * a := fun i => by
    dsimp only [a]; rw [Finset.sum_mul, Finset.mul_sum]
    have hL : ∑ j : Fin m, E j * p * E j * E i = E i * p * E i := by
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mul_assoc, (hE i).2]
      · intro j _ hji; rw [Matrix.mul_assoc, hE_orth j i hji, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hR : ∑ j : Fin m, E i * (E j * p * E j) = E i * p * E i := by
      rw [Finset.sum_eq_single i]
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hE i).2]
      · intro j _ hji; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE_orth i j hji.symm, zero_mul, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    rw [hL, hR]
  have ha_psd : a.PosSemidef := by
    have : ∀ S : Finset (Fin m), (∑ i ∈ S, E i * p * E i).PosSemidef := fun S => by
      induction S using Finset.induction_on with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert k S' hk ih =>
        rw [Finset.sum_insert hk]
        have h1 := hp0.posSemidef.conjTranspose_mul_mul_same (E k)
        rw [(hE k).conjTranspose_eq] at h1
        exact h1.add ih
    exact this _
  have ha_sa : a.IsHermitian := ha_psd.isHermitian
  have ha_le1 : (1 - a).PosSemidef := by
    have h1 : (1 : Matrix β β ℂ) - a = ∑ i : Fin m, E i * (1 - p) * E i := by
      dsimp only [a]
      conv_lhs => arg 1; rw [← hE_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_sub, sub_mul, mul_one, (hE i).2]
    rw [h1]
    have : ∀ S : Finset (Fin m), (∑ i ∈ S, E i * (1 - p) * E i).PosSemidef := fun S => by
      induction S using Finset.induction_on with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert k S' hk ih =>
        rw [Finset.sum_insert hk]
        have h2 := hp0.one_sub.posSemidef.conjTranspose_mul_mul_same (E k)
        rw [(hE k).conjTranspose_eq] at h2
        exact h2.add ih
    exact this _
  have ha_sq : a * a = ∑ i : Fin m, (E i * p * E i) * (E i * p * E i) := by
    dsimp only [a]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · intro j _ hji
      calc E i * p * E i * (E j * p * E j) = E i * p * (E i * E j) * p * E j := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hE_orth i j hji.symm, mul_zero, zero_mul, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have ha_tr : a.trace = p.trace := by
    dsimp only [a]; rw [Matrix.trace_sum]
    calc ∑ i : Fin m, (E i * p * E i).trace = ∑ i : Fin m, (E i * p).trace :=
          Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm (E i * p) (E i), ← Matrix.mul_assoc, (hE i).2]
      _ = ((∑ i : Fin m, E i) * p).trace := by rw [Finset.sum_mul, Matrix.trace_sum]
      _ = p.trace := by rw [hE_sum, one_mul]
  have hpa_tr : (p * a).trace = (a * a).trace := by
    dsimp only [a]; rw [Finset.mul_sum, Matrix.trace_sum, ha_sq, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc (p * (E i * p * E i)).trace = (E i * (p * (E i * p))).trace := by
          rw [← Matrix.mul_assoc p (E i * p) (E i), Matrix.trace_mul_comm _ (E i)]
      _ = ((E i * E i) * p * (E i * E i) * p).trace := by rw [(hE i).2]; simp only [Matrix.mul_assoc]
      _ = ((E i * p * E i) * (E i * p * E i)).trace := by
          rw [← Matrix.mul_assoc (E i * p * E i) (E i * p) (E i), Matrix.trace_mul_comm _ (E i)]
          congr 1; simp only [Matrix.mul_assoc]
  have hss_pa : ss (p - a) = ∑ i : Fin m, m_fn σ0 i := by
    rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_sub, hp0.conjTranspose_eq, ha_sa.eq,
      sub_mul, mul_sub, mul_sub, hp0.2, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      hpa_tr, Matrix.trace_mul_comm a p, hpa_tr]
    have hsimp : p.trace - (a * a).trace - ((a * a).trace - (a * a).trace) = p.trace - (a * a).trace := by ring
    rw [hsimp, ha_sq, ← ha_tr, Complex.sub_re]
    dsimp only [a, m_fn]
    rw [Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; rw [Matrix.trace_mul_comm (E i * p) (E i), ← Matrix.mul_assoc, (hE i).2]
  let e0 := hermFn a ha_sa (fun lam => if (1 / 2 : ℝ) ≤ lam then 1 else 0)
  have he0 : IsProj e0 := IsProj.hermFn_indicator a ha_sa (fun lam => (1 / 2 : ℝ) ≤ lam)
  have he0_comm : ∀ i, e0 * E i = E i * e0 := fun i => hermFn_comm_of_comm ha_sa (ha_comm i) _
  have hss_a_e0 : ss (a - e0) ≤ ss (p - a) := by
    have hdiff : a - e0 = hermFn a ha_sa (fun lam => lam - if (1 / 2 : ℝ) ≤ lam then 1 else 0) := by
      dsimp only [e0]; conv_lhs => arg 1; rw [← hermFn_id a ha_sa]
      rw [hermFn_sub]; rfl
    rw [hdiff, hermFn_ss]
    have htr_pa : ss (p - a) = ∑ j : β, (ha_sa.eigenvalues j - ha_sa.eigenvalues j * ha_sa.eigenvalues j) := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_sub, hp0.conjTranspose_eq, ha_sa.eq,
        sub_mul, mul_sub, mul_sub, hp0.2, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        hpa_tr, Matrix.trace_mul_comm a p, hpa_tr]
      have : p.trace - (a * a).trace - ((a * a).trace - (a * a).trace) = a.trace - (a * a).trace := by rw [ha_tr]; ring
      rw [this, Complex.sub_re]
      have h1 := hermFn_re_trace a ha_sa id; rw [hermFn_id] at h1
      have hid_fn : hermFn a ha_sa (fun t => t) = a := hermFn_id a ha_sa
      have h2 := hermFn_re_trace a ha_sa (fun t => t * t); rw [← hermFn_mul, hid_fn] at h2
      rw [h1, h2, ← Finset.sum_sub_distrib]; rfl
    rw [htr_pa]
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 := ha_sa.posSemidef_iff_eigenvalues_nonneg.1 ha_psd j
    have h1 := hermFn_eig_upper_of_posSemidef ha_sa (b := 1) (by simpa using ha_le1) j
    split_ifs with h
    · have h2 := mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 2 * ha_sa.eigenvalues j - 1)
      linarith
    · have h2 := mul_nonneg h0 (by linarith : 0 ≤ 1 - 2 * ha_sa.eigenvalues j)
      linarith
  have hss_p_e0 : ss (p - e0) ≤ 2 * ss (p - a) := by
    have horth : ((p - a)ᴴ * (a - e0)).trace = 0 := by
      have hblk : ∀ X : Matrix β β ℂ, (∀ i, X * E i = E i * X) → ((p - a) * X).trace = 0 := fun X hX => by
        calc ((p - a) * X).trace = (((∑ i : Fin m, E i) * (p - a)) * X).trace := by rw [hE_sum, one_mul]
          _ = ∑ i : Fin m, (E i * (p - a) * X).trace := by rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
          _ = ∑ i : Fin m, (E i * (p - a) * E i * X).trace := by
              refine Finset.sum_congr rfl fun i _ => ?_
              calc (E i * (p - a) * X).trace = ((E i * E i) * (p - a) * X).trace := by rw [(hE i).2]
                _ = (E i * (E i * (p - a) * X)).trace := by congr 1; simp only [Matrix.mul_assoc]
                _ = (E i * (p - a) * X * E i).trace := Matrix.trace_mul_comm (E i) _
                _ = (E i * (p - a) * E i * X).trace := by rw [Matrix.mul_assoc (E i * (p - a)) X (E i), hX i, ← Matrix.mul_assoc]
          _ = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hzero : E i * (p - a) * E i = 0 := by
                rw [mul_sub, sub_mul]
                have ha_i : E i * a * E i = E i * p * E i := by
                  dsimp only [a]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
                  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hE i).2, Matrix.mul_assoc, (hE i).2]
                  · intro j _ hji
                    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE_orth i j hji.symm, zero_mul, zero_mul, zero_mul]
                  · intro hi; exact (hi (Finset.mem_univ _)).elim
                rw [ha_i, sub_self]
              rw [hzero, zero_mul, Matrix.trace_zero]
      rw [Matrix.conjTranspose_sub, hp0.conjTranspose_eq, ha_sa.eq]
      exact hblk (a - e0) fun i => by rw [sub_mul, mul_sub, ha_comm i, he0_comm i]
    have hsp : p - e0 = (p - a) + (a - e0) := by abel
    rw [hsp, ss_add_eq', horth, Complex.zero_re, mul_zero, add_zero]
    linarith
  -- Rank adjustment inside the E i blocks to match projRank p
  have hrank_diff : |(projRank e0 he0 : ℝ) - (projRank p hp0 : ℝ)| ≤ 2 * ss (p - a) := by
    rw [projRank_cast he0, projRank_cast hp0]
    exact (proj_abs_trace_sub_le_dist_sq he0 hp0).trans (by
      have : ss (e0 - p) = ss (p - e0) := by rw [← ss_neg, neg_sub]
      linarith)
  have he_ex : ∃ e : Matrix β β ℂ, ∃ he : IsProj e, (∀ i, e * E i = E i * e) ∧
      projRank e he = projRank p hp0 ∧ ss (e - p) ≤ 4 * ss (p - a) := by
    by_cases hle : projRank e0 he0 ≤ projRank p hp0
    · -- Case 1: add k = projRank p - projRank e0 inside blocks (1 - e0) * E i
      let k := projRank p hp0 - projRank e0 he0
      let R : Fin m → Matrix β β ℂ := fun i => (1 - e0) * E i
      have hcomm1 : ∀ i, E i * (1 - e0) = (1 - e0) * E i := fun i => by
        rw [mul_sub, sub_mul, mul_one, one_mul, he0_comm i]
      have hR : ∀ i, IsProj (R i) := fun i => by
        refine ⟨by dsimp only [R]; rw [star_mul, he0.one_sub.1, (hE i).1, hcomm1 i], ?_⟩
        dsimp only [R]
        calc (1 - e0) * E i * ((1 - e0) * E i) = (1 - e0) * (E i * (1 - e0)) * E i := by simp only [Matrix.mul_assoc]
          _ = ((1 - e0) * (1 - e0)) * (E i * E i) := by rw [hcomm1 i]; simp only [Matrix.mul_assoc]
          _ = (1 - e0) * E i := by rw [he0.one_sub.2, (hE i).2]
      have hR_sum : ∑ i : Fin m, R i = 1 - e0 := by
        dsimp only [R]; rw [← Finset.mul_sum, hE_sum, mul_one]
      have hcap : k ≤ ∑ i : Fin m, projRank (R i) (hR i) := by
        have hsum_cast : ((∑ i : Fin m, projRank (R i) (hR i) : ℕ) : ℝ) = (Fintype.card β : ℝ) - (projRank e0 he0 : ℝ) := by
          rw [Nat.cast_sum]
          calc ∑ i : Fin m, (projRank (R i) (hR i) : ℝ) = ∑ i : Fin m, ((R i).trace).re :=
                Finset.sum_congr rfl fun i _ => projRank_cast (hR i)
            _ = ((1 - e0).trace).re := by rw [← Complex.re_sum, ← Matrix.trace_sum, hR_sum]
            _ = (Fintype.card β : ℝ) - (projRank e0 he0 : ℝ) := by
                rw [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re, projRank_cast he0]
        have hp_le_β : projRank p hp0 ≤ Fintype.card β := projRank_le_card hp0
        have h1 : ∑ i : Fin m, projRank (R i) (hR i) + projRank e0 he0 = Fintype.card β := by
          have : ((∑ i : Fin m, projRank (R i) (hR i) + projRank e0 he0 : ℕ) : ℝ) = (Fintype.card β : ℝ) := by
            rw [Nat.cast_add, hsum_cast]; linarith
          exact_mod_cast this
        omega
      obtain ⟨take, htake_le, htake_sum⟩ := finset_split_nat Finset.univ (fun i => projRank (R i) (hR i)) k hcap
      choose F hF hFR hFrank using fun i => proj_sub_of_rank (hR i) (htake_le i (Finset.mem_univ i))
      have hFE : ∀ i, F i * E i = F i := fun i => by
        calc F i * E i = (F i * R i) * E i := by rw [hFR i]
          _ = F i * ((1 - e0) * (E i * E i)) := by dsimp only [R]; simp only [Matrix.mul_assoc]
          _ = F i * R i := by rw [(hE i).2]
          _ = F i := hFR i
      have hEF : ∀ i, E i * F i = F i := fun i => proj_le_symm (hF i) (hE i) (hFE i)
      have hF_orth : ∀ i j, i ≠ j → F i * F j = 0 := fun i j hij => by
        calc F i * F j = (F i * E i) * (E j * F j) := by rw [hFE i, hEF j]
          _ = F i * (E i * E j) * F j := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hE_orth i j hij, mul_zero, zero_mul]
      let Fsum := ∑ i : Fin m, F i
      have hFsum : IsProj Fsum := proj_finset_sum Finset.univ F (fun i _ => hF i) (fun i _ j _ hij => hF_orth i j hij)
      have hFsum_e0 : Fsum * e0 = 0 := by
        dsimp only [Fsum]; rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        calc F i * e0 = (F i * R i) * e0 := by rw [hFR i]
          _ = F i * (E i * ((1 - e0) * e0)) := by
              dsimp only [R]; rw [← hcomm1 i]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [sub_mul, one_mul, he0.2, sub_self, mul_zero, mul_zero]
      have he0_Fsum : e0 * Fsum = 0 := by
        have := congrArg star hFsum_e0; rwa [star_mul, he0.1, hFsum.1, star_zero] at this
      let e := e0 + Fsum
      have he : IsProj e := proj_orth_add he0 hFsum he0_Fsum
      have he_comm : ∀ i, e * E i = E i * e := fun i => by
        dsimp only [e]; rw [add_mul, mul_add, he0_comm i]; congr 1
        dsimp only [Fsum]; rw [Finset.sum_mul, Finset.mul_sum]
        have hL : ∑ j : Fin m, F j * E i = F i := by
          rw [Finset.sum_eq_single i]
          · exact hFE i
          · intro j _ hji; rw [← hFE j, Matrix.mul_assoc, hE_orth j i hji, mul_zero]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        have hR' : ∑ j : Fin m, E i * F j = F i := by
          rw [Finset.sum_eq_single i]
          · exact hEF i
          · intro j _ hji; rw [← hEF j, ← Matrix.mul_assoc, hE_orth i j hji.symm, zero_mul]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        rw [hL, hR']
      have hFsum_tr : (Fsum.trace).re = (k : ℝ) := by
        dsimp only [Fsum]; rw [Matrix.trace_sum, Complex.re_sum]
        calc ∑ i : Fin m, ((F i).trace).re = ∑ i : Fin m, (take i : ℝ) :=
              Finset.sum_congr rfl fun i _ => by rw [← projRank_cast (hF i), hFrank i]
          _ = (k : ℝ) := by rw [← Nat.cast_sum, htake_sum]
      have he_rank : projRank e he = projRank p hp0 := by
        have h1 : (projRank e he : ℝ) = (projRank p hp0 : ℝ) := by
          rw [projRank_cast he]; dsimp only [e]
          rw [Matrix.trace_add, Complex.add_re, ← projRank_cast he0, hFsum_tr]
          have : (k : ℝ) = (projRank p hp0 : ℝ) - (projRank e0 he0 : ℝ) := by
            dsimp only [k]; rw [Nat.cast_sub hle]
          linarith
        exact_mod_cast h1
      have hss_ep : ss (e - p) ≤ 4 * ss (p - a) := by
        rw [proj_dist_sq he hp0]; dsimp only [e]
        rw [Matrix.trace_add, add_mul, Matrix.trace_add, Complex.add_re, Complex.add_re]
        have hdist0 : ss (e0 - p) = (e0.trace).re + (p.trace).re - 2 * ((e0 * p).trace).re := proj_dist_sq he0 hp0
        have hss_sym : ss (e0 - p) = ss (p - e0) := by rw [← ss_neg, neg_sub]
        have hFp_nn : 0 ≤ ((Fsum * p).trace).re := posSemidef_trace_mul_nonneg hFsum.posSemidef hp0.posSemidef
        have hk_le : (Fsum.trace).re ≤ 2 * ss (p - a) := by
          rw [hFsum_tr]; dsimp only [k]; rw [Nat.cast_sub hle]
          have := (abs_le.1 hrank_diff).1; linarith
        linarith
      exact ⟨e, he, he_comm, he_rank, hss_ep⟩
    · -- Case 2: subtract k = projRank e0 - projRank p inside blocks e0 * E i
      have hlt : projRank p hp0 < projRank e0 he0 := lt_of_not_ge hle
      let k := projRank e0 he0 - projRank p hp0
      let R : Fin m → Matrix β β ℂ := fun i => e0 * E i
      have hR : ∀ i, IsProj (R i) := fun i => by
        refine ⟨by dsimp only [R]; rw [star_mul, he0.1, (hE i).1, he0_comm i], ?_⟩
        dsimp only [R]
        calc e0 * E i * (e0 * E i) = e0 * (E i * e0) * E i := by simp only [Matrix.mul_assoc]
          _ = (e0 * e0) * (E i * E i) := by rw [← he0_comm i]; simp only [Matrix.mul_assoc]
          _ = e0 * E i := by rw [he0.2, (hE i).2]
      have hR_sum : ∑ i : Fin m, R i = e0 := by
        dsimp only [R]; rw [← Finset.mul_sum, hE_sum, mul_one]
      have hcap : k ≤ ∑ i : Fin m, projRank (R i) (hR i) := by
        have hsum_cast : ((∑ i : Fin m, projRank (R i) (hR i) : ℕ) : ℝ) = (projRank e0 he0 : ℝ) := by
          rw [Nat.cast_sum]
          calc ∑ i : Fin m, (projRank (R i) (hR i) : ℝ) = ∑ i : Fin m, ((R i).trace).re :=
                Finset.sum_congr rfl fun i _ => projRank_cast (hR i)
            _ = (e0.trace).re := by rw [← Complex.re_sum, ← Matrix.trace_sum, hR_sum]
            _ = (projRank e0 he0 : ℝ) := (projRank_cast he0).symm
        have h1 : ∑ i : Fin m, projRank (R i) (hR i) = projRank e0 he0 := by exact_mod_cast hsum_cast
        omega
      obtain ⟨take, htake_le, htake_sum⟩ := finset_split_nat Finset.univ (fun i => projRank (R i) (hR i)) k hcap
      choose F hF hFR hFrank using fun i => proj_sub_of_rank (hR i) (htake_le i (Finset.mem_univ i))
      have hFE : ∀ i, F i * E i = F i := fun i => by
        calc F i * E i = (F i * R i) * E i := by rw [hFR i]
          _ = F i * (e0 * (E i * E i)) := by dsimp only [R]; simp only [Matrix.mul_assoc]
          _ = F i * R i := by rw [(hE i).2]
          _ = F i := hFR i
      have hEF : ∀ i, E i * F i = F i := fun i => proj_le_symm (hF i) (hE i) (hFE i)
      have hF_orth : ∀ i j, i ≠ j → F i * F j = 0 := fun i j hij => by
        calc F i * F j = (F i * E i) * (E j * F j) := by rw [hFE i, hEF j]
          _ = F i * (E i * E j) * F j := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hE_orth i j hij, mul_zero, zero_mul]
      let Fsum := ∑ i : Fin m, F i
      have hFsum : IsProj Fsum := proj_finset_sum Finset.univ F (fun i _ => hF i) (fun i _ j _ hij => hF_orth i j hij)
      have hFsum_le : Fsum * e0 = Fsum := by
        dsimp only [Fsum]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc F i * e0 = (F i * R i) * e0 := by rw [hFR i]
          _ = F i * (e0 * (E i * e0)) := by dsimp only [R]; simp only [Matrix.mul_assoc]
          _ = F i * ((e0 * e0) * E i) := by rw [← he0_comm i]; simp only [Matrix.mul_assoc]
          _ = F i * R i := by rw [he0.2]
          _ = F i := hFR i
      let e := e0 - Fsum
      have he : IsProj e := proj_sub_isProj hFsum he0 hFsum_le
      have he_comm : ∀ i, e * E i = E i * e := fun i => by
        dsimp only [e]; rw [sub_mul, mul_sub, he0_comm i]; congr 1
        dsimp only [Fsum]; rw [Finset.sum_mul, Finset.mul_sum]
        have hL : ∑ j : Fin m, F j * E i = F i := by
          rw [Finset.sum_eq_single i]
          · exact hFE i
          · intro j _ hji; rw [← hFE j, Matrix.mul_assoc, hE_orth j i hji, mul_zero]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        have hR' : ∑ j : Fin m, E i * F j = F i := by
          rw [Finset.sum_eq_single i]
          · exact hEF i
          · intro j _ hji; rw [← hEF j, ← Matrix.mul_assoc, hE_orth i j hji.symm, zero_mul]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        rw [hL, hR']
      have hFsum_tr : (Fsum.trace).re = (k : ℝ) := by
        dsimp only [Fsum]; rw [Matrix.trace_sum, Complex.re_sum]
        calc ∑ i : Fin m, ((F i).trace).re = ∑ i : Fin m, (take i : ℝ) :=
              Finset.sum_congr rfl fun i _ => by rw [← projRank_cast (hF i), hFrank i]
          _ = (k : ℝ) := by rw [← Nat.cast_sum, htake_sum]
      have he_rank : projRank e he = projRank p hp0 := by
        have h1 : (projRank e he : ℝ) = (projRank p hp0 : ℝ) := by
          rw [projRank_cast he]; dsimp only [e]
          rw [Matrix.trace_sub, Complex.sub_re, ← projRank_cast he0, hFsum_tr]
          have : (k : ℝ) = (projRank e0 he0 : ℝ) - (projRank p hp0 : ℝ) := by
            dsimp only [k]; rw [Nat.cast_sub hlt.le]
          linarith
        exact_mod_cast h1
      have hss_ep : ss (e - p) ≤ 4 * ss (p - a) := by
        rw [proj_dist_sq he hp0]; dsimp only [e]
        rw [Matrix.trace_sub, sub_mul, Matrix.trace_sub, Complex.sub_re, Complex.sub_re]
        have hdist0 : ss (e0 - p) = (e0.trace).re + (p.trace).re - 2 * ((e0 * p).trace).re := proj_dist_sq he0 hp0
        have hss_sym : ss (e0 - p) = ss (p - e0) := by rw [← ss_neg, neg_sub]
        have hFp_le : ((Fsum * p).trace).re ≤ (Fsum.trace).re := proj_trace_mul_le_left hFsum hp0
        have hk_le : (Fsum.trace).re ≤ 2 * ss (p - a) := by
          rw [hFsum_tr]; dsimp only [k]; rw [Nat.cast_sub hlt.le]
          have := (abs_le.1 hrank_diff).2; linarith
        linarith
      exact ⟨e, he, he_comm, he_rank, hss_ep⟩
  obtain ⟨e, he, he_comm, he_rank, hss_ep⟩ := he_ex
  -- Complete e * Y_A s0 to partial isometry Z : P → e
  have hrank_Pe : projRank P hY = projRank e he := by
    rw [he_rank]
    have h1 : (projRank P hY : ℝ) = (projRank p hp0 : ℝ) := by
      rw [projRank_cast hY, projRank_cast hp0, hp0_tr]
    exact_mod_cast h1
  have hYA0_P : Y_A s0 * P = Y_A s0 := by
    have h0 : ss (Y_A s0 * (1 - P)) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hY.one_sub.conjTranspose_eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (Y_A s0)ᴴ (Y_A s0), hYA0_init, ← Matrix.mul_assoc (1 - P) P (1 - P)]
      have : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hY.2, sub_self]
      rw [this, zero_mul, Matrix.trace_zero, Complex.zero_re]
    have h1 := (ss_eq_zero_iff (Y_A s0 * (1 - P))).1 h0
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1; exact h1.symm
  have hYA0_op : OpBound (Y_A s0) 1 := by
    refine opBound_of_conjTranspose_mul_le (by norm_num) ?_
    rw [hYA0_init]; simpa using hY.one_sub.posSemidef
  obtain ⟨Z, hZZ1, hZZ2, hZP, heZ, _, hZ_dist⟩ :=
    isometry_completion_of_eq_rank hY he hrank_Pe (e * Y_A s0)
      (by rw [Matrix.mul_assoc, hYA0_P]) (by rw [← Matrix.mul_assoc, he.2])
      (by simpa using opBound_mul he.opBound hYA0_op)
  have hss_Z_YA : ss (Z - Y_A s0) ≤ ss (e - p) := by
    have hsp : Z - Y_A s0 = (Z - e * Y_A s0) - (1 - e) * Y_A s0 := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    have horth : ((Z - e * Y_A s0)ᴴ * ((1 - e) * Y_A s0)).trace = 0 := by
      have h1 : e * (Z - e * Y_A s0) = Z - e * Y_A s0 := by
        rw [Matrix.mul_sub, heZ, ← Matrix.mul_assoc, he.2]
      rw [← h1, Matrix.conjTranspose_mul, he.conjTranspose_eq]
      have h2 : (Z - e * Y_A s0)ᴴ * e * ((1 - e) * Y_A s0) =
          (Z - e * Y_A s0)ᴴ * (e * (1 - e)) * Y_A s0 := by simp only [Matrix.mul_assoc]
      have he1e : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.2, sub_self]
      rw [h2, he1e]; simp
    have hpyth : ss (Y_A s0) = ss (e * Y_A s0) + ss ((1 - e) * Y_A s0) := by
      have h1 : Y_A s0 = e * Y_A s0 + (1 - e) * Y_A s0 := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
      have ho : ((e * Y_A s0)ᴴ * ((1 - e) * Y_A s0)).trace = 0 := by
        rw [Matrix.conjTranspose_mul, he.conjTranspose_eq]
        have : (Y_A s0)ᴴ * e * ((1 - e) * Y_A s0) = (Y_A s0)ᴴ * (e * (1 - e)) * Y_A s0 := by simp only [Matrix.mul_assoc]
        have he1e : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.2, sub_self]
        rw [this, he1e]; simp
      conv_lhs => rw [h1]
      rw [ss_add_eq', ho, Complex.zero_re, mul_zero, add_zero]
    have hss_YA : ss (Y_A s0) = ss P := by
      rw [← re_trace_conjTranspose_mul_self, hYA0_init, hY.ss_eq_re_trace]
    have h1e_YA : ss ((1 - e) * Y_A s0) = (1 / 2 : ℝ) * ss (e - p) := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, he.one_sub.conjTranspose_eq]
      have htr1 : ((Y_A s0)ᴴ * (1 - e) * ((1 - e) * Y_A s0)).trace = ((1 - e) * p).trace := by
        rw [Matrix.mul_assoc (Y_A s0)ᴴ (1 - e), ← Matrix.mul_assoc (1 - e) (1 - e), he.one_sub.2,
          Matrix.trace_mul_comm (Y_A s0)ᴴ]
        dsimp only [p, p_A]; simp only [Matrix.mul_assoc]
      rw [htr1, sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re, proj_dist_sq he hp0]
      have htr_eq : (e.trace).re = (p.trace).re := by
        rw [← projRank_cast he, ← projRank_cast hp0, he_rank]
      linarith
    rw [hsp, ss_sub_eq', horth, Complex.zero_re, mul_zero, sub_zero]
    linarith
  have hI_Z : interDefect u v Z ≤ 2 * Real.exp (4 * t) * interDefect u v Y + 88 / Real.sqrt t := by
    have h1 : interDefect u v Z ≤ 2 * interDefect u v (Y_A s0) + 2 * interDefect u v (Z - Y_A s0) := by
      have : Z = Y_A s0 + (Z - Y_A s0) := by abel
      conv_lhs => rw [this]
      exact interDefect_add_le u v (Y_A s0) (Z - Y_A s0)
    have h2 : interDefect u v (Z - Y_A s0) ≤ ss (Z - Y_A s0) / (Fintype.card α : ℝ) :=
      interDefect_le_ss_div hu hv (Z - Y_A s0)
    have h3 : ss (Z - Y_A s0) / (Fintype.card α : ℝ) ≤ 44 / Real.sqrt t := by
      have hss44 : ss (Z - Y_A s0) ≤ (44 / Real.sqrt t) * (Fintype.card α : ℝ) := by
        have h44 : 4 * ((11 / Real.sqrt t) * (Fintype.card α : ℝ)) = (44 / Real.sqrt t) * (Fintype.card α : ℝ) := by ring
        have := hss_Z_YA.trans hss_ep; rw [hss_pa] at this; linarith
      exact (div_le_iff₀ hd).2 hss44
    have h88 : 2 * (44 / Real.sqrt t) = 88 / Real.sqrt t := by ring
    linarith
  exact ⟨Z, hZZ1, fun i => by rw [hZZ2]; exact he_comm i, hI_Z⟩

set_option maxHeartbeats 600000 in
theorem proof_H3 :
    OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  classical
  refine ⟨770, by norm_num, ?_⟩
  intro d m hd ι _ _ u q R s hs0 hs_le hq_raw hR_psd hR_ge hq_tr_le E hq_E
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hι' : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hq : ∀ i, IsProj (q i) := hq_raw
  -- Step 1: Orthonormal frames J i and direct sum space β = Σ i, Fin (projRank (q i))
  choose J hJ1 hJ2 using fun i => proj_orthonormal_frame (hq i)
  let β := Σ i : Fin m, Fin (projRank (q i) (hq i))
  have hdim_β : Fintype.card β ≤ 3 * Fintype.card (Fin d) := by
    simp only [β, Fintype.card_sigma, Fintype.card_fin]
    have h1 : (∑ i : Fin m, (projRank (q i) (hq i) : ℝ)) ≤ 3 * (d : ℝ) := by
      have hsum : ∑ i : Fin m, (projRank (q i) (hq i) : ℝ) = ∑ i : Fin m, ((q i).trace).re :=
        Finset.sum_congr rfl fun i _ => projRank_cast (hq i)
      rw [hsum]; exact (div_le_iff₀ hd').1 hq_tr_le
    have h2 : ((∑ i : Fin m, projRank (q i) (hq i) : ℕ) : ℝ) ≤ ((3 * d : ℕ) : ℝ) := by
      push_cast; exact h1
    exact_mod_cast h2
  -- Step 2: Unitary completions w_ai on q i and block-diagonal unitaries v a on β
  choose w hw1 hw2 hwq hqw _ hw_qu hwu_q using fun (a : ι) (i : Fin m) =>
    unitary_completion_proj (hq i) (u a).2
  let vBlk : ι → (i : Fin m) → Matrix (Fin (projRank (q i) (hq i))) (Fin (projRank (q i) (hq i))) ℂ :=
    fun a i => (J i)ᴴ * w a i * J i
  have hvBlk_unit : ∀ a i, (vBlk a i)ᴴ * vBlk a i = 1 := fun a i => by
    dsimp only [vBlk]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (J i)ᴴ * ((w a i)ᴴ * J i) * ((J i)ᴴ * w a i * J i)
        = (J i)ᴴ * (w a i)ᴴ * (J i * (J i)ᴴ) * w a i * J i := by simp only [Matrix.mul_assoc]
      _ = (J i)ᴴ * ((w a i)ᴴ * (q i * w a i)) * J i := by rw [hJ2 i]; simp only [Matrix.mul_assoc]
      _ = (J i)ᴴ * ((w a i)ᴴ * w a i) * J i := by rw [hqw a i]
      _ = (J i)ᴴ * (J i * (J i)ᴴ) * J i := by
          rw [← Matrix.star_eq_conjTranspose, hw1 a i]
          conv_lhs => arg 1; arg 2; rw [← hJ2 i]
      _ = ((J i)ᴴ * J i) * ((J i)ᴴ * J i) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJ1 i, mul_one]
  let v : ι → Matrix β β ℂ := fun a p1 p2 =>
    if h : p1.1 = p2.1 then vBlk a p1.1 p1.2 (h ▸ p2.2) else 0
  have hv_unit : ∀ a, v a ∈ Matrix.unitaryGroup β ℂ := fun a => by
    rw [Matrix.mem_unitaryGroup_iff']
    change (v a)ᴴ * v a = 1
    ext ⟨i1, k1⟩ ⟨i2, k2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    dsimp only [β]; rw [Fintype.sum_sigma]; dsimp only [v]
    by_cases hi : i1 = i2
    · subst hi
      rw [Finset.sum_eq_single i1]
      · simp only [↓reduceDIte, Sigma.mk.injEq, heq_eq_eq, true_and]
        have h1 := congrFun (congrFun (hvBlk_unit a i1) k1) k2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
      · intro j _ hji; refine Finset.sum_eq_zero fun k _ => ?_; simp [hji]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hne : (⟨i1, k1⟩ : β) ≠ ⟨i2, k2⟩ := fun h => hi (congrArg Sigma.fst h)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hj : j = i1
      · subst hj; simp [hi]
      · simp [hj]
  let E_blk : Fin m → Matrix β β ℂ := fun i p1 p2 =>
    if p1 = p2 ∧ p1.1 = i then 1 else 0
  have hE_blk : ∀ i, IsProj (E_blk i) := fun i => by
    refine ⟨?_, ?_⟩
    · change (E_blk i)ᴴ = E_blk i; ext p1 p2
      simp only [Matrix.conjTranspose_apply]; dsimp only [E_blk]
      by_cases h : p1 = p2 ∧ p1.1 = i
      · obtain ⟨rfl, rfl⟩ := h; simp
      · have h' : ¬ (p2 = p1 ∧ p2.1 = i) := fun ⟨a, b⟩ => h ⟨a.symm, a ▸ b⟩
        simp [h, h']
    · ext p1 p2
      simp only [Matrix.mul_apply]; dsimp only [E_blk]
      rw [Finset.sum_eq_single p1]
      · by_cases h : p1 = p2 ∧ p1.1 = i
        · obtain ⟨rfl, rfl⟩ := h; simp
        · by_cases hp : p1.1 = i
          · simp [hp]
          · simp [hp]
      · intro q _ hqp; simp [hqp.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hE_orth : ∀ i j, i ≠ j → E_blk i * E_blk j = 0 := fun i j hij => by
    ext p1 p2
    simp only [Matrix.mul_apply, Matrix.zero_apply]; dsimp only [E_blk]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h : p1 = q ∧ p1.1 = i
    · obtain ⟨rfl, rfl⟩ := h; simp [hij]
    · simp [h]
  have hE_sum : ∑ i : Fin m, E_blk i = 1 := by
    ext p1 p2
    simp only [Matrix.sum_apply, Matrix.one_apply]; dsimp only [E_blk]
    rw [Finset.sum_eq_single p1.1]
    · by_cases h : p1 = p2 <;> simp [h]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hEv : ∀ a i, v a * E_blk i = E_blk i * v a := fun a i => by
    ext p1 p2
    simp only [Matrix.mul_apply]; dsimp only [E_blk]
    have hL : ∑ q : β, v a p1 q * (if q = p2 ∧ q.1 = i then (1 : ℂ) else 0) =
        v a p1 p2 * (if p2.1 = i then 1 else 0) := by
      rw [Finset.sum_eq_single p2]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ q : β, (if p1 = q ∧ p1.1 = i then (1 : ℂ) else 0) * v a q p2 =
        (if p1.1 = i then 1 else 0) * v a p1 p2 := by
      rw [Finset.sum_eq_single p1]
      · simp
      · intro q _ hqp; simp [hqp.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]; dsimp only [v]
    by_cases h12 : p1.1 = p2.1
    · rw [dif_pos h12]
      by_cases hi1 : p1.1 = i
      · rw [if_pos hi1, if_pos (h12 ▸ hi1), one_mul, mul_one]
      · rw [if_neg hi1, if_neg (fun h => hi1 (h12.symm ▸ h)), zero_mul, mul_zero]
    · rw [dif_neg h12, zero_mul, mul_zero]
  -- Step 3: Stacking map F : Fin d → β and clipped contraction C
  let F : Matrix β (Fin d) ℂ := fun p c => (J p.1)ᴴ p.2 c
  have hFF : Fᴴ * F = ∑ i : Fin m, q i := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
    dsimp only [β]; rw [Fintype.sum_sigma]; dsimp only [F]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congrFun (congrFun (hJ2 i) r) c
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
  have hI_F : interDefect (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) v F ≤ s := by
    have hcomm_a : ∀ a : ι, ss (v a * F - F * (u a : Matrix (Fin d) (Fin d) ℂ)) ≤
        ∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - q i * (u a : Matrix (Fin d) (Fin d) ℂ)) := fun a => by
      dsimp only [ss]; rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun i _ => ?_
      have hentry : ∀ k c, (v a * F - F * (u a : Matrix (Fin d) (Fin d) ℂ)) ⟨i, k⟩ c =
          ((J i)ᴴ * (w a i - q i * (u a : Matrix (Fin d) (Fin d) ℂ))) k c := fun k c => by
        simp only [Matrix.sub_apply, Matrix.mul_apply]
        dsimp only [β]; rw [Fintype.sum_sigma]; dsimp only [F, v]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceDIte]
          have hJq : (J i)ᴴ * q i = (J i)ᴴ := by
            conv_lhs => arg 2; rw [← hJ2 i]
            rw [← Matrix.mul_assoc, hJ1 i, Matrix.one_mul]
          have hL := congrFun (congrFun (show vBlk a i * (J i)ᴴ = (J i)ᴴ * w a i by
            dsimp only [vBlk]; rw [Matrix.mul_assoc, hJ2 i, Matrix.mul_assoc, hwq a i]) k) c
          have hR := congrFun (congrFun (show (J i)ᴴ * (u a : Matrix (Fin d) (Fin d) ℂ) = (J i)ᴴ * (q i * (u a : Matrix (Fin d) (Fin d) ℂ)) by
            rw [← Matrix.mul_assoc (J i)ᴴ (q i), hJq]) k) c
          simp only [Matrix.mul_apply] at hL hR
          rw [hL, hR, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [mul_sub]
        · intro j _ hji; refine Finset.sum_eq_zero fun k' _ => ?_; simp [Ne.symm hji]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hss_eq : ∑ k : Fin (projRank (q i) (hq i)), ∑ c : Fin d,
            ‖(v a * F - F * (u a : Matrix (Fin d) (Fin d) ℂ)) ⟨i, k⟩ c‖ ^ 2 =
          ss ((J i)ᴴ * (w a i - q i * (u a : Matrix (Fin d) (Fin d) ℂ))) := by
        dsimp only [ss]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by rw [hentry k c]
      rw [hss_eq]
      have hJ_op : OpBound (J i)ᴴ 1 := by
        refine opBound_conjTranspose (opBound_of_conjTranspose_mul_le (by norm_num) ?_)
        rw [hJ1 i]; simp [Matrix.PosSemidef.zero]
      have h1 := ss_mul_left_le' hJ_op (w a i - q i * (u a : Matrix (Fin d) (Fin d) ℂ))
      rw [one_pow, one_mul] at h1
      exact h1.trans (hw_qu a i)
    dsimp only [interDefect]; simp only [Fintype.card_fin]
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hcomm_a a
    rw [Finset.sum_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ)))
    conv_rhs at h2 => rw [Finset.mul_sum]
    exact h2.trans (by simpa [E, ss] using hq_E)
  let clip1 : ℝ → ℝ := fun z => max (-1) (min 1 z)
  have hclip1_odd : ∀ z, clip1 (-z) = -clip1 z := fun z => by
    dsimp only [clip1]
    rcases le_total z (-1) with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num), min_eq_right (by linarith), max_eq_left h1]; norm_num
    · rcases le_total 1 z with h2 | h2
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h2, max_eq_right (by norm_num)]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h2, max_eq_right h1]
  have hclip1_lip : ∀ a b, |clip1 a - clip1 b| ≤ 1 * |a - b| := fun a b => by
    rw [one_mul]; dsimp only [clip1]
    have h1 : |min 1 a - min 1 b| ≤ |a - b| := by
      rw [abs_le]
      have ha := (abs_le.1 (le_refl |a - b|)).1; have hb := (abs_le.1 (le_refl |a - b|)).2
      constructor
      · have : min 1 b - |a - b| ≤ min 1 a := le_min (by linarith [min_le_left 1 b, abs_nonneg (a - b)]) (by linarith [min_le_right 1 b])
        linarith
      · have : min 1 a - |a - b| ≤ min 1 b := le_min (by linarith [min_le_left 1 a, abs_nonneg (a - b)]) (by linarith [min_le_right 1 a])
        linarith
    have h2 : |max (-1) (min 1 a) - max (-1) (min 1 b)| ≤ |min 1 a - min 1 b| := by
      rw [abs_le]
      have ha := (abs_le.1 (le_refl |min 1 a - min 1 b|)).1; have hb := (abs_le.1 (le_refl |min 1 a - min 1 b|)).2
      constructor
      · have : max (-1) (min 1 b) ≤ max (-1) (min 1 a) + |min 1 a - min 1 b| :=
          max_le (by linarith [le_max_left (-1) (min 1 a), abs_nonneg (min 1 a - min 1 b)]) (by linarith [le_max_right (-1) (min 1 a)])
        linarith
      · have : max (-1) (min 1 a) ≤ max (-1) (min 1 b) + |min 1 a - min 1 b| :=
          max_le (by linarith [le_max_left (-1) (min 1 b), abs_nonneg (min 1 a - min 1 b)]) (by linarith [le_max_right (-1) (min 1 b)])
        linarith
    exact h2.trans h1
  let C := rectOddFn F clip1
  have hI_C : interDefect (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) v C ≤ s := by
    have hle : interDefect (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) v C ≤
        interDefect (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) v F := by
      dsimp only [interDefect]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
      have h1 : ss (v a * C - C * (u a : Matrix (Fin d) (Fin d) ℂ)) =
          ss (v a * C * star (u a : Matrix (Fin d) (Fin d) ℂ) - C) := by
        rw [← ss_mul_unitary' (Unitary.star_mem (u a).2), Matrix.sub_mul,
          Matrix.mul_assoc C (u a : Matrix (Fin d) (Fin d) ℂ) (star (u a : Matrix (Fin d) (Fin d) ℂ)),
          Unitary.mul_star_self_of_mem (u a).2, Matrix.mul_one]
      have h2 : ss (v a * F - F * (u a : Matrix (Fin d) (Fin d) ℂ)) =
          ss (v a * F * star (u a : Matrix (Fin d) (Fin d) ℂ) - F) := by
        rw [← ss_mul_unitary' (Unitary.star_mem (u a).2), Matrix.sub_mul,
          Matrix.mul_assoc F (u a : Matrix (Fin d) (Fin d) ℂ) (star (u a : Matrix (Fin d) (Fin d) ℂ)),
          Unitary.mul_star_self_of_mem (u a).2, Matrix.mul_one]
      rw [h1]; dsimp only [C]
      rw [← rectOddFn_mul_unitary F clip1 (Unitary.star_mem (u a).2) (hv_unit a)]
      have hlip := rectOddFn_lipschitz (v a * F * star (u a : Matrix (Fin d) (Fin d) ℂ)) F hclip1_odd (by norm_num) hclip1_lip
      rw [one_pow, one_mul, ← h2] at hlip; exact hlip
    exact hle.trans hI_F
  -- Step 4: Scale parameters L = log(1/s) ≥ 16, t = L/16 ≥ 1, a = s^(1/8) = exp(-L/8) ≤ 1/4
  let L : ℝ := Real.log (1 / s)
  have hL_ge16 : 16 ≤ L := by
    dsimp only [L]
    have h1 : Real.exp 16 ≤ 1 / s := by
      rw [le_div_iff₀ hs0]
      have h2 := mul_le_mul_of_nonneg_left hs_le (Real.exp_pos 16).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have h2 := Real.log_le_log (Real.exp_pos 16) h1
    rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := by linarith
  have hrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.2 hL_pos
  let t : ℝ := L / 16
  have ht_ge1 : 1 ≤ t := by dsimp only [t]; linarith
  let a : ℝ := Real.exp (-L / 8)
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_le : a ≤ 1 / 4 := by
    dsimp only [a]
    have h1 : Real.exp (-L / 8) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      have h3 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by
        have := Real.add_one_le_exp (1 : ℝ); nlinarith
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 : ℝ) = 2 by norm_num] at h3
      norm_num; exact h3
    exact h1.trans h2
  -- Step 5: Polar coarea on [a, 2a]
  obtain ⟨b, ⟨hb_lo, hb_hi⟩, hY_init, hY_I⟩ :=
    polar_coarea hdim_β (fun r => (u r).2) hv_unit C ha_pos ha_le
  let f_b : ℝ → ℝ := fun z => if b ≤ z then 1 else if z ≤ -b then -1 else 0
  let Y := rectOddFn C f_b
  have hY_proj : IsProj (Yᴴ * Y) := by
    rw [hY_init]; exact IsProj.hermFn_indicator _ _ _
  have hb_lt1 : b < 1 := by linarith
  have hY_uncov : ((1 - Yᴴ * Y).trace).re / (d : ℝ) ≤ (R.trace).re / (d : ℝ) + 4 * a := by
    have hCC : Cᴴ * C = hermFn (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian (fun lam => min lam 1) := by
      dsimp only [C]; rw [rectOddFn_conjTranspose_mul_self]
      refine hermFn_congr (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian fun j => ?_
      have hj := (posSemidef_conjTranspose_mul_self F).isHermitian.posSemidef_iff_eigenvalues_nonneg.1
        (posSemidef_conjTranspose_mul_self F) j
      by_cases h0 : 0 < (posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j
      · simp only [h0, ↓reduceIte, clip1]
        have hnn : 0 ≤ Real.sqrt ((posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j) := Real.sqrt_nonneg _
        rw [max_eq_right (le_min (by norm_num) (by linarith))]
        by_cases h1 : (posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j ≤ 1
        · have hrt1 : Real.sqrt ((posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j) ≤ 1 := by
            have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_one] at this
          rw [min_eq_right hrt1, min_eq_left h1, Real.sq_sqrt hj]
        · have h1' : 1 ≤ (posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j := le_of_not_ge h1
          have hrt1 : 1 ≤ Real.sqrt ((posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j) := by
            have := Real.sqrt_le_sqrt h1'; rwa [Real.sqrt_one] at this
          rw [min_eq_left hrt1, min_eq_right h1', one_pow]
      · have hzero : (posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j = 0 := le_antisymm (le_of_not_gt h0) hj
        simp [hzero]
    have hYY_Sq : Yᴴ * Y = hermFn (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian
        (fun lam => if b ^ 2 ≤ lam then 1 else 0) := by
      rw [hY_init]
      have heq := hermFn_eq_of_eq hCC (posSemidef_conjTranspose_mul_self C).isHermitian
        (hermFn_isHermitian (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian (fun lam => min lam 1))
        (fun lam => if b ^ 2 ≤ lam then 1 else 0)
      rw [heq, hermFn_comp]
      refine hermFn_congr (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian fun j => ?_
      dsimp only [Function.comp_apply]
      have hb2_lt1 : b ^ 2 < 1 := by nlinarith
      by_cases h1 : b ^ 2 ≤ (posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j
      · have : b ^ 2 ≤ min ((posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j) 1 := le_min h1 hb2_lt1.le
        simp [h1, this]
      · have : ¬ b ^ 2 ≤ min ((posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j) 1 :=
          fun hm => h1 (hm.trans (min_le_left _ _))
        simp [h1, this]
    have hA_sa : ((1 : Matrix (Fin d) (Fin d) ℂ) - Fᴴ * F).IsHermitian :=
      Matrix.isHermitian_one.sub (posSemidef_conjTranspose_mul_self F).isHermitian
    have hposPart_eq : hermFn (1 - Fᴴ * F) hA_sa (fun z => max z 0) =
        hermFn (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian (fun lam => max (1 - lam) 0) := by
      have hid_fn : hermFn (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian (fun lam => lam) = Fᴴ * F :=
        hermFn_id _ _
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) - Fᴴ * F =
          hermFn (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian (fun lam => 1 - lam) := by
        rw [← hermFn_sub, hermFn_one, hid_fn]
      exact (hermFn_eq_of_eq h1 hA_sa (hermFn_isHermitian _ _ _) (fun z => max z 0)).trans (hermFn_comp _ _ _ _)
    have hpt_le : (hermFn (1 - Fᴴ * F) hA_sa (fun z => max z 0) + ((2 * b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (1 - Yᴴ * Y)).PosSemidef := by
      rw [hposPart_eq, hYY_Sq]
      have hrew : hermFn (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian (fun lam => max (1 - lam) 0) +
            ((2 * b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
            (1 - hermFn (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian (fun lam => if b ^ 2 ≤ lam then 1 else 0)) =
          hermFn (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian
            (fun lam => max (1 - lam) 0 + 2 * b - (1 - if b ^ 2 ≤ lam then 1 else 0)) := by
        rw [← hermFn_const (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian (2 * b),
          ← hermFn_one (Fᴴ * F) (posSemidef_conjTranspose_mul_self F).isHermitian,
          hermFn_add, hermFn_sub, hermFn_sub]
      rw [hrew]
      refine hermFn_posSemidef_of_nonneg _ _ _ fun j => ?_
      have hb0 : 0 < b := lt_trans ha_pos hb_lo
      split_ifs with h
      · have := le_max_right (1 - (posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j) 0
        linarith
      · have hlt : (posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j < b ^ 2 := lt_of_not_ge h
        have := le_max_left (1 - (posSemidef_conjTranspose_mul_self F).isHermitian.eigenvalues j) 0
        nlinarith
    have htr1 := posSemidef_re_trace_nonneg hpt_le
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Fintype.card_fin, Complex.natCast_re] at htr1
    have htr_R : ((hermFn (1 - Fᴴ * F) hA_sa (fun z => max z 0)).trace).re ≤ (R.trace).re :=
      hermFn_posPart_trace_le hA_sa hR_psd (by rw [hFF]; exact hR_ge)
    have hdiv := div_le_div_of_nonneg_right (by linarith : ((1 - Yᴴ * Y).trace).re ≤ (R.trace).re + 2 * b * (d : ℝ)) hd'.le
    rw [add_div, mul_div_cancel_right₀ _ hd'.ne'] at hdiv
    linarith
  -- Step 6: Selection lemma on Y with t = L / 16
  obtain ⟨Z, hZ_init, hZ_comm, hZ_I⟩ :=
    lemma_selection hdim_β (fun r => (u r).2) hv_unit E_blk hE_blk hE_orth hE_sum hEv Y hY_proj ht_ge1
  have ha_bound : a ≤ 8 / Real.sqrt L := by
    dsimp only [a]
    have hexp_ge : L / 8 ≤ Real.exp (L / 8) := by linarith [Real.add_one_le_exp (L / 8)]
    have h1 : Real.exp (-L / 8) ≤ 8 / L := by
      have : -L / 8 = -(L / 8) := by ring
      rw [this, Real.exp_neg, show 8 / L = (L / 8)⁻¹ by field_simp [hL_pos.ne']]
      exact inv_anti₀ (by positivity) hexp_ge
    have hL_ge_rt : Real.sqrt L ≤ L := by
      have hrt1 : 1 ≤ Real.sqrt L := by
        have := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ L); rwa [Real.sqrt_one] at this
      have := mul_le_mul_of_nonneg_left hrt1 (Real.sqrt_nonneg L)
      rwa [mul_one, Real.mul_self_sqrt hL_pos.le] at this
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hrtL_pos hL_ge_rt)
  have hZ_I_bound : interDefect (fun r => (u r : Matrix (Fin d) (Fin d) ℂ)) v Z ≤ 384 / Real.sqrt L := by
    have h1 : Real.exp (4 * t) * Real.sqrt s / a = a := by
      have hs_eq : s = Real.exp (-L) := by
        dsimp only [L]; rw [Real.log_div one_ne_zero hs0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hs0]
      have hrt_s : Real.sqrt s = Real.exp (-L / 2) := by
        have hsq : Real.exp (-L / 2) ^ 2 = Real.exp (-L) := by rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hs_eq, ← hsq, Real.sqrt_sq (Real.exp_pos _).le]
      dsimp only [t, a]; rw [hrt_s]
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    have hY_I' : interDefect (fun r => (u r : Matrix (Fin d) (Fin d) ℂ)) v Y ≤ 2 * Real.sqrt s / a :=
      hY_I.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hI_C) (by norm_num)) ha_pos.le)
    have h2 : 2 * Real.exp (4 * t) * interDefect (fun r => (u r : Matrix (Fin d) (Fin d) ℂ)) v Y ≤ 4 * a := by
      have hmul := mul_le_mul_of_nonneg_left hY_I' (by positivity : (0 : ℝ) ≤ 2 * Real.exp (4 * t))
      have hrew : 2 * Real.exp (4 * t) * (2 * Real.sqrt s / a) = 4 * (Real.exp (4 * t) * Real.sqrt s / a) := by ring
      rw [hrew, h1] at hmul; exact hmul
    have h3 : 88 / Real.sqrt t = 352 / Real.sqrt L := by
      dsimp only [t]
      rw [Real.sqrt_div hL_pos.le, show Real.sqrt (16 : ℝ) = 4 by norm_num]
      field_simp [hrtL_pos.ne']; ring
    have h4a : 4 * a ≤ 32 / Real.sqrt L := by
      have := mul_le_mul_of_nonneg_left ha_bound (by norm_num : (0 : ℝ) ≤ 4)
      have h32 : 4 * (8 / Real.sqrt L) = 32 / Real.sqrt L := by ring
      linarith
    have hsum384 : 32 / Real.sqrt L + 352 / Real.sqrt L = 384 / Real.sqrt L := by ring
    linarith
  -- Step 7: Extract V i = J i * slice_i Z and verify all 6 conclusions of H3
  let slice : (i : Fin m) → Matrix β (Fin d) ℂ → Matrix (Fin (projRank (q i) (hq i))) (Fin d) ℂ :=
    fun i X k c => X ⟨i, k⟩ c
  let V : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => J i * slice i Z
  have hVi_init : ∀ i, star (V i) * V i = Zᴴ * E_blk i * Z := fun i => by
    dsimp only [V]
    change (J i * slice i Z)ᴴ * (J i * slice i Z) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (J i)ᴴ (J i), hJ1 i, Matrix.one_mul]
    ext r c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    dsimp only [slice, E_blk]
    have hinner : ∀ q1 : β, (∑ q2 : β, star (Z q2 r) * (if q2 = q1 ∧ q2.1 = i then (1 : ℂ) else 0)) * Z q1 c =
        if q1.1 = i then star (Z q1 r) * Z q1 c else 0 := fun q1 => by
      rw [Finset.sum_eq_single q1]
      · simp only [true_and]; by_cases h : q1.1 = i <;> simp [h]
      · intro q2 _ hq2; simp [hq2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    dsimp only [β]; rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; exact Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hZ_proj : IsProj (Zᴴ * Z) := hZ_init.symm ▸ hY_proj
  have hZ_right : Z * (Zᴴ * Z) = Z := by
    have h0 : ss (Z * (1 - Zᴴ * Z)) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hZ_proj.one_sub.conjTranspose_eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ Z, ← Matrix.mul_assoc (1 - Zᴴ * Z) (Zᴴ * Z) (1 - Zᴴ * Z)]
      have : (1 - Zᴴ * Z) * (Zᴴ * Z) = 0 := by rw [sub_mul, one_mul, hZ_proj.2, sub_self]
      rw [this, zero_mul, Matrix.trace_zero, Complex.zero_re]
    have h1 := (ss_eq_zero_iff (Z * (1 - Zᴴ * Z))).1 h0
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1; exact h1.symm
  have hV_init_prod : ∀ i j, (star (V i) * V i) * (star (V j) * V j) =
      if i = j then star (V i) * V i else 0 := fun i j => by
    rw [hVi_init i, hVi_init j]
    calc Zᴴ * E_blk i * Z * (Zᴴ * E_blk j * Z)
        = Zᴴ * E_blk i * ((Z * Zᴴ) * E_blk j) * Z := by simp only [Matrix.mul_assoc]
      _ = Zᴴ * E_blk i * (E_blk j * (Z * Zᴴ)) * Z := by rw [hZ_comm j]
      _ = Zᴴ * (E_blk i * E_blk j) * (Z * (Zᴴ * Z)) := by simp only [Matrix.mul_assoc]
      _ = Zᴴ * (E_blk i * E_blk j) * Z := by rw [hZ_right]
      _ = if i = j then Zᴴ * E_blk i * Z else 0 := by
          split_ifs with hij
          · subst hij; rw [(hE_blk i).2]
          · rw [hE_orth i j hij, Matrix.mul_zero, Matrix.zero_mul]
  have hV_range_proj : ∀ i, (V i * star (V i)) * (V i * star (V i)) = V i * star (V i) := fun i => by
    have h1 := hV_init_prod i i; rw [if_pos rfl] at h1
    have hVi_P : V i * (star (V i) * V i) = V i := by
      have hP : IsProj (star (V i) * V i) :=
        ⟨by rw [star_mul, star_star], h1⟩
      have h0 : ss (V i * (1 - star (V i) * V i)) = 0 := by
        rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hP.one_sub.conjTranspose_eq,
          Matrix.mul_assoc, ← Matrix.mul_assoc (V i)ᴴ (V i), ← Matrix.star_eq_conjTranspose,
          ← Matrix.mul_assoc (1 - star (V i) * V i) (star (V i) * V i)]
        have : (1 - star (V i) * V i) * (star (V i) * V i) = 0 := by rw [sub_mul, one_mul, h1, sub_self]
        rw [this, zero_mul, Matrix.trace_zero, Complex.zero_re]
      have h2 := (ss_eq_zero_iff (V i * (1 - star (V i) * V i))).1 h0
      rw [mul_sub, mul_one, sub_eq_zero] at h2; exact h2.symm
    calc V i * star (V i) * (V i * star (V i)) = (V i * (star (V i) * V i)) * star (V i) := by simp only [Matrix.mul_assoc]
      _ = V i * star (V i) := by rw [hVi_P]
  have hV_range_le : ∀ i, (V i * star (V i)) * q i = V i * star (V i) := fun i => by
    dsimp only [V]
    change (J i * slice i Z) * (J i * slice i Z)ᴴ * q i = (J i * slice i Z) * (J i * slice i Z)ᴴ
    rw [Matrix.conjTranspose_mul]
    calc J i * slice i Z * ((slice i Z)ᴴ * (J i)ᴴ) * q i
        = J i * slice i Z * (slice i Z)ᴴ * ((J i)ᴴ * (J i * (J i)ᴴ)) := by
            conv_lhs => arg 2; rw [← hJ2 i]
            simp only [Matrix.mul_assoc]
      _ = J i * slice i Z * ((slice i Z)ᴴ * (J i)ᴴ) := by
            rw [← Matrix.mul_assoc (J i)ᴴ (J i), hJ1 i, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hV_sum_init : ∑ i : Fin m, star (V i) * V i = Yᴴ * Y := by
    calc ∑ i : Fin m, star (V i) * V i = ∑ i : Fin m, Zᴴ * E_blk i * Z :=
          Finset.sum_congr rfl fun i _ => hVi_init i
      _ = Zᴴ * (∑ i : Fin m, E_blk i) * Z := by rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      _ = Yᴴ * Y := by rw [hE_sum, Matrix.mul_one, hZ_init]
  have hV_uncov : ((1 - ∑ i : Fin m, star (V i) * V i).trace).re / (d : ℝ) ≤
      (R.trace).re / (d : ℝ) + 770 / Real.sqrt L := by
    rw [hV_sum_init]
    have : 4 * a ≤ 770 / Real.sqrt L := by
      have := mul_le_mul_of_nonneg_left ha_bound (by norm_num : (0 : ℝ) ≤ 4)
      have h32 : 4 * (8 / Real.sqrt L) = 32 / Real.sqrt L := by ring
      have hle : 32 / Real.sqrt L ≤ 770 / Real.sqrt L := div_le_div_of_nonneg_right (by norm_num) hrtL_pos.le
      linarith
    linarith
  have hV_E : ∑ i : Fin m, E (V i) ≤ 770 / Real.sqrt L := by
    have hZ_op : OpBound Z 1 := by
      refine opBound_of_conjTranspose_mul_le (by norm_num) ?_
      simpa using hZ_proj.one_sub.posSemidef
    have hcomm_a : ∀ a : ι, ∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) ≤
        2 * (∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - q i * (u a : Matrix (Fin d) (Fin d) ℂ))) +
        2 * ss (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ)) := fun a => by
      have hterm : ∀ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) ≤
          2 * ss ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - q i * (u a : Matrix (Fin d) (Fin d) ℂ)) +
          2 * ss (slice i (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ))) := fun i => by
        have hslice_vZ : slice i (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ)) =
            vBlk a i * slice i Z - slice i Z * (u a : Matrix (Fin d) (Fin d) ℂ) := by
          ext k c; dsimp only [slice]; simp only [Matrix.sub_apply, Matrix.mul_apply]
          dsimp only [β]; rw [Fintype.sum_sigma]; dsimp only [v]
          congr 1; rw [Finset.sum_eq_single i]
          · simp only [↓reduceDIte]; rfl
          · intro j _ hji; refine Finset.sum_eq_zero fun k' _ => ?_; simp [Ne.symm hji]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hsp : (u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ) =
            ((u a : Matrix (Fin d) (Fin d) ℂ) * J i - J i * vBlk a i) * slice i Z +
            J i * slice i (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ)) := by
          rw [hslice_vZ]; dsimp only [V]
          rw [Matrix.sub_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel
        rw [hsp]
        have h1 := ss_add_le' (((u a : Matrix (Fin d) (Fin d) ℂ) * J i - J i * vBlk a i) * slice i Z)
          (J i * slice i (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ)))
        have hslice_op : OpBound (slice i Z) 1 := by
          refine opBound_of_conjTranspose_mul_le (by norm_num) ?_
          have hsi : (slice i Z)ᴴ * slice i Z = star (V i) * V i := by
            dsimp only [V]; change _ = (J i * slice i Z)ᴴ * (J i * slice i Z)
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (J i)ᴴ (J i), hJ1 i, Matrix.one_mul]
          rw [hsi]
          have hP : IsProj (star (V i) * V i) := ⟨by rw [star_mul, star_star], by have := hV_init_prod i i; rwa [if_pos rfl] at this⟩
          simpa using hP.one_sub.posSemidef
        have hJi_op : OpBound (J i) 1 := by
          refine opBound_of_conjTranspose_mul_le (by norm_num) ?_
          rw [hJ1 i]; simp [Matrix.PosSemidef.zero]
        have hT1 : ss (((u a : Matrix (Fin d) (Fin d) ℂ) * J i - J i * vBlk a i) * slice i Z) ≤
            ss ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - q i * (u a : Matrix (Fin d) (Fin d) ℂ)) := by
          have ha2 : (u a : Matrix (Fin d) (Fin d) ℂ) * J i - J i * vBlk a i =
              ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - w a i) * J i := by
            dsimp only [vBlk]
            rw [Matrix.sub_mul, Matrix.mul_assoc (u a : Matrix (Fin d) (Fin d) ℂ) (q i) (J i)]
            have hqJ : q i * J i = J i := by
              conv_lhs => arg 1; rw [← hJ2 i]
              rw [Matrix.mul_assoc, hJ1 i, Matrix.mul_one]
            rw [hqJ, ← Matrix.mul_assoc (J i) ((J i)ᴴ * w a i) (J i), ← Matrix.mul_assoc (J i) (J i)ᴴ (w a i), hJ2 i, hqw a i]
          rw [ha2]
          have ha1 := ss_mul_right_le' (((u a : Matrix (Fin d) (Fin d) ℂ) * q i - w a i) * J i) hslice_op
          rw [one_pow, one_mul] at ha1
          have ha3 := ss_mul_right_le' ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - w a i) hJi_op
          rw [one_pow, one_mul] at ha3
          exact ha1.trans (ha3.trans (hwu_q a i))
        have hT2 : ss (J i * slice i (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ))) ≤
            ss (slice i (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ))) := by
          simpa using ss_mul_left_le' hJi_op (slice i (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ)))
        linarith
      calc ∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ))
          ≤ ∑ i : Fin m, (2 * ss ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - q i * (u a : Matrix (Fin d) (Fin d) ℂ)) +
              2 * ss (slice i (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ)))) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 2 * (∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - q i * (u a : Matrix (Fin d) (Fin d) ℂ))) +
            2 * ss (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 2; dsimp only [ss, slice]; rw [Fintype.sum_sigma]
    have hE_sum_V : ∑ i : Fin m, E (V i) ≤ 2 * (∑ i : Fin m, E (q i)) + 2 * interDefect (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) v Z := by
      dsimp only [E, interDefect]; simp only [Fintype.card_fin]
      change ∑ i : Fin m, (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * V i - V i * (u a : Matrix (Fin d) (Fin d) ℂ)) ≤
          2 * (∑ i : Fin m, (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - q i * (u a : Matrix (Fin d) (Fin d) ℂ))) +
          2 * ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ss (v a * Z - Z * (u a : Matrix (Fin d) (Fin d) ℂ)))
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hcomm_a a
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_comm (f := fun a i => ss ((u a : Matrix (Fin d) (Fin d) ℂ) * q i - q i * (u a : Matrix (Fin d) (Fin d) ℂ)))] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ)))
      rw [mul_add] at h2
      rw [← Finset.mul_sum]
      linarith
    have hs_bound : s ≤ 1 / Real.sqrt L := by
      have h1 : s = Real.exp (-L) := by
        dsimp only [L]; rw [Real.log_div one_ne_zero hs0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hs0]
      rw [h1, Real.exp_neg]
      have h2 : Real.sqrt L ≤ Real.exp L := by
        have hrt1 : 1 ≤ Real.sqrt L := by
          have := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ L); rwa [Real.sqrt_one] at this
        have hrtL : Real.sqrt L ≤ L := by
          have := mul_le_mul_of_nonneg_left hrt1 (Real.sqrt_nonneg L)
          rwa [mul_one, Real.mul_self_sqrt hL_pos.le] at this
        linarith [Real.add_one_le_exp L]
      rw [one_div]; exact inv_anti₀ hrtL_pos h2
    have hcomb : 2 * s + 2 * (384 / Real.sqrt L) ≤ 770 / Real.sqrt L := by
      have : 2 * (1 / Real.sqrt L) + 2 * (384 / Real.sqrt L) = 770 / Real.sqrt L := by ring
      linarith
    linarith
  refine ⟨V, ?_, hV_range_proj, ?_, hV_range_le, hV_E, hV_uncov⟩
  · intro i; have := hV_init_prod i i; rwa [if_pos rfl] at this
  · intro i j hij; have := hV_init_prod i j; rwa [if_neg hij] at this

end OMA.Proof_Green100_H3_R1_H1

theorem OMA.solution : OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := OMA.Proof_Green100_H3_R1_H1.proof_H3
