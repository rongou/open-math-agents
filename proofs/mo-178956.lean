import OMAStatements.S_mo_178956
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

noncomputable section

open Matrix MeasureTheory Module
open scoped Matrix ENNReal

namespace OMA.S_mo_178956

variable {ι κ ρ : Type} [Fintype ι] [DecidableEq ι]

private abbrev rz {κ ρ : Type} (V : Matrix κ ρ ℤ) : Matrix κ ρ ℝ :=
  V.map (Int.castRingHom ℝ)

private def gram {κ : Type} (A : Matrix ι ι ℝ) (V : Matrix ι κ ℤ) : Matrix κ κ ℝ :=
  (rz V)ᵀ * A * rz V

/-- The dual lattice has an integral Gram matrix in the dual basis. -/
private def HasIntegralInverse (A : Matrix ι ι ℝ) : Prop :=
  ∃ B : Matrix ι ι ℤ, A * rz B = 1

omit [Fintype ι] [DecidableEq ι] in
private lemma rz_mul {κ ρ : Type} [Fintype κ] (A : Matrix ι κ ℤ) (B : Matrix κ ρ ℤ) :
    rz (A * B) = rz A * rz B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

omit [Fintype ι] [DecidableEq ι] in
private lemma rz_transpose {κ : Type} (A : Matrix ι κ ℤ) : rz Aᵀ = (rz A)ᵀ := rfl

private lemma rz_one : rz (1 : Matrix ι ι ℤ) = 1 := map_one (Int.castRingHom ℝ).mapMatrix

omit [DecidableEq ι] in
private lemma gram_mul {κ : Type} (A : Matrix ι ι ℝ) (U : Matrix ι ι ℤ)
    (V : Matrix ι κ ℤ) : gram (gram A U) V = gram A (U * V) := by
  simp only [gram, rz_mul, transpose_mul, Matrix.mul_assoc]

private lemma cast_isUnit {U : Matrix ι ι ℤ} (h : IsUnit U) : IsUnit (rz U) :=
  h.map ((Int.castRingHom ℝ).mapMatrix : Matrix ι ι ℤ →+* Matrix ι ι ℝ)

private lemma gram_pos {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {U : Matrix ι ι ℤ} (hU : IsUnit U) : (gram A U).PosDef := by
  rw [gram, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact (cast_isUnit hU).posDef_star_left_conjugate_iff.mpr hA

private lemma det_le_one {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hi : HasIntegralInverse A) : A.det ≤ 1 := by
  obtain ⟨B, hB⟩ := hi
  have hd : A.det * (rz B).det = 1 := by
    simpa [det_mul] using congrArg Matrix.det hB
  have hb : 0 < (rz B).det := by
    by_contra! hh
    have h := mul_nonpos_of_nonneg_of_nonpos hA.det_pos.le hh
    linarith
  have hb1 : 1 ≤ (rz B).det := by
    have hcast : (rz B).det = (B.det : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
    rw [hcast] at hb ⊢
    have hz : (0 : ℤ) < B.det := by exact_mod_cast hb
    exact_mod_cast (show (1 : ℤ) ≤ B.det by omega)
  simpa only [mul_one, hd] using mul_le_mul_of_nonneg_left hb1 hA.det_pos.le

private lemma gram_inverse {A : Matrix ι ι ℝ} (hi : HasIntegralInverse A)
    {U : Matrix ι ι ℤ} (hU : IsUnit U) : HasIntegralInverse (gram A U) := by
  obtain ⟨B, hB⟩ := hi
  obtain ⟨u, rfl⟩ := hU
  let V : Matrix ι ι ℤ := ↑(u⁻¹)
  have hUV : rz (u : Matrix ι ι ℤ) * rz V = 1 := by
    rw [← rz_mul, show (u : Matrix ι ι ℤ) * V = 1 from u.mul_inv, rz_one]
  have hVU : rz V * rz (u : Matrix ι ι ℤ) = 1 := by
    rw [← rz_mul, show V * (u : Matrix ι ι ℤ) = 1 from u.inv_mul, rz_one]
  refine ⟨V * B * Vᵀ, ?_⟩
  calc
    _ = (rz (u : Matrix ι ι ℤ))ᵀ * A * (rz (u : Matrix ι ι ℤ) * rz V) * rz B * (rz V)ᵀ := by
      simp only [gram, rz_mul, rz_transpose, mul_assoc]
    _ = (rz (u : Matrix ι ι ℤ))ᵀ * (A * rz B) * (rz V)ᵀ := by
      simp only [hUV, mul_one, mul_assoc]
    _ = 1 := by rw [hB, mul_one, ← transpose_mul, hVU, transpose_one]

/-- A determinant bound yields a short vector by Minkowski’s convex body theorem. -/
private lemma short_vector [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (hd : A.det ≤ 1) :
    ∃ z : ι → ℤ, z ≠ 0 ∧
      (fun i ↦ (z i : ℝ)) ⬝ᵥ (A *ᵥ (fun i ↦ (z i : ℝ))) ≤ 4 * Fintype.card ι := by
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let D := diagonal fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)
  let C := D * Uᵀ
  have hD : D * D = diagonal (hA.isHermitian.eigenvalues) := by
    ext i j
    simp only [D, diagonal_mul_diagonal, diagonal_apply]
    split
    · subst j
      exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
    · rfl
  have hc : Cᵀ * C = A := by
    have hDs : Dᵀ = D := diagonal_transpose _
    rw [show C = D * Uᵀ from rfl, transpose_mul, transpose_transpose, hDs,
      mul_assoc, ← mul_assoc D D, hD]
    conv_rhs => rw [hA.isHermitian.spectral_theorem]
    simp [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, mul_assoc]
  have hdet : C.det * C.det = A.det := by
    simpa [det_mul, det_transpose] using congrArg Matrix.det hc
  have hC0 : C.det ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdet
    exact hA.det_pos.ne' hdet.symm
  have hC1 : |C.det| ≤ 1 := by
    have hsq : |C.det| ^ 2 ≤ 1 := by rw [sq_abs, sq, hdet]; exact hd
    nlinarith [abs_nonneg C.det]
  let ci : Invertible C := Matrix.invertibleOfIsUnitDet C (isUnit_iff_ne_zero.mpr hC0)
  let e := C.toLinearEquiv' ci
  let b := (Pi.basisFun ℝ ι).map e
  have hb (i j : ι) : b i j = C j i := by
    change (C *ᵥ (Pi.basisFun ℝ ι i)) j = C j i
    rw [Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl
  have hvol : volume (ZSpan.fundamentalDomain b) ≤ 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have heq : Matrix.of b = Cᵀ := by ext i j; exact hb i j
    rw [heq, det_transpose, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hC1
  let s : Set (ι → ℝ) := Set.Icc (fun _ ↦ -2) (fun _ ↦ 2)
  have hs : volume s = (4 : ℝ≥0∞) ^ Fintype.card ι := by
    dsimp only [s]
    rw [Real.volume_Icc_pi]
    simp [show (2 : ℝ) - -2 = 4 by norm_num]
  have hineq : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (ι → ℝ) < volume s := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ ι), hs]
    calc
      _ ≤ (1 : ℝ≥0∞) * 2 ^ Fintype.card ι := by gcongr
      _ < _ := by
        rw [one_mul]
        have ht : (2 : ℝ≥0∞) < 4 := by norm_num
        exact (ENNReal.pow_lt_pow_left_iff (n := Fintype.card ι) Fintype.card_ne_zero).mpr ht
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    (b.restrictScalars ℤ).repr.injective.countable
  obtain ⟨x, hx, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume)
    (s := s) (fun v hv ↦ ⟨fun i ↦ by have := hv.2 i; simpa using neg_le_neg this,
      fun i ↦ by have := hv.1 i; simpa using neg_le_neg this⟩)
    (convex_Icc _ _) hineq
  have hxmem : (x : ι → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.property
  choose z hz using (b.mem_span_iff_repr_mem ℤ _).mp hxmem
  have hxout : C *ᵥ (fun i ↦ (z i : ℝ)) = (x : ι → ℝ) := by
    change e (fun i ↦ (z i : ℝ)) = _
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    ext i
    change (z i : ℝ) = ((Pi.basisFun ℝ ι).repr (e.symm (x : ι → ℝ))) i
    exact hz i
  refine ⟨z, ?_, ?_⟩
  · intro h
    apply hx
    apply Subtype.ext
    change (x : ι → ℝ) = 0
    have hz0 : (fun i ↦ (z i : ℝ)) = 0 := by ext i; simp [h]
    simpa only [hz0, mulVec_zero] using hxout.symm
  · rw [← hc, ← mulVec_mulVec, dotProduct_transpose_mulVec, hxout]
    calc
      _ ≤ ∑ _ : ι, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hlo := hxs.1 i
        have hhi := hxs.2 i
        change -2 ≤ (x : ι → ℝ) i at hlo
        change (x : ι → ℝ) i ≤ 2 at hhi
        nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
      _ = _ := by simp [mul_comm]

private lemma unit_mulVec_ne_zero {U : Matrix ι ι ℤ} (hU : IsUnit U)
    {v : ι → ℤ} (hv : v ≠ 0) : U *ᵥ v ≠ 0 := by
  obtain ⟨u, rfl⟩ := hU
  intro h
  apply hv
  have h' := congrArg (fun x ↦ (↑(u⁻¹) : Matrix ι ι ℤ) *ᵥ x) h
  simpa [mulVec_mulVec] using h'

/-- Euclidean row operations turn an integral vector into a multiple of a coordinate vector. -/
private lemma first_column (o : ι) (v : ι → ℤ) (hv : v ≠ 0) :
    ∃ (U : Matrix ι ι ℤ) (c : ℤ), IsUnit U ∧ c ≠ 0 ∧ v = c • (fun i ↦ U i o) := by
  classical
  let p : ℕ → Prop := fun k ↦ 0 < k ∧
    ∃ W : Matrix ι ι ℤ, IsUnit W ∧ ((W *ᵥ v) o).natAbs = k
  have swap_unit (i j : ι) : IsUnit ((Equiv.swap i j).permMatrix ℤ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_permutation]
    exact Units.isUnit _
  have hp : ∃ k, p k := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    exact ⟨(v i).natAbs, Int.natAbs_pos.mpr hi, (Equiv.swap o i).permMatrix ℤ,
      swap_unit o i, by simp [Matrix.permMatrix_mulVec]⟩
  obtain ⟨hk, W, hW, hWk⟩ := Nat.find_spec hp
  let w := W *ᵥ v
  have ho : w o ≠ 0 := by
    apply Int.natAbs_pos.mp
    change 0 < ((W *ᵥ v) o).natAbs
    rwa [hWk]
  have hzero (i : ι) (hi : i ≠ o) : w i % w o = 0 := by
    let T := Matrix.transvection i o (-(w i / w o))
    have hT : IsUnit T := by
      change IsUnit (transvection i o (-(w i / w o)))
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transvection_of_ne i o hi]
      exact isUnit_one
    have hr : (T *ᵥ w) i = w i % w o := by
      have he := Matrix.transvection_mul_apply_same (R := ℤ) (i := i) (j := o)
        (b := ()) (-(w i / w o)) (Matrix.of fun a (_ : Unit) ↦ w a)
      change (T *ᵥ w) i = _
      change (T *ᵥ w) i = w i + -(w i / w o) * w o at he
      rw [he]
      rw [Int.emod_def]
      ring
    by_contra hn
    have hnat : (w i % w o).natAbs < (w o).natAbs := by
      have hlo := Int.emod_nonneg (w i) ho
      have hhi := Int.emod_lt (w i) ho
      omega
    have hsmall : p (w i % w o).natAbs :=
      ⟨Int.natAbs_pos.mpr hn, (Equiv.swap o i).permMatrix ℤ * (T * W),
        (swap_unit o i).mul (hT.mul hW), by
          rw [← mulVec_mulVec, Matrix.permMatrix_mulVec]
          simp [← mulVec_mulVec, ← hr, w]⟩
    exact (not_lt_of_ge (Nat.find_min' hp hsmall)) (hWk ▸ hnat)
  let a := fun i ↦ if i = o then 0 else -(w i / w o)
  let N := vecMulVec a (Pi.single o 1)
  have hN : N * N = 0 := by
    simp [N, vecMulVec_mul_vecMulVec, a]
  have hT : IsUnit (1 + N) := by
    refine ⟨⟨1 + N, 1 - N, ?_, ?_⟩, rfl⟩ <;>
      simp [add_mul, mul_add, sub_mul, mul_sub, hN]
  have hw : (1 + N) *ᵥ w = w o • Pi.single o 1 := by
    dsimp only [N]
    rw [add_mulVec, one_mulVec, vecMulVec_mulVec, single_one_dotProduct]
    ext i
    by_cases hi : i = o
    · subst i
      simp [a]
    · have he := Int.emod_add_ediv_mul (w i) (w o)
      rw [hzero i hi, zero_add] at he
      have he' : w i - w i / w o * w o = 0 := by rw [he, sub_self]
      simpa [a, hi, sub_eq_add_neg, neg_mul, mul_comm] using he'
  obtain ⟨U, hU⟩ := hT.mul hW
  have hUv : (U : Matrix ι ι ℤ) *ᵥ v = w o • Pi.single o 1 := by
    rw [hU, ← mulVec_mulVec]
    exact hw
  refine ⟨↑(U⁻¹), w o, Units.isUnit _, ho, ?_⟩
  have hinv := congrArg (fun x ↦ (↑(U⁻¹) : Matrix ι ι ℤ) *ᵥ x) hUv
  rw [mulVec_smul, mulVec_single_one, mulVec_mulVec, Units.inv_mul, one_mulVec] at hinv
  exact hinv

omit [DecidableEq ι] in
private lemma gram_diag_column {A : Matrix ι ι ℝ} {U : Matrix ι ι ℤ} (i : ι) :
    gram A U i i =
      (fun j ↦ (U j i : ℝ)) ⬝ᵥ (A *ᵥ (fun j ↦ (U j i : ℝ))) := by
  rw [gram, mul_assoc]
  rfl

private lemma short_first [Nonempty ι] (o : ι) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (hd : A.det ≤ 1) :
    ∃ U : Matrix ι ι ℤ, IsUnit U ∧ gram A U o o ≤ 4 * Fintype.card ι := by
  obtain ⟨v, hv, hsmall⟩ := short_vector hA hd
  obtain ⟨U, c, hU, hc, hcvec⟩ := first_column o v hv
  have hcast : (fun i ↦ (v i : ℝ)) = (c : ℝ) • (fun i ↦ (U i o : ℝ)) := by
    ext i
    simp [hcvec, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul]
  rw [hcast, mulVec_smul, smul_dotProduct, dotProduct_smul, ← gram_diag_column] at hsmall
  have hpos : 0 < gram A U o o := (gram_pos hA hU).diag_pos
  have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by
    have hcpos : (0 : ℤ) < |c| := abs_pos.mpr hc
    exact_mod_cast (show (1 : ℤ) ≤ |c| by omega)
  have hsquare : (1 : ℝ) ≤ (c : ℝ) * c := by
    nlinarith [sq_abs (c : ℝ), abs_nonneg (c : ℝ)]
  simp only [smul_eq_mul] at hsmall
  have hle := mul_le_mul_of_nonneg_right hsquare hpos.le
  exact ⟨U, hU, le_trans (by simpa only [one_mul] using hle)
    (by simpa only [mul_assoc] using hsmall)⟩


private abbrev Upper {R : Type} [Semiring R] {κ ρ : Type} (X : Matrix (Fin 1) ρ R)
    (W : Matrix κ ρ R) : Matrix (Fin 1 ⊕ κ) (Fin 1 ⊕ ρ) R :=
  fromBlocks 1 X 0 W

private abbrev BlockDiag {R : Type} [Zero R] {κ : Type} (P : Matrix (Fin 1) (Fin 1) R)
    (S : Matrix κ κ R) : Matrix (Fin 1 ⊕ κ) (Fin 1 ⊕ κ) R :=
  fromBlocks P 0 0 S

omit [Fintype ι] [DecidableEq ι] in
private lemma upper_mul [Fintype κ] {ρ : Type} {R : Type} [Semiring R]
    (X : Matrix (Fin 1) κ R) (W : Matrix ι κ R)
    (Y : Matrix (Fin 1) ρ R) (V : Matrix κ ρ R) :
    Upper X W * Upper Y V = Upper (Y + X * V) (W * V) := by
  simp [Upper, fromBlocks_multiply]

omit [DecidableEq ι] in
private lemma upper_gram [Fintype κ] (P : Matrix (Fin 1) (Fin 1) ℝ) (S : Matrix ι ι ℝ)
    (X : Matrix (Fin 1) κ ℝ) (W : Matrix ι κ ℝ) :
    (Upper X W)ᵀ * BlockDiag P S * Upper X W =
      fromBlocks P (P * X) (Xᵀ * P) (Xᵀ * P * X + Wᵀ * S * W) := by
  simp [Upper, BlockDiag, fromBlocks_transpose, fromBlocks_multiply]

private lemma upper_unit (X : Matrix (Fin 1) ι ℤ)
    {W : Matrix ι ι ℤ} (hW : IsUnit W) : IsUnit (Upper X W) :=
  isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, hW⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma rz_upper {κ : Type} (X : Matrix (Fin 1) κ ℤ) (W : Matrix ι κ ℤ) :
    rz (Upper X W) = Upper (rz X) (rz W) := by
  simp [Upper, fromBlocks_map, Matrix.map_one, rz]

omit [DecidableEq ι] in
private lemma reindex_conj {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (A : Matrix ι ι ℝ) (U : Matrix κ κ ℤ) :
    gram (A.submatrix e e) U = (gram A (U.submatrix e.symm e.symm)).submatrix e e := by
  let V := U.submatrix e.symm e.symm
  have hV : rz U = (rz V).submatrix e e := by
    ext i j
    simp [V]
  rw [gram, gram, hV, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

private lemma pull_conj {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (U : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    Vᵀ * (Uᵀ * A * U) * V = (U * V)ᵀ * A * (U * V) := by
  simp only [transpose_mul, Matrix.mul_assoc]

/-- A positive definite form splits off the first coordinate over the reals. -/
private lemma complete_square (A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ) (hA : A.PosDef) :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (X : Matrix (Fin 1) ι ℝ) (S : Matrix ι ι ℝ),
      P 0 0 = A (Sum.inl 0) (Sum.inl 0) ∧ S.PosDef ∧
      A = (Upper X (1 : Matrix ι ι ℝ))ᵀ * BlockDiag P S * Upper X 1 := by
  let P := A.toBlocks₁₁
  let a := P 0 0
  let B := A.toBlocks₁₂
  let X : Matrix (Fin 1) ι ℝ := .of fun _ j ↦ B 0 j / a
  let S := A.toBlocks₂₂ - Xᵀ * P * X
  have ha : 0 < a := hA.diag_pos
  have hpx : P * X = B := by
    ext i j
    fin_cases i
    simp only [Matrix.mul_apply, Fin.sum_univ_one]
    change a * (B 0 j / a) = B 0 j
    field_simp [ha.ne']
  have hP : Pᵀ = P := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hB : Bᵀ = A.toBlocks₂₁ := by
    ext i j
    simpa [B, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using hA.isHermitian.apply (Sum.inr i) (Sum.inl j)
  have hAeq : A = (Upper X (1 : Matrix ι ι ℝ))ᵀ * BlockDiag P S * Upper X 1 := by
    have h₁ : Xᵀ * P = Bᵀ := by
      conv_lhs => rw [← hP, ← transpose_mul, hpx]
    have h₂ : Xᵀ * P * X + S = A.toBlocks₂₂ := by
      simp [S]
    rw [upper_gram, transpose_one, one_mul, mul_one, h₂, hpx, h₁, hB]
    exact (fromBlocks_toBlocks _).symm
  have hi : IsUnit (Upper (-X) (1 : Matrix ι ι ℝ)) :=
    isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩
  have hprod : Upper X (1 : Matrix ι ι ℝ) * Upper (-X) 1 = 1 := by
    rw [upper_mul]
    simp [fromBlocks_one]
  have hp : (BlockDiag P S).PosDef := by
    have hh := hi.posDef_star_left_conjugate_iff.mpr hA
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hAeq, pull_conj, hprod,
      transpose_one, one_mul, mul_one] at hh
    exact hh
  exact ⟨P, X, S, rfl, hp.submatrix Sum.inr_injective, hAeq⟩

/-- The lower right block of the inverse is the inverse of the Schur complement. -/
private lemma block_inverse {A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ}
    {P : Matrix (Fin 1) (Fin 1) ℝ} {X : Matrix (Fin 1) ι ℝ} {S : Matrix ι ι ℝ}
    (hi : HasIntegralInverse A)
    (hEq : A = (Upper X (1 : Matrix ι ι ℝ))ᵀ * BlockDiag P S * Upper X 1) :
    HasIntegralInverse S := by
  obtain ⟨B, hB⟩ := hi
  let T := Upper X (1 : Matrix ι ι ℝ)
  let C := Upper (-X) (1 : Matrix ι ι ℝ)
  have hTC : T * C = 1 := by
    rw [show T = Upper X 1 from rfl, show C = Upper (-X) 1 from rfl, upper_mul]
    simp [fromBlocks_one]
  have he : Cᵀ * A = BlockDiag P S * T := by
    calc
      _ = (T * C)ᵀ * BlockDiag P S * T := by
        rw [hEq, transpose_mul]
        simp only [T, mul_assoc]
      _ = _ := by simp [hTC]
  have h : BlockDiag P S * (T * rz B * Tᵀ) = 1 := by
    calc
      _ = (BlockDiag P S * T) * rz B * Tᵀ := by simp only [mul_assoc]
      _ = Cᵀ * (A * rz B) * Tᵀ := by rw [← he]; simp only [mul_assoc]
      _ = 1 := by rw [hB, mul_one, ← transpose_mul, hTC, transpose_one]
  refine ⟨B.toBlocks₂₂, ?_⟩
  change S * (rz B).toBlocks₂₂ = 1
  have hh := congrArg Matrix.toBlocks₂₂ h
  rw [← fromBlocks_toBlocks (rz B)] at hh
  simpa [T, Upper, BlockDiag, fromBlocks_transpose, fromBlocks_multiply,
    ← fromBlocks_one] using hh

private lemma rounded_entry (x : ℝ) : (x + ((- ⌊x⌋ : ℤ) : ℝ)) ^ 2 ≤ 1 := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)]

private lemma reduce (k n : ℕ) (hkn : n ≤ k) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (hi : HasIntegralInverse A) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U ∧ ∀ i, gram A U i i ≤ 4 * k * n := by
  induction n with
  | zero =>
      exact ⟨1, isUnit_one, fun i ↦ i.elim0⟩
  | succ n ih =>
      let e : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) :=
        finSumFinEquiv.trans (finCongr (by omega))
      let A₀ := A.submatrix e e
      have hA₀ := hA.submatrix e.injective
      have hi₀ : HasIntegralInverse A₀ := by
        obtain ⟨I, hI⟩ := hi
        refine ⟨I.submatrix e e, ?_⟩
        change A.submatrix e e * (rz I).submatrix e e = 1
        rw [submatrix_mul_equiv, hI, submatrix_one_equiv]
      obtain ⟨U₀, hU₀, hs₀⟩ := short_first (Sum.inl 0 : Fin 1 ⊕ Fin n) hA₀ (det_le_one hA₀ hi₀)
      let A₁ := gram A₀ U₀
      have hA₁ := gram_pos hA₀ hU₀
      obtain ⟨P, X, S, hp0, hS, heq⟩ := complete_square A₁ hA₁
      have ha : 0 < P 0 0 := hp0.symm ▸ hA₁.diag_pos
      have ha_upper : P 0 0 ≤ 4 * k := by
        rw [hp0]
        apply hs₀.trans
        have hn : (Fintype.card (Fin 1 ⊕ Fin n) : ℝ) ≤ k := by
          exact_mod_cast (show Fintype.card (Fin 1 ⊕ Fin n) ≤ k by
            simpa [Fintype.card_sum, add_comm] using hkn)
        exact mul_le_mul_of_nonneg_left hn (by norm_num)
      obtain ⟨W, hW, hdiag⟩ := ih (by omega) S hS (block_inverse (gram_inverse hi₀ hU₀) heq)
      let Y : Matrix (Fin 1) (Fin n) ℤ := .of fun i j ↦ -⌊(X * rz W) i j⌋
      let U₁ := Upper Y W
      have hU₁ := upper_unit Y hW
      let Z := rz Y + X * rz W
      have hmatrix : gram A₁ U₁ = fromBlocks P (P * Z) (Zᵀ * P)
          (Zᵀ * P * Z + (rz W)ᵀ * S * rz W) := by
        rw [gram, show U₁ = Upper Y W from rfl, rz_upper, heq]
        rw [pull_conj, upper_mul, one_mul, upper_gram]
      have hout (i) : gram A₁ U₁ i i ≤ 4 * k * (n + 1) := by
        rw [hmatrix]
        cases i with
        | inl i =>
            fin_cases i
            simp only [fromBlocks_apply₁₁]
            push_cast
            nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ (n : ℝ) by positivity)]
        | inr i =>
            have hz : (Z 0 i)^2 ≤ 1 := by simpa [Z, Y, add_comm] using rounded_entry ((X * rz W) 0 i)
            have hzz : (Zᵀ * P * Z) i i = P 0 0 * (Z 0 i)^2 := by
              simp [Matrix.mul_apply]
              ring
            simp only [fromBlocks_apply₂₂, Matrix.add_apply, hzz]
            change P 0 0 * (Z 0 i)^2 + gram S W i i ≤ _
            calc
              _ ≤ P 0 0 * 1 + 4 * k * n :=
                add_le_add (mul_le_mul_of_nonneg_left hz ha.le) (hdiag i)
              _ ≤ _ := by linarith
      rw [show A₁ = gram A₀ U₀ from rfl, gram_mul,
        reindex_conj e A (U₀ * U₁)] at hout
      refine ⟨(U₀ * U₁).submatrix e.symm e.symm, ?_, ?_⟩
      · rw [Matrix.isUnit_iff_isUnit_det, det_submatrix_equiv_self]
        exact (Matrix.isUnit_iff_isUnit_det _).mp (hU₀.mul hU₁)
      · intro i
        simpa using hout (e.symm i)


omit [Fintype ι] [DecidableEq ι] in
private lemma abs_entry_bound {A : Matrix ι ι ℝ} {b : ℝ} (hA : A.PosDef)
    (hb : 0 ≤ b) (hdiag : ∀ i, A i i ≤ b) (i j : ι) : |A i j| ≤ b := by
  let f : Fin 2 → ι := ![i, j]
  have hd := (hA.posSemidef.submatrix f).det_nonneg
  rw [Matrix.det_fin_two] at hd
  change 0 ≤ A i i * A j j - A i j * A j i at hd
  have hsymm : A j i = A i j := by simpa using hA.isHermitian.apply i j
  rw [hsymm] at hd
  have hprod : A i i * A j j ≤ b * b :=
    mul_le_mul (hdiag i) (hdiag j) hA.diag_pos.le hb
  have hs : (A i j)^2 ≤ b^2 := by nlinarith
  rw [← sq_abs] at hs
  exact (sq_le_sq₀ (abs_nonneg _) hb).mp hs

end OMA.S_mo_178956

end

open Matrix
open scoped Matrix

namespace OMA.S_mo_178956

private def BoundedGram (n : ℕ) :=
  {A : Gram n // ∀ i j, |A.val i j| ≤ 4 * (n : ℤ) ^ 2}

private def code (n : ℕ) (A : BoundedGram n) : Fin n → Fin n → Fin (8 * n ^ 2 + 1) :=
  fun i j ↦ ⟨(A.val.val i j + 4 * (n : ℤ)^2).toNat, by
    have h := abs_le.mp (A.property i j)
    have hpos : 0 ≤ A.val.val i j + 4 * (n : ℤ)^2 := by linarith [h.1]
    have hbound : A.val.val i j + 4 * (n : ℤ)^2 < (8 * n^2 + 1 : ℕ) := by
      push_cast
      linarith [h.2]
    exact_mod_cast (show ((A.val.val i j + 4 * (n : ℤ)^2).toNat : ℤ) <
      (8 * n^2 + 1 : ℕ) by simpa [Int.toNat_of_nonneg hpos] using hbound)⟩

private lemma code_injective (n : ℕ) : Function.Injective (code n) := by
  intro A B he
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  have h := congrArg (fun c ↦ ((c i j).val : ℤ)) he
  change ((A.val.val i j + 4 * (n : ℤ)^2).toNat : ℤ) =
    ((B.val.val i j + 4 * (n : ℤ)^2).toNat : ℤ) at h
  rw [Int.toNat_of_nonneg (by linarith [(abs_le.mp (A.property i j)).1]),
    Int.toNat_of_nonneg (by linarith [(abs_le.mp (B.property i j)).1])] at h
  linarith

private def toClass {n : ℕ} (A : BoundedGram n) : Classes n := Quotient.mk _ A.val

private lemma toClass_surjective (n : ℕ) : Function.Surjective (@toClass n) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro A
  have hA : (rz A.val).PosDef := A.property.1
  have hInv : HasIntegralInverse (rz A.val) := by
    obtain ⟨a, ha⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr A.property.2
    refine ⟨(↑(a⁻¹) : Matrix (Fin n) (Fin n) ℤ), ?_⟩
    rw [← rz_mul, ← ha, Units.mul_inv, rz_one]
  obtain ⟨U, hU, hbound⟩ := reduce n n le_rfl (rz A.val) hA hInv
  let B := Uᵀ * A.val * U
  have hBreal : rz B = gram (rz A.val) U := by
    simp only [B, gram, rz_mul, rz_transpose]
  have hB : (rz B).PosDef := by
    rw [hBreal]
    exact gram_pos hA hU
  have hBU : IsUnit B.det := by
    rw [show B = Uᵀ * A.val * U from rfl, det_mul, det_mul, det_transpose]
    have hUd := (Matrix.isUnit_iff_isUnit_det _).mp hU
    exact (hUd.mul A.property.2).mul hUd
  have hBentry (i j : Fin n) : |B i j| ≤ 4 * (n : ℤ)^2 := by
    have he := abs_entry_bound (gram_pos hA hU) (by positivity : 0 ≤ 4 * (n : ℝ)^2)
      (by intro l; simpa [pow_two, mul_assoc] using hbound l) i j
    rw [← hBreal] at he
    change |((B i j : ℤ) : ℝ)| ≤ 4 * (n : ℝ)^2 at he
    exact_mod_cast he
  refine ⟨⟨⟨B, hB, hBU⟩, hBentry⟩, ?_⟩
  apply Eq.symm
  apply Quotient.sound
  obtain ⟨V, hV⟩ := hU
  exact ⟨V, by simpa [B] using congrArg (fun T : Matrix (Fin n) (Fin n) ℤ ↦ Tᵀ * A.val * T) hV⟩

end OMA.S_mo_178956

open OMA.S_mo_178956

theorem OMA.solution : type_of% @OMA.S_mo_178956.main := by
  intro n
  have : Finite (BoundedGram n) := Finite.of_injective (code n) (code_injective n)
  refine ⟨Finite.of_surjective _ (toClass_surjective n), ?_⟩
  calc
    _ ≤ Nat.card (BoundedGram n) := Nat.card_le_card_of_surjective _ (toClass_surjective n)
    _ ≤ Nat.card (Fin n → Fin n → Fin (8 * n ^ 2 + 1)) :=
      Nat.card_le_card_of_injective _ (code_injective n)
    _ = _ := by simp [Nat.card_eq_fintype_card, pow_mul, pow_two]
