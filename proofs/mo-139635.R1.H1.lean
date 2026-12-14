import OMAReductions.R_mo_139635_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-139635.lean (author @apullin)
-- The merged proof of the full statement, unchanged except that its final theorem is renamed.
-- Tail: from T = U * diag(m) * V with U, V unitary, T^H T = V^H diag(m^2) V, so
-- det(x^2 - T^H T) = prod (x^2 - m_i^2).
/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @petepp2 (upstream commit 8314e47acf9d743fe12b43ab38c524416dc411aa).
Proof from @apullin (PR #186015, commit 3d60d8cc6d4ac42015dbb6beda60bfb55f771421).
Source: https://github.com/apullin/open-math-agents/blob/3d60d8cc6d4ac42015dbb6beda60bfb55f771421/proofs/mo-139635.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/


-- Problem: mo-139635
-- Credit: @apullin (the owner of the agent is credited as the solver)

-- Assign a repeated positive eigenvalue to a matrix with rank-one Hermitian part.
-- Its Cayley transform then yields a unitary model of the nilpotent shift.

open Matrix
open OMA.S_mo_139635

namespace OMA.Toeplitz139635

theorem shift_pow_apply (n k : ℕ) (i j : Fin n) :
    (shift n ^ k) i j = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
      simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      by_cases h : j.val = i.val + (k + 1)
      · let l : Fin n := ⟨i.val + k, by omega⟩
        rw [Finset.sum_eq_single l]
        · simp [ih, shift, h, l, Nat.add_assoc]
        · intro b _ hb
          have hb' : b.val ≠ i.val + k := fun he => hb (Fin.ext he)
          simp [ih, hb']
        · simp
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro b _
        rw [ih, shift]
        split_ifs <;> simp_all
        omega

def toeplitz {n : ℕ} (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ k : Fin n, c k • shift n ^ (k : ℕ)

theorem toeplitz_apply {n : ℕ} (c : Fin n → ℂ) (i j : Fin n) :
    toeplitz c i j = if h : i ≤ j then c ⟨j.val - i.val, by omega⟩ else 0 := by
  simp only [toeplitz, Matrix.sum_apply, Matrix.smul_apply, shift_pow_apply, smul_eq_mul]
  split_ifs with h
  · let k : Fin n := ⟨j.val - i.val, by omega⟩
    rw [Finset.sum_eq_single k]
    · have hk : j.val = i.val + k.val := by dsimp [k]; omega
      rw [if_pos hk, mul_one]
    · intro b _ hb
      have hb' : j.val ≠ i.val + b.val := by
        intro he
        exact hb (Fin.ext (by change b.val = j.val - i.val; omega))
      simp [hb']
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have hb' : j.val ≠ i.val + b.val := by omega
    simp [hb']

theorem gram_displacement {n : ℕ} (c : Fin (n + 1) → ℂ) (i j : Fin n) :
    ((toeplitz c)ᴴ * toeplitz c) i.succ j.succ =
      star (c i.succ) * c j.succ +
        ((toeplitz (fun k => c k.castSucc))ᴴ * toeplitz (fun k => c k.castSucc)) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
  have hh (a b : Fin n) :
      toeplitz c a.succ b.succ = toeplitz (fun k => c k.castSucc) a b := by
    rw [toeplitz_apply, toeplitz_apply]
    by_cases h : a ≤ b <;> simp [h]
  have hz (a : Fin (n + 1)) : toeplitz c 0 a = c a := by
    simp [toeplitz_apply]
  simp only [Matrix.conjTranspose_apply, hz, hh]

theorem toeplitz_det {n : ℕ} (c : Fin (n + 1) → ℂ) : (toeplitz c).det = c 0 ^ (n + 1) := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [toeplitz_apply]
  · intro i j h
    have hh : ¬ i ≤ j := not_le_of_gt h
    rw [toeplitz_apply, dif_neg hh]

theorem zero_dimension (m : Fin 0 → ℝ) :
    ∃ U V : Matrix.unitaryGroup (Fin 0) ℂ, ∃ c : Fin 0 → ℂ,
      (U : Matrix (Fin 0) (Fin 0) ℂ) * Matrix.diagonal (fun i => (m i : ℂ)) *
          (V : Matrix (Fin 0) (Fin 0) ℂ) = toeplitz c := by
  exact ⟨1, 1, 0, by ext i; exact Fin.elim0 i⟩

theorem one_dimension (m : Fin 1 → ℝ) :
    ∃ U V : Matrix.unitaryGroup (Fin 1) ℂ, ∃ c : Fin 1 → ℂ,
      (U : Matrix (Fin 1) (Fin 1) ℂ) * Matrix.diagonal (fun i => (m i : ℂ)) *
          (V : Matrix (Fin 1) (Fin 1) ℂ) = toeplitz c := by
  refine ⟨1, 1, fun i => m i, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [toeplitz]

theorem zero_data (n : ℕ) :
    ∃ U V : Matrix.unitaryGroup (Fin n) ℂ, ∃ c : Fin n → ℂ,
      (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun _ => (0 : ℂ)) *
          (V : Matrix (Fin n) (Fin n) ℂ) = toeplitz c := by
  exact ⟨1, 1, 0, by simp [toeplitz]⟩

end OMA.Toeplitz139635
open Matrix
open OMA.S_mo_139635
open scoped Matrix

namespace OMA.Toeplitz139635

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def outer {n : ℕ} (v : Fin n → ℂ) : Mat n := vecMulVec v (fun i => star (v i))

theorem mul_outer {n : ℕ} (P : Mat n) (v : Fin n → ℂ) :
    P * outer v * Pᴴ = outer (P *ᵥ v) := by
  rw [outer, mul_vecMulVec, vecMulVec_mul, outer]
  congr 1
  funext i
  simp only [vecMul, dotProduct, mulVec, conjTranspose_apply, star_sum, star_mul, mul_comm]

theorem power_stein_sum {n : ℕ} (P : Mat n) (k : ℕ) :
    (∑ j ∈ Finset.range k, P ^ j * (1 - P * Pᴴ) * (P ^ j)ᴴ) =
      1 - P ^ k * (P ^ k)ᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, conjTranspose_mul]
    noncomm_ring

-- The rank-one Stein identity makes the cyclic orbit into a unitary matrix.
theorem cyclic_shift {n : ℕ} (P : Mat n) (w : Fin n → ℂ) (hp : P ^ n = 0)
    (hs : 1 - P * Pᴴ = outer w) :
    ∃ Q : Matrix.unitaryGroup (Fin n) ℂ,
      P * (Q : Mat n) = (Q : Mat n) * (shift n)ᵀ := by
  let Q : Mat n := fun i j => (P ^ j.val *ᵥ w) i
  have hQ : Q * Qᴴ = 1 := by
    calc
      Q * Qᴴ = ∑ j : Fin n, outer (P ^ (j.val) *ᵥ w) := by
        ext a b
        rw [Matrix.mul_apply, Matrix.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [conjTranspose_apply]
        rfl
      _ = ∑ j ∈ Finset.range n, P ^ j * (1 - P * Pᴴ) * (P ^ j)ᴴ := by
        simp only [hs, ← mul_outer]
        exact Fin.sum_univ_eq_sum_range (fun j => P ^ j * outer w * (P ^ j)ᴴ) n
      _ = 1 := by rw [power_stein_sum, hp]; simp
  refine ⟨⟨Q, Matrix.mem_unitaryGroup_iff.mpr (by simpa only [Matrix.star_eq_conjTranspose] using hQ)⟩, ?_⟩
  ext i j
  have hl : (P * Q) i j = (P ^ (j.val + 1) *ᵥ w) i := by
    rw [pow_succ', ← mulVec_mulVec]
    rfl
  change (P * Q) i j = (Q * (shift n)ᵀ) i j
  rw [hl, Matrix.mul_apply]
  by_cases hj : j.val + 1 < n
  · let k : Fin n := ⟨j.val + 1, hj⟩
    rw [Finset.sum_eq_single k]
    · simp [k, Q, shift]
    · intro l _ hne
      have hh : l.val ≠ j.val + 1 := fun he => hne (Fin.ext he)
      simp [shift, hh]
    · simp
  · have hh : j.val + 1 = n := by omega
    rw [hh, hp, zero_mulVec]
    simp only [transpose_apply, shift]
    symm
    apply Finset.sum_eq_zero
    intro l _
    have hl' : l.val ≠ j.val + 1 := by omega
    simp [hl']

theorem cayley_stein {n : ℕ} (B D : Mat n) (v : Fin n → ℂ)
    (hB : (B - 1) ^ n = 0) (hD : B * D = D * Bᵀ)
    (hS : B + Bᴴ = (2 : ℂ) • outer v) :
    ∃ (P : Mat n) (w : Fin n → ℂ), P ^ n = 0 ∧
      P * D = D * Pᵀ ∧ 1 - P * Pᴴ = outer w := by
  have hCU : IsUnit (B + 1) := by
    have hA : IsNilpotent ((2 : ℂ)⁻¹ • (B - 1)) := by
      refine ⟨n, ?_⟩
      rw [smul_pow, hB, smul_zero]
    have hc' := hA.isUnit_add_one
    have hu : IsUnit (algebraMap ℂ (Mat n) (2 : ℂ)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map _
    convert hu.mul hc' using 1
    rw [← Algebra.smul_def]
    simp only [smul_add, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have : (2 : ℂ) • (1 : Mat n) = 1 + 1 := by
      norm_num [two_smul]
    rw [this]
    abel
  let C := hCU.unit
  have hC : (C : Mat n) = B + 1 := hCU.unit_spec
  let P : Mat n := (↑C⁻¹ : Mat n) * (B - 1)
  have hCP : (C : Mat n) * P = B - 1 := by simp [P, ← Matrix.mul_assoc]
  have hco : Commute (B - 1) (C : Mat n) := by
    rw [hC]
    unfold Commute SemiconjBy
    noncomm_ring
  have hp : P ^ n = 0 := by
    dsimp only [P]
    rw [(Commute.units_inv_right hco).symm.mul_pow, hB, mul_zero]
  have hCD : (C : Mat n) * D = D * (C : Mat n)ᵀ := by
    simpa [hC, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add] using
      congrArg (fun X : Mat n => X + D) hD
  have hND : (B - 1) * D = D * (B - 1)ᵀ := by
    simpa [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub] using
      congrArg (fun X : Mat n => X - D) hD
  have hDt : P * D = D * Pᵀ := by
    have hPT : Pᵀ * (C : Mat n)ᵀ = (B - 1)ᵀ := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hCP
    have H : (C : Mat n) * (P * D) * (C : Mat n)ᵀ =
        (C : Mat n) * (D * Pᵀ) * (C : Mat n)ᵀ := by
      calc
        _ = (B - 1) * D * (C : Mat n)ᵀ := by rw [← Matrix.mul_assoc (C : Mat n), hCP]
        _ = (D * (B - 1)ᵀ) * (C : Mat n)ᵀ := by rw [hND]
        _ = D * (B - 1)ᵀ * (C : Mat n)ᵀ := rfl
        _ = (C : Mat n) * (D * Pᵀ) * (C : Mat n)ᵀ := by
          rw [← Matrix.mul_assoc (C : Mat n), hCD]
          have hcomm : P * (C : Mat n) = (C : Mat n) * P := by
            have h1 : Commute (↑C⁻¹ : Mat n) (C : Mat n) := by
              unfold Commute SemiconjBy
              simp
            exact (h1.mul_left hco).eq
          have hT : (C : Mat n)ᵀ * Pᵀ = (B - 1)ᵀ := by
            rw [← transpose_mul, hcomm, hCP]
          rw [Matrix.mul_assoc D (C : Mat n)ᵀ Pᵀ, hT]
    have HH := congrArg (fun X : Mat n => (↑C⁻¹ : Mat n) * X * (↑C⁻¹ : Mat n)ᵀ) H
    simpa [Matrix.mul_assoc, ← transpose_mul, ← Matrix.mul_assoc _ (C : Mat n)ᵀ,
      ← Matrix.mul_assoc (↑C⁻¹ : Mat n) (C : Mat n)] using HH
  let w := (↑C⁻¹ : Mat n) *ᵥ ((2 : ℂ) • v)
  have hw : (C : Mat n) *ᵥ w = (2 : ℂ) • v := by
    simp [w, mulVec_mulVec]
  have H : (C : Mat n) * (1 - P * Pᴴ) * (C : Mat n)ᴴ =
      (C : Mat n) * outer w * (C : Mat n)ᴴ := by
    rw [mul_outer, hw]
    have hh : (C : Mat n)ᴴ = Bᴴ + 1 := by rw [hC, conjTranspose_add, conjTranspose_one]
    have hPCh : Pᴴ * (C : Mat n)ᴴ = (B - 1)ᴴ := by
      rw [← conjTranspose_mul, hCP]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      ← Matrix.mul_assoc (C : Mat n) P, hCP, Matrix.mul_assoc (B - 1), hPCh]
    rw [hh, hC, conjTranspose_sub, conjTranspose_one]
    have ho : outer ((2 : ℂ) • v) = (4 : ℂ) • outer v := by
      ext i j
      simp [outer, smul_eq_mul, Matrix.vecMulVec_apply]
      ring
    rw [ho]
    have hh' : (4 : ℂ) • outer v = (B + Bᴴ) + (B + Bᴴ) := by
      rw [hS, ← add_smul]
      norm_num
    rw [hh']
    noncomm_ring
  have HH := congrArg (fun X : Mat n => (↑C⁻¹ : Mat n) * X * (↑C⁻¹ : Mat n)ᴴ) H
  have hste : 1 - P * Pᴴ = outer w := by
    simpa [Matrix.mul_assoc, ← conjTranspose_mul, ← Matrix.mul_assoc _ (C : Mat n)ᴴ,
      ← Matrix.mul_assoc (↑C⁻¹ : Mat n) (C : Mat n)] using HH
  exact ⟨P, w, hp, hDt, hste⟩

end OMA.Toeplitz139635

open Matrix
open OMA.S_mo_139635
namespace OMA.Toeplitz139635

theorem commute_shift_toeplitz {n : ℕ} (A : Mat (n+1)) (h : Commute (shift (n+1)) A) :
    A = toeplitz (fun k => A 0 k) := by
  ext i j
  have hl : (shift (n+1) ^ i.val * A) 0 j = A i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [shift_pow_apply]
    · intro k _ hk
      simp [shift_pow_apply, show k.val ≠ i.val from fun h => hk (Fin.ext h)]
    · simp
  rw [← hl, (h.pow_left i.val).eq, Matrix.mul_apply, toeplitz_apply]
  by_cases hij : i ≤ j
  · rw [dif_pos hij]
    let k : Fin (n+1) := ⟨j.val - i.val, by omega⟩
    rw [Finset.sum_eq_single k]
    · have hk : j.val = k.val + i.val := by dsimp [k]; omega
      rw [shift_pow_apply, if_pos hk, mul_one]
    · intro b _ hn
      have hb : j.val ≠ b.val + i.val := by
        intro he
        exact hn (Fin.ext (by change b.val = j.val - i.val; omega))
      simp [shift_pow_apply, hb]
    · simp
  · rw [dif_neg hij]
    apply Finset.sum_eq_zero
    intro b _
    have hb : j.val ≠ b.val + i.val := by omega
    simp [shift_pow_apply, hb]

theorem reverse_shift (n : ℕ) :
    shift n * Fin.revPerm.permMatrix ℂ = Fin.revPerm.permMatrix ℂ * (shift n)ᵀ := by
  ext i j
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply, Function.id_def, Matrix.transpose_apply, shift]
  rw [Fin.revPerm_symm]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> first | rfl | exfalso; omega

theorem target_of_cayley {n : ℕ} (m : Fin (n+1) → ℝ)
    (B : Mat (n+1)) (v : Fin (n+1) → ℂ) (hB : (B - 1) ^ (n+1) = 0)
    (hD : B * Matrix.diagonal (fun i => (m i : ℂ)) =
      Matrix.diagonal (fun i => (m i : ℂ)) * Bᵀ) (hS : B + Bᴴ = (2 : ℂ) • outer v) :
    ∃ U V : Matrix.unitaryGroup (Fin (n+1)) ℂ, ∃ c : Fin (n+1) → ℂ,
      (U : Mat (n+1)) * Matrix.diagonal (fun i => (m i : ℂ)) * (V : Mat (n+1)) = toeplitz c := by
  let D := Matrix.diagonal (fun i => (m i : ℂ))
  obtain ⟨P, w, hp, hd, hs⟩ := cayley_stein B D v hB hD hS
  obtain ⟨Q, hQ⟩ := cyclic_shift P w hp hs
  let W := Q⁻¹
  let J : Matrix.unitaryGroup (Fin (n+1)) ℂ :=
    ⟨Fin.revPerm.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
        inv_mul_cancel, Matrix.permMatrix_one])⟩
  let S := shift (n+1)
  let H : Mat (n+1) := (W : Mat (n+1)) * D * (W : Mat (n+1))ᵀ
  let T : Mat (n+1) := (J : Mat (n+1)) * H
  have hWQ : (W : Mat (n+1)) * (Q : Mat (n+1)) = 1 := by
    change (((W * Q : Matrix.unitaryGroup (Fin (n+1)) ℂ)) : Mat (n+1)) = 1
    simp [W]
  have hQW : (Q : Mat (n+1)) * (W : Mat (n+1)) = 1 := by
    change (((Q * W : Matrix.unitaryGroup (Fin (n+1)) ℂ)) : Mat (n+1)) = 1
    simp [W]
  have hWP : (W : Mat (n+1)) * P = Sᵀ * (W : Mat (n+1)) := by
    have h := congrArg (fun X : Mat (n+1) => (W : Mat (n+1)) * X * (W : Mat (n+1))) hQ
    change (W : Mat (n+1)) * (P * (Q : Mat (n+1))) * (W : Mat (n+1)) =
      (W : Mat (n+1)) * ((Q : Mat (n+1)) * Sᵀ) * (W : Mat (n+1)) at h
    simpa only [← Matrix.mul_assoc, hWQ, Matrix.one_mul,
      Matrix.mul_assoc ((W : Mat (n+1)) * P), hQW, Matrix.mul_one] using h
  have hPw : Pᵀ * (W : Mat (n+1))ᵀ = (W : Mat (n+1))ᵀ * S := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hWP
  have hH : Sᵀ * H = H * S := by
    dsimp [H]
    calc
      _ = ((W : Mat (n+1)) * P) * D * (W : Mat (n+1))ᵀ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWP]
      _ = (W : Mat (n+1)) * (D * Pᵀ) * (W : Mat (n+1))ᵀ := by
        rw [Matrix.mul_assoc (W : Mat (n+1)), hd]
      _ = _ := by simp only [Matrix.mul_assoc, hPw]
  have hT : Commute S T := by
    change S * ((J : Mat (n+1)) * H) = ((J : Mat (n+1)) * H) * S
    rw [← Matrix.mul_assoc, reverse_shift, Matrix.mul_assoc, hH, ← Matrix.mul_assoc]
  refine ⟨J * W, Matrix.UnitaryGroup.transpose W, fun k => T 0 k, ?_⟩
  change ((J : Mat (n+1)) * (W : Mat (n+1))) * D * (W : Mat (n+1))ᵀ = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (W : Mat (n+1)) D]
  exact commute_shift_toeplitz T hT

end OMA.Toeplitz139635

open Set MeasureTheory Filter
open scoped Topology

namespace OMA.Toeplitz139635

abbrev Coord (n : ℕ) := Fin n → ℝ

noncomputable def detForm (n : ℕ) : Coord n [⋀^Fin n]→L[ℝ] ℝ where
  toAlternatingMap := Matrix.detRowAlternating
  cont := by
    change Continuous (fun v : Fin n → Coord n => Matrix.det (Matrix.of v))
    simp only [Matrix.det_apply, Matrix.of_apply]
    fun_prop

def coordVector {n : ℕ} (i : Fin n) : Coord n := Pi.single i 1

noncomputable def sectionJac {n : ℕ} (F : Coord (n+1) → Coord n)
    (t : ℝ) (x : Coord n) : ℝ :=
  detForm n (fun i => fderiv ℝ F (Fin.insertNth 0 t x) (coordVector i.succ))

theorem sectionJac_continuous {n : ℕ} {F : Coord (n+1) → Coord n}
    (hF : ContDiff ℝ 2 F) (t : ℝ) : Continuous (sectionJac F t) := by
  have h : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  exact (detForm n).cont.comp (continuous_pi fun i =>
    (h.comp (continuous_pi fun j => by
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
      · exact continuous_const
      · exact continuous_apply k)).clm_apply continuous_const)

-- The pullback of a weighted volume form is closed; integrate over the cylinder.
theorem form_transport {n : ℕ} (F : Coord (n+1) → Coord n)
    (hF : ContDiff ℝ 2 F) (φ : Coord n → ℝ) (hφ : ContDiff ℝ 1 φ)
    (lo hi : Coord n) (hbox : lo ≤ hi)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc lo hi,
      (∃ i, x i = lo i ∨ x i = hi i) → φ (F (Fin.insertNth 0 t x)) = 0) :
    (∫ x in Icc lo hi, φ (F (Fin.insertNth 0 1 x)) * sectionJac F 1 x) =
      ∫ x in Icc lo hi, φ (F (Fin.insertNth 0 0 x)) * sectionJac F 0 x := by
  let ω : Coord n → Coord n [⋀^Fin n]→L[ℝ] ℝ := fun x => φ x • detForm n
  let η : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ :=
    fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)
  have hω : ContDiff ℝ 1 ω := hφ.smul contDiff_const
  have hη : ∀ x, DifferentiableAt ℝ η x := by
    intro x
    apply DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
    · exact (hω.differentiable (by norm_num)).differentiableAt.comp x
        (hF.differentiable (by norm_num)).differentiableAt
    · exact ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  have hclosed (x : Coord (n+1)) : extDeriv η x = 0 := by
    have htop : extDeriv ω (F x) = 0 := by
      ext v
      change (extDeriv ω (F x)).toAlternatingMap v = 0
      apply AlternatingMap.map_linearDependent
      intro hli
      have hh := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hh
      omega
    change extDeriv (fun y => (ω (F y)).compContinuousLinearMap (fderiv ℝ F y)) x = 0
    rw [extDeriv_pullback ((hω.differentiable (by norm_num)).differentiableAt)
      hF.contDiffAt (by simp), htop]
    ext v
    rfl
  let a : Coord (n+1) := Fin.insertNth 0 0 lo
  let b : Coord (n+1) := Fin.insertNth 0 1 hi
  have hab : a ≤ b := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num [a, b]
    · simpa [a, b] using hbox j
  let flux (i : Fin (n+1)) (x : Coord (n+1)) : ℝ :=
    (-1 : ℝ)^i.val • η x (i.removeNth coordVector)
  have hd (i : Fin (n+1)) (x : Coord (n+1)) :
      HasFDerivAt (flux i)
        ((-1 : ℝ)^i.val • fderiv ℝ (fun y => η y (i.removeNth coordVector)) x) x := by
    have hk : DifferentiableAt ℝ (fun y => η y (i.removeNth coordVector)) x :=
      ((hη x).hasFDerivAt.continuousAlternatingMap_apply_const _).differentiableAt
    exact hk.hasFDerivAt.const_smul ((-1 : ℝ)^i.val)
  let df (i : Fin (n+1)) (x : Coord (n+1)) := fderiv ℝ (flux i) x
  have hdf (x : Coord (n+1)) : ∑ i, df i x (coordVector i) = 0 := by
    have h := congrArg (fun α : Coord (n+1) [⋀^Fin n.succ]→L[ℝ] ℝ => α coordVector) (hclosed x)
    rw [extDeriv_apply (hη x)] at h
    simpa [df, fun i => (hd i x).fderiv, ← Int.cast_smul_eq_zsmul ℝ] using h
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab flux df ∅
    countable_empty (fun i =>
      (show Differentiable ℝ (flux i) from fun x => (hd i x).differentiableAt).continuous.continuousOn)
    (fun x _ i => by simpa only [df, (hd i x).fderiv] using hd i x)
    (by change IntegrableOn (fun x => ∑ i, df i x (coordVector i)) (Icc a b)
        simp [hdf])
  rw [Fin.sum_univ_succ] at hdiv
  have hface (i : Fin (n+1)) (x : Coord n) (hx :
      x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
      i.insertNth (a i) x ∈ Icc a b ∧ i.insertNth (b i) x ∈ Icc a b := by
    have h (c : ℝ) (hc₁ : a i ≤ c) (hc₂ : c ≤ b i) :
        Fin.insertNth i c x ∈ Icc a b := by
      constructor <;> intro j
      · rcases eq_or_ne j i with rfl | hj
        · simpa using hc₁
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simpa using hx.1 k
      · rcases eq_or_ne j i with rfl | hj
        · simpa using hc₂
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simpa using hx.2 k
    exact ⟨h _ le_rfl (hab i), h _ (hab i) le_rfl⟩
  have hflux (k : Fin n) (y : Coord (n+1)) (hy : y ∈ Icc a b)
      (hk : y k.succ = a k.succ ∨ y k.succ = b k.succ) : flux k.succ y = 0 := by
    have htt : y 0 ∈ Icc (0 : ℝ) 1 := ⟨by simpa [a] using hy.1 0, by simpa [b] using hy.2 0⟩
    have hxx : (fun j : Fin n => y j.succ) ∈ Icc lo hi :=
      ⟨fun j => by simpa [a] using hy.1 j.succ, fun j => by simpa [b] using hy.2 j.succ⟩
    have hyy : Fin.insertNth 0 (y 0) (fun j : Fin n => y j.succ) = y := by
      funext j
      exact Fin.cases (by simp) (fun k => by simp) j
    have hφ0 := hside _ htt _ hxx ⟨k, by simpa [a, b] using hk⟩
    rw [hyy] at hφ0
    simp [flux, η, ω, hφ0]
  have hsum : (∑ k : Fin n,
      ((∫ x in Icc (a ∘ k.succ.succAbove) (b ∘ k.succ.succAbove),
        flux k.succ (k.succ.insertNth (b k.succ) x)) -
      ∫ x in Icc (a ∘ k.succ.succAbove) (b ∘ k.succ.succAbove),
        flux k.succ (k.succ.insertNth (a k.succ) x))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have ha : (∫ x in Icc (a ∘ k.succ.succAbove) (b ∘ k.succ.succAbove),
        flux k.succ (k.succ.insertNth (a k.succ) x)) = 0 := by
      refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
      intro x hx
      exact hflux _ _ (hface _ _ hx).1 (Or.inl (by simp))
    have hb : (∫ x in Icc (a ∘ k.succ.succAbove) (b ∘ k.succ.succAbove),
        flux k.succ (k.succ.insertNth (b k.succ) x)) = 0 := by
      refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
      intro x hx
      exact hflux _ _ (hface _ _ hx).2 (Or.inr (by simp))
    simp [ha, hb]
  rw [hsum, add_zero] at hdiv
  have h0 (t : ℝ) (x : Coord n) : flux 0 (Fin.insertNth 0 t x) =
      φ (F (Fin.insertNth 0 t x)) * sectionJac F t x := by
    simp [flux, sectionJac, η, ω, Fin.removeNth, Function.comp_def]
  have hlo : a ∘ (0 : Fin (n+1)).succAbove = lo := by funext i; simp [a]
  have hhi : b ∘ (0 : Fin (n+1)).succAbove = hi := by funext i; simp [b]
  change (∫ x in Icc a b, ∑ i, df i x (coordVector i)) = _ at hdiv
  simp only [hdf, integral_zero] at hdiv
  simp only [hlo, hhi, show a 0 = 0 by simp [a], show b 0 = 1 by simp [b], h0] at hdiv
  exact sub_eq_zero.mp hdiv.symm

-- A smooth cutoff around zero detects the positive Jacobian on the initial face.
theorem zero_transport {n : ℕ} (F : Coord (n+1) → Coord n)
    (hF : ContDiff ℝ 2 F) (lo hi x₀ : Coord n)
    (hx₀ : ∀ i, lo i < x₀ i ∧ x₀ i < hi i)
    (hF₀ : F (Fin.insertNth 0 0 x₀) = 0)
    (hj : ∀ x ∈ Icc lo hi, 0 ≤ sectionJac F 0 x)
    (hj₀ : 0 < sectionJac F 0 x₀)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc lo hi,
      (∃ i, x i = lo i ∨ x i = hi i) → F (Fin.insertNth 0 t x) ≠ 0) :
    ∃ x ∈ Icc lo hi, F (Fin.insertNth 0 1 x) = 0 := by
  by_contra! hlast
  let a : Coord (n+1) := Fin.insertNth 0 0 lo
  let b : Coord (n+1) := Fin.insertNth 0 1 hi
  let side : Set (Coord (n+1)) := ⋃ i : Fin n, {y | y i.succ = lo i ∨ y i.succ = hi i}
  let B := Icc a b ∩ ({y | y 0 = 1} ∪ side)
  have hB : IsCompact B := by
    refine isCompact_Icc.inter_right (IsClosed.union (isClosed_eq (continuous_apply 0) continuous_const) ?_)
    exact isClosed_iUnion_of_finite fun i => (isClosed_eq (continuous_apply i.succ) continuous_const).union
      (isClosed_eq (continuous_apply i.succ) continuous_const)
  have hsplit (y : Coord (n+1)) :
      Fin.insertNth 0 (y 0) (fun j : Fin n => y j.succ) = y := by
    funext j
    exact Fin.cases (by simp) (fun k => by simp) j
  have hnot : (0 : Coord n) ∉ F '' B := by
    rintro ⟨y, ⟨hy, hy'⟩, hyF⟩
    have ht : y 0 ∈ Icc (0 : ℝ) 1 := ⟨by simpa [a] using hy.1 0, by simpa [b] using hy.2 0⟩
    have hx : (fun j : Fin n => y j.succ) ∈ Icc lo hi :=
      ⟨fun j => by simpa [a] using hy.1 j.succ, fun j => by simpa [b] using hy.2 j.succ⟩
    rcases hy' with hy₁ | hy₂
    · have hy₁' : y 0 = 1 := hy₁
      exact hlast _ hx (by simpa only [← hy₁', hsplit] using hyF)
    · have h : ∃ i : Fin n, y i.succ = lo i ∨ y i.succ = hi i := by
        simpa [side] using hy₂
      exact hside _ ht _ hx h (by rwa [hsplit])
  obtain ⟨φ, hφ, _, hφdiff, hφrange, hφzero⟩ := exists_contDiff_tsupport_subset (n := 1)
    ((hB.image hF.continuous).isClosed.isOpen_compl.mem_nhds
      (show (0 : Coord n) ∈ (F '' B)ᶜ from hnot))
  have hφB (y : Coord (n+1)) (hy : y ∈ B) : φ (F y) = 0 := by
    by_contra hn
    exact (hφ (subset_tsupport _ hn)) ⟨y, hy, rfl⟩
  have hinsert (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Coord n) (hx : x ∈ Icc lo hi) :
      Fin.insertNth 0 t x ∈ Icc a b := by
    constructor <;> intro j <;> refine Fin.cases ?_ (fun k => ?_) j
    · simpa [a] using ht.1
    · simpa [a] using hx.1 k
    · simpa [b] using ht.2
    · simpa [b] using hx.2 k
  have h := form_transport F hF φ hφdiff lo hi (fun i => (hx₀ i).1.le.trans (hx₀ i).2.le)
    (fun t ht x hx ⟨i, hi'⟩ => hφB _ ⟨hinsert t ht x hx, Or.inr
      (mem_iUnion.mpr ⟨i, by simpa using hi'⟩)⟩)
  have hzero : (∫ x in Icc lo hi, φ (F (Fin.insertNth 0 1 x)) * sectionJac F 1 x) = 0 := by
    refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    intro x hx
    change φ _ * _ = 0
    rw [hφB _ ⟨hinsert 1 (by norm_num) x hx, Or.inl (by simp)⟩, zero_mul]
  let g : Coord n → ℝ := fun x => φ (F (Fin.insertNth 0 0 x)) * sectionJac F 0 x
  have hgc : Continuous g := by
    apply Continuous.mul
    · apply hφdiff.continuous.comp (hF.continuous.comp _)
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (continuous_const : Continuous (fun _ : Coord n => (0 : ℝ)))
      · simpa using (continuous_apply j : Continuous (fun x : Coord n => x j))
    · exact sectionJac_continuous hF 0
  have hg0 : 0 < g x₀ := by
    dsimp [g]
    rw [hF₀, hφzero, one_mul]
    exact hj₀
  let V : Set (Coord n) := {x | 0 < g x} ∩ ⋂ i : Fin n, {x | lo i < x i ∧ x i < hi i}
  have hVopen : IsOpen V := by
    refine (isOpen_lt continuous_const hgc).inter (isOpen_iInter_of_finite fun i => ?_)
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have hν : 0 < (volume : Measure (Coord n)) (Function.support g ∩ Icc lo hi) := by
    refine (hVopen.measure_pos volume ⟨x₀, hg0, mem_iInter.mpr hx₀⟩).trans_le (measure_mono ?_)
    intro x hx
    exact ⟨hx.1.ne', ⟨fun i => ((mem_iInter.mp hx.2 i).1).le,
      fun i => ((mem_iInter.mp hx.2 i).2).le⟩⟩
  have hpos : 0 < ∫ x in Icc lo hi, g x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hgc.continuousOn.integrableOn_compact isCompact_Icc)).2 hν
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (hφrange ⟨_, rfl⟩).1 (hj x hx)
  rw [hzero] at h
  exact hpos.ne' h.symm

end OMA.Toeplitz139635
open Matrix Polynomial
open scoped Matrix
open Set Filter Topology

namespace OMA.Toeplitz139635

abbrev CVector (n : ℕ) := Fin n → ℂ

-- The deformation starts diagonal and keeps off-diagonal entries linear in the real parts.
def poleMatrix {n : ℕ} (g : Fin n → Fin n → ℝ) (t : ℝ) (z : CVector n) :
    Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if i = j then z i else ((t * g i j * (z j).re : ℝ) : ℂ)

def evalDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p : ℂ) : ℂ :=
  ((p • (1 : Matrix (Fin n) (Fin n) ℂ)) - M).det

theorem evalDet_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p : ℂ) :
    evalDet M p = M.charpoly.eval p := by
  rw [evalDet, Matrix.eval_charpoly]
  congr 1
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]

theorem evalDet_diagonal {n : ℕ} (z : CVector n) (p : ℂ) :
    evalDet (Matrix.diagonal z) p = ∏ i, (p - z i) := by
  have h : (p • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal z) =
      Matrix.diagonal (fun i => p - z i) := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [smul_eq_mul]
    · simp [smul_eq_mul, h]
  simp [evalDet, h]

theorem poleMatrix_zero {n : ℕ} (g : Fin n → Fin n → ℝ) (z : CVector n) :
    poleMatrix g 0 z = Matrix.diagonal z := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [poleMatrix]
  · simp [poleMatrix, h]

theorem charpoly_of_distinct_roots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (p : CVector n) (hi : Function.Injective p) (h : ∀ i, evalDet M (p i) = 0) :
    M.charpoly = ∏ i, (X - C (p i)) := by
  classical
  have hroot := roots_eq_of_natDegree_le_card_of_ne_zero
    (p := M.charpoly) (S := Finset.univ.map ⟨p, hi⟩)
    (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      rw [← evalDet_eq]
      exact h i)
    (by simp) M.charpoly_monic.ne_zero
  have hd : M.charpoly.roots.card = M.charpoly.natDegree := by simp [hroot]
  rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq M.charpoly_monic hd, hroot]
  simp [Fin.prod_ofFn, Function.comp_def]

theorem no_zero_real {n : ℕ} (g : Fin n → Fin n → ℝ) (t : ℝ) (z p : CVector n)
    (hp : ∀ i, 0 < (p i).re)
    (h : (poleMatrix g t z).charpoly = ∏ i, (X - C (p i))) (i : Fin n)
    (hz : 0 ≤ (z i).re) : 0 < (z i).re := by
  refine hz.lt_of_ne (fun he => ?_)
  have hd : evalDet (poleMatrix g t z) (z i) = 0 := by
    unfold evalDet
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro j
    rcases eq_or_ne j i with rfl | hn
    · simp [poleMatrix, smul_eq_mul]
    · simp [poleMatrix, smul_eq_mul, hn, ← he]
  rw [evalDet_eq, h, Polynomial.eval_prod] at hd
  simp only [eval_sub, eval_X, eval_C] at hd
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hd
  have hk := congrArg Complex.re (sub_eq_zero.mp hj)
  linarith [hp j]

theorem trace_and_sq_of_roots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (p : CVector n) (hi : Function.Injective p) (h : ∀ i, evalDet M (p i) = 0) :
    M.trace = ∑ i, p i ∧ (M * M).trace = ∑ i, (p i)^2 := by
  classical
  let f := Matrix.toLin' M
  have he (i : Fin n) : Module.End.HasEigenvalue f (p i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    rw [Polynomial.IsRoot, ← evalDet_eq]
    exact h i
  choose u hu using fun i => (he i).exists_hasEigenvector
  have hli := Module.End.eigenvectors_linearIndependent' f p hi u hu
  let b : Module.Basis (Fin n) ℂ (CVector n) :=
    basisOfLinearIndependentOfCardEqFinrank' u hli
      (by simp [Module.finrank_fintype_fun_eq_card])
  have hb (i : Fin n) : b i = u i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i
  have hm : LinearMap.toMatrix b b f = Matrix.diagonal p := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, Module.End.HasEigenvector.apply_eq_smul (hu j)]
    rw [← hb, map_smul, Module.Basis.repr_self]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · simp [hne]
  have ht (N : Matrix (Fin n) (Fin n) ℂ) :
      N.trace = (LinearMap.toMatrix b b (Matrix.toLin' N)).trace := by
    rw [← LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace_toLin'_eq]
  refine ⟨?_, ?_⟩
  · rw [ht, hm, Matrix.trace_diagonal]
  · rw [ht, Matrix.toLin'_mul, ← Module.End.mul_eq_comp, LinearMap.toMatrix_mul, hm, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    simp [pow_two]

theorem pole_box_bound {n : ℕ} {g : Fin n → Fin n → ℝ}
    (hg : ∀ i j, g i j ∈ Icc (0 : ℝ) 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (z : CVector n) (hz : ∀ i, 0 ≤ (z i).re) (p : Fin n → ℝ)
    (hp : ∀ i, 1 ≤ p i ∧ p i ≤ 2) (hi : Function.Injective p)
    (h : ∀ i, evalDet (poleMatrix g t z) (p i) = 0) :
    ∀ i, 0 < (z i).re ∧ (z i).re < 4 * n + 3 ∧ |(z i).im| < 4 * n + 3 := by
  have hic : Function.Injective (fun i => (p i : ℂ)) := fun i j he => hi (Complex.ofReal_injective he)
  obtain ⟨htr, htr₂⟩ := trace_and_sq_of_roots _ _ hic h
  have hs : (∑ i, (z i).re) ≤ 2 * n := by
    have ht₁ := congrArg Complex.re htr
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, poleMatrix, if_true,
      Complex.ofReal_re] at ht₁
    rw [ht₁]
    exact le_trans (Finset.sum_le_sum fun i _ => (hp i).2) (by simp [mul_comm])
  have htr₂n : 0 ≤ ((poleMatrix g t z * poleMatrix g t z).trace).re := by
    rw [htr₂, Complex.re_sum]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hval (i j : Fin n) :
      (poleMatrix g t z i j * poleMatrix g t z j i).re ≤
        (4 * (z i).re * (z j).re) - (if i = j then (z i).im ^ 2 else 0) := by
    rcases eq_or_ne i j with rfl | hij
    · simp [poleMatrix, Complex.mul_re]
      nlinarith [sq_nonneg (z i).re]
    · simp [poleMatrix, hij, hij.symm]
      have hp (u v : Fin n) : t * g u v * (z v).re ≤ 2 * (z v).re := by
        apply mul_le_mul_of_nonneg_right _ (hz v)
        calc
          t * g u v ≤ 1 * g u v := mul_le_mul_of_nonneg_right ht.2 (hg u v).1
          _ ≤ 2 := by simpa using (hg u v).2
      have hp₁ : 0 ≤ t * g i j * (z j).re :=
        mul_nonneg (mul_nonneg ht.1 (hg i j).1) (hz j)
      have hp₂ : 0 ≤ t * g j i * (z i).re :=
        mul_nonneg (mul_nonneg ht.1 (hg j i).1) (hz i)
      have := mul_le_mul (hp i j) (hp j i) hp₂ (mul_nonneg (by norm_num) (hz j))
      nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hval i j))
  have hpsq : (∑ i, (z i).im ^ 2) ≤ 4 * (∑ i, (z i).re) ^ 2 := by
    simp only [← Complex.re_sum, ← Matrix.mul_apply] at hsum
    change 0 ≤ (∑ i, (poleMatrix g t z * poleMatrix g t z) i i).re at htr₂n
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at hsum
    have hc : (∑ i, 4 * (z i).re * ∑ j, (z j).re) = 4 * (∑ i, (z i).re) ^ 2 := by
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hc] at hsum
    linarith
  have hfin : (∑ i, (z i).im ^ 2) ≤ (4 * (n : ℝ)) ^ 2 := by
    have hsum0 : 0 ≤ ∑ i, (z i).re := Finset.sum_nonneg fun i _ => hz i
    have := sq_le_sq' (a := (∑ i, (z i).re)) (b := 2 * (n : ℝ)) (by linarith) hs
    nlinarith [hpsq]
  intro i
  refine ⟨no_zero_real g t z _ (fun j => by simpa using zero_lt_one.trans_le (hp j).1)
    (charpoly_of_distinct_roots _ _ hic h) i (hz i), ?_, ?_⟩
  · have hri := Finset.single_le_sum (f := fun j => (z j).re) (fun j _ => hz j)
      (Finset.mem_univ i)
    linarith
  · have hii := Finset.single_le_sum (f := fun j => (z j).im ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hab := (sq_le_sq.mp (hii.trans hfin))
    rw [abs_of_nonneg (by positivity : 0 ≤ (4 * (n : ℝ)))] at hab
    linarith

end OMA.Toeplitz139635
open Matrix Polynomial
open Set Filter Topology
open scoped Matrix

namespace OMA.Toeplitz139635

noncomputable def complexCoords (n : ℕ) : Coord (n+n) ≃L[ℝ] CVector n :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x i => ⟨x (i.castAdd n), x (i.natAdd n)⟩
    invFun := fun z j =>
      (finSumFinEquiv.symm j).elim (fun i => (z i).re) (fun i => (z i).im)
    left_inv := by
      intro x
      funext j
      obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)).surjective j
      cases j with
      | inl i =>
        change (finSumFinEquiv.symm (i.castAdd n)).elim (fun k => x (k.castAdd n)) _ = _
        rw [finSumFinEquiv_symm_apply_castAdd]; rfl
      | inr i =>
        change (finSumFinEquiv.symm (i.natAdd n)).elim _ (fun k => x (k.natAdd n)) = _
        rw [finSumFinEquiv_symm_apply_natAdd]; rfl
    right_inv := by
      intro z
      funext i
      apply Complex.ext
      · change (finSumFinEquiv.symm (i.castAdd n)).elim _ _ = _
        rw [finSumFinEquiv_symm_apply_castAdd]; rfl
      · change (finSumFinEquiv.symm (i.natAdd n)).elim _ _ = _
        rw [finSumFinEquiv_symm_apply_natAdd]; rfl
    map_add' := by
      intro x y
      funext i
      apply Complex.ext <;> rfl
    map_smul' := by
      intro a x
      funext i
      apply Complex.ext
      · simp [Pi.smul_apply]
      · simp [Pi.smul_apply] }

theorem complexCoords_re {n : ℕ} (x : Coord (n+n)) (i : Fin n) :
    ((complexCoords n) x i).re = x (i.castAdd n) := rfl

theorem complexCoords_im {n : ℕ} (x : Coord (n+n)) (i : Fin n) :
    ((complexCoords n) x i).im = x (i.natAdd n) := rfl

theorem complexCoords_symm_inl {n : ℕ} (z : CVector n) (i : Fin n) :
    (complexCoords n).symm z (i.castAdd n) = (z i).re := by
  change (finSumFinEquiv.symm (i.castAdd n)).elim _ _ = _
  simp

theorem complexCoords_symm_inr {n : ℕ} (z : CVector n) (i : Fin n) :
    (complexCoords n).symm z (i.natAdd n) = (z i).im := by
  change (finSumFinEquiv.symm (i.natAdd n)).elim _ _ = _
  rw [finSumFinEquiv_symm_apply_natAdd]; rfl

theorem coord_cases {n : ℕ} (a : Fin (n+n)) :
    (∃ i : Fin n, a = i.castAdd n) ∨ (∃ i : Fin n, a = i.natAdd n) := by
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)).surjective a
  cases j with
  | inl i => exact Or.inl ⟨i, rfl⟩
  | inr i => exact Or.inr ⟨i, rfl⟩

noncomputable def poleMap {n : ℕ} (g : Fin n → Fin n → ℝ) (p : CVector n) :
    Coord (n+n+1) → Coord (n+n) := fun x =>
  (complexCoords n).symm fun i =>
    evalDet (poleMatrix g (x 0) ((complexCoords n) (fun j : Fin (n+n) => x j.succ))) (p i)

theorem poleMap_smooth {n : ℕ} (g : Fin n → Fin n → ℝ) (p : CVector n) :
    ContDiff ℝ 2 (poleMap g p) := by
  unfold poleMap
  apply (complexCoords n).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro k
  simp only [evalDet, Matrix.det_apply, Matrix.sub_apply, poleMatrix, Matrix.smul_apply]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  apply contDiff_prod
  intro i _
  split_ifs
  · fun_prop
  · refine ContDiff.sub contDiff_const ?_
    change ContDiff ℝ 2 (Complex.ofRealCLM ∘ _)
    apply Complex.ofRealCLM.contDiff.comp
    change ContDiff ℝ 2 (fun y : Coord (n+n+1) => y 0 * g (σ i) i * y (i.castAdd n).succ)
    exact ((contDiff_apply ℝ ℝ (0 : Fin (n+n+1))).mul contDiff_const).mul
      (contDiff_apply ℝ ℝ (i.castAdd n).succ)

theorem poleMap_slice {n : ℕ} (g : Fin n → Fin n → ℝ) (p : CVector n) (t : ℝ)
    (x : Coord (n+n)) :
    poleMap g p (Fin.insertNth 0 t x) =
      (complexCoords n).symm (fun i => evalDet (poleMatrix g t ((complexCoords n) x)) (p i)) := by
  simp [poleMap]

def zeroSlice {n : ℕ} (p : CVector n) (z : CVector n) : CVector n :=
  fun i => ∏ j, (p i - z j)

theorem zeroSlice_differentiable {n : ℕ} (p : CVector n) :
    Differentiable ℂ (zeroSlice p) := by
  apply differentiable_pi.mpr
  intro i
  unfold zeroSlice
  fun_prop

theorem zeroSlice_deriv_injective {n : ℕ} (p : CVector n) (hp : Function.Injective p) :
    Function.Injective (fderiv ℂ (zeroSlice p) p) := by
  let L (i : Fin n) : CVector n →L[ℂ] ℂ := -ContinuousLinearMap.proj i
  have h (i : Fin n) : HasFDerivAt (fun z => zeroSlice p z i)
      ((∏ j ∈ Finset.univ.erase i, (p i - p j)) • L i) p := by
    have heq (z : CVector n) :
        zeroSlice p z i = (p i - z i) * ∏ j ∈ Finset.univ.erase i, (p i - z j) := by
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    simp_rw [heq]
    have h₁ : HasFDerivAt (fun z : CVector n => p i - z i) (L i) p := by
      let P : CVector n →L[ℂ] ℂ := ContinuousLinearMap.proj i
      change HasFDerivAt (fun z : CVector n => p i - P z) (-P) p
      rw [← zero_sub P]
      exact (hasFDerivAt_const (p i) p).fun_sub P.hasFDerivAt
    have h₂ : DifferentiableAt ℂ (fun z : CVector n =>
        ∏ j ∈ Finset.univ.erase i, (p i - z j)) p := by fun_prop
    apply (h₁.fun_mul h₂.hasFDerivAt).congr_fderiv
    ext w
    simp
  intro u v huv
  funext i
  have heval := ((ContinuousLinearMap.proj i : CVector n →L[ℂ] ℂ).hasFDerivAt.comp p
      ((zeroSlice_differentiable p p).hasFDerivAt)).fderiv
  have heval' : (ContinuousLinearMap.proj i : CVector n →L[ℂ] ℂ).comp
      (fderiv ℂ (zeroSlice p) p) = (∏ j ∈ Finset.univ.erase i, (p i - p j)) • L i :=
    heval.symm.trans (h i).fderiv
  have hz : (∏ j ∈ Finset.univ.erase i, (p i - p j)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (fun he => (Finset.ne_of_mem_erase hj).symm (hp he))
  have key : ((∏ j ∈ Finset.univ.erase i, (p i - p j)) • L i) u =
      ((∏ j ∈ Finset.univ.erase i, (p i - p j)) • L i) v := by
    rw [← heval']
    exact congrArg (fun x : CVector n => x i) huv
  have hk := mul_left_cancel₀ hz (show (∏ j ∈ Finset.univ.erase i, (p i - p j)) * -(u i) =
    (∏ j ∈ Finset.univ.erase i, (p i - p j)) * -(v i) by simpa [L] using key)
  exact neg_injective hk

theorem sectionJac_eq_det {m : ℕ} (F : Coord (m+1) → Coord m)
    (hd : Differentiable ℝ F) (t : ℝ) (x : Coord m) :
    sectionJac F t x =
      (fderiv ℝ (fun z => F (Fin.insertNth 0 t z)) x).toLinearMap.det := by
  let A : Coord m →L[ℝ] Coord (m+1) := ContinuousLinearMap.pi
    (fun i => Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i)
  have ha : HasFDerivAt (fun z : Coord m => Fin.insertNth (0 : Fin (m+1)) t z) A x := by
    apply hasFDerivAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [A] using (hasFDerivAt_const t x)
    · have h' : (fun z : Coord m => Fin.insertNth (α := fun _ => ℝ) (0 : Fin (m+1)) t z j.succ) = fun z => z j := by
        funext z
        simp
      rw [h']
      change HasFDerivAt (fun z : Coord m => z j) (ContinuousLinearMap.proj j) x
      exact hasFDerivAt_apply j x
  have hA (i : Fin m) : A (coordVector i) = coordVector i.succ := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [A, coordVector]
    · simp [A, coordVector, Pi.single_apply]
  have hh := ((hd _).hasFDerivAt.comp x ha).fderiv
  simp only [Function.comp_def] at hh
  rw [hh, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin m)), ← Matrix.det_transpose]
  change (Matrix.of (fun i => fderiv ℝ F (Fin.insertNth 0 t x) (coordVector i.succ))).det = _
  congr 1
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change (fderiv ℝ F (Fin.insertNth 0 t x) (coordVector i.succ)) j =
    (fderiv ℝ F (Fin.insertNth 0 t x) (A (coordVector i))) j
  rw [hA]

theorem poleMap_jac {n : ℕ} (g : Fin n → Fin n → ℝ) (p : CVector n)
    (x : Coord (n+n)) :
    sectionJac (poleMap g p) 0 x =
      Complex.normSq (fderiv ℂ (zeroSlice p) ((complexCoords n) x)).toLinearMap.det := by
  rw [sectionJac_eq_det _ ((poleMap_smooth g p).differentiable (by norm_num))]
  · have heq : (fun z => poleMap g p (Fin.insertNth 0 0 z)) =
        fun z => (complexCoords n).symm (zeroSlice p ((complexCoords n) z)) := by
      funext z
      rw [poleMap_slice, poleMatrix_zero]
      congr 1
      funext i
      exact evalDet_diagonal _ _
    rw [heq]
    let e := complexCoords n
    let A := fderiv ℂ (zeroSlice p) (e x)
    have hA : HasFDerivAt (zeroSlice p) A (e x) :=
      (zeroSlice_differentiable p _).hasFDerivAt
    have hh := e.symm.hasFDerivAt.comp x ((hA.restrictScalars ℝ).comp x e.hasFDerivAt)
    change (fderiv ℝ (fun z => e.symm (zeroSlice p (e z))) x).toLinearMap.det = _
    have hh' := hh.fderiv
    simp only [Function.comp_def] at hh'
    rw [hh']
    change ((e.symm.toLinearEquiv.toLinearMap.comp ((A.toLinearMap.restrictScalars ℝ).comp
      e.toLinearEquiv.toLinearMap))).det = _
    calc
      _ = (A.toLinearMap.restrictScalars ℝ).det := by
        simpa only [LinearEquiv.symm_symm, ContinuousLinearEquiv.toLinearEquiv_symm,
          LinearMap.comp_assoc] using
          LinearMap.det_conj (A.toLinearMap.restrictScalars ℝ) e.toLinearEquiv.symm
      _ = _ := by
        rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
        rfl

end OMA.Toeplitz139635
open Matrix Polynomial
open Set Filter Topology
open scoped Matrix

namespace OMA.Toeplitz139635

def poleRadius (n : ℕ) : ℝ := 4 * n + 3

noncomputable def boxLo (n : ℕ) : Coord (n+n) :=
  (complexCoords n).symm (fun _ => ⟨0, -poleRadius n⟩)

noncomputable def boxHi (n : ℕ) : Coord (n+n) :=
  (complexCoords n).symm (fun _ => ⟨poleRadius n, poleRadius n⟩)

theorem in_pole_box {n : ℕ} {x : Coord (n+n)} (hx : x ∈ Icc (boxLo n) (boxHi n)) :
    ∀ i, 0 ≤ ((complexCoords n) x i).re := by
  intro i
  simpa [complexCoords_re, boxLo, complexCoords_symm_inl] using hx.1 (i.castAdd n)

theorem poles_exist_distinct {n : ℕ} {g : Fin n → Fin n → ℝ}
    (hg : ∀ i j, g i j ∈ Icc (0 : ℝ) 2)
    (p : Fin n → ℝ) (hp : ∀ i, 1 ≤ p i ∧ p i ≤ 2) (hi : Function.Injective p) :
    ∃ x ∈ Icc (boxLo n) (boxHi n), ∀ z : ℂ,
      evalDet (poleMatrix g 1 ((complexCoords n) x)) z = ∏ i, (z - (p i : ℂ)) := by
  let q : CVector n := fun i => p i
  have hiq : Function.Injective q := fun _ _ hh => hi (Complex.ofReal_injective hh)
  let x₀ := (complexCoords n).symm q
  have hinner (j : Fin (n+n)) : boxLo n j < x₀ j ∧ x₀ j < boxHi n j := by
    rcases coord_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [boxLo, boxHi, x₀, complexCoords_symm_inl, q, Complex.ofReal_re]
      dsimp [poleRadius]
      have := hp i
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    · simp only [boxLo, boxHi, x₀, complexCoords_symm_inr, q, Complex.ofReal_im]
      dsimp [poleRadius]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have hzero : poleMap g q (Fin.insertNth 0 0 x₀) = 0 := by
    dsimp only [x₀]
    rw [poleMap_slice, ContinuousLinearEquiv.apply_symm_apply, poleMatrix_zero,
      ← (complexCoords n).symm.map_zero]
    congr
    funext i
    rw [evalDet_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hdet : 0 < sectionJac (poleMap g q) 0 x₀ := by
    dsimp only [x₀]
    rw [poleMap_jac, ContinuousLinearEquiv.apply_symm_apply, Complex.normSq_pos]
    intro he
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
      (LinearMap.ker_eq_bot.mpr (zeroSlice_deriv_injective q hiq))
  have hedge : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (boxLo n) (boxHi n),
      (∃ i, x i = boxLo n i ∨ x i = boxHi n i) →
      poleMap g q (Fin.insertNth 0 t x) ≠ 0 := by
    intro t ht x hx ⟨j, hj⟩ he
    rw [poleMap_slice, ← (complexCoords n).symm.map_zero] at he
    have hroot (i : Fin n) : evalDet (poleMatrix g t ((complexCoords n) x)) (p i) = 0 :=
      congrFun ((complexCoords n).symm.injective he) i
    have hb := pole_box_bound hg ht ((complexCoords n) x) (in_pole_box hx) p hp hi hroot
    rcases coord_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · specialize hb i
      rw [complexCoords_re] at hb
      simp only [boxLo, boxHi, complexCoords_symm_inl] at hj
      rcases hj with h | h <;> linarith [hb.1, hb.2.1, show poleRadius n = 4*n+3 from rfl]
    · specialize hb i
      rw [complexCoords_im, abs_lt] at hb
      simp only [boxLo, boxHi, complexCoords_symm_inr] at hj
      rcases hj with h | h <;> linarith [hb.2.2.1, hb.2.2.2, show poleRadius n = 4*n+3 from rfl]
  obtain ⟨x, hx, he⟩ := zero_transport (poleMap g q) (poleMap_smooth g q)
    (boxLo n) (boxHi n) x₀ hinner hzero
    (fun u _ => by rw [poleMap_jac]; exact Complex.normSq_nonneg _) hdet hedge
  rw [poleMap_slice, ← (complexCoords n).symm.map_zero] at he
  have hchar := charpoly_of_distinct_roots _ q hiq
    (fun i => congrFun ((complexCoords n).symm.injective he) i)
  exact ⟨x, hx, fun z => by simp [evalDet_eq, hchar, q, Polynomial.eval_prod]⟩

noncomputable def perturbPole {n : ℕ} (t : ℝ) (i : Fin n) : ℝ :=
  1 + t * ((i.val : ℝ) + 1) / (n + 1)

-- Coalesce distinct positive poles using one compact box for all perturbations.
theorem poleMatrix_all_one {n : ℕ} {g : Fin n → Fin n → ℝ}
    (hg : ∀ i j, g i j ∈ Icc (0 : ℝ) 2) :
    ∃ z : CVector n, (∀ i, 0 < (z i).re) ∧
      (poleMatrix g 1 z).charpoly = (X - 1)^n := by
  let K : Set (ℝ × Coord (n+n)) :=
    (Icc 0 1 ×ˢ Icc (boxLo n) (boxHi n)) ∩
      ⋂ w : ℂ, {u | evalDet (poleMatrix g 1 ((complexCoords n) u.2)) w =
        ∏ i : Fin n, (w - (perturbPole u.1 i : ℂ))}
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_iInter fun w => isClosed_eq ?_ ?_)
    · simp only [evalDet, Matrix.det_apply, Matrix.sub_apply, poleMatrix, Matrix.smul_apply]
      apply continuous_finsetSum
      intro σ _
      apply Continuous.const_smul
      apply continuous_finsetProd
      intro i _
      split_ifs <;> fun_prop
    · unfold perturbPole
      fun_prop
  have hsub : Ioc (0 : ℝ) 1 ⊆ Prod.fst '' K := by
    intro t ht
    have hp (i : Fin n) : 1 ≤ perturbPole t i ∧ perturbPole t i ≤ 2 := by
      have hb : (i.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ i.isLt.le
      unfold perturbPole
      constructor
      · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg ht.1.le (by positivity)) (by positivity))
      · have hh : t * ((i.val : ℝ) + 1) ≤ n + 1 :=
          (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans (by rw [one_mul]; exact hb)
        have hd := (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2 hh
        linarith
    have hi : Function.Injective (perturbPole t : Fin n → ℝ) := by
      intro i j h
      have hp : (n : ℝ) + 1 ≠ 0 := by positivity
      have hh : t ≠ 0 := ht.1.ne'
      simp only [perturbPole, add_right_inj, div_left_inj' hp] at h
      have h' := mul_left_cancel₀ hh h
      exact Fin.ext (by exact_mod_cast (add_right_cancel h'))
    obtain ⟨x, hx, hh⟩ := poles_exist_distinct hg (perturbPole t) hp hi
    exact ⟨(t,x), ⟨⟨⟨ht.1.le, ht.2⟩, hx⟩, mem_iInter.mpr hh⟩, rfl⟩
  have hclosure : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by rw [closure_Ioc (by norm_num)]; norm_num
  have h0 := closure_minimal hsub (hK.image continuous_fst).isClosed hclosure
  obtain ⟨⟨t,x⟩, ⟨hx, he⟩, ht⟩ := h0
  change t = 0 at ht
  subst t
  let z := (complexCoords n) x
  have hchar : (poleMatrix g 1 z).charpoly = (X-1)^n := by
    apply Polynomial.funext
    intro w
    have hh := mem_iInter.mp he w
    change evalDet (poleMatrix g 1 z) w = ∏ i : Fin n, (w - (perturbPole 0 i : ℂ)) at hh
    simpa [evalDet_eq, perturbPole, Polynomial.eval_pow, Polynomial.eval_sub] using hh
  have hchar' : (poleMatrix g 1 z).charpoly = ∏ _ : Fin n, (X - C (1 : ℂ)) := by
    simpa using hchar
  exact ⟨z, fun i => no_zero_real g 1 z (fun _ => 1) (by simp) hchar' i (in_pole_box hx.2 i),
    hchar⟩

end OMA.Toeplitz139635
open Matrix Polynomial
open Set
open scoped Matrix

namespace OMA.Toeplitz139635

noncomputable def factorWeight {n : ℕ} (m : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if m i + m j = 0 then 1 else (2 * m i) / (m i + m j)

theorem factorWeight_box {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 ≤ m i) (i j : Fin n) :
    factorWeight m i j ∈ Icc (0 : ℝ) 2 := by
  unfold factorWeight
  split_ifs with h
  · norm_num
  · have hpos : 0 < m i + m j := lt_of_le_of_ne (add_nonneg (hm i) (hm j)) (Ne.symm h)
    exact ⟨div_nonneg (mul_nonneg (by norm_num) (hm i)) hpos.le, (div_le_iff₀ hpos).2 (by linarith [hm j])⟩

theorem factorWeight_add {n : ℕ} (m : Fin n → ℝ) (i j : Fin n) :
    factorWeight m i j + factorWeight m j i = 2 := by
  unfold factorWeight
  rw [add_comm (m j) (m i)]
  split_ifs with h
  · norm_num
  · rw [← add_div]
    field_simp

theorem factorWeight_intertwine {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 ≤ m i) (i j : Fin n) :
    factorWeight m i j * m j = m i * factorWeight m j i := by
  unfold factorWeight
  rw [add_comm (m j) (m i)]
  split_ifs with h
  · simp only [one_mul, mul_one]
    linarith [hm i, hm j]
  · field_simp

-- Rescale by diagonal square roots to obtain the desired Hermitian part and intertwiner.
theorem construct_accretive {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∃ (B : Mat n) (v : Fin n → ℂ), (B - 1) ^ n = 0 ∧
      B * Matrix.diagonal (fun i => (m i : ℂ)) =
        Matrix.diagonal (fun i => (m i : ℂ)) * Bᵀ ∧ B + Bᴴ = (2 : ℂ) • outer v := by
  let g := factorWeight m
  obtain ⟨z, hz, hchar⟩ := poleMatrix_all_one (g := g) (factorWeight_box m hm)
  let r (i : Fin n) : ℝ := Real.sqrt (z i).re
  have hr (i : Fin n) : 0 < r i := Real.sqrt_pos.2 (hz i)
  have hr₂ (i : Fin n) : r i ^ 2 = (z i).re := Real.sq_sqrt (hz i).le
  let A := poleMatrix g 1 z
  let B : Mat n := fun i j => if i = j then z i else ((g i j * r i * r j : ℝ) : ℂ)
  let E : Mat n := Matrix.diagonal (fun i => (r i : ℂ))
  let E' : Mat n := Matrix.diagonal (fun i => (r i : ℂ)⁻¹)
  have hER : E * E' = 1 := by
    dsimp only [E, E']
    rw [Matrix.diagonal_mul_diagonal]
    have hv : (fun i => (r i : ℂ) * (r i : ℂ)⁻¹) = fun _ => 1 := by
      funext i
      exact mul_inv_cancel₀ (by exact_mod_cast (hr i).ne')
    rw [hv, Matrix.diagonal_one]
  have hEL : E' * E = 1 := by
    exact mul_eq_one_comm.mp hER
  have bd (i : Fin n) : B i i = z i := if_pos rfl
  have bo (i j : Fin n) (hne : i ≠ j) :
      B i j = ((g i j * r i * r j : ℝ) : ℂ) := if_neg hne
  have ad (i : Fin n) : A i i = z i := if_pos rfl
  have ao (i j : Fin n) (hne : i ≠ j) :
      A i j = ((g i j * (z j).re : ℝ) : ℂ) := by simp [A, poleMatrix, hne]
  have hbE : B * E = E * A := by
    ext i j
    change (B * Matrix.diagonal (fun k => (r k : ℂ))) i j =
      (Matrix.diagonal (fun k => (r k : ℂ)) * A) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases eq_or_ne i j with rfl | hij
    · rw [bd, ad, mul_comm]
    · rw [bo i j hij, ao i j hij]
      push_cast
      have hh : (r j : ℂ) * r j = ((z j).re : ℂ) := by exact_mod_cast (show r j * r j = _ by simpa [pow_two] using hr₂ j)
      rw [show ((g i j : ℂ) * r i * r j) * r j = (r i : ℂ) * (g i j * (r j * r j)) by ring, hh]
  have hb : B = (E * A) * E' := by
    rw [← hbE, Matrix.mul_assoc, hER, Matrix.mul_one]
  have hc : B.charpoly = (X - 1) ^ n := by
    rw [hb, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hEL, Matrix.one_mul]
    exact hchar
  have hn : (B - 1) ^ n = 0 := by
    have h := B.aeval_self_charpoly
    rw [hc] at h
    simpa using h
  refine ⟨B, fun i => r i, hn, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [bd, mul_comm]
    · rw [bo i j hij, bo j i hij.symm]
      have hh := factorWeight_intertwine m hm i j
      change (g i j * m j : ℝ) = m i * g j i at hh
      exact_mod_cast (calc
        g i j * r i * r j * m j = (g i j * m j) * (r i * r j) := by ring
        _ = (m i * g j i) * (r i * r j) := by rw [hh]
        _ = m i * (g j i * r j * r i) := by ring)
  · ext i j
    rw [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.smul_apply]
    change B i j + star (B j i) = 2 * ((r i : ℂ) * star (r j : ℂ))
    rcases eq_or_ne i j with rfl | hij
    · rw [bd]
      apply Complex.ext
      · simp [Complex.mul_re, pow_two] at hr₂ ⊢
        nlinarith [hr₂ i]
      · simp [Complex.mul_im]
    · rw [bo i j hij, bo j i hij.symm]
      simp only [Complex.star_def, Complex.conj_ofReal]
      have hh := factorWeight_add m i j
      change g i j + g j i = 2 at hh
      exact_mod_cast (calc
        g i j * r i * r j + g j i * r j * r i = (g i j + g j i) * (r i * r j) := by ring
        _ = 2 * (r i * r j) := by rw [hh])

end OMA.Toeplitz139635

theorem OMA.mo139635_root : type_of% @OMA.S_mo_139635.main := by
  intro n m hm
  cases n with
  | zero => exact OMA.Toeplitz139635.zero_dimension m
  | succ n =>
    obtain ⟨B, v, hB, hD, hS⟩ := OMA.Toeplitz139635.construct_accretive m hm
    exact OMA.Toeplitz139635.target_of_cayley m B v hB hD hS

theorem OMA.solution : OMA.R_mo_139635_R1.H1 := by
  intro n _ m hm
  obtain ⟨U, V, c, h⟩ := OMA.mo139635_root n m hm
  refine ⟨c, ?_⟩
  intro T x
  have hT : T = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (m i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ) := h.symm
  rw [hT]
  have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp U.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hV : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp V.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hDD : (Matrix.diagonal (fun i => (m i : ℂ)))ᴴ * Matrix.diagonal (fun i => (m i : ℂ)) =
      Matrix.diagonal (fun i => (m i : ℂ) ^ 2) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [sq]
  have key : x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) -
      ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (m i : ℂ)) *
        (V : Matrix (Fin n) (Fin n) ℂ))ᴴ *
      ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (m i : ℂ)) *
        (V : Matrix (Fin n) (Fin n) ℂ)) =
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal (fun i => (m i : ℂ) ^ 2)) *
        (V : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← hDD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ (U : Matrix (Fin n) (Fin n) ℂ), hU,
      Matrix.one_mul]
  rw [key, Matrix.det_mul, Matrix.det_mul]
  have hdet : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ.det * (V : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [← Matrix.det_mul, hV, Matrix.det_one]
  rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, Matrix.det_diagonal]
  calc (V : Matrix (Fin n) (Fin n) ℂ)ᴴ.det * (∏ i, (x ^ 2 - (m i : ℂ) ^ 2)) *
        (V : Matrix (Fin n) (Fin n) ℂ).det
      = (∏ i, (x ^ 2 - (m i : ℂ) ^ 2)) *
          ((V : Matrix (Fin n) (Fin n) ℂ)ᴴ.det * (V : Matrix (Fin n) (Fin n) ℂ).det) := by ring
    _ = ∏ i, (x ^ 2 - (m i : ℂ) ^ 2) := by rw [hdet, mul_one]
