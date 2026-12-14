import OMAStatements.S_mo_417176
import Mathlib

namespace OMA.W2651
open OMA.S_mo_417176 Matrix

theorem part2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.conjTranspose = -A) (hAtr : A.trace = 0)
    (hB : B.conjTranspose = -B) (hBtr : B.trace = 0)
    (hlin : ∀ a b : ℝ, (a : ℂ) • A + (b : ℂ) • B = 0 → a = 0 ∧ b = 0) (a b : ℝ)
    (hcomm : A * B - B * A = (a : ℂ) • A + (b : ℂ) • B) : False := by
  -- Extract the 3 real coordinates of a traceless skew-Hermitian 2×2 matrix:
  -- A = [[i * x, y + i * z], [-y + i * z, -i * x]]
  have hA00 : (A 0 0).re = 0 := by
    have h := congr_arg Complex.re (congr_fun (congr_fun hA 0) 0)
    simp [Matrix.conjTranspose_apply] at h
    linarith
  have hA11 : A 1 1 = -A 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two] at hAtr
    exact eq_neg_of_add_eq_zero_right hAtr
  have hA10 : A 1 0 = -star (A 0 1) := by
    have h := congr_fun (congr_fun hA 0) 1
    simp [Matrix.conjTranspose_apply] at h
    have h' := congr_arg star h
    simp at h'
    exact h'
  have hB00 : (B 0 0).re = 0 := by
    have h := congr_arg Complex.re (congr_fun (congr_fun hB 0) 0)
    simp [Matrix.conjTranspose_apply] at h
    linarith
  have hB11 : B 1 1 = -B 0 0 := by
    simp [Matrix.trace, Fin.sum_univ_two] at hBtr
    exact eq_neg_of_add_eq_zero_right hBtr
  have hB10 : B 1 0 = -star (B 0 1) := by
    have h := congr_fun (congr_fun hB 0) 1
    simp [Matrix.conjTranspose_apply] at h
    have h' := congr_arg star h
    simp at h'
    exact h'
  -- Let (x1, y1, z1) and (x2, y2, z2) be the real coordinates of A and B.
  set x1 : ℝ := (A 0 0).im
  set y1 : ℝ := (A 0 1).re
  set z1 : ℝ := (A 0 1).im
  set x2 : ℝ := (B 0 0).im
  set y2 : ℝ := (B 0 1).re
  set z2 : ℝ := (B 0 1).im
  -- Compute the (0,0).im, (0,1).re, (0,1).im entries of A * B - B * A = a • A + b • B
  have hc00 := congr_arg Complex.im (congr_fun (congr_fun hcomm 0) 0)
  have hc01r := congr_arg Complex.re (congr_fun (congr_fun hcomm 0) 1)
  have hc01i := congr_arg Complex.im (congr_fun (congr_fun hcomm 0) 1)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    Fin.sum_univ_two, hA11, hA10, hB11, hB10, smul_eq_mul,
    Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.star_def,
    Complex.conj_im, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
    hA00, hB00] at hc00 hc01r hc01i
  have hc1 : 2 * (y1 * z2 - z1 * y2) = a * x1 + b * x2 := by
    change 2 * ((A 0 1).re * (B 0 1).im - (A 0 1).im * (B 0 1).re) =
      a * (A 0 0).im + b * (B 0 0).im
    linarith
  have hc2 : 2 * (z1 * x2 - x1 * z2) = a * y1 + b * y2 := by
    change 2 * ((A 0 1).im * (B 0 0).im - (A 0 0).im * (B 0 1).im) =
      a * (A 0 1).re + b * (B 0 1).re
    linarith
  have hc3 : 2 * (x1 * y2 - y1 * x2) = a * z1 + b * z2 := by
    change 2 * ((A 0 0).im * (B 0 1).re - (A 0 1).re * (B 0 0).im) =
      a * (A 0 1).im + b * (B 0 1).im
    linarith
  have hsq : (y1 * z2 - z1 * y2) ^ 2 + (z1 * x2 - x1 * z2) ^ 2 + (x1 * y2 - y1 * x2) ^ 2 = 0 := by
    have hdot : (a * x1 + b * x2) * (y1 * z2 - z1 * y2) +
                (a * y1 + b * y2) * (z1 * x2 - x1 * z2) +
                (a * z1 + b * z2) * (x1 * y2 - y1 * x2) = 0 := by ring
    rw [← hc1, ← hc2, ← hc3] at hdot
    linarith
  have h1 : y1 * z2 - z1 * y2 = 0 := by nlinarith
  have h2 : z1 * x2 - x1 * z2 = 0 := by nlinarith
  have h3 : x1 * y2 - y1 * x2 = 0 := by nlinarith
  -- Therefore (x1, y1, z1) and (x2, y2, z2) are linearly dependent!
  have hdep : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
      u * x1 + v * x2 = 0 ∧ u * y1 + v * y2 = 0 ∧ u * z1 + v * z2 = 0 := by
    by_cases hx1 : x1 ≠ 0
    · refine ⟨x2, -x1, Or.inr (neg_ne_zero.mpr hx1), by ring, ?_, ?_⟩
      · linarith
      · linarith
    · have hx1' : x1 = 0 := Classical.not_not.mp hx1
      by_cases hy1 : y1 ≠ 0
      · refine ⟨y2, -y1, Or.inr (neg_ne_zero.mpr hy1), ?_, by ring, ?_⟩
        · rw [hx1'] at h3 ⊢; linarith
        · linarith
      · have hy1' : y1 = 0 := Classical.not_not.mp hy1
        by_cases hz1 : z1 ≠ 0
        · refine ⟨z2, -z1, Or.inr (neg_ne_zero.mpr hz1), ?_, ?_, by ring⟩
          · rw [hx1'] at h2 ⊢; linarith
          · rw [hy1'] at h1 ⊢; linarith
        · have hz1' : z1 = 0 := Classical.not_not.mp hz1
          exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx1'], by simp [hy1'], by simp [hz1']⟩
  rcases hdep with ⟨u, v, huv, hux, huy, huz⟩
  have hM : (u : ℂ) • A + (v : ℂ) • B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [hA11, hA10, hB11, hB10, hA00, hB00] <;>
      linarith
  have ⟨hu0, hv0⟩ := hlin u v hM
  rcases huv with hu | hv
  · exact hu hu0
  · exact hv hv0

theorem suSub {ι : Type} [Fintype ι] : IsRealLieSubalgebraSu (IsSu (ι := ι)) := by
  refine ⟨fun A h => h, ⟨by simp, by simp⟩, ?_, ?_, ?_⟩
  · intro A B hA hB
    exact ⟨by rw [conjTranspose_add, hA.1, hB.1, neg_add], by rw [trace_add, hA.2, hB.2, add_zero]⟩
  · intro r A hA
    refine ⟨?_, by rw [trace_smul, hA.2, smul_zero]⟩
    rw [conjTranspose_smul, hA.1]
    simp
  · intro A B hA hB
    unfold matComm
    refine ⟨?_, by rw [trace_sub, trace_mul_comm, sub_self]⟩
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.1, hB.1]
    simp

theorem cartComm {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (hA : IsCartanSu A)
    (hB : IsCartanSu B) : matComm A B = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : ι → ℂ, A = diagonal a := by
    refine ⟨fun i => A i i, ?_⟩
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, hA.2 i j h]
  obtain ⟨b, rfl⟩ : ∃ b : ι → ℂ, B = diagonal b := by
    refine ⟨fun i => B i i, ?_⟩
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, hB.2 i j h]
  unfold matComm
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp [mul_comm]

theorem cartSub {ι : Type} [Fintype ι] [DecidableEq ι] :
    IsRealLieSubalgebraSu (IsCartanSu (ι := ι)) := by
  have hz : IsCartanSu (0 : Matrix ι ι ℂ) := ⟨suSub.2.1, by simp⟩
  refine ⟨fun A h => h.1, hz, ?_, ?_, ?_⟩
  · intro A B hA hB
    exact ⟨suSub.2.2.1 A B hA.1 hB.1, fun i j h => by simp [hA.2 i j h, hB.2 i j h]⟩
  · intro r A hA
    exact ⟨suSub.2.2.2.1 r A hA.1, fun i j h => by simp [hA.2 i j h]⟩
  · intro A B hA hB
    rw [cartComm A B hA hB]
    exact hz

theorem cartMax {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (hB : IsSu B)
    (h : ∀ A : Matrix ι ι ℂ, IsCartanSu A → matComm A B = 0) : IsCartanSu B := by
  refine ⟨hB, ?_⟩
  intro i j hij
  let d : ι → ℂ := fun k => (if k = i then Complex.I else 0) - (if k = j then Complex.I else 0)
  have hd : IsCartanSu (diagonal d) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [diagonal_conjTranspose, diagonal_neg]
      congr 1
      funext k
      simp only [d, Pi.star_apply, Pi.neg_apply]
      split_ifs <;> simp
    · rw [trace_diagonal]
      simp [d, Finset.sum_sub_distrib]
    · intro a b hab
      exact diagonal_apply_ne _ hab
  have h1 := congrFun (congrFun (h _ hd) i) j
  unfold matComm at h1
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal] at h1
  have hji : j ≠ i := fun e => hij e.symm
  simp only [d, hij, hji, if_true, if_false, Matrix.zero_apply, sub_zero, zero_sub] at h1
  have h2 : (2 * Complex.I) * B i j = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (by simp)
  · exact h3

theorem soSu {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (hA : IsSo A) : IsSu A := by
  have hT : ∀ i j, A j i = -A i j := fun i j => congrFun (congrFun hA.1 i) j
  refine ⟨?_, ?_⟩
  · ext i j
    rw [conjTranspose_apply, neg_apply, ← hT i j]
    exact Complex.conj_eq_iff_im.mpr (hA.2 j i)
  · unfold trace
    apply Finset.sum_eq_zero
    intro i _
    exact self_eq_neg.mp (hT i i)

theorem soSub {ι : Type} [Fintype ι] : IsRealLieSubalgebraSu (IsSo (ι := ι)) := by
  refine ⟨soSu, ⟨by simp, by simp⟩, ?_, ?_, ?_⟩
  · intro A B hA hB
    exact ⟨by rw [transpose_add, hA.1, hB.1, neg_add], fun i j => by simp [hA.2 i j, hB.2 i j]⟩
  · intro r A hA
    exact ⟨by rw [transpose_smul, hA.1, smul_neg], fun i j => by simp [hA.2 i j]⟩
  · intro A B hA hB
    unfold matComm
    refine ⟨?_, ?_⟩
    · rw [transpose_sub, transpose_mul, transpose_mul, hA.1, hB.1]
      simp
    · intro i j
      simp [Matrix.mul_apply, Complex.im_sum, hA.2, hB.2]

theorem subK {ι κ : Type} (A B : Matrix ι ι ℂ) (C : Matrix κ κ ℂ) :
    kroneckerMap (· * ·) (A - B) C = kroneckerMap (· * ·) A C - kroneckerMap (· * ·) B C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kroneckerMap_apply, sub_mul]

theorem Ksub {ι κ : Type} (A : Matrix ι ι ℂ) (C D : Matrix κ κ ℂ) :
    kroneckerMap (· * ·) A (C - D) = kroneckerMap (· * ·) A C - kroneckerMap (· * ·) A D := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kroneckerMap_apply, mul_sub]

theorem mulK {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι ι ℂ) (C D : Matrix κ κ ℂ) :
    kroneckerMap (· * ·) (A * B) (C * D) =
      kroneckerMap (· * ·) A C * kroneckerMap (· * ·) B D :=
  mul_kronecker_mul A B C D

theorem leftSu {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (hA : IsSu A) : IsSu (kronLeft (κ := κ) A) := by
  refine ⟨?_, ?_⟩
  · have := conjTranspose_kronecker A (1 : Matrix κ κ ℂ)
    rw [hA.1, conjTranspose_one] at this
    unfold kronLeft
    refine Eq.trans this ?_
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [kroneckerMap_apply]
  · have := trace_kronecker A (1 : Matrix κ κ ℂ)
    rw [hA.2, zero_mul] at this
    exact this

theorem rightSu {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (B : Matrix κ κ ℂ)
    (hB : IsSu B) : IsSu (kronRight (ι := ι) B) := by
  refine ⟨?_, ?_⟩
  · have := conjTranspose_kronecker (1 : Matrix ι ι ℂ) B
    rw [hB.1, conjTranspose_one] at this
    unfold kronRight
    refine Eq.trans this ?_
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [kroneckerMap_apply]
  · have := trace_kronecker (1 : Matrix ι ι ℂ) B
    rw [hB.2, mul_zero] at this
    exact this

theorem leftHom {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A₁ A₂ : Matrix ι ι ℂ) :
    kronLeft (κ := κ) (matComm A₁ A₂) = matComm (kronLeft A₁) (kronLeft A₂) := by
  unfold kronLeft matComm
  rw [subK, ← mulK, ← mulK, mul_one]

theorem rightHom {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (B₁ B₂ : Matrix κ κ ℂ) :
    kronRight (ι := ι) (matComm B₁ B₂) = matComm (kronRight B₁) (kronRight B₂) := by
  unfold kronRight matComm
  rw [Ksub, ← mulK, ← mulK, mul_one]

theorem lrComm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    kronLeft A * kronRight B = kronRight B * kronLeft A := by
  unfold kronLeft kronRight
  rw [← mulK, ← mulK, mul_one, one_mul, mul_one, one_mul]

theorem leftAdd {ι κ : Type} [DecidableEq κ] (A B : Matrix ι ι ℂ) :
    kronLeft (κ := κ) (A + B) = kronLeft A + kronLeft B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kronLeft, kroneckerMap_apply, add_mul]

theorem rightAdd {ι κ : Type} [DecidableEq ι] (A B : Matrix κ κ ℂ) :
    kronRight (ι := ι) (A + B) = kronRight A + kronRight B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kronRight, kroneckerMap_apply, mul_add]

theorem leftSmul {ι κ : Type} [DecidableEq κ] (c : ℂ) (A : Matrix ι ι ℂ) :
    kronLeft (κ := κ) (c • A) = c • kronLeft A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kronLeft, kroneckerMap_apply, mul_assoc]

theorem rightSmul {ι κ : Type} [DecidableEq ι] (c : ℂ) (A : Matrix κ κ ℂ) :
    kronRight (ι := ι) (c • A) = c • kronRight A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kronRight, kroneckerMap_apply, mul_left_comm]

theorem leftInj {ι κ : Type} [DecidableEq κ] [Nonempty κ] :
    Function.Injective (kronLeft (ι := ι) (κ := κ)) := by
  intro A A' h
  obtain ⟨k⟩ := ‹Nonempty κ›
  ext i j
  have := congrFun (congrFun h (i, k)) (j, k)
  simpa [kronLeft, kroneckerMap_apply] using this

theorem rightInj {ι κ : Type} [DecidableEq ι] [Nonempty ι] :
    Function.Injective (kronRight (ι := ι) (κ := κ)) := by
  intro A A' h
  obtain ⟨k⟩ := ‹Nonempty ι›
  ext i j
  have := congrFun (congrFun h (k, i)) (k, j)
  simpa [kronRight, kroneckerMap_apply] using this

theorem triv {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (hA : IsSu A)
    (h : kronLeft A = kronRight B) : A = 0 ∧ B = 0 := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨k0⟩ := ‹Nonempty κ›
  have e : ∀ i j k l, A i j * (1 : Matrix κ κ ℂ) k l = (1 : Matrix ι ι ℂ) i j * B k l := by
    intro i j k l
    have := congrFun (congrFun h (i, k)) (j, l)
    simpa [kronLeft, kronRight, kroneckerMap_apply] using this
  have hd : ∀ i k, A i i = B k k := by
    intro i k
    have := e i i k k
    simpa using this
  have hAo : ∀ i j, i ≠ j → A i j = 0 := by
    intro i j hij
    have := e i j k0 k0
    simpa [hij] using this
  have hBo : ∀ k l, k ≠ l → B k l = 0 := by
    intro k l hkl
    have := e i0 i0 k l
    simpa [hkl] using this.symm
  have hBd : ∀ k, B k k = 0 := by
    intro k
    have ht := hA.2
    unfold trace at ht
    simp only [diag_apply, hd _ k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
    rcases mul_eq_zero.mp ht with h1 | h1
    · exact absurd (Nat.cast_eq_zero.mp h1) Fintype.card_ne_zero
    · exact h1
  constructor
  · ext i j
    by_cases hij : i = j
    · subst hij; rw [hd i k0, hBd]; rfl
    · rw [hAo i j hij]; rfl
  · ext k l
    by_cases hkl : k = l
    · subst hkl; rw [hBd]; rfl
    · rw [hBo k l hkl]; rfl

theorem sumSub {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    IsRealLieSubalgebraSu (fun M : Matrix (ι × κ) (ι × κ) ℂ =>
        ∃ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A ∧ IsSu B ∧ M = kronLeft A + kronRight B) := by
  have hz : IsSu (0 : Matrix ι ι ℂ) := suSub.2.1
  have hz' : IsSu (0 : Matrix κ κ ℂ) := suSub.2.1
  refine ⟨?_, ⟨0, 0, hz, hz', ?_⟩, ?_, ?_, ?_⟩
  · rintro M ⟨A, B, hA, hB, rfl⟩
    exact suSub.2.2.1 _ _ (leftSu A hA) (rightSu B hB)
  · ext ⟨i, k⟩ ⟨j, l⟩
    simp [kronLeft, kronRight, kroneckerMap_apply]
  · rintro M N ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
    refine ⟨A + A', B + B', suSub.2.2.1 _ _ hA hA', suSub.2.2.1 _ _ hB hB', ?_⟩
    rw [leftAdd, rightAdd]
    abel
  · rintro r M ⟨A, B, hA, hB, rfl⟩
    refine ⟨(r : ℂ) • A, (r : ℂ) • B, suSub.2.2.2.1 r _ hA, suSub.2.2.2.1 r _ hB, ?_⟩
    rw [leftSmul, rightSmul, smul_add]
  · rintro M N ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
    refine ⟨matComm A A', matComm B B', suSub.2.2.2.2 _ _ hA hA', suSub.2.2.2.2 _ _ hB hB', ?_⟩
    rw [leftHom, rightHom]
    unfold matComm
    have h1 := lrComm A B'
    have h2 := lrComm A' B
    simp only [mul_add, add_mul, h1, h2]
    abel

end OMA.W2651

open OMA.S_mo_417176 OMA.W2651 in
theorem OMA.solution : type_of% @OMA.S_mo_417176.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _
    exact ⟨suSub, cartSub, cartComm, cartMax, soSub⟩
  · intro A B hA hB hlin r s hcomm
    exact part2 A B hA.1 hA.2 hB.1 hB.2 hlin r s hcomm
  · intro ι κ _ _ _ _ _ _
    refine ⟨leftSu, rightSu, leftHom, rightHom, leftInj, rightInj, ?_, ?_, sumSub⟩
    · intro A B
      unfold matComm
      rw [lrComm, sub_self]
    · intro A B hA _ h
      exact triv A B hA h
