import OMAStatements.S_mo_263970
import Mathlib

namespace OMA.W2657
open OMA.S_mo_263970

theorem qAct_mul (U V : Mat2) (Q : Form2) : qAct V (qAct U Q) = qAct (mMul U V) Q := by
  obtain ⟨u1, u2, u3, u4⟩ := U
  obtain ⟨v1, v2, v3, v4⟩ := V
  obtain ⟨a, b, c⟩ := Q
  simp only [qAct, mMul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem det_mul (U V : Mat2) : mDet (mMul U V) = mDet U * mDet V := by
  obtain ⟨u1, u2, u3, u4⟩ := U
  obtain ⟨v1, v2, v3, v4⟩ := V
  simp only [mDet, mMul]
  ring

theorem disc_qAct (U : Mat2) (Q : Form2) :
    formDisc (qAct U Q) = mDet U * mDet U * formDisc Q := by
  obtain ⟨u1, u2, u3, u4⟩ := U
  obtain ⟨a, b, c⟩ := Q
  simp only [qAct, mDet, formDisc]
  ring

theorem reduce (n : ℕ) : ∀ Q : Form2, 0 < Q.1 → formDisc Q < 0 → Q.1.toNat ≤ n →
    ∃ U : Mat2, mDet U = 1 ∧ IsReduced (qAct U Q) := by
  induction n with
  | zero =>
    intro Q h1 _ h3
    omega
  | succ n ih =>
    intro Q h1 h2 h3
    obtain ⟨a, b, c⟩ := Q
    simp only at h1 h3
    simp only [formDisc] at h2
    obtain ⟨q, r, hr0, hr1, hqr⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 2 * a ∧ r + 2 * a * q = a - b :=
      ⟨(a - b) / (2 * a), (a - b) % (2 * a), Int.emod_nonneg _ (by omega),
        Int.emod_lt_of_pos _ (by omega), Int.emod_add_mul_ediv _ _⟩
    have hb1 : -a < b + 2 * a * q := by linarith
    have hb2 : b + 2 * a * q ≤ a := by linarith
    have hdisc : (b + 2 * a * q) * (b + 2 * a * q) - 4 * a * (a * q * q + b * q + c) < 0 := by
      nlinarith
    have hc : 0 < a * q * q + b * q + c := by
      by_contra hneg
      have hneg := not_lt.mp hneg
      nlinarith [mul_nonneg h1.le (neg_nonneg.mpr hneg), mul_self_nonneg (b + 2 * a * q)]
    have hT : qAct (1, q, 0, 1) (a, b, c) = (a, b + 2 * a * q, a * q * q + b * q + c) := by
      simp only [qAct, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    have hTS : qAct (mMul (1, q, 0, 1) (0, -1, 1, 0)) (a, b, c) =
        (a * q * q + b * q + c, -(b + 2 * a * q), a) := by
      simp only [qAct, mMul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    have hdT : mDet ((1, q, 0, 1) : Mat2) = 1 := by simp [mDet]
    have hdTS : mDet (mMul (1, q, 0, 1) (0, -1, 1, 0)) = 1 := by simp [mDet, mMul]
    by_cases hlt : a * q * q + b * q + c < a
    · obtain ⟨U', hU', hred⟩ := ih (a * q * q + b * q + c, -(b + 2 * a * q), a) hc
        (by simp only [formDisc]; nlinarith) (by simp only; omega)
      refine ⟨mMul (mMul (1, q, 0, 1) (0, -1, 1, 0)) U', ?_, ?_⟩
      · rw [det_mul, hdTS, hU']; rfl
      · rw [← qAct_mul, hTS]; exact hred
    · have hlt := not_lt.mp hlt
      by_cases hgood : a < a * q * q + b * q + c ∨ 0 ≤ b + 2 * a * q
      · refine ⟨(1, q, 0, 1), hdT, ?_⟩
        rw [hT]
        refine ⟨h1, hlt, hb1, hb2, ?_⟩
        intro he
        simp only at he
        rcases hgood with hg | hg
        · omega
        · exact hg
      · obtain ⟨hg1, hg2⟩ := not_or.mp hgood
        refine ⟨mMul (1, q, 0, 1) (0, -1, 1, 0), hdTS, ?_⟩
        rw [hTS]
        refine ⟨hc, ?_, ?_, ?_, ?_⟩
        · simp only; omega
        · simp only; omega
        · simp only; omega
        · intro _; simp only; omega

theorem gauss (Q : Form2) (h1 : 0 < Q.1) (h2 : formDisc Q < 0) :
    ∃ U : Mat2, IsSL2 U ∧ IsReduced (qAct U Q) ∧ formDisc (qAct U Q) = formDisc Q := by
  obtain ⟨U, hU, hred⟩ := reduce Q.1.toNat Q h1 h2 le_rfl
  refine ⟨U, hU, hred, ?_⟩
  rw [disc_qAct, hU]; ring

theorem red_bound (Q : Form2) (h : IsReduced Q) : 3 * Q.1 * Q.1 ≤ -formDisc Q := by
  obtain ⟨a, b, c⟩ := Q
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  simp only [formDisc] at *
  nlinarith [mul_le_mul_of_nonneg_left h2 h1.le, mul_nonneg (sub_nonneg.mpr h4) (by linarith : (0:ℤ) ≤ a + b)]

theorem eqv (U A : Mat2) (hU : IsGL2 U) :
    matToForm (mMul (mMul U A) (mInv U)) =
      (mDet U * (qAct (mInv U) (matToForm A)).1, mDet U * (qAct (mInv U) (matToForm A)).2.1,
        mDet U * (qAct (mInv U) (matToForm A)).2.2) := by
  obtain ⟨u1, u2, u3, u4⟩ := U
  obtain ⟨p, q, r, s⟩ := A
  rcases hU with h | h
  · simp only [mInv, h, mMul, matToForm, qAct, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · simp only [mInv, h, mMul, matToForm, qAct, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

theorem conj_form (W A : Mat2) (h : mDet W = 1) :
    mDet ((W.2.2.2, -W.2.1, -W.2.2.1, W.1) : Mat2) = 1 ∧
    matToForm (mMul (mMul (W.2.2.2, -W.2.1, -W.2.2.1, W.1) A)
      (mInv (W.2.2.2, -W.2.1, -W.2.2.1, W.1))) = qAct W (matToForm A) ∧
    mTr (mMul (mMul (W.2.2.2, -W.2.1, -W.2.2.1, W.1) A)
      (mInv (W.2.2.2, -W.2.1, -W.2.2.1, W.1))) = mTr A := by
  obtain ⟨w1, w2, w3, w4⟩ := W
  obtain ⟨p, q, r, s⟩ := A
  have hd : mDet ((w4, -w2, -w3, w1) : Mat2) = 1 := by
    simp only [mDet] at h ⊢
    linear_combination h
  refine ⟨hd, ?_, ?_⟩
  · simp only [mInv, hd, mMul, matToForm, qAct, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · simp only [mInv, hd, mMul, mTr]
    simp only [mDet] at h
    linear_combination (p + s) * h

theorem key (A : Mat2) (ht : mTr A = 0) (hr : 0 < A.2.2.1) (hd : 0 < mDet A) :
    ∃ U B : Mat2, IsGL2 U ∧ mMul (mMul U A) (mInv U) = B ∧ mTr B = 0 ∧
      IsReduced (matToForm B) ∧ formDisc (matToForm B) = -4 * mDet A := by
  have hdisc : formDisc (matToForm A) = -4 * mDet A := by
    obtain ⟨p, q, r, s⟩ := A
    simp only [formDisc, matToForm, mDet, mTr] at *
    have hs : s = -p := by linarith
    subst hs
    ring
  obtain ⟨W, hW, hred, hd2⟩ := gauss (matToForm A) hr (by rw [hdisc]; linarith)
  obtain ⟨h1, h2, h3⟩ := conj_form W A hW
  refine ⟨_, _, Or.inl h1, rfl, ?_, ?_, ?_⟩
  · rw [h3, ht]
  · rw [h2]; exact hred
  · rw [h2, hd2, hdisc]

theorem lift (A T : Mat2) (h : GL2Conj (A.1, -A.2.1, -A.2.2.1, A.2.2.2) T) : GL2Conj A T := by
  obtain ⟨U, hU, hc⟩ := h
  obtain ⟨u1, u2, u3, u4⟩ := U
  obtain ⟨p, q, r, s⟩ := A
  refine ⟨(u1, -u2, u3, -u4), ?_, ?_⟩
  · simp only [IsGL2, mDet] at hU ⊢
    rcases hU with h | h
    · right; linear_combination -h
    · left; linear_combination -h
  · rw [← hc]
    simp only [mInv, mDet, mMul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem inv_mul (X U : Mat2) (hU : IsGL2 U) : mMul (mMul X (mInv U)) U = X := by
  have he : mDet U * mDet U = 1 := by
    rcases hU with h | h <;> rw [h] <;> norm_num
  obtain ⟨u1, u2, u3, u4⟩ := U
  obtain ⟨x1, x2, x3, x4⟩ := X
  simp only [mInv, mMul, mDet, Prod.mk.injEq] at he ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination x1 * he
  · linear_combination x2 * he
  · linear_combination x3 * he
  · linear_combination x4 * he

theorem class1pos (A : Mat2) (ht : mTr A = 0) (hd : mDet A = 1) (hr : 0 < A.2.2.1) :
    GL2Conj A (0, -1, 1, 0) := by
  obtain ⟨U, B, hU, hB, htB, hred, hdisc⟩ := key A ht hr (by rw [hd]; norm_num)
  refine ⟨U, hU, ?_⟩
  rw [hB]
  rw [hd] at hdisc
  obtain ⟨p, q, r, s⟩ := B
  obtain ⟨h1, h2, h3, h4, h5⟩ := hred
  simp only [matToForm, formDisc, mTr] at *
  have hs : s = -p := by linarith
  subst hs
  have hr1 : r = 1 := by nlinarith
  subst hr1
  have hp : p = 0 := by omega
  subst hp
  have hq : q = -1 := by omega
  subst hq
  rfl

theorem class2pos (A : Mat2) (ht : mTr A = 0) (hd : mDet A = 5) (hr : 0 < A.2.2.1) :
    GL2Conj A (0, -5, 1, 0) ∨ GL2Conj A (-1, -3, 2, 1) := by
  obtain ⟨U, B, hU, hB, htB, hred, hdisc⟩ := key A ht hr (by rw [hd]; norm_num)
  rw [hd] at hdisc
  obtain ⟨p, q, r, s⟩ := B
  obtain ⟨h1, h2, h3, h4, h5⟩ := hred
  simp only [matToForm, formDisc, mTr] at *
  have hs : s = -p := by linarith
  subst hs
  have hr3 : r < 3 := by nlinarith
  have hr12 : r = 1 ∨ r = 2 := by omega
  rcases hr12 with hr1 | hr1
  · subst hr1
    have hp : p = 0 := by omega
    subst hp
    have hq : q = -5 := by omega
    subst hq
    left
    exact ⟨U, hU, hB⟩
  · subst hr1
    have hp : p = 0 ∨ p = -1 := by omega
    rcases hp with hp | hp
    · subst hp
      omega
    · subst hp
      have hq : q = -3 := by omega
      subst hq
      right
      exact ⟨U, hU, hB⟩

theorem rne (A : Mat2) (ht : mTr A = 0) (hd : 0 < mDet A) : A.2.2.1 ≠ 0 := by
  obtain ⟨p, q, r, s⟩ := A
  simp only [mTr, mDet] at *
  intro h0
  subst h0
  have hs : s = -p := by linarith
  subst hs
  nlinarith [mul_self_nonneg p]

theorem flipfacts (A : Mat2) : mTr ((A.1, -A.2.1, -A.2.2.1, A.2.2.2) : Mat2) = mTr A ∧
    mDet ((A.1, -A.2.1, -A.2.2.1, A.2.2.2) : Mat2) = mDet A := by
  obtain ⟨p, q, r, s⟩ := A
  simp only [mTr, mDet]
  refine ⟨trivial, by ring⟩

theorem notconj : ¬ GL2Conj (0, -5, 1, 0) (-1, -3, 2, 1) := by
  rintro ⟨U, hU, hc⟩
  have h2 : mMul U (0, -5, 1, 0) = mMul (-1, -3, 2, 1) U := by
    rw [← hc, inv_mul _ U hU]
  obtain ⟨a, b, c, d⟩ := U
  simp only [mMul, Prod.mk.injEq] at h2
  obtain ⟨e1, e2, e3, e4⟩ := h2
  have hb : b = -a - 3 * c := by linarith
  have hd : d = 2 * a + c := by linarith
  subst hb hd
  simp only [IsGL2, mDet] at hU
  rcases hU with h | h
  · have h5 : (2 * a + c) * (2 * a + c) + 5 * (c * c) = 2 := by linear_combination 2 * h
    have hc1 : -1 < c := by nlinarith [mul_self_nonneg (2 * a + c)]
    have hc2 : c < 1 := by nlinarith [mul_self_nonneg (2 * a + c)]
    have hc0 : c = 0 := by omega
    subst hc0
    have ha1 : -1 < a := by nlinarith
    have ha2 : a < 1 := by nlinarith
    have ha0 : a = 0 := by omega
    subst ha0
    norm_num at h5
  · nlinarith [mul_self_nonneg (2 * a + c), mul_self_nonneg c]

end OMA.W2657

open OMA.S_mo_263970 OMA.W2657 in
theorem OMA.solution : type_of% @OMA.S_mo_263970.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨p, q, r, s⟩
    simp only [formDisc, matToForm, mTr, mDet]
    ring
  · rintro ⟨p, q, r, s⟩
    simp only [formToMat, matToForm, mTr, Prod.mk.injEq]
    refine ⟨by omega, by ring, trivial, by omega⟩
  · rintro t d ⟨a, b, c⟩ h
    simp only [formDisc] at h
    obtain ⟨m, hm⟩ : ∃ m : ℤ, t - b = 2 * m := by
      rcases Int.even_or_odd' (t - b) with ⟨m, hm | hm⟩
      · exact ⟨m, hm⟩
      · exfalso
        have h2 : (2 : ℤ) ∣ 1 := by
          refine ⟨2 * (d - a * c) - (2 * m * m + 2 * m + 2 * m * b + b), ?_⟩
          have ht : t = b + (2 * m + 1) := by linarith
          subst ht
          linear_combination -h
        norm_num at h2
    have h1 : (t - b) / 2 = m := by omega
    have h2 : (t + b) / 2 = b + m := by omega
    have ht : t = b + 2 * m := by linarith
    subst ht
    have h4 : 4 * (m * (b + m) - -c * a) = 4 * d := by linear_combination -h
    simp only [formToMat, matToForm, mTr, mDet, h1, h2, Prod.mk.injEq]
    refine ⟨by ring, by linarith, trivial, by ring, by ring⟩
  · intro U A hU
    exact eqv U A hU
  · intro Q h1 h2
    exact gauss Q h1 h2
  · intro Q h
    exact red_bound Q h
  · intro A ht hd
    have hne := rne A ht (by rw [hd]; norm_num)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · apply lift
      obtain ⟨f1, f2⟩ := flipfacts A
      exact class1pos _ (by rw [f1, ht]) (by rw [f2, hd]) (by simp only; omega)
    · exact class1pos A ht hd hpos
  · intro A ht hd
    have hne := rne A ht (by rw [hd]; norm_num)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨f1, f2⟩ := flipfacts A
      rcases class2pos _ (by rw [f1, ht]) (by rw [f2, hd]) (by simp only; omega) with h | h
      · exact Or.inl (lift A _ h)
      · exact Or.inr (lift A _ h)
    · exact class2pos A ht hd hpos
  · exact notconj
