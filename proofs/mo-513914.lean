import OMAStatements.S_mo_513914
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_513914

theorem m2ext {F : Type} {X Y : Mat2 F} (h1 : X.a11 = Y.a11) (h2 : X.a12 = Y.a12)
    (h3 : X.a21 = Y.a21) (h4 : X.a22 = Y.a22) : X = Y := by
  cases X; cases Y; simp_all

theorem sl2ext {F : Type} [CommRing F] {A B : SL2 F} (h : A.mat = B.mat) : A = B := by
  cases A; cases B; cases h; rfl

theorem partOne (F : Type) [Field F] :
      (∀ (A B : SL2 F) (X : Mat2 F), det2 (phiAction A B X) = det2 X) ∧
      (∀ (A₁ A₂ B₁ B₂ : SL2 F) (X : Mat2 F),
        phiAction (sl2Mul A₁ A₂) (sl2Mul B₁ B₂) X = phiAction A₁ B₁ (phiAction A₂ B₂ X)) ∧
      (∀ (X : Mat2 F), phiAction (sl2One F) (sl2One F) X = X) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, phiAction A B X = X) ↔
        ((A = sl2One F ∧ B = sl2One F) ∨ (A = sl2NegOne F ∧ B = sl2NegOne F))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩ ⟨x1, x2, x3, x4⟩
    simp only [det2, phiAction, matMul, matTrans] at hA hB ⊢
    linear_combination (x1 * x4 - x2 * x3) * (b1 * b4 - b2 * b3) * hA + (x1 * x4 - x2 * x3) * hB
  · intro A₁ A₂ B₁ B₂ X
    apply m2ext <;> simp only [phiAction, matMul, matTrans, sl2Mul] <;> ring
  · intro X
    apply m2ext <;> simp only [phiAction, matMul, matTrans, sl2One, matOne] <;> ring
  · intro A B
    constructor
    · obtain ⟨⟨a1, a2, a3, a4⟩, hA⟩ := A
      obtain ⟨⟨b1, b2, b3, b4⟩, hB⟩ := B
      simp only [det2] at hA hB
      intro H
      have E1 := H ⟨1, 0, 0, 0⟩
      have E2 := H ⟨0, 1, 0, 0⟩
      have E3 := H ⟨0, 0, 1, 0⟩
      have E4 := H ⟨0, 0, 0, 1⟩
      simp only [phiAction, matMul, matTrans, Mat2.mk.injEq] at E1 E2 E3 E4
      obtain ⟨e11, e12, e13, e14⟩ := E1
      obtain ⟨e21, e22, e23, e24⟩ := E2
      obtain ⟨e31, e32, e33, e34⟩ := E3
      obtain ⟨e41, e42, e43, e44⟩ := E4
      have h1 : a1 * b1 = 1 := by linear_combination e11
      have h2 : a1 * b3 = 0 := by linear_combination e12
      have h3 : a3 * b1 = 0 := by linear_combination e13
      have h4 : a4 * b4 = 1 := by linear_combination e44
      have h5 : a2 * b4 = 0 := by linear_combination e42
      have h6 : a4 * b2 = 0 := by linear_combination e43
      have h7 : a1 * b4 = 1 := by linear_combination e22
      have h8 : a4 * b1 = 1 := by linear_combination e33
      have ha1 : a1 ≠ 0 := left_ne_zero_of_mul_eq_one h1
      have hb1 : b1 ≠ 0 := right_ne_zero_of_mul_eq_one h1
      have ha4 : a4 ≠ 0 := left_ne_zero_of_mul_eq_one h4
      have hb4 : b4 ≠ 0 := right_ne_zero_of_mul_eq_one h4
      have z1 : b3 = 0 := by simpa [ha1] using h2
      have z2 : a3 = 0 := by simpa [hb1] using h3
      have z3 : a2 = 0 := by simpa [hb4] using h5
      have z4 : b2 = 0 := by simpa [ha4] using h6
      subst z1 z2 z3 z4
      have q1 : b1 = b4 := by linear_combination b4 * h1 - b1 * h7
      have q2 : a1 = a4 := by linear_combination a4 * h1 - a1 * h8
      subst q1 q2
      have sq : (a1 - 1) * (a1 + 1) = 0 := by linear_combination hA
      rcases mul_eq_zero.1 sq with s | s
      · have : a1 = 1 := by linear_combination s
        subst this
        have : b1 = 1 := by linear_combination h1
        subst this
        left
        exact ⟨sl2ext (by simp [sl2One, matOne]), sl2ext (by simp [sl2One, matOne])⟩
      · have : a1 = -1 := by linear_combination s
        subst this
        have : b1 = -1 := by linear_combination -h1
        subst this
        right
        exact ⟨sl2ext (by simp [sl2NegOne, matNeg, matOne]),
          sl2ext (by simp [sl2NegOne, matNeg, matOne])⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) X
      · apply m2ext <;> simp only [phiAction, matMul, matTrans, sl2One, matOne] <;> ring
      · apply m2ext <;> simp only [phiAction, matMul, matTrans, sl2NegOne, matNeg, matOne] <;>
          ring

theorem partTwo (F : Type) [Field F] :
      (∀ (X : Mat2 F), det2 (matTrans X) = det2 X) ∧
      (∀ (X : Mat2 F), matTrans (matTrans X) = X) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        matTrans (phiAction A B (matTrans X)) = phiAction B A X) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        det2 (phiAction A B X) = 0 ↔ det2 X = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X; simp only [det2, matTrans]; ring
  · intro X; rfl
  · intro A B X
    apply m2ext <;> simp only [phiAction, matMul, matTrans] <;> ring
  · intro A B X
    rw [(partOne F).1 A B X]

theorem partFour (G₁ G₂ : Grp) (H : SubdirectProd G₁ G₂) :
      IsNormalSubgrp G₁ (fun g₁ => H.mem g₁ G₂.one) ∧
      IsNormalSubgrp G₂ (fun g₂ => H.mem G₁.one g₂) ∧
      (∀ {g₁ g₁' : G₁.carrier} {g₂ g₂' : G₂.carrier},
        H.mem g₁ g₂ → H.mem g₁' g₂' →
        (H.mem (G₁.mul (G₁.inv g₁) g₁') G₂.one ↔ H.mem G₁.one (G₂.mul (G₂.inv g₂) g₂'))) ∧
      (∀ {g₁ h₁ : G₁.carrier} {g₂ h₂ : G₂.carrier},
        H.mem g₁ g₂ →
        H.mem (G₁.mul (G₁.inv g₁) h₁) G₂.one →
        H.mem G₁.one (G₂.mul (G₂.inv g₂) h₂) →
        H.mem h₁ h₂) := by
  have invOne : ∀ G : Grp, G.inv G.one = G.one := by
    intro G
    have h := G.inv_mul G.one
    rwa [G.mul_one] at h
  have cancel : ∀ (G : Grp) (a b : G.carrier), G.mul a (G.mul (G.inv a) b) = b := by
    intro G a b
    rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  refine ⟨⟨H.one_mem, ?_, ?_, ?_⟩, ⟨H.one_mem, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b ha hb
    have := H.mul_mem ha hb
    rwa [G₂.one_mul] at this
  · intro a ha
    have := H.inv_mem ha
    rwa [invOne] at this
  · intro g n hn
    obtain ⟨g₂, hg⟩ := H.surj_left g
    have := H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
    rwa [G₂.mul_one, G₂.mul_inv] at this
  · intro a b ha hb
    have := H.mul_mem ha hb
    rwa [G₁.one_mul] at this
  · intro a ha
    have := H.inv_mem ha
    rwa [invOne] at this
  · intro g n hn
    obtain ⟨g₁, hg⟩ := H.surj_right g
    have := H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
    rwa [G₁.mul_one, G₁.mul_inv] at this
  · intro g₁ g₁' g₂ g₂' h h'
    have hx := H.mul_mem (H.inv_mem h) h'
    constructor
    · intro h1
      have := H.mul_mem (H.inv_mem h1) hx
      rwa [G₁.inv_mul, invOne, G₂.one_mul] at this
    · intro h2
      have := H.mul_mem hx (H.inv_mem h2)
      rwa [G₂.mul_inv, invOne, G₁.mul_one] at this
  · intro g₁ h₁ g₂ h₂ h a b
    have := H.mul_mem (H.mul_mem h a) b
    rwa [G₂.mul_one, cancel, G₁.mul_one, cancel] at this

theorem partThree (F : Type) [Field F] :
      (∀ (A B : SL2 F),
        (∃ c : F, c ≠ 0 ∧ phiAction A B (matE11 F) = matSmul c (matE11 F)) ↔
        (IsUpperTri A.mat ∧ IsUpperTri B.mat)) ∧
      (∀ X : Mat2 F, InWL X → det2 X = 0) ∧
      (∀ X : Mat2 F, InWR X → det2 X = 0) ∧
      (∀ X : Mat2 F, InWR X ↔ InWL (matTrans X)) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, InWL X → InWL (phiAction A B X)) ↔ IsUpperTri A.mat) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, InWR X → InWR (phiAction A B X)) ↔ IsUpperTri B.mat) ∧
      (∀ (A B : SL2 F),
        (∃ c : F, c ≠ 0 ∧ phiAction A B (matOne F) = matSmul c (matOne F)) ↔
        (matMul A.mat (matTrans B.mat) = matOne F ∨
         matMul A.mat (matTrans B.mat) = matNeg (matOne F))) ∧
      (∀ (X₁ X₂ : Mat2 F),
        IsDiag X₁ → IsAntiDiag X₂ → det2 (matAdd X₁ X₂) = det2 X₁ + det2 X₂) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        ((IsDiag A.mat ∧ IsDiag B.mat) ∨ (IsAntiDiag A.mat ∧ IsAntiDiag B.mat)) →
        (IsDiag X → IsDiag (phiAction A B X)) ∧
        (IsAntiDiag X → IsAntiDiag (phiAction A B X))) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        ((IsDiag A.mat ∧ IsAntiDiag B.mat) ∨ (IsAntiDiag A.mat ∧ IsDiag B.mat)) →
        (IsDiag X → IsAntiDiag (phiAction A B X)) ∧
        (IsAntiDiag X → IsDiag (phiAction A B X))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩
    simp only [det2] at hA hB
    simp only [phiAction, matMul, matTrans, matE11, matSmul, Mat2.mk.injEq, IsUpperTri]
    constructor
    · rintro ⟨t, ht, e1, e2, e3, e4⟩
      have h1 : a1 * b1 = t := by linear_combination e1
      have h2 : a1 * b3 = 0 := by linear_combination e2
      have h3 : a3 * b1 = 0 := by linear_combination e3
      rw [← h1] at ht
      have ha : a1 ≠ 0 := left_ne_zero_of_mul ht
      have hb : b1 ≠ 0 := right_ne_zero_of_mul ht
      exact ⟨by simpa [hb] using h3, by simpa [ha] using h2⟩
    · rintro ⟨rfl, rfl⟩
      have ha : a1 ≠ 0 := by
        rintro rfl
        simp at hA
      have hb : b1 ≠ 0 := by
        rintro rfl
        simp at hB
      exact ⟨a1 * b1, mul_ne_zero ha hb, by ring, by ring, by ring, by ring⟩
  · rintro ⟨x1, x2, x3, x4⟩ ⟨h3, h4⟩
    simp only [det2] at *
    subst h3 h4; ring
  · rintro ⟨x1, x2, x3, x4⟩ ⟨h3, h4⟩
    simp only [det2] at *
    subst h3 h4; ring
  · intro X; rfl
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩
    simp only [det2] at hA hB
    simp only [phiAction, matMul, matTrans, InWL, IsUpperTri]
    constructor
    · intro H
      obtain ⟨e1, e2⟩ := H ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
      simp only at e1 e2
      linear_combination b4 * e1 - b2 * e2 - a3 * hB
    · rintro rfl ⟨x1, x2, x3, x4⟩ ⟨h3, h4⟩
      simp only at h3 h4 ⊢
      subst h3 h4
      constructor <;> ring
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩
    simp only [det2] at hA hB
    simp only [phiAction, matMul, matTrans, InWR, IsUpperTri]
    constructor
    · intro H
      obtain ⟨e1, e2⟩ := H ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
      simp only at e1 e2
      linear_combination a4 * e1 - a2 * e2 - b3 * hA
    · rintro rfl ⟨x1, x2, x3, x4⟩ ⟨h3, h4⟩
      simp only at h3 h4 ⊢
      subst h3 h4
      constructor <;> ring
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩
    simp only [det2] at hA hB
    simp only [phiAction, matMul, matTrans, matOne, matNeg, matSmul, Mat2.mk.injEq]
    constructor
    · rintro ⟨t, ht, e1, e2, e3, e4⟩
      have f1 : a1 * b1 + a2 * b2 = t := by linear_combination e1
      have f2 : a1 * b3 + a2 * b4 = 0 := by linear_combination e2
      have f3 : a3 * b1 + a4 * b2 = 0 := by linear_combination e3
      have f4 : a3 * b3 + a4 * b4 = t := by linear_combination e4
      have sq : (t - 1) * (t + 1) = 0 := by
        linear_combination (-(a3 * b3 + a4 * b4)) * f1 - t * f4 + (a3 * b1 + a4 * b2) * f2
          + (b1 * b4 - b2 * b3) * hA + hB
      rcases mul_eq_zero.1 sq with s | s
      · have : t = 1 := by linear_combination s
        subst this
        exact Or.inl ⟨f1, f2, f3, f4⟩
      · have : t = -1 := by linear_combination s
        subst this
        exact Or.inr ⟨f1, by rw [f2, neg_zero], by rw [f3, neg_zero], f4⟩
    · rintro (⟨f1, f2, f3, f4⟩ | ⟨f1, f2, f3, f4⟩)
      · refine ⟨1, one_ne_zero, ?_, ?_, ?_, ?_⟩
        · linear_combination f1
        · linear_combination f2
        · linear_combination f3
        · linear_combination f4
      · refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_, ?_, ?_, ?_⟩
        · linear_combination f1
        · linear_combination f2
        · linear_combination f3
        · linear_combination f4
  · rintro ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩ ⟨h2, h3⟩ ⟨k1, k4⟩
    simp only [det2, matAdd] at *
    subst h2 h3 k1 k4
    ring
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩ ⟨x1, x2, x3, x4⟩ H
    simp only [phiAction, matMul, matTrans, IsDiag, IsAntiDiag] at H ⊢
    rcases H with ⟨⟨r1, r2⟩, ⟨r3, r4⟩⟩ | ⟨⟨r1, r2⟩, ⟨r3, r4⟩⟩ <;> subst r1 r2 r3 r4 <;>
      refine ⟨?_, ?_⟩ <;> rintro ⟨u, v⟩ <;> subst u v <;> constructor <;> ring
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩ ⟨x1, x2, x3, x4⟩ H
    simp only [phiAction, matMul, matTrans, IsDiag, IsAntiDiag] at H ⊢
    rcases H with ⟨⟨r1, r2⟩, ⟨r3, r4⟩⟩ | ⟨⟨r1, r2⟩, ⟨r3, r4⟩⟩ <;> subst r1 r2 r3 r4 <;>
      refine ⟨?_, ?_⟩ <;> rintro ⟨u, v⟩ <;> subst u v <;> constructor <;> ring

end OMA.S_mo_513914

theorem OMA.solution : type_of% @OMA.S_mo_513914.main :=
  ⟨OMA.S_mo_513914.partOne, OMA.S_mo_513914.partTwo, OMA.S_mo_513914.partThree,
    OMA.S_mo_513914.partFour⟩
