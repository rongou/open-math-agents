import OMAStatements.S_mo_322787

namespace OMA.P_mo_322787

open OMA.S_mo_322787

/-! ### Section 1: Basic `Mat2` Algebra and `InHeckeGroup` Utilities -/

private theorem mat2_ext {R : Type*} {M N : Mat2 R}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp_all

private theorem ring_assoc_helper {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (a * b + c * d) * e + (a * f + c * g) * h =
      a * (b * e + f * h) + c * (d * e + g * h) := by
  rw [add_mul, add_mul, mul_add, mul_add, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  rw [add_assoc, add_assoc, add_left_cancel_iff, ← add_assoc, add_comm (c * (d * e)), add_assoc]

private theorem mat2_mul_assoc {R : Type*} [CommRing R] (A B C : Mat2 R) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  apply mat2_ext <;> exact ring_assoc_helper _ _ _ _ _ _ _ _

private theorem mat2_one_mul {R : Type*} [CommRing R] (A : Mat2 R) :
    Mat2.mul Mat2.one A = A := by
  apply mat2_ext <;> simp [Mat2.mul, Mat2.one]

private theorem mat2_mul_one {R : Type*} [CommRing R] (A : Mat2 R) :
    Mat2.mul A Mat2.one = A := by
  apply mat2_ext <;> simp [Mat2.mul, Mat2.one]

private theorem mat2_negOne_mul_negOne {R : Type*} [CommRing R] :
    Mat2.mul (Mat2.negOne (R := R)) Mat2.negOne = Mat2.one := by
  apply mat2_ext <;> simp [Mat2.mul, Mat2.negOne, Mat2.one]

private theorem mat2_negOne_comm {R : Type*} [CommRing R] (A : Mat2 R) :
    Mat2.mul A Mat2.negOne = Mat2.mul Mat2.negOne A := by
  apply mat2_ext <;> simp [Mat2.mul, Mat2.negOne]

private theorem mat2_det_one {R : Type*} [CommRing R] : (Mat2.one (R := R)).det = 1 := by
  simp [Mat2.det, Mat2.one]

private theorem mat2_det_matN {R : Type*} [CommRing R] (x : R) : (matN x).det = 1 := by
  simp [Mat2.det, matN]

private theorem mat2_det_matS {R : Type*} [CommRing R] : (matS (R := R)).det = 1 := by
  simp [Mat2.det, matS]

private theorem mat2_det_mul {R : Type*} [CommRing R] (A B : Mat2 R) :
    (Mat2.mul A B).det = A.det * B.det := by
  simp only [Mat2.det, Mat2.mul]
  have h1 : (A.a * B.a + A.b * B.c) * (A.c * B.b + A.d * B.d) =
      A.a * A.c * B.a * B.b + A.a * A.d * B.a * B.d +
      (A.b * A.c * B.b * B.c + A.b * A.d * B.c * B.d) := by
    rw [add_mul, mul_add, mul_add]
    congr 1
    · congr 1 <;> ac_rfl
    · congr 1 <;> ac_rfl
  have h2 : (A.a * B.b + A.b * B.d) * (A.c * B.a + A.d * B.c) =
      A.a * A.c * B.a * B.b + A.a * A.d * B.b * B.c +
      (A.b * A.c * B.a * B.d + A.b * A.d * B.c * B.d) := by
    rw [add_mul, mul_add, mul_add]
    congr 1
    · congr 1 <;> ac_rfl
    · congr 1 <;> ac_rfl
  have h3 : (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c) =
      A.a * A.d * B.a * B.d - A.a * A.d * B.b * B.c -
      (A.b * A.c * B.a * B.d - A.b * A.c * B.b * B.c) := by
    rw [sub_mul, mul_sub, mul_sub]
    congr 1
    · congr 1 <;> ac_rfl
    · congr 1 <;> ac_rfl
  rw [h1, h2, h3]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have hcancel : ∀ x y z w u v : R,
      (x + y + (z + w)) + (-x + -u + (-v + -w)) = y + -u + (-v + z) := by
    intro x y z w u v
    calc (x + y + (z + w)) + (-x + -u + (-v + -w))
        = (x + -x) + (w + -w) + (y + -u + (-v + z)) := by ac_rfl
      _ = 0 + 0 + (y + -u + (-v + z)) := by rw [add_neg_cancel, add_neg_cancel]
      _ = y + -u + (-v + z) := by simp
  exact hcancel _ _ _ _ _ _

private theorem mat2_det_slInv {R : Type*} [CommRing R] (A : Mat2 R) :
    (Mat2.slInv A).det = A.det := by
  simp only [Mat2.det, Mat2.slInv, neg_mul, mul_neg, neg_neg, mul_comm A.d A.a]

private theorem mat2_slInv_mul {R : Type*} [CommRing R] (A B : Mat2 R) :
    Mat2.slInv (Mat2.mul A B) = Mat2.mul (Mat2.slInv B) (Mat2.slInv A) := by
  apply mat2_ext <;> simp only [Mat2.slInv, Mat2.mul, neg_add, neg_mul, mul_neg, neg_neg]
  · rw [add_comm, mul_comm B.d A.d, mul_comm B.b A.c]
  · rw [add_comm, mul_comm B.d A.b, mul_comm B.b A.a]
  · rw [add_comm, mul_comm B.c A.d, mul_comm B.a A.c]
  · rw [add_comm, mul_comm B.c A.b, mul_comm B.a A.a]

private theorem mat2_slInv_one {R : Type*} [CommRing R] :
    Mat2.slInv (Mat2.one (R := R)) = Mat2.one := by
  apply mat2_ext <;> simp [Mat2.slInv, Mat2.one]

private theorem mat2_slInv_negOne {R : Type*} [CommRing R] :
    Mat2.slInv (Mat2.negOne (R := R)) = Mat2.negOne := by
  apply mat2_ext <;> simp [Mat2.slInv, Mat2.negOne]

private theorem mat2_slInv_matN {R : Type*} [CommRing R] (x : R) :
    Mat2.slInv (matN x) = matN (-x) := by
  apply mat2_ext <;> simp [Mat2.slInv, matN]

private theorem mat2_slInv_matS {R : Type*} [CommRing R] :
    Mat2.slInv (matS (R := R)) = Mat2.mul Mat2.negOne matS := by
  apply mat2_ext <;> simp [Mat2.slInv, matS, Mat2.mul, Mat2.negOne]

private theorem matN_zero {R : Type*} [CommRing R] : matN (0 : R) = Mat2.one := by
  apply mat2_ext <;> simp [matN, Mat2.one]

private theorem matN_mul {R : Type*} [CommRing R] (x y : R) :
    Mat2.mul (matN x) (matN y) = matN (x + y) := by
  apply mat2_ext <;> simp [Mat2.mul, matN, add_comm]

private theorem matS_mul_matS {R : Type*} [CommRing R] :
    Mat2.mul (matS (R := R)) matS = Mat2.negOne := by
  apply mat2_ext <;> simp [Mat2.mul, matS, Mat2.negOne]

private theorem inHeckeGroup_det {R : Type*} [CommRing R] (lam : R) {M : Mat2 R}
    (h : InHeckeGroup lam M) : M.det = 1 := by
  induction h with
  | one => exact mat2_det_one
  | gen_N => exact mat2_det_matN lam
  | gen_S => exact mat2_det_matS
  | mul _ _ ihA ihB => rw [mat2_det_mul, ihA, ihB, mul_one]
  | inv _ ih => rw [mat2_det_slInv, ih]

private theorem inHeckeGroup_matN_nat {R : Type*} [CommRing R] (lam : R) :
    ∀ n : ℕ, InHeckeGroup lam (matN ((n : R) * lam))
  | 0 => by simpa [matN_zero] using InHeckeGroup.one
  | n + 1 => by
      have h := InHeckeGroup.mul (inHeckeGroup_matN_nat lam n) InHeckeGroup.gen_N
      rw [matN_mul] at h
      have hcast : (n : R) * lam + lam = (((n + 1 : ℕ) : R) * lam) := by
        rw [Nat.cast_succ, add_mul, one_mul]
      rwa [hcast] at h

/-! ### Section 2: Unified Reduced-Word Normal Form for $G_\lambda$ over Any Field -/

private inductive RWord
  | empty
  | consN (k : ℤ) (rest : RWord)
  | consS (rest : RWord)

private def RWord.eval {F : Type*} [Field F] (lam : F) : RWord → Mat2 F
  | .empty => Mat2.one
  | .consN k r => Mat2.mul (matN ((k : F) * lam)) (r.eval lam)
  | .consS r => Mat2.mul matS (r.eval lam)

private def RWord.Reduced (F : Type*) [Field F] : RWord → Prop
  | .empty => True
  | .consN k .empty => (k : F) ≠ 0
  | .consN k (.consS r) => (k : F) ≠ 0 ∧ Reduced F (.consS r)
  | .consN _ (.consN _ _) => False
  | .consS .empty => True
  | .consS (.consN k r) => Reduced F (.consN k r)
  | .consS (.consS _) => False

private def applySign {F : Type*} [Field F] (s : Bool) (M : Mat2 F) : Mat2 F :=
  if s then Mat2.mul Mat2.negOne M else M

private theorem applySign_mul_negOne {F : Type*} [Field F] (s : Bool) (M : Mat2 F) :
    Mat2.mul Mat2.negOne (applySign s M) = applySign (!s) M := by
  cases s <;> simp [applySign, ← mat2_mul_assoc, mat2_negOne_mul_negOne, mat2_one_mul]

private theorem applySign_mul_right {F : Type*} [Field F] (s : Bool) (A B : Mat2 F) :
    Mat2.mul (applySign s A) B = applySign s (Mat2.mul A B) := by
  cases s <;> simp [applySign, mat2_mul_assoc]

private theorem applySign_mul_left {F : Type*} [Field F] (s : Bool) (A B : Mat2 F) :
    Mat2.mul A (applySign s B) = applySign s (Mat2.mul A B) := by
  cases s with
  | false => simp [applySign]
  | true =>
      simp only [applySign, ↓reduceIte]
      rw [← mat2_mul_assoc, mat2_negOne_comm, mat2_mul_assoc]

private theorem applySign_slInv {F : Type*} [Field F] (s : Bool) (M : Mat2 F) :
    Mat2.slInv (applySign s M) = applySign s (Mat2.slInv M) := by
  cases s with
  | false => simp [applySign]
  | true =>
      simp only [applySign, ↓reduceIte]
      rw [mat2_slInv_mul, mat2_slInv_negOne, mat2_negOne_comm]

private theorem applySign_compose {F : Type*} [Field F] (s1 s2 : Bool) (M : Mat2 F) :
    applySign s1 (applySign s2 M) = applySign (xor s1 s2) M := by
  cases s1 <;> cases s2 <;>
    simp [applySign, ← mat2_mul_assoc, mat2_negOne_mul_negOne, mat2_one_mul]

private theorem leftMulN_exists {F : Type*} [Field F] (lam : F) (k : ℤ)
    (s : Bool) (w : RWord) (hw : RWord.Reduced F w) :
    ∃ s' w', RWord.Reduced F w' ∧
      Mat2.mul (matN ((k : F) * lam)) (applySign s (w.eval lam)) = applySign s' (w'.eval lam) := by
  by_cases hk : (k : F) = 0
  · refine ⟨s, w, hw, ?_⟩
    rw [hk, zero_mul, matN_zero, mat2_one_mul]
  · cases w with
    | empty =>
        refine ⟨s, .consN k .empty, hk, ?_⟩
        rw [applySign_mul_left]; rfl
    | consS r =>
        refine ⟨s, .consN k (.consS r), ⟨hk, hw⟩, ?_⟩
        rw [applySign_mul_left]; rfl
    | consN k' r =>
        have hred_r : RWord.Reduced F r := by
          cases r with
          | empty => trivial
          | consS r' => exact hw.2
          | consN _ _ => exact False.elim hw
        by_cases hsum : ((k + k' : ℤ) : F) = 0
        · refine ⟨s, r, hred_r, ?_⟩
          rw [applySign_mul_left]
          congr 1
          simp only [RWord.eval, ← mat2_mul_assoc, matN_mul]
          have h0 : (k : F) * lam + (k' : F) * lam = 0 := by
            rw [← add_mul, ← Int.cast_add, hsum, zero_mul]
          rw [h0, matN_zero, mat2_one_mul]
        · have hred_new : RWord.Reduced F (.consN (k + k') r) := by
            cases r with
            | empty => exact hsum
            | consS r' => exact ⟨hsum, hw.2⟩
            | consN _ _ => exact False.elim hw
          refine ⟨s, .consN (k + k') r, hred_new, ?_⟩
          rw [applySign_mul_left]
          congr 1
          simp only [RWord.eval, ← mat2_mul_assoc, matN_mul]
          rw [← add_mul, ← Int.cast_add]

private theorem leftMulS_exists {F : Type*} [Field F] (lam : F)
    (s : Bool) (w : RWord) (hw : RWord.Reduced F w) :
    ∃ s' w', RWord.Reduced F w' ∧
      Mat2.mul matS (applySign s (w.eval lam)) = applySign s' (w'.eval lam) := by
  cases w with
  | empty =>
      refine ⟨s, .consS .empty, trivial, ?_⟩
      rw [applySign_mul_left]; rfl
  | consN k r =>
      refine ⟨s, .consS (.consN k r), hw, ?_⟩
      rw [applySign_mul_left]; rfl
  | consS r =>
      have hred_r : RWord.Reduced F r := by
        cases r with
        | empty => trivial
        | consN _ _ => exact hw
        | consS _ => exact False.elim hw
      refine ⟨!s, r, hred_r, ?_⟩
      rw [applySign_mul_left]
      simp only [RWord.eval, ← mat2_mul_assoc, matS_mul_matS]
      rw [← applySign_mul_left, applySign_mul_negOne]

private theorem mul_word_exists {F : Type*} [Field F] (lam : F) (w1 : RWord) :
    ∀ (s2 : Bool) (w2 : RWord), RWord.Reduced F w2 →
      ∃ s' w', RWord.Reduced F w' ∧
        Mat2.mul (w1.eval lam) (applySign s2 (w2.eval lam)) = applySign s' (w'.eval lam) := by
  induction w1 with
  | empty =>
      intro s2 w2 hw2
      refine ⟨s2, w2, hw2, ?_⟩
      simp [RWord.eval, mat2_one_mul]
  | consN k r ih =>
      intro s2 w2 hw2
      obtain ⟨s1, w1', hw1', h1⟩ := ih s2 w2 hw2
      obtain ⟨s', w', hw', h2⟩ := leftMulN_exists lam k s1 w1' hw1'
      refine ⟨s', w', hw', ?_⟩
      simp only [RWord.eval, mat2_mul_assoc, h1, h2]
  | consS r ih =>
      intro s2 w2 hw2
      obtain ⟨s1, w1', hw1', h1⟩ := ih s2 w2 hw2
      obtain ⟨s', w', hw', h2⟩ := leftMulS_exists lam s1 w1' hw1'
      refine ⟨s', w', hw', ?_⟩
      simp only [RWord.eval, mat2_mul_assoc, h1, h2]

private theorem slInv_word_exists {F : Type*} [Field F] (lam : F) (w : RWord) :
    ∃ s' w', RWord.Reduced F w' ∧
      Mat2.slInv (w.eval lam) = applySign s' (w'.eval lam) := by
  induction w with
  | empty =>
      refine ⟨false, .empty, trivial, ?_⟩
      simp [RWord.eval, mat2_slInv_one, applySign]
  | consN k r ih =>
      obtain ⟨s1, w1, _, h1⟩ := ih
      obtain ⟨s2, w2, hw2, h2⟩ := leftMulN_exists lam (-k) false .empty trivial
      obtain ⟨s3, w3, hw3, h3⟩ := mul_word_exists lam w1 s2 w2 hw2
      refine ⟨xor s1 s3, w3, hw3, ?_⟩
      simp only [RWord.eval, mat2_slInv_mul, h1, mat2_slInv_matN]
      have hcast : -((k : F) * lam) = ((-k : ℤ) : F) * lam := by
        rw [Int.cast_neg, neg_mul]
      rw [hcast]
      have h2' : matN (((-k : ℤ) : F) * lam) = applySign s2 (w2.eval lam) := by
        simpa [RWord.eval, applySign, mat2_mul_one] using h2
      rw [h2', applySign_mul_right, h3, applySign_compose]
  | consS r ih =>
      obtain ⟨s1, w1, _, h1⟩ := ih
      obtain ⟨s3, w3, hw3, h3⟩ := mul_word_exists lam w1 true (.consS .empty) trivial
      refine ⟨xor s1 s3, w3, hw3, ?_⟩
      simp only [RWord.eval, mat2_slInv_mul, h1, mat2_slInv_matS]
      have hS : Mat2.mul (Mat2.negOne (R := F)) matS =
          applySign true ((RWord.consS .empty).eval lam) := by
        simp [applySign, RWord.eval, mat2_mul_one]
      rw [hS, applySign_mul_right, h3, applySign_compose]

private theorem inHeckeGroup_normalForm {F : Type*} [Field F] (lam : F) {M : Mat2 F}
    (h : InHeckeGroup lam M) :
    ∃ s w, RWord.Reduced F w ∧ M = applySign s (w.eval lam) := by
  induction h with
  | one =>
      exact ⟨false, .empty, trivial, by simp [applySign, RWord.eval]⟩
  | gen_N =>
      obtain ⟨s, w, hw, heq⟩ := leftMulN_exists lam 1 false .empty trivial
      refine ⟨s, w, hw, ?_⟩
      simpa [applySign, RWord.eval, mat2_mul_one] using heq
  | gen_S =>
      exact ⟨false, .consS .empty, trivial, by simp [applySign, RWord.eval, mat2_mul_one]⟩
  | mul _ _ ihA ihB =>
      obtain ⟨sA, wA, _, hA⟩ := ihA
      obtain ⟨sB, wB, hwB, hB⟩ := ihB
      obtain ⟨s', w', hw', hmul⟩ := mul_word_exists lam wA sB wB hwB
      refine ⟨xor sA s', w', hw', ?_⟩
      rw [hA, hB, applySign_mul_right, hmul, applySign_compose]
  | inv _ ihA =>
      obtain ⟨sA, wA, _, hA⟩ := ihA
      obtain ⟨s', w', hw', hinv⟩ := slInv_word_exists lam wA
      refine ⟨xor sA s', w', hw', ?_⟩
      rw [hA, applySign_slInv, hinv, applySign_compose]

/-! ### Section 3: Part 1A — Ordered-Field Ping-Pong and Uniform Discreteness ($\lambda \ge 2$) -/

private def matAct {R : Type*} [Ring R] (M : Mat2 R) (v : R × R) : R × R :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

private theorem matAct_mul {R : Type*} [CommRing R] (A B : Mat2 R) (v : R × R) :
    matAct (Mat2.mul A B) v = matAct A (matAct B v) := by
  rcases v with ⟨x, y⟩
  simp only [matAct, Mat2.mul, Prod.mk.injEq]
  exact ⟨ring_assoc_helper _ _ _ _ _ _ _ _, ring_assoc_helper _ _ _ _ _ _ _ _⟩

private def wordSeed {R : Type*} [Ring R] : RWord → R × R
  | .consN _ .empty => (0, 1)
  | .consN _ (.consS .empty) => (1, 0)
  | .consN _ (.consS (.consN k r)) => wordSeed (.consN k r)
  | .consS (.consN k r) => wordSeed (.consN k r)
  | _ => (1, 0)

private theorem wordSeed_eq_basis {R : Type*} [Ring R] (w : RWord) :
    wordSeed (R := R) w = (1, 0) ∨ wordSeed (R := R) w = (0, 1) := by
  match w with
  | .consN _ .empty => exact Or.inr rfl
  | .consN _ (.consS .empty) => exact Or.inl rfl
  | .consN _ (.consS (.consN k r)) => exact wordSeed_eq_basis (.consN k r)
  | .consN _ (.consS (.consS _)) => exact Or.inl rfl
  | .consS (.consN k r) => exact wordSeed_eq_basis (.consN k r)
  | .empty => exact Or.inl rfl
  | .consN _ (.consN _ _) => exact Or.inl rfl
  | .consS .empty => exact Or.inl rfl
  | .consS (.consS _) => exact Or.inl rfl

private theorem one_le_two {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    (1 : K) ≤ 2 := by
  rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm]
  exact le_add_of_nonneg_right zero_le_one

private theorem one_lt_two {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    (1 : K) < 2 := by
  rw [show (2 : K) = 1 + 1 from one_add_one_eq_two.symm]
  exact lt_add_of_pos_right 1 zero_lt_one

private theorem zero_lt_two {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    (0 : K) < 2 := lt_of_lt_of_le zero_lt_one one_le_two

private theorem zero_lt_four {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    (0 : K) < 4 := by
  have h4 : (4 : K) = 2 + 2 := by
    rw [show (4 : K) = ((4 : ℕ) : K) from by simp,
        show (2 : K) = ((2 : ℕ) : K) from by simp, ← Nat.cast_add]
  rw [h4]
  exact add_pos zero_lt_two zero_lt_two

private theorem int_abs_ge_one {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (k : ℤ) (hk : (k : K) ≠ 0) : (1 : K) ≤ |(k : K)| := by
  have hk0 : k ≠ 0 := by intro h; exact hk (by simp [h])
  rcases Int.lt_or_gt_of_ne hk0 with hneg | hpos
  · have hle : k ≤ -1 := by omega
    have hK : (k : K) ≤ (-1 : K) := by
      have h1 : (k : K) ≤ ((-1 : ℤ) : K) := Int.cast_le.mpr hle
      simpa using h1
    have hnegK : (k : K) < 0 := lt_of_le_of_lt hK (neg_lt_zero.mpr zero_lt_one)
    rw [abs_of_neg hnegK]
    exact le_neg_of_le_neg (by simpa using hK)
  · have hge : 1 ≤ k := by omega
    have hK : (1 : K) ≤ (k : K) := by
      have h1 : ((1 : ℤ) : K) ≤ (k : K) := Int.cast_le.mpr hge
      simpa using h1
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hK)]
    exact hK

private theorem abs_k_mul_lam_ge_two {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {lam : K} (hlam : 2 ≤ lam) {k : ℤ} (hk : (k : K) ≠ 0) :
    2 ≤ |(k : K) * lam| := by
  have hk1 : (1 : K) ≤ |(k : K)| := int_abs_ge_one k hk
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_two hlam
  rw [abs_mul, abs_of_pos hlam_pos]
  calc (2 : K) = 1 * 2 := (one_mul 2).symm
    _ ≤ |(k : K)| * lam := mul_le_mul hk1 hlam (le_of_lt zero_lt_two) (abs_nonneg _)

private theorem pingPong_N_step {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {lam x y : K} (hlam : 2 ≤ lam) {k : ℤ} (hk : (k : K) ≠ 0)
    (hxy : |x| < |y|) (hy : 2 ≤ |y|) :
    |(matAct (matN ((k : K) * lam)) (x, y)).2| < |(matAct (matN ((k : K) * lam)) (x, y)).1| ∧
    2 ≤ |(matAct (matN ((k : K) * lam)) (x, y)).1| := by
  have hklam : 2 ≤ |(k : K) * lam| := abs_k_mul_lam_ge_two hlam hk
  have hprod : 2 * |y| ≤ |(k : K) * lam * y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hklam (abs_nonneg y)
  have htri : |(k : K) * lam * y| - |x| ≤ |x + (k : K) * lam * y| := by
    have h1 := abs_add_le (x + (k : K) * lam * y) (-x)
    simp only [add_neg_cancel_comm, abs_neg] at h1
    exact sub_le_iff_le_add.mpr h1
  have hgt : |y| < |x + (k : K) * lam * y| := by
    have hlt1 : |y| < 2 * |y| - |x| := by
      rw [lt_sub_iff_add_lt, two_mul]
      exact add_lt_add_right hxy |y|
    exact lt_of_lt_of_le hlt1 (le_trans (sub_le_sub_right hprod |x|) htri)
  simp only [matAct, matN, one_mul, zero_mul, zero_add]
  exact ⟨hgt, le_of_lt (lt_of_le_of_lt hy hgt)⟩

private theorem pingPong_S_step {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {x y : K} (hxy : |y| < |x|) (hx : 2 ≤ |x|) :
    |(matAct (matS (R := K)) (x, y)).1| < |(matAct (matS (R := K)) (x, y)).2| ∧
    2 ≤ |(matAct (matS (R := K)) (x, y)).2| := by
  simp only [matAct, matS, zero_mul, one_mul, zero_add, neg_mul, add_zero, abs_neg]
  exact ⟨hxy, hx⟩

private theorem pingPong_ord_word {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {lam : K} (hlam : 2 ≤ lam) :
    ∀ w : RWord, RWord.Reduced K w →
      (∀ k r, w = .consN k r →
        |(matAct (w.eval lam) (wordSeed w)).2| < |(matAct (w.eval lam) (wordSeed w)).1| ∧
        2 ≤ |(matAct (w.eval lam) (wordSeed w)).1|) ∧
      (∀ k r, w = .consS (.consN k r) →
        |(matAct (w.eval lam) (wordSeed w)).1| < |(matAct (w.eval lam) (wordSeed w)).2| ∧
        2 ≤ |(matAct (w.eval lam) (wordSeed w)).2|) := by
  intro w
  induction w with
  | empty =>
      intro _
      constructor <;> (intro _ _ h; cases h)
  | consN k r ih =>
      intro hw
      constructor
      · intro k' r' heq
        cases heq
        cases r with
        | empty =>
            have hklam := abs_k_mul_lam_ge_two hlam hw
            simp only [RWord.eval, wordSeed, mat2_mul_one, matAct, matN, mul_zero, mul_one,
              zero_add, abs_one]
            exact ⟨lt_of_lt_of_le one_lt_two hklam, hklam⟩
        | consN _ _ => exact False.elim hw
        | consS r2 =>
            cases r2 with
            | empty =>
                have hklam := abs_k_mul_lam_ge_two hlam hw.1
                have h1 : matAct ((RWord.consN k (.consS .empty)).eval lam)
                    (wordSeed (.consN k (.consS .empty))) = (-((k : K) * lam), -1) := by
                  simp [RWord.eval, wordSeed, matAct, matN, matS, Mat2.mul, Mat2.one]
                rw [h1]
                simp only [abs_neg, abs_one]
                exact ⟨lt_of_lt_of_le one_lt_two hklam, hklam⟩
            | consS _ => exact False.elim hw.2
            | consN k2 r3 =>
                have hsub := (ih hw.2).2 k2 r3 rfl
                have hseed : wordSeed (R := K) (.consN k (.consS (.consN k2 r3))) =
                    wordSeed (R := K) (.consS (.consN k2 r3)) := rfl
                rw [hseed]
                have heval : matAct ((RWord.consN k (.consS (.consN k2 r3))).eval lam)
                    (wordSeed (.consS (.consN k2 r3))) =
                    matAct (matN ((k : K) * lam))
                      (matAct ((RWord.consS (.consN k2 r3)).eval lam)
                        (wordSeed (.consS (.consN k2 r3)))) := by
                  simp only [RWord.eval, matAct_mul]
                rw [heval]
                exact pingPong_N_step hlam hw.1 hsub.1 hsub.2
      · intro _ _ h; cases h
  | consS r ih =>
      intro hw
      constructor
      · intro _ _ h; cases h
      · intro k' r' heq
        cases heq
        have hsub := (ih hw).1 k' r' rfl
        have hseed : wordSeed (R := K) (.consS (.consN k' r')) =
            wordSeed (R := K) (.consN k' r') := rfl
        rw [hseed]
        have heval : matAct ((RWord.consS (.consN k' r')).eval lam)
            (wordSeed (.consN k' r')) =
            matAct matS (matAct ((RWord.consN k' r').eval lam) (wordSeed (.consN k' r'))) := by
          simp only [RWord.eval, matAct_mul]
        rw [heval]
        exact pingPong_S_step hsub.1 hsub.2

private def altToRWord : List ℤ → RWord
  | [] => .empty
  | k :: ks => .consS (.consN k (altToRWord ks))

private theorem altToRWord_eval {F : Type*} [Field F] (lam : F) :
    ∀ ks : List ℤ, (altToRWord ks).eval lam = evalAltWord lam ks
  | [] => rfl
  | k :: ks => by
      simp only [altToRWord, RWord.eval, evalAltWord, ← altToRWord_eval lam ks, mat2_mul_assoc]

private theorem int_cast_ne_zero_of_ne_zero {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {k : ℤ} (hk : k ≠ 0) : (k : K) ≠ 0 := by
  intro h0
  rcases Int.lt_or_gt_of_ne hk with hneg | hpos
  · have hle : k ≤ -1 := by omega
    have hK : (k : K) ≤ ((-1 : ℤ) : K) := Int.cast_le.mpr hle
    simp only [h0, Int.cast_neg, Int.cast_one] at hK
    exact not_lt.mpr hK (neg_lt_zero.mpr zero_lt_one)
  · have hge : 1 ≤ k := by omega
    have hK : ((1 : ℤ) : K) ≤ (k : K) := Int.cast_le.mpr hge
    simp only [h0, Int.cast_one] at hK
    exact not_lt.mpr hK zero_lt_one

private theorem altToRWord_reduced {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    ∀ ks : List ℤ, (∀ k ∈ ks, k ≠ 0) → RWord.Reduced K (altToRWord ks)
  | [], _ => trivial
  | [k], h => int_cast_ne_zero_of_ne_zero (h k List.mem_cons_self)
  | k1 :: k2 :: ks, h =>
      ⟨int_cast_ne_zero_of_ne_zero (h k1 List.mem_cons_self),
       altToRWord_reduced (k2 :: ks) (fun k hk => h k (List.mem_cons_of_mem k1 hk))⟩

private theorem altToRWord_seed {R : Type*} [Ring R] :
    ∀ (k : ℤ) (ks : List ℤ), wordSeed (R := R) (altToRWord (k :: ks)) = (0, 1)
  | _, [] => rfl
  | _, k2 :: ks => altToRWord_seed k2 ks

private theorem part1A_altWord_nontrivial {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {lam : K} (hlam : 2 ≤ lam) (ks : List ℤ) (hne : ks ≠ []) (hnz : ∀ k ∈ ks, k ≠ 0) :
    evalAltWord lam ks ≠ Mat2.one ∧ evalAltWord lam ks ≠ Mat2.negOne := by
  cases ks with
  | nil => exact False.elim (hne rfl)
  | cons k ks' =>
      have hred : RWord.Reduced K (altToRWord (k :: ks')) := altToRWord_reduced (k :: ks') hnz
      have hpp := (pingPong_ord_word hlam (altToRWord (k :: ks')) hred).2 k (altToRWord ks') rfl
      rw [altToRWord_eval, altToRWord_seed] at hpp
      have hact : matAct (evalAltWord lam (k :: ks')) (0, 1) =
          ((evalAltWord lam (k :: ks')).b, (evalAltWord lam (k :: ks')).d) := by
        simp [matAct]
      rw [hact] at hpp
      have hd2 : 2 ≤ |(evalAltWord lam (k :: ks')).d| := hpp.2
      constructor
      · intro h1
        rw [h1] at hd2
        simp only [Mat2.one, abs_one] at hd2
        exact not_lt.mpr hd2 one_lt_two
      · intro h2
        rw [h2] at hd2
        simp only [Mat2.negOne, abs_neg, abs_one] at hd2
        exact not_lt.mpr hd2 one_lt_two

private theorem abs_sub_one_ge_one_of_two_le_abs {K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K] {x : K} (hx : 2 ≤ |x|) : 1 ≤ |x - 1| := by
  have h1 := abs_add_le (x - 1) 1
  simp only [sub_add_cancel, abs_one] at h1
  have h2 : (1 : K) + 1 ≤ |x - 1| + 1 := by
    rw [one_add_one_eq_two]
    exact le_trans hx h1
  exact le_of_add_le_add_right h2

private theorem matDistI_ge_of_applySign {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (s : Bool) (M : Mat2 K)
    (h : 2 ≤ |M.a| ∨ 2 ≤ |M.b| ∨ 2 ≤ |M.c| ∨ 2 ≤ |M.d|) :
    1 ≤ matDistI (applySign s M) := by
  have ha : |(applySign s M).a| = |M.a| := by cases s <;> simp [applySign, Mat2.mul, Mat2.negOne]
  have hb : |(applySign s M).b| = |M.b| := by cases s <;> simp [applySign, Mat2.mul, Mat2.negOne]
  have hc : |(applySign s M).c| = |M.c| := by cases s <;> simp [applySign, Mat2.mul, Mat2.negOne]
  have hd : |(applySign s M).d| = |M.d| := by cases s <;> simp [applySign, Mat2.mul, Mat2.negOne]
  unfold matDistI
  rcases h with h | h | h | h
  · rw [← ha] at h
    exact le_trans (abs_sub_one_ge_one_of_two_le_abs h)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · rw [← hb] at h
    exact le_trans (le_trans one_le_two h) (le_trans (le_max_right _ _) (le_max_left _ _))
  · rw [← hc] at h
    exact le_trans (le_trans one_le_two h) (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [← hd] at h
    exact le_trans (abs_sub_one_ge_one_of_two_le_abs h)
      (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem part1A_discrete {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {lam : K} (hlam : 2 ≤ lam) {M : Mat2 K} (hM : InHeckeGroup lam M) (hne : M ≠ Mat2.one) :
    1 ≤ matDistI M := by
  obtain ⟨s, w, hw, rfl⟩ := inHeckeGroup_normalForm lam hM
  cases w with
  | empty =>
      cases s with
      | false =>
          exfalso; exact hne (by simp [applySign, RWord.eval])
      | true =>
          have h1 : applySign true ((RWord.empty).eval lam) = Mat2.negOne := by
            simp [applySign, RWord.eval, mat2_mul_one]
          rw [h1]
          unfold matDistI
          have ha : |(-1 : K) - 1| = 2 := by
            rw [sub_eq_add_neg, ← neg_add, one_add_one_eq_two, abs_neg, abs_of_pos zero_lt_two]
          exact le_trans (by rw [Mat2.negOne, ha]; exact one_le_two)
            (le_trans (le_max_left _ _) (le_max_left _ _))
  | consN k r =>
      have hpp := (pingPong_ord_word hlam (.consN k r) hw).1 k r rfl
      apply matDistI_ge_of_applySign
      rcases wordSeed_eq_basis (R := K) (.consN k r) with hs | hs
      · rw [hs] at hpp
        have hact : matAct ((RWord.consN k r).eval lam) (1, 0) =
            (((RWord.consN k r).eval lam).a, ((RWord.consN k r).eval lam).c) := by simp [matAct]
        rw [hact] at hpp
        exact Or.inl hpp.2
      · rw [hs] at hpp
        have hact : matAct ((RWord.consN k r).eval lam) (0, 1) =
            (((RWord.consN k r).eval lam).b, ((RWord.consN k r).eval lam).d) := by simp [matAct]
        rw [hact] at hpp
        exact Or.inr (Or.inl hpp.2)
  | consS r =>
      cases r with
      | empty =>
          have hb : |(applySign s ((RWord.consS .empty).eval lam)).b| = 1 := by
            cases s <;> simp [applySign, RWord.eval, matS, Mat2.mul, Mat2.negOne, Mat2.one]
          unfold matDistI
          exact le_trans (by rw [hb]) (le_trans (le_max_right _ _) (le_max_left _ _))
      | consS _ => exact False.elim hw
      | consN k r' =>
          have hpp := (pingPong_ord_word hlam (.consS (.consN k r')) hw).2 k r' rfl
          apply matDistI_ge_of_applySign
          rcases wordSeed_eq_basis (R := K) (.consS (.consN k r')) with hs | hs
          · rw [hs] at hpp
            have hact : matAct ((RWord.consS (.consN k r')).eval lam) (1, 0) =
                (((RWord.consS (.consN k r')).eval lam).a,
                 ((RWord.consS (.consN k r')).eval lam).c) := by simp [matAct]
            rw [hact] at hpp
            exact Or.inr (Or.inr (Or.inl hpp.2))
          · rw [hs] at hpp
            have hact : matAct ((RWord.consS (.consN k r')).eval lam) (0, 1) =
                (((RWord.consS (.consN k r')).eval lam).b,
                 ((RWord.consS (.consN k r')).eval lam).d) := by simp [matAct]
            rw [hact] at hpp
            exact Or.inr (Or.inr (Or.inr hpp.2))

/-! ### Section 4: Part 1B — Elliptic Torsion Relations ($n = 3, 4, 5$) -/

private theorem matR_eq {K : Type*} [Field K] (lam : K) :
    matR lam = ⟨lam, -1, 1, 0⟩ := by
  apply mat2_ext <;> simp [matR, matN, matS, Mat2.slInv, Mat2.mul]

private theorem matR_pow2 {K : Type*} [Field K] (lam : K) :
    (matR lam).pow 2 = ⟨lam ^ 2 - 1, -lam, lam, -1⟩ := by
  have h1 : (matR lam).pow 1 = ⟨lam, -1, 1, 0⟩ := by
    simp [Mat2.pow, mat2_one_mul, matR_eq]
  change Mat2.mul ((matR lam).pow 1) (matR lam) = _
  rw [h1, matR_eq]
  apply mat2_ext <;> simp [Mat2.mul, sq, sub_eq_add_neg]

private theorem part1B_elliptic {K : Type*} [Field K] (lam : K) :
    (lam = 1 → (matR lam).pow 3 = Mat2.negOne) ∧
    (lam ^ 2 = 2 → (matR lam).pow 4 = Mat2.negOne) ∧
    (lam ^ 2 = lam + 1 → (matR lam).pow 5 = Mat2.negOne) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst h
    change Mat2.mul ((matR (1 : K)).pow 2) (matR 1) = Mat2.negOne
    rw [matR_pow2, matR_eq]
    apply mat2_ext <;> simp [Mat2.mul, Mat2.negOne]
  · intro h
    have h2 : (matR lam).pow 2 = ⟨1, -lam, lam, -1⟩ := by
      rw [matR_pow2, h]
      apply mat2_ext <;> simp [show (2 : K) - 1 = 1 from by
        rw [← one_add_one_eq_two, add_sub_cancel_right]]
    have h4 : (matR lam).pow 4 = Mat2.mul ((matR lam).pow 2) ((matR lam).pow 2) := by
      simp only [Mat2.pow, mat2_mul_assoc, mat2_one_mul]
    rw [h4, h2]
    apply mat2_ext <;> simp only [Mat2.mul, Mat2.negOne, one_mul, mul_one, neg_mul, mul_neg, neg_neg]
    · rw [← sq, h, ← one_add_one_eq_two, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    · rw [neg_add_cancel]
    · rw [add_neg_cancel]
    · rw [← sq, h, ← one_add_one_eq_two, neg_add, add_assoc, neg_add_cancel, add_zero]
  · intro h
    have h2 : (matR lam).pow 2 = ⟨lam, -lam, lam, -1⟩ := by
      rw [matR_pow2, h]
      apply mat2_ext <;> simp
    have h3 : (matR lam).pow 3 = ⟨1, -lam, lam, -lam⟩ := by
      change Mat2.mul ((matR lam).pow 2) (matR lam) = _
      rw [h2, matR_eq]
      apply mat2_ext <;> simp only [Mat2.mul, mul_neg, mul_one, mul_zero, add_zero]
      · rw [← sq, h, add_comm lam 1, add_assoc, add_neg_cancel, add_zero]
      · rw [← sq, h, add_assoc, add_neg_cancel, add_zero]
    have h5 : (matR lam).pow 5 = Mat2.mul ((matR lam).pow 3) ((matR lam).pow 2) := by
      simp only [Mat2.pow, mat2_mul_assoc, mat2_one_mul]
    rw [h5, h3, h2]
    apply mat2_ext <;> simp only [Mat2.mul, Mat2.negOne, one_mul, mul_one, neg_mul, mul_neg, neg_neg]
    · rw [← sq, h, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    · rw [neg_add_cancel]
    · rw [add_neg_cancel]
    · rw [← sq, h, neg_add, add_comm (-lam) (-1), add_assoc, neg_add_cancel, add_zero]

/-! ### Section 5: Part 1C — Non-Discreteness for $0 < \lambda < 1$ via Commutator Descent -/

private def seqX {K : Type*} [Field K] (lam : K) : ℕ → Mat2 K
  | 0 => Mat2.mul (Mat2.mul matS (matN lam)) (Mat2.slInv matS)
  | k + 1 => Mat2.mul (Mat2.mul (seqX lam k) (matN lam)) (Mat2.slInv (seqX lam k))

private theorem seqX_mem {K : Type*} [Field K] (lam : K) :
    ∀ k : ℕ, InHeckeGroup lam (seqX lam k)
  | 0 => InHeckeGroup.mul (InHeckeGroup.mul InHeckeGroup.gen_S InHeckeGroup.gen_N)
      (InHeckeGroup.inv InHeckeGroup.gen_S)
  | k + 1 => InHeckeGroup.mul (InHeckeGroup.mul (seqX_mem lam k) InHeckeGroup.gen_N)
      (InHeckeGroup.inv (seqX_mem lam k))

private theorem conj_matN_entries {K : Type*} [Field K] (lam : K) (X : Mat2 K) (hdet : X.det = 1) :
    Mat2.mul (Mat2.mul X (matN lam)) (Mat2.slInv X) =
      ⟨1 - lam * X.a * X.c, lam * X.a ^ 2, -lam * X.c ^ 2, 1 + lam * X.a * X.c⟩ := by
  have hd : X.a * X.d + -(X.b * X.c) = 1 := by rw [← sub_eq_add_neg]; exact hdet
  apply mat2_ext <;> simp only [Mat2.mul, matN, Mat2.slInv, mul_one, mul_zero, add_zero,
    mul_neg, neg_mul]
  · rw [add_mul, neg_add, sub_eq_add_neg]
    calc X.a * X.d + (-(X.a * lam * X.c) + -(X.b * X.c))
        = (X.a * X.d + -(X.b * X.c)) + -(lam * X.a * X.c) := by
          have hc : X.a * lam * X.c = lam * X.a * X.c := by ac_rfl
          rw [hc]; ac_rfl
      _ = 1 + -(lam * X.a * X.c) := by rw [hd]
  · rw [add_mul, sq]
    calc -(X.a * X.b) + (X.a * lam * X.a + X.b * X.a)
        = (-(X.a * X.b) + X.a * X.b) + lam * (X.a * X.a) := by
          have hc1 : X.b * X.a = X.a * X.b := mul_comm _ _
          have hc2 : X.a * lam * X.a = lam * (X.a * X.a) := by ac_rfl
          rw [hc1, hc2]; ac_rfl
      _ = lam * (X.a * X.a) := by rw [neg_add_cancel, zero_add]
  · rw [add_mul, neg_add, sq]
    calc X.c * X.d + (-(X.c * lam * X.c) + -(X.d * X.c))
        = (X.c * X.d + -(X.c * X.d)) + -(lam * (X.c * X.c)) := by
          have hc1 : X.d * X.c = X.c * X.d := mul_comm _ _
          have hc2 : X.c * lam * X.c = lam * (X.c * X.c) := by ac_rfl
          rw [hc1, hc2]; ac_rfl
      _ = -(lam * (X.c * X.c)) := by rw [add_neg_cancel, zero_add]
  · rw [add_mul]
    calc -(X.c * X.b) + (X.c * lam * X.a + X.d * X.a)
        = (X.a * X.d + -(X.b * X.c)) + lam * X.a * X.c := by
          have hc1 : X.c * X.b = X.b * X.c := mul_comm _ _
          have hc2 : X.d * X.a = X.a * X.d := mul_comm _ _
          have hc3 : X.c * lam * X.a = lam * X.a * X.c := by ac_rfl
          rw [hc1, hc2, hc3]; ac_rfl
      _ = 1 + lam * X.a * X.c := by rw [hd]

private theorem seqX_zero_eq {K : Type*} [Field K] (lam : K) :
    seqX lam 0 = ⟨1, 0, -lam, 1⟩ := by
  apply mat2_ext <;> simp [seqX, Mat2.mul, matS, matN, Mat2.slInv]

private theorem two_pow_succ_sub_one (k : ℕ) : 1 + 2 * (2 ^ (k + 1) - 1) = 2 ^ (k + 2) - 1 := by
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

private theorem seqX_c {K : Type*} [Field K] (lam : K) :
    ∀ k : ℕ, (seqX lam k).c = -lam ^ (2 ^ (k + 1) - 1)
  | 0 => by simp [seqX_zero_eq]
  | k + 1 => by
      have hdet : (seqX lam k).det = 1 := inHeckeGroup_det lam (seqX_mem lam k)
      have hstep := conj_matN_entries lam (seqX lam k) hdet
      change (Mat2.mul (Mat2.mul (seqX lam k) (matN lam)) (Mat2.slInv (seqX lam k))).c = _
      rw [hstep, seqX_c lam k]
      rw [neg_sq, neg_mul, ← pow_mul, mul_comm (2 ^ (k + 1) - 1) 2,
          ← pow_succ', show 2 * (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 2) - 1 from by
            have := two_pow_succ_sub_one k; omega]

private theorem pow_le_of_le_one {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {r : K} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {m n : ℕ} (hmn : m ≤ n) : r ^ n ≤ r ^ m := by
  have hk : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  rw [hk, pow_add]
  have h1 : r ^ (n - m) ≤ 1 := pow_le_one₀ hr0 hr1
  have h2 : 0 ≤ r ^ m := pow_nonneg hr0 m
  simpa [mul_one] using mul_le_mul_of_nonneg_left h1 h2

private theorem seqX_a_step {K : Type*} [Field K] (lam : K) (k : ℕ) :
    (seqX lam (k + 1)).a = 1 + lam ^ (2 ^ (k + 1)) * (seqX lam k).a := by
  have hdet : (seqX lam k).det = 1 := inHeckeGroup_det lam (seqX_mem lam k)
  have hstep := conj_matN_entries lam (seqX lam k) hdet
  change (Mat2.mul (Mat2.mul (seqX lam k) (matN lam)) (Mat2.slInv (seqX lam k))).a = _
  rw [hstep, seqX_c lam k]
  have hexp : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  simp only [mul_neg, sub_neg_eq_add]
  congr 1
  calc lam * (seqX lam k).a * lam ^ (2 ^ (k + 1) - 1)
      = (lam * lam ^ (2 ^ (k + 1) - 1)) * (seqX lam k).a := by ac_rfl
    _ = lam ^ (2 ^ (k + 1) - 1 + 1) * (seqX lam k).a := by rw [← pow_succ']
    _ = lam ^ (2 ^ (k + 1)) * (seqX lam k).a := by rw [hexp]

private theorem seqX_a_bounds {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {lam : K} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ k : ℕ, 1 ≤ (seqX lam k).a ∧ (seqX lam k).a ≤ 1 / (1 - lam)
  | 0 => by
      rw [seqX_zero_eq]
      refine ⟨le_rfl, ?_⟩
      rw [le_div_iff₀ (sub_pos.mpr h1), one_mul]
      exact sub_le_self 1 (le_of_lt h0)
  | k + 1 => by
      have ih := seqX_a_bounds h0 h1 k
      rw [seqX_a_step lam k]
      have hpow_pos : 0 < lam ^ (2 ^ (k + 1)) := pow_pos h0 _
      have hpow_le : lam ^ (2 ^ (k + 1)) ≤ lam := by
        simpa using pow_le_of_le_one (le_of_lt h0) (le_of_lt h1)
          (Nat.one_le_pow (k + 1) 2 (by decide))
      have ha_nn : 0 ≤ (seqX lam k).a := le_trans zero_le_one ih.1
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (le_of_lt hpow_pos) ha_nn)
      · have hmul : lam ^ (2 ^ (k + 1)) * (seqX lam k).a ≤ lam * (1 / (1 - lam)) :=
          mul_le_mul hpow_le ih.2 ha_nn (le_of_lt h0)
        have h1m_ne : (1 - lam) ≠ 0 := ne_of_gt (sub_pos.mpr h1)
        have hsum : 1 + lam * (1 / (1 - lam)) = 1 / (1 - lam) := by
          rw [mul_one_div, one_add_div h1m_ne, sub_add_cancel]
        exact le_trans (add_le_add_right hmul 1) (le_of_eq hsum)

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      omega

private theorem part1C_nondiscrete {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {lam : K} (h0 : 0 < lam) (h1 : lam < 1)
    (harch : ∀ eps : K, 0 < eps → ∃ n : ℕ, lam ^ n < eps)
    (eps : K) (heps : 0 < eps) :
    ∃ M : Mat2 K, InHeckeGroup lam M ∧ M ≠ Mat2.one ∧ matDistI M < eps := by
  have h1m : 0 < 1 - lam := sub_pos.mpr h1
  have h1m_le : 1 - lam ≤ 1 := sub_le_self 1 (le_of_lt h0)
  have h1m_sq_pos : 0 < (1 - lam) ^ 2 := pow_pos h1m 2
  have hdelta : 0 < eps * (1 - lam) ^ 2 / 4 :=
    div_pos (mul_pos heps h1m_sq_pos) zero_lt_four
  obtain ⟨n, hn⟩ := harch (eps * (1 - lam) ^ 2 / 4) hdelta
  let Y : Mat2 K := Mat2.mul (Mat2.slInv (matN lam)) (seqX lam (n + 2))
  refine ⟨Y, ?_, ?_, ?_⟩
  · exact InHeckeGroup.mul (InHeckeGroup.inv InHeckeGroup.gen_N) (seqX_mem lam (n + 2))
  · intro hY
    have hc : Y.c = -lam ^ (2 ^ (n + 3) - 1) := by
      simp [Y, Mat2.mul, Mat2.slInv, matN, seqX_c lam (n + 2)]
    have hc0 : Y.c = 0 := by rw [hY]; rfl
    rw [hc, neg_eq_zero] at hc0
    exact ne_of_gt (pow_pos h0 (2 ^ (n + 3) - 1)) hc0
  · have hdet1 : (seqX lam (n + 1)).det = 1 := inHeckeGroup_det lam (seqX_mem lam (n + 1))
    have hX2 := conj_matN_entries lam (seqX lam (n + 1)) hdet1
    set a0 := (seqX lam n).a
    set a1 := (seqX lam (n + 1)).a
    set a2 := (seqX lam (n + 2)).a
    set r1 := lam ^ (2 ^ (n + 1))
    set r2 := lam ^ (2 ^ (n + 2))
    set r3 := lam ^ (2 ^ (n + 3) - 1)
    have ha0 := seqX_a_bounds h0 h1 n
    have ha1 := seqX_a_bounds h0 h1 (n + 1)
    have ha1_sub : a1 - 1 = r1 * a0 := by
      have h := seqX_a_step lam n
      exact sub_eq_of_eq_add' h
    have ha2_sub : a2 - 1 = r2 * a1 := by
      have h := seqX_a_step lam (n + 1)
      exact sub_eq_of_eq_add' h
    have hd2_eq : (seqX lam (n + 2)).d = 2 - a2 := by
      have h2a : a2 = 1 - lam * a1 * (seqX lam (n + 1)).c := congrArg Mat2.a hX2
      have h2d : (seqX lam (n + 2)).d = 1 + lam * a1 * (seqX lam (n + 1)).c :=
        congrArg Mat2.d hX2
      rw [h2d, h2a, ← one_add_one_eq_two, sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left]
    have hb2_eq : (seqX lam (n + 2)).b = lam * a1 ^ 2 := congrArg Mat2.b hX2
    have hc2_eq : (seqX lam (n + 2)).c = -r3 := seqX_c lam (n + 2)
    have hr1_pos : 0 < r1 := pow_pos h0 _
    have hr2_pos : 0 < r2 := pow_pos h0 _
    have hr3_pos : 0 < r3 := pow_pos h0 _
    have hr2_le_r1 : r2 ≤ r1 := pow_le_of_le_one (le_of_lt h0) (le_of_lt h1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hr3_le_r1 : r3 ≤ r1 := by
      apply pow_le_of_le_one (le_of_lt h0) (le_of_lt h1)
      have h2 : 2 ^ (n + 3) = 4 * 2 ^ (n + 1) := by
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    have hr1_lt : r1 < eps * (1 - lam) ^ 2 / 4 :=
      lt_of_le_of_lt (pow_le_of_le_one (le_of_lt h0) (le_of_lt h1) (nat_le_two_pow n)) hn
    have h4r1 : 4 * r1 / (1 - lam) ^ 2 < eps := by
      rw [div_lt_iff₀ h1m_sq_pos]
      have hmul := (lt_div_iff₀ zero_lt_four).mp hr1_lt
      rwa [mul_comm] at hmul
    set u : K := r1 / (1 - lam) ^ 2
    have hu_nn : 0 ≤ u := div_nonneg (le_of_lt hr1_pos) (le_of_lt h1m_sq_pos)
    have h1m_sq_le_1 : (1 - lam) ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt h1m) h1m_le
    have h1m_sq_le_1m : (1 - lam) ^ 2 ≤ 1 - lam := by
      rw [sq]
      simpa [mul_one] using mul_le_mul_of_nonneg_left h1m_le (le_of_lt h1m)
    have hr1_le_u : r1 ≤ u := by
      rw [le_div_iff₀ h1m_sq_pos]
      simpa [mul_one] using mul_le_mul_of_nonneg_left h1m_sq_le_1 (le_of_lt hr1_pos)
    have hr1_div_le_u : r1 / (1 - lam) ≤ u :=
      div_le_div_of_nonneg_left (le_of_lt hr1_pos) h1m_sq_pos h1m_sq_le_1m
    have h_a1_sub_le : a1 - 1 ≤ r1 / (1 - lam) := by
      rw [ha1_sub, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ha0.2 (le_of_lt hr1_pos)
    have h_a2_sub_le : a2 - 1 ≤ r1 / (1 - lam) := by
      rw [ha2_sub, div_eq_mul_one_div]
      exact mul_le_mul hr2_le_r1 ha1.2 (le_trans zero_le_one ha1.1) (le_of_lt hr1_pos)
    have h_a1_nn : 0 ≤ a1 - 1 := by
      rw [ha1_sub]; exact mul_nonneg (le_of_lt hr1_pos) (le_trans zero_le_one ha0.1)
    have h_a2_nn : 0 ≤ a2 - 1 := by
      rw [ha2_sub]; exact mul_nonneg (le_of_lt hr2_pos) (le_trans zero_le_one ha1.1)
    have h4u_eq : 4 * r1 / (1 - lam) ^ 2 = u + u + (u + u) := by
      have h4 : (4 : K) = (1 + 1) + (1 + 1) := by
        rw [one_add_one_eq_two, show (4 : K) = ((4 : ℕ) : K) from by simp,
            show (2 : K) = ((2 : ℕ) : K) from by simp, ← Nat.cast_add]
      rw [mul_div_assoc, h4, add_mul, add_mul, one_mul]
    have h1u_le_4u : u ≤ 4 * r1 / (1 - lam) ^ 2 := by
      rw [h4u_eq]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hu_nn) (add_nonneg hu_nn hu_nn)
    have h2u_le_4u : u + u ≤ 4 * r1 / (1 - lam) ^ 2 := by
      rw [h4u_eq]
      exact le_add_of_nonneg_right (add_nonneg hu_nn hu_nn)
    have h3u_le_4u : u + u + u ≤ 4 * r1 / (1 - lam) ^ 2 := by
      rw [h4u_eq, ← add_assoc]
      exact le_add_of_nonneg_right hu_nn
    -- Entry (a - 1)
    have hYa : Y.a - 1 = (a2 - 1) + lam * r3 := by
      simp only [Y, Mat2.mul, Mat2.slInv, matN, one_mul, neg_mul, hc2_eq, mul_neg, neg_neg, a2]
      rw [sub_add_eq_add_sub, add_sub_right_comm]
    have h_abs_a : |Y.a - 1| ≤ 4 * r1 / (1 - lam) ^ 2 := by
      rw [hYa, abs_of_nonneg (add_nonneg h_a2_nn (mul_nonneg (le_of_lt h0) (le_of_lt hr3_pos)))]
      have hlam_r3 : lam * r3 ≤ r1 :=
        le_trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right (le_of_lt h1) (le_of_lt hr3_pos)) hr3_le_r1
      exact le_trans (add_le_add (le_trans h_a2_sub_le hr1_div_le_u) (le_trans hlam_r3 hr1_le_u)) h2u_le_4u
    -- Entry b
    have hYb : Y.b = lam * ((a1 - 1) * (a1 + 1) + (a2 - 1)) := by
      simp only [Y, Mat2.mul, Mat2.slInv, matN, one_mul, neg_mul, hb2_eq, hd2_eq]
      have hdiff : (a1 - 1) * (a1 + 1) = a1 ^ 2 - 1 := by
        rw [sub_mul, mul_add, one_mul, mul_one, ← sq, sub_eq_add_neg, sub_eq_add_neg,
            neg_add, add_assoc, ← add_assoc a1 (-a1), add_neg_cancel, zero_add]
      rw [hdiff, ← sub_eq_add_neg, ← mul_sub]
      congr 1
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_neg, show -(2 : K) = -1 + -1 from by rw [← neg_add, one_add_one_eq_two]]
      ac_rfl
    have h_abs_b : |Y.b| ≤ 4 * r1 / (1 - lam) ^ 2 := by
      have ha1_add1_nn : 0 ≤ a1 + 1 := add_nonneg (le_trans zero_le_one ha1.1) zero_le_one
      have hinner_nn : 0 ≤ (a1 - 1) * (a1 + 1) + (a2 - 1) :=
        add_nonneg (mul_nonneg h_a1_nn ha1_add1_nn) h_a2_nn
      rw [hYb, abs_of_nonneg (mul_nonneg (le_of_lt h0) hinner_nn)]
      have h1_le_inv : (1 : K) ≤ 1 / (1 - lam) := by
        rw [le_div_iff₀ h1m, one_mul]; exact h1m_le
      have ha1_add1_le : a1 + 1 ≤ 2 / (1 - lam) := by
        calc a1 + 1 ≤ 1 / (1 - lam) + 1 / (1 - lam) := add_le_add ha1.2 h1_le_inv
          _ = 2 / (1 - lam) := by rw [← add_div, one_add_one_eq_two]
      have hprod_le : (a1 - 1) * (a1 + 1) ≤ u + u := by
        calc (a1 - 1) * (a1 + 1)
            ≤ (r1 / (1 - lam)) * (2 / (1 - lam)) :=
              mul_le_mul h_a1_sub_le ha1_add1_le ha1_add1_nn (div_nonneg (le_of_lt hr1_pos) (le_of_lt h1m))
          _ = 2 * r1 / (1 - lam) ^ 2 := by
              rw [div_mul_div_comm, ← sq, mul_comm r1 2]
          _ = u + u := by rw [mul_div_assoc, two_mul]
      have hinner_le : (a1 - 1) * (a1 + 1) + (a2 - 1) ≤ u + u + u :=
        add_le_add hprod_le (le_trans h_a2_sub_le hr1_div_le_u)
      have hlam_inner : lam * ((a1 - 1) * (a1 + 1) + (a2 - 1)) ≤ (a1 - 1) * (a1 + 1) + (a2 - 1) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right (le_of_lt h1) hinner_nn
      exact le_trans (le_trans hlam_inner hinner_le) h3u_le_4u
    -- Entry c
    have hYc : Y.c = -r3 := by simp [Y, Mat2.mul, Mat2.slInv, matN, hc2_eq]
    have h_abs_c : |Y.c| ≤ 4 * r1 / (1 - lam) ^ 2 := by
      rw [hYc, abs_neg, abs_of_pos hr3_pos]
      exact le_trans (le_trans hr3_le_r1 hr1_le_u) h1u_le_4u
    -- Entry (d - 1)
    have hYd : Y.d - 1 = -(a2 - 1) := by
      simp only [Y, Mat2.mul, Mat2.slInv, matN, neg_zero, zero_mul, one_mul, zero_add, hd2_eq]
      rw [← one_add_one_eq_two, add_sub_assoc, add_sub_cancel_left, neg_sub]
    have h_abs_d : |Y.d - 1| ≤ 4 * r1 / (1 - lam) ^ 2 := by
      rw [hYd, abs_neg, abs_of_nonneg h_a2_nn]
      exact le_trans (le_trans h_a2_sub_le hr1_div_le_u) h1u_le_4u
    unfold matDistI
    exact lt_of_le_of_lt (max_le (max_le h_abs_a h_abs_b) (max_le h_abs_c h_abs_d)) h4r1

/-! ### Section 6: Part 2 — Higher-Rank $\mathrm{SL}_3(K)$ Integer Discreteness and $\sqrt{2}$ Breakdown -/

private def IsIntMat3 {K : Type*} [Field K] (M : Mat3 K) : Prop :=
  ∀ i j : Fin 3, ∃ z : ℤ, M i j = (z : K)

private theorem isIntMat3_one {K : Type*} [Field K] : IsIntMat3 (Mat3.one (R := K)) := by
  intro i j
  by_cases h : i = j
  · exact ⟨1, by simp [Mat3.one, h]⟩
  · exact ⟨0, by simp [Mat3.one, h]⟩

private theorem isIntMat3_elem3 {K : Type*} [Field K] (i j : Fin 3) (z : ℤ) :
    IsIntMat3 (elem3 i j (z : K)) := by
  intro r c
  by_cases h1 : r = c <;> by_cases h2 : r = i ∧ c = j
  · refine ⟨1 + z, ?_⟩; unfold elem3; rw [if_pos h1, if_pos h2, Int.cast_add, Int.cast_one]
  · refine ⟨1, ?_⟩; unfold elem3; rw [if_pos h1, if_neg h2, add_zero, Int.cast_one]
  · refine ⟨z, ?_⟩; unfold elem3; rw [if_neg h1, if_pos h2, zero_add]
  · refine ⟨0, ?_⟩; unfold elem3; rw [if_neg h1, if_neg h2, add_zero, Int.cast_zero]

private theorem isIntMat3_mul {K : Type*} [Field K] {A B : Mat3 K}
    (hA : IsIntMat3 A) (hB : IsIntMat3 B) : IsIntMat3 (Mat3.mul A B) := by
  intro i j
  obtain ⟨a0, ha0⟩ := hA i 0; obtain ⟨b0, hb0⟩ := hB 0 j
  obtain ⟨a1, ha1⟩ := hA i 1; obtain ⟨b1, hb1⟩ := hB 1 j
  obtain ⟨a2, ha2⟩ := hA i 2; obtain ⟨b2, hb2⟩ := hB 2 j
  refine ⟨a0 * b0 + a1 * b1 + a2 * b2, ?_⟩
  simp only [Mat3.mul, ha0, hb0, ha1, hb1, ha2, hb2, Int.cast_add, Int.cast_mul]

private theorem inElemSubgroup3_int {K : Type*} [Field K] (m : ℕ) {M : Mat3 K}
    (hM : InElemSubgroup3 (m : K) M) : IsIntMat3 M := by
  induction hM with
  | one => exact isIntMat3_one
  | gen_pos i j _ =>
      have : (m : K) = ((m : ℤ) : K) := by simp
      rw [this]; exact isIntMat3_elem3 i j (m : ℤ)
  | gen_neg i j _ =>
      have : -(m : K) = ((-(m : ℤ) : ℤ) : K) := by simp
      rw [this]; exact isIntMat3_elem3 i j (-(m : ℤ))
  | mul _ _ ihA ihB => exact isIntMat3_mul ihA ihB

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private theorem le_matDistI3 {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (M : Mat3 K) (i j : Fin 3) : |M i j - Mat3.one i j| ≤ matDistI3 M := by
  unfold matDistI3
  revert i j
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem part2A_int_discrete {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (m : ℕ) {M : Mat3 K} (hM : InElemSubgroup3 (m : K) M) (hne : M ≠ Mat3.one) :
    1 ≤ matDistI3 M := by
  have hint := inElemSubgroup3_int m hM
  have hex : ∃ i j : Fin 3, M i j ≠ Mat3.one i j := by
    by_contra hall
    push Not at hall
    apply hne
    funext i j
    exact hall i j
  obtain ⟨i, j, hij⟩ := hex
  obtain ⟨zM, hzM⟩ := hint i j
  obtain ⟨zI, hzI⟩ := isIntMat3_one (K := K) i j
  have hdiff : M i j - Mat3.one i j = ((zM - zI : ℤ) : K) := by
    rw [hzM, hzI, Int.cast_sub]
  have hnz : ((zM - zI : ℤ) : K) ≠ 0 := by
    rw [← hdiff]; exact sub_ne_zero.mpr hij
  have h1 : (1 : K) ≤ |((zM - zI : ℤ) : K)| := int_abs_ge_one (zM - zI) hnz
  rw [← hdiff] at h1
  exact le_trans h1 (le_matDistI3 M i j)

private theorem steinberg_commutator_01 {R : Type*} [CommRing R] (s t : R) :
    Mat3.mul
      (Mat3.mul (Mat3.mul (elem3 0 2 s) (elem3 2 1 t)) (elem3 0 2 (-s)))
      (elem3 2 1 (-t)) = elem3 0 1 (s * t) := by
  funext i j
  revert i j
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    simp [Mat3.mul, elem3]

private theorem elem3_01_mul {R : Type*} [CommRing R] (s t : R) :
    Mat3.mul (elem3 0 1 s) (elem3 0 1 t) = elem3 0 1 (s + t) := by
  funext i j
  revert i j
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    simp [Mat3.mul, elem3, add_comm]

private theorem elem3_01_zero {R : Type*} [CommRing R] :
    elem3 0 1 (0 : R) = Mat3.one := by
  funext i j
  revert i j
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    simp [elem3, Mat3.one]

private theorem elem3_01_int_mem {R : Type*} [CommRing R] {lam s : R}
    (hpos : InElemSubgroup3 lam (elem3 0 1 s))
    (hneg : InElemSubgroup3 lam (elem3 0 1 (-s))) (k : ℤ) :
    InElemSubgroup3 lam (elem3 0 1 ((k : R) * s)) := by
  have hnat : ∀ n : ℕ, InElemSubgroup3 lam (elem3 0 1 ((n : R) * s)) := by
    intro n
    induction n with
    | zero => simpa [elem3_01_zero] using InElemSubgroup3.one
    | succ n ih =>
        have h := InElemSubgroup3.mul ih hpos
        rw [elem3_01_mul] at h
        have hc : (n : R) * s + s = (((n + 1 : ℕ) : R) * s) := by
          rw [Nat.cast_succ, add_mul, one_mul]
        rwa [hc] at h
  have hnat_neg : ∀ n : ℕ, InElemSubgroup3 lam (elem3 0 1 (-((n : R) * s))) := by
    intro n
    induction n with
    | zero => simpa [elem3_01_zero] using InElemSubgroup3.one
    | succ n ih =>
        have h := InElemSubgroup3.mul ih hneg
        rw [elem3_01_mul] at h
        have hc : -((n : R) * s) + -s = -(((n + 1 : ℕ) : R) * s) := by
          rw [Nat.cast_succ, add_mul, one_mul, neg_add]
        rwa [hc] at h
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
      have hc : -(((n + 1 : ℕ) : R) * s) = ((Int.negSucc n : ℤ) : R) * s := by
        rw [Int.cast_negSucc, neg_mul]
      rw [← hc]
      exact hnat_neg (n + 1)

private def sqrt2PowPQ : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
      let (p, q) := sqrt2PowPQ n
      (-p + 2 * q, p - q)

private theorem sqrt2PowPQ_spec {K : Type*} [Field K] {lam : K} (hsq : lam ^ 2 = 2) :
    ∀ n : ℕ, (lam - 1) ^ n = ((sqrt2PowPQ n).1 : K) + ((sqrt2PowPQ n).2 : K) * lam
  | 0 => by simp [sqrt2PowPQ]
  | n + 1 => by
      rw [pow_succ, sqrt2PowPQ_spec hsq n]
      set p : K := ((sqrt2PowPQ n).1 : K)
      set q : K := ((sqrt2PowPQ n).2 : K)
      have hstep : (p + q * lam) * (lam - 1) = (-p + 2 * q) + (p - q) * lam := by
        calc (p + q * lam) * (lam - 1)
            = (p * lam - p) + (q * (lam * lam) - q * lam) := by
              rw [add_mul, mul_sub, mul_sub, mul_one, mul_one, mul_assoc]
          _ = (p * lam + -p) + (2 * q + -(q * lam)) := by
              rw [← sq, hsq, mul_comm q 2, sub_eq_add_neg, sub_eq_add_neg]
          _ = (-p + 2 * q) + (p * lam + -(q * lam)) := by ac_rfl
          _ = (-p + 2 * q) + (p - q) * lam := by rw [sub_mul, sub_eq_add_neg]
      simpa [sqrt2PowPQ, p, q, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat,
        Int.cast_sub] using hstep

private theorem matDistI3_elem3_01 {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (t : K) : matDistI3 (elem3 0 1 t) = |t| := by
  have h0 : (0 : K) ≤ |t| := abs_nonneg t
  unfold matDistI3
  simp [elem3, Mat3.one, h0]

private theorem part2B_sqrt2_breakdown {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {lam : K} (hpos : 0 < lam) (hsq : lam ^ 2 = 2)
    (harch : ∀ eps : K, 0 < eps → ∃ n : ℕ, (lam - 1) ^ n < eps) :
    InElemSubgroup3 lam (elem3 0 1 2) ∧
    ∀ eps : K, 0 < eps →
      ∃ M : Mat3 K, InElemSubgroup3 lam M ∧ M ≠ Mat3.one ∧ matDistI3 M < eps := by
  have h2_mem : InElemSubgroup3 lam (elem3 0 1 2) := by
    have hcomm := steinberg_commutator_01 lam lam
    rw [← sq, hsq] at hcomm
    rw [← hcomm]
    exact InElemSubgroup3.mul
      (InElemSubgroup3.mul
        (InElemSubgroup3.mul (InElemSubgroup3.gen_pos 0 2 (by decide))
          (InElemSubgroup3.gen_pos 2 1 (by decide)))
        (InElemSubgroup3.gen_neg 0 2 (by decide)))
      (InElemSubgroup3.gen_neg 2 1 (by decide))
  have hneg2_mem : InElemSubgroup3 lam (elem3 0 1 (-2)) := by
    have hcomm := steinberg_commutator_01 (-lam) lam
    rw [neg_mul, ← sq, hsq, neg_neg] at hcomm
    rw [← hcomm]
    exact InElemSubgroup3.mul
      (InElemSubgroup3.mul
        (InElemSubgroup3.mul (InElemSubgroup3.gen_neg 0 2 (by decide))
          (InElemSubgroup3.gen_pos 2 1 (by decide)))
        (InElemSubgroup3.gen_pos 0 2 (by decide)))
      (InElemSubgroup3.gen_neg 2 1 (by decide))
  refine ⟨h2_mem, ?_⟩
  intro eps heps
  have hlam1 : 1 < lam := by
    by_contra hle
    push Not at hle
    have hsq_le : lam ^ 2 ≤ 1 := by
      rw [sq]
      simpa [mul_one] using mul_le_mul hle hle (le_of_lt hpos) zero_le_one
    rw [hsq] at hsq_le
    exact not_lt.mpr hsq_le one_lt_two
  have hsub_pos : 0 < lam - 1 := sub_pos.mpr hlam1
  obtain ⟨n, hn⟩ := harch (eps / 2) (div_pos heps zero_lt_two)
  let p := (sqrt2PowPQ n).1
  let q := (sqrt2PowPQ n).2
  let t : K := 2 * (lam - 1) ^ n
  have ht_eq : t = (p : K) * 2 + ((2 * q : ℤ) : K) * lam := by
    simp only [t, p, q, sqrt2PowPQ_spec hsq n, Int.cast_mul, Int.cast_ofNat]
    rw [mul_add, mul_comm (2 : K) (p : K), mul_assoc]
  have hmem : InElemSubgroup3 lam (elem3 0 1 t) := by
    rw [ht_eq, ← elem3_01_mul]
    exact InElemSubgroup3.mul
      (elem3_01_int_mem h2_mem hneg2_mem p)
      (elem3_01_int_mem (InElemSubgroup3.gen_pos 0 1 (by decide))
        (InElemSubgroup3.gen_neg 0 1 (by decide)) (2 * q))
  have ht_pos : 0 < t := mul_pos zero_lt_two (pow_pos hsub_pos n)
  refine ⟨elem3 0 1 t, hmem, ?_, ?_⟩
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [elem3, Mat3.one] at h01
    have ht0 : t = 0 := by simpa using h01
    exact ne_of_gt ht_pos ht0
  · rw [matDistI3_elem3_01, abs_of_pos ht_pos]
    have hmul := (lt_div_iff₀ zero_lt_two).mp hn
    rwa [mul_comm] at hmul

/-! ### Section 7: Part 3 — Ultrametric / $p$-adic Analogues -/

private theorem uval_nonneg {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsOrderedRing K]
    (v : UltrametricAbsVal F K) (x : F) : 0 ≤ v.val x := by
  by_cases h : x = 0
  · rw [h, v.val_zero]
  · exact le_of_lt (v.val_pos x h)

private theorem uval_one {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsOrderedRing K]
    (v : UltrametricAbsVal F K) : v.val 1 = 1 := by
  have hpos : 0 < v.val 1 := v.val_pos 1 one_ne_zero
  have hmul : v.val 1 * v.val 1 = v.val 1 * 1 := by
    rw [← v.val_mul, mul_one, mul_one]
  exact mul_left_cancel₀ (ne_of_gt hpos) hmul

private theorem uval_neg_one {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsOrderedRing K]
    (v : UltrametricAbsVal F K) : v.val (-1) = 1 := by
  have hpos : 0 < v.val (-1) := v.val_pos (-1) (neg_ne_zero.mpr one_ne_zero)
  have hmul : v.val (-1) * v.val (-1) = 1 := by
    rw [← v.val_mul, neg_one_mul, neg_neg, uval_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt1 : v.val (-1) * v.val (-1) < 1 * 1 :=
      mul_lt_mul'' hlt hlt (le_of_lt hpos) (le_of_lt hpos)
    rw [hmul, one_mul] at hlt1
    exact lt_irrefl 1 hlt1
  · have hgt1 : 1 * 1 < v.val (-1) * v.val (-1) :=
      mul_lt_mul'' hgt hgt zero_le_one zero_le_one
    rw [hmul, one_mul] at hgt1
    exact lt_irrefl 1 hgt1

private theorem uval_neg {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsOrderedRing K]
    (v : UltrametricAbsVal F K) (x : F) : v.val (-x) = v.val x := by
  rw [← neg_one_mul, v.val_mul, uval_neg_one, one_mul]

private theorem uval_pow {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsOrderedRing K]
    (v : UltrametricAbsVal F K) (x : F) : ∀ n : ℕ, v.val (x ^ n) = (v.val x) ^ n
  | 0 => by simp [uval_one]
  | n + 1 => by rw [pow_succ, pow_succ, v.val_mul, uval_pow v x n]

private theorem uval_add_eq_left {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsOrderedRing K]
    (v : UltrametricAbsVal F K) {x y : F} (h : v.val y < v.val x) :
    v.val (x + y) = v.val x := by
  apply le_antisymm
  · exact le_trans (v.val_add_le x y) (max_le le_rfl (le_of_lt h))
  · have h1 : v.val x = v.val ((x + y) + (-y)) := by rw [add_neg_cancel_right]
    have h2 : v.val ((x + y) + (-y)) ≤ max (v.val (x + y)) (v.val (-y)) :=
      v.val_add_le (x + y) (-y)
    rw [uval_neg, ← h1] at h2
    rcases le_max_iff.mp h2 with hle | hle
    · exact hle
    · exact False.elim (not_lt.mpr hle h)

private theorem part3A_integral {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsOrderedRing K]
    (v : UltrametricAbsVal F K) {lam : F} (hlam : v.val lam ≤ 1) {M : Mat2 F}
    (hM : InHeckeGroup lam M) :
    v.val M.a ≤ 1 ∧ v.val M.b ≤ 1 ∧ v.val M.c ≤ 1 ∧ v.val M.d ≤ 1 := by
  have h0 : v.val 0 ≤ 1 := by rw [v.val_zero]; exact zero_le_one
  have h1 : v.val 1 ≤ 1 := by rw [uval_one]
  have hm1 : v.val (-1) ≤ 1 := by rw [uval_neg_one]
  have hcomb : ∀ a b c d : F, v.val a ≤ 1 → v.val b ≤ 1 → v.val c ≤ 1 → v.val d ≤ 1 →
      v.val (a * b + c * d) ≤ 1 := by
    intro a b c d ha hb hc hd
    apply le_trans (v.val_add_le _ _)
    rw [v.val_mul, v.val_mul]
    exact max_le
      (by simpa [mul_one] using mul_le_mul ha hb (uval_nonneg v b) zero_le_one)
      (by simpa [mul_one] using mul_le_mul hc hd (uval_nonneg v d) zero_le_one)
  induction hM with
  | one => exact ⟨h1, h0, h0, h1⟩
  | gen_N => exact ⟨h1, hlam, h0, h1⟩
  | gen_S => exact ⟨h0, h1, hm1, h0⟩
  | mul _ _ ihA ihB =>
      exact ⟨hcomb _ _ _ _ ihA.1 ihB.1 ihA.2.1 ihB.2.2.1,
             hcomb _ _ _ _ ihA.1 ihB.2.1 ihA.2.1 ihB.2.2.2,
             hcomb _ _ _ _ ihA.2.2.1 ihB.1 ihA.2.2.2 ihB.2.2.1,
             hcomb _ _ _ _ ihA.2.2.1 ihB.2.1 ihA.2.2.2 ihB.2.2.2⟩
  | inv _ ih =>
      exact ⟨ih.2.2.2, by simp only [Mat2.slInv, uval_neg]; exact ih.2.1,
             by simp only [Mat2.slInv, uval_neg]; exact ih.2.2.1, ih.1⟩

private theorem part3B_padic_nondiscrete {F K : Type*} [Field F] [Field K] [LinearOrder K]
    [IsOrderedRing K] (v : UltrametricAbsVal F K) (lam : F) (p : ℕ)
    (hp_pos : 0 < v.val (p : F))
    (harch : ∀ eps : K, 0 < eps → ∃ k : ℕ, v.val (p : F) ^ k < eps)
    (hlam : lam ≠ 0) (eps : K) (heps : 0 < eps) :
    ∃ M : Mat2 F, InHeckeGroup lam M ∧ M ≠ Mat2.one ∧ matValDistI v M < eps := by
  have hvlam : 0 < v.val lam := v.val_pos lam hlam
  obtain ⟨k, hk⟩ := harch (eps / v.val lam) (div_pos heps hvlam)
  let M : Mat2 F := matN (((p ^ k : ℕ) : F) * lam)
  refine ⟨M, inHeckeGroup_matN_nat lam (p ^ k), ?_, ?_⟩
  · intro heq
    have hb : M.b = 0 := by rw [heq]; rfl
    simp only [M, matN] at hb
    have hvp : 0 < v.val (((p ^ k : ℕ) : F) * lam) := by
      rw [v.val_mul, Nat.cast_pow, uval_pow]
      exact mul_pos (pow_pos hp_pos k) hvlam
    rw [hb, v.val_zero] at hvp
    exact lt_irrefl 0 hvp
  · have hdist : matValDistI v M = v.val (p : F) ^ k * v.val lam := by
      unfold matValDistI
      simp only [M, matN, sub_self, v.val_zero]
      have hnn : 0 ≤ v.val (((p ^ k : ℕ) : F) * lam) := uval_nonneg v _
      rw [max_eq_right hnn, max_self, max_eq_left hnn, v.val_mul, Nat.cast_pow, uval_pow]
    rw [hdist]
    exact (lt_div_iff₀ hvlam).mp hk

private theorem pingPong_ultrametric_N_step {F K : Type*} [Field F] [Field K] [LinearOrder K]
    [IsOrderedRing K] (v : UltrametricAbsVal F K) {lam x y : F}
    (hlam : 1 < v.val lam) (hint : ∀ k : ℤ, (k : F) ≠ 0 → v.val (k : F) = 1)
    {k : ℤ} (hk : (k : F) ≠ 0) (hxy : v.val x < v.val y) (hy : 1 ≤ v.val y) :
    v.val (matAct (matN ((k : F) * lam)) (x, y)).2 <
      v.val (matAct (matN ((k : F) * lam)) (x, y)).1 ∧
    1 < v.val (matAct (matN ((k : F) * lam)) (x, y)).1 := by
  have hy_pos : 0 < v.val y := lt_of_lt_of_le zero_lt_one hy
  have h1 : v.val ((k : F) * lam * y) = v.val lam * v.val y := by
    rw [v.val_mul, v.val_mul, hint k hk, one_mul]
  have hgt : v.val y < v.val ((k : F) * lam * y) := by
    rw [h1]
    simpa [one_mul] using mul_lt_mul_of_pos_right hlam hy_pos
  have hgt_x : v.val x < v.val ((k : F) * lam * y) := lt_trans hxy hgt
  have heq : v.val (x + (k : F) * lam * y) = v.val ((k : F) * lam * y) := by
    rw [add_comm]
    exact uval_add_eq_left v hgt_x
  simp only [matAct, matN, one_mul, zero_mul, zero_add]
  exact ⟨by rw [heq]; exact hgt, by rw [heq]; exact lt_of_le_of_lt hy hgt⟩

private theorem pingPong_ultrametric_S_step {F K : Type*} [Field F] [Field K] [LinearOrder K]
    [IsOrderedRing K] (v : UltrametricAbsVal F K) {x y : F}
    (hxy : v.val y < v.val x) (hx : 1 < v.val x) :
    v.val (matAct (matS (R := F)) (x, y)).1 < v.val (matAct (matS (R := F)) (x, y)).2 ∧
    1 < v.val (matAct (matS (R := F)) (x, y)).2 := by
  simp only [matAct, matS, zero_mul, one_mul, zero_add, neg_mul, add_zero, uval_neg]
  exact ⟨hxy, hx⟩

private theorem pingPong_ultrametric_word {F K : Type*} [Field F] [Field K] [LinearOrder K]
    [IsOrderedRing K] (v : UltrametricAbsVal F K) {lam : F}
    (hlam : 1 < v.val lam) (hint : ∀ k : ℤ, (k : F) ≠ 0 → v.val (k : F) = 1) :
    ∀ w : RWord, RWord.Reduced F w →
      (∀ k r, w = .consN k r →
        v.val (matAct (w.eval lam) (wordSeed w)).2 < v.val (matAct (w.eval lam) (wordSeed w)).1 ∧
        1 < v.val (matAct (w.eval lam) (wordSeed w)).1) ∧
      (∀ k r, w = .consS (.consN k r) →
        v.val (matAct (w.eval lam) (wordSeed w)).1 < v.val (matAct (w.eval lam) (wordSeed w)).2 ∧
        1 < v.val (matAct (w.eval lam) (wordSeed w)).2) := by
  intro w
  induction w with
  | empty =>
      intro _
      constructor <;> (intro _ _ h; cases h)
  | consN k r ih =>
      intro hw
      constructor
      · intro k' r' heq
        cases heq
        cases r with
        | empty =>
            have h1 : matAct ((RWord.consN k .empty).eval lam) (wordSeed (.consN k .empty)) =
                matAct (matN ((k : F) * lam)) (0, 1) := by
              simp [RWord.eval, wordSeed, mat2_mul_one]
            rw [h1]
            exact pingPong_ultrametric_N_step v hlam hint hw
              (by rw [v.val_zero, uval_one]; exact zero_lt_one) (by rw [uval_one])
        | consN _ _ => exact False.elim hw
        | consS r2 =>
            cases r2 with
            | empty =>
                have h1 : matAct ((RWord.consN k (.consS .empty)).eval lam)
                    (wordSeed (.consN k (.consS .empty))) =
                    matAct (matN ((k : F) * lam)) (0, -1) := by
                  simp only [RWord.eval, wordSeed, mat2_mul_one, matAct_mul]
                  congr 1
                  simp [matAct, matS]
                rw [h1]
                exact pingPong_ultrametric_N_step v hlam hint hw.1
                  (by rw [v.val_zero, uval_neg_one]; exact zero_lt_one) (by rw [uval_neg_one])
            | consS _ => exact False.elim hw.2
            | consN k2 r3 =>
                have hsub := (ih hw.2).2 k2 r3 rfl
                have hseed : wordSeed (R := F) (.consN k (.consS (.consN k2 r3))) =
                    wordSeed (R := F) (.consS (.consN k2 r3)) := rfl
                rw [hseed]
                have heval : matAct ((RWord.consN k (.consS (.consN k2 r3))).eval lam)
                    (wordSeed (.consS (.consN k2 r3))) =
                    matAct (matN ((k : F) * lam))
                      (matAct ((RWord.consS (.consN k2 r3)).eval lam)
                        (wordSeed (.consS (.consN k2 r3)))) := by
                  simp only [RWord.eval, matAct_mul]
                rw [heval]
                exact pingPong_ultrametric_N_step v hlam hint hw.1 hsub.1 (le_of_lt hsub.2)
      · intro _ _ h; cases h
  | consS r ih =>
      intro hw
      constructor
      · intro _ _ h; cases h
      · intro k' r' heq
        cases heq
        have hsub := (ih hw).1 k' r' rfl
        have hseed : wordSeed (R := F) (.consS (.consN k' r')) =
            wordSeed (R := F) (.consN k' r') := rfl
        rw [hseed]
        have heval : matAct ((RWord.consS (.consN k' r')).eval lam)
            (wordSeed (.consN k' r')) =
            matAct matS (matAct ((RWord.consN k' r').eval lam) (wordSeed (.consN k' r'))) := by
          simp only [RWord.eval, matAct_mul]
        rw [heval]
        exact pingPong_ultrametric_S_step v hsub.1 hsub.2

private theorem matValDistI_ge_of_applySign {F K : Type*} [Field F] [Field K] [LinearOrder K]
    [IsOrderedRing K] (v : UltrametricAbsVal F K) (s : Bool) (M : Mat2 F)
    (h : 1 < v.val M.a ∨ 1 < v.val M.b ∨ 1 < v.val M.c ∨ 1 < v.val M.d) :
    1 ≤ matValDistI v (applySign s M) := by
  have ha : v.val (applySign s M).a = v.val M.a := by
    cases s <;> simp [applySign, Mat2.mul, Mat2.negOne, uval_neg]
  have hb : v.val (applySign s M).b = v.val M.b := by
    cases s <;> simp [applySign, Mat2.mul, Mat2.negOne, uval_neg]
  have hc : v.val (applySign s M).c = v.val M.c := by
    cases s <;> simp [applySign, Mat2.mul, Mat2.negOne, uval_neg]
  have hd : v.val (applySign s M).d = v.val M.d := by
    cases s <;> simp [applySign, Mat2.mul, Mat2.negOne, uval_neg]
  have hsub : ∀ x : F, 1 < v.val x → 1 ≤ v.val (x - 1) := by
    intro x hx
    rw [sub_eq_add_neg, uval_add_eq_left v (by rw [uval_neg_one]; exact hx)]
    exact le_of_lt hx
  unfold matValDistI
  rcases h with h | h | h | h
  · rw [← ha] at h
    exact le_trans (hsub _ h) (le_trans (le_max_left _ _) (le_max_left _ _))
  · rw [← hb] at h
    exact le_trans (le_of_lt h) (le_trans (le_max_right _ _) (le_max_left _ _))
  · rw [← hc] at h
    exact le_trans (le_of_lt h) (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [← hd] at h
    exact le_trans (hsub _ h) (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem part3C_ultrametric_discrete {F K : Type*} [Field F] [Field K] [LinearOrder K]
    [IsOrderedRing K] (v : UltrametricAbsVal F K) {lam : F}
    (hlam : 1 < v.val lam) (hint : ∀ k : ℤ, (k : F) ≠ 0 → v.val (k : F) = 1)
    {M : Mat2 F} (hM : InHeckeGroup lam M) (hne : M ≠ Mat2.one) :
    1 ≤ matValDistI v M := by
  obtain ⟨s, w, hw, rfl⟩ := inHeckeGroup_normalForm lam hM
  cases w with
  | empty =>
      cases s with
      | false =>
          exfalso; exact hne (by simp [applySign, RWord.eval])
      | true =>
          have h1 : applySign true ((RWord.empty).eval lam) = Mat2.negOne := by
            simp [applySign, RWord.eval, mat2_mul_one]
          rw [h1] at hne ⊢
          have h2ne : ((2 : ℤ) : F) ≠ 0 := by
            intro h2
            apply hne
            have hneg1 : (-1 : F) = 1 := by
              have h2' : (1 : F) + 1 = 0 := by
                rw [one_add_one_eq_two]
                simpa using h2
              exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact h2')
            apply mat2_ext <;> simp [Mat2.negOne, Mat2.one, hneg1]
          have hv2 : v.val ((-1 : F) - 1) = 1 := by
            have : (-1 : F) - 1 = -((2 : ℤ) : F) := by
              rw [sub_eq_add_neg, ← neg_add, one_add_one_eq_two, Int.cast_ofNat]
            rw [this, uval_neg, hint 2 h2ne]
          unfold matValDistI
          exact le_trans (by rw [Mat2.negOne, hv2]) (le_trans (le_max_left _ _) (le_max_left _ _))
  | consN k r =>
      have hpp := (pingPong_ultrametric_word v hlam hint (.consN k r) hw).1 k r rfl
      apply matValDistI_ge_of_applySign
      rcases wordSeed_eq_basis (R := F) (.consN k r) with hs | hs
      · rw [hs] at hpp
        have hact : matAct ((RWord.consN k r).eval lam) (1, 0) =
            (((RWord.consN k r).eval lam).a, ((RWord.consN k r).eval lam).c) := by simp [matAct]
        rw [hact] at hpp
        exact Or.inl hpp.2
      · rw [hs] at hpp
        have hact : matAct ((RWord.consN k r).eval lam) (0, 1) =
            (((RWord.consN k r).eval lam).b, ((RWord.consN k r).eval lam).d) := by simp [matAct]
        rw [hact] at hpp
        exact Or.inr (Or.inl hpp.2)
  | consS r =>
      cases r with
      | empty =>
          have hb : v.val (applySign s ((RWord.consS .empty).eval lam)).b = 1 := by
            cases s <;> simp [applySign, RWord.eval, matS, Mat2.mul, Mat2.negOne, Mat2.one,
              uval_one, uval_neg_one]
          unfold matValDistI
          exact le_trans (by rw [hb]) (le_trans (le_max_right _ _) (le_max_left _ _))
      | consS _ => exact False.elim hw
      | consN k r' =>
          have hpp := (pingPong_ultrametric_word v hlam hint (.consS (.consN k r')) hw).2 k r' rfl
          apply matValDistI_ge_of_applySign
          rcases wordSeed_eq_basis (R := F) (.consS (.consN k r')) with hs | hs
          · rw [hs] at hpp
            have hact : matAct ((RWord.consS (.consN k r')).eval lam) (1, 0) =
                (((RWord.consS (.consN k r')).eval lam).a,
                 ((RWord.consS (.consN k r')).eval lam).c) := by simp [matAct]
            rw [hact] at hpp
            exact Or.inr (Or.inr (Or.inl hpp.2))
          · rw [hs] at hpp
            have hact : matAct ((RWord.consS (.consN k r')).eval lam) (0, 1) =
                (((RWord.consS (.consN k r')).eval lam).b,
                 ((RWord.consS (.consN k r')).eval lam).d) := by simp [matAct]
            rw [hact] at hpp
            exact Or.inr (Or.inr (Or.inr hpp.2))

end OMA.P_mo_322787

open OMA.S_mo_322787 in
theorem OMA.solution : type_of% @OMA.S_mo_322787.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ lam hlam
    exact ⟨fun M hM => OMA.P_mo_322787.inHeckeGroup_det lam hM,
           fun ks hne hnz => OMA.P_mo_322787.part1A_altWord_nontrivial hlam ks hne hnz,
           fun M hM hne => OMA.P_mo_322787.part1A_discrete hlam hM hne⟩
  · intro K _ lam
    exact OMA.P_mo_322787.part1B_elliptic lam
  · intro K _ _ _ lam h0 h1 harch eps heps
    exact OMA.P_mo_322787.part1C_nondiscrete h0 h1 harch eps heps
  · intro K _ _ _ m _ M hM hne
    exact OMA.P_mo_322787.part2A_int_discrete m hM hne
  · intro K _ _ _ lam hpos hsq harch
    exact OMA.P_mo_322787.part2B_sqrt2_breakdown hpos hsq harch
  · intro F K _ _ _ _ v lam
    refine ⟨?_, ?_, ?_⟩
    · intro hle M hM
      exact OMA.P_mo_322787.part3A_integral v hle hM
    · intro p _ hp_pos _ harch hlam eps heps
      exact OMA.P_mo_322787.part3B_padic_nondiscrete v lam p hp_pos harch hlam eps heps
    · intro hgt hint M hM hne
      exact OMA.P_mo_322787.part3C_ultrametric_discrete v hgt hint hM hne
