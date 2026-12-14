import OMAStatements.S_mo_167580
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace OMA.S_mo_167580

theorem cutCollect {I : Type} [Fintype I] (p : I → ℤ) (Y : Matrix I I ℂ) (i j : I) :
    collect p (cut p Y) i j = if p i < p j then Y i j else 0 := by
  simp [collect, cut]

/-- Lemma A. -/
theorem qMulSu {I : Type} [Fintype I] (k : ℕ) (p : I → ℤ) (Q : Matrix I I ℂ)
    (hQ : ∀ i j, p i + p j ≠ (k : ℤ) → Q i j = 0) (Y : Matrix I I ℂ) :
    Q * collect p (cut p Y) = mask k p (Q * Y) := by
  ext i j
  simp only [mask, of_apply, mul_apply, cutCollect]
  split_ifs with h
  · apply Finset.sum_congr rfl
    intro l _
    by_cases hl : p i + p l = k
    · rw [if_pos (by omega)]
    · rw [hQ i l hl, zero_mul, zero_mul]
  · apply Finset.sum_eq_zero
    intro l _
    by_cases hl : p i + p l = k
    · rw [if_neg (by omega), mul_zero]
    · rw [hQ i l hl, zero_mul]

/-- Lemma B. -/
theorem cutOfTangent {I : Type} [Fintype I] (k : ℕ) (p : I → ℤ) (Q : Matrix I I ℂ)
    (f : ℤ → Matrix I I ℂ) (hf : Tangent k p Q f) : cut p (collect p f) = f := by
  funext a
  ext i j
  simp only [cut, collect, of_apply]
  split_ifs with h
  · exact (hf.2.1 a (p j) i j h.1 h.2 le_rfl).symm
  · exact (hf.1 a i j h).symm

/-- Lemma C. -/
theorem skewOfTangent {I : Type} [Fintype I] (k : ℕ) (p : I → ℤ) (Q : Matrix I I ℂ)
    (hQ : ∀ i j, p i + p j ≠ (k : ℤ) → Q i j = 0)
    (f : ℤ → Matrix I I ℂ) (hf : Tangent k p Q f) :
    (collect p f)ᵀ * Q + Q * collect p f = 0 := by
  ext i j
  by_cases h : (k : ℤ) < p i + p j
  · have := hf.2.2 (p i) (p j) i j h le_rfl le_rfl
    simpa [Matrix.add_apply, Matrix.mul_apply, collect] using this
  · simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, collect, of_apply,
      Matrix.zero_apply]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro l _
      by_cases hl : p i + p l = k
      · rw [hf.1 (p j) l j (by omega), mul_zero]
      · rw [hQ i l hl, zero_mul]
    · intro l _
      by_cases hl : p l + p j = k
      · rw [hf.1 (p i) l i (by omega), zero_mul]
      · rw [hQ l j hl, mul_zero]

/-- Lemma D. -/
theorem tangentOfSkew {I : Type} [Fintype I] (k : ℕ) (p : I → ℤ) (Q : Matrix I I ℂ)
    (hQ : ∀ i j, p i + p j ≠ (k : ℤ) → Q i j = 0)
    (X : Matrix I I ℂ) (hX : Xᵀ * Q + Q * X = 0) : Tangent k p Q (cut p X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a i j h
    simp only [cut, of_apply]
    rw [if_neg h]
  · intro a b i j h1 h2 h3
    simp only [cut, of_apply]
    rw [if_pos ⟨h1, by omega⟩, if_pos ⟨by omega, h3⟩]
  · intro a b i j hab ha hb
    have := congrFun (congrFun hX i) j
    rw [Matrix.zero_apply] at this
    rw [← this]
    simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, cut, of_apply]
    congr 1
    · apply Finset.sum_congr rfl
      intro l _
      by_cases hl : p l + p j = k
      · rw [if_pos ⟨by omega, ha⟩]
      · rw [hQ l j hl, mul_zero, mul_zero]
    · apply Finset.sum_congr rfl
      intro l _
      by_cases hl : p i + p l = k
      · rw [if_pos ⟨by omega, hb⟩]
      · rw [hQ i l hl, zero_mul, zero_mul]

theorem invSupp {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) (p : I → ℤ)
    (Q R : Matrix I I ℂ)
    (hQ : ∀ i j, p i + p j ≠ (k : ℤ) → Q i j = 0) (hQR : Q * R = 1) (hRQ : R * Q = 1) :
    ∀ i l, p i + p l ≠ (k : ℤ) → R i l = 0 := by
  let D : ℤ → Matrix I I ℂ := fun c => diagonal (fun i => if p i = c then 1 else 0)
  have hcomm : ∀ c, Q * D c = D (k - c) * Q := by
    intro c
    ext i j
    simp only [D, mul_diagonal, diagonal_mul]
    by_cases hq : p i + p j = k
    · by_cases hc : p j = c
      · rw [if_pos hc, if_pos (by omega), mul_one, one_mul]
      · rw [if_neg hc, if_neg (by omega), mul_zero, zero_mul]
    · rw [hQ i j hq, zero_mul, mul_zero]
  have key : ∀ c, D c * R = R * D (k - c) := by
    intro c
    calc D c * R = (R * Q) * D c * R := by rw [hRQ, Matrix.one_mul]
      _ = R * (Q * D c) * R := by simp only [Matrix.mul_assoc]
      _ = R * (D (k - c) * Q) * R := by rw [hcomm]
      _ = R * D (k - c) * (Q * R) := by simp only [Matrix.mul_assoc]
      _ = R * D (k - c) := by rw [hQR, Matrix.mul_one]
  intro i l h
  have := congrFun (congrFun (key (p i)) i) l
  simp only [D, mul_diagonal, diagonal_mul] at this
  rw [if_pos trivial, if_neg (by omega), one_mul, mul_zero] at this
  exact this

theorem epsSq (k : ℕ) : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
  rw [← mul_pow]; norm_num

theorem rtQ {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) (Q R : Matrix I I ℂ)
    (hQt : Qᵀ = ((-1 : ℂ) ^ k) • Q) (hQR : Q * R = 1) :
    Rᵀ * Q = ((-1 : ℂ) ^ k) • (1 : Matrix I I ℂ) := by
  have h : Rᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQR, transpose_one]
  rw [hQt, Matrix.mul_smul] at h
  calc Rᵀ * Q = (((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k)) • (Rᵀ * Q) := by rw [epsSq, one_smul]
    _ = ((-1 : ℂ) ^ k) • (((-1 : ℂ) ^ k) • (Rᵀ * Q)) := by rw [smul_smul]
    _ = _ := by rw [h]

theorem clauseTwo {I : Type} [Fintype I] (p : I → ℤ) (X Y : Matrix I I ℂ) :
    cut p X = cut p Y ↔ Filtered p (X - Y) := by
  constructor
  · intro h i j hij
    have := congrFun (congrFun (congrFun h (p j)) i) j
    simp only [cut, of_apply, if_pos (And.intro hij (le_refl (p j)))] at this
    rw [Matrix.sub_apply, this, sub_self]
  · intro h
    funext a
    ext i j
    simp only [cut, of_apply]
    split_ifs with hh
    · have := h i j (by omega)
      rw [Matrix.sub_apply, sub_eq_zero] at this
      exact this
    · rfl

theorem encodeApply {I : Type} [Fintype I] (p : I → ℤ) (Q : Matrix I I ℂ)
    (f : ℤ → Matrix I I ℂ) : encode p Q f = Q * collect p f := rfl

theorem collectCutEq {I : Type} [Fintype I] (p : I → ℤ) (X : Matrix I I ℂ)
    (hX : ∀ i j, ¬ p i < p j → X i j = 0) : collect p (cut p X) = X := by
  ext i j
  rw [cutCollect]
  split_ifs with h
  · rfl
  · exact (hX i j h).symm

theorem clauseThree {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) (p : I → ℤ)
    (Q R : Matrix I I ℂ) (hP : Polar k p Q) (hQR : Q * R = 1) (hRQ : R * Q = 1) :
    Set.BijOn (encode p Q) {f | Tangent k p Q f} {B | Blocks k p B} := by
  obtain ⟨hQt, hQ⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [encodeApply]
    have hc := cutOfTangent k p Q f hf
    have hsk := skewOfTangent k p Q hQ f hf
    refine ⟨?_, ?_⟩
    · intro i j hij
      have e : Q * collect p f = mask k p (Q * collect p f) := by
        conv_lhs => rw [← hc]
        exact qMulSu k p Q hQ (collect p f)
      rw [e]
      simp only [mask, of_apply]
      rw [if_neg (by omega)]
    · intro i j
      have e1 : (Q * collect p f)ᵀ = ((-1 : ℂ) ^ k) • ((collect p f)ᵀ * Q) := by
        rw [transpose_mul, hQt, Matrix.mul_smul]
      have e2 : (collect p f)ᵀ * Q = -(Q * collect p f) := eq_neg_of_add_eq_zero_left hsk
      have := congrFun (congrFun e1 i) j
      rw [e2, transpose_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at this
      rw [this]; ring
  · intro f hf g hg h
    simp only [Set.mem_ofPred_eq] at hf hg
    rw [encodeApply, encodeApply] at h
    have h2 : collect p f = collect p g := by
      have := congrArg (fun M => R * M) h
      simp only [← Matrix.mul_assoc, hRQ, Matrix.one_mul] at this
      exact this
    rw [← cutOfTangent k p Q f hf, ← cutOfTangent k p Q g hg, h2]
  · intro B hB
    simp only [Set.mem_ofPred_eq] at hB
    obtain ⟨hB1, hB2⟩ := hB
    have hR := invSupp k p Q R hQ hQR hRQ
    have hsupp : ∀ i j, ¬ p i < p j → (R * B) i j = 0 := by
      intro i j hij
      rw [mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : p i + p l = k
      · rw [hB1 l j (by omega), mul_zero]
      · rw [hR i l hl, zero_mul]
    have hBt : Bᵀ = (-((-1 : ℂ) ^ k)) • B := by
      ext i j
      rw [transpose_apply, Matrix.smul_apply, smul_eq_mul, hB2]
    have hskew : (R * B)ᵀ * Q + Q * (R * B) = 0 := by
      rw [transpose_mul, Matrix.mul_assoc, rtQ k Q R hQt hQR, ← Matrix.mul_assoc, hQR,
        Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, hBt, smul_smul]
      rw [show ((-1 : ℂ) ^ k) * (-((-1 : ℂ) ^ k)) = -1 by
        rw [mul_neg, epsSq]]
      rw [neg_one_smul, neg_add_cancel]
    refine ⟨cut p (R * B), tangentOfSkew k p Q hQ _ hskew, ?_⟩
    rw [encodeApply, collectCutEq p _ hsupp, ← Matrix.mul_assoc, hQR, Matrix.one_mul]

theorem upperApply {I : Type} [Fintype I] (p : I → ℤ) (B : Matrix I I ℂ) (i j : I) :
    upper p B i j = if p i ≤ p j then B i j else 0 := rfl

theorem epsIte (k : ℕ) : ((-1 : ℂ) ^ k) = if Even k then 1 else -1 := by
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, if_pos he]
  · rw [ho.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 ho)]

theorem clauseFour {I : Type} [Fintype I] (k : ℕ) (p : I → ℤ) :
    Set.BijOn (upper p) {B | Blocks k p B} {U | Pieces k p U} := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    simp only [Set.mem_ofPred_eq] at hB ⊢
    obtain ⟨hB1, hB2⟩ := hB
    refine ⟨?_, ?_⟩
    · intro i j h
      rw [upperApply]
      split_ifs with hh
      · rcases h with h | h
        · exact hB1 i j h
        · omega
      · rfl
    · intro i j h
      rw [upperApply, upperApply, if_pos (le_of_eq h.symm), if_pos (le_of_eq h), hB2, epsIte]
      split_ifs <;> ring
  · intro B hB D hD h
    simp only [Set.mem_ofPred_eq] at hB hD
    ext i j
    by_cases hij : p i ≤ p j
    · have := congrFun (congrFun h i) j
      rwa [upperApply, upperApply, if_pos hij, if_pos hij] at this
    · have := congrFun (congrFun h j) i
      rw [upperApply, upperApply, if_pos (by omega), if_pos (by omega)] at this
      rw [hB.2 j i, hD.2 j i, this]
  · intro U hU
    simp only [Set.mem_ofPred_eq] at hU
    obtain ⟨hU1, hU2⟩ := hU
    refine ⟨Matrix.of fun i j => if p i ≤ p j then U i j else -((-1 : ℂ) ^ k) * U j i, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · intro i j h
        simp only [of_apply]
        split_ifs with hh
        · exact hU1 i j (Or.inl h)
        · rw [hU1 j i (Or.inl (by omega)), mul_zero]
      · intro i j
        simp only [of_apply]
        by_cases h1 : p i < p j
        · rw [if_neg (by omega), if_pos (by omega)]
        · by_cases h2 : p j < p i
          · rw [if_pos (by omega), if_neg (by omega), ← mul_assoc, neg_mul_neg, epsSq,
              one_mul]
          · have he : p i = p j := by omega
            rw [if_pos (by omega), if_pos (by omega), hU2 i j he, epsIte]
            split_ifs <;> ring
    · ext i j
      rw [upperApply]
      simp only [of_apply]
      split_ifs with h
      · rfl
      · exact (hU1 i j (Or.inr (by omega))).symm

theorem cutSandwich {I : Type} [Fintype I] (p : I → ℤ) (A C X : Matrix I I ℂ)
    (hA : Filtered p A) (hC : Filtered p C) (a : ℤ) :
    cut p (C * cut p X a * A) a = cut p (C * X * A) a := by
  ext i j
  simp only [cut, of_apply]
  split_ifs with h
  · rw [mul_apply, mul_apply]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : p m < p j
    · rw [hA m j hm, mul_zero, mul_zero]
    · congr 1
      rw [mul_apply, mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : p i < p l
      · rw [hC i l hl, zero_mul, zero_mul]
      · simp only [of_apply]
        rw [if_pos ⟨by omega, by omega⟩]
  · rfl

theorem clauseFive {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) (p : I → ℤ)
    (Q : Matrix I I ℂ) (hP : Polar k p Q)
    (A C : Matrix I I ℂ) (hA : Filtered p A) (hC : Filtered p C) (hAC : A * C = 1)
    (hP' : Polar k p (Aᵀ * Q * A)) (f : ℤ → Matrix I I ℂ) (hf : Tangent k p Q f) :
    Tangent k p (Aᵀ * Q * A) (reframe p A C f) ∧
      encode p (Aᵀ * Q * A) (reframe p A C f) = mask k p (Aᵀ * encode p Q f * A) := by
  obtain ⟨-, hQ⟩ := hP
  obtain ⟨-, hQ'⟩ := hP'
  set X := collect p f with hXdef
  have hc : cut p X = f := cutOfTangent k p Q f hf
  have hsk : Xᵀ * Q + Q * X = 0 := skewOfTangent k p Q hQ f hf
  have hre : reframe p A C f = cut p (C * X * A) := by
    funext a
    simp only [reframe]
    rw [← hc, cutSandwich p A C X hA hC a]
  have hCA' : Cᵀ * Aᵀ = 1 := by rw [← transpose_mul, hAC, transpose_one]
  have hsk' : (C * X * A)ᵀ * (Aᵀ * Q * A) + (Aᵀ * Q * A) * (C * X * A) = 0 := by
    calc (C * X * A)ᵀ * (Aᵀ * Q * A) + (Aᵀ * Q * A) * (C * X * A)
        = Aᵀ * (Xᵀ * ((Cᵀ * Aᵀ) * (Q * A))) + Aᵀ * (Q * ((A * C) * (X * A))) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ * ((Xᵀ * Q + Q * X) * A) := by
          rw [hCA', hAC, Matrix.one_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add,
            Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [hsk, Matrix.zero_mul, Matrix.mul_zero]
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact tangentOfSkew k p _ hQ' _ hsk'
  · rw [hre, encodeApply, encodeApply, qMulSu k p _ hQ']
    congr 1
    rw [← hXdef]
    calc Aᵀ * Q * A * (C * X * A) = Aᵀ * Q * (A * C) * X * A := by
          simp only [Matrix.mul_assoc]
      _ = Aᵀ * (Q * X) * A := by
          rw [hAC, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem clauseSix {I : Type} [Fintype I] (k : ℕ) (p : I → ℤ)
    (A B : Matrix I I ℂ) (d : ℤ) (hA : Filtered p A) (hd : (k : ℤ) < d)
    (hB : ∀ i j, d < p i + p j → B i j = 0) (i j : I) (hij : d ≤ p i + p j) :
    mask k p (Aᵀ * B * A) i j = ((gradedFrame p A)ᵀ * B * gradedFrame p A) i j := by
  simp only [mask, of_apply]
  rw [if_pos (by omega), mul_apply, mul_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_apply, mul_apply, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  simp only [transpose_apply, gradedFrame, of_apply]
  by_cases h1 : p l = p i
  · by_cases h2 : p m = p j
    · rw [if_pos h1, if_pos h2]
    · rw [if_neg h2, mul_zero]
      by_cases h3 : p m < p j
      · rw [hA m j h3, mul_zero]
      · rw [hB l m (by omega), mul_zero, zero_mul]
  · rw [if_neg h1, zero_mul, zero_mul]
    by_cases h3 : p l < p i
    · rw [hA l i h3, zero_mul, zero_mul]
    · by_cases h4 : p m < p j
      · rw [hA m j h4, mul_zero]
      · rw [hB l m (by omega), mul_zero, zero_mul]

end OMA.S_mo_167580

theorem OMA.solution : type_of% @OMA.S_mo_167580.main := by
  intro k _ I _ _ p Q R hP hQR hRQ
  refine ⟨?_, OMA.S_mo_167580.clauseTwo p, OMA.S_mo_167580.clauseThree k p Q R hP hQR hRQ,
    OMA.S_mo_167580.clauseFour k p, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      exact ⟨OMA.S_mo_167580.collect p f,
        OMA.S_mo_167580.skewOfTangent k p Q hP.2 f hf,
        OMA.S_mo_167580.cutOfTangent k p Q f hf⟩
    · rintro ⟨X, hX, rfl⟩
      exact OMA.S_mo_167580.tangentOfSkew k p Q hP.2 X hX
  · intro A C hA hC hAC _ hP' f hf
    exact OMA.S_mo_167580.clauseFive k p Q hP A C hA hC hAC hP' f hf
  · intro A B d hA hd hB i j hij
    exact OMA.S_mo_167580.clauseSix k p A B d hA hd hB i j hij
