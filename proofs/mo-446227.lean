import OMAStatements.S_mo_446227
import Mathlib.Tactic

namespace OMA.S_mo_446227.Helper

private lemma frobSq3_weylPart3 {F : Type} [Field F] (h3 : (3 : F) ≠ 0) (A : Fin 3 → Fin 3 → F) :
    frobSq3 (weylPart3 A) = frobSq3 A - (trace3 A) ^ 2 / 3 := by
  simp only [frobSq3, weylPart3, trace3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp
  ring

private lemma frobSq3_nonneg {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (M : Fin 3 → Fin 3 → F) : 0 ≤ frobSq3 M := by
  simp only [frobSq3]
  positivity

private lemma frobSq3_eq_zero_iff {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (M : Fin 3 → Fin 3 → F) : frobSq3 M = 0 ↔ ∀ i j : Fin 3, M i j = 0 := by
  constructor
  · intro h
    simp only [frobSq3] at h
    have hs :
        M 0 0 ^ 2 = 0 ∧ M 0 1 ^ 2 = 0 ∧ M 0 2 ^ 2 = 0 ∧
        M 1 0 ^ 2 = 0 ∧ M 1 1 ^ 2 = 0 ∧ M 1 2 ^ 2 = 0 ∧
        M 2 0 ^ 2 = 0 ∧ M 2 1 ^ 2 = 0 ∧ M 2 2 ^ 2 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [h, sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 0 2),
          sq_nonneg (M 1 0), sq_nonneg (M 1 1), sq_nonneg (M 1 2),
          sq_nonneg (M 2 0), sq_nonneg (M 2 1), sq_nonneg (M 2 2)]
    rcases hs with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
    intro i j
    fin_cases i <;> fin_cases j <;> apply sq_eq_zero_iff.mp <;>
      first | exact h00 | exact h01 | exact h02 | exact h10 | exact h11
            | exact h12 | exact h20 | exact h21 | exact h22
  · intro h
    simp [frobSq3, h]

private lemma gb4_diag3 {F : Type} [Field F] (lp lm b : Fin 3 → F) :
    gb4 (diag3 lp) (diag3 lm) (diag3 b) =
      (lp 0 ^ 2 + lm 0 ^ 2 - 2 * b 0 ^ 2) +
      (lp 1 ^ 2 + lm 1 ^ 2 - 2 * b 1 ^ 2) +
      (lp 2 ^ 2 + lm 2 ^ 2 - 2 * b 2 ^ 2) := by
  simp only [gb4, frobSq3, diag3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

private lemma diag_term_nonneg {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x y b : F}
    (h : (0 ≤ x + y + 2 * b ∧ 0 ≤ x + y - 2 * b) ∨
         (x + y + 2 * b ≤ 0 ∧ x + y - 2 * b ≤ 0)) :
    0 ≤ x ^ 2 + y ^ 2 - 2 * b ^ 2 := by
  have hid : 2 * (x ^ 2 + y ^ 2 - 2 * b ^ 2) =
      (x - y) ^ 2 + (x + y + 2 * b) * (x + y - 2 * b) := by ring
  have hprod : 0 ≤ (x + y + 2 * b) * (x + y - 2 * b) := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mul_nonneg ha hb
    · exact mul_nonneg_of_nonpos_of_nonpos ha hb
  nlinarith [sq_nonneg (x - y)]

private lemma diag_term_pos {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x y b : F}
    (h : (0 < x + y + 2 * b ∧ 0 < x + y - 2 * b) ∨
         (x + y + 2 * b < 0 ∧ x + y - 2 * b < 0)) :
    0 < x ^ 2 + y ^ 2 - 2 * b ^ 2 := by
  have hid : 2 * (x ^ 2 + y ^ 2 - 2 * b ^ 2) =
      (x - y) ^ 2 + (x + y + 2 * b) * (x + y - 2 * b) := by ring
  have hprod : 0 < (x + y + 2 * b) * (x + y - 2 * b) := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mul_pos ha hb
    · exact mul_pos_of_neg_of_neg ha hb
  nlinarith [sq_nonneg (x - y)]

end OMA.S_mo_446227.Helper

open OMA.S_mo_446227 OMA.S_mo_446227.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_446227.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ Ap Am B h3 htr
    rw [gb4, frobSq3_weylPart3 h3 Ap, frobSq3_weylPart3 h3 Am, ← htr]
    ring
  · intro F _ _ _ Ap Am h3 htr
    have hdecomp : gb4 Ap Am (fun _ _ => 0) =
        frobSq3 (weylPart3 Ap) + frobSq3 (weylPart3 Am) + 2 * (trace3 Ap) ^ 2 / 3 := by
      rw [gb4, frobSq3_weylPart3 h3 Ap, frobSq3_weylPart3 h3 Am, ← htr]
      have hz : frobSq3 (fun _ _ : Fin 3 => (0 : F)) = 0 := by simp [frobSq3]
      rw [hz]
      ring
    rw [hdecomp]
    have h1 := frobSq3_nonneg (weylPart3 Ap)
    have h2 := frobSq3_nonneg (weylPart3 Am)
    have h3pos : (0 : F) ≤ 2 * (trace3 Ap) ^ 2 / 3 := by positivity
    refine ⟨by positivity, ?_⟩
    constructor
    · intro hsum
      have hp : frobSq3 (weylPart3 Ap) = 0 := by linarith
      have hm : frobSq3 (weylPart3 Am) = 0 := by linarith
      have ht : 2 * (trace3 Ap) ^ 2 / 3 = 0 := by linarith
      refine ⟨(frobSq3_eq_zero_iff _).mp hp, (frobSq3_eq_zero_iff _).mp hm, ?_⟩
      have hsq : (trace3 Ap) ^ 2 = 0 := by
        nlinarith [div_mul_cancel₀ (2 * (trace3 Ap) ^ 2) h3]
      exact sq_eq_zero_iff.mp hsq
    · rintro ⟨hp, hm, ht⟩
      rw [(frobSq3_eq_zero_iff _).mpr hp, (frobSq3_eq_zero_iff _).mpr hm, ht]
      ring
  · intro F _ _ _ lp lm b _
    rw [gb4_diag3]
    constructor
    · intro h
      have ht (i : Fin 3) : 0 ≤ lp i ^ 2 + lm i ^ 2 - 2 * b i ^ 2 :=
        diag_term_nonneg (h.elim (fun hs => Or.inl (hs i)) (fun hs => Or.inr (hs i)))
      exact add_nonneg (add_nonneg (ht 0) (ht 1)) (ht 2)
    · intro h
      have ht (i : Fin 3) : 0 < lp i ^ 2 + lm i ^ 2 - 2 * b i ^ 2 :=
        diag_term_pos (h.elim (fun hs => Or.inl (hs i)) (fun hs => Or.inr (hs i)))
      exact add_pos (add_pos (ht 0) (ht 1)) (ht 2)
  · intro F _ _ _ h c01 c02 c12
    simp only [gb6KahlerCritical]
    constructor
    · intro hh hc01 hc02 hc12
      have h0 := hh 0
      have h1 := hh 1
      have h2 := hh 2
      positivity
    · intro hh hc01 hc02 hc12
      have h0 := hh 0
      have h1 := hh 1
      have h2 := hh 2
      have t1 : h 0 * h 1 * h 2 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h0 h1) h2
      have t2 : h 0 * c12 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg _)
      have t3 : h 1 * c02 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
      have t4 : h 2 * c01 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)
      have t5 : 2 * c01 * c02 * c12 ≤ 0 := by
        have h12 : 0 ≤ c01 * c02 := mul_nonneg_of_nonpos_of_nonpos hc01 hc02
        have h212 : 0 ≤ 2 * c01 * c02 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos h212 hc12
      linarith
  · intro F _ _ _ m
    constructor
    · rintro ⟨k, rfl⟩
      rw [pow_mul]
      norm_num
    · intro hnd
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact False.elim (hnd ⟨k, by ring⟩)
      · rw [pow_add, pow_mul]
        norm_num
  · intro F _ _ _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 1, ?_⟩
    simp only [gb4, frobSq3, diag3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
