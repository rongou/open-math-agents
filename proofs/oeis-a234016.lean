import OMAStatements.S_oeis_a234016
import Mathlib

namespace OMA.A234016Proof

open OMA.S_oeis_a234016

private lemma p1 (k : ℕ) : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by norm_num)
private lemma p2 (k : ℕ) : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
private lemma p0 (k : ℕ) : 2 ^ (k + 1) = 2 * 2 ^ k := by ring

private lemma morphWord_succ_eq (k : ℕ) :
    morphWord (k + 1) = morphWord k ++ morphWord k ++ [1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (morphWord (k + 1)).flatMap morphStep = _
    conv_lhs => rw [ih]
    rw [List.flatMap_append, List.flatMap_append]
    have h1 : [1].flatMap morphStep = [1] := rfl
    rw [h1]
    rfl

private lemma morphWord_length (k : ℕ) : (morphWord k).length = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [morphWord_succ_eq, List.length_append, List.length_append, List.length_singleton, ih]
    have h1 := p1 k
    have h2 := p2 k
    omega

private lemma length_morphWord_gt (k : ℕ) : k < (morphWord (k + 1)).length := by
  have h : k + 1 < 2 ^ (k + 2) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
      omega
  rw [morphWord_length]
  change k < 2 ^ (k + 2) - 1
  omega

private lemma a005187_succ (n : ℕ) : a005187 (n + 1) = a005187 ((n + 1) / 2) + (n + 1) := by
  conv_lhs => unfold a005187

private lemma a005187_mono {a b : ℕ} (hab : a ≤ b) : a005187 a ≤ a005187 b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    cases a with
    | zero => simp [a005187]
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [a005187_succ, a005187_succ]
        have h1 : (a + 1) / 2 ≤ (b + 1) / 2 := Nat.div_le_div_right hab
        have h2 : (b + 1) / 2 < b + 1 := by omega
        have h3 := ih ((b + 1) / 2) h2 h1
        omega

private lemma a005187_zero : a005187 0 = 0 := by
  conv_lhs => unfold a005187

private lemma a005187_one : a005187 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, a005187_succ]
  simp [a005187_zero]

private lemma a005187_pow_two (k : ℕ) : a005187 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simpa using a005187_one
  | succ k ih =>
    have hpos := p1 k
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ', Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [show 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 by omega, a005187_succ,
      Nat.sub_add_cancel hpos, hdiv, ih]
    have h1 := p1 k
    have h2 := p2 k
    omega

private lemma a005187_pow_two_add (k : ℕ) :
    ∀ r < 2 ^ k, a005187 (2 ^ k + r) = (2 ^ (k + 1) - 1) + a005187 r := by
  induction k with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [a005187_one, a005187_zero]
  | succ k ih =>
    intro r hr
    have hpos := p1 k
    have hdiv : (2 ^ (k + 1) + r) / 2 = 2 ^ k + r / 2 := by
      rw [show 2 ^ (k + 1) + r = 2 * 2 ^ k + r by ring, Nat.mul_add_div (by norm_num : 0 < 2)]
    have hsub : 2 ^ (k + 1) + r = (2 ^ (k + 1) + r - 1) + 1 := by omega
    rw [hsub, a005187_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (k + 1) + r), hdiv]
    have hr2 : r / 2 < 2 ^ k := by
      have := p0 k
      omega
    rw [ih (r / 2) hr2]
    have h2 := p2 k
    have h1 := p1 k
    cases r with
    | zero => simp [a005187]; omega
    | succ r' =>
      rw [a005187_succ]
      omega

private lemma a005187_bound (k m : ℕ) (hm : m < 2 ^ k) :
    a005187 m + (k + 2) ≤ 2 ^ (k + 1) := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this, a005187_zero]
  | succ k ih =>
    have := p0 k
    have := p2 k
    have hhalf := ih (m / 2) (by omega)
    cases m with
    | zero => rw [a005187_zero] at hhalf ⊢; omega
    | succ m => rw [a005187_succ]; omega

private lemma morphWord_eq_char (k : ℕ) :
    ∀ i < 2 ^ (k + 1) - 1, (morphWord k).getD i 0 = charA055938 i := by
  induction k with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    unfold charA055938
    have hex : ∃ m : ℕ, a005187 m = 0 := ⟨0, a005187_zero⟩
    simp [morphWord, hex]
  | succ k ih =>
    intro i hi
    have hlen : (morphWord k).length = 2 ^ (k + 1) - 1 := morphWord_length k
    have h2 := p2 k
    have h1 := p1 k
    rw [morphWord_succ_eq]
    by_cases hlt1 : i < 2 ^ (k + 1) - 1
    · rw [List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact ih i hlt1
    · by_cases hlt2 : i < 2 * (2 ^ (k + 1) - 1)
      · set r := i - (2 ^ (k + 1) - 1)
        have hr : r < 2 ^ (k + 1) - 1 := by omega
        have hi_eq : i = (2 ^ (k + 1) - 1) + r := by omega
        have hget : (morphWord k ++ morphWord k ++ [1]).getD i 0 = (morphWord k).getD r 0 := by
          rw [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), hlen,
            List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        rw [hget, ih r hr]
        unfold charA055938
        have hiff : (∃ m : ℕ, a005187 m = r) ↔ (∃ m : ℕ, a005187 m = i) := by
          constructor
          · rintro ⟨m, hm⟩
            have hm_lt : m < 2 ^ k := by
              by_contra hge
              have hmono := a005187_mono (Nat.le_of_not_lt hge)
              rw [a005187_pow_two] at hmono
              omega
            refine ⟨2 ^ k + m, ?_⟩
            rw [a005187_pow_two_add k m hm_lt, hm, hi_eq]
          · rintro ⟨m, hm⟩
            have hm_ge : 2 ^ k ≤ m := by
              by_contra hlt
              have := a005187_bound k m (Nat.lt_of_not_le hlt)
              omega
            have hm_lt : m < 2 ^ (k + 1) := by
              by_contra hge
              have hmono := a005187_mono (Nat.le_of_not_lt hge)
              rw [a005187_pow_two] at hmono
              omega
            refine ⟨m - 2 ^ k, ?_⟩
            have hsub : m - 2 ^ k < 2 ^ k := by
              have := p0 k
              omega
            have hadd := a005187_pow_two_add k (m - 2 ^ k) hsub
            rw [Nat.add_sub_of_le hm_ge, hm] at hadd
            omega
        by_cases h : ∃ m : ℕ, a005187 m = r
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
      · have hieq : i = 2 ^ (k + 2) - 2 := by omega
        have hget : (morphWord k ++ morphWord k ++ [1]).getD i 0 = 1 := by
          have hlen2 : (morphWord k ++ morphWord k).length = 2 * (2 ^ (k + 1) - 1) := by
            rw [List.length_append, hlen]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen2,
            show i - 2 * (2 ^ (k + 1) - 1) = 0 by omega]
          rfl
        rw [hget]
        unfold charA055938
        have hno : ¬ ∃ m : ℕ, a005187 m = i := by
          rintro ⟨m, hm⟩
          by_cases hmlt : m < 2 ^ (k + 1)
          · have := a005187_bound (k + 1) m hmlt
            omega
          · have hmono := a005187_mono (Nat.le_of_not_lt hmlt)
            rw [a005187_pow_two] at hmono
            omega
        simp [hno]

private theorem pointwise (k : ℕ) : a308187 k = charA055938 k := by
  have hlt := length_morphWord_gt k
  rw [morphWord_length] at hlt
  exact morphWord_eq_char (k + 1) k hlt

theorem solve :
    (∀ n : ℕ, a234016 n = ∑ k ∈ Finset.range (n + 1), a308187 k) ∧
    (∀ k : ℕ, a308187 k = charA055938 k) := by
  refine ⟨fun n => ?_, pointwise⟩
  unfold a234016
  refine Finset.sum_congr rfl fun k _ => (pointwise k).symm

end OMA.A234016Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a234016.main :=
  OMA.A234016Proof.solve
