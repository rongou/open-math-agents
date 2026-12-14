import OMAReductions.R_oeis_a348319_R1_H2_R1_H3_R1

namespace OMA.A348319H2Aux

def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else n % 10 :: digs f (n / 10)

theorem digs_eq : ∀ (f n : ℕ), n < 10 ^ f → digs f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [digs]
  | succ f ih =>
    intro n hn
    by_cases h : n = 0
    · subst h; simp [digs]
    · simp only [digs, if_neg h]
      rw [Nat.digits_def' (by norm_num) (by omega)]
      congr 1
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rw [pow_succ] at hn
      exact hn

def bad (n k : ℕ) : Bool := decide (digs 100 (n ^ k) = (digs 100 (n ^ k)).reverse)

def allOK : Bool :=
  (List.range' 11 50).all fun n => (List.range' 21 20).all fun k => !bad n k

theorem allOK_true : allOK = true := by decide +kernel

end OMA.A348319H2Aux

theorem OMA.solution : OMA.R_oeis_a348319_R1_H2_R1_H3_R1.H2 := by
  intro n k hn1 hn2 hk1 hk2 hpal
  unfold OMA.S_oeis_a348319.IsDecimalPalindrome at hpal
  have h1 := List.all_eq_true.mp OMA.A348319H2Aux.allOK_true n
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have h3 : OMA.A348319H2Aux.bad n k = false := by simpa using h2
  have h4 : ¬ (OMA.A348319H2Aux.digs 100 (n ^ k) = (OMA.A348319H2Aux.digs 100 (n ^ k)).reverse) :=
    of_decide_eq_false h3
  have hb : n ^ k < 10 ^ 100 := by
    calc n ^ k ≤ 60 ^ k := Nat.pow_le_pow_left hn2 k
      _ ≤ 60 ^ 40 := Nat.pow_le_pow_right (by norm_num) hk2
      _ < 10 ^ 100 := by norm_num
  rw [OMA.A348319H2Aux.digs_eq 100 (n ^ k) hb] at h4
  exact h4 hpal
