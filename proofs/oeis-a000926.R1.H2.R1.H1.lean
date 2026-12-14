import OMAReductions.R_oeis_a000926_R1_H2_R1
open OMA.S_oeis_a000926
private def good : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | k, (a,b,c) :: rest => (if a = 0 then decide (k ∈ knownIdoneal) else decide (0 < a ∧ a < b ∧ b < c ∧ k = a*b+b*c+c*a)) && good (k+1) rest
private theorem realize (rows : List (ℕ × ℕ × ℕ)) (k n : ℕ) (h : good k rows = true)
    (lo : k ≤ n) (hi : n < k + rows.length) (hx : n ∉ knownIdoneal) : ¬ IsIdoneal n := by
  induction rows generalizing k with
  | nil => simp at hi; omega
  | cons pair tail ih =>
    rcases pair with ⟨a,b,c⟩
    simp only [good, Bool.and_eq_true] at h
    by_cases hn : n = k
    · subst n
      by_cases ha : a = 0
      · have hk : k ∈ knownIdoneal := of_decide_eq_true (by simpa only [if_pos ha] using h.1)
        exact False.elim (hx hk)
      · have hw : 0 < a ∧ a < b ∧ b < c ∧ k = a*b+b*c+c*a := of_decide_eq_true (by simpa only [if_neg ha] using h.1)
        exact fun hk => hk.2 ⟨a,b,c,hw⟩
    · apply ih (k+1) h.2 (by omega)
      simp only [List.length_cons] at hi
      omega

private def row1 : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 2, 3), (0, 0, 0), (0, 0, 0), (1, 2, 4), (0, 0, 0), (0, 0, 0), (1, 2, 5), (0, 0, 0), (1, 3, 4), (1, 2, 6), (0, 0, 0), (0, 0, 0), (1, 2, 7), (0, 0, 0), (0, 0, 0), (1, 2, 8), (1, 3, 6), (0, 0, 0), (1, 2, 9), (0, 0, 0), (1, 3, 7), (1, 2, 10), (0, 0, 0), (1, 4, 6), (1, 2, 11), (2, 3, 6), (0, 0, 0), (1, 2, 12), (1, 3, 9), (0, 0, 0)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem b1 (n : ℕ) (a : 1 ≤ n) (b : n < 41) (x : n ∉ knownIdoneal) : ¬ IsIdoneal n := realize row1 1 n (by decide) a b x

private def row41 : List (ℕ × ℕ × ℕ) := [(1, 2, 13), (0, 0, 0), (1, 3, 10), (1, 2, 14), (0, 0, 0), (2, 3, 8), (1, 2, 15), (0, 0, 0), (1, 4, 9), (1, 2, 16), (1, 3, 12), (2, 5, 6), (1, 2, 17), (1, 4, 10), (1, 3, 13), (1, 2, 18), (0, 0, 0), (0, 0, 0), (1, 2, 19), (0, 0, 0), (2, 3, 11), (1, 2, 20), (1, 3, 15), (1, 4, 12), (1, 2, 21), (2, 3, 12), (1, 3, 16), (1, 2, 22), (1, 4, 13), (0, 0, 0), (1, 2, 23), (0, 0, 0), (2, 5, 9), (1, 2, 24), (1, 3, 18), (1, 6, 10), (1, 2, 25), (0, 0, 0), (1, 3, 19), (1, 2, 26)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem b41 (n : ℕ) (a : 41 ≤ n) (b : n < 81) (x : n ∉ knownIdoneal) : ¬ IsIdoneal n := realize row41 41 n (by decide) a b x

private def row81 : List (ℕ × ℕ × ℕ) := [(2, 3, 15), (3, 4, 10), (1, 2, 27), (1, 4, 16), (0, 0, 0), (1, 2, 28), (1, 3, 21), (0, 0, 0), (1, 2, 29), (1, 6, 12), (1, 3, 22), (1, 2, 30), (0, 0, 0), (1, 4, 18), (1, 2, 31), (2, 3, 18), (1, 6, 13), (1, 2, 32), (1, 3, 24), (2, 6, 11)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem b81 (n : ℕ) (a : 81 ≤ n) (b : n < 101) (x : n ∉ knownIdoneal) : ¬ IsIdoneal n := realize row81 81 n (by decide) a b x

theorem OMA.solution : OMA.R_oeis_a000926_R1_H2_R1.H1 := by
  intro n hn hm x _ _ _ _
  by_cases h41 : n < 41
  ·
    exact b1 n (by omega) (by omega) x
  ·
    by_cases h81 : n < 81
    ·
      exact b41 n (by omega) (by omega) x
    ·
      exact b81 n (by omega) (by omega) x
