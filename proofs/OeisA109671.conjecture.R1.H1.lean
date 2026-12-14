import OMAReductions.R_OeisA109671_conjecture_R1

/-!
The reverse focusing argument follows Daniel Larsen, *Focusing Sequences and
Self-Similarity*, Fibonacci Quarterly 58 (2020), Sections 2 and 3. https://www.fq.math.ca/Papers/58-3/larsen021620.pdf
-/

open OeisA109671 Finset
open OMA.R_OeisA109671_conjecture_R1 (a_even a_odd)

private theorem q0 : a 1 = 1 := by rw [a.eq_def]; decide

private theorem q1 (n : ℕ) : a n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [a.eq_def]
        decide
      rw [a_even, ih k (by omega)]
      split <;> split <;> omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [q0]
      have hp := ih (2 * k - 1) (by omega)
      have hq := ih k (by omega)
      rw [a_odd k hk]
      rw [show (2 * k - 1) % 3 = (2 * (k % 3) + 2) % 3 by omega] at hp
      rw [show (2 * k + 1) % 3 = (2 * (k % 3) + 1) % 3 by omega]
      rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h <;>
        simp [h] at hp hq ⊢ <;> split <;> omega

private def q2 (s : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, s i

private theorem q3 (s : ℕ → ℕ) (k : ℕ) :
    q2 s (k + 1) = q2 s k + s k := by
  exact sum_range_succ s k

private theorem q4 (s t : ℕ → ℕ) (k : ℕ)
    (h : ∀ i < k, s i = t (2 * i + 1)) :
    q2 s k ≤ q2 t (2 * k) := by
  induction k with
  | zero => simp [q2]
  | succ k ih =>
    rw [q3, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      q3, q3, h k (by omega)]
    have hle := ih fun i hi => h i (by omega)
    omega

private def q5 (s : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i < m, 2 * s i ≤ q2 s i + 2

private theorem q6 {s t : ℕ → ℕ} {m n : ℕ}
    (hs : q5 s m) (hn : n ≤ 2 * m + 1)
    (hseed : t 0 = 1) (heven : ∀ j < m, s j = t (2 * j + 1))
    (hstep : ∀ j, 2 * j + 2 < n → t (2 * j + 2) ≤ t (2 * j) + t (2 * j + 1)) :
    q5 t n := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => simp [hseed, q2]
      | succ k =>
        have hi' : 2 * k + 2 < n := by omega
        have hk : k < m := by omega
        have hf := ih (2 * k) (by omega) (by omega)
        have hg := hs k hk
        rw [heven k hk] at hg
        have hle := q4 s t k fun j hj => heven j (by omega)
        have ht := hstep k hi'
        rw [Nat.mul_succ, q3 t (2 * k + 1), q3 t (2 * k)]
        omega
    · have hk : k < m := by omega
      have hf := hs k hk
      have ht := q4 s t k fun j hj => heven j (by omega)
      rw [heven k hk] at hf
      rw [q3]
      omega

private def q7 (n i : ℕ) : ℕ := a (n - (i + 1))

-- Reading the old block backward bounds the new odd terms by the remaining budget.
private theorem q8 {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
    (hfocus : q5 (q7 n) (n - 1)) :
    q7 (2 * n) 0 = 1 := by
  have bound (j : ℕ) (hj : j < n) :
      a (2 * j + 1) ≤ q2 (q7 n) (n - 1 - j) + 2 := by
    induction j with
    | zero =>
      simpa only [Nat.mul_zero, Nat.zero_add, q0] using
        (show 1 ≤ q2 (q7 n) (n - 1 - 0) + 2 by omega)
    | succ j ih =>
      let k := n - 1 - (j + 1)
      have hb := ih (by omega)
      have ha : q7 n k = a (j + 1) := by
        unfold q7
        congr 1
        dsimp [k]
        omega
      rw [show n - 1 - j = k + 1 by dsimp [k]; omega, q3, ha] at hb
      have hc := hfocus k (by dsimp [k]; omega)
      rw [ha] at hc
      rw [a_odd (j + 1) (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
      change _ ≤ q2 (q7 n) k + 2
      split <;> omega
  have hlast := bound (n - 1) (by omega)
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, Nat.sub_self] at hlast
  simp only [q2, sum_range_zero, Nat.zero_add] at hlast
  have hp := q1 (2 * n - 1)
  have hmod := Nat.dvd_iff_mod_eq_zero.mp hm
  rw [if_neg (by omega)] at hp
  change a (2 * n - 1) = 1
  omega

private theorem q9 {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
    (hfocus : q5 (q7 n) (n - 1)) :
    q5 (q7 (2 * n)) (2 * n - 1) := by
  refine q6 hfocus (by omega) (q8 hn hm hfocus) ?_ ?_
  · intro j hj
    unfold q7
    rw [show 2 * n - (2 * j + 1 + 1) = 2 * (n - (j + 1)) by omega, a_even]
  · intro j hj
    let k := n - (j + 1)
    have hk : 0 < k := by dsimp [k]; omega
    unfold q7
    rw [show 2 * n - (2 * j + 2 + 1) = 2 * k - 1 by dsimp [k]; omega,
      show 2 * n - (2 * j + 1) = 2 * k + 1 by dsimp [k]; omega,
      show 2 * n - (2 * j + 1 + 1) = 2 * k by dsimp [k]; omega,
      a_even, a_odd k hk]
    split <;> omega

theorem OMA.solution : OMA.R_OeisA109671_conjecture_R1.H1 := by
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨j, rfl⟩
  have hf (j : ℕ) : q5 (q7 (3 * 2 ^ j)) (3 * 2 ^ j - 1) := by
    induction j with
    | zero =>
      intro i hi
      have hi' : i < 2 := by simpa using hi
      have two : a 2 = 1 := (a_even 1).trans q0
      interval_cases i <;> simp [q7, q2, two, q0]
    | succ j ih =>
      rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
      exact q9 (by positivity) (dvd_mul_right 3 _) ih
  rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
  exact q8 (by positivity) (dvd_mul_right 3 _) (hf j)
