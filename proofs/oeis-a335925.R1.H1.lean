import OMAReductions.R_oeis_a335925_R1
import Mathlib
open OMA.S_oeis_a335925
private theorem brec (j : ℕ) : A000522 (j+1) = (j+1) * A000522 j + 1 := by
  unfold A000522
  rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos _), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))]
private theorem bzero : A000522 0 = 1 := by simp [A000522]
private theorem bpos (j : ℕ) : 0 < A000522 j := by
  cases j with
  | zero => simp [bzero]
  | succ j => rw [brec]; omega
private theorem bmono : Monotone A000522 := by
  apply monotone_nat_of_le_succ
  intro j
  rw [brec, Nat.add_mul, Nat.one_mul]
  omega
private def T : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | j+3 => (j+3) * T (j+2) + 1
private theorem trec (j : ℕ) (hj : 2 ≤ j) : T (j+1) = (j+1) * T j + 1 := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
  rfl
private theorem tmono : Monotone T := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases h : 2 ≤ j
  · rw [trec _ h, Nat.add_mul, Nat.one_mul]; omega
  · interval_cases j <;> decide
private theorem tbound (j : ℕ) (hj : 2 ≤ j) : 2 * T j + 1 ≤ A000522 j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 2 ≤ j
    · have hh := Nat.mul_le_mul_left (j+1) (ih h)
      rw [trec _ h, brec]
      nlinarith only [hh, h]
    · have : j = 1 := by omega
      subst j
      rw [brec, brec, bzero]
      decide
private theorem arange (k : ℕ) : a k ≤ k ∧ (0 < k → 0 < a k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [a]
    · simp [a]
    · rw [a.eq_3]
      have hd := Nat.div_le_self (k+1) (a (k+1))
      have hq := (ih _ (show (k+1) / a (k+1) < k+2 by omega)).1
      omega
private theorem both (k : ℕ) : (∀ j, k < A000522 j → a k ≤ j) ∧ (∀ j, T j ≤ k → j ≤ a k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · constructor
      · simp [a]
      · intro j hj
        have : T j < T 1 := by change _ < 1; omega
        have : j < 1 := by by_contra! h; exact (Nat.not_lt_of_ge (tmono h)) ‹_›
        simp [a]; omega
    · constructor
      · intro j hj
        by_cases h : j = 0
        · subst j; simp [bzero] at hj
        · simp [a]; omega
      · intro j hj
        have : T j < T 2 := by change _ < 2; omega
        have : j < 2 := by by_contra! h; exact (Nat.not_lt_of_ge (tmono h)) ‹_›
        simp [a]; omega
    · let d := a (k+1)
      let q := (k+1) / d
      have hd : 0 < d := (arange (k+1)).2 (by omega)
      have hq : q < k+2 := Nat.lt_succ_of_le (Nat.div_le_self _ _)
      have ip := ih (k+1) (by omega)
      have iq := ih q hq
      have eq : a (k+2) = a q + 1 := a.eq_3 k
      constructor
      · intro j hj
        obtain _ | j := j
        · simp [bzero] at hj
        · rw [brec] at hj
          have hmul : k+1 < A000522 j * d := by
            by_cases h : j+1 ≤ d
            · have hh := Nat.mul_le_mul_left (A000522 j) h
              rw [Nat.mul_comm (A000522 j) (j+1)] at hh
              omega
            · have ht : k+1 < T (d+1) := by
                by_contra! hh
                have := ip.2 (d+1) hh
                change d+1 ≤ d at this
                omega
              have hb := tbound (d+1) (by omega)
              have hm := bmono (show d ≤ j by omega)
              have hh : T (d+1) ≤ d * A000522 d := by
                rw [brec] at hb
                rw [Nat.add_mul, Nat.one_mul] at hb
                have hh := Nat.mul_le_mul_right (A000522 d) (show 1 ≤ d by omega)
                simp only [Nat.one_mul] at hh
                omega
              exact lt_of_lt_of_le ht (hh.trans (Nat.mul_le_mul_left _ hm)) |>.trans_le (by rw [Nat.mul_comm])
          have h := iq.1 j ((Nat.div_lt_iff_lt_mul hd).2 hmul)
          rw [eq]; omega
      · intro j hj
        by_cases h : j ≤ 2
        · have hpos : 0 < q := (Nat.le_div_iff_mul_le hd).2 (by simpa [d] using (arange (k+1)).1)
          have := (arange q).2 hpos
          rw [eq]; omega
        · obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
          have hi : 2 ≤ i := by omega
          have hmul : T i * d ≤ k+1 := by
            by_cases hh : d ≤ i+1
            · rw [trec i hi] at hj
              have hm := Nat.mul_le_mul_left (T i) hh
              rw [Nat.mul_comm (T i) (i+1)] at hm
              omega
            · have hb : A000522 (d-1) ≤ k+1 := by
                by_contra! hb
                have := ip.1 (d-1) hb
                change d ≤ d-1 at this
                omega
              have he : d-1 = (d-2)+1 := by omega
              rw [he, brec] at hb
              have ht := tbound (d-2) (by omega)
              have hm := tmono (show i ≤ d-2 by omega)
              have h₁ := Nat.mul_le_mul_right (T i) (show d ≤ (d-2+1)*2 by omega)
              have h₂ := Nat.mul_le_mul_left (d-2+1) (show 2*T i ≤ A000522 (d-2) by omega)
              rw [Nat.mul_comm (T i)]
              rw [Nat.mul_assoc] at h₁
              exact h₁.trans (h₂.trans (by omega))
          have := iq.2 i ((Nat.le_div_iff_mul_le hd).2 hmul)
          rw [eq]; omega
private theorem boundary (j : ℕ) : a (A000522 j) = j+1 := by
  induction j with
  | zero => simp [bzero, a]
  | succ j ih =>
    have hp := bpos j
    have hm : 1 ≤ (j+1)*A000522 j := Nat.mul_pos (by omega) hp
    obtain ⟨k,hk⟩ : ∃ k, (j+1)*A000522 j = k+1 := ⟨(j+1)*A000522 j-1, by omega⟩
    have hu := (both (k+1)).1 (j+1) (by rw [brec, hk]; omega)
    have ht : T (j+1) ≤ k+1 := by
      by_cases h : 2 ≤ j+1
      · have := tbound (j+1) h
        rw [brec, hk] at this
        omega
      · have : j = 0 := by omega
        subst j
        change 1 ≤ k+1
        omega
    have hl := (both (k+1)).2 (j+1) ht
    have hv : a (k+1) = j+1 := by omega
    rw [brec, hk, show k+1+1 = k+2 by rfl, a.eq_3, hv, ← hk, Nat.mul_div_cancel_left _ (by omega), ih]
theorem OMA.solution : OMA.R_oeis_a335925_R1.H1 := by
  intro n hn
  exact ⟨bpos _, (boundary (n-1)).trans (by omega)⟩
