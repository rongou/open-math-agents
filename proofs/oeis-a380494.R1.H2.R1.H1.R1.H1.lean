import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1

namespace OMA.A380494Calc
open OMA.S_oeis_a380494

def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => n % 10 + ds f (n / 10)

theorem ds_eq : ∀ f n, n ≤ f → ds f n = (Nat.digits 10 n).sum := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [ds]
  | succ f ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [ds, ih 0 (Nat.zero_le _)]
    · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]
      simp only [ds]
      rw [ih (n / 10) (by omega)]

def search (d : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | f+1, m => if m ∈ l then search d l f (m + d) else m

def dh (l : List ℕ) : ℕ := ds (l.headD 0) (l.headD 0) + 1

def nextC (l : List ℕ) : ℕ := search (dh l) l (l.length + 1) (dh l)

def termsC : ℕ → List ℕ
  | 0 => [1]
  | k+1 => nextC (termsC k) :: termsC k

theorem next_eq (l : List ℕ) (m : ℕ) (h1 : 0 < m) (h2 : m ∉ l) (h3 : dh l ∣ m)
    (h4 : ∀ x < m, 0 < x → x ∉ l → ¬ dh l ∣ x) : next l = m := by
  have hd : dh l = (Nat.digits 10 (l.headD 0)).sum + 1 := by
    simp only [dh]
    rw [ds_eq _ _ le_rfl]
  rw [hd] at h3 h4
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨h1, h2, h3⟩
  · refine le_of_not_gt fun hlt => ?_
    have hmem := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ ((Nat.digits 10 (l.headD 0)).sum + 1) ∣ m}) ⟨m, h1, h2, h3⟩
    rw [Set.mem_setOf_eq] at hmem
    obtain ⟨a1, a2, a3⟩ := hmem
    exact h4 _ hlt a1 a2 a3

theorem check : ∀ k < 67, 0 < nextC (termsC k) ∧ nextC (termsC k) ∉ termsC k ∧
    dh (termsC k) ∣ nextC (termsC k) ∧
    ∀ x < nextC (termsC k), 0 < x → x ∉ termsC k → ¬ dh (termsC k) ∣ x := by
  decide +kernel

theorem terms_eq : ∀ k, k ≤ 67 → terms k = termsC k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    obtain ⟨c1, c2, c3, c4⟩ := check k (by omega)
    rw [terms, ih (by omega), next_eq _ _ c1 c2 c3 c4]
    rfl

theorem a_eq (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 67) :
    a n = (termsC n).reverse.getD (n-1) 0 := by
  rw [a, if_neg (by omega), terms_eq n h2]

theorem tab : a 2 = 2 ∧ a 3 = 3 ∧ a 5 = 5 ∧ a 7 = 7 ∧ a 20 = 11 ∧ a 28 = 13 ∧
    a 52 = 17 ∧ a 67 = 19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a_eq 2 (by norm_num) (by norm_num)]; decide +kernel
  · rw [a_eq 3 (by norm_num) (by norm_num)]; decide +kernel
  · rw [a_eq 5 (by norm_num) (by norm_num)]; decide +kernel
  · rw [a_eq 7 (by norm_num) (by norm_num)]; decide +kernel
  · rw [a_eq 20 (by norm_num) (by norm_num)]; decide +kernel
  · rw [a_eq 28 (by norm_num) (by norm_num)]; decide +kernel
  · rw [a_eq 52 (by norm_num) (by norm_num)]; decide +kernel
  · rw [a_eq 67 (by norm_num) (by norm_num)]; decide +kernel

end OMA.A380494Calc

theorem OMA.solution : OMA.R_oeis_a380494_R1_H2_R1_H1_R1.H1 := by
  obtain ⟨h2, h3, h5, h7, h11, h13, h17, h19⟩ := OMA.A380494Calc.tab
  dsimp only [OMA.R_oeis_a380494_R1_H2_R1_H1_R1.H1]
  refine ⟨fun p hp hpr => ?_, fun p q hp hq hpq hq19 => ?_⟩
  · interval_cases p <;> first | (norm_num at hpr; done) | simp [h2, h3, h5, h7, h11, h13, h17, h19]
  · interval_cases q <;> interval_cases p <;> first | (norm_num at hp; done) | (norm_num at hq; done) | norm_num
