import OMAReductions.R_oeis_a085450_R1
import Mathlib

/-!
# oeis-a085450.R1.H1

The first 25 primes are listed and identified with `Nat.nth Nat.Prime` (each is prime and has
the right number of primes below it, by a trial-division test proved equal to `Nat.Prime`).
The sums for n = 1, 2, 3 are then evaluated: 874 = 23 * 38, 24966 = 19 * 1314 and
4696450 = 25 * 187858.
-/

namespace A085450H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def cr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cr a d + if ptest (a+d) then 1 else 0

lemma count_eq (a d : ℕ) : Nat.count Nat.Prime (a+d) = Nat.count Nat.Prime a + cr a d := by
  induction d with
  | zero => simp [cr]
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih, cr, add_assoc]
    congr 2
    by_cases h : Nat.Prime (a+d)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (a+d) = false := by
        cases e : ptest (a+d)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97]

set_option maxRecDepth 100000 in
lemma tab : ∀ k, k < 25 → ptest (P.getD k 0) = true ∧ cr 0 (P.getD k 0) = k := by
  decide +kernel

lemma nthP (k : ℕ) (hk : k < 25) : Nat.nth Nat.Prime k = P.getD k 0 := by
  obtain ⟨h1, h2⟩ := tab k hk
  have hp := (ptest_iff _).mp h1
  have hc : Nat.count Nat.Prime (P.getD k 0) = k := by
    have := count_eq 0 (P.getD k 0)
    rw [zero_add, Nat.count_zero, zero_add, h2] at this
    exact this
  have h3 := Nat.nth_count hp
  rwa [hc] at h3

lemma pr_eq (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 25) :
    OMA.S_oeis_a085450.pr k = P.getD (k - 1) 0 := by
  unfold OMA.S_oeis_a085450.pr
  exact nthP (k - 1) (by omega)

lemma sum_eq (m n : ℕ) (hm : m ≤ 25) :
    ∑ k ∈ Finset.Icc 1 m, OMA.S_oeis_a085450.pr k ^ n =
      ∑ k ∈ Finset.Icc 1 m, (P.getD (k - 1) 0) ^ n := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [pr_eq k hk.1 (by omega)]

set_option maxRecDepth 100000 in
lemma c1 : 23 ∣ ∑ k ∈ Finset.Icc 1 23, (P.getD (k - 1) 0) ^ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma c2 : 19 ∣ ∑ k ∈ Finset.Icc 1 19, (P.getD (k - 1) 0) ^ 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma c3 : 25 ∣ ∑ k ∈ Finset.Icc 1 25, (P.getD (k - 1) 0) ^ 3 := by
  decide +kernel

end A085450H1

theorem OMA.solution : OMA.R_oeis_a085450_R1.H1 := by
  intro n h1 h3
  interval_cases n
  · exact ⟨23, by norm_num, by rw [A085450H1.sum_eq 23 1 (by norm_num)]; exact A085450H1.c1⟩
  · exact ⟨19, by norm_num, by rw [A085450H1.sum_eq 19 2 (by norm_num)]; exact A085450H1.c2⟩
  · exact ⟨25, by norm_num, by rw [A085450H1.sum_eq 25 3 (by norm_num)]; exact A085450H1.c3⟩
