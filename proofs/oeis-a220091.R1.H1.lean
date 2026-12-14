import OMAReductions.R_oeis_a220091_R1
import Mathlib

namespace A220091W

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


def T : List ℕ := [17, 3, 5, 7, 397, 593, 23, 3, 5, 7, 3, 3, 5, 3, 5, 7, 313, 3, 5, 7, 17, 23, 3, 5, 7, 3, 5, 7, 3, 5, 7, 373, 17, 47, 397, 17, 103, 907, 23, 47, 3, 5, 7, 103, 47, 107, 103, 3, 5, 7, 3, 5, 3, 5, 7, 313, 3, 5, 7, 17, 23, 103, 3, 5, 7, 107, 23, 103, 137, 17, 283, 3, 5, 7, 47, 103, 3, 3, 5, 7, 107, 23, 3, 3, 5, 3, 5, 7, 3, 5, 7, 373, 17, 23, 577, 17, 313, 103, 3, 5, 7]

def ok (n q : ℕ) : Bool :=
  ptest q && ptest (6 * q - 1) && ptest (6 * q + 1) && decide (q < n - q) && ptest (n - q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_ok : (List.range 101).all (fun i => ok (8070 + 2 * i) (T.getD i 0)) = true := by
  decide +kernel

end A220091W

theorem OMA.solution : OMA.R_oeis_a220091_R1.H1 := by
  intro n hn h
  rcases h with ⟨⟨k, hk⟩, h1⟩ | ⟨⟨k, hk⟩, h1⟩
  · have := A220091W.all_ok
    rw [List.all_eq_true] at this
    have h := this (k - 4035) (List.mem_range.mpr (by omega))
    rw [show 8070 + 2 * (k - 4035) = n by omega] at h
    simp only [A220091W.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hq, hq1⟩, hq2⟩, hlt⟩, hp⟩ := h
    refine ⟨n - A220091W.T.getD (k - 4035) 0, A220091W.T.getD (k - 4035) 0,
      (A220091W.ptest_iff _).mp hp, (A220091W.ptest_iff _).mp hq, by omega,
      (A220091W.ptest_iff _).mp hq1, (A220091W.ptest_iff _).mp hq2, ?_⟩
    have : n % 2 = 0 := by omega
    rw [this]
    omega
  · omega
