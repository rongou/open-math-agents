import OMAReductions.R_oeis_a261303_R1

-- Step oeis-a261303.R1.H1: hypothesis H1 of reduction oeis-a261303.R1
-- Credit: @markgoho
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 3000 → a n = 0 → (3 * n + 2).Prime
--
-- Method: walk the recurrence once from n = 3 (a 3 = 8) to n = 3000, carrying the current value,
-- and check that it vanishes only at n = 5, 23, 89, 337, 1335. For these 3n+2 is
-- 17, 71, 269, 1013, 4007, all prime.

namespace OMA.A261303H1

open OMA.S_oeis_a261303

/-- Walk `f` steps from index `n` with current value `v`; zeros are allowed only at five indices. -/
def chk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, v =>
      (v != 0 || n == 5 || n == 23 || n == 89 || n == 337 || n == 1335) &&
        chk f (n + 1) (Int.natAbs ((v : ℤ) - (Nat.gcd v (3 * n + 2) : ℤ)))

lemma a_succ (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (3 * n + 2) : ℤ)) := by
  rw [a, if_neg (by omega)]

lemma chk_sound : ∀ f n : ℕ, 1 ≤ n → chk f n (a n) = true →
    ∀ m : ℕ, n ≤ m → m < n + f → a m = 0 →
      m = 5 ∨ m = 23 ∨ m = 89 ∨ m = 337 ∨ m = 1335 := by
  intro f
  induction f with
  | zero => intro n _ _ m h1 h2; omega
  | succ f ih =>
    intro n hn hc m h1 h2 hm
    rw [chk, Bool.and_eq_true] at hc
    obtain ⟨hc1, hc2⟩ := hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have := hc1; simp [hm] at this; omega
    · rw [← a_succ n hn] at hc2
      exact ih (n + 1) (by omega) hc2 m (by omega) (by omega) hm

end OMA.A261303H1

open OMA.A261303H1 OMA.S_oeis_a261303

theorem OMA.solution : OMA.R_oeis_a261303_R1.H1 := by
  intro n hn hn' h0
  have h3 : a 3 = 8 := by decide
  have hc : chk 2998 3 (a 3) = true := by rw [h3]; decide +kernel
  rcases chk_sound 2998 3 (by norm_num) hc n (by omega) (by omega) h0 with
    rfl | rfl | rfl | rfl | rfl <;> norm_num
