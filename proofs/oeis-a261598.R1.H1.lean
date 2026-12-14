import OMAReductions.R_oeis_a261598_R1
import Mathlib

/-! For `3329 < n ≤ 8000` the base-60 digits of `F(n)` contain a zero, so their product vanishes.
The kernel walks the pairs `(F(n), F(n+1))` from `n = 0` and, for each `n` in the range, finds a
zero digit by repeated division by 60. -/

namespace OMA.Helpers.A261598H1

/-- Some base-60 digit of `v` (fuel `f`) is zero. -/
def hz (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih v => cond (Nat.beq v 0) false (cond (Nat.beq (v % 60) 0) true (ih (v / 60)))) f

theorem hz_sound : ∀ f v, hz f v = true → 0 ∈ Nat.digits 60 v := by
  intro f
  induction f with
  | zero => intro v h; exact absurd h (by simp [hz])
  | succ f ih =>
    intro v h
    have h' : cond (Nat.beq v 0) false (cond (Nat.beq (v % 60) 0) true (hz f (v / 60))) = true := h
    have hv : v ≠ 0 := by
      intro hv0; subst hv0; simp at h'
    have hb : Nat.beq v 0 = false := by
      rw [Bool.eq_false_iff]; intro hb; simp only [Nat.beq_eq] at hb; exact hv hb
    rw [hb, cond_false] at h'
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hv)]
    cases hm : Nat.beq (v % 60) 0
    · rw [hm, cond_false] at h'
      exact List.mem_cons_of_mem _ (ih _ h')
    · simp only [Nat.beq_eq] at hm
      rw [hm]
      exact List.mem_cons_self

/-- Walk `n, n + 1, ..., n + k - 1` with `(a, b) = (F n, F (n + 1))`, checking `n > 3329`. -/
def walk (k : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun _ ih n a b => (Nat.ble n 3329 || hz 2000 a) && ih (n + 1) b (a + b)) k

theorem walk_sound : ∀ k n, walk k n (Nat.fib n) (Nat.fib (n + 1)) = true →
    ∀ m, n ≤ m → m < n + k → 3329 < m → 0 ∈ Nat.digits 60 (Nat.fib m) := by
  intro k
  induction k with
  | zero => intro n _ m h1 h2; omega
  | succ k ih =>
    intro n hw m h1 h2 h3
    have hw' : ((Nat.ble n 3329 || hz 2000 (Nat.fib n)) &&
        walk k (n + 1) (Nat.fib (n + 1)) (Nat.fib n + Nat.fib (n + 1))) = true := hw
    rw [Bool.and_eq_true] at hw'
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hb : Nat.ble n 3329 = false := by
        rw [Bool.eq_false_iff]; intro hb; simp only [Nat.ble_eq] at hb; omega
      rw [hb, Bool.false_or] at hw'
      exact hz_sound _ _ hw'.1
    · have e : Nat.fib n + Nat.fib (n + 1) = Nat.fib (n + 1 + 1) := (Nat.fib_add_two).symm
      rw [e] at hw'
      exact ih (n + 1) hw'.2 m (by omega) (by omega) h3

theorem walk_true : walk 8001 0 (Nat.fib 0) (Nat.fib 1) = true := by
  rw [Nat.fib_zero, Nat.fib_one]
  decide +kernel

end OMA.Helpers.A261598H1

open OMA.Helpers.A261598H1 in
theorem OMA.solution : OMA.R_oeis_a261598_R1.H1 := by
  intro n h1 h2
  unfold OMA.S_oeis_a261598.digitProduct
  simp only
  split_ifs with h0
  · rfl
  · exact List.prod_eq_zero (walk_sound 8001 0 walk_true n (by omega) (by omega) h1)
