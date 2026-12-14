import OMAReductions.R_oeis_a261308_R1
import Mathlib

/-! The kernel walks the sequence `a 1, ..., a 3000` (the recursion of A261308) and, at each zero
`a n = 0`, checks that `8 n + 7` passes a trial-division primality test whose soundness is
proved. The zeros up to 3000 are at `n = 2, 20, 188, 1682`. -/

namespace OMA.Helpers.A261308H1

/-- Trial division by `d, d + 2, d + 4, ...` with fuel `f`; `true` means no divisor was found
below the square root. -/
def td (n f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (ih (d + 2)))) f

/-- A kernel-friendly primality test. -/
def isP (n : ℕ) : Bool := Nat.beq n 2 || (Nat.ble 2 n && !Nat.beq (n % 2) 0 && td n n 3)

theorem td_zero (n d : ℕ) : td n 0 d = false := rfl

theorem td_succ (n f d : ℕ) : td n (f + 1) d =
    cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (td n f (d + 2))) := rfl

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro e
  rw [e, Nat.beq_refl] at h
  exact Bool.noConfusion h

theorem blt_false_of_not {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hc) h

theorem td_sound (n : ℕ) : ∀ f d, td n f d = true →
    ∀ m, d ≤ m → m * m ≤ n → m % 2 = d % 2 → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [td_zero] at h
  | succ f ih =>
    intro d h m hdm hmm hpar hdvd
    rw [td_succ] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [blt_false_of_not h1] at h
      by_cases h2 : n % d = 0
      · have hb2 : Nat.beq (n % d) 0 = true := by rw [h2]; rfl
        rw [hb2] at h
        exact Bool.noConfusion h
      · rw [beq_false_of_ne h2] at h
        simp only [cond_false] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 2) h m (by omega) hmm (by omega) hdvd

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨h2, hodd⟩, htd⟩
  · have : n = 2 := Nat.eq_of_beq_eq_true h
    subst this
    exact Nat.prime_two
  · have h2' : 2 ≤ n := Nat.le_of_ble_eq_true h2
    have hodd' : n % 2 ≠ 0 := ne_of_beq_false hodd
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2', fun m hm hms hdvd => ?_⟩
    rw [Nat.le_sqrt] at hms
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact hodd' (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero he).trans hdvd))
    · have hm3 : 3 ≤ m := by omega
      exact td_sound n n 3 htd m hm3 hms (by omega) hdvd


/-- One step of the recursion. -/
def nxt (n v : ℕ) : ℕ := Int.natAbs ((v : ℤ) - (Nat.gcd v (8 * n + 7) : ℤ))

/-- `walk f n v` checks the indices `n, ..., n + f - 1`, starting from the value `v` at `n`. -/
def walk (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih n v => (!(Nat.beq v 0) || isP (8 * n + 7)) && ih (n + 1) (nxt n v)) f

theorem walk_succ (f n v : ℕ) : walk (f + 1) n v =
    ((!(Nat.beq v 0) || isP (8 * n + 7)) && walk f (n + 1) (nxt n v)) := rfl

theorem a_succ (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a261308.a (n + 1) = nxt n (OMA.S_oeis_a261308.a n) := by
  rw [OMA.S_oeis_a261308.a, if_neg (by omega)]
  rfl

theorem walk_sound : ∀ f n v, walk f n v = true → v = OMA.S_oeis_a261308.a n → 1 ≤ n →
    ∀ m, n ≤ m → m < n + f → OMA.S_oeis_a261308.a m = 0 → (8 * m + 7).Prime := by
  intro f
  induction f with
  | zero => intro n v _ _ _ m h1 h2; omega
  | succ f ih =>
    intro n v hw hv hn m h1 h2 hz
    rw [walk_succ, Bool.and_eq_true] at hw
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rw [← hv] at hz
      subst hz
      have : (!(Nat.beq 0 0) || isP (8 * n + 7)) = isP (8 * n + 7) := rfl
      rw [this] at hw
      exact isP_sound _ hw.1
    · exact ih (n + 1) _ hw.2 (by rw [a_succ n hn, hv]) (by omega) m (by omega) (by omega) hz

theorem walk_true : walk 3000 1 1 = true := by decide +kernel

end OMA.Helpers.A261308H1

open OMA.Helpers.A261308H1 in
theorem OMA.solution : OMA.R_oeis_a261308_R1.H1 := by
  intro n h1 h2 hz
  exact walk_sound 3000 1 1 walk_true (by rfl) le_rfl n h1 (by omega) hz
