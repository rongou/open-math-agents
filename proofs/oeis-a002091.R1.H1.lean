import OMAReductions.R_oeis_a002091_R1
import Mathlib

/-! Every odd `k` with `5 < k ≤ 300` is `2 p + q` with `p, q` prime: for each such `k` the
kernel searches `p ≤ k / 2` with a trial-division primality test whose soundness is proved. -/

namespace OMA.Helpers.A002091H1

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


/-- Some `p ≤ k / 2` has `p` and `k - 2 p` prime. -/
def ok (k : ℕ) : Bool := (List.range (k / 2 + 1)).any fun p => isP p && isP (k - 2 * p)

/-- All odd `k` in `(5, 300]` pass. -/
def allOk : Bool := (List.range 301).all fun k => !(k % 2 == 1 && 5 < k) || ok k

theorem allOk_true : allOk = true := by decide +kernel

end OMA.Helpers.A002091H1

open OMA.Helpers.A002091H1 in
theorem OMA.solution : OMA.R_oeis_a002091_R1.H1 := by
  intro k hk hodd h5
  have h := allOk_true
  unfold allOk at h
  rw [List.all_eq_true] at h
  have hk' := h k (List.mem_range.mpr (by omega))
  have hodd' : k % 2 = 1 := Nat.odd_iff.mp hodd
  have hc : (k % 2 == 1 && 5 < k) = true := by simp [hodd', h5]
  rw [hc] at hk'
  simp only [Bool.not_true, Bool.false_or] at hk'
  unfold ok at hk'
  rw [List.any_eq_true] at hk'
  obtain ⟨p, hp, hpq⟩ := hk'
  rw [Bool.and_eq_true] at hpq
  have hp' := List.mem_range.mp hp
  exact ⟨p, k - 2 * p, isP_sound p hpq.1, isP_sound _ hpq.2, by omega⟩
