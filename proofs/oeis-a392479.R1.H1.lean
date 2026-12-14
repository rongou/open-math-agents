import OMAReductions.R_oeis_a392479_R1
import Mathlib

/-! For `2 ≤ n ≤ 500` the kernel checks a certificate per `n`: either a proper divisor of `n`, or
primes `p, q` with `p ^ 3 = n + 2 q`. Primality uses a trial-division test whose soundness is
proved. -/

namespace OMA.Helpers.A392479H1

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


/-- Certificate `(p, q, d)` for `n`: `d > 0` is a proper divisor, otherwise `p ^ 3 = n + 2 q`. -/
def good (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  (Nat.blt 1 w.2.2 && Nat.blt w.2.2 n && Nat.beq (n % w.2.2) 0) ||
    (isP w.1 && isP w.2.1 && Nat.beq (w.1 * w.1 * w.1) (n + 2 * w.2.1))

/-- Certificates for `n = 2, ..., 500`. -/
def W : List (ℕ × ℕ × ℕ) := [(2, 3, 0), (5, 61, 0), (0, 0, 2), (3, 11, 0), (0, 0, 2), (5, 59, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 1093, 0), (0, 0, 2), (3, 7, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (3, 5, 0), (0, 0, 2), (5, 53, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (3, 2, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 157, 0), (0, 0, 2), (5, 47, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (11, 647, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 151, 0), (0, 0, 2), (5, 41, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (37, 25303, 0), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 3), (0, 0, 2), (31, 14869, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 1069, 0), (0, 0, 2), (23, 6053, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (5, 29, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 1063, 0), (0, 0, 2), (23, 6047, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 7), (0, 0, 2), (5, 23, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (421, 37309189, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 127, 0), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (11, 617, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (43, 39703, 0), (0, 0, 2), (5, 11, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (61, 113437, 0), (0, 0, 2), (23, 6029, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (19, 3373, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 11), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (17, 2393, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 1033, 0), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 103, 0), (0, 0, 2), (113, 721379, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 11), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 97, 0), (0, 0, 2), (17, 2381, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (11, 587, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 7), (0, 0, 2), (29, 12113, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (37, 25243, 0), (0, 0, 2), (0, 0, 13), (0, 0, 2), (0, 0, 3), (0, 0, 2), (19, 3343, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 1009, 0), (0, 0, 2), (347, 20890871, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 11), (0, 0, 2), (0, 0, 3), (0, 0, 2), (73, 194413, 0), (0, 0, 2), (11, 569, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 73, 0), (0, 0, 2), (17, 2357, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 11), (0, 0, 2), (17, 2351, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 13), (0, 0, 2), (113, 721337, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (97, 456223, 0), (0, 0, 2), (47, 51797, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (19, 3313, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (61, 113371, 0), (0, 0, 2), (83, 285773, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 13), (0, 0, 2), (0, 0, 3), (0, 0, 2), (193, 3594403, 0), (0, 0, 2), (0, 0, 11), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 43, 0), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 967, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 37, 0), (0, 0, 2), (89, 352349, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (59, 102551, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 31, 0), (0, 0, 2), (41, 34319, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 17), (0, 0, 2), (0, 0, 3), (0, 0, 2), (43, 39607, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 13), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (29, 12041, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (37, 25171, 0), (0, 0, 2), (11, 509, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (7, 13, 0), (0, 0, 2), (0, 0, 11), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 17), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 7), (0, 0, 2), (113, 721283, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (7, 3, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 11), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 3), (0, 0, 2), (37, 25153, 0), (0, 0, 2), (11, 491, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (19, 3253, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 919, 0), (0, 0, 2), (0, 0, 19), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (17, 2273, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 7), (0, 0, 2), (11, 479, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 13), (0, 0, 2), (17, 2267, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 907, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (367, 24715237, 0), (0, 0, 2), (0, 0, 17), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (11, 467, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (19, 3229, 0), (0, 0, 2), (0, 0, 13), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 11), (0, 0, 2), (11, 461, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (37, 25117, 0), (0, 0, 2), (419, 36779819, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 883, 0), (0, 0, 2), (11, 449, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 19), (0, 0, 2), (17, 2237, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 877, 0), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (223, 5544559, 0), (0, 0, 2), (0, 0, 11), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (47, 51683, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (67, 150151, 0), (0, 0, 2), (269, 9732323, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (349, 21254041, 0), (0, 0, 2), (0, 0, 7), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 11), (0, 0, 2), (0, 0, 5), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 859, 0), (0, 0, 2), (0, 0, 13), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 5), (0, 0, 2), (17, 2213, 0), (0, 0, 2), (0, 0, 3), (0, 0, 2), (13, 853, 0), (0, 0, 2), (0, 0, 17), (0, 0, 2), (0, 0, 3), (0, 0, 2), (0, 0, 7), (0, 0, 2), (17, 2207, 0), (0, 0, 2)]

/-- `okW L s` checks `n = s + 1, s + 2, ...` against the certificates in `L`. -/
def okW (L : List (ℕ × ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ ih s => good (s + 1) w && ih (s + 1)) L

theorem okW_sound : ∀ L s, okW L s = true → ∀ n, s < n → n ≤ s + L.length →
    ∃ w, good n w = true := by
  intro L
  induction L with
  | nil => intro s _ n h1 h2; simp at h2; omega
  | cons w L ih =>
    intro s hw n h1 h2
    have hw' : (good (s + 1) w && okW L (s + 1)) = true := hw
    rw [Bool.and_eq_true] at hw'
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h | hlt
    · subst h; exact ⟨w, hw'.1⟩
    · exact ih (s + 1) hw'.2 n (by omega) (by simp at h2; omega)

theorem okW_true : okW W 1 = true := by decide +kernel

theorem W_length : W.length = 499 := by decide +kernel

end OMA.Helpers.A392479H1

open OMA.Helpers.A392479H1 in
theorem OMA.solution : OMA.R_oeis_a392479_R1.H1 := by
  intro r h500 hr
  have h2 := hr.two_le
  obtain ⟨w, hw⟩ := okW_sound W 1 okW_true r (by omega) (by rw [W_length]; omega)
  unfold good at hw
  rcases Bool.or_eq_true _ _ |>.mp hw with h | h
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hd : w.2.2 ∣ r := Nat.dvd_of_mod_eq_zero h3
    rcases (Nat.dvd_prime hr).mp hd with e | e <;> omega
  · simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨hp, hq⟩, he⟩ := h
    refine ⟨w.1, w.2.1, isP_sound _ hp, isP_sound _ hq, ?_⟩
    have he' : ((w.1 * w.1 * w.1 : ℕ) : ℤ) = ((r + 2 * w.2.1 : ℕ) : ℤ) := by rw [he]
    push_cast at he'
    linear_combination -he'
