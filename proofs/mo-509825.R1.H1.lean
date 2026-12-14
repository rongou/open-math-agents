import OMAReductions.R_mo_509825_R1

/-!
Proof of `mo-509825.R1.H1`: for `2 < n ≤ 1000` take `a = 1` and search `b ∈ [2, 91]` with
`n + b` and `b n + 1` prime. The search and the primality tests (wheel trial division, proved
sound via `Nat.minFac`) are evaluated by the kernel.
-/

namespace OMA.F1MO509825

/-- Wheel trial division: in the block at `b` (a multiple of `30`) test the divisors
`b + 7, b + 11, b + 13, b + 17, b + 19, b + 23, b + 29, b + 31`; `true` only if the search
reaches `(b + 7)² > n` within the fuel. -/
def tw (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih b => n < (b + 7) * (b + 7) ||
      (n % (b + 7) != 0 && n % (b + 11) != 0 && n % (b + 13) != 0 && n % (b + 17) != 0 &&
        n % (b + 19) != 0 && n % (b + 23) != 0 && n % (b + 29) != 0 && n % (b + 31) != 0 &&
        ih (b + 30)))

theorem tw_succ (n f b : ℕ) : tw n (f + 1) b = (n < (b + 7) * (b + 7) ||
      (n % (b + 7) != 0 && n % (b + 11) != 0 && n % (b + 13) != 0 && n % (b + 17) != 0 &&
        n % (b + 19) != 0 && n % (b + 23) != 0 && n % (b + 29) != 0 && n % (b + 31) != 0 &&
        tw n f (b + 30))) := rfl

theorem tw_sound (n : ℕ) : ∀ f b, b % 30 = 0 → tw n f b = true →
    ∀ m, b + 7 ≤ m → m % 2 = 1 → m % 3 ≠ 0 → m % 5 ≠ 0 → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro b _ h
    change false = true at h
    exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro b hb h m hbm h2 h3 h5 hmm hdvd
    rw [tw_succ] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    have hmod := Nat.mod_eq_zero_of_dvd hdvd
    rcases h with h | ⟨⟨⟨⟨⟨⟨⟨⟨e7, e11⟩, e13⟩, e17⟩, e19⟩, e23⟩, e29⟩, e31⟩, hr⟩
    · have : (b + 7) * (b + 7) ≤ m * m := Nat.mul_le_mul hbm hbm
      omega
    · rcases Nat.lt_or_ge m (b + 37) with hlt | hge
      · obtain ⟨t, rfl⟩ : ∃ t, m = b + t := ⟨m - b, by omega⟩
        have ht2 : t % 2 = 1 := by omega
        have ht3 : t % 3 ≠ 0 := by omega
        have ht5 : t % 5 ≠ 0 := by omega
        have ht7 : 7 ≤ t := by omega
        have ht37 : t < 37 := by omega
        clear hr hmm hdvd ih
        interval_cases t <;> omega
      · exact ih (b + 30) (by omega) hr m (by omega) h2 h3 h5 hmm hdvd

/-- Primality test by wheel trial division (enough below `31657²`; used here below `30000`). -/
def isP (m : ℕ) : Bool :=
  m == 2 || (m == 3 || (m == 5 ||
    (decide (2 ≤ m) && m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && tw m 12 0)))

theorem isP_sound (m : ℕ) (h : isP m = true) : m.Prime := by
  unfold isP at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h
  rcases h with rfl | rfl | rfl | ⟨⟨⟨⟨h2, n2⟩, n3⟩, n5⟩, hg⟩
  · norm_num
  · norm_num
  · norm_num
  by_contra hnp
  have hmp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hle := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd := Nat.minFac_dvd m
  have m2 : m.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with e | e
    · rw [e] at hdvd; omega
    · exact e
  have m3 : m.minFac % 3 ≠ 0 := by
    intro e
    have h3 : 3 ∣ m := (Nat.dvd_of_mod_eq_zero e).trans hdvd
    omega
  have m5 : m.minFac % 5 ≠ 0 := by
    intro e
    have h5 : 5 ∣ m := (Nat.dvd_of_mod_eq_zero e).trans hdvd
    omega
  have m7 : 7 ≤ m.minFac := by
    have := hmp.two_le
    rcases (by omega : m.minFac = 2 ∨ m.minFac = 3 ∨ m.minFac = 4 ∨ m.minFac = 5 ∨
      m.minFac = 6 ∨ 7 ≤ m.minFac) with e | e | e | e | e | e <;> omega
  exact tw_sound m 12 0 rfl hg m.minFac (by omega) m2 m3 m5 (by rw [pow_two] at hle; exact hle)
    hdvd

/-- Search `b ∈ [2, 91]` with `n + b` and `b n + 1` prime (the witness `a = 1`). -/
def findB (n : ℕ) : Bool :=
  (List.range 92).any (fun b => decide (2 ≤ b) && decide (b < n) && isP (1 * n + b) &&
    isP (b * n + 1))

set_option maxHeartbeats 4000000 in
theorem allN : ∀ n, n < 1001 → 2 < n → findB n = true := by
  decide +kernel

theorem H1_holds : ∀ n : ℕ, 2 < n → n ≤ 1000 → ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧
    (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime := by
  intro n h2 h1000
  have h := allN n (by omega) h2
  unfold findB at h
  rw [List.any_eq_true] at h
  obtain ⟨b, -, hb⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨hb2, hbn⟩, hp1⟩, hp2⟩ := hb
  refine ⟨1, b, one_pos, by omega, by omega, hbn, ?_, isP_sound _ hp1, isP_sound _ hp2⟩
  intro heq
  simp only [Prod.mk.injEq] at heq
  omega

end OMA.F1MO509825

theorem OMA.solution : OMA.R_mo_509825_R1.H1 := OMA.F1MO509825.H1_holds
