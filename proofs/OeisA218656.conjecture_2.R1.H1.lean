import OMAReductions.R_OeisA218656_conjecture_2_R1

/-! Finite check of OeisA218656.conjecture_2.R1.H1: for each `1 ≤ n ≤ 1000` the kernel searches
`x < 31` with `1 ≤ x ≤ n` and `x^2 + (2n+1-x)^2` passing a trial-division primality test, and
`pr_sound` turns the Boolean certificate into `Nat.Prime`. -/

def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else prAux n f (d + 1)

def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n n 2

theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ f d, prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih _ h (fun m hm hlt => by
        by_cases h5 : m < d
        · exact hd m hm h5
        · have : m = d := by omega
          subst this; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  simp only [pr, Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 n 2 h.2 (by omega)

set_option maxHeartbeats 4000000 in
theorem charac (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1000) :
    ∃ x < 31, 1 ≤ x ∧ x ≤ n ∧ pr (x ^ 2 + (2 * n + 1 - x) ^ 2) = true := by
  interval_cases n <;> decide +kernel

theorem OMA.solution : OMA.R_OeisA218656_conjecture_2_R1.H1 := by
  intro n h1 h2
  obtain ⟨x, -, hx1, hx2, hp⟩ := charac n h1 h2
  exact ⟨x, hx1, hx2, pr_sound hp⟩
