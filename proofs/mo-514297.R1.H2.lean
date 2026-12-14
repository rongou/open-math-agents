import OMAReductions.R_mo_514297_R1

-- Credit: @sashaMSU
-- A fourth power is 0 or 1 modulo 5, and the zero case detects divisibility.
private theorem fourth_mod_five (n : ℕ) :
    (n % 5 = 0 ∧ n ^ 4 % 5 = 0) ∨ n ^ 4 % 5 = 1 := by
  rw [Nat.pow_mod]
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> rw [h] <;> decide

theorem OMA.solution : OMA.R_mo_514297_R1.H2 := by
  intro a b c
  induction c using Nat.strong_induction_on generalizing a b with
  | h c ih =>
    intro hc heq
    have hm := congrArg (fun x : ℕ => x % 5) heq
    change (a ^ 4 + b ^ 4) % 5 = 3 * c ^ 4 % 5 at hm
    rw [Nat.add_mod, Nat.mul_mod] at hm
    have ha := fourth_mod_five a
    have hb := fourth_mod_five b
    have hd := fourth_mod_five c
    have h : a % 5 = 0 ∧ b % 5 = 0 ∧ c % 5 = 0 := by omega
    obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero h.1
    obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero h.2.1
    obtain ⟨w, rfl⟩ := Nat.dvd_of_mod_eq_zero h.2.2
    -- Cancel 5^4 and obtain the same equation at a smaller positive w.
    apply ih w (by omega) u v (by omega)
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 ^ 4 by decide)
    calc
      5 ^ 4 * (u ^ 4 + v ^ 4) = (5*u)^4 + (5*v)^4 := by ring
      _ = 3 * (5*w)^4 := heq
      _ = 5 ^ 4 * (3 * w ^ 4) := by ring
