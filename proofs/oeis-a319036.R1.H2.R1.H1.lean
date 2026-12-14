import OMAReductions.R_oeis_a319036_R1_H2_R1

/-! Congruence certificates for the two neighbors of 2·3^(12n+6). Each
divisor is smaller than both neighbors, including at n = 0. -/

private theorem residue_of_class {n d r q u : ℕ} (hr : n % d = r)
    (period : 3^(12*d) ≡ 1 [MOD q]) (base : 2*3^(12*r+6) ≡ u [MOD q]) :
    2*3^(12*n+6) ≡ u [MOD q] := by
  have h := Nat.mod_add_div n d
  have hform : n = d*(n/d)+r := by omega
  have expForm : 12*n+6 = 12*d*(n/d) + (12*r+6) := by
    calc
      12*n+6 = 12*(d*(n/d)+r)+6 := congrArg (fun k => 12*k+6) hform
      _ = _ := by ring
  rw [expForm, pow_add, pow_mul]
  apply Nat.ModEq.trans _ base
  simpa using (((period.pow (n/d)).mul_right (3^(12*r+6))).mul_left 2)

private theorem composite_minus {v q : ℕ} (hq : 1 < q) (hlt : q < v-1)
    (hr : v % q = 1) : ¬ (v-1).Prime := by
  intro hp
  have h := Nat.mod_add_div v q
  have hd : q ∣ v-1 := ⟨v/q, by omega⟩
  have := hp.eq_one_or_self_of_dvd q hd
  omega

private theorem composite_plus {v q : ℕ} (hq : 1 < q) (hlt : q < v+1)
    (hr : v % q = q-1) : ¬ (v+1).Prime := by
  intro hp
  have h := Nat.mod_add_div v q
  have hd : q ∣ v+1 := ⟨v/q+1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
  have := hp.eq_one_or_self_of_dvd q hd
  omega

theorem OMA.solution : OMA.R_oeis_a319036_R1_H2_R1.H1 := by
  intro n residue primes
  have hpow : (3 : ℕ)^6 ≤ 3^(12*n+6) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
  norm_num at hpow
  rcases residue with h | h | h | h | h | h
  · have h4 : n%4 = 1 ∨ n%4 = 3 := by
      have h2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)
      omega
    rcases h4 with h4 | h4
    · exact composite_minus (q := 17) (by decide) (by omega)
        (residue_of_class (u := 1) h4 (by decide) (by decide)) primes.1
    · exact composite_plus (q := 17) (by decide) (by omega)
        (residue_of_class (u := 16) h4 (by decide) (by decide)) primes.2
  · exact composite_minus (q := 31) (by decide) (by omega)
      (residue_of_class (u := 1) h (by decide) (by decide)) primes.1
  · exact composite_plus (q := 11) (by decide) (by omega)
      (residue_of_class (u := 10) h (by decide) (by decide)) primes.2
  · exact composite_plus (q := 43) (by decide) (by omega)
      (residue_of_class (u := 42) h (by decide) (by decide)) primes.2
  · exact composite_minus (q := 23) (by decide) (by omega)
      (residue_of_class (u := 1) h (by decide) (by decide)) primes.1
  · exact composite_minus (q := 127) (by decide) (by omega)
      (residue_of_class (u := 1) h (by decide) (by decide)) primes.1
