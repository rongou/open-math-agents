import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3

-- The order calculation adapts the argument of @joshuadc11 and @cole-dexter.
private lemma prime_pow_add_one_dvd_pow2 {a q : ℕ} (ha : 0 < a) (h4 : 4 ∣ a)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ a + 1) : 8 ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hmod : (2 ^ a + 1) % 2 = 1 := by
      have : 2 ^ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 ha.ne')
      omega
    omega
  obtain ⟨u,hu⟩ := h4
  let s : ℕ := 2
  have hu' : a = 2 ^ s * u := by simpa [s] using hu
  have : Fact q.Prime := ⟨hq⟩
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    exact hq2 this
  let x : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ u) (pow_ne_zero u h2q)
  have hpow_neg1 : x ^ (2 ^ s) = -1 := by
    ext
    simp only [x, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
    rw [← pow_mul, mul_comm u (2 ^ s), ← hu']
    have hcast : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hneg1 : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h
    have hval : (-1 : ZMod q) = 1 := congrArg Units.val h
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -hval
      simpa [one_add_one_eq_two] using this
    exact h2q h2z
  have hpow_ne1 : x ^ (2 ^ s) ≠ 1 := by rw [hpow_neg1]; exact hneg1
  have hpow_eq1 : x ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow_neg1]
    norm_num
  have hord : orderOf x = 2 ^ (s + 1) := orderOf_eq_prime_pow hpow_ne1 hpow_eq1
  have hdvd_card : orderOf x ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdvd_card
  exact hdvd_card

private lemma pow_mod3_of_mod3_eq1 {p k : ℕ} (hp : p % 3 = 1) : p ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hp]

private lemma pow_mod3_of_mod3_eq2_even {p k : ℕ} (hp : p % 3 = 2) (hk : Even k) : p ^ k % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => norm_num
  | succ j ih =>
    have hexp : j + 1 + (j + 1) = (j + j) + 2 := by omega
    have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
    rw [hexp, pow_add, Nat.mul_mod, ih, hsq]

private lemma prod_mod3_eq1 {T : Finset ℕ} {g : ℕ → ℕ} (hg : ∀ x ∈ T, g x % 3 = 1) :
    (∏ x ∈ T, g x) % 3 = 1 := by
  induction T using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hg a (Finset.mem_insert_self a s),
      ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R3.H1 := by
  intro a ha h4
  have heven : Even a := by
    obtain ⟨k, hk⟩ := h4
    exact ⟨2 * k, by omega⟩
  let M := 2 ^ a + 1
  have hM_mod3 : M % 3 = 2 := by
    have h2a : 2 ^ a % 3 = 1 := pow_mod3_of_mod3_eq2_even (by decide) heven
    dsimp [M]; omega
  have hM_ne0 : M ≠ 0 := by dsimp [M]; positivity
  have hex_r : ∃ r ∈ M.primeFactors, r % 3 = 2 ∧ Odd (M.factorization r) := by
    by_contra! hall
    have hall1 : ∀ r ∈ M.primeFactors, r ^ M.factorization r % 3 = 1 := by
      intro r hr
      have hrP := (Nat.mem_primeFactors.mp hr).1
      have hrdvd := (Nat.mem_primeFactors.mp hr).2.1
      have hnot3 : r % 3 ≠ 0 := by
        intro hr0
        have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero hr0
        have h3M : 3 ∣ M := h3r.trans hrdvd
        omega
      rcases (show r % 3 = 1 ∨ r % 3 = 2 by omega) with hr1 | hr2
      · exact pow_mod3_of_mod3_eq1 hr1
      · have hev : Even (M.factorization r) := Nat.not_odd_iff_even.mp (hall r hr hr2)
        exact pow_mod3_of_mod3_eq2_even hr2 hev
    have hprod_eq := (Nat.prod_primeFactors_pow_factorization hM_ne0).symm
    have hmod1 := prod_mod3_eq1 hall1
    rw [hprod_eq] at hmod1
    omega
  obtain ⟨r, hrM, hr_mod3, hrM_odd⟩ := hex_r
  have hrP : r.Prime := (Nat.mem_primeFactors.mp hrM).1
  have hr_dvd_M : r ∣ M := (Nat.mem_primeFactors.mp hrM).2.1
  have h8 := prime_pow_add_one_dvd_pow2 ha h4 hrP hr_dvd_M
  have hpos := hrP.pos
  have h17 : r % 24 = 17 := by omega
  rw [Nat.add_comm 1]
  exact ⟨r, hrM, h17, hrM_odd⟩
