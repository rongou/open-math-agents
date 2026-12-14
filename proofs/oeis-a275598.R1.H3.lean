import OMAReductions.R_oeis_a275598_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

namespace A275598H3

private lemma odd_square_mod_four {w : ℕ} (hw : Odd w) : w ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hw
  rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]
  omega

private lemma square_mod_three (v : ℕ) : v ^ 2 % 3 ≠ 2 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt v (by decide : 0 < 3)
  interval_cases v % 3 <;> decide

private lemma right_exponent {a b w v : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hw : Odd w) (h3 : 3 ∣ w) (h : 2 ^ a * w ^ 2 + 2 = 2 ^ b * v ^ 2) : b = 1 := by
  by_contra hb1
  have hb2 : 2 ≤ b := by omega
  have hb4 : 4 ∣ 2 ^ b * v ^ 2 := dvd_mul_of_dvd_left (pow_dvd_pow 2 hb2) _
  have ha1 : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have ha4 : 4 ∣ 2 ^ a * w ^ 2 := dvd_mul_of_dvd_left (pow_dvd_pow 2 ha2) _
    omega
  subst a
  rw [pow_one] at h
  by_cases hb3 : 3 ≤ b
  · have hb8 : 8 ∣ 2 ^ b * v ^ 2 := dvd_mul_of_dvd_left (pow_dvd_pow 2 hb3) _
    have := odd_square_mod_four hw
    omega
  · have : b = 2 := by omega
    subst b
    obtain ⟨z, rfl⟩ := h3
    have hm : 2 * (3 * z) ^ 2 = 3 * (6 * z ^ 2) := by ring
    have := square_mod_three v
    norm_num at h
    omega

-- The two coprime factors exceed one. The odd factor must carry the full power of three.
private lemma split_factors {d e c n : ℕ} (hd : 1 < d) (ho : ¬ 2 ∣ d)
    (hc : Nat.Coprime d e) (hf : d * e = 2 ^ c * 3 ^ n) : d = 3 ^ n ∧ e = 2 ^ c := by
  have hdvd : d ∣ 3 ^ n := by
    apply (Nat.prime_two.coprime_pow_of_not_dvd (m := c) ho).dvd_of_dvd_mul_left
    rw [← hf]
    exact dvd_mul_right _ _
  have h3e : ¬ 3 ∣ e := by
    intro he
    have h3d : ¬ 3 ∣ d := fun h => by
      have := Nat.eq_one_of_dvd_coprimes hc h he
      omega
    have h1 := Nat.eq_one_of_dvd_coprimes
      (Nat.prime_three.coprime_pow_of_not_dvd (m := n) h3d) (dvd_refl d) hdvd
    omega
  have hrev : 3 ^ n ∣ d := by
    apply (Nat.prime_three.coprime_pow_of_not_dvd (m := n) h3e).symm.dvd_of_dvd_mul_right
    rw [hf]
    exact dvd_mul_left _ _
  have hde := Nat.dvd_antisymm hdvd hrev
  refine ⟨hde, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ n) ?_⟩
  simpa only [hde, mul_comm (2 ^ c) _] using hf

private lemma small_divisor {d c : ℕ} (hd : d ∣ 2 ^ c) (h4 : ¬ 4 ∣ d) : d ≤ 2 := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  by_cases h : 2 ≤ i
  · exact (h4 (pow_dvd_pow 2 h)).elim
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide

-- An odd square at least nine can only neighbor a power of two on its lower side.
private lemma neighboring_factors {t w c : ℕ} (hw : Odd w) (hw3 : 3 ≤ w)
    (h : (t = w ^ 2 ∧ t + 1 = 2 ^ c) ∨ (t = 2 ^ c ∧ t + 1 = w ^ 2)) : t = 8 := by
  rcases h with ⟨rfl, hp⟩ | ⟨ht, hp⟩
  · have hm := odd_square_mod_four hw
    have hd : w ^ 2 + 1 ∣ 2 ^ c := hp ▸ dvd_refl _
    have := small_divisor hd (by omega)
    nlinarith
  · obtain ⟨k, hk⟩ := hw
    have hf : (2 * k) * (2 * k + 2) = 2 ^ c := by rw [hk] at hp; nlinarith
    have hd₁ : 2 * k ∣ 2 ^ c := hf ▸ dvd_mul_right _ _
    have hd₂ : 2 * k + 2 ∣ 2 ^ c := hf ▸ dvd_mul_left _ _
    by_cases h4 : 4 ∣ 2 * k
    · have := small_divisor hd₂ (by omega)
      omega
    · have := small_divisor hd₁ h4
      have hk1 : k = 1 := by omega
      rw [hk1] at hk
      norm_num at hk
      rw [hk] at hp
      omega

end A275598H3

open A275598H3 in
theorem OMA.solution : OMA.R_oeis_a275598_R1.H3 := by
  intro q a b u hq hq3 hu hu2 ha hb h
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two (by omega)
  have hj1 : 1 ≤ j := by omega
  have hqj : q - 1 = j * 2 := by omega
  rw [hqj, pow_mul, pow_mul] at h
  rw [hqj, pow_mul]
  let w := 3 ^ j
  let v := u ^ j
  change 2 ^ a * w ^ 2 + 2 = 2 ^ b * v ^ 2 at h
  change 2 ^ a * w ^ 2 = 576
  have hw : Odd w := (by decide : Odd (3 : ℕ)).pow
  have h3 : 3 ∣ w := by simpa [w] using (pow_dvd_pow (3 : ℕ) hj1)
  have hw3 : 3 ≤ w := by simpa [w] using (Nat.pow_le_pow_right (by decide : 0 < 3) hj1)
  obtain rfl := right_exponent ha hb hw h3 h
  obtain ⟨t, hvt⟩ : Odd v := (hu.odd_of_ne_two hu2).pow
  rw [pow_one, hvt] at h
  have hprod : 2 ^ a * w ^ 2 = 8 * (t * (t + 1)) := by nlinarith
  have ha3 : 3 ≤ a := by
    obtain ⟨m, hm⟩ : Odd (w ^ 2) := hw.pow
    by_contra! hsmall
    interval_cases a <;> norm_num at hprod <;> omega
  let c := a - 3
  have hac : a = c + 3 := by dsimp [c]; omega
  have hfactor : t * (t + 1) = 2 ^ c * w ^ 2 := by
    rw [hac, pow_add] at hprod
    norm_num at hprod
    nlinarith only [hprod]
  have ht2 : 1 < t := by
    have hl : 3 ^ 2 ≤ t * (t + 1) := by
      rw [hfactor]
      calc
        (3 : ℕ) ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hw3 _
        _ = 1 * w ^ 2 := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by positivity : 0 < (2 : ℕ) ^ c)
    by_contra! ht
    interval_cases t <;> norm_num at hl
  have hpow : 3 ^ (j * 2) = w ^ 2 := pow_mul 3 j 2
  have hfactor' := hfactor.trans (congrArg (2 ^ c * ·) hpow.symm)
  have hc : Nat.Coprime t (t + 1) := by simp
  have ht := neighboring_factors hw hw3 (c := c) (t := t) (by
    by_cases he : 2 ∣ t
    · right
      have hsplit := split_factors (d := t + 1) (by omega) (by omega) hc.symm
        ((Nat.mul_comm (t + 1) t).trans hfactor')
      exact ⟨hsplit.2, hsplit.1.trans hpow⟩
    · left
      have hsplit := split_factors ht2 he hc hfactor'
      exact ⟨hsplit.1.trans hpow, hsplit.2⟩)
  simpa only [ht] using hprod
