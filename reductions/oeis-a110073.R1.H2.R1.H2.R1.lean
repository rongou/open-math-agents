import OMAReductions.R_oeis_a110073_R1_H2_R1

-- Reduction oeis-a110073.R1.H2.R1.H2.R1 of step oeis-a110073.R1.H2.R1.H2
-- Credit: @michaelgsw

/-!
The step: `n = 2 · 5^b · p` (`b ≥ 3`, `p` prime, coprime to 30030, `5 ∣ p + 1`) never solves
`σ(n) = 2n - φ(φ(n))`.

Write `b = j + 2`. Then `σ(n) = 3 σ(5^b) (p + 1)` and `φ(φ(n)) = 16 · 5^j · φ(p - 1)`, and with
`4 σ(5^b) + 1 = 5^(b+1)` the equation becomes
`5^j (64 φ(p - 1) + 375) = 25 · 5^j · p + 3 (p + 1)`.
So `5^j ∣ p + 1`; with `p + 1 = 5^j t` it reads `64 φ(p - 1) + 375 = 25 p + 3 t`, where `5 t ≤ p + 1`.

Proved here, from that equation:
* `p ≡ 2 (mod 3)` (otherwise `6 ∣ p - 1`, so `3 φ(p - 1) ≤ p - 1`, which forces `p ≤ 96`);
* then `φ(p - 1) ≡ 2 (mod 3)`, so `p - 1` has no prime factor `≡ 1 (mod 3)`, and no factor 3 or 5:
  every odd prime factor of `p - 1` is at least 11 and `≡ 2 (mod 3)`;
* `5 φ(p - 1) < 2 (p - 1)`, and with odd prime factors only from 11, 17, 23, ... this needs at
  least four of them, so `p - 1` has at least five distinct prime factors.

Left open: exactly five distinct prime factors (H1), and six or more (H2).
-/

namespace OMA.R_oeis_a110073_R1_H2_R1_H2_R1

open ArithmeticFunction

/-- `4 σ(5^b) + 1 = 5^(b+1)`. -/
private theorem four_sigma_five_pow (b : ℕ) :
    4 * ArithmeticFunction.sigma 1 (5 ^ b) + 1 = 5 ^ (b + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_five]
  induction b with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]; ring

/-- `3 φ(n) ≤ n` when `6 ∣ n`. -/
private theorem three_mul_totient_le {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n) (h3 : 3 ∣ n) :
    3 * n.totient ≤ n := by
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hn⟩
  have m3 : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.2 ⟨by norm_num, Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3, hn⟩⟩
  have key := Nat.totient_mul_prod_primeFactors n
  rw [← Finset.mul_prod_erase _ (fun p => p) m2, ← Finset.mul_prod_erase _ (fun p => p) m3,
    ← Finset.mul_prod_erase _ (fun p => p - 1) m2,
    ← Finset.mul_prod_erase _ (fun p => p - 1) m3] at key
  set T := (n.primeFactors.erase 2).erase 3
  have hle : ∏ p ∈ T, (p - 1) ≤ ∏ p ∈ T, p := Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)
  have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).pos)
  have h := Nat.mul_le_mul_left n hle
  norm_num at key
  have : 3 * n.totient * ∏ p ∈ T, p ≤ n * ∏ p ∈ T, p := by nlinarith
  exact Nat.le_of_mul_le_mul_right this hpos

/-- Three odd primes `x < y < z`, all at least 11 and `y, z ≡ 2 (mod 3)`:
`(1 - 1/x)(1 - 1/y)(1 - 1/z) ≥ (10/11)(16/17)(22/23) > 4/5`. -/
private theorem three_ineq {x y z : ℕ} (hx : 11 ≤ x) (hxy : x < y) (hyz : y < z)
    (hy2 : y % 2 = 1) (hy3 : y % 3 = 2) (hz2 : z % 2 = 1) (hz3 : z % 3 = 2) :
    4 * (x * (y * z)) ≤ 5 * ((x - 1) * ((y - 1) * (z - 1))) := by
  have hy : 17 ≤ y := by omega
  have hz : 23 ≤ z := by omega
  obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : 10 * (x + 1) ≤ 11 * x := by omega
  have h2 : 16 * (y + 1) ≤ 17 * y := by omega
  have h3 : 22 * (z + 1) ≤ 23 * z := by omega
  have h12 := Nat.mul_le_mul h1 h2
  have h123 := Nat.mul_le_mul h12 h3
  nlinarith

/-- From `64 φ(p - 1) + 375 = 25 p + 3 t` with `5 t ≤ p + 1`: `p ≡ 2 (mod 3)`. -/
private theorem p_mod_three {p t : ℕ} (hp2 : ¬ 2 ∣ p) (hp3 : ¬ 3 ∣ p) (hp7 : ¬ 7 ∣ p)
    (hpge : 2 ≤ p) (h5 : 5 ∣ p + 1) (h5t : 5 * t ≤ p + 1) (ht0 : 0 < t)
    (hcore : 64 * (p - 1).totient + 375 = 25 * p + 3 * t) : p % 3 = 2 := by
  by_contra hne
  have h3φ := three_mul_totient_le (n := p - 1) (by omega) (by omega) (by omega)
  have hp96 : p ≤ 96 := by omega
  interval_cases p <;> omega

/-- The small facts about `N = p - 1` used below, from the same equation and `p ≡ 2 (mod 3)`. -/
private theorem facts {p t φ : ℕ} (hpge : 2 ≤ p) (hp2 : ¬ 2 ∣ p) (h5 : 5 ∣ p + 1)
    (hp3 : p % 3 = 2) (h5t : 5 * t ≤ p + 1) (hcore : 64 * φ + 375 = 25 * p + 3 * t) :
    p - 1 ≠ 0 ∧ 2 ∣ p - 1 ∧ ¬ 3 ∣ p - 1 ∧ ¬ 5 ∣ p - 1 ∧ φ % 3 = 2 ∧ 5 * φ < 2 * (p - 1) := by
  omega

/-- If `φ(N) ≡ 2 (mod 3)` and `3, 5 ∤ N`, every odd prime factor of `N` is at least 11 and
`≡ 2 (mod 3)`. -/
private theorem odd_factors {N : ℕ} (hφ3 : N.totient % 3 = 2) (h3 : ¬ 3 ∣ N) (h5 : ¬ 5 ∣ N) :
    ∀ q : ℕ, q.Prime → q ∣ N → q = 2 ∨ (11 ≤ q ∧ q % 3 = 2) := by
  intro q hq hqd
  rcases hq.eq_two_or_odd with h | h
  · exact Or.inl h
  right
  have hq1 : q % 3 ≠ 1 := by
    intro h1
    have := Nat.totient_dvd_of_dvd hqd
    rw [Nat.totient_prime hq] at this
    have h3 : 3 ∣ N.totient := Nat.dvd_trans (by omega) this
    omega
  have hq0 : q % 3 ≠ 0 := by
    intro h0
    have : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (by omega)).symm
    subst this
    exact h3 hqd
  have hq5 : q ≠ 5 := by rintro rfl; exact h5 hqd
  have := hq.two_le
  omega

/-- If `5 φ(N) < 2 N` for even `N` whose odd prime factors are all at least 11 and
`≡ 2 (mod 3)`, then `N` has at least four odd prime factors. -/
private theorem four_le_card {N : ℕ} (hN : N ≠ 0) (h2 : 2 ∣ N) (hup : 5 * N.totient < 2 * N)
    (hq : ∀ q : ℕ, q.Prime → q ∣ N → q = 2 ∨ (11 ≤ q ∧ q % 3 = 2)) :
    4 ≤ (N.primeFactors.erase 2).card := by
  have m2 : 2 ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hN⟩
  have key := Nat.totient_mul_prod_primeFactors N
  rw [← Finset.mul_prod_erase _ (fun p => p) m2,
    ← Finset.mul_prod_erase _ (fun p => p - 1) m2] at key
  set S := N.primeFactors.erase 2 with hS
  have hmem : ∀ x ∈ S, 11 ≤ x ∧ x % 2 = 1 ∧ x % 3 = 2 := by
    intro x hx
    have hx' := Finset.mem_of_mem_erase hx
    have hxp := Nat.prime_of_mem_primeFactors hx'
    rcases hq x hxp (Nat.dvd_of_mem_primeFactors hx') with h | h
    · exact absurd h (Finset.ne_of_mem_erase hx)
    · rcases hxp.eq_two_or_odd with h' | h'
      · omega
      · exact ⟨h.1, h', h.2⟩
  have hlt : 5 * ∏ x ∈ S, (x - 1) < 4 * ∏ x ∈ S, x := by
    norm_num at key
    have hP : 0 < ∏ x ∈ S, x :=
      Finset.prod_pos (fun x hx => by have := (hmem x hx).1; omega)
    have h := Nat.mul_lt_mul_of_pos_right hup (show 0 < 2 * ∏ x ∈ S, x by omega)
    have h' : N * (5 * ∏ x ∈ S, (x - 1)) < N * (4 * ∏ x ∈ S, x) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h'
  by_contra hc
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega) with hc | hc | hc | hc
  · rw [Finset.card_eq_zero.1 hc] at hlt
    simp at hlt
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
    have := (hmem x (by simp [hx])).1
    rw [hx] at hlt
    simp at hlt
    omega
  · obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 hc
    have hx := (hmem x (by simp [hs])).1
    have hy := (hmem y (by simp [hs])).1
    rw [hs, Finset.prod_pair hxy, Finset.prod_pair hxy] at hlt
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hlt
    nlinarith
  · obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.1 hc
    have ⟨hx, hx2, hx3⟩ := hmem x (by simp [hs])
    have ⟨hy, hy2, hy3⟩ := hmem y (by simp [hs])
    have ⟨hz, hz2, hz3⟩ := hmem z (by simp [hs])
    rw [hs, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz,
      Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz] at hlt
    rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
    · have := three_ineq hx h1 h3 hy2 hy3 hz2 hz3; linarith
    · have := three_ineq hx h2 h3 hz2 hz3 hy2 hy3; linarith
    · omega
    · have := three_ineq hz h2 h1 hx2 hx3 hy2 hy3; linarith
    · have := three_ineq hy h1 h2 hx2 hx3 hz2 hz3; linarith
    · omega
    · have := three_ineq hy h3 h2 hz2 hz3 hx2 hx3; linarith
    · have := three_ineq hz h3 h1 hy2 hy3 hx2 hx3; linarith

/-- `p - 1` has exactly five distinct prime factors (2 and four odd ones). -/
def H1 : Prop := ∀ b p t : ℕ, 3 ≤ b → p.Prime → Nat.Coprime p 30030 → p % 3 = 2 →
    5 ^ (b - 2) * t = p + 1 →
    (∀ q : ℕ, q.Prime → q ∣ p - 1 → q = 2 ∨ (11 ≤ q ∧ q % 3 = 2)) →
    (p - 1).primeFactors.card = 5 → 64 * (p - 1).totient + 375 ≠ 25 * p + 3 * t

/-- `p - 1` has at least six distinct prime factors. -/
def H2 : Prop := ∀ b p t : ℕ, 3 ≤ b → p.Prime → Nat.Coprime p 30030 → p % 3 = 2 →
    5 ^ (b - 2) * t = p + 1 →
    (∀ q : ℕ, q.Prime → q ∣ p - 1 → q = 2 ∨ (11 ≤ q ∧ q % 3 = 2)) →
    6 ≤ (p - 1).primeFactors.card → 64 * (p - 1).totient + 375 ≠ 25 * p + 3 * t

theorem main : H1 → H2 → OMA.R_oeis_a110073_R1_H2_R1.H2 := by
  intro h1 h2 b p hb hp hcop h5 heq
  have hndvd : ∀ d, d ∣ 30030 → d ∣ p → d = 1 := fun d hd hdp =>
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdp hd)
  have hp2 : ¬ 2 ∣ p := fun h => by have := hndvd 2 (by norm_num) h; omega
  have hp3 : ¬ 3 ∣ p := fun h => by have := hndvd 3 (by norm_num) h; omega
  have hp5 : ¬ 5 ∣ p := fun h => by have := hndvd 5 (by norm_num) h; omega
  have hp7 : ¬ 7 ∣ p := fun h => by have := hndvd 7 (by norm_num) h; omega
  have hpge := hp.two_le
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 2 := ⟨b - 2, by omega⟩
  have hj : j ≠ 0 := by omega
  -- σ(n) = 3 σ(5^(j+2)) (p + 1)
  have hcop2 : Nat.Coprime 2 (5 ^ (j + 2)) := Nat.Coprime.pow_right _ (by norm_num)
  have hcopn : Nat.Coprime (2 * 5 ^ (j + 2)) p :=
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hp2)
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hp5))
  have hσp : ArithmeticFunction.sigma 1 p = p + 1 := by rw [sigma_one_apply, hp.sum_divisors]
  have hσ : ArithmeticFunction.sigma 1 (2 * 5 ^ (j + 2) * p) =
      3 * ArithmeticFunction.sigma 1 (5 ^ (j + 2)) * (p + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcopn,
      isMultiplicative_sigma.map_mul_of_coprime hcop2, hσp,
      show ArithmeticFunction.sigma 1 2 = 3 by decide]
  -- φ(φ(n)) = 16 · 5^j · φ(p - 1)
  have hφ1 : (2 * 5 ^ (j + 2) * p).totient = 5 ^ (j + 1) * (4 * (p - 1)) := by
    rw [Nat.totient_mul hcopn, Nat.totient_mul hcop2, Nat.totient_prime hp,
      Nat.totient_prime_pow Nat.prime_five (by omega), show Nat.totient 2 = 1 by decide,
      show j + 2 - 1 = j + 1 by omega, show (5 : ℕ) - 1 = 4 from rfl]
    ring
  have hφ4 : (4 * (p - 1)).totient = 4 * (p - 1).totient := by
    rw [show 4 * (p - 1) = 2 * (2 * (p - 1)) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega)]
    ring
  have hφ2 : (2 * 5 ^ (j + 2) * p).totient.totient = 16 * 5 ^ j * (p - 1).totient := by
    rw [hφ1, Nat.totient_mul (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 (by omega))),
      Nat.totient_prime_pow Nat.prime_five (by omega), hφ4, Nat.add_sub_cancel,
      show (5 : ℕ) - 1 = 4 from rfl]
    ring
  -- the equation, with `4 σ(5^(j+2)) + 1 = 5^(j+3)`
  have hgeo := four_sigma_five_pow (j + 2)
  rw [hσ, hφ2] at heq
  push_cast at heq
  have hgeoZ : 4 * ((ArithmeticFunction.sigma 1 (5 ^ (j + 2)) : ℕ) : ℤ) + 1 = 5 ^ (j + 2 + 1) := by
    exact_mod_cast hgeo
  have hcoreZ : (64 * 5 ^ j * (p - 1).totient + 375 * 5 ^ j : ℤ) =
      25 * 5 ^ j * p + 3 * (p + 1) := by
    linear_combination 4 * heq - 3 * ((p : ℤ) + 1) * hgeoZ
  have hcore : 64 * 5 ^ j * (p - 1).totient + 375 * 5 ^ j = 25 * 5 ^ j * p + 3 * (p + 1) := by
    exact_mod_cast hcoreZ
  -- `p + 1 = 5^j t`
  have hdvd : 5 ^ j ∣ 3 * (p + 1) := by
    have h1 : 5 ^ j ∣ 25 * 5 ^ j * p + 3 * (p + 1) := by
      rw [← hcore]; exact ⟨64 * (p - 1).totient + 375, by ring⟩
    exact (Nat.dvd_add_right ⟨25 * p, by ring⟩).1 h1
  obtain ⟨t, ht⟩ := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left j (by norm_num)) hdvd
  have hc5 : 5 ≤ 5 ^ j := Nat.le_self_pow hj 5
  have hcore2 : 64 * (p - 1).totient + 375 = 25 * p + 3 * t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 ^ j by positivity)
    rw [ht] at hcore
    linarith
  have h5t : 5 * t ≤ p + 1 := by rw [ht]; exact Nat.mul_le_mul_right t hc5
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at ht; omega
    · exact h
  clear heq hgeoZ hcoreZ hcore hgeo hσ hσp hφ1 hφ2 hφ4 hdvd hndvd
  -- the facts proved above, then the case split on the number of prime factors of `p - 1`
  have hp3' := p_mod_three hp2 hp3 hp7 hpge h5 h5t ht0 hcore2
  obtain ⟨hn0, hn2, hn3, hn5, hφ3, hup⟩ := facts hpge hp2 h5 hp3' h5t hcore2
  have hq := odd_factors hφ3 hn3 hn5
  have hcard := four_le_card hn0 hn2 hup hq
  have m2 : 2 ∈ (p - 1).primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, hn2, hn0⟩
  have hcardS : ((p - 1).primeFactors.erase 2).card + 1 = (p - 1).primeFactors.card := by
    rw [Finset.card_erase_of_mem m2]
    exact Nat.sub_add_cancel (Finset.card_pos.2 ⟨2, m2⟩)
  have ht' : 5 ^ (j + 2 - 2) * t = p + 1 := by rw [Nat.add_sub_cancel, ht]
  rcases Nat.eq_or_lt_of_le hcard with hc | hc
  · exact h1 (j + 2) p t hb hp hcop hp3' ht' hq (by rw [← hcardS, ← hc]) hcore2
  · exact h2 (j + 2) p t hb hp hcop hp3' ht' hq (by rw [← hcardS]; exact Nat.succ_le_succ hc)
      hcore2

end OMA.R_oeis_a110073_R1_H2_R1_H2_R1
