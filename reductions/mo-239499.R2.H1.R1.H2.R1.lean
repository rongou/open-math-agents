import OMAReductions.R_mo_239499_R2_H1_R1

-- Reduction mo-239499.R2.H1.R1.H2.R1 of step mo-239499.R2.H1.R1.H2
-- Credit: @LudovicTuncay



namespace OMA.MO239499Bound

/-- An odd square at distance four from a product of odd primes forces the half-gcd to be
twice an odd integer. -/
theorem half_gcd_mod_four {p q k n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hbig : 73 < p) (hle : p ≤ q) (hk : Nat.gcd ((p-1)/2) ((q-1)/2) = k)
    (hn : n % 2 = 1) (he : p*q = 4+n^2) : k % 4 = 2 := by
  have hs : IsSquare (-1 : ZMod (p*q)) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (x := 2) (y := n) he
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hn))
  have prime_mod {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hd : r ∣ p*q) : r % 4 = 1 := by
    let : Fact r.Prime := ⟨hr⟩
    have h3 := ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd hd hs)
    have hodd := hr.eq_two_or_odd
    omega
  have hp4 := prime_mod hp (by omega) (dvd_mul_right p q)
  have hq4 := prime_mod hq (by omega) (dvd_mul_left q p)
  have heven : 2 ∣ k := hk ▸ Nat.dvd_gcd (by omega) (by omega)
  have hn8 : n^2 % 8 = 1 := by
    rw [sq, Nat.mul_mod]
    have hn' : n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 := by omega
    rcases hn' with h|h|h|h <;> rw [h]
  have hprod8 : (p%8 * (q%8)) % 8 = 5 := by
    rw [← Nat.mul_mod, he, Nat.add_mod, hn8]
  have hnot : ¬4 ∣ k := by
    intro h4
    have ha := h4.trans (hk ▸ Nat.gcd_dvd_left ((p-1)/2) ((q-1)/2))
    have hb := h4.trans (hk ▸ Nat.gcd_dvd_right ((p-1)/2) ((q-1)/2))
    rw [show p%8 = 1 by omega, show q%8 = 1 by omega] at hprod8
    norm_num at hprod8
  omega

end OMA.MO239499Bound



namespace OMA.MO239499Bound

/-- An odd prime dividing n²+3 is 3 or is one modulo 3. -/
theorem prime_dvd_sq_add_three {r n : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hd : r ∣ n^2+3) :
    r = 3 ∨ r%3 = 1 := by
  by_cases hr3 : r = 3
  · exact Or.inl hr3
  right
  let : Fact r.Prime := ⟨hr⟩
  have two_ne : (2 : ZMod r) ≠ 0 := by
    change ((2:ℕ) : ZMod r) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hr2) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have three_ne : (3 : ZMod r) ≠ 0 := by
    change ((3:ℕ) : ZMod r) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < r)) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have hn := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at hn
  let x : ZMod r := ((n:ZMod r)-1)/2
  have hquad : x^2+x+1 = 0 := by
    dsimp [x]
    field_simp [two_ne]
    linear_combination hn
  have hc : x^3 = 1 := by linear_combination (x-1)*hquad
  have hne : x ≠ 1 := by
    intro he
    rw [he] at hquad
    apply three_ne
    linear_combination hquad
  have hx : x ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
  have ho : orderOf x = 3 := orderOf_eq_prime hc hne
  have hdiv := ZMod.orderOf_dvd_card_sub_one hx
  rw [ho] at hdiv
  omega

end OMA.MO239499Bound



namespace OMA.MO239499Bound

/-- The residue `-3` is not a square modulo `9`. -/
theorem nine_not_dvd_square_add_three (n : ℕ) : ¬ 9 ∣ n^2+3 := by
  intro h
  have hz := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.pow_mod] at hz
  have hn := Nat.mod_lt n (by decide : 0 < 9)
  generalize n % 9 = r at hz hn
  interval_cases r <;> norm_num at hz

/-- The half-gcd of the two odd factors forces a quadratic residue condition,
and in particular cannot be a multiple of nine. -/
theorem square_mod_half_gcd {p q n k : ℕ} (hp : Odd p) (hq : Odd q)
    (hk : Nat.gcd ((p-1)/2) ((q-1)/2) = k) (he : p*q = n^2+4) :
    2*k ∣ n^2+3 ∧ ¬ 9 ∣ k := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  have hg : Nat.gcd a b = k := by simpa using hk
  obtain ⟨u, hu⟩ : k ∣ a := hg ▸ Nat.gcd_dvd_left a b
  obtain ⟨v, hv⟩ : k ∣ b := hg ▸ Nat.gcd_dvd_right a b
  have hdiv : 2*k ∣ n^2+3 := by
    refine ⟨u*(2*b+1)+v, ?_⟩
    rw [hu,hv] at he
    rw [hv]
    nlinarith only [he]
  refine ⟨hdiv, fun hd => nine_not_dvd_square_add_three n ?_⟩
  exact hd.trans ((dvd_mul_left k 2).trans hdiv)

end OMA.MO239499Bound

namespace OMA.R_mo_239499_R2_H1_R1_H2_R1

/-- Half-gcds prime to three have only one factor two and all odd prime factors split modulo three. -/
def H1 : Prop := ∀ k : ℕ, 214 < k → k % 4 = 2 → ¬ 3 ∣ k →
  (∀ r ∈ k.primeFactors, r = 2 ∨ r%3 = 1) → ∀ p ∈ (2^k+1 : ℕ).primeFactors, ∀ q ∈ (2^k+1 : ℕ).primeFactors,
  73 < p → p ≤ q → Nat.gcd ((p-1)/2) ((q-1)/2) = k →
  ∀ n : ℕ, n % 2 = 1 → p*q ≠ 4+n^2

/-- When three divides the half-gcd, it must appear exactly once. -/
def H2 : Prop := ∀ k : ℕ, 214 < k → k % 4 = 2 → 3 ∣ k → ¬ 9 ∣ k →
  (∀ r ∈ k.primeFactors, r = 2 ∨ r = 3 ∨ r%3 = 1) → ∀ p ∈ (2^k+1 : ℕ).primeFactors, ∀ q ∈ (2^k+1 : ℕ).primeFactors,
  73 < p → p ≤ q → Nat.gcd ((p-1)/2) ((q-1)/2) = k →
  ∀ n : ℕ, n % 2 = 1 → p*q ≠ 4+n^2

theorem main : H1 → H2 → OMA.R_mo_239499_R2_H1_R1.H2 := by
  intro h₁ h₂ k hk p hp q hq hbig hle hg n hn he
  have pp := (Nat.mem_primeFactors.mp hp).1
  have qp := (Nat.mem_primeFactors.mp hq).1
  have h4 := OMA.MO239499Bound.half_gcd_mod_four pp qp hbig hle hg hn he
  obtain ⟨hd,h9⟩ := OMA.MO239499Bound.square_mod_half_gcd
    (pp.odd_of_ne_two (by omega)) (qp.odd_of_ne_two (by omega)) hg (by simpa [add_comm] using he)
  have hc : ∀ r ∈ k.primeFactors, r = 2 ∨ r = 3 ∨ r%3=1 := by
    intro r hr
    obtain ⟨pr, dr, _⟩ := Nat.mem_primeFactors.mp hr
    by_cases h : r = 2
    · exact Or.inl h
    · exact Or.inr (OMA.MO239499Bound.prime_dvd_sq_add_three pr
        (lt_of_le_of_ne pr.two_le (Ne.symm h)) (dr.trans ((dvd_mul_left k 2).trans hd)))
  by_cases h3 : 3 ∣ k
  · exact h₂ k hk h4 h3 h9 hc p hp q hq hbig hle hg n hn he
  · apply h₁ k hk h4 h3 _ p hp q hq hbig hle hg n hn he
    intro r hr
    rcases hc r hr with h | rfl | h
    · exact Or.inl h
    · exact (h3 (Nat.mem_primeFactors.mp hr).2.1).elim
    · exact Or.inr h

end OMA.R_mo_239499_R2_H1_R1_H2_R1
