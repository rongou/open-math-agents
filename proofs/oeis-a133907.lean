import OMAStatements.S_oeis_a133907

namespace OMA.P133907

open OMA.S_oeis_a133907

/-- Lucas: binomial(n+p, p) ≡ ⌊n/p⌋ + 1 (mod p). -/
lemma binom_iff (n p : ℕ) (hp : p.Prime) : (n + p).choose p % p = 1 ↔ p ∣ n / p := by
  have : Fact p.Prime := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n + p) (k := p) (p := p)
  rw [Nat.mod_self, Nat.choose_zero_right, Nat.div_self hp.pos, Nat.choose_one_right, one_mul,
    Nat.add_div_right n hp.pos] at h
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
  have key : (n + p).choose p ≡ 1 [MOD p] ↔ p ∣ n / p := by
    constructor
    · intro hc
      have h2 : n / p + 1 ≡ 0 + 1 [MOD p] := by simpa using h.symm.trans hc
      exact (Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_right_cancel' 1 h2)
    · intro hd
      have h2 : n / p ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr hd
      simpa using h.trans (h2.add_right 1)
  rw [← key]
  unfold Nat.ModEq
  rw [h1]

/-- Fermat's theorem makes the sum count the entries not divisible by p. -/
private lemma sum_iff (n p : ℕ) (hp : p.Prime) :
    powerSum n p ≡ (n : ℤ) [ZMOD (p : ℤ)] ↔ p ∣ n / p := by
  let : Fact p.Prime := ⟨hp⟩
  have hterm (j : ℕ) : (j : ZMod p) ^ (p - 1) = if p ∣ j then 0 else 1 := by
    split_ifs with hj
    · rw [(ZMod.natCast_eq_zero_iff j p).mpr hj, zero_pow (by have := hp.two_le; omega)]
    · exact ZMod.pow_card_sub_one_eq_one ((ZMod.natCast_eq_zero_iff j p).not.mpr hj)
  have count : ((Finset.Ioc 0 n).filter (fun j => ¬ p ∣ j)).card = n - n / p := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Ioc 0 n) (p := fun j => p ∣ j)
    rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero] at h
    omega
  have interval : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← ZMod.intCast_eq_intCast_iff, powerSum, interval]
  push_cast
  simp only [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    mul_one, count, Nat.cast_sub (Nat.div_le_self n p), sub_eq_self, ZMod.natCast_eq_zero_iff]

end OMA.P133907

open OMA.P133907 OMA.S_oeis_a133907 in
theorem OMA.solution : type_of% @OMA.S_oeis_a133907.main := by
  intro n _
  have same : {p : ℕ | p.Prime ∧ (n + p).choose p % p = 1} =
      {p : ℕ | p.Prime ∧ powerSum n p ≡ (n : ℤ) [ZMOD (p : ℤ)]} := by
    ext p
    by_cases hp : p.Prime <;> simp [hp, binom_iff, sum_iff]
  rw [a, A317358, same]
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
  have hne : {p : ℕ | p.Prime ∧ powerSum n p ≡ (n : ℤ) [ZMOD (p : ℤ)]}.Nonempty :=
    ⟨p, hp, (sum_iff n p hp).mpr (by rw [Nat.div_eq_of_lt (by omega)]; exact dvd_zero p)⟩
  have hm := Nat.sInf_mem hne
  exact ⟨⟨hm, fun _ h => Nat.sInf_le h⟩, Nat.sInf_le ⟨hm.1.one_lt, hm.2⟩⟩
