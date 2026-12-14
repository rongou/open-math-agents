import OMAReductions.R_oeis_a133907_R1

/-!
# Proof of oeis-a133907.R1.H2
Reduction oeis-a133907.R1 (on main). By Lucas, `C(n+p, p) ≡ n/p + 1 (mod p)`, so the prime
`p = a n` divides `n / p`; by Fermat, `∑_{j ≤ n} j^(p-1) ≡ n - n/p ≡ n (mod p)`, so `p` lies in
the set defining `A317358 n`.
-/

namespace OMA.R_oeis_a133907_R1.ProofH2
open OMA.S_oeis_a133907 Finset

/-- Lucas's theorem at `k = p`. -/
lemma choose_mod (p n : ℕ) (hp : p.Prime) : (n + p).choose p ≡ n / p + 1 [MOD p] := by
  have := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n + p) (k := p) (p := p)
  rwa [Nat.mod_self, Nat.div_self hp.pos, Nat.choose_zero_right, Nat.choose_one_right, one_mul,
    Nat.add_div_right n hp.pos] at h

/-- Fermat: the power sum modulo `p`. -/
lemma psum_zmod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((powerSum n p : ℤ) : ZMod p) = (n : ZMod p) - ((n / p : ℕ) : ZMod p) := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    have hs : powerSum (n + 1) p = powerSum n p + ((n + 1 : ℕ) : ℤ) ^ (p - 1) := by
      unfold powerSum
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hs, Int.cast_add, ih, Int.cast_pow, Int.cast_natCast, ZMod.pow_card_sub_one, Nat.succ_div]
    by_cases h : p ∣ n + 1
    · have h0 : ((n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [if_pos h, if_neg (not_not.mpr h0)]
      push_cast
      ring
    · have h0 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := fun h0 => h ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      rw [if_neg h, if_pos h0]
      push_cast
      ring

theorem solution : H2 := by
  intro n _
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (n + 1)
  have hne : {p : ℕ | p.Prime ∧ (n + p).choose p % p = 1}.Nonempty := by
    refine ⟨q, hq, ?_⟩
    have h := choose_mod q n hq
    rw [Nat.div_eq_of_lt (by omega), zero_add] at h
    rw [h, Nat.mod_eq_of_lt hq.one_lt]
  have hmem : a n ∈ {p : ℕ | p.Prime ∧ (n + p).choose p % p = 1} := Nat.sInf_mem hne
  apply Nat.sInf_le
  generalize a n = p at hmem ⊢
  obtain ⟨hp, hc⟩ := hmem
  refine ⟨hp.one_lt, ?_⟩
  have := Fact.mk hp
  have hdvd : p ∣ n / p := by
    have h := choose_mod p n hp
    have h1 : (n / p + 1) % p = 1 := by
      have h' : (n / p + 1) % p = (n + p).choose p % p := h.symm
      rw [h', hc]
    have h2 : n / p + 1 ≡ 0 + 1 [MOD p] := by
      show (n / p + 1) % p = (0 + 1) % p
      rw [h1, zero_add, Nat.mod_eq_of_lt hp.one_lt]
    exact (Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_right_cancel' 1 h2)
  rw [← ZMod.intCast_eq_intCast_iff, psum_zmod, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, sub_zero,
    Int.cast_natCast]

end OMA.R_oeis_a133907_R1.ProofH2

theorem OMA.solution : OMA.R_oeis_a133907_R1.H2 := OMA.R_oeis_a133907_R1.ProofH2.solution
