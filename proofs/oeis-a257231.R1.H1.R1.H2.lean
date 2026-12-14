import OMAReductions.R_oeis_a257231_R1_H1_R1

open OMA.S_oeis_a257231

theorem OMA.solution : OMA.R_oeis_a257231_R1_H1_R1.H2 := by
  intro p hp
  let q := nextPrime p
  change (0 < a p ∧ IsSquare (a p)) ↔ (q - p) ^ 2 < q
  have hq : p + 1 ≤ q ∧ q.Prime := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have hpq : p < q := hq.1
  let : Fact q.Prime := ⟨hq.2⟩
  have hqle : q ≤ p ^ 2 := by
    obtain ⟨r, hrprime, hpr, hr⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have hqr : q ≤ r := Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hpr, hrprime⟩
    have htwo : 2 * p ≤ p ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right p hp.two_le
    exact hqr.trans (hr.trans htwo)
  have hgap : ((q - p : ℕ) : ZMod q) = -(p : ZMod q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, Nat.sub_add_cancel hpq.le, ZMod.natCast_self]
  have hres : (a p : ZMod q) = (p : ZMod q) ^ 2 := by
    rw [← Nat.cast_pow]
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).2
    exact Nat.mod_mod _ _
  have hres_lt : a p < q := Nat.mod_lt _ hq.2.pos
  constructor
  · rintro ⟨_, x, hx⟩
    have hxsq : x ^ 2 = a p := by simpa only [pow_two] using hx.symm
    have hx_sq_lt : x ^ 2 < q := hxsq ▸ hres_lt
    have hxq : x < q := by
      exact (by simpa only [pow_two] using Nat.le_mul_self x : x ≤ x ^ 2).trans_lt hx_sq_lt
    have hxcast : (x : ZMod q) ^ 2 = (p : ZMod q) ^ 2 := by
      rw [← hres, ← Nat.cast_pow, hxsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxcast with heq | heq
    · have hxp : x = p := by
        simpa only [ZMod.val_natCast_of_lt hxq, ZMod.val_natCast_of_lt hpq] using
          congrArg ZMod.val heq
      rw [hxp] at hx_sq_lt
      exact (not_lt_of_ge hqle hx_sq_lt).elim
    · have hgap_lt : q - p < q := Nat.sub_lt hq.2.pos hp.pos
      rw [← hgap] at heq
      have hxgap : x = q - p := by
        simpa only [ZMod.val_natCast_of_lt hxq, ZMod.val_natCast_of_lt hgap_lt] using
          congrArg ZMod.val heq
      simpa only [hxgap] using hx_sq_lt
  · intro hgap_sq
    have heq : (a p : ZMod q) = (((q - p) ^ 2 : ℕ) : ZMod q) := by
      rw [hres, Nat.cast_pow, hgap, neg_sq]
    have hdeq : a p = (q - p) ^ 2 := by
      simpa only [ZMod.val_natCast_of_lt hres_lt, ZMod.val_natCast_of_lt hgap_sq] using
        congrArg ZMod.val heq
    rw [hdeq]
    exact ⟨pow_pos (Nat.sub_pos_of_lt hpq) 2, ⟨q - p, pow_two _⟩⟩
