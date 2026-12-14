import OMAStatements.S_oeis_a092028
import Mathlib

open OMA.S_oeis_a092028 in
theorem OMA.solution : type_of% @OMA.S_oeis_a092028.main := by
  intro n hn
  have hr := Nat.minFac_prime (show n - 1 ≠ 1 by omega)
  have hmem : 1 < (n - 1).minFac ∧ (n - 1).minFac ∣ n ^ (n - 1).minFac - 1 :=
    ⟨hr.one_lt, (Nat.minFac_dvd _).trans (by simpa using Nat.sub_dvd_pow_sub_pow n 1 _)⟩
  suffices h : a n = (n - 1).minFac from ⟨h ▸ hr, h⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro m ⟨hm, h⟩
  have hq := Nat.minFac_prime (show m ≠ 1 by omega)
  have := Fact.mk hq
  have hp : (n : ZMod m.minFac) ^ m = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ m.minFac).2 ((Nat.minFac_dvd m).trans h)
    rwa [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), sub_eq_zero, Nat.cast_pow,
      Nat.cast_one] at this
  have h0 : (n : ZMod m.minFac) ≠ 0 := fun h0 => by simp [h0, zero_pow (show m ≠ 0 by omega)] at hp
  have := orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
    (Nat.coprime_of_lt_minFac (Nat.sub_ne_zero_of_lt hq.one_lt) (Nat.sub_one_lt hq.ne_zero))
    (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)))
  have : m.minFac ∣ n - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), this]
    simp
  exact (Nat.minFac_le_of_dvd hq.two_le this).trans (Nat.minFac_le (by omega))
