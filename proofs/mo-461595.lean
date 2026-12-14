import OMAStatements.S_mo_461595
import Mathlib

open OMA.S_mo_461595

-- (→) induction on IK, taking N = lcm m N'. (←) strong induction on m: the order of q mod m divides
-- N and is less than m (it divides φ m < m).
theorem OMA.solution : type_of% @OMA.S_mo_461595.main := by
  intro q m hq hm
  have ord (d e : ℕ) : orderOf (q : ZMod d) ∣ e ↔ Nat.ModEq d (q^e) 1 := by
    rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
    simp
  constructor
  · intro h
    induction h with
    | one => exact ⟨1, one_pos, dvd_rfl, by simp, Nat.modEq_one⟩
    | @step m hlt hcop _ ih =>
      obtain ⟨N, hN, hk, hqN, hpow⟩ := ih (Nat.pos_of_dvd_of_pos ((ord m m.totient).2
        (.pow_totient hcop)) (Nat.totient_pos.2 (by omega)))
      exact ⟨_, Nat.lcm_pos (by omega) hN, Nat.dvd_lcm_left .., (hcop.mul_right hqN).of_dvd_right
        (Nat.lcm_dvd_mul ..), Nat.mod_lcm ((ord m _).1 (hk.trans (Nat.dvd_lcm_right ..)))
        ((ord N _).1 (((ord N N).2 hpow).trans (Nat.dvd_lcm_right ..)))⟩
  · rintro ⟨N, hN, hmN, hcop, hpow⟩
    induction m using Nat.strong_induction_on with
    | h m ih =>
      obtain rfl | hlt := (by omega : m = 1 ∨ 1 < m)
      · exact .one
      have hqm := hcop.of_dvd_right hmN
      have hk := (ord m m.totient).2 (.pow_totient hqm)
      have ht := Nat.totient_pos.2 hm
      exact .step hlt hqm (ih _ ((Nat.le_of_dvd ht hk).trans_lt (Nat.totient_lt m hlt))
        (Nat.pos_of_dvd_of_pos hk ht) ((ord m N).2 (hpow.of_dvd hmN)))
