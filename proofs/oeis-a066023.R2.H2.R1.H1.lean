import OMAReductions.R_oeis_a066023_R2_H2_R1

-- Step oeis-a066023.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a066023.R2.H2.R1
-- Credit: @MatEE404
-- H1 := if p^e divides n^7 + 1 and m^7 + 1, then p^e divides 7 (n + 1) or -m is a power -n^i, i < 7.
-- Proof: -n and -m are seventh roots of unity in the units of ZMod (p^e). If -n = 1 then p^e
-- divides n + 1. Otherwise -n has order 7, so 7 divides the totient of p^e and p is odd; the unit
-- group is then cyclic, has at most 7 seventh roots of unity, and the 7 powers of -n are all of them.

theorem OMA.solution : OMA.R_oeis_a066023_R2_H2_R1.H1 := by
  intro p e n m hp hn hm
  classical
  rcases Nat.eq_zero_or_pos e with he | he
  · left
    subst he
    simp
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hn7 : (-(n : ZMod (p ^ e))) ^ 7 = 1 := by
    have h : ((n ^ 7 + 1 : ℕ) : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn
    push_cast at h
    linear_combination -h
  have hm7 : (-(m : ZMod (p ^ e))) ^ 7 = 1 := by
    have h : ((m ^ 7 + 1 : ℕ) : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hm
    push_cast at h
    linear_combination -h
  let a : (ZMod (p ^ e))ˣ := Units.mkOfMulEqOne (-(n : ZMod (p ^ e))) ((-(n : ZMod (p ^ e))) ^ 6)
    (by rw [← pow_succ']; exact hn7)
  let b : (ZMod (p ^ e))ˣ := Units.mkOfMulEqOne (-(m : ZMod (p ^ e))) ((-(m : ZMod (p ^ e))) ^ 6)
    (by rw [← pow_succ']; exact hm7)
  have hav : (a : ZMod (p ^ e)) = -(n : ZMod (p ^ e)) := rfl
  have hbv : (b : ZMod (p ^ e)) = -(m : ZMod (p ^ e)) := rfl
  have ha7 : a ^ 7 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hav, hn7, Units.val_one])
  have hb7 : b ^ 7 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hbv, hm7, Units.val_one])
  by_cases ha1 : a = 1
  · left
    have h1 : -(n : ZMod (p ^ e)) = 1 := by rw [← hav, ha1, Units.val_one]
    have h0 : ((n + 1 : ℕ) : ZMod (p ^ e)) = 0 := by
      push_cast
      linear_combination -h1
    exact Dvd.dvd.mul_left ((ZMod.natCast_eq_zero_iff _ _).mp h0) 7
  · right
    have hord : orderOf a = 7 := orderOf_eq_prime ha7 ha1
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h1 : orderOf a ∣ Fintype.card (ZMod (2 ^ e))ˣ := orderOf_dvd_card
      rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two he] at h1
      norm_num at h1
      have h2 := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 7) h1)
      norm_num at h2
    haveI : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
    have hcard := IsCyclic.card_pow_eq_one_le (α := (ZMod (p ^ e))ˣ) (n := 7) (by norm_num)
    have hT : ((Finset.range 7).image (fun i => a ^ i)).card = 7 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      have hi' : i < orderOf a := by
        rw [hord]
        simpa using hi
      have hj' : j < orderOf a := by
        rw [hord]
        simpa using hj
      exact pow_injOn_Iio_orderOf (x := a) hi' hj' hij
    have hsub : (Finset.range 7).image (fun i => a ^ i) ⊆
        Finset.univ.filter (fun x : (ZMod (p ^ e))ˣ => x ^ 7 = 1) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← pow_mul, mul_comm, pow_mul, ha7, one_pow]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hT]; exact hcard)
    have hb : b ∈ (Finset.range 7).image (fun i => a ^ i) := by
      rw [heq, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hb7⟩
    rw [Finset.mem_image] at hb
    obtain ⟨i, hi, hbi⟩ := hb
    refine ⟨i, Finset.mem_range.mp hi, ?_⟩
    rw [← hbv, ← hav, ← hbi, Units.val_pow_eq_pow_val]
