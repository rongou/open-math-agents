import OMAStatements.S_mo_507071
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

open OMA.S_mo_507071

theorem OMA.solution : type_of% @OMA.S_mo_507071.main := by
  intro G _ _ p hp
  refine ⟨?_, ?_⟩
  · intro x
    set n : ℕ := orderOf x
    have hn_pos : 0 < n := orderOf_pos x
    set k : ℕ := n.factorization p
    set q : ℕ := p ^ k
    set m : ℕ := n / q
    have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop_pm : Nat.Coprime p m := Nat.coprime_ordCompl hp (ne_of_gt hn_pos)
    have hcop_qm : Nat.Coprime q m := hcop_pm.pow_left k
    have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q m + (m : ℤ) * Nat.gcdB q m := by
      have hg := Nat.gcd_eq_gcd_ab q m
      rw [hcop_qm.gcd_eq_one] at hg
      exact_mod_cast hg
    let xp : G := x ^ ((m : ℤ) * Nat.gcdB q m)
    let xpp : G := x ^ ((q : ℤ) * Nat.gcdA q m)
    have hxp_mul : x = xp * xpp := by
      change x = x ^ ((m : ℤ) * Nat.gcdB q m) * x ^ ((q : ℤ) * Nat.gcdA q m)
      rw [← zpow_add, add_comm, ← hbez, zpow_one]
    have hxp_comm : xp * xpp = xpp * xp := by
      change x ^ ((m : ℤ) * Nat.gcdB q m) * x ^ ((q : ℤ) * Nat.gcdA q m) =
        x ^ ((q : ℤ) * Nat.gcdA q m) * x ^ ((m : ℤ) * Nat.gcdB q m)
      rw [← zpow_add, ← zpow_add, add_comm]
    have hxp_pow : xp ^ q = 1 := by
      have h1 : xp ^ (q : ℤ) = 1 := by
        change (x ^ ((m : ℤ) * Nat.gcdB q m)) ^ (q : ℤ) = 1
        rw [← zpow_mul]
        have heq : (m : ℤ) * Nat.gcdB q m * (q : ℤ) = (n : ℤ) * Nat.gcdB q m := by
          have : (q : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hqm
          calc (m : ℤ) * Nat.gcdB q m * (q : ℤ) = (q : ℤ) * (m : ℤ) * Nat.gcdB q m := by ring
            _ = (n : ℤ) * Nat.gcdB q m := by rw [this]
        rw [heq, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      rwa [zpow_natCast] at h1
    have hxpp_pow : xpp ^ m = 1 := by
      have h1 : xpp ^ (m : ℤ) = 1 := by
        change (x ^ ((q : ℤ) * Nat.gcdA q m)) ^ (m : ℤ) = 1
        rw [← zpow_mul]
        have heq : (q : ℤ) * Nat.gcdA q m * (m : ℤ) = (n : ℤ) * Nat.gcdA q m := by
          have : (q : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hqm
          calc (q : ℤ) * Nat.gcdA q m * (m : ℤ) = (q : ℤ) * (m : ℤ) * Nat.gcdA q m := by ring
            _ = (n : ℤ) * Nat.gcdA q m := by rw [this]
        rw [heq, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      rwa [zpow_natCast] at h1
    have hxp_ord : ∃ j : ℕ, orderOf xp = p ^ j := by
      have hdvd : orderOf xp ∣ p ^ k := orderOf_dvd_of_pow_eq_one hxp_pow
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨j, hj⟩
    have hxpp_ord : Nat.Coprime (orderOf xpp) p := by
      have hdvd : orderOf xpp ∣ m := orderOf_dvd_of_pow_eq_one hxpp_pow
      exact (hcop_pm.symm.coprime_dvd_left hdvd)
    refine ⟨(xp, xpp), ⟨hxp_mul, hxp_comm, hxp_ord, hxpp_ord⟩, ?_⟩
    rintro ⟨y, z⟩ ⟨hyz_mul, hyz_comm, ⟨ky, hky⟩, hz_cop⟩
    dsimp only at hyz_mul hyz_comm hky hz_cop
    have hy_comm_x : Commute y x := by
      change y * x = x * y
      rw [hyz_mul, mul_assoc, hyz_comm, ← mul_assoc]
    have hz_comm_x : Commute z x := by
      change z * x = x * z
      rw [hyz_mul, ← mul_assoc, hyz_comm, mul_assoc]
    have hy_comm_xp : Commute y xp := hy_comm_x.zpow_right _
    have hz_comm_xpp : Commute z xpp := hz_comm_x.zpow_right _
    set w : G := xp⁻¹ * y
    have hw_eq : w = xpp * z⁻¹ := by
      have h1 : xp * xpp = y * z := hxp_mul.symm.trans hyz_mul
      calc xp⁻¹ * y = xp⁻¹ * (y * z) * z⁻¹ := by group
        _ = xp⁻¹ * (xp * xpp) * z⁻¹ := by rw [h1]
        _ = xpp * z⁻¹ := by group
    have hw_pow1 : w ^ (q * p ^ ky) = 1 := by
      have hcomm1 : Commute xp⁻¹ y := hy_comm_xp.symm.inv_left
      rw [hcomm1.mul_pow, pow_mul, inv_pow, hxp_pow, inv_one, one_pow, one_mul,
        mul_comm, pow_mul, ← hky, pow_orderOf_eq_one, one_pow]
    have hw_pow2 : w ^ (orderOf xpp * orderOf z) = 1 := by
      rw [hw_eq]
      have hcomm2 : Commute xpp z⁻¹ := hz_comm_xpp.symm.inv_right
      rw [hcomm2.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
        mul_comm, pow_mul, inv_pow, pow_orderOf_eq_one, inv_one, one_pow]
    have hdvd1 : orderOf w ∣ p ^ (k + ky) := by
      have h := orderOf_dvd_of_pow_eq_one hw_pow1
      rwa [← pow_add] at h
    have hdvd2 : orderOf w ∣ orderOf xpp * orderOf z := orderOf_dvd_of_pow_eq_one hw_pow2
    have hcop_w : Nat.Coprime (orderOf w) (p ^ (k + ky)) :=
      ((hxpp_ord.mul_left hz_cop).coprime_dvd_left hdvd2).pow_right (k + ky)
    have hw_ord1 : orderOf w = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop_w dvd_rfl hdvd1
    have hw1 : w = 1 := orderOf_eq_one_iff.mp hw_ord1
    have hy_eq : y = xp := by
      calc y = xp * (xp⁻¹ * y) := by group
        _ = xp * w := rfl
        _ = xp * 1 := by rw [hw1]
        _ = xp := mul_one xp
    have hz_eq : z = xpp := by
      have hw1' : xpp * z⁻¹ = 1 := hw_eq.symm.trans hw1
      calc z = (xpp * z⁻¹)⁻¹ * xpp := by group
        _ = 1⁻¹ * xpp := by rw [hw1']
        _ = xpp := by group
    exact Prod.ext hy_eq hz_eq
  · intro g x xp xpp ⟨hmul, hcomm, ⟨k, hk⟩, hcop⟩
    have hconj_ord : ∀ y : G, orderOf (g * y * g⁻¹) = orderOf y := by
      intro y
      rw [orderOf_eq_orderOf_iff]
      intro m
      have hpow : (g * y * g⁻¹) ^ m = g * y ^ m * g⁻¹ := conj_pow
      rw [hpow]
      constructor
      · intro h
        calc y ^ m = g⁻¹ * (g * y ^ m * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [h]
          _ = 1 := by group
      · intro h
        rw [h]; group
    refine ⟨?_, ?_, ⟨k, ?_⟩, ?_⟩
    · rw [hmul]; group
    · calc g * xp * g⁻¹ * (g * xpp * g⁻¹) = g * (xp * xpp) * g⁻¹ := by group
        _ = g * (xpp * xp) * g⁻¹ := by rw [hcomm]
        _ = g * xpp * g⁻¹ * (g * xp * g⁻¹) := by group
    · rw [hconj_ord, hk]
    · rw [hconj_ord]
      exact hcop
