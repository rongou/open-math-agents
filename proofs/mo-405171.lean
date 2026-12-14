import OMAStatements.S_mo_405171
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Pigeonhole

theorem OMA.solution : type_of% @OMA.S_mo_405171.main := by
  intro F _ _
  constructor
  · intro d hd
    have hsurj_iff : Function.Surjective (fun x : F => x ^ d) ↔
        Function.Injective (fun x : F => x ^ d) :=
      Finite.injective_iff_surjective.symm
    rw [hsurj_iff]
    let m := Fintype.card F - 1
    have hm_card : Nat.card Fˣ = m := by
      rw [Nat.card_units, Nat.card_eq_fintype_card]
    constructor
    · intro hinj
      by_contra hncop
      have hm_pos : 0 < m := by
        rw [← hm_card]
        exact Nat.card_pos
      let q := Nat.gcd d m
      have hq_ne1 : q ≠ 1 := hncop
      have hq_pos : 0 < q := Nat.gcd_pos_of_pos_right d hm_pos
      have hq_gt1 : 1 < q := by omega
      have hq_dvd_d : q ∣ d := Nat.gcd_dvd_left d m
      have hq_dvd_m : q ∣ m := Nat.gcd_dvd_right d m
      have : IsCyclic Fˣ := inferInstance
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
      rw [hm_card] at hg
      let u := g ^ (m / q)
      have hm_div_lt : m / q < m := Nat.div_lt_self hm_pos hq_gt1
      have hm_div_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_pos hq_dvd_m) hq_pos
      have hu_ne1 : u ≠ 1 := by
        intro h1
        have hdvd : orderOf g ∣ m / q := orderOf_dvd_of_pow_eq_one h1
        rw [hg] at hdvd
        have hle := Nat.le_of_dvd hm_div_pos hdvd
        omega
      have hpow : u ^ d = 1 := by
        show (g ^ (m / q)) ^ d = 1
        rw [← pow_mul]
        have hdiv : orderOf g ∣ (m / q) * d := by
          rw [hg]
          obtain ⟨r, hr⟩ := hq_dvd_d
          refine ⟨r, ?_⟩
          calc (m / q) * d = (m / q) * (q * r) := by rw [hr]
            _ = (m / q * q) * r := by ring
            _ = m * r := by rw [Nat.div_mul_cancel hq_dvd_m]
        exact orderOf_dvd_iff_pow_eq_one.mp hdiv
      have heq : (u : F) ^ d = (1 : F) ^ d := by
        rw [one_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
      have hval : (u : F) = 1 := hinj heq
      exact hu_ne1 (Units.ext hval)
    · intro hcop x y hxy
      dsimp only at hxy
      by_cases hx : x = 0
      · subst hx
        have h0 : (0 : F) ^ d = 0 := zero_pow (by omega)
        rw [h0] at hxy
        exact (eq_zero_of_pow_eq_zero hxy.symm).symm
      · have hy : y ≠ 0 := by
          intro hy0
          subst hy0
          rw [zero_pow (by omega)] at hxy
          exact hx (eq_zero_of_pow_eq_zero hxy)
        let u := Units.mk0 x hx
        let v := Units.mk0 y hy
        have hpow : (u * v⁻¹) ^ d = 1 := by
          rw [mul_pow, inv_pow, mul_inv_eq_one]
          apply Units.ext
          simpa [u, v] using hxy
        have hdvd_d : orderOf (u * v⁻¹) ∣ d := orderOf_dvd_of_pow_eq_one hpow
        have hdvd_m : orderOf (u * v⁻¹) ∣ m := by
          rw [← hm_card]
          exact orderOf_dvd_natCard (u * v⁻¹)
        have hdvd_1 : orderOf (u * v⁻¹) ∣ 1 := by
          rw [← hcop.gcd_eq_one]
          exact Nat.dvd_gcd hdvd_d hdvd_m
        have hord1 : orderOf (u * v⁻¹) = 1 := Nat.eq_one_of_dvd_one hdvd_1
        have huv : u * v⁻¹ = 1 := orderOf_eq_one_iff.mp hord1
        have heq : u = v := mul_inv_eq_one.mp huv
        exact congrArg Units.val heq
  · intro p _ _
    have hinj : Function.Injective (fun x : F => x ^ p) :=
      (frobenius F p).injective
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
