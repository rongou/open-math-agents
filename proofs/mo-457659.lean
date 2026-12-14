import OMAStatements.S_mo_457659
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_457659.main := by
  have hrat_eq : ∀ (p : ℕ) (hp : p.Prime),
      Function.Injective (OMA.S_mo_457659.locAtPrime p hp).subtype ∧
      ∀ r : ℚ, ∃ m : ℕ, 0 < m ∧ ∃ x : OMA.S_mo_457659.locAtPrime p hp, (x : ℚ) = (m : ℚ) * r := by
    intro p hp
    refine ⟨Subtype.val_injective, ?_⟩
    intro r
    refine ⟨r.den, r.pos, ⟨(r.num : ℚ), ?_⟩, ?_⟩
    · change ¬ p ∣ ((r.num : ℚ)).den
      simpa using hp.not_dvd_one
    · exact (Rat.mul_den_eq_num r).symm.trans (mul_comm r (r.den : ℚ))
  have hhom_zero : ∀ (p q : ℕ) (hp : p.Prime) (hq : q.Prime), p ≠ q →
      ∀ (f : OMA.S_mo_457659.locAtPrime p hp →+ OMA.S_mo_457659.locAtPrime q hq)
        (x : OMA.S_mo_457659.locAtPrime p hp), f x = 0 := by
    intro p q hp hq hne f x
    apply Subtype.ext
    change ((f x : OMA.S_mo_457659.locAtPrime q hq) : ℚ) = 0
    set y : ℚ := (f x : ℚ) with hy_def
    by_contra hy0
    have hnum_ne : y.num ≠ 0 := fun h0 => hy0 (Rat.num_eq_zero.mp h0)
    have hnat_pos : 0 < y.num.natAbs := Int.natAbs_pos.mpr hnum_ne
    let k : ℕ := y.num.natAbs + 1
    have hq_not_dvd : ¬ p ∣ q ^ k := by
      intro hdvd
      have hpq : p ∣ q := hp.dvd_of_dvd_pow hdvd
      exact hne ((hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one)
    have hdiv_mem : ((q ^ k : ℕ) : ℚ)⁻¹ * (x : ℚ) ∈ OMA.S_mo_457659.locAtPrime p hp := by
      change ¬ p ∣ (((q ^ k : ℕ) : ℚ)⁻¹ * (x : ℚ)).den
      intro hdvd
      have hmul_den : (((q ^ k : ℕ) : ℚ)⁻¹ * (x : ℚ)).den ∣ (((q ^ k : ℕ) : ℚ)⁻¹).den * (x : ℚ).den :=
        Rat.mul_den_dvd _ _
      have hinv_den : (((q ^ k : ℕ) : ℚ)⁻¹).den ∣ q ^ k := by
        have hpos : (q ^ k : ℕ) ≠ 0 := pow_ne_zero k hq.ne_zero
        have hrat : (((q ^ k : ℕ) : ℚ)⁻¹) = Rat.divInt 1 (q ^ k) := by
          rw [Rat.divInt_eq_div]
          simp
        rw [hrat]
        have hden : ((Rat.divInt 1 (q ^ k)).den : ℤ) ∣ ((q ^ k : ℕ) : ℤ) := by
          simpa using Rat.den_dvd 1 (q ^ k)
        exact Int.natCast_dvd_natCast.mp hden
      have hdvd' : p ∣ q ^ k * (x : ℚ).den :=
        dvd_trans (dvd_trans hdvd hmul_den) (Nat.mul_dvd_mul_right hinv_den (x : ℚ).den)
      rcases hp.dvd_mul.mp hdvd' with h1 | h2
      · exact hq_not_dvd h1
      · exact x.2 h2
    let z : OMA.S_mo_457659.locAtPrime p hp := ⟨((q ^ k : ℕ) : ℚ)⁻¹ * (x : ℚ), hdiv_mem⟩
    have hnsmul : (q ^ k) • z = x := by
      apply Subtype.ext
      change ((q ^ k : ℕ) : ℚ) * (((q ^ k : ℕ) : ℚ)⁻¹ * (x : ℚ)) = (x : ℚ)
      have hqk_ne : ((q ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hq.ne_zero)
      rw [← mul_assoc, mul_inv_cancel₀ hqk_ne, one_mul]
    have hfy : y = ((q ^ k : ℕ) : ℚ) * ((f z : OMA.S_mo_457659.locAtPrime q hq) : ℚ) := by
      have h := congrArg (fun a : OMA.S_mo_457659.locAtPrime q hq => (a : ℚ)) (map_nsmul f (q ^ k) z)
      rw [hnsmul] at h
      simpa [hy_def] using h
    set w : ℚ := (f z : ℚ)
    have hw_not_dvd : ¬ q ∣ w.den := (f z).2
    have hmul_eq : (y.num : ℚ) * (w.den : ℚ) = ((q ^ k : ℕ) : ℚ) * (w.num : ℚ) * (y.den : ℚ) := by
      have h1 : (y.num : ℚ) = y * (y.den : ℚ) := (Rat.mul_den_eq_num y).symm
      have h2 : (w.num : ℚ) = w * (w.den : ℚ) := (Rat.mul_den_eq_num w).symm
      rw [h1, h2, hfy]
      ring
    have hint_eq : y.num * (w.den : ℤ) = ((q ^ k : ℕ) : ℤ) * w.num * (y.den : ℤ) := by
      exact_mod_cast hmul_eq
    have hnat_eq : y.num.natAbs * w.den = q ^ k * (w.num.natAbs * y.den) := by
      have h := congrArg Int.natAbs hint_eq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
      rw [h, mul_assoc]
    have hdvd_prod : q ^ k ∣ y.num.natAbs * w.den := ⟨w.num.natAbs * y.den, hnat_eq⟩
    have hcop : Nat.Coprime (q ^ k) w.den :=
      (hq.coprime_iff_not_dvd.mpr hw_not_dvd).pow_left k
    have hdvd_num : q ^ k ∣ y.num.natAbs := hcop.dvd_of_dvd_mul_right hdvd_prod
    have hle : q ^ k ≤ y.num.natAbs := Nat.le_of_dvd hnat_pos hdvd_num
    have hpow_gt : k < q ^ k := by
      have h2k : k < 2 ^ k := Nat.lt_two_pow_self
      have h2q : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
      exact lt_of_lt_of_le h2k h2q
    omega
  intro p q hp hq hne
  exact ⟨hrat_eq p hp, hrat_eq q hq, hhom_zero p q hp hq hne, hhom_zero q p hq hp hne.symm⟩
