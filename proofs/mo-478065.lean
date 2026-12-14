import OMAStatements.S_mo_478065

namespace OMA.P_mo_478065

open OMA.S_mo_478065

/-! ### Section 1: Part 1 — Arithmetic Trichotomy and Non-Vanishing Invariants -/

private theorem nat_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℚ) < (n : ℚ) := by
  exact_mod_cast (by omega : 0 < n)

private theorem nat_ne_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) : (n : ℚ) ≠ 0 :=
  ne_of_gt (nat_pos_of_two_le hn)

private theorem orbifoldEulerChar_mul {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    orbifoldEulerChar p q r * ((p : ℚ) * (q : ℚ) * (r : ℚ)) =
    (q : ℚ) * (r : ℚ) + (p : ℚ) * (r : ℚ) + (p : ℚ) * (q : ℚ) - (p : ℚ) * (q : ℚ) * (r : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := nat_ne_zero_of_two_le hp
  have hq0 : (q : ℚ) ≠ 0 := nat_ne_zero_of_two_le hq
  have hr0 : (r : ℚ) ≠ 0 := nat_ne_zero_of_two_le hr
  unfold orbifoldEulerChar
  have h1 : (1 / (p : ℚ)) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (q : ℚ) * (r : ℚ) := by
    rw [one_div, mul_assoc, inv_mul_cancel_left₀ hp0]
  have h2 : (1 / (q : ℚ)) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (p : ℚ) * (r : ℚ) := by
    rw [one_div, mul_comm (p : ℚ) (q : ℚ), mul_assoc, inv_mul_cancel_left₀ hq0]
  have h3 : (1 / (r : ℚ)) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (p : ℚ) * (q : ℚ) := by
    rw [one_div, mul_comm ((p : ℚ) * (q : ℚ)) (r : ℚ), inv_mul_cancel_left₀ hr0]
  rw [sub_mul, add_mul, add_mul, h1, h2, h3, one_mul]

private theorem orbifoldEulerChar_ne_zero {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hcop : PairwiseCoprime p q r) :
    orbifoldEulerChar p q r ≠ 0 := by
  intro h0
  have hmul := orbifoldEulerChar_mul hp hq hr
  rw [h0, zero_mul] at hmul
  have heqQ : ((q * r + p * r + p * q : ℕ) : ℚ) = ((p * q * r : ℕ) : ℚ) := by
    push_cast
    exact (sub_eq_zero.mp hmul.symm)
  have heq : q * r + p * r + p * q = p * q * r := by exact_mod_cast heqQ
  have hpdvd : p ∣ q * r := by
    have h1 : p ∣ p * q * r := dvd_mul_of_dvd_left (dvd_mul_right p q) r
    have h2 : p ∣ p * r + p * q := dvd_add (dvd_mul_right p r) (dvd_mul_right p q)
    have h3 : q * r + (p * r + p * q) = p * q * r := by omega
    exact (Nat.dvd_add_left h2).mp (h3 ▸ h1)
  have hcop_p_qr : Nat.Coprime p (q * r) := hcop.1.mul_right hcop.2.2.symm
  have hdvd1 : p ∣ 1 := by
    have hgcd := Nat.dvd_gcd (dvd_refl p) hpdvd
    rwa [hcop_p_qr.gcd_eq_one] at hgcd
  have hple1 : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
  omega

private theorem orbifoldEulerChar_pos_iff {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hcop : PairwiseCoprime p q r)
    (hlt : p < q ∧ q < r) :
    0 < orbifoldEulerChar p q r ↔ p = 2 ∧ q = 3 ∧ r = 5 := by
  constructor
  · intro hpos
    have hpqr_pos : (0 : ℚ) < (p : ℚ) * (q : ℚ) * (r : ℚ) :=
      mul_pos (mul_pos (nat_pos_of_two_le hp) (nat_pos_of_two_le hq)) (nat_pos_of_two_le hr)
    have hmul_pos : 0 < orbifoldEulerChar p q r * ((p : ℚ) * (q : ℚ) * (r : ℚ)) :=
      mul_pos hpos hpqr_pos
    rw [orbifoldEulerChar_mul hp hq hr] at hmul_pos
    have hineqQ : ((p * q * r : ℕ) : ℚ) < ((q * r + p * r + p * q : ℕ) : ℚ) := by
      push_cast
      exact sub_pos.mp hmul_pos
    have hineq : p * q * r < q * r + p * r + p * q := by exact_mod_cast hineqQ
    have hp2 : p = 2 := by
      by_contra hne
      have hp3 : 3 ≤ p := by omega
      have h1 : p * r < q * r := Nat.mul_lt_mul_of_pos_right hlt.1 (by omega)
      have h2 : p * q < q * r := by
        rw [Nat.mul_comm p q]
        exact Nat.mul_lt_mul_of_pos_left (by omega : p < r) (by omega)
      have h3 : 3 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right (q * r) hp3
      have h4 : p * (q * r) = p * q * r := (Nat.mul_assoc p q r).symm
      omega
    subst hp2
    have hqr : q * r < 2 * r + 2 * q := by
      have : 2 * q * r = 2 * (q * r) := Nat.mul_assoc 2 q r
      omega
    have hq3 : q = 3 := by
      by_contra hne
      have hq4 : 4 ≤ q := by omega
      have h1 : 4 * r ≤ q * r := Nat.mul_le_mul_right r hq4
      omega
    subst hq3
    have hr_lt : r < 6 := by omega
    have hr_cases : r = 4 ∨ r = 5 := by omega
    rcases hr_cases with rfl | rfl
    · exfalso
      have h24 : Nat.Coprime 4 2 := hcop.2.2
      exact absurd h24 (by decide)
    · exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have h30_pos : (0 : ℚ) < (2 : ℚ) * (3 : ℚ) * (5 : ℚ) := by
      exact_mod_cast (by decide : 0 < 2 * 3 * 5)
    have hmul := orbifoldEulerChar_mul (p := 2) (q := 3) (r := 5) (by omega) (by omega) (by omega)
    have hrhs : ((3 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) + ((2 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) +
        ((2 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) - ((2 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) = 1 := by
      exact_mod_cast (by decide : (3 * 5 + 2 * 5 + 2 * 3 : ℤ) - 2 * 3 * 5 = 1)
    rw [hrhs] at hmul
    exact pos_of_mul_pos_left (hmul.symm ▸ zero_lt_one) (le_of_lt h30_pos)

private theorem int_gcd_homologyOrder_factor {e0 : ℤ} {a b c : ℕ}
    (ha : Nat.Coprime a b) (hc : Nat.Coprime a c) :
    Int.gcd (e0 * (a : ℤ) * (b : ℤ) * (c : ℤ) + (a : ℤ) * (b : ℤ) +
      (b : ℤ) * (c : ℤ) + (c : ℤ) * (a : ℤ)) a = 1 := by
  have h1 : e0 * (a : ℤ) * (b : ℤ) * (c : ℤ) + (a : ℤ) * (b : ℤ) +
      (b : ℤ) * (c : ℤ) + (c : ℤ) * (a : ℤ) =
      (b : ℤ) * (c : ℤ) + (a : ℤ) * (e0 * (b : ℤ) * (c : ℤ) + (b : ℤ) + (c : ℤ)) := by
    rw [mul_add, mul_add]
    have hmul1 : (a : ℤ) * (e0 * (b : ℤ) * (c : ℤ)) = e0 * (a : ℤ) * (b : ℤ) * (c : ℤ) := by
      ac_rfl
    have hmul2 : (a : ℤ) * (c : ℤ) = (c : ℤ) * (a : ℤ) := mul_comm _ _
    rw [hmul1, hmul2]
    ac_rfl
  set N : ℤ := e0 * (a : ℤ) * (b : ℤ) * (c : ℤ) + (a : ℤ) * (b : ℤ) +
      (b : ℤ) * (c : ℤ) + (c : ℤ) * (a : ℤ)
  have hdvd_nat : ∀ d : ℕ, d ∣ N.natAbs → d ∣ a → d ∣ 1 := by
    intro d hdN hda
    have hdN_int : (d : ℤ) ∣ N := Int.ofNat_dvd_left.mpr hdN
    have hda_int : (d : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr hda
    have hdbc_int : (d : ℤ) ∣ (b : ℤ) * (c : ℤ) := by
      have hterm : (d : ℤ) ∣ (a : ℤ) * (e0 * (b : ℤ) * (c : ℤ) + (b : ℤ) + (c : ℤ)) :=
        dvd_mul_of_dvd_left hda_int _
      have hsum : (d : ℤ) ∣ (b : ℤ) * (c : ℤ) + (a : ℤ) * (e0 * (b : ℤ) * (c : ℤ) + (b : ℤ) + (c : ℤ)) :=
        h1 ▸ hdN_int
      exact (Int.dvd_add_left hterm).mp hsum
    have hdbc : d ∣ b * c := by
      have : (d : ℤ) ∣ ((b * c : ℕ) : ℤ) := by simpa [Int.natCast_mul] using hdbc_int
      exact Int.ofNat_dvd.mp this
    have hcop_abc : Nat.Coprime a (b * c) := ha.mul_right hc
    have hgcd := Nat.dvd_gcd hda hdbc
    rwa [hcop_abc.gcd_eq_one] at hgcd
  exact Nat.eq_one_of_dvd_one (hdvd_nat (Int.gcd N a) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

private theorem int_gcd_homologyOrder_pqr {e0 : ℤ} {p q r : ℕ} (hcop : PairwiseCoprime p q r) :
    Int.gcd (homologyOrder e0 p q r) (p * q * r) = 1 := by
  have hp : Nat.Coprime (homologyOrder e0 p q r).natAbs p := by
    change Int.gcd (homologyOrder e0 p q r) p = 1
    exact int_gcd_homologyOrder_factor hcop.1 hcop.2.2.symm
  have hq : Nat.Coprime (homologyOrder e0 p q r).natAbs q := by
    have hperm : homologyOrder e0 p q r =
        e0 * (q : ℤ) * (r : ℤ) * (p : ℤ) + (q : ℤ) * (r : ℤ) +
        (r : ℤ) * (p : ℤ) + (p : ℤ) * (q : ℤ) := by
      unfold homologyOrder
      have h1 : e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) = e0 * (q : ℤ) * (r : ℤ) * (p : ℤ) := by ac_rfl
      rw [h1]; ac_rfl
    change Int.gcd (homologyOrder e0 p q r) q = 1
    rw [hperm]
    exact int_gcd_homologyOrder_factor hcop.2.1 hcop.1.symm
  have hr : Nat.Coprime (homologyOrder e0 p q r).natAbs r := by
    have hperm : homologyOrder e0 p q r =
        e0 * (r : ℤ) * (p : ℤ) * (q : ℤ) + (r : ℤ) * (p : ℤ) +
        (p : ℤ) * (q : ℤ) + (q : ℤ) * (r : ℤ) := by
      unfold homologyOrder
      have h1 : e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) = e0 * (r : ℤ) * (p : ℤ) * (q : ℤ) := by ac_rfl
      rw [h1]; ac_rfl
    change Int.gcd (homologyOrder e0 p q r) r = 1
    rw [hperm]
    exact int_gcd_homologyOrder_factor hcop.2.2 hcop.2.1.symm
  exact (hp.mul_right hq).mul_right hr

private theorem homologyOrder_ne_zero {e0 : ℤ} {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hcop : PairwiseCoprime p q r) :
    homologyOrder e0 p q r ≠ 0 := by
  intro h0
  have hgcd := int_gcd_homologyOrder_pqr (e0 := e0) hcop
  rw [h0] at hgcd
  have h1 : Int.gcd 0 ((p : ℤ) * (q : ℤ) * (r : ℤ)) = p * q * r := by
    simp only [Int.gcd, Int.natAbs_zero, Nat.gcd_zero_left]
    rw [← Int.natCast_mul, ← Int.natCast_mul]
    exact Int.natAbs_natCast (p * q * r)
  rw [h1] at hgcd
  have hge : 2 ≤ p * q * r := by
    have h2 : 2 ≤ p * q := le_trans hp (Nat.le_mul_of_pos_right p (by omega))
    exact le_trans h2 (Nat.le_mul_of_pos_right (p * q) (by omega))
  omega

private theorem seifertEulerNumber_standard_eq {e0 : ℤ} {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    seifertEulerNumber (standardSeifert e0 p q r hp hq hr) =
    -(homologyOrder e0 p q r : ℚ) / ((p : ℚ) * (q : ℚ) * (r : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := nat_ne_zero_of_two_le hp
  have hq0 : (q : ℚ) ≠ 0 := nat_ne_zero_of_two_le hq
  have hr0 : (r : ℚ) ≠ 0 := nat_ne_zero_of_two_le hr
  have hpqr0 : (p : ℚ) * (q : ℚ) * (r : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero hp0 hq0) hr0
  rw [eq_div_iff hpqr0]
  unfold seifertEulerNumber standardSeifert homologyOrder
  simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have h1 : (1 / (p : ℚ)) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (q : ℚ) * (r : ℚ) := by
    rw [one_div, mul_assoc, inv_mul_cancel_left₀ hp0]
  have h2 : (1 / (q : ℚ)) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (p : ℚ) * (r : ℚ) := by
    rw [one_div, mul_comm (p : ℚ) (q : ℚ), mul_assoc, inv_mul_cancel_left₀ hq0]
  have h3 : (1 / (r : ℚ)) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (p : ℚ) * (q : ℚ) := by
    rw [one_div, mul_comm ((p : ℚ) * (q : ℚ)) (r : ℚ), inv_mul_cancel_left₀ hr0]
  rw [neg_mul, add_mul, add_mul, add_mul, h1, h2, h3]
  congr 1
  have hm1 : (e0 : ℚ) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (e0 : ℚ) * (p : ℚ) * (q : ℚ) * (r : ℚ) := by
    ac_rfl
  have hm2 : (p : ℚ) * (r : ℚ) = (r : ℚ) * (p : ℚ) := mul_comm _ _
  rw [hm1, hm2]
  ac_rfl

private theorem seifertEulerNumber_standard_ne_zero {e0 : ℤ} {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hcop : PairwiseCoprime p q r) :
    seifertEulerNumber (standardSeifert e0 p q r hp hq hr) ≠ 0 := by
  rw [seifertEulerNumber_standard_eq hp hq hr]
  have hpqr0 : (p : ℚ) * (q : ℚ) * (r : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (nat_ne_zero_of_two_le hp) (nat_ne_zero_of_two_le hq))
      (nat_ne_zero_of_two_le hr)
  have hN0 : (homologyOrder e0 p q r : ℚ) ≠ 0 := by
    exact_mod_cast homologyOrder_ne_zero (e0 := e0) hp hq hr hcop
  exact div_ne_zero (neg_ne_zero.mpr hN0) hpqr0

/-! ### Section 2: Part 2 — Rigidity of Regular Base Orbifold Covers -/

private theorem prod_two_ge_six {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) :
    6 ≤ a * b := by
  by_cases ha2 : a = 2
  · subst ha2
    have hb3 : 3 ≤ b := by
      by_contra hlt
      have hb2 : b = 2 := by omega
      subst hb2
      exact absurd hcop (by decide)
    have : 2 * 3 ≤ 2 * b := Nat.mul_le_mul_left 2 hb3
    omega
  · have ha3 : 3 ≤ a := by omega
    have h1 : 3 * 2 ≤ a * b := Nat.mul_le_mul ha3 hb
    omega

private theorem div_ge_of_mul_dvd {a b m : ℕ} (hm : 0 < m) (hdvd : a * b ∣ m) :
    b ≤ m / a := by
  rcases hdvd with ⟨k, hk⟩
  have ha : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_mul, zero_mul] at hk
    omega
  have hkpos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hdiv : m / a = b * k := by
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ ha]
  rw [hdiv]
  exact Nat.le_mul_of_pos_right b (by omega)

private theorem part2_base_rigidity {p q r : ℕ}
    (hcop : PairwiseCoprime p q r)
    {G : Type} [Group G] [Fintype G] (C : RegularOrbifoldCover p q r G) :
    orderOf C.g1 * orderOf C.g2 * orderOf C.g3 ∣ C.degree ∧
    (1 < C.degree →
      2 ≤ orderOf C.g1 ∧ 2 ≤ orderOf C.g2 ∧ 2 ≤ orderOf C.g3 ∧
      (C.numExceptionalFibers = 0 ∨ 6 ≤ C.numExceptionalFibers) ∧
      C.numExceptionalFibers ≠ 3) := by
  set d1 := orderOf C.g1
  set d2 := orderOf C.g2
  set d3 := orderOf C.g3
  set m := Fintype.card G
  have hd1p : d1 ∣ p := orderOf_dvd_of_pow_eq_one C.hp
  have hd2q : d2 ∣ q := orderOf_dvd_of_pow_eq_one C.hq
  have hd3r : d3 ∣ r := orderOf_dvd_of_pow_eq_one C.hr
  have hd1m : d1 ∣ m := orderOf_dvd_card
  have hd2m : d2 ∣ m := orderOf_dvd_card
  have hd3m : d3 ∣ m := orderOf_dvd_card
  have hcop12 : Nat.Coprime d1 d2 := (hcop.1.coprime_dvd_left hd1p).coprime_dvd_right hd2q
  have hcop23 : Nat.Coprime d2 d3 := (hcop.2.1.coprime_dvd_left hd2q).coprime_dvd_right hd3r
  have hcop31 : Nat.Coprime d3 d1 := (hcop.2.2.coprime_dvd_left hd3r).coprime_dvd_right hd1p
  have hdvd12 : d1 * d2 ∣ m := hcop12.mul_dvd_of_dvd_of_dvd hd1m hd2m
  have hdvd123 : d1 * d2 * d3 ∣ m := (hcop31.symm.mul_left hcop23).mul_dvd_of_dvd_of_dvd hdvd12 hd3m
  refine ⟨hdvd123, ?_⟩
  intro hm1
  have htriv_contra : C.g1 = 1 → C.g2 = 1 → C.g3 = 1 → False := by
    intro h1 h2 h3
    have hsub : Subgroup.closure ({C.g1, C.g2, C.g3} : Set G) ≤ ⊥ := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [h1, h2, h3]
    rw [C.hgen] at hsub
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hm1
    have hx1 : x = 1 := Subgroup.mem_bot.mp (hsub (Subgroup.mem_top x))
    have hy1 : y = 1 := Subgroup.mem_bot.mp (hsub (Subgroup.mem_top y))
    exact hxy (hx1.trans hy1.symm)
  have hd1_ne1 : d1 ≠ 1 := by
    intro h1
    have hg1 : C.g1 = 1 := orderOf_eq_one_iff.mp h1
    have hg23 : C.g2 * C.g3 = 1 := by simpa [hg1] using C.hprod
    have hg3inv : C.g3 = C.g2⁻¹ := eq_inv_of_mul_eq_one_right hg23
    have hd23 : d2 = d3 := by
      change orderOf C.g2 = orderOf C.g3
      rw [hg3inv, orderOf_inv]
    have hd2_1 : d2 = 1 := by
      have h : Nat.gcd d2 d2 = 1 := hd23 ▸ hcop23
      rwa [Nat.gcd_self] at h
    have hd3_1 : d3 = 1 := hd23.symm.trans hd2_1
    exact htriv_contra hg1 (orderOf_eq_one_iff.mp hd2_1) (orderOf_eq_one_iff.mp hd3_1)
  have hd2_ne1 : d2 ≠ 1 := by
    intro h2
    have hg2 : C.g2 = 1 := orderOf_eq_one_iff.mp h2
    have hg13 : C.g1 * C.g3 = 1 := by simpa [hg2] using C.hprod
    have hg3inv : C.g3 = C.g1⁻¹ := eq_inv_of_mul_eq_one_right hg13
    have hd13 : d1 = d3 := by
      change orderOf C.g1 = orderOf C.g3
      rw [hg3inv, orderOf_inv]
    have hd1_1 : d1 = 1 := by
      have h : Nat.gcd d1 d1 = 1 := hd13 ▸ hcop31.symm
      rwa [Nat.gcd_self] at h
    have hd3_1 : d3 = 1 := hd13.symm.trans hd1_1
    exact htriv_contra (orderOf_eq_one_iff.mp hd1_1) hg2 (orderOf_eq_one_iff.mp hd3_1)
  have hd3_ne1 : d3 ≠ 1 := by
    intro h3
    have hg3 : C.g3 = 1 := orderOf_eq_one_iff.mp h3
    have hg12 : C.g1 * C.g2 = 1 := by simpa [hg3] using C.hprod
    have hg2inv : C.g2 = C.g1⁻¹ := eq_inv_of_mul_eq_one_right hg12
    have hd12 : d1 = d2 := by
      change orderOf C.g1 = orderOf C.g2
      rw [hg2inv, orderOf_inv]
    have hd1_1 : d1 = 1 := by
      have h : Nat.gcd d1 d1 = 1 := hd12 ▸ hcop12
      rwa [Nat.gcd_self] at h
    have hd2_1 : d2 = 1 := hd12.symm.trans hd1_1
    exact htriv_contra (orderOf_eq_one_iff.mp hd1_1) (orderOf_eq_one_iff.mp hd2_1) hg3
  have hd1_ge2 : 2 ≤ d1 := by have := orderOf_pos C.g1; omega
  have hd2_ge2 : 2 ≤ d2 := by have := orderOf_pos C.g2; omega
  have hd3_ge2 : 2 ≤ d3 := by have := orderOf_pos C.g3; omega
  have hmpos : 0 < m := Nat.lt_trans Nat.zero_lt_one hm1
  have hq1 : 6 ≤ m / d1 := by
    have h1 : d1 * (d2 * d3) ∣ m := by rwa [← mul_assoc]
    exact le_trans (prod_two_ge_six hd2_ge2 hd3_ge2 hcop23) (div_ge_of_mul_dvd hmpos h1)
  have hq2 : 6 ≤ m / d2 := by
    have h2 : d2 * (d1 * d3) ∣ m := by
      have : d2 * (d1 * d3) = d1 * d2 * d3 := by ac_rfl
      rwa [this]
    exact le_trans (prod_two_ge_six hd1_ge2 hd3_ge2 hcop31.symm) (div_ge_of_mul_dvd hmpos h2)
  have hq3 : 6 ≤ m / d3 := by
    have h3 : d3 * (d1 * d2) ∣ m := by
      have : d3 * (d1 * d2) = d1 * d2 * d3 := by ac_rfl
      rwa [this]
    exact le_trans (prod_two_ge_six hd1_ge2 hd2_ge2 hcop12) (div_ge_of_mul_dvd hmpos h3)
  have hnum : C.numExceptionalFibers = 0 ∨ 6 ≤ C.numExceptionalFibers := by
    unfold RegularOrbifoldCover.numExceptionalFibers
    change (if d1 < p then m / d1 else 0) + (if d2 < q then m / d2 else 0) +
      (if d3 < r then m / d3 else 0) = 0 ∨
      6 ≤ (if d1 < p then m / d1 else 0) + (if d2 < q then m / d2 else 0) +
      (if d3 < r then m / d3 else 0)
    by_cases h1 : d1 < p <;> by_cases h2 : d2 < q <;> by_cases h3 : d3 < r
    all_goals simp only [h1, h2, h3, ↓reduceIte]
    · right; omega
    · right; omega
    · right; omega
    · right; omega
    · right; omega
    · right; omega
    · right; omega
    · trivial
  refine ⟨hd1_ge2, hd2_ge2, hd3_ge2, hnum, ?_⟩
  rcases hnum with h0 | h6 <;> omega

/-! ### Section 3: Part 3 — Classification of Pure-Fiber Covers and Explicit Degree Formulas -/

private theorem zmod_unit_of_dvd_homologyOrder {e0 : ℤ} {p q r ℓ : ℕ}
    (hcop : PairwiseCoprime p q r) (hdvd : (ℓ : ℤ) ∣ homologyOrder e0 p q r) :
    Nat.Coprime ℓ p ∧ Nat.Coprime ℓ q ∧ Nat.Coprime ℓ r := by
  have hgcd := int_gcd_homologyOrder_pqr (e0 := e0) hcop
  have hdvd_nat : ℓ ∣ (homologyOrder e0 p q r).natAbs := Int.ofNat_dvd_left.mp hdvd
  have hcop_l_pqr : Nat.Coprime ℓ (p * q * r) :=
    Nat.Coprime.coprime_dvd_left hdvd_nat hgcd
  exact ⟨hcop_l_pqr.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right p q) r),
         hcop_l_pqr.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left q p) r),
         hcop_l_pqr.coprime_dvd_right (dvd_mul_left r (p * q))⟩

private theorem pureFiberQuotient_nonempty_iff {e0 : ℤ} {p q r ℓ : ℕ}
    (hcop : PairwiseCoprime p q r) :
    Nonempty (PureFiberQuotient e0 p q r ℓ) ↔ (ℓ : ℤ) ∣ homologyOrder e0 p q r := by
  constructor
  · rintro ⟨φ⟩
    have hpa : (p : ZMod ℓ) * φ.fa = -1 := eq_neg_of_add_eq_zero_left φ.ha
    have hqb : (q : ZMod ℓ) * φ.fb = -1 := eq_neg_of_add_eq_zero_left φ.hb
    have hrc : (r : ZMod ℓ) * φ.fc = -1 := eq_neg_of_add_eq_zero_left φ.hc
    have hmul : ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * (φ.fa + φ.fb + φ.fc) =
        ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * (e0 : ZMod ℓ) :=
      congrArg (fun x => ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * x) φ.habc
    have h1 : ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * φ.fa = -((q : ZMod ℓ) * (r : ZMod ℓ)) := by
      calc ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * φ.fa
          = ((q : ZMod ℓ) * (r : ZMod ℓ)) * ((p : ZMod ℓ) * φ.fa) := by ac_rfl
        _ = ((q : ZMod ℓ) * (r : ZMod ℓ)) * (-1) := by rw [hpa]
        _ = -((q : ZMod ℓ) * (r : ZMod ℓ)) := by simp
    have h2 : ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * φ.fb = -((r : ZMod ℓ) * (p : ZMod ℓ)) := by
      calc ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * φ.fb
          = ((r : ZMod ℓ) * (p : ZMod ℓ)) * ((q : ZMod ℓ) * φ.fb) := by ac_rfl
        _ = ((r : ZMod ℓ) * (p : ZMod ℓ)) * (-1) := by rw [hqb]
        _ = -((r : ZMod ℓ) * (p : ZMod ℓ)) := by simp
    have h3 : ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * φ.fc = -((p : ZMod ℓ) * (q : ZMod ℓ)) := by
      calc ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * φ.fc
          = ((p : ZMod ℓ) * (q : ZMod ℓ)) * ((r : ZMod ℓ) * φ.fc) := by ac_rfl
        _ = ((p : ZMod ℓ) * (q : ZMod ℓ)) * (-1) := by rw [hrc]
        _ = -((p : ZMod ℓ) * (q : ZMod ℓ)) := by simp
    rw [mul_add, mul_add, h1, h2, h3] at hmul
    have hzero : ((homologyOrder e0 p q r : ℤ) : ZMod ℓ) = 0 := by
      unfold homologyOrder
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      have he0 : (e0 : ZMod ℓ) * (p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ) =
          ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * (e0 : ZMod ℓ) := by ac_rfl
      rw [he0, ← hmul]
      have : -((q : ZMod ℓ) * (r : ZMod ℓ)) + -((r : ZMod ℓ) * (p : ZMod ℓ)) +
          -((p : ZMod ℓ) * (q : ZMod ℓ)) + (p : ZMod ℓ) * (q : ZMod ℓ) +
          (q : ZMod ℓ) * (r : ZMod ℓ) + (r : ZMod ℓ) * (p : ZMod ℓ) = 0 := by
        have ha1 : -((p : ZMod ℓ) * (q : ZMod ℓ)) + (p : ZMod ℓ) * (q : ZMod ℓ) = 0 := neg_add_cancel _
        have ha2 : -((q : ZMod ℓ) * (r : ZMod ℓ)) + (q : ZMod ℓ) * (r : ZMod ℓ) = 0 := neg_add_cancel _
        have ha3 : -((r : ZMod ℓ) * (p : ZMod ℓ)) + (r : ZMod ℓ) * (p : ZMod ℓ) = 0 := neg_add_cancel _
        calc -((q : ZMod ℓ) * (r : ZMod ℓ)) + -((r : ZMod ℓ) * (p : ZMod ℓ)) +
              -((p : ZMod ℓ) * (q : ZMod ℓ)) + (p : ZMod ℓ) * (q : ZMod ℓ) +
              (q : ZMod ℓ) * (r : ZMod ℓ) + (r : ZMod ℓ) * (p : ZMod ℓ)
            = (-((p : ZMod ℓ) * (q : ZMod ℓ)) + (p : ZMod ℓ) * (q : ZMod ℓ)) +
              (-((q : ZMod ℓ) * (r : ZMod ℓ)) + (q : ZMod ℓ) * (r : ZMod ℓ)) +
              (-((r : ZMod ℓ) * (p : ZMod ℓ)) + (r : ZMod ℓ) * (p : ZMod ℓ)) := by ac_rfl
          _ = 0 := by rw [ha1, ha2, ha3, add_zero, add_zero]
      exact this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (homologyOrder e0 p q r) ℓ).mp hzero
  · intro hdvd
    obtain ⟨hlp, hlq, hlr⟩ := zmod_unit_of_dvd_homologyOrder hcop hdvd
    have hup : IsUnit (p : ZMod ℓ) := (ZMod.isUnit_iff_coprime p ℓ).mpr hlp.symm
    have huq : IsUnit (q : ZMod ℓ) := (ZMod.isUnit_iff_coprime q ℓ).mpr hlq.symm
    have hur : IsUnit (r : ZMod ℓ) := (ZMod.isUnit_iff_coprime r ℓ).mpr hlr.symm
    let up := hup.unit
    let uq := huq.unit
    let ur := hur.unit
    have hup_val : (up : ZMod ℓ) = (p : ZMod ℓ) := hup.unit_spec
    have huq_val : (uq : ZMod ℓ) = (q : ZMod ℓ) := huq.unit_spec
    have hur_val : (ur : ZMod ℓ) = (r : ZMod ℓ) := hur.unit_spec
    let fa : ZMod ℓ := -((up⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)
    let fb : ZMod ℓ := -((uq⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)
    let fc : ZMod ℓ := -((ur⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)
    have hfa : (p : ZMod ℓ) * fa + 1 = 0 := by
      dsimp only [fa]
      rw [← hup_val, mul_neg, Units.mul_inv, neg_add_cancel]
    have hfb : (q : ZMod ℓ) * fb + 1 = 0 := by
      dsimp only [fb]
      rw [← huq_val, mul_neg, Units.mul_inv, neg_add_cancel]
    have hfc : (r : ZMod ℓ) * fc + 1 = 0 := by
      dsimp only [fc]
      rw [← hur_val, mul_neg, Units.mul_inv, neg_add_cancel]
    have habc : fa + fb + fc = (e0 : ZMod ℓ) := by
      have hN0 : ((homologyOrder e0 p q r : ℤ) : ZMod ℓ) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (homologyOrder e0 p q r) ℓ).mpr hdvd
      have hprod_eq : ((up * uq * ur : (ZMod ℓ)ˣ) : ZMod ℓ) * (fa + fb + fc) =
          ((up * uq * ur : (ZMod ℓ)ˣ) : ZMod ℓ) * (e0 : ZMod ℓ) := by
        have hval : ((up * uq * ur : (ZMod ℓ)ˣ) : ZMod ℓ) = (p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ) := by
          simp [hup_val, huq_val, hur_val]
        rw [hval, mul_add, mul_add]
        have hpa : (p : ZMod ℓ) * fa = -1 := eq_neg_of_add_eq_zero_left hfa
        have hqb : (q : ZMod ℓ) * fb = -1 := eq_neg_of_add_eq_zero_left hfb
        have hrc : (r : ZMod ℓ) * fc = -1 := eq_neg_of_add_eq_zero_left hfc
        have h1 : ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * fa = -((q : ZMod ℓ) * (r : ZMod ℓ)) := by
          calc ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * fa
              = ((q : ZMod ℓ) * (r : ZMod ℓ)) * ((p : ZMod ℓ) * fa) := by ac_rfl
            _ = -((q : ZMod ℓ) * (r : ZMod ℓ)) := by rw [hpa]; simp
        have h2 : ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * fb = -((r : ZMod ℓ) * (p : ZMod ℓ)) := by
          calc ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * fb
              = ((r : ZMod ℓ) * (p : ZMod ℓ)) * ((q : ZMod ℓ) * fb) := by ac_rfl
            _ = -((r : ZMod ℓ) * (p : ZMod ℓ)) := by rw [hqb]; simp
        have h3 : ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * fc = -((p : ZMod ℓ) * (q : ZMod ℓ)) := by
          calc ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * fc
              = ((p : ZMod ℓ) * (q : ZMod ℓ)) * ((r : ZMod ℓ) * fc) := by ac_rfl
            _ = -((p : ZMod ℓ) * (q : ZMod ℓ)) := by rw [hrc]; simp
        rw [h1, h2, h3]
        unfold homologyOrder at hN0
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hN0
        have he0 : (e0 : ZMod ℓ) * (p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ) =
            ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * (e0 : ZMod ℓ) := by ac_rfl
        rw [he0] at hN0
        have hdiff : ((p : ZMod ℓ) * (q : ZMod ℓ) * (r : ZMod ℓ)) * (e0 : ZMod ℓ) +
            ((p : ZMod ℓ) * (q : ZMod ℓ) + (q : ZMod ℓ) * (r : ZMod ℓ) + (r : ZMod ℓ) * (p : ZMod ℓ)) = 0 := by
          simpa [add_assoc] using hN0
        have hneg := eq_neg_of_add_eq_zero_left hdiff
        rw [hneg]
        simp only [neg_add]
        ac_rfl
      exact (up * uq * ur).isUnit.mul_left_cancel hprod_eq
    exact ⟨⟨fa, fb, fc, hfa, hfb, hfc, habc⟩⟩

private theorem pureFiberQuotient_unique {e0 : ℤ} {p q r ℓ : ℕ}
    (hcop : PairwiseCoprime p q r) (φ ψ : PureFiberQuotient e0 p q r ℓ) : φ = ψ := by
  have hdvd : (ℓ : ℤ) ∣ homologyOrder e0 p q r :=
    (pureFiberQuotient_nonempty_iff hcop).mp ⟨φ⟩
  obtain ⟨hlp, hlq, hlr⟩ := zmod_unit_of_dvd_homologyOrder hcop hdvd
  have hup : IsUnit (p : ZMod ℓ) := (ZMod.isUnit_iff_coprime p ℓ).mpr hlp.symm
  have huq : IsUnit (q : ZMod ℓ) := (ZMod.isUnit_iff_coprime q ℓ).mpr hlq.symm
  have hur : IsUnit (r : ZMod ℓ) := (ZMod.isUnit_iff_coprime r ℓ).mpr hlr.symm
  have ha : φ.fa = ψ.fa :=
    hup.mul_left_cancel ((eq_neg_of_add_eq_zero_left φ.ha).trans (eq_neg_of_add_eq_zero_left ψ.ha).symm)
  have hb : φ.fb = ψ.fb :=
    huq.mul_left_cancel ((eq_neg_of_add_eq_zero_left φ.hb).trans (eq_neg_of_add_eq_zero_left ψ.hb).symm)
  have hc : φ.fc = ψ.fc :=
    hur.mul_left_cancel ((eq_neg_of_add_eq_zero_left φ.hc).trans (eq_neg_of_add_eq_zero_left ψ.hc).symm)
  cases φ; cases ψ
  simp only at ha hb hc
  subst ha; subst hb; subst hc; rfl

private theorem exists_mod_inv {a m : ℕ} (hcop : Nat.Coprime a m) :
    ∃ b k : ℤ, (a : ℤ) * b - 1 = (m : ℤ) * k ∧ Int.gcd b m = 1 := by
  have hbez := Nat.gcd_eq_gcd_ab a m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨Nat.gcdA a m, -(Nat.gcdB a m), ?_, ?_⟩
  · rw [mul_neg]; omega
  · have hdvd : ∀ d : ℕ, d ∣ (Nat.gcdA a m).natAbs → d ∣ m → d ∣ 1 := by
      intro d hdA hdm
      have hdA_int : (d : ℤ) ∣ Nat.gcdA a m := Int.ofNat_dvd_left.mpr hdA
      have hdm_int : (d : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hdm
      have h1_int : (d : ℤ) ∣ (1 : ℤ) := by
        rw [hbez]
        exact dvd_add (dvd_mul_of_dvd_right hdA_int _) (dvd_mul_of_dvd_left hdm_int _)
      exact Int.ofNat_dvd.mp h1_int
    exact Nat.eq_one_of_dvd_one (hdvd _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

private theorem dvd_of_coprime_mul_dvd {a b : ℕ} {x : ℤ}
    (hcop : Nat.Coprime a b) (hdvd : (b : ℤ) ∣ (a : ℤ) * x) : (b : ℤ) ∣ x := by
  have h1 : b ∣ a * x.natAbs := by
    have h2 : b ∣ ((a : ℤ) * x).natAbs := Int.ofNat_dvd_left.mp hdvd
    simpa [Int.natAbs_mul] using h2
  have h2 : b ∣ x.natAbs := hcop.symm.dvd_of_dvd_mul_left h1
  exact Int.ofNat_dvd_left.mpr h2

private theorem part3_realize_cover {e0 : ℤ} {p q r ℓ : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hcop : PairwiseCoprime p q r)
    (hℓ : 1 ≤ ℓ) (hdvd : (ℓ : ℤ) ∣ homologyOrder e0 p q r) :
    ∃ M' : SeifertSpace,
      M'.p = p ∧ M'.q = q ∧ M'.r = r ∧
      ((ℓ : ℤ) * M'.b1 - 1) % (p : ℤ) = 0 ∧
      ((ℓ : ℤ) * M'.b2 - 1) % (q : ℤ) = 0 ∧
      ((ℓ : ℤ) * M'.b3 - 1) % (r : ℤ) = 0 ∧
      IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' 1 ℓ ∧
      (ℓ : ℚ) = seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
        seifertEulerNumber M' := by
  obtain ⟨hlp, hlq, hlr⟩ := zmod_unit_of_dvd_homologyOrder hcop hdvd
  obtain ⟨b1, k1, hk1, hgb1⟩ := exists_mod_inv hlp
  obtain ⟨b2, k2, hk2, hgb2⟩ := exists_mod_inv hlq
  obtain ⟨b3, k3, hk3, hgb3⟩ := exists_mod_inv hlr
  rcases hdvd with ⟨K, hK⟩
  set R : ℤ := K - (b1 * (q : ℤ) * (r : ℤ) + b2 * (p : ℤ) * (r : ℤ) + b3 * (p : ℤ) * (q : ℤ))
  have hlR' : (ℓ : ℤ) * R =
      e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) + (p : ℤ) * (q : ℤ) + (q : ℤ) * (r : ℤ) + (r : ℤ) * (p : ℤ) -
      (ℓ : ℤ) * b1 * (q : ℤ) * (r : ℤ) - (ℓ : ℤ) * b2 * (p : ℤ) * (r : ℤ) -
      (ℓ : ℤ) * b3 * (p : ℤ) * (q : ℤ) := by
    have hmul : (ℓ : ℤ) * (b1 * (q : ℤ) * (r : ℤ) + b2 * (p : ℤ) * (r : ℤ) + b3 * (p : ℤ) * (q : ℤ)) =
        (ℓ : ℤ) * b1 * (q : ℤ) * (r : ℤ) + (ℓ : ℤ) * b2 * (p : ℤ) * (r : ℤ) +
        (ℓ : ℤ) * b3 * (p : ℤ) * (q : ℤ) := by
      rw [mul_add, mul_add]
      have m1 : (ℓ : ℤ) * (b1 * (q : ℤ) * (r : ℤ)) = (ℓ : ℤ) * b1 * (q : ℤ) * (r : ℤ) := by ac_rfl
      have m2 : (ℓ : ℤ) * (b2 * (p : ℤ) * (r : ℤ)) = (ℓ : ℤ) * b2 * (p : ℤ) * (r : ℤ) := by ac_rfl
      have m3 : (ℓ : ℤ) * (b3 * (p : ℤ) * (q : ℤ)) = (ℓ : ℤ) * b3 * (p : ℤ) * (q : ℤ) := by ac_rfl
      rw [m1, m2, m3]
    dsimp only [R]
    rw [mul_sub, ← hK, hmul]
    unfold homologyOrder
    omega
  have hp_dvd_R : (p : ℤ) ∣ R := by
    refine dvd_of_coprime_mul_dvd hlp ?_
    have hlb1 : (ℓ : ℤ) * b1 = 1 + (p : ℤ) * k1 := by omega
    have hmul : (ℓ : ℤ) * R = (p : ℤ) * (e0 * (q : ℤ) * (r : ℤ) + (q : ℤ) + (r : ℤ) -
        k1 * (q : ℤ) * (r : ℤ) - (ℓ : ℤ) * b2 * (r : ℤ) - (ℓ : ℤ) * b3 * (q : ℤ)) := by
      rw [hlR', hlb1]
      have : (1 + (p : ℤ) * k1) * (q : ℤ) * (r : ℤ) = (q : ℤ) * (r : ℤ) + (p : ℤ) * (k1 * (q : ℤ) * (r : ℤ)) := by
        rw [add_mul, one_mul, add_mul]; ac_rfl
      rw [this]
      have s1 : (p : ℤ) * (e0 * (q : ℤ) * (r : ℤ) + (q : ℤ) + (r : ℤ) -
          k1 * (q : ℤ) * (r : ℤ) - (ℓ : ℤ) * b2 * (r : ℤ) - (ℓ : ℤ) * b3 * (q : ℤ)) =
          e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) + (p : ℤ) * (q : ℤ) + (r : ℤ) * (p : ℤ) -
          (p : ℤ) * (k1 * (q : ℤ) * (r : ℤ)) - (ℓ : ℤ) * b2 * (p : ℤ) * (r : ℤ) -
          (ℓ : ℤ) * b3 * (p : ℤ) * (q : ℤ) := by
        simp only [mul_sub, mul_add]
        have a1 : (p : ℤ) * (e0 * (q : ℤ) * (r : ℤ)) = e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) := by ac_rfl
        have a2 : (p : ℤ) * (r : ℤ) = (r : ℤ) * (p : ℤ) := mul_comm _ _
        have a3 : (p : ℤ) * ((ℓ : ℤ) * b2 * (r : ℤ)) = (ℓ : ℤ) * b2 * (p : ℤ) * (r : ℤ) := by ac_rfl
        have a4 : (p : ℤ) * ((ℓ : ℤ) * b3 * (q : ℤ)) = (ℓ : ℤ) * b3 * (p : ℤ) * (q : ℤ) := by ac_rfl
        rw [a1, a2, a3, a4]
      rw [s1]; omega
    exact ⟨_, hmul⟩
  have hq_dvd_R : (q : ℤ) ∣ R := by
    refine dvd_of_coprime_mul_dvd hlq ?_
    have hlb2 : (ℓ : ℤ) * b2 = 1 + (q : ℤ) * k2 := by omega
    have hmul : (ℓ : ℤ) * R = (q : ℤ) * (e0 * (p : ℤ) * (r : ℤ) + (p : ℤ) + (r : ℤ) -
        (ℓ : ℤ) * b1 * (r : ℤ) - k2 * (p : ℤ) * (r : ℤ) - (ℓ : ℤ) * b3 * (p : ℤ)) := by
      rw [hlR', hlb2]
      have : (1 + (q : ℤ) * k2) * (p : ℤ) * (r : ℤ) = (r : ℤ) * (p : ℤ) + (q : ℤ) * (k2 * (p : ℤ) * (r : ℤ)) := by
        rw [add_mul, one_mul, add_mul]
        have a0 : (p : ℤ) * (r : ℤ) = (r : ℤ) * (p : ℤ) := mul_comm _ _
        have a1 : (q : ℤ) * k2 * (p : ℤ) * (r : ℤ) = (q : ℤ) * (k2 * (p : ℤ) * (r : ℤ)) := by ac_rfl
        rw [a0, a1]
      rw [this]
      have s1 : (q : ℤ) * (e0 * (p : ℤ) * (r : ℤ) + (p : ℤ) + (r : ℤ) -
          (ℓ : ℤ) * b1 * (r : ℤ) - k2 * (p : ℤ) * (r : ℤ) - (ℓ : ℤ) * b3 * (p : ℤ)) =
          e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) + (p : ℤ) * (q : ℤ) + (q : ℤ) * (r : ℤ) -
          (ℓ : ℤ) * b1 * (q : ℤ) * (r : ℤ) - (q : ℤ) * (k2 * (p : ℤ) * (r : ℤ)) -
          (ℓ : ℤ) * b3 * (p : ℤ) * (q : ℤ) := by
        simp only [mul_sub, mul_add]
        have a1 : (q : ℤ) * (e0 * (p : ℤ) * (r : ℤ)) = e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) := by ac_rfl
        have a2 : (q : ℤ) * (p : ℤ) = (p : ℤ) * (q : ℤ) := mul_comm _ _
        have a3 : (q : ℤ) * ((ℓ : ℤ) * b1 * (r : ℤ)) = (ℓ : ℤ) * b1 * (q : ℤ) * (r : ℤ) := by ac_rfl
        have a4 : (q : ℤ) * ((ℓ : ℤ) * b3 * (p : ℤ)) = (ℓ : ℤ) * b3 * (p : ℤ) * (q : ℤ) := by ac_rfl
        rw [a1, a2, a3, a4]
      rw [s1]; omega
    exact ⟨_, hmul⟩
  have hr_dvd_R : (r : ℤ) ∣ R := by
    refine dvd_of_coprime_mul_dvd hlr ?_
    have hlb3 : (ℓ : ℤ) * b3 = 1 + (r : ℤ) * k3 := by omega
    have hmul : (ℓ : ℤ) * R = (r : ℤ) * (e0 * (p : ℤ) * (q : ℤ) + (q : ℤ) + (p : ℤ) -
        (ℓ : ℤ) * b1 * (q : ℤ) - (ℓ : ℤ) * b2 * (p : ℤ) - k3 * (p : ℤ) * (q : ℤ)) := by
      rw [hlR', hlb3]
      have : (1 + (r : ℤ) * k3) * (p : ℤ) * (q : ℤ) = (p : ℤ) * (q : ℤ) + (r : ℤ) * (k3 * (p : ℤ) * (q : ℤ)) := by
        rw [add_mul, one_mul, add_mul]; ac_rfl
      rw [this]
      have s1 : (r : ℤ) * (e0 * (p : ℤ) * (q : ℤ) + (q : ℤ) + (p : ℤ) -
          (ℓ : ℤ) * b1 * (q : ℤ) - (ℓ : ℤ) * b2 * (p : ℤ) - k3 * (p : ℤ) * (q : ℤ)) =
          e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) + (q : ℤ) * (r : ℤ) + (r : ℤ) * (p : ℤ) -
          (ℓ : ℤ) * b1 * (q : ℤ) * (r : ℤ) - (ℓ : ℤ) * b2 * (p : ℤ) * (r : ℤ) -
          (r : ℤ) * (k3 * (p : ℤ) * (q : ℤ)) := by
        simp only [mul_sub, mul_add]
        have a1 : (r : ℤ) * (e0 * (p : ℤ) * (q : ℤ)) = e0 * (p : ℤ) * (q : ℤ) * (r : ℤ) := by ac_rfl
        have a2 : (r : ℤ) * (q : ℤ) = (q : ℤ) * (r : ℤ) := mul_comm _ _
        have a3 : (r : ℤ) * ((ℓ : ℤ) * b1 * (q : ℤ)) = (ℓ : ℤ) * b1 * (q : ℤ) * (r : ℤ) := by ac_rfl
        have a4 : (r : ℤ) * ((ℓ : ℤ) * b2 * (p : ℤ)) = (ℓ : ℤ) * b2 * (p : ℤ) * (r : ℤ) := by ac_rfl
        rw [a1, a2, a3, a4]
      rw [s1]; omega
    exact ⟨_, hmul⟩
  have hpqr_dvd_R : ((p * q * r : ℕ) : ℤ) ∣ R := by
    have hp_n : p ∣ R.natAbs := Int.ofNat_dvd_left.mp hp_dvd_R
    have hq_n : q ∣ R.natAbs := Int.ofNat_dvd_left.mp hq_dvd_R
    have hr_n : r ∣ R.natAbs := Int.ofNat_dvd_left.mp hr_dvd_R
    have hpq_n : p * q ∣ R.natAbs := hcop.1.mul_dvd_of_dvd_of_dvd hp_n hq_n
    have hpqr_n : p * q * r ∣ R.natAbs :=
      (hcop.2.2.symm.mul_left hcop.2.1).mul_dvd_of_dvd_of_dvd hpq_n hr_n
    exact Int.ofNat_dvd_left.mpr hpqr_n
  rcases hpqr_dvd_R with ⟨e0', he0'⟩
  let M' : SeifertSpace :=
    { e0 := e0'
      p := p
      q := q
      r := r
      b1 := b1
      b2 := b2
      b3 := b3
      hp := hp
      hq := hq
      hr := hr
      hcop1 := hgb1
      hcop2 := hgb2
      hcop3 := hgb3 }
  have hK_eq : e0' * (p : ℤ) * (q : ℤ) * (r : ℤ) + b1 * (q : ℤ) * (r : ℤ) +
      b2 * (p : ℤ) * (r : ℤ) + b3 * (p : ℤ) * (q : ℤ) = K := by
    have h1 : R = e0' * (p : ℤ) * (q : ℤ) * (r : ℤ) := by
      rw [he0']; push_cast; ac_rfl
    dsimp only [R] at h1
    omega
  have heM' : seifertEulerNumber M' = -(K : ℚ) / ((p : ℚ) * (q : ℚ) * (r : ℚ)) := by
    have hp0 : (p : ℚ) ≠ 0 := nat_ne_zero_of_two_le hp
    have hq0 : (q : ℚ) ≠ 0 := nat_ne_zero_of_two_le hq
    have hr0 : (r : ℚ) ≠ 0 := nat_ne_zero_of_two_le hr
    have hpqr0 : (p : ℚ) * (q : ℚ) * (r : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero hp0 hq0) hr0
    rw [eq_div_iff hpqr0]
    unfold seifertEulerNumber
    dsimp only [M']
    have h1 : ((b1 : ℚ) / (p : ℚ)) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (b1 : ℚ) * (q : ℚ) * (r : ℚ) := by
      rw [div_eq_mul_inv, mul_assoc, mul_assoc, inv_mul_cancel_left₀ hp0, ← mul_assoc]
    have h2 : ((b2 : ℚ) / (q : ℚ)) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (b2 : ℚ) * (p : ℚ) * (r : ℚ) := by
      rw [div_eq_mul_inv, mul_comm (p : ℚ) (q : ℚ), mul_assoc, mul_assoc, inv_mul_cancel_left₀ hq0, ← mul_assoc]
    have h3 : ((b3 : ℚ) / (r : ℚ)) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (b3 : ℚ) * (p : ℚ) * (q : ℚ) := by
      rw [div_eq_mul_inv, mul_comm ((p : ℚ) * (q : ℚ)) (r : ℚ), mul_assoc, inv_mul_cancel_left₀ hr0, ← mul_assoc]
    rw [neg_mul, add_mul, add_mul, add_mul, h1, h2, h3]
    congr 1
    have hKQ : ((e0' * (p : ℤ) * (q : ℤ) * (r : ℤ) + b1 * (q : ℤ) * (r : ℤ) +
        b2 * (p : ℤ) * (r : ℤ) + b3 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) = (K : ℚ) := by
      exact_mod_cast hK_eq
    push_cast at hKQ
    have hm1 : (e0' : ℚ) * ((p : ℚ) * (q : ℚ) * (r : ℚ)) = (e0' : ℚ) * (p : ℚ) * (q : ℚ) * (r : ℚ) := by
      ac_rfl
    rw [hm1, hKQ]
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have he_scale : seifertEulerNumber M' =
      ((1 : ℕ) : ℚ) / (ℓ : ℚ) * seifertEulerNumber (standardSeifert e0 p q r hp hq hr) := by
    rw [heM', seifertEulerNumber_standard_eq hp hq hr]
    have hNQ : (homologyOrder e0 p q r : ℚ) = (ℓ : ℚ) * (K : ℚ) := by exact_mod_cast hK
    rw [hNQ, Nat.cast_one, one_div, mul_div_assoc', mul_neg, inv_mul_cancel_left₀ hℓ0]
  have heM'_ne0 : seifertEulerNumber M' ≠ 0 := by
    rw [he_scale]
    exact mul_ne_zero (div_ne_zero one_ne_zero hℓ0)
      (seifertEulerNumber_standard_ne_zero hp hq hr hcop)
  refine ⟨M', rfl, rfl, rfl, ?_, ?_, ?_, ⟨le_rfl, hℓ, by simp [M', standardSeifert], he_scale⟩, ?_⟩
  · dsimp only [M']; rw [hk1, Int.mul_emod_right]
  · dsimp only [M']; rw [hk2, Int.mul_emod_right]
  · dsimp only [M']; rw [hk3, Int.mul_emod_right]
  · rw [eq_div_iff heM'_ne0, he_scale, Nat.cast_one, ← mul_assoc, mul_div_cancel₀ _ hℓ0, one_mul]

private theorem part3_degree_formula {e0 : ℤ} {p q r m ℓ : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hcop : PairwiseCoprime p q r)
    {M' : SeifertSpace}
    (hcov : IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' m ℓ) :
    (m : ℚ) = orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r ∧
    (ℓ : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) *
      (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) / seifertEulerNumber M') ∧
    ((m * ℓ : ℕ) : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) ^ 2 *
      (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) / seifertEulerNumber M') := by
  rcases hcov with ⟨hm1, hℓ1, hχ, he⟩
  have hχ0 : orbifoldEulerChar p q r ≠ 0 := orbifoldEulerChar_ne_zero hp hq hr hcop
  have he0 : seifertEulerNumber (standardSeifert e0 p q r hp hq hr) ≠ 0 :=
    seifertEulerNumber_standard_ne_zero hp hq hr hcop
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have heM'0 : seifertEulerNumber M' ≠ 0 := by
    rw [he]
    exact mul_ne_zero (div_ne_zero hm0 hℓ0) he0
  have hm_eq : (m : ℚ) = orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r := by
    rw [eq_div_iff hχ0]
    exact hχ.symm
  have hℓ_eq : (ℓ : ℚ) = (m : ℚ) *
      (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) / seifertEulerNumber M') := by
    rw [mul_div_assoc', eq_div_iff heM'0, he, ← mul_assoc, mul_div_cancel₀ _ hℓ0]
  refine ⟨hm_eq, hm_eq ▸ hℓ_eq, ?_⟩
  rw [Nat.cast_mul, sq, mul_assoc, ← hm_eq, ← hℓ_eq]

/-! ### Section 4: Part 4 — Sharpness Counterexample Without Pairwise Coprimality -/

private theorem part4_sharpness :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (C : RegularOrbifoldCover 2 5 10 G),
      C.degree = 2 ∧
      C.numExceptionalFibers = 3 ∧
      orbifoldEulerChar 5 5 5 = 2 * orbifoldEulerChar 2 5 10 := by
  let : Fintype (Multiplicative (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ2 : σ * σ = 1 := by
    change Multiplicative.ofAdd ((1 : ZMod 2) + (1 : ZMod 2)) = Multiplicative.ofAdd (0 : ZMod 2)
    congr 1
  have hσ_ne1 : σ ≠ 1 := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
    exact absurd h0 (by decide)
  have hordσ : orderOf σ = 2 := by
    have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hσ2)
    have hne1 : orderOf σ ≠ 1 := fun h => hσ_ne1 (orderOf_eq_one_iff.mp h)
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have hle : orderOf σ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hgen : Subgroup.closure ({σ, (1 : Multiplicative (ZMod 2)), σ} : Set (Multiplicative (ZMod 2))) = ⊤ := by
    rw [eq_top_iff]
    intro τ _
    have hcases : τ = 1 ∨ τ = σ := by
      rcases h : Multiplicative.toAdd τ with ⟨v, hv⟩
      have hv2 : v < 2 := hv
      have hv01 : v = 0 ∨ v = 1 := by omega
      rcases hv01 with rfl | rfl
      · left; exact Multiplicative.toAdd.injective h
      · right; exact Multiplicative.toAdd.injective h
    rcases hcases with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
  let C : RegularOrbifoldCover 2 5 10 (Multiplicative (ZMod 2)) :=
    { g1 := σ
      g2 := 1
      g3 := σ
      hprod := by simp [hσ2]
      hp := by rw [sq]; exact hσ2
      hq := one_pow 5
      hr := by
        have : σ ^ 10 = (σ ^ 2) ^ 5 := by rw [← pow_mul]
        rw [this, sq, hσ2, one_pow]
      hgen := hgen }
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd]
    exact ZMod.card 2
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, C, hcard, ?_, ?_⟩
  · unfold RegularOrbifoldCover.numExceptionalFibers
    dsimp only [C]
    rw [hordσ, orderOf_one, hcard]
    decide
  · have h555 := orbifoldEulerChar_mul (p := 5) (q := 5) (r := 5) (by omega) (by omega) (by omega)
    have h2510 := orbifoldEulerChar_mul (p := 2) (q := 5) (r := 10) (by omega) (by omega) (by omega)
    have h125 : ((5 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) = 125 := by
      exact_mod_cast (by decide : 5 * 5 * 5 = 125)
    have h100 : ((2 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) * ((10 : ℕ) : ℚ) = 100 := by
      exact_mod_cast (by decide : 2 * 5 * 10 = 100)
    have hrhs1 : ((5 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) + ((5 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) +
        ((5 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) - ((5 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) = -50 := by
      exact_mod_cast (by decide : (5 * 5 + 5 * 5 + 5 * 5 : ℤ) - 5 * 5 * 5 = -50)
    have hrhs2 : ((5 : ℕ) : ℚ) * ((10 : ℕ) : ℚ) + ((2 : ℕ) : ℚ) * ((10 : ℕ) : ℚ) +
        ((2 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) - ((2 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) * ((10 : ℕ) : ℚ) = -20 := by
      exact_mod_cast (by decide : (5 * 10 + 2 * 10 + 2 * 5 : ℤ) - 2 * 5 * 10 = -20)
    rw [hrhs1, h125] at h555
    rw [hrhs2, h100] at h2510
    have h125ne : (125 : ℚ) ≠ 0 := by exact_mod_cast (by decide : (125 : ℤ) ≠ 0)
    have h100ne : (100 : ℚ) ≠ 0 := by exact_mod_cast (by decide : (100 : ℤ) ≠ 0)
    have heq1 : orbifoldEulerChar 5 5 5 = (-50 : ℚ) / 125 := (eq_div_iff h125ne).mpr h555
    have heq2 : orbifoldEulerChar 2 5 10 = (-20 : ℚ) / 100 := (eq_div_iff h100ne).mpr h2510
    rw [heq1, heq2, mul_div_assoc', div_eq_div_iff h125ne h100ne]
    exact_mod_cast (by decide : (-50 : ℤ) * 100 = 2 * (-20) * 125)

end OMA.P_mo_478065

open OMA.S_mo_478065 in
theorem OMA.solution : type_of% @OMA.S_mo_478065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q r hp hq hr hcop
    refine ⟨OMA.P_mo_478065.orbifoldEulerChar_ne_zero hp hq hr hcop,
            OMA.P_mo_478065.orbifoldEulerChar_pos_iff hp hq hr hcop, ?_⟩
    intro e0 hp' hq' hr'
    exact ⟨OMA.P_mo_478065.seifertEulerNumber_standard_ne_zero hp' hq' hr' hcop,
           OMA.P_mo_478065.homologyOrder_ne_zero hp' hq' hr' hcop,
           OMA.P_mo_478065.int_gcd_homologyOrder_pqr hcop⟩
  · intro p q r _ _ _ hcop G _ _ C
    exact OMA.P_mo_478065.part2_base_rigidity hcop C
  · intro p q r hp hq hr hcop e0
    refine ⟨?_, ?_⟩
    · intro ℓ hℓ
      exact ⟨OMA.P_mo_478065.pureFiberQuotient_nonempty_iff hcop,
             OMA.P_mo_478065.pureFiberQuotient_unique hcop,
             OMA.P_mo_478065.part3_realize_cover hp hq hr hcop hℓ⟩
    · intro M' m ℓ hcov
      exact OMA.P_mo_478065.part3_degree_formula hp hq hr hcop hcov
  · exact OMA.P_mo_478065.part4_sharpness
