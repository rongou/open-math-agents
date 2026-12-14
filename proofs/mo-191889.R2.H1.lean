import OMAReductions.R_mo_191889_R2

/-!
# Structural characterization and small-range exclusion for powerful x^4 + y^4

Proof of `OMA.R_mo_191889_R2.H1`.
Credit: @bigdegenenergy (reduction and proof structure).
-/

namespace OMA.Proof_mo_191889_R2_H1

open OMA.S_mo_191889 OMA.R_mo_191889_R2

private theorem pow_four_mod_four (a : ℕ) : a ^ 4 % 4 = if a % 2 = 0 then 0 else 1 := by
  have hmod : a ^ 4 % 4 = (a % 4) ^ 4 % 4 := by simp [Nat.pow_mod]
  have h2 : a % 2 = (a % 4) % 2 := by omega
  rw [hmod, h2]
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  interval_cases (a % 4) <;> decide

private theorem pow_four_mod_sixteen (a : ℕ) : a ^ 4 % 16 = if a % 2 = 0 then 0 else 1 := by
  have hmod : a ^ 4 % 16 = (a % 16) ^ 4 % 16 := by simp [Nat.pow_mod]
  have h2 : a % 2 = (a % 16) % 2 := by omega
  rw [hmod, h2]
  have ha : a % 16 < 16 := Nat.mod_lt a (by decide)
  interval_cases (a % 16) <;> decide

private theorem pow_four_mod_five (a : ℕ) : a ^ 4 % 5 = if a % 5 = 0 then 0 else 1 := by
  have hmod : a ^ 4 % 5 = (a % 5) ^ 4 % 5 := by simp [Nat.pow_mod]
  rw [hmod]
  have ha : a % 5 < 5 := Nat.mod_lt a (by decide)
  interval_cases (a % 5) <;> decide

private theorem sum_pow_four_mod_sixteen_and_five {n x y : ℕ}
    (hpow : IsPowerful n) (hcop : x.Coprime y) (hn : n = x ^ 4 + y ^ 4) :
    n % 16 = 1 ∧ (n % 5 = 1 ∨ n % 5 = 2) := by
  have hnot_both_even : ¬ (x % 2 = 0 ∧ y % 2 = 0) := by
    rintro ⟨hx2, hy2⟩
    have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx2
    have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy2
    have h2g : 2 ∣ Nat.gcd x y := Nat.dvd_gcd h2x h2y
    rw [hcop.gcd_eq_one] at h2g
    omega
  have hnot_both_odd : ¬ (x % 2 = 1 ∧ y % 2 = 1) := by
    rintro ⟨hx2, hy2⟩
    have hn4 : n % 4 = 2 := by
      rw [hn, Nat.add_mod, pow_four_mod_four x, pow_four_mod_four y, hx2, hy2]
      norm_num
    have h2n : 2 ∣ n := by omega
    have h4n : 2 ^ 2 ∣ n := hpow.2 2 Nat.prime_two h2n
    omega
  have hpar : (x % 2 = 0 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0) := by omega
  have hn16 : n % 16 = 1 := by
    rcases hpar with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
    · rw [hn, Nat.add_mod, pow_four_mod_sixteen x, pow_four_mod_sixteen y, hx2, hy2]
      norm_num
    · rw [hn, Nat.add_mod, pow_four_mod_sixteen x, pow_four_mod_sixteen y, hx2, hy2]
      norm_num
  have hnot_both_five : ¬ (x % 5 = 0 ∧ y % 5 = 0) := by
    rintro ⟨hx5, hy5⟩
    have h5x : 5 ∣ x := Nat.dvd_of_mod_eq_zero hx5
    have h5y : 5 ∣ y := Nat.dvd_of_mod_eq_zero hy5
    have h5g : 5 ∣ Nat.gcd x y := Nat.dvd_gcd h5x h5y
    rw [hcop.gcd_eq_one] at h5g
    omega
  have hn5 : n % 5 = 1 ∨ n % 5 = 2 := by
    rw [hn, Nat.add_mod, pow_four_mod_five x, pow_four_mod_five y]
    by_cases hx5 : x % 5 = 0 <;> by_cases hy5 : y % 5 = 0 <;> simp [hx5, hy5] at hnot_both_five ⊢
  exact ⟨hn16, hn5⟩

private theorem prime_dvd_mod_eight {n x y p : ℕ}
    (hcop : x.Coprime y) (hn : n = x ^ 4 + y ^ 4) (hn2 : n % 2 = 1)
    (hp : p.Prime) (hpn : p ∣ n) : p % 8 = 1 := by
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    omega
  have hpy : ¬ p ∣ y := by
    intro hdiv
    have hpx4 : p ∣ x ^ 4 := by
      have : x ^ 4 + y ^ 4 = n := hn.symm
      exact (Nat.dvd_add_left (dvd_pow hdiv (by decide : 4 ≠ 0))).mp (this ▸ hpn)
    have hpx : p ∣ x := hp.dvd_of_dvd_pow hpx4
    have hpg : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hdiv
    rw [hcop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have : Fact p.Prime := ⟨hp⟩
  have hy_ne : (y : ZMod p) ≠ 0 := by
    intro hy0
    exact hpy ((ZMod.natCast_eq_zero_iff y p).mp hy0)
  let z : ZMod p := (x : ZMod p) * (y : ZMod p)⁻¹
  have hsum : (x : ZMod p) ^ 4 + (y : ZMod p) ^ 4 = 0 := by
    have hcast : ((x ^ 4 + y ^ 4 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (x ^ 4 + y ^ 4) p).mpr (hn ▸ hpn)
    simpa [Nat.cast_add, Nat.cast_pow] using hcast
  have hz4 : z ^ 4 = -1 := by
    calc z ^ 4
        = (x : ZMod p) ^ 4 * ((y : ZMod p)⁻¹) ^ 4 := mul_pow _ _ 4
      _ = (-(y : ZMod p) ^ 4) * ((y : ZMod p)⁻¹) ^ 4 := by
          rw [eq_neg_of_add_eq_zero_left hsum]
      _ = -(((y : ZMod p) * (y : ZMod p)⁻¹) ^ 4) := by
          rw [neg_mul, mul_pow]
      _ = -1 := by
          rw [mul_inv_cancel₀ hy_ne, one_pow]
  have hz8 : z ^ 8 = 1 := by
    calc z ^ 8 = (z ^ 4) ^ 2 := by ring
      _ = (-1 : ZMod p) ^ 2 := by rw [hz4]
      _ = 1 := by ring
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h0 : (0 : ZMod p) = 1 := by
      calc (0 : ZMod p) = 0 ^ 8 := by norm_num
        _ = z ^ 8 := by rw [hz0]
        _ = 1 := hz8
    exact zero_ne_one h0
  have hneg_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 - (-1) := by norm_num
        _ = 1 - 1 := by rw [h]
        _ = 0 := by norm_num
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    have hge : 2 ≤ p := hp.two_le
    omega
  have hord_dvd8 : orderOf z ∣ 8 := orderOf_dvd_of_pow_eq_one hz8
  have hord_not_dvd4 : ¬ orderOf z ∣ 4 := by
    intro hdvd
    have hz4' : z ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    exact hneg_ne_one (hz4.symm.trans hz4')
  have hord_pos : 0 < orderOf z := by
    rcases Nat.eq_zero_or_pos (orderOf z) with h0 | hpos
    · rw [h0] at hord_dvd8; norm_num at hord_dvd8
    · exact hpos
  have hord_le : orderOf z ≤ 8 := Nat.le_of_dvd (by decide) hord_dvd8
  have hord8 : orderOf z = 8 := by
    interval_cases h : orderOf z
    · exfalso; apply hord_not_dvd4; decide
    · exfalso; apply hord_not_dvd4; decide
    · exfalso; norm_num at hord_dvd8
    · exfalso; apply hord_not_dvd4; decide
    · exfalso; norm_num at hord_dvd8
    · exfalso; norm_num at hord_dvd8
    · exfalso; norm_num at hord_dvd8
    · rfl
  have h8_dvd : 8 ∣ p - 1 := by
    rw [← hord8]
    exact ZMod.orderOf_dvd_card_sub_one hz_ne
  have hp_gt : 1 < p := hp.one_lt
  omega

private theorem mod_eight_eq_one_of_primes {k : ℕ} (hk : 0 < k)
    (hpk : ∀ p : ℕ, p.Prime → p ∣ k → p % 8 = 1) : k % 8 = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h1 | hk1
    · rw [← h1]
    · let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpk_div : p ∣ k := Nat.minFac_dvd k
      have hp8 : p % 8 = 1 := hpk p hp hpk_div
      have hk_div_pos : 0 < k / p := Nat.div_pos (Nat.le_of_dvd hk hpk_div) hp.pos
      have hk_div_lt : k / p < k := Nat.div_lt_self hk hp.one_lt
      have hq : ∀ q : ℕ, q.Prime → q ∣ k / p → q % 8 = 1 := fun q hqp hqd =>
        hpk q hqp (hqd.trans (Nat.div_dvd_of_dvd hpk_div))
      have hih : (k / p) % 8 = 1 := ih (k / p) hk_div_lt hk_div_pos hq
      have hmul : k = p * (k / p) := (Nat.mul_div_cancel' hpk_div).symm
      rw [hmul, Nat.mul_mod, hp8, hih]

private theorem powerful_decomp {n : ℕ} (hpow : IsPowerful n) :
    ∃ d m : ℕ, 0 < d ∧ Squarefree d ∧ 0 < m ∧
      (∀ p : ℕ, p.Prime → p ∣ d → p ∣ n) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) ∧
      n = d ^ 3 * m ^ 2 := by
  have hn0 : n ≠ 0 := hpow.1.ne'
  let df : ℕ →₀ ℕ := n.factorization.mapRange (fun e => e % 2) (by simp)
  let mf : ℕ →₀ ℕ := n.factorization.mapRange
    (fun e => if e % 2 = 1 then (e - 3) / 2 else e / 2) (by simp)
  let d : ℕ := df.prod (· ^ ·)
  let m : ℕ := mf.prod (· ^ ·)
  have hdf_supp : ∀ p ∈ df.support, p.Prime := by
    intro p hp
    have hmem : p ∈ n.factorization.support := Finsupp.support_mapRange hp
    exact Nat.prime_of_mem_primeFactors hmem
  have hmf_supp : ∀ p ∈ mf.support, p.Prime := by
    intro p hp
    have hmem : p ∈ n.factorization.support := Finsupp.support_mapRange hp
    exact Nat.prime_of_mem_primeFactors hmem
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => pow_pos (hdf_supp p hp).pos _
  have hm_pos : 0 < m := Finset.prod_pos fun p hp => pow_pos (hmf_supp p hp).pos _
  have hd_fac : d.factorization = df := Nat.prod_pow_factorization_eq_self hdf_supp
  have hm_fac : m.factorization = mf := Nat.prod_pow_factorization_eq_self hmf_supp
  have hsq : Squarefree d := by
    apply Nat.squarefree_of_factorization_le_one hd_pos.ne'
    intro p
    rw [hd_fac]
    change n.factorization p % 2 ≤ 1
    omega
  have hd_dvd : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ n := by
    intro p hp hpd
    have h1 : 1 ≤ d.factorization p := (hp.dvd_iff_one_le_factorization hd_pos.ne').mp hpd
    rw [hd_fac] at h1
    have hne : n.factorization p ≠ 0 := by
      change n.factorization p % 2 ≥ 1 at h1
      omega
    exact (hp.dvd_iff_one_le_factorization hn0).mpr (Nat.pos_of_ne_zero hne)
  have hm_dvd : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n := by
    intro p hp hpm
    have h1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm_pos.ne').mp hpm
    rw [hm_fac] at h1
    have hne : n.factorization p ≠ 0 := by
      intro h0
      change (if n.factorization p % 2 = 1 then (n.factorization p - 3) / 2
              else n.factorization p / 2) ≥ 1 at h1
      simp [h0] at h1
    exact (hp.dvd_iff_one_le_factorization hn0).mpr (Nat.pos_of_ne_zero hne)
  have heq : n = d ^ 3 * m ^ 2 := by
    have hdm_ne : d ^ 3 * m ^ 2 ≠ 0 :=
      (Nat.mul_pos (pow_pos hd_pos 3) (pow_pos hm_pos 2)).ne'
    apply Nat.factorization_inj hn0 hdm_ne
    ext p
    rw [Nat.factorization_mul (pow_pos hd_pos 3).ne' (pow_pos hm_pos 2).ne',
        Nat.factorization_pow d 3, Nat.factorization_pow m 2]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hd_fac, hm_fac]
    change n.factorization p =
      3 * (n.factorization p % 2) +
      2 * (if n.factorization p % 2 = 1 then (n.factorization p - 3) / 2
           else n.factorization p / 2)
    by_cases h0 : n.factorization p = 0
    · simp [h0]
    · have hp_mem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr h0
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpn : p ∣ n := (hp.dvd_iff_one_le_factorization hn0).mpr (Nat.pos_of_ne_zero h0)
      have hp2n : p ^ 2 ∣ n := hpow.2 p hp hpn
      have h2le : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hp2n
      rcases Nat.mod_two_eq_zero_or_one (n.factorization p) with h | h <;> simp [h] <;> omega
  exact ⟨d, m, hd_pos, hsq, hm_pos, hd_dvd, hm_dvd, heq⟩

private theorem small_d_cases {d : ℕ} (hd1 : 1 < d) (hd216 : d < 216) (hd16 : d % 16 = 1)
    (hpd : ∀ p : ℕ, p.Prime → p ∣ d → p % 8 = 1) :
    d = 17 ∨ d = 97 ∨ d = 113 ∨ d = 193 := by
  have h3 : ¬ (3 ∣ d) := fun h => by have := hpd 3 (by decide) h; omega
  have h5 : ¬ (5 ∣ d) := fun h => by have := hpd 5 (by decide) h; omega
  have h7 : ¬ (7 ∣ d) := fun h => by have := hpd 7 (by decide) h; omega
  have h11 : ¬ (11 ∣ d) := fun h => by have := hpd 11 (by decide) h; omega
  have hd_eq : d = 16 * (d / 16) + 1 := by omega
  have hq_lo : 1 ≤ d / 16 := by omega
  have hq_hi : d / 16 ≤ 13 := by omega
  interval_cases hq : d / 16 <;> norm_num at hd_eq <;> rw [hd_eq] at h3 h5 h7 h11 ⊢ <;>
    first | decide | (exfalso; apply h3; decide) | (exfalso; apply h5; decide) |
      (exfalso; apply h7; decide) | (exfalso; apply h11; decide)

private theorem small_m_cases {m : ℕ} (hm0 : 0 < m) (hm45 : m ≤ 45)
    (hpm : ∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) :
    m = 1 ∨ m = 17 ∨ m = 41 := by
  have hm8 : m % 8 = 1 := mod_eight_eq_one_of_primes hm0 hpm
  have h3 : ¬ (3 ∣ m) := fun h => by have := hpm 3 (by decide) h; omega
  have h5 : ¬ (5 ∣ m) := fun h => by have := hpm 5 (by decide) h; omega
  have hm_eq : m = 8 * (m / 8) + 1 := by omega
  have hq_hi : m / 8 ≤ 5 := by omega
  interval_cases hq : m / 8 <;> norm_num at hm_eq <;> rw [hm_eq] at h3 h5 ⊢ <;>
    first | decide | (exfalso; apply h3; decide) | (exfalso; apply h5; decide)

private def checkY (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => lo ^ 4 == m
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid ^ 4 ≤ m then
      if (mid + 1) ^ 4 ≤ m then checkY m fuel (mid + 1) hi
      else mid ^ 4 == m
    else checkY m fuel lo mid

private theorem checkY_true {fuel lo hi y m : ℕ}
    (hlo : lo ≤ y) (hhi : y < hi) (hspan : hi - lo ≤ 2 ^ fuel) (hy : y ^ 4 = m) :
    checkY m fuel lo hi = true := by
  induction fuel generalizing lo hi with
  | zero =>
    have hyl : lo = y := by omega
    simp [checkY, hyl, hy]
  | succ fuel ih =>
    simp only [checkY]
    set mid := (lo + hi) / 2
    by_cases h1 : mid ^ 4 ≤ m
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (mid + 1) ^ 4 ≤ m
      · simp only [h2, ↓reduceIte]
        have hmid_y : mid + 1 ≤ y := by
          by_contra! hlt
          have hpow : y ^ 4 < (mid + 1) ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
          omega
        exact ih hmid_y hhi (by omega)
      · simp only [h2, ↓reduceIte, beq_iff_eq]
        have hle : mid ≤ y := by
          by_contra! hlt
          have hpow : y ^ 4 < mid ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
          omega
        have hlt : y < mid + 1 := by
          by_contra! hle2
          have hpow : (mid + 1) ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left hle2 4
          omega
        have hym : mid = y := by omega
        rw [hym, hy]
    · simp only [h1, ↓reduceIte]
      have hy_mid : y < mid := by
        by_contra! hle
        have hpow : mid ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left hle 4
        omega
      exact ih hlo hy_mid (by omega)

private theorem no_sum_fourth_powers_small_aux (n : ℕ)
    (hn : n = 1419857 ∨ n = 1442897 ∨ n = 7189057) :
    ∀ x : ℕ, x ≤ 43 → ∀ y : ℕ, 0 < y → x.Coprime y → x ^ 4 + y ^ 4 ≠ n := by
  intro x hx y hy hcop hxy
  have hy4 : y ^ 4 = n - x ^ 4 := by omega
  have hxn : x ^ 4 < n := by
    have : 0 < y ^ 4 := pow_pos hy 4
    omega
  have hy_lt : y < 64 := by
    by_contra! hy_ge
    have : 64 ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left hy_ge 4
    omega
  have hcheck : checkY (n - x ^ 4) 6 0 64 = true :=
    checkY_true (Nat.zero_le y) hy_lt (by decide) hy4
  rcases hn with rfl | rfl | rfl
  · have hx17 : x % 17 ≠ 0 := by
      intro h17
      have hdvd_x : 17 ∣ x := Nat.dvd_of_mod_eq_zero h17
      have hdvd_n : 17 ∣ 1419857 := by decide
      have hdvd_y4 : 17 ∣ y ^ 4 :=
        (Nat.dvd_add_right (dvd_pow hdvd_x (by decide : 4 ≠ 0))).mp (hxy.symm ▸ hdvd_n)
      have hdvd_y : 17 ∣ y := (by decide : Nat.Prime 17).dvd_of_dvd_pow hdvd_y4
      have hdvd_g : 17 ∣ Nat.gcd x y := Nat.dvd_gcd hdvd_x hdvd_y
      rw [hcop.gcd_eq_one] at hdvd_g
      omega
    have : ∃ k ∈ Finset.range 44, k % 17 ≠ 0 ∧ k ^ 4 < 1419857 ∧
        checkY (1419857 - k ^ 4) 6 0 64 = true :=
      ⟨x, Finset.mem_range.mpr (by omega), hx17, hxn, hcheck⟩
    exact absurd this (by decide)
  · have : ∃ k ∈ Finset.range 44, k ^ 4 < 1442897 ∧ checkY (1442897 - k ^ 4) 6 0 64 = true :=
      ⟨x, Finset.mem_range.mpr (by omega), hxn, hcheck⟩
    exact absurd this (by decide)
  · have : ∃ k ∈ Finset.range 44, k ^ 4 < 7189057 ∧ checkY (7189057 - k ^ 4) 6 0 64 = true :=
      ⟨x, Finset.mem_range.mpr (by omega), hxn, hcheck⟩
    exact absurd this (by decide)

private theorem main_proof : OMA.R_mo_191889_R2.H1 := by
  intro n x y hpow hx hy hcop hn
  obtain ⟨hn16, hn5⟩ := sum_pow_four_mod_sixteen_and_five hpow hcop hn
  have hn2 : n % 2 = 1 := by omega
  have hp8 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1 :=
    fun p hp hpn => prime_dvd_mod_eight hcop hn hn2 hp hpn
  obtain ⟨d, m, hd_pos, hsq, hm_pos, hd_dvd, hm_dvd, hndm⟩ := powerful_decomp hpow
  have hpd : ∀ p : ℕ, p.Prime → p ∣ d → p % 8 = 1 :=
    fun p hp hpd => hp8 p hp (hd_dvd p hp hpd)
  have hpm : ∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1 :=
    fun p hp hpm => hp8 p hp (hm_dvd p hp hpm)
  have hd_gt1 : 1 < d := by
    by_contra hd1
    have hd_eq1 : d = 1 := by omega
    rw [hd_eq1, one_pow, one_mul] at hndm
    have heqZ : (x : ℤ) ^ 4 + (y : ℤ) ^ 4 = (m : ℤ) ^ 2 := by
      exact_mod_cast (hn.symm.trans hndm)
    exact not_fermat_42 (Int.natCast_ne_zero.mpr hx.ne') (Int.natCast_ne_zero.mpr hy.ne') heqZ
  have hd8 : d % 8 = 1 := mod_eight_eq_one_of_primes hd_pos hpd
  have hm8 : m % 8 = 1 := mod_eight_eq_one_of_primes hm_pos hpm
  have hm2_16 : m ^ 2 % 16 = 1 := by
    have : m = 8 * (m / 8) + 1 := by omega
    rw [this]
    have hsq_eq : (8 * (m / 8) + 1) ^ 2 = 16 * (4 * (m / 8) ^ 2 + (m / 8)) + 1 := by ring
    rw [hsq_eq]
    omega
  have hd16 : d % 16 = 1 := by
    have hcases : d % 16 = 1 ∨ d % 16 = 9 := by omega
    rcases hcases with h1 | h9
    · exact h1
    · exfalso
      have hd3_16 : d ^ 3 % 16 = 9 := by
        rw [Nat.pow_mod, h9]
      have hn16' : n % 16 = 9 := by
        rw [hndm, Nat.mul_mod, hd3_16, hm2_16]
      omega
  have hn_ge : 10 ^ 7 ≤ n := by
    by_contra! hn_lt
    have hd3_lt : d ^ 3 < 10 ^ 7 := by
      have hm2_pos : 0 < m ^ 2 := pow_pos hm_pos 2
      have hle : d ^ 3 ≤ d ^ 3 * m ^ 2 := Nat.le_mul_of_pos_right _ hm2_pos
      omega
    have hd216 : d < 216 := by
      by_contra! hd_ge
      have : 216 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hd_ge 3
      omega
    have hm17_of_ne1 : m ≠ 1 → 17 ≤ m := by
      intro hm_ne1
      have hm_ne9 : m ≠ 9 := by
        intro hm9
        have h3 : (3 : ℕ) ∣ 9 := by decide
        have := hpm 3 (by decide) (hm9 ▸ h3)
        omega
      omega
    have hn_cand : n = 1419857 ∨ n = 1442897 ∨ n = 7189057 := by
      rcases small_d_cases hd_gt1 hd216 hd16 hpd with rfl | rfl | rfl | rfl
      · have hm45 : m ≤ 45 := by
          by_contra! hm_gt
          have : 17 ^ 3 * 46 ^ 2 ≤ 17 ^ 3 * m ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_gt 2)
          omega
        rcases small_m_cases hm_pos hm45 hpm with rfl | rfl | rfl
        · rw [hndm] at hn5; norm_num at hn5
        · left; omega
        · rw [hndm] at hn5; norm_num at hn5
      · have hm_eq1 : m = 1 := by
          by_contra hm_ne1
          have hm17 : 17 ≤ m := hm17_of_ne1 hm_ne1
          have : 97 ^ 3 * 17 ^ 2 ≤ 97 ^ 3 * m ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm17 2)
          omega
        rw [hm_eq1] at hndm
        rw [hndm] at hn5
        norm_num at hn5
      · have hm_eq1 : m = 1 := by
          by_contra hm_ne1
          have hm17 : 17 ≤ m := hm17_of_ne1 hm_ne1
          have : 113 ^ 3 * 17 ^ 2 ≤ 113 ^ 3 * m ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm17 2)
          omega
        right; left; rw [hndm, hm_eq1]; norm_num
      · have hm_eq1 : m = 1 := by
          by_contra hm_ne1
          have hm17 : 17 ≤ m := hm17_of_ne1 hm_ne1
          have : 193 ^ 3 * 17 ^ 2 ≤ 193 ^ 3 * m ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm17 2)
          omega
        right; right; rw [hndm, hm_eq1]; norm_num
    rcases le_total x y with hxy | hyx
    · have hx43 : x ≤ 43 := by
        by_contra! hx_gt
        have hx4 : 44 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx_gt 4
        have hy4 : x ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left hxy 4
        omega
      exact no_sum_fourth_powers_small_aux n hn_cand x hx43 y hy hcop hn.symm
    · have hy43 : y ≤ 43 := by
        by_contra! hy_gt
        have hy4 : 44 ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left hy_gt 4
        have hx4 : y ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hyx 4
        omega
      exact no_sum_fourth_powers_small_aux n hn_cand y hy43 x hx hcop.symm (by omega)
  exact ⟨d, m, hd_gt1, hsq, hd16, hm_pos, hpd, hpm, hn5, hn_ge, hndm⟩

end OMA.Proof_mo_191889_R2_H1

theorem OMA.solution : OMA.R_mo_191889_R2.H1 := OMA.Proof_mo_191889_R2_H1.main_proof
