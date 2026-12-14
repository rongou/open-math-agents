import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R3

/-!
# Proof of `Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H1.R2.H1`

Bang-Zsigmondy primitive prime divisor of `1 + q ^ e` for an odd prime `q` and odd `e ≥ 3`:
the cyclotomic evaluation `Φ_{2e}(q)` is odd, exceeds `e`, and every prime factor dividing `2e`
occurs to at most the first power by lifting the exponent, forcing a prime `r ∣ Φ_{2e}(q)`
with `¬ r ∣ 2e`. Such `r` is an odd prime with `orderOf (q : ZMod r) = 2e`, hence
`r ∣ 1 + q ^ e` and `¬ r ∣ q ^ k - 1` for all `0 < k < 2e`.

Adapted under Apache-2.0 from `proofs/Erdos1052.erdos_1052.R2.H1.R4.H2.R2.H2.lean`
(authored by `@peva3`, PR #164573).
-/

namespace Erdos1052BangR2Aux

open Polynomial

/-- An odd `n ≥ 3` is smaller than `2 ^ φ n`: the powers `2 ^ j` with `j ≤ log₂ n` are
coprime to `n` and smaller than `n`. -/
theorem lt_two_pow_totient (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) : n < 2 ^ n.totient := by
  set L := Nat.log 2 n with hL
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hsub : (Finset.range (L + 1)).image (fun j => 2 ^ j) ⊆
      (Finset.range n).filter (fun a => n.Coprime a) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hn)⟩
    have h1 : 2 ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h3' : 2 ^ j ≠ n := by
      intro h
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · rw [hj0, pow_zero] at h
        omega
      · have hev : Even (2 ^ j) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
        rw [h] at hev
        exact (Nat.not_even_iff_odd.mpr hn) hev
    omega
  have hcard : L + 1 ≤ n.totient := by
    rw [Nat.totient_eq_card_coprime]
    calc L + 1 = ((Finset.range (L + 1)).image (fun j => 2 ^ j)).card := by
          rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (le_refl 2)),
            Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  calc n < 2 ^ (L + 1) := hlt
    _ ≤ 2 ^ n.totient := Nat.pow_le_pow_right (by norm_num) hcard

/-- `Φ_{2e}(q)` is odd for odd `e ≥ 3`. -/
theorem cyc_not_two_dvd (q e : ℕ) (he : 3 ≤ e) (hodd : Odd e) :
    ¬ (2 : ℤ) ∣ (cyclotomic (2 * e) ℤ).eval (q : ℤ) := by
  have hnp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 2 * e := by
    intro p hp k hk
    have h2 : 2 ∣ p ^ k := ⟨e, hk⟩
    have hp2 : p = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    subst hp2
    obtain ⟨c, hc⟩ := hodd
    rcases k with _ | k
    · rw [pow_zero] at hk
      omega
    · rcases k with _ | k
      · rw [pow_one] at hk
        omega
      · have : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
        rw [this] at hk
        omega
  have h1 : eval 1 (cyclotomic (2 * e) ℤ) = 1 := eval_one_cyclotomic_not_prime_pow hnp
  have h0 : eval 0 (cyclotomic (2 * e) ℤ) = 1 := by
    rw [← coeff_zero_eq_eval_zero]
    exact cyclotomic_coeff_zero ℤ (by omega)
  intro h2
  rcases Nat.even_or_odd q with hq | hq
  · have hd := sub_dvd_eval_sub (q : ℤ) 0 (cyclotomic (2 * e) ℤ)
    rw [h0, sub_zero] at hd
    have h2q : (2 : ℤ) ∣ (q : ℤ) := by exact_mod_cast (even_iff_two_dvd.mp hq)
    have h3 := h2q.trans hd
    have h21 : (2 : ℤ) ∣ 1 := by
      have := dvd_sub h2 h3
      simpa using this
    norm_num at h21
  · have hd := sub_dvd_eval_sub (q : ℤ) 1 (cyclotomic (2 * e) ℤ)
    rw [h1] at hd
    have h2q : (2 : ℤ) ∣ (q : ℤ) - 1 := by
      obtain ⟨m, hm⟩ := hq
      exact ⟨m, by rw [hm]; push_cast; ring⟩
    have h3 := h2q.trans hd
    have h21 : (2 : ℤ) ∣ 1 := by
      have := dvd_sub h2 h3
      simpa using this
    norm_num at h21

/-- An odd prime factor `p` of `2e` divides `Φ_{2e}(q)` at most once (lifting the exponent). -/
theorem factorization_le_one (q e p : ℕ) (hq : 3 ≤ q) (he : 3 ≤ e) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ∣ 2 * e) (hpΦ : (p : ℤ) ∣ (cyclotomic (2 * e) ℤ).eval (q : ℤ)) :
    ((cyclotomic (2 * e) ℤ).eval (q : ℤ)).natAbs.factorization p ≤ 1 := by
  have := Fact.mk hp
  set n := 2 * e with hn
  set Φ := (cyclotomic n ℤ).eval (q : ℤ) with hΦ
  have hΦpos : 0 < Φ := cyclotomic_pos' n (by exact_mod_cast (show 1 < q by omega))
  obtain ⟨m, hm⟩ := hpn
  have hp2le := hp.two_le
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm
      omega
    · exact h
  have hmn : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p, by rw [hm, mul_comm]⟩, ?_⟩
    rw [hm]
    nlinarith
  have hdvdZ : ((q : ℤ) ^ m - 1) * Φ ∣ (q : ℤ) ^ n - 1 := by
    have h := map_dvd (evalRingHom (q : ℤ))
      (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmn)
    simpa [hΦ] using h
  have hpq : ¬ p ∣ q := by
    intro h
    have hd := sub_dvd_eval_sub (q : ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega), sub_zero] at hd
    have h1 : (p : ℤ) ∣ Φ - 1 := (Int.natCast_dvd_natCast.mpr h).trans hd
    have h2 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hpΦ h1
      simpa using this
    have h3 : p ∣ 1 := by exact_mod_cast h2
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have hqm : p ∣ q ^ m - 1 := by
    have hqZ : (q : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hpq
    have hferm : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hqZ
    have hqn : (q : ZMod p) ^ n = 1 := by
      have h1 : (p : ℤ) ∣ (q : ℤ) ^ n - 1 := hpΦ.trans ((Dvd.intro_left _ rfl).trans hdvdZ)
      have h2 : (((q : ℤ) ^ n - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
      push_cast at h2
      exact sub_eq_zero.mp h2
    have hg : (q : ZMod p) ^ (Nat.gcd n (p - 1)) = 1 := pow_gcd_eq_one.mpr ⟨hqn, hferm⟩
    have hcop0 : Nat.Coprime p (p - 1) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hcop : Nat.Coprime (Nat.gcd n (p - 1)) p :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hcop0.symm
    have hgn : Nat.gcd n (p - 1) ∣ p * m := by
      rw [← hm]
      exact Nat.gcd_dvd_left n (p - 1)
    obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hgn
    have hqm1 : (q : ZMod p) ^ m = 1 := by rw [hk, pow_mul, hg, one_pow]
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
    push_cast [h1]
    rw [hqm1, sub_self]
  have hqm1 : 1 < q ^ m := Nat.one_lt_pow (by omega) (by omega)
  have hlte : padicValNat p ((q ^ m) ^ p - 1 ^ p) = padicValNat p (q ^ m - 1) + padicValNat p p :=
    padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hqm1 hqm
      (fun h => hpq (hp.dvd_of_dvd_pow h)) hp.ne_zero
  have hqpow : (q ^ m) ^ p - 1 ^ p = q ^ n - 1 := by
    rw [one_pow, ← pow_mul, hm, mul_comm]
  have hdvdN : (q ^ m - 1) * Φ.natAbs ∣ q ^ n - 1 := by
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
    rw [← Int.natCast_dvd_natCast]
    push_cast [h1, h2]
    rw [abs_of_pos hΦpos]
    exact hdvdZ
  have hΦn0 : Φ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΦpos.ne'
  have hqm0 : q ^ m - 1 ≠ 0 := by omega
  have hqn1 : 1 < q ^ n := Nat.one_lt_pow (by omega) (by omega)
  have hqn0 : q ^ n - 1 ≠ 0 := by omega
  have hfac : (q ^ m - 1).factorization p + Φ.natAbs.factorization p ≤
      (q ^ n - 1).factorization p := by
    have := (Nat.factorization_le_iff_dvd (mul_ne_zero hqm0 hΦn0) hqn0).mpr hdvdN p
    rwa [Nat.factorization_mul hqm0 hΦn0, Finsupp.add_apply] at this
  have hlte' : (q ^ n - 1).factorization p = (q ^ m - 1).factorization p + 1 := by
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, ← hqpow, hlte, padicValNat_self]
  omega

end Erdos1052BangR2Aux

open Polynomial in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R3.H1 := by
  intro q e hq_prime hq_ne2 he hodd
  have hq : 3 ≤ q := by
    have := hq_prime.two_le
    omega
  set n := 2 * e with hn
  set Φ : ℤ := (cyclotomic n ℤ).eval (q : ℤ) with hΦ
  have hΦpos : 0 < Φ := cyclotomic_pos' n (by exact_mod_cast (show 1 < q by omega))
  have hsize : ((q : ℤ) - 1) ^ n.totient < Φ := by
    have h := sub_one_pow_totient_lt_cyclotomic_eval (show 2 ≤ n by omega)
      (show (1 : ℝ) < q by exact_mod_cast (show 1 < q by omega))
    have hev : (cyclotomic n ℝ).eval (q : ℝ) = ((Φ : ℤ) : ℝ) := by
      have := cyclotomic.eval_apply (q : ℤ) n (Int.castRingHom ℝ)
      simpa [hΦ] using this
    rw [hev] at h
    exact_mod_cast h
  have hnot2 : ¬ (2 : ℤ) ∣ Φ := Erdos1052BangR2Aux.cyc_not_two_dvd q e he hodd
  obtain ⟨r, hr, hrΦ, hrn⟩ : ∃ r, r.Prime ∧ r ∣ Φ.natAbs ∧ ¬ r ∣ n := by
    by_contra hcon
    push Not at hcon
    have hΦn0 : Φ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΦpos.ne'
    have hdvd : Φ.natAbs ∣ e := by
      rw [← Nat.factorization_le_iff_dvd hΦn0 (by omega)]
      intro p
      by_cases hp : p.Prime
      · by_cases hpd : p ∣ Φ.natAbs
        · have hpn := hcon p hp hpd
          have hp2 : p ≠ 2 := by
            rintro rfl
            apply hnot2
            exact Int.natCast_dvd.mpr hpd
          have hpe : p ∣ e := by
            have hcop : Nat.Coprime p 2 :=
              (Nat.coprime_primes hp Nat.prime_two).mpr hp2
            exact hcop.dvd_of_dvd_mul_left hpn
          have hle1 := Erdos1052BangR2Aux.factorization_le_one q e p hq he hp hp2 hpn
            (Int.natCast_dvd.mpr hpd)
          have hge1 : 1 ≤ e.factorization p :=
            (hp.dvd_iff_one_le_factorization (by omega)).mp hpe
          exact hle1.trans hge1
        · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    have hle : Φ.natAbs ≤ e := Nat.le_of_dvd (by omega) hdvd
    have hφ : n.totient = e.totient := by
      rw [hn, Nat.totient_mul (Nat.coprime_two_left.mpr hodd), Nat.totient_two, one_mul]
    have hbig : e < 2 ^ e.totient := Erdos1052BangR2Aux.lt_two_pow_totient e hodd he
    have h2le : (2 : ℤ) ^ n.totient ≤ ((q : ℤ) - 1) ^ n.totient := by
      apply pow_le_pow_left₀ (by norm_num)
      have : (3 : ℤ) ≤ q := by exact_mod_cast hq
      linarith
    have hlt : (e : ℤ) < Φ := by
      calc (e : ℤ) < 2 ^ e.totient := by exact_mod_cast hbig
        _ = 2 ^ n.totient := by rw [hφ]
        _ ≤ ((q : ℤ) - 1) ^ n.totient := h2le
        _ < Φ := hsize
    have habs : (Φ.natAbs : ℤ) = Φ := Int.natAbs_of_nonneg hΦpos.le
    omega
  have := Fact.mk hr
  have hrΦ' : ((Φ : ℤ) : ZMod r) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hrΦ
  have hroot : IsRoot (cyclotomic n (ZMod r)) (q : ZMod r) := by
    have h := cyclotomic.eval_apply (q : ℤ) n (Int.castRingHom (ZMod r))
    simp only [eq_intCast, Int.cast_natCast] at h
    rw [IsRoot.def, h]
    exact hrΦ'
  haveI : NeZero (n : ZMod r) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hrn⟩
  have hprim : IsPrimitiveRoot (q : ZMod r) n := isRoot_cyclotomic_iff.mp hroot
  have hq0 : (q : ZMod r) ≠ 0 := hprim.ne_zero (by omega)
  have hord : orderOf (q : ZMod r) = n := hprim.eq_orderOf.symm
  have hdvdr : n ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hq0
  have hr2 := hr.two_le
  have hrlt : 2 * e < r := by
    have := Nat.le_of_dvd (by omega) hdvdr
    omega
  have hpow : (q : ZMod r) ^ e = -1 := by
    have h2e : (q : ZMod r) ^ e * (q : ZMod r) ^ e = 1 := by
      rw [← pow_add, ← two_mul]
      exact hprim.pow_eq_one
    have hne : (q : ZMod r) ^ e ≠ 1 := by
      intro h
      have := orderOf_le_of_pow_eq_one (by omega) h
      omega
    rcases mul_self_eq_one_iff.mp h2e with h | h
    · exact absurd h hne
    · exact h
  have hre : r ∣ q ^ e + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hpow, neg_add_cancel]
  have hrne2 : r ≠ 2 := by omega
  have hrdvd : r ∣ 1 + q ^ e := by simpa [add_comm] using hre
  have hmin : ∀ k : ℕ, 0 < k → k < 2 * e → ¬ r ∣ q ^ k - 1 := by
    intro k hk_pos hk_lt hdvd
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
    have hzk : ((q ^ k - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hzk
    have hle := orderOf_le_of_pow_eq_one hk_pos hzk
    omega
  exact ⟨r, hr, hrne2, hrdvd, hmin⟩
