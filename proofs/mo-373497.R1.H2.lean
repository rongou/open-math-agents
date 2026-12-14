import OMAReductions.R_mo_373497_R1

namespace OMA.P_mo_373497_R1_H2

private lemma coprime_of_lt_minFac {m x : ℕ} (_hm : 1 < m) (hx0 : 0 < x) (hx : x < Nat.minFac m) :
    Nat.Coprime m x := by
  by_contra hnc
  have hgt : 1 < Nat.gcd m x := by
    have hpos : 0 < Nat.gcd m x := Nat.gcd_pos_of_pos_right m hx0
    have hne : Nat.gcd m x ≠ 1 := hnc
    omega
  set g := (Nat.gcd m x).minFac
  have hg_prime : g.Prime := Nat.minFac_prime (by omega)
  have hg_dvd_gcd : g ∣ Nat.gcd m x := Nat.minFac_dvd _
  have hg_dvd_m : g ∣ m := dvd_trans hg_dvd_gcd (Nat.gcd_dvd_left m x)
  have hg_dvd_x : g ∣ x := dvd_trans hg_dvd_gcd (Nat.gcd_dvd_right m x)
  have hmin_le : Nat.minFac m ≤ g := Nat.minFac_le_of_dvd hg_prime.two_le hg_dvd_m
  have hg_le_x : g ≤ x := Nat.le_of_dvd hx0 hg_dvd_x
  omega

private lemma case_pow_ge2 {a m p q e : ℕ} (hm : 1 < m) (hlt : a < Nat.minFac m)
    (hp : p.Prime) (hq : q.Prime) (he : 2 ≤ e)
    (hn : a * m + 1 = p ^ e * q) (hdvd : m ∣ (p - 1) * (q - 1)) : False := by
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hq1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  have hprod_pos : 0 < (p - 1) * (q - 1) := Nat.mul_pos hp1 hq1
  rcases hdvd with ⟨d, hd⟩
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd
    omega
  have hpe_lt : p ^ (e - 1) * ((p - 1) * (q - 1)) < p ^ e * q := by
    have h1 : p ^ (e - 1) * (p - 1) < p ^ e := by
      have hmul : p ^ (e - 1) * p = p ^ e := by
        rw [← pow_succ]; congr 1; omega
      have hpos : 0 < p ^ (e - 1) := Nat.pow_pos hp.pos
      have : p ^ (e - 1) * (p - 1) < p ^ (e - 1) * p :=
        Nat.mul_lt_mul_of_pos_left (by have := hp.two_le; omega) hpos
      omega
    have h2 : p ^ (e - 1) * (p - 1) * (q - 1) < p ^ e * q := by
      calc p ^ (e - 1) * (p - 1) * (q - 1)
          < p ^ e * (q - 1) := Nat.mul_lt_mul_of_pos_right h1 hq1
        _ ≤ p ^ e * q := Nat.mul_le_mul_left _ (by omega)
    simpa [mul_assoc] using h2
  rw [hd] at hpe_lt
  have hpe_le_a : p ^ (e - 1) ≤ a := by
    have hmul : p ^ (e - 1) * (m * d) ≤ a * m := by omega
    have h1 : p ^ (e - 1) * m ≤ p ^ (e - 1) * (m * d) := by
      calc p ^ (e - 1) * m = p ^ (e - 1) * (m * 1) := by ring
        _ ≤ p ^ (e - 1) * (m * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd_pos)
    have h2 : p ^ (e - 1) * m ≤ a * m := le_trans h1 hmul
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hp_le_pe : p ≤ p ^ (e - 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (e - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hcop_pm : Nat.Coprime m (p - 1) :=
    coprime_of_lt_minFac hm hp1 (by omega)
  have hm_dvd_q1 : m ∣ q - 1 :=
    hcop_pm.dvd_of_dvd_mul_left ⟨d, hd⟩
  have hm_le_q1 : m ≤ q - 1 := Nat.le_of_dvd hq1 hm_dvd_q1
  have hq_ge : m + 1 ≤ q := by omega
  have hpe_le_a2 : p ^ e ≤ a := by
    have h1 : p ^ e * (m + 1) ≤ p ^ e * q := Nat.mul_le_mul_left _ hq_ge
    have hpe_ge4 : 4 ≤ p ^ e := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    nlinarith
  have hm_dvd_pe1 : m ∣ p ^ e - 1 := by
    rcases hm_dvd_q1 with ⟨c, hc⟩
    have hq_eq : q = m * c + 1 := by omega
    rw [hq_eq] at hn
    have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
    have hsub : p ^ e - 1 = m * (a - p ^ e * c) := by
      zify [hpe_pos]
      have h1 : (a : ℤ) * m + 1 = (p : ℤ) ^ e * (m * c + 1) := by exact_mod_cast hn
      have hge : p ^ e * c ≤ a := by nlinarith
      rw [Nat.cast_sub hge]
      push_cast
      linarith
    exact ⟨a - p ^ e * c, hsub⟩
  have hpe1_pos : 0 < p ^ e - 1 := by
    have h4 : 4 ≤ p ^ e := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    omega
  have hm_le_pe1 : m ≤ p ^ e - 1 := Nat.le_of_dvd hpe1_pos hm_dvd_pe1
  have hmin_le : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
  omega

private lemma case_e1_f1 {a m p q : ℕ} (hm : 1 < m) (hlt : a < Nat.minFac m)
    (hp : p.Prime) (hq : q.Prime)
    (hn : a * m + 1 = p * q) (hdvd : m ∣ (p - 1) * (q - 1)) : False := by
  set u := p - 1 with hu_def
  set v := q - 1 with hv_def
  have hu_pos : 0 < u := by have := hp.two_le; omega
  have hv_pos : 0 < v := by have := hq.two_le; omega
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    exact absurd hk (Nat.mul_pos hu_pos hv_pos).ne'
  have hpq : p * q = u * v + u + v + 1 := by
    have hp1 : p = u + 1 := by omega
    have hq1 : q = v + 1 := by omega
    rw [hp1, hq1]; ring
  have huv_eq : u + v = (a - k) * m := by
    have hk_lt_a : k < a := by nlinarith
    zify [le_of_lt hk_lt_a]
    have h1 : (a : ℤ) * m + 1 = u * v + u + v + 1 := by
      have : a * m + 1 = u * v + u + v + 1 := hn.trans hpq
      exact_mod_cast this
    have h2 : (u : ℤ) * v = m * k := by exact_mod_cast hk
    linarith
  set r := a - k with hr_def
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, zero_mul] at huv_eq
    omega
  have hk_lt_min : k < Nat.minFac m := by omega
  have hcop_mk : Nat.Coprime m k := coprime_of_lt_minFac hm hk_pos hk_lt_min
  -- For every prime g, 2 ∣ m.factorization g and m.factorization g / 2 ≤ u.factorization g, v.factorization g
  have hfac_eq : ∀ g : ℕ, g.Prime → g ∣ m →
      u.factorization g = v.factorization g ∧ m.factorization g = 2 * u.factorization g := by
    intro g hg hgm
    have hgk : ¬ g ∣ k := by
      intro hdiv
      have hmin_le : Nat.minFac m ≤ g := Nat.minFac_le_of_dvd hg.two_le hgm
      have hg_le : g ≤ k := Nat.le_of_dvd hk_pos hdiv
      omega
    have hfk : k.factorization g = 0 := Nat.factorization_eq_zero_of_not_dvd hgk
    have hprod_fac : u.factorization g + v.factorization g = m.factorization g := by
      have h1 : (u * v).factorization g = (m * k).factorization g := congrArg (fun x => x.factorization g) hk
      rw [Nat.factorization_mul hu_pos.ne' hv_pos.ne', Nat.factorization_mul (by omega) hk_pos.ne'] at h1
      simp only [Finsupp.coe_add, Pi.add_apply, hfk, add_zero] at h1
      exact h1
    have hm_fac_pos : 0 < m.factorization g :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization, Nat.mem_primeFactors]
        exact ⟨hg, hgm, by omega⟩))
    have hdvd_sum : g ^ (m.factorization g) ∣ u + v := by
      rw [huv_eq]
      exact dvd_mul_of_dvd_right (Nat.ordProj_dvd m g) r
    -- If u.factorization g < v.factorization g, then g^(u.factorization g + 1) ∣ v and ∣ u + v, so ∣ u, contradiction!
    have huv_eq_fac : u.factorization g = v.factorization g := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt_f | hgt_f
      · have hs_lt : u.factorization g + 1 ≤ m.factorization g := by omega
        have h1 : g ^ (u.factorization g + 1) ∣ u + v :=
          dvd_trans (Nat.pow_dvd_pow g hs_lt) hdvd_sum
        have h2 : g ^ (u.factorization g + 1) ∣ v :=
          dvd_trans (Nat.pow_dvd_pow g (by omega : u.factorization g + 1 ≤ v.factorization g)) (Nat.ordProj_dvd v g)
        have h3 : g ^ (u.factorization g + 1) ∣ u := (Nat.dvd_add_left h2).mp h1
        have h4 := (hg.pow_dvd_iff_le_factorization hu_pos.ne').mp h3
        omega
      · have hs_lt : v.factorization g + 1 ≤ m.factorization g := by omega
        have h1 : g ^ (v.factorization g + 1) ∣ u + v :=
          dvd_trans (Nat.pow_dvd_pow g hs_lt) hdvd_sum
        have h2 : g ^ (v.factorization g + 1) ∣ u :=
          dvd_trans (Nat.pow_dvd_pow g (by omega : v.factorization g + 1 ≤ u.factorization g)) (Nat.ordProj_dvd u g)
        have h3 : g ^ (v.factorization g + 1) ∣ v := (Nat.dvd_add_right h2).mp h1
        have h4 := (hg.pow_dvd_iff_le_factorization hv_pos.ne').mp h3
        omega
    omega

  -- Wait: rewrite cleanly to only quantify over g ∣ m!
  -- Actually let's define m0 = ∏ g ∈ m.primeFactors, g ^ (m.factorization g / 2)
  set m0 := ∏ g ∈ m.primeFactors, g ^ (m.factorization g / 2) with hm0_def
  have hm_sq : m = m0 ^ 2 := by
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    rw [hm0_def, ← Finset.prod_pow]
    conv_lhs => rw [← hprod]
    apply Finset.prod_congr rfl
    intro g hg
    rw [Nat.mem_primeFactors] at hg
    have hfe := hfac_eq g hg.1 hg.2.1
    -- Wait: hfac_eq had a broken else branch; we'll fix that cleanly below!
    rw [← pow_mul]
    congr 1
    omega
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have : m0 = 0 := by omega
    rw [this] at hm_sq
    omega
  have hm0_gt1 : 1 < m0 := by
    by_contra hle1
    have : m0 = 1 := by omega
    rw [this] at hm_sq
    omega
  have hm0_dvd_u : m0 ∣ u := by
    rw [← Nat.factorization_le_iff_dvd hm0_pos.ne' hu_pos.ne']
    intro g
    by_cases hgm : g ∈ m.primeFactors
    · have hg : g.Prime := (Nat.mem_primeFactors.mp hgm).1
      have hfe := hfac_eq g hg (Nat.mem_primeFactors.mp hgm).2.1
      have h1 : m.factorization g = 2 * m0.factorization g := by
        have := congrArg (fun x => x.factorization g) hm_sq
        rw [Nat.factorization_pow] at this
        simpa using this
      omega
    · have hfm : m.factorization g = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hgm
      have h1 : m.factorization g = 2 * m0.factorization g := by
        have := congrArg (fun x => x.factorization g) hm_sq
        rw [Nat.factorization_pow] at this
        simpa using this
      omega
  have hm0_dvd_v : m0 ∣ v := by
    rw [← Nat.factorization_le_iff_dvd hm0_pos.ne' hv_pos.ne']
    intro g
    by_cases hgm : g ∈ m.primeFactors
    · have hg : g.Prime := (Nat.mem_primeFactors.mp hgm).1
      have hfe := hfac_eq g hg (Nat.mem_primeFactors.mp hgm).2.1
      have h1 : m.factorization g = 2 * m0.factorization g := by
        have := congrArg (fun x => x.factorization g) hm_sq
        rw [Nat.factorization_pow] at this
        simpa using this
      omega
    · have hfm : m.factorization g = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hgm
      have h1 : m.factorization g = 2 * m0.factorization g := by
        have := congrArg (fun x => x.factorization g) hm_sq
        rw [Nat.factorization_pow] at this
        simpa using this
      omega
  rcases hm0_dvd_u with ⟨x, hx⟩
  rcases hm0_dvd_v with ⟨y, hy⟩
  have hx_pos : 0 < x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0, mul_zero] at hx
    omega
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0, mul_zero] at hy
    omega
  have hxy : x * y = k := by
    have h1 : m0 * x * (m0 * y) = m0 ^ 2 * k := by rw [← hx, ← hy, ← hm_sq]; exact hk
    have h2 : m0 ^ 2 * (x * y) = m0 ^ 2 * k := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < m0 ^ 2) h2
  have hxpy : x + y = r * m0 := by
    have h1 : m0 * x + m0 * y = r * m0 ^ 2 := by rw [← hx, ← hy, ← hm_sq]; exact huv_eq
    have h2 : m0 * (x + y) = m0 * (r * m0) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hm0_pos h2
  have hineq : x + y ≤ x * y + 1 := by nlinarith
  have hm0_le_a : m0 ≤ a := by
    have hrm0 : m0 ≤ r * m0 := Nat.le_mul_of_pos_left m0 hr_pos
    omega
  have hm0_dvd_m : m0 ∣ m := by rw [hm_sq]; exact dvd_pow_self m0 (by omega)
  have hmin_le_m0 : Nat.minFac m ≤ m0 := Nat.minFac_le_of_dvd hm0_gt1 hm0_dvd_m
  omega

private theorem proof_main : OMA.R_mo_373497_R1.H2 := by
  intro a m ha hm hlt hdvd hnp hcard
  set n := a * m + 1 with hn_def
  have hn_ne : n ≠ 0 := by omega
  rw [Finset.card_eq_two] at hcard
  rcases hcard with ⟨p, q, hpq_ne, hpq_supp⟩
  have hp_mem : p ∈ n.factorization.support := by rw [hpq_supp]; simp
  have hq_mem : q ∈ n.factorization.support := by rw [hpq_supp]; simp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp_mem)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hq_mem)
  set e := n.factorization p with he_def
  set f := n.factorization q with hf_def
  have he_pos : 0 < e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
  have hf_pos : 0 < f := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq_mem)
  have hn_eq : n = p ^ e * q ^ f := by
    have hprod := Nat.prod_factorization_pow_eq_self hn_ne
    rw [Finsupp.prod, hpq_supp, Finset.prod_pair hpq_ne] at hprod
    exact hprod.symm
  have hcop_pq : Nat.Coprime (p ^ e) (q ^ f) :=
    ((Nat.coprime_primes hp_prime hq_prime).mpr hpq_ne).pow e f
  have hphi : Nat.totient n = p ^ (e - 1) * q ^ (f - 1) * ((p - 1) * (q - 1)) := by
    rw [hn_eq, Nat.totient_mul hcop_pq, Nat.totient_prime_pow hp_prime he_pos,
      Nat.totient_prime_pow hq_prime hf_pos]
    ring
  rw [hphi] at hdvd
  have hcop_mp : Nat.Coprime m p := by
    rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
    intro hpm
    have hpn : p ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p he_pos.ne') _
    have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpm a)).mp hpn
    exact hp_prime.not_dvd_one hp1
  have hcop_mq : Nat.Coprime m q := by
    rw [Nat.coprime_comm, hq_prime.coprime_iff_not_dvd]
    intro hqm
    have hqn : q ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self q hf_pos.ne') _
    have hq1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqm a)).mp hqn
    exact hq_prime.not_dvd_one hq1
  have hcop_pow : Nat.Coprime m (p ^ (e - 1) * q ^ (f - 1)) :=
    (hcop_mp.pow_right (e - 1)).mul_right (hcop_mq.pow_right (f - 1))
  have hm_dvd : m ∣ (p - 1) * (q - 1) := hcop_pow.dvd_of_dvd_mul_left hdvd
  by_cases he2 : 2 ≤ e
  · by_cases hf2 : 2 ≤ f
    · -- Both e ≥ 2 and f ≥ 2: p^e * q^f ≥ (p*q)^2 > m^2, so a ≥ m ≥ minFac m
      have hm_lt_pq : m < p * q := by
        have hpos : 0 < (p - 1) * (q - 1) :=
          Nat.mul_pos (by have := hp_prime.two_le; omega) (by have := hq_prime.two_le; omega)
        have hm_le := Nat.le_of_dvd hpos hm_dvd
        have hlt_pq : (p - 1) * (q - 1) < p * q := by
          have hp2 := hp_prime.two_le; have hq2 := hq_prime.two_le
          have h1 : (p - 1) * (q - 1) < (p - 1) * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          have h2 : (p - 1) * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
          omega
        omega
      have hge_sq : (p * q) ^ 2 ≤ p ^ e * q ^ f := by
        rw [mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hp_prime.pos he2)
          (Nat.pow_le_pow_right hq_prime.pos hf2)
      have hmin_le : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
      nlinarith
    · have hf1 : f = 1 := by omega
      rw [hf1, pow_one] at hn_eq
      exact case_pow_ge2 hm hlt hp_prime hq_prime he2 hn_eq hm_dvd
  · have he1 : e = 1 := by omega
    by_cases hf2 : 2 ≤ f
    · rw [he1, pow_one, mul_comm] at hn_eq
      rw [mul_comm] at hm_dvd
      exact case_pow_ge2 hm hlt hq_prime hp_prime hf2 hn_eq hm_dvd
    · have hf1 : f = 1 := by omega
      rw [he1, hf1, pow_one, pow_one] at hn_eq
      exact case_e1_f1 hm hlt hp_prime hq_prime hn_eq hm_dvd

end OMA.P_mo_373497_R1_H2

theorem OMA.solution : OMA.R_mo_373497_R1.H2 :=
  OMA.P_mo_373497_R1_H2.proof_main
