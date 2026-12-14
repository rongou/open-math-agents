import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H3_R1_H3_R1_H2_R1

/-!
# Reduction of Agoh-Giuga step R2.H1.R1.H3.R1.H3.R1.H2.R1.H4 (k = 8, 5 ∣ L, 2 * m * L ≤ p * q)

Splits `AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H3.R1.H3.R1.H2.R1.H4` into 4 strengthened subcases
along `(13 ∣ L vs ¬ (13 ∣ L)) × (17 ∣ L vs ¬ (17 ∣ L))`, upgrading `L.primeFactors.card` via the Euler product
of `∑ d ∈ L.divisors, 1 / d > 15333 / 500`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1

open scoped BigOperators

/- ## Section 1: Cofactor prime-factor support and 7/11 divisibility on L -/

private lemma cofactor_pf_eq {n p q : ℕ} (hsqf : Squarefree n)
    (hp_mem : p ∈ n.primeFactors) (hq_mem : q ∈ n.primeFactors) (hpq : p < q) :
    (n / (p * q)).primeFactors = (n.primeFactors.erase q).erase p ∧
      n / (p * q) * (p * q) = n := by
  have hn0 : n ≠ 0 := hsqf.ne_zero
  have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hpq.ne
  have hpq_dvd : p * q ∣ n :=
    hpq_cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
      (Nat.dvd_of_mem_primeFactors hq_mem)
  let m := n / (p * q)
  have hm_eq : m * (p * q) = n := Nat.div_mul_cancel hpq_dvd
  have hm0 : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpq_dvd)
    (Nat.mul_pos hp_pr.pos hq_pr.pos)).ne'
  have hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p := by
    have h1 : n.primeFactors = (m * p).primeFactors ∪ q.primeFactors := by
      rw [← hm_eq, ← mul_assoc, Nat.primeFactors_mul (mul_ne_zero hm0 hp_pr.ne_zero) hq_pr.ne_zero]
    have hmp_cop : Nat.Coprime (m * p) q := by
      have hsq_pq : Squarefree ((m * p) * q) := by rwa [mul_assoc, hm_eq]
      exact (Nat.squarefree_mul_iff.mp hsq_pq).1
    have hq_not_mp : q ∉ (m * p).primeFactors := fun hq_in =>
      (hq_pr.coprime_iff_not_dvd.mp hmp_cop.symm) (Nat.dvd_of_mem_primeFactors hq_in)
    have h2 : n.primeFactors.erase q = (m * p).primeFactors := by
      rw [h1, hq_pr.primeFactors, Finset.union_comm, Finset.singleton_union,
        Finset.erase_insert hq_not_mp]
    have hmp_sqf : Squarefree (m * p) :=
      hsqf.squarefree_of_dvd ⟨q, by rw [← hm_eq, mul_assoc]⟩
    have hm_p_cop : Nat.Coprime m p := (Nat.squarefree_mul_iff.mp hmp_sqf).1
    have hp_not_m : p ∉ m.primeFactors := fun hp_in =>
      (hp_pr.coprime_iff_not_dvd.mp hm_p_cop.symm) (Nat.dvd_of_mem_primeFactors hp_in)
    rw [h2, Nat.primeFactors_mul hm0 hp_pr.ne_zero, hp_pr.primeFactors, Finset.union_comm,
      Finset.singleton_union, Finset.erase_insert hp_not_m]
  exact ⟨hm_pf_eq, hm_eq⟩


private lemma exists_mem_dvd_of_prime_dvd_lcm {S : Finset ℕ} {f : ℕ → ℕ} {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ S.lcm f) : ∃ r ∈ S, q ∣ f r := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (not_le_of_gt hq.one_lt)
  | @insert a s _ ih =>
    rw [Finset.lcm_insert] at hdvd
    rcases hq.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨r, hr, hqr⟩ := ih h2
      exact ⟨r, Finset.mem_insert_of_mem hr, hqr⟩


private lemma mod_2772_of_252_396 {n : ℕ} (h1 : n % 252 = 183) (h2 : n % 396 = 111) :
    n % 2772 = 1695 := by omega

private lemma of_seven_dvd_L_no180 {n m L : ℕ} (hn_pos : 1 ≤ n) (hn36 : n % 36 = 3)
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) (hL2 : 2 * L ∣ n - 1)
    (hm_primes3 : ∀ r ∈ m.primeFactors, r = 3 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (h7L : 7 ∣ L) : n % 252 = 183 ∧ ∃ r ∈ m.primeFactors, r % 84 = 71 := by
  have h7n1 : 7 ∣ n - 1 := dvd_trans h7L (dvd_trans (dvd_mul_left L 2) hL2)
  have hn7 : n % 7 = 1 := by obtain ⟨t, ht⟩ := h7n1; omega
  have hn252 : n % 252 = 183 := by omega
  have h7lcm : 7 ∣ m.primeFactors.lcm (fun r => (r - 1) / 2) := by rwa [← hL]
  obtain ⟨r, hrm, h7r⟩ := exists_mem_dvd_of_prime_dvd_lcm (by decide : Nat.Prime 7) h7lcm
  have hr84 : r % 84 = 71 := by
    obtain ⟨t, ht⟩ := h7r
    rcases hm_primes3 r hrm with rfl | h23 | h47 | h59 <;> omega
  exact ⟨hn252, r, hrm, hr84⟩

private lemma of_not_seven_dvd_L_R3 {m L : ℕ}
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hm_primes3 : ∀ r ∈ m.primeFactors, r = 3 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (hn7L : ¬ (7 ∣ L)) : ∀ r ∈ m.primeFactors, r % 7 ≠ 1 := fun r hrm hr7 => by
  have h7r : 7 ∣ (r - 1) / 2 := by
    rcases hm_primes3 r hrm with rfl | h23 | h47 | h59
    · omega
    · exact ⟨(r - 1) / 14, by omega⟩
    · exact ⟨(r - 1) / 14, by omega⟩
    · exact ⟨(r - 1) / 14, by omega⟩
  exact hn7L (dvd_trans h7r (by rw [hL]; exact Finset.dvd_lcm hrm))

private lemma of_eleven_dvd_L_no180 {n m L : ℕ} (hn0 : n ≠ 0) (hn36 : n % 36 = 3)
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) (hL2 : 2 * L ∣ n - 1)
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hm_primes3 : ∀ r ∈ m.primeFactors, r = 3 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (hnodiv : ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1)))
    (h11L : 11 ∣ L) : n % 396 = 111 ∧ ¬ (11 ∣ n) ∧ ∃ r ∈ m.primeFactors, r % 132 = 23 := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have h11n1 : 11 ∣ n - 1 := dvd_trans h11L (dvd_trans (dvd_mul_left L 2) hL2)
  have hn11m : n % 11 = 1 := by obtain ⟨t, ht⟩ := h11n1; omega
  have hn396 : n % 396 = 111 := by omega
  have h11lcm : 11 ∣ m.primeFactors.lcm (fun r => (r - 1) / 2) := by rwa [← hL]
  obtain ⟨r, hrm, h11r⟩ := exists_mem_dvd_of_prime_dvd_lcm (by decide : Nat.Prime 11) h11lcm
  have hr132 : r % 132 = 23 := by
    obtain ⟨t, ht⟩ := h11r
    rcases hm_primes3 r hrm with rfl | h23 | h47 | h59 <;> omega
  have hnot11n : ¬ (11 ∣ n) := fun hd => by
    have h11_mem : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, hn0⟩
    have h11_sub : 11 ∣ r - 1 := ⟨(r - 1) / 11, by omega⟩
    exact hnodiv 11 h11_mem r (hm_sub hrm) h11_sub
  exact ⟨hn396, hnot11n, r, hrm, hr132⟩

private lemma of_not_eleven_dvd_L_R3 {m L : ℕ}
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hm_primes3 : ∀ r ∈ m.primeFactors, r = 3 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (hn11L : ¬ (11 ∣ L)) : ∀ r ∈ m.primeFactors, r % 11 ≠ 1 := fun r hrm hr11 => by
  have h11r : 11 ∣ (r - 1) / 2 := by
    rcases hm_primes3 r hrm with rfl | h23 | h47 | h59
    · omega
    · exact ⟨(r - 1) / 22, by omega⟩
    · exact ⟨(r - 1) / 22, by omega⟩
    · exact ⟨(r - 1) / 22, by omega⟩
  exact hn11L (dvd_trans h11r (by rw [hL]; exact Finset.dvd_lcm hrm))

/- ## Section 3: Self-contained Selberg Lambda^2 sieve (alpha = 1/4, X0 = 10^40) -/

private lemma sqf_coprime_div {u r : ℕ} (hu : Squarefree u) (hr : r ∣ u) :
    Nat.Coprime r (u / r) := by
  by_contra hnc
  have hg1 : Nat.gcd r (u / r) ≠ 1 := hnc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
  have hpr : p ∣ r := hpg.trans (Nat.gcd_dvd_left r (u / r))
  have hpq : p ∣ u / r := hpg.trans (Nat.gcd_dvd_right r (u / r))
  have hpp : p * p ∣ r * (u / r) := mul_dvd_mul hpr hpq
  rw [Nat.mul_div_cancel' hr] at hpp
  exact hp.ne_one (Nat.isUnit_iff.mp (hu p hpp))

private lemma sum_inv_totient_divisors {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    ∑ t ∈ d.divisors, (1 / (t.totient : ℝ)) = (d : ℝ) / (d.totient : ℝ) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hdt_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
  rw [eq_div_iff hdt_pos.ne']
  have hterm : ∀ t ∈ d.divisors, (1 / (t.totient : ℝ)) * (d.totient : ℝ) = ((d / t).totient : ℝ) := by
    intro t ht
    obtain ⟨htd, _⟩ := Nat.mem_divisors.mp ht
    have hcop : Nat.Coprime t (d / t) := sqf_coprime_div hd htd
    have hmul : d.totient = t.totient * (d / t).totient := by
      conv_lhs => rw [← Nat.mul_div_cancel' htd]
      exact Nat.totient_mul hcop
    have hpos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0, zero_dvd_iff] at htd
      exact hd0 htd
    have htt : (0 : ℝ) < (t.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hpos)
    rw [hmul, Nat.cast_mul, one_div, inv_mul_cancel_left₀ htt.ne']
  rw [Finset.sum_mul, Finset.sum_congr rfl hterm]
  have hbij : ∑ t ∈ d.divisors, ((d / t).totient : ℝ) = ∑ u ∈ d.divisors, (u.totient : ℝ) := by
    refine Finset.sum_bij (fun t _ => d / t) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨htd, _⟩ := Nat.mem_divisors.mp ht
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd htd, hd0⟩
    · intro t1 ht1 t2 ht2 heq
      obtain ⟨h1, _⟩ := Nat.mem_divisors.mp ht1
      obtain ⟨h2, _⟩ := Nat.mem_divisors.mp ht2
      calc t1 = t1 * (d / t1) / (d / t1) := by
            rw [Nat.mul_div_cancel _ (Nat.div_pos (Nat.le_of_dvd hd_pos h1)
              (Nat.pos_of_ne_zero (fun h => hd0 (zero_dvd_iff.mp (h ▸ h1)))))]
        _ = d / (d / t1) := by rw [Nat.mul_div_cancel' h1]
        _ = d / (d / t2) := by rw [heq]
        _ = t2 := Nat.div_div_self h2 hd0
    · intro u hu
      obtain ⟨hud, _⟩ := Nat.mem_divisors.mp hu
      exact ⟨d / u, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hud, hd0⟩, Nat.div_div_self hud hd0⟩
    · intro _ _; rfl
  rw [hbij]
  exact_mod_cast Nat.sum_totient d

private lemma primeFactors_mul_prime {r p : ℕ} (hr0 : r ≠ 0) (hp : p.Prime) (_hpr : ¬ p ∣ r) :
    (p * r).primeFactors = insert p r.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hr0, hp.primeFactors, Finset.singleton_union]

private lemma sum_mu_divisors_sqf {u : ℕ} (hu : Squarefree u) (hu0 : u ≠ 0) :
    ∑ r ∈ u.divisors, (-1 : ℝ) ^ r.primeFactors.card = if u = 1 then 1 else 0 := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases hu1 : u = 1
    · subst hu1; simp
    · rw [if_neg hu1]
      have hu_gt : 1 < u := by omega
      obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu_gt.ne'
      let r0 := u / p
      have hpr0 : r0 ≠ 0 := fun h => by
        have := Nat.mul_div_cancel' hpu
        rw [show u / p = r0 from rfl, h, mul_zero] at this
        exact hu0 this.symm
      have hp_ndvd : ¬ p ∣ r0 := fun hd => hp.ne_one (Nat.isUnit_iff.mp (hu p (by
        have := Nat.mul_dvd_mul_left p hd
        rwa [Nat.mul_div_cancel' hpu] at this)))
      have hu_eq : u = p * r0 := (Nat.mul_div_cancel' hpu).symm
      have hdiv_split : u.divisors = r0.divisors ∪ r0.divisors.image (fun d => p * d) := by
        ext d
        simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
        constructor
        · rintro ⟨hdu, _⟩
          by_cases hpd : p ∣ d
          · right
            refine ⟨d / p, ⟨?_, hpr0⟩, Nat.mul_div_cancel' hpd⟩
            have hdiv : p * (d / p) ∣ p * r0 := by rw [Nat.mul_div_cancel' hpd, ← hu_eq]; exact hdu
            exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv
          · left
            refine ⟨?_, hpr0⟩
            have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
            exact hcop.dvd_of_dvd_mul_left (hu_eq ▸ hdu)
        · rintro (⟨hdr, _⟩ | ⟨d, ⟨hdr, _⟩, rfl⟩)
          · exact ⟨hdr.trans (Nat.div_dvd_of_dvd hpu), hu0⟩
          · rw [hu_eq]
            exact ⟨mul_dvd_mul_left p hdr, mul_ne_zero hp.ne_zero hpr0⟩
      have hdisj : Disjoint r0.divisors (r0.divisors.image (fun d => p * d)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rcases Finset.mem_image.mp hd2 with ⟨d0, _, rfl⟩
        rw [Nat.mem_divisors] at hd1
        exact hp_ndvd ((dvd_mul_right p d0).trans hd1.1)
      have hinj : ∀ d1 ∈ r0.divisors, ∀ d2 ∈ r0.divisors, p * d1 = p * d2 → d1 = d2 :=
        fun d1 _ d2 _ heq => mul_left_cancel₀ hp.ne_zero heq
      have hterm : ∀ d ∈ r0.divisors,
          (-1 : ℝ) ^ (p * d).primeFactors.card = - (-1 : ℝ) ^ d.primeFactors.card := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hpr0 hd.1
        have hndvd_d : ¬ p ∣ d := fun hpd => hp_ndvd (hpd.trans hd.1)
        rw [primeFactors_mul_prime hd0 hp hndvd_d]
        have hp_not_mem : p ∉ d.primeFactors := fun h =>
          hndvd_d (Nat.dvd_of_mem_primeFactors h)
        rw [Finset.card_insert_of_notMem hp_not_mem, pow_succ]
        ring
      rw [hdiv_split, Finset.sum_union hdisj, Finset.sum_image hinj,
        Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      ring

private lemma coprime_60_iff_30 (m : ℕ) : Nat.Coprime m 60 ↔ Nat.Coprime m 30 := by
  constructor
  · intro h; exact h.coprime_dvd_right (by decide : 30 ∣ 60)
  · intro h
    have h2 : Nat.Coprime m 2 := h.coprime_dvd_right (by decide : 2 ∣ 30)
    simpa [show (60 : ℕ) = 30 * 2 by decide] using h.mul_right h2

private lemma block_count_mod60_dvd (X m r : ℕ) (hm1 : 1 ≤ m) (hm30 : Nat.Coprime m 30)
    (hr : r < 60) :
    X / (60 * m) ≤ ((Finset.Icc 1 X).filter (fun n => n % 60 = r ∧ m ∣ n)).card ∧
    ((Finset.Icc 1 X).filter (fun n => n % 60 = r ∧ m ∣ n)).card ≤ X / (60 * m) + 1 := by
  have hm60 : Nat.Coprime m 60 := (coprime_60_iff_30 m).mpr hm30
  have hm60' : Nat.Coprime 60 m := hm60.symm
  let cr := Nat.chineseRemainder hm60' r 0
  let a0 := cr.val % (60 * m)
  have hMpos : 0 < 60 * m := by positivity
  have ha0_lt : a0 < 60 * m := Nat.mod_lt _ hMpos
  have ha0_mod60 : a0 % 60 = r := by
    have h1 : cr.val % 60 = r % 60 := cr.2.1
    change (cr.val % (60 * m)) % 60 = r
    rw [Nat.mod_mod_of_dvd cr.val (dvd_mul_right 60 m), h1, Nat.mod_eq_of_lt hr]
  have ha0_dvdm : m ∣ a0 := by
    have h1 : cr.val % m = 0 % m := cr.2.2
    rw [Nat.dvd_iff_mod_eq_zero]
    change (cr.val % (60 * m)) % m = 0
    rw [Nat.mod_mod_of_dvd cr.val (dvd_mul_left m 60), h1, Nat.zero_mod]
  have hiff : ∀ n : ℕ, (n % 60 = r ∧ m ∣ n) ↔ n % (60 * m) = a0 := fun n => by
    constructor
    · rintro ⟨hn60, hnm⟩
      have hmod60 : n ≡ a0 [MOD 60] := by change n % 60 = a0 % 60; rw [hn60, ha0_mod60]
      have hmodm : n ≡ a0 [MOD m] := by
        change n % m = a0 % m
        rw [Nat.mod_eq_zero_of_dvd hnm, Nat.mod_eq_zero_of_dvd ha0_dvdm]
      have hmodM : n ≡ a0 [MOD 60 * m] := (Nat.modEq_and_modEq_iff_modEq_mul hm60').mp ⟨hmod60, hmodm⟩
      change n % (60 * m) = a0 % (60 * m) at hmodM
      rwa [Nat.mod_eq_of_lt ha0_lt] at hmodM
    · intro hM
      refine ⟨?_, ?_⟩
      · have : n % 60 = (n % (60 * m)) % 60 := (Nat.mod_mod_of_dvd _ (dvd_mul_right 60 m)).symm
        rw [this, hM, ha0_mod60]
      · have hmodm : n % m = (n % (60 * m)) % m := (Nat.mod_mod_of_dvd _ (dvd_mul_left m 60)).symm
        rw [Nat.dvd_iff_mod_eq_zero, hmodm, hM]
        exact Nat.mod_eq_zero_of_dvd ha0_dvdm
  let B := (Finset.Icc 1 X).filter (fun n => n % 60 = r ∧ m ∣ n)
  let Q := X / (60 * m)
  constructor
  · have hlower_fn : Finset.image (fun q => q * (60 * m) + if a0 = 0 then (60 * m) else a0)
        (Finset.range Q) ⊆ B := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
      rw [Finset.mem_range] at hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, (hiff _).mpr ?_⟩
      · by_cases ha : a0 = 0
        · simp [ha]; omega
        · simp [ha]; omega
      · have hqX : (q + 1) * (60 * m) ≤ Q * (60 * m) := Nat.mul_le_mul_right _ hq
        have hQX : Q * (60 * m) ≤ X := Nat.div_mul_le_self X (60 * m)
        by_cases ha : a0 = 0
        · simp [ha]
          linarith [add_one_mul q (60 * m), hqX, hQX]
        · simp [ha]
          have ha_le : a0 ≤ 60 * m := ha0_lt.le
          linarith [add_one_mul q (60 * m), hqX, hQX, ha_le]
      · by_cases ha : a0 = 0
        · simp [ha]
        · simp [ha, Nat.add_mod, Nat.mod_eq_of_lt ha0_lt]
    have hinj : Function.Injective (fun q => q * (60 * m) + if a0 = 0 then (60 * m) else a0) := by
      intro q1 q2 heq
      exact mul_right_cancel₀ hMpos.ne' (Nat.add_right_cancel heq)
    calc Q = (Finset.range Q).card := (Finset.card_range Q).symm
      _ = ((Finset.range Q).image _).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ B.card := Finset.card_le_card hlower_fn
  · have himg : B.image (fun n => (n - 1) / (60 * m)) ⊆ Finset.range (Q + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      have : (n - 1) / (60 * m) ≤ X / (60 * m) := Nat.div_le_div_right (by omega)
      omega
    have hinj : ∀ n1 ∈ B, ∀ n2 ∈ B, (n1 - 1) / (60 * m) = (n2 - 1) / (60 * m) → n1 = n2 := by
      intro n1 hn1 n2 hn2 heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      have hm1' := (hiff n1).mp hn1.2
      have hm2' := (hiff n2).mp hn2.2
      by_cases ha : a0 = 0
      · have hd1 : (60 * m) ∣ n1 := Nat.dvd_of_mod_eq_zero (by rwa [ha] at hm1')
        have hd2 : (60 * m) ∣ n2 := Nat.dvd_of_mod_eq_zero (by rwa [ha] at hm2')
        obtain ⟨k1, hk1⟩ := hd1
        obtain ⟨k2, hk2⟩ := hd2
        have hk1_pos : 1 ≤ k1 := by
          by_contra hk; have : k1 = 0 := by omega
          rw [this, mul_zero] at hk1; omega
        have hk2_pos : 1 ≤ k2 := by
          by_contra hk; have : k2 = 0 := by omega
          rw [this, mul_zero] at hk2; omega
        have hq1 : (n1 - 1) / (60 * m) = k1 - 1 := by
          rw [hk1]
          have hsub : 60 * m * k1 - 1 = (60 * m) * (k1 - 1) + (60 * m - 1) := by
            conv_lhs => rw [show k1 = (k1 - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
            omega
          rw [hsub, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega)]; ring
        have hq2 : (n2 - 1) / (60 * m) = k2 - 1 := by
          rw [hk2]
          have hsub : 60 * m * k2 - 1 = (60 * m) * (k2 - 1) + (60 * m - 1) := by
            conv_lhs => rw [show k2 = (k2 - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
            omega
          rw [hsub, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega)]; ring
        rw [hq1, hq2] at heq
        have hk : k1 = k2 := by omega
        rw [hk1, hk2, hk]
      · have h1pos : 1 ≤ a0 := by omega
        have hn1_eq : n1 = (60 * m) * (n1 / (60 * m)) + a0 := by
          rw [← hm1']; exact (Nat.div_add_mod n1 (60 * m)).symm
        have hn2_eq : n2 = (60 * m) * (n2 / (60 * m)) + a0 := by
          rw [← hm2']; exact (Nat.div_add_mod n2 (60 * m)).symm
        have hdiv0 : (a0 - 1) / (60 * m) = 0 := Nat.div_eq_of_lt (by omega)
        have hq1 : (n1 - 1) / (60 * m) = n1 / (60 * m) := by
          have hsub : n1 - 1 = (60 * m) * (n1 / (60 * m)) + (a0 - 1) := by
            conv_lhs => rw [hn1_eq]
            omega
          rw [hsub, Nat.mul_add_div hMpos, hdiv0]; ring
        have hq2 : (n2 - 1) / (60 * m) = n2 / (60 * m) := by
          have hsub : n2 - 1 = (60 * m) * (n2 / (60 * m)) + (a0 - 1) := by
            conv_lhs => rw [hn2_eq]
            omega
          rw [hsub, Nat.mul_add_div hMpos, hdiv0]; ring
        rw [hq1, hq2] at heq
        rw [hn1_eq, hn2_eq, heq]
    calc B.card = (B.image (fun n => (n - 1) / (60 * m))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Q + 1)).card := Finset.card_le_card himg
      _ = Q + 1 := Finset.card_range (Q + 1)

private lemma block_count_mod60_err (R : Finset ℕ) (hR : ∀ r ∈ R, r < 60)
    (X m : ℕ) (hm1 : 1 ≤ m) (hm30 : Nat.Coprime m 30) :
    |(((Finset.Icc 1 X).filter (fun n => n % 60 ∈ R ∧ m ∣ n)).card : ℝ) -
      (R.card : ℝ) * (X : ℝ) / (60 * (m : ℝ))| ≤ (R.card : ℝ) := by
  let A := Finset.Icc 1 X
  let F : ℕ → Finset ℕ := fun r => A.filter (fun n => n % 60 = r ∧ m ∣ n)
  let B := A.filter (fun n => n % 60 ∈ R ∧ m ∣ n)
  have hB : B = R.biUnion F := by
    ext n
    simp only [B, F, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hnA, hnR, hmd⟩
      exact ⟨n % 60, hnR, hnA, rfl, hmd⟩
    · rintro ⟨r, hrR, hnA, rfl, hmd⟩
      exact ⟨hnA, hrR, hmd⟩
  have hdisj : Set.PairwiseDisjoint (R : Set ℕ) F := by
    intro r1 _ r2 _ hne
    exact Finset.disjoint_filter.mpr fun n _ h1 h2 => hne (h1.1.symm.trans h2.1)
  have hcard : B.card = ∑ r ∈ R, (F r).card := by
    rw [hB, Finset.card_biUnion hdisj]
  have herr : ∀ r ∈ R, |((F r).card : ℝ) - (X : ℝ) / (60 * (m : ℝ))| ≤ 1 := fun r hr => by
    obtain ⟨hl, hu⟩ := block_count_mod60_dvd X m r hm1 hm30 (hR r hr)
    have hMpos : 0 < 60 * m := by omega
    have hq1 : (X / (60 * m) : ℕ) * (60 * m) ≤ X := Nat.div_mul_le_self X (60 * m)
    have hq2 : X < (X / (60 * m) + 1) * (60 * m) := by linarith [Nat.lt_mul_div_succ X hMpos]
    have hq1R : ((X / (60 * m) : ℕ) : ℝ) * (60 * (m : ℝ)) ≤ (X : ℝ) := by exact_mod_cast hq1
    have hq2R : (X : ℝ) < (((X / (60 * m) : ℕ) : ℝ) + 1) * (60 * (m : ℝ)) := by exact_mod_cast hq2
    have hdiv_lo : (X : ℝ) / (60 * (m : ℝ)) - 1 < ((X / (60 * m) : ℕ) : ℝ) := by
      have : (X : ℝ) / (60 * (m : ℝ)) < ((X / (60 * m) : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity)).mpr hq2R
      linarith
    have hdiv_hi : ((X / (60 * m) : ℕ) : ℝ) ≤ (X : ℝ) / (60 * (m : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr hq1R
    have hlR : ((X / (60 * m) : ℕ) : ℝ) ≤ ((F r).card : ℝ) := by exact_mod_cast hl
    have huR : ((F r).card : ℝ) ≤ ((X / (60 * m) : ℕ) : ℝ) + 1 := by exact_mod_cast hu
    rw [abs_le]
    constructor <;> linarith
  have hcast : (B.card : ℝ) - (R.card : ℝ) * (X : ℝ) / (60 * (m : ℝ)) =
      ∑ r ∈ R, (((F r).card : ℝ) - (X : ℝ) / (60 * (m : ℝ))) := by
    rw [hcard, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hcast]
  calc |∑ r ∈ R, (((F r).card : ℝ) - (X : ℝ) / (60 * (m : ℝ)))|
      ≤ ∑ r ∈ R, |((F r).card : ℝ) - (X : ℝ) / (60 * (m : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := Finset.sum_le_sum herr
    _ = (R.card : ℝ) := by simp

private lemma selberg_pi60_le (R : Finset ℕ) (hR : ∀ r ∈ R, r < 60) (X z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) ≤
      (z : ℝ) +
      (R.card : ℝ) * (X : ℝ) / (60 * ∑ d ∈ (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
        (1 / (d.totient : ℝ))) +
      (R.card : ℝ) * (((Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card : ℝ) ^ 2 := by
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)
  let L : ℝ := ∑ l ∈ D, (1 / (l.totient : ℝ))
  let mu : ℕ → ℝ := fun n => (-1 : ℝ) ^ n.primeFactors.card
  let lam : ℕ → ℝ := fun d =>
    (mu d * (d : ℝ)) / (L * (d.totient : ℝ)) *
      ∑ m ∈ D.filter (fun m => d * m ≤ z ∧ Nat.Coprime m d), (1 / (m.totient : ℝ))
  have h1D : 1 ∈ D := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_refl 1, hz⟩, squarefree_one, Nat.coprime_one_left 30⟩
  have hD_pos : ∀ d ∈ D, 1 ≤ d ∧ d ≤ z ∧ Squarefree d ∧ Nat.Coprime d 30 := fun d hd => by
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2.1, hd.2.2⟩
  have hL_ge : 1 ≤ L := by
    have hterm : ∀ l ∈ D, (0 : ℝ) ≤ 1 / (l.totient : ℝ) := fun l _ => by positivity
    calc (1 : ℝ) = 1 / ((1 : ℕ).totient : ℝ) := by simp
      _ ≤ ∑ l ∈ D, (1 / (l.totient : ℝ)) := Finset.single_le_sum hterm h1D
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos hL_ge
  have hlam1 : lam 1 = 1 := by
    have hf : D.filter (fun m => 1 * m ≤ z ∧ Nat.Coprime m 1) = D := by
      ext m; simp only [Finset.mem_filter, one_mul, Nat.coprime_one_right_eq_true, and_true]
      constructor
      · intro hm; exact hm.1
      · intro hm; exact ⟨hm, (hD_pos m hm).2.1⟩
    simp only [lam, hf, Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one,
      mul_one, Nat.totient_one, mu]
    rw [one_div, inv_mul_cancel₀ hL_pos.ne']
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := fun d hd => by
    obtain ⟨hd1, hdz, hdSqf, hd30⟩ := hD_pos d hd
    have hd0 : d ≠ 0 := by omega
    let Mset := D.filter (fun m => d * m ≤ z ∧ Nat.Coprime m d)
    have hprod_le_L : (∑ t ∈ d.divisors, (1 / (t.totient : ℝ))) *
        (∑ m ∈ Mset, (1 / (m.totient : ℝ))) ≤ L := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let Pset := d.divisors ×ˢ Mset
      have hmap : Pset.image (fun x => x.1 * x.2) ⊆ D := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨⟨t, m⟩, htm, rfl⟩
        rw [Finset.mem_product, Nat.mem_divisors] at htm
        rcases htm with ⟨⟨htd, _⟩, hmM⟩
        rw [Finset.mem_filter] at hmM
        rcases hmM with ⟨hmD, hdmz, hcmd⟩
        obtain ⟨hm1, _, hmSqf, hm30⟩ := hD_pos m hmD
        have ht1 : 1 ≤ t := by
          by_contra h0; have : t = 0 := by omega
          rw [this, zero_dvd_iff] at htd; exact hd0 htd
        have htSqf : Squarefree t := hdSqf.squarefree_of_dvd htd
        have ht30 : Nat.Coprime t 30 := hd30.coprime_dvd_left htd
        have hctm : Nat.Coprime t m := hcmd.symm.coprime_dvd_left htd
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos ht1 hm1, ?_⟩, ?_, ht30.mul_left hm30⟩
        · exact (Nat.mul_le_mul_right m (Nat.le_of_dvd hd1 htd)).trans hdmz
        · exact (Nat.squarefree_mul hctm).mpr ⟨htSqf, hmSqf⟩
      have hinj : ∀ x ∈ Pset, ∀ y ∈ Pset, x.1 * x.2 = y.1 * y.2 → x = y := by
        rintro ⟨t1, m1⟩ hx ⟨t2, m2⟩ hy heq
        rw [Finset.mem_product, Nat.mem_divisors] at hx hy
        have h1d := hx.1.1
        have h2d := hy.1.1
        rw [Finset.mem_filter] at hx hy
        have hc1 : Nat.Coprime d m1 := hx.2.2.2.symm
        have hc2 : Nat.Coprime d m2 := hy.2.2.2.symm
        have hg1 : Nat.gcd d (t1 * m1) = t1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel_right t1 hc1.symm, Nat.gcd_eq_right h1d]
        have hg2 : Nat.gcd d (t2 * m2) = t2 := by
          rw [Nat.Coprime.gcd_mul_right_cancel_right t2 hc2.symm, Nat.gcd_eq_right h2d]
        have ht_eq : t1 = t2 := by rw [← hg1, heq, hg2]
        have ht1_pos : 0 < t1 := by
          by_contra h0; have : t1 = 0 := by omega
          rw [this, zero_dvd_iff] at h1d; exact hd0 h1d
        have hm_eq : m1 = m2 := by
          rw [ht_eq] at heq
          have : 0 < t2 := ht_eq ▸ ht1_pos
          exact mul_left_cancel₀ this.ne' heq
        exact Prod.ext ht_eq hm_eq
      have hterm_eq : ∀ x ∈ Pset, (1 / (x.1.totient : ℝ)) * (1 / (x.2.totient : ℝ)) =
          1 / ((x.1 * x.2).totient : ℝ) := fun ⟨t, m⟩ htm => by
        rw [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at htm
        have hcop : Nat.Coprime t m := htm.2.2.2.symm.coprime_dvd_left htm.1.1
        rw [Nat.totient_mul hcop]; push_cast; ring
      calc ∑ x ∈ Pset, (1 / (x.1.totient : ℝ)) * (1 / (x.2.totient : ℝ))
          = ∑ x ∈ Pset, (1 / ((x.1 * x.2).totient : ℝ)) := Finset.sum_congr rfl hterm_eq
        _ = ∑ u ∈ Pset.image (fun x => x.1 * x.2), (1 / (u.totient : ℝ)) :=
            (Finset.sum_image (f := fun u : ℕ => 1 / (u.totient : ℝ)) hinj).symm
        _ ≤ ∑ u ∈ D, (1 / (u.totient : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => by positivity
    rw [sum_inv_totient_divisors hdSqf hd0] at hprod_le_L
    have hmu_abs : |mu d| = 1 := by simp [mu]
    have hsum_nn : 0 ≤ ∑ m ∈ Mset, (1 / (m.totient : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
    have hlam_abs_eq : |lam d| = ((d : ℝ) / (L * (d.totient : ℝ))) *
        ∑ m ∈ Mset, (1 / (m.totient : ℝ)) := by
      simp only [lam, abs_mul, abs_div, hmu_abs, one_mul]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
      rw [abs_of_nonneg hd_nn, abs_of_nonneg hL_pos.le,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d.totient : ℝ)), abs_of_nonneg hsum_nn]
    rw [hlam_abs_eq]
    have h1 : ((d : ℝ) / (L * (d.totient : ℝ))) * ∑ m ∈ Mset, (1 / (m.totient : ℝ)) =
        (((d : ℝ) / (d.totient : ℝ)) * ∑ m ∈ Mset, (1 / (m.totient : ℝ))) / L := by ring
    rw [h1]
    exact (div_le_one hL_pos).mpr hprod_le_L
  have hdiag : ∀ l ∈ D, ∑ d ∈ D.filter (fun d => l ∣ d), lam d / (d : ℝ) =
      mu l / (L * (l.totient : ℝ)) := fun l hl => by
    obtain ⟨hl1, hlz, hlSqf, hl30⟩ := hD_pos l hl
    have hl0 : l ≠ 0 := by omega
    have hlt_pos : (0 : ℝ) < (l.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hl1)
    let P_pairs := (D ×ˢ D).filter (fun x => l * (x.1 * x.2) ≤ z ∧
      Nat.Coprime x.1 l ∧ Nat.Coprime x.2 (l * x.1))
    let S_inner := ∑ d ∈ D.filter (fun d => l ∣ d), lam d / (d : ℝ)
    have hstep1 : S_inner = (mu l / (L * (l.totient : ℝ))) *
        ∑ x ∈ P_pairs, mu x.1 / ((x.1.totient : ℝ) * (x.2.totient : ℝ)) := by
      have hbij : ∑ d ∈ D.filter (fun d => l ∣ d), lam d / (d : ℝ) =
          ∑ r ∈ D.filter (fun r => l * r ≤ z ∧ Nat.Coprime r l),
            (mu (l * r) / (L * ((l * r).totient : ℝ))) *
              ∑ m ∈ D.filter (fun m => l * r * m ≤ z ∧ Nat.Coprime m (l * r)),
                (1 / (m.totient : ℝ)) := by
        refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_filter] at hd
          rcases hd with ⟨hdD, hld⟩
          obtain ⟨hd1, hdz, hdSqf, hd30⟩ := hD_pos d hdD
          have hr1 : 1 ≤ d / l := Nat.div_pos (Nat.le_of_dvd hd1 hld) hl1
          have hrz : d / l ≤ z := (Nat.div_le_self d l).trans hdz
          have hrSqf : Squarefree (d / l) := hdSqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hld)
          have hr30 : Nat.Coprime (d / l) 30 := hd30.coprime_dvd_left (Nat.div_dvd_of_dvd hld)
          have hcl : Nat.Coprime (d / l) l := (sqf_coprime_div hdSqf hld).symm
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrz⟩, hrSqf, hr30⟩, ?_, hcl⟩
          rw [Nat.mul_div_cancel' hld]; exact hdz
        · intro d1 hd1 d2 hd2 heq
          rw [Finset.mem_filter] at hd1 hd2
          have := congrArg (fun x => l * x) heq
          simpa [Nat.mul_div_cancel' hd1.2, Nat.mul_div_cancel' hd2.2] using this
        · intro r hr
          rw [Finset.mem_filter] at hr
          rcases hr with ⟨hrD, hlr_z, hcl⟩
          obtain ⟨hr1, _, hrSqf, hr30⟩ := hD_pos r hrD
          refine ⟨l * r, ?_, Nat.mul_div_cancel_left r hl1⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hl1 hr1, hlr_z⟩,
            (Nat.squarefree_mul hcl.symm).mpr ⟨hlSqf, hrSqf⟩, hl30.mul_left hr30⟩, dvd_mul_right l r⟩
        · intro d hd
          rw [Finset.mem_filter] at hd
          obtain ⟨hd1, _, _, _⟩ := hD_pos d hd.1
          have hdl : l * (d / l) = d := Nat.mul_div_cancel' hd.2
          have hdt_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
          have hd_ne : (d : ℝ) ≠ 0 := by positivity
          dsimp only [lam]
          rw [hdl]
          field_simp [hd_ne, hL_pos.ne', hdt_pos.ne']
      change S_inner = _ at hbij
      rw [hbij]
      have hterm_r : ∀ r ∈ D.filter (fun r => l * r ≤ z ∧ Nat.Coprime r l),
          (mu (l * r) / (L * ((l * r).totient : ℝ))) *
            ∑ m ∈ D.filter (fun m => l * r * m ≤ z ∧ Nat.Coprime m (l * r)), (1 / (m.totient : ℝ)) =
          (mu l / (L * (l.totient : ℝ))) *
            ∑ m ∈ D.filter (fun m => l * r * m ≤ z ∧ Nat.Coprime m (l * r)),
              (mu r / ((r.totient : ℝ) * (m.totient : ℝ))) := by
        intro r hr
        rw [Finset.mem_filter] at hr
        rcases hr with ⟨hrD, _, hrl⟩
        obtain ⟨hr1, _, _, _⟩ := hD_pos r hrD
        have hmu_lr : mu (l * r) = mu l * mu r := by
          have hr0 : r ≠ 0 := by omega
          dsimp only [mu]
          rw [Nat.primeFactors_mul hl0 hr0,
            Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hrl.symm), pow_add]
        have htot_lr : (l * r).totient = l.totient * r.totient := Nat.totient_mul hrl.symm
        rw [hmu_lr, htot_lr]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_filter] at hm
        obtain ⟨hm1, _, _, _⟩ := hD_pos m hm.1
        push_cast
        have hrt_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
        have hmt_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm1)
        field_simp [hL_pos.ne', hlt_pos.ne', hrt_pos.ne', hmt_pos.ne']
      rw [Finset.sum_congr rfl hterm_r, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hx1D, _, hx1_cop⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hx2D, hx2_mul, hx2_cop⟩ := Finset.mem_filter.mp hx2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1D, hx2D⟩,
          by simpa [mul_assoc] using hx2_mul, hx1_cop, hx2_cop⟩
      · rintro ⟨r1, m1⟩ _ ⟨r2, m2⟩ _ heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rfl
      · rintro ⟨r, m⟩ hrm
        rw [Finset.mem_filter, Finset.mem_product] at hrm
        obtain ⟨hm1, _, _, _⟩ := hD_pos m hrm.1.2
        have hlr : l * r ≤ l * (r * m) := Nat.mul_le_mul_left l (Nat.le_mul_of_pos_right r hm1)
        refine ⟨Sigma.mk r m, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hrm.1.1, hlr.trans hrm.2.1, hrm.2.2.1⟩,
          Finset.mem_filter.mpr ⟨hrm.1.2, by simpa [mul_assoc] using hrm.2.1, hrm.2.2.2⟩⟩, rfl⟩
      · intro x _; rfl
    have hstep2 : ∑ x ∈ P_pairs, mu x.1 / ((x.1.totient : ℝ) * (x.2.totient : ℝ)) =
        ∑ u ∈ D.filter (fun u => l * u ≤ z ∧ Nat.Coprime u l),
          (1 / (u.totient : ℝ)) * ∑ r ∈ u.divisors, mu r := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => Sigma.mk (x.1 * x.2) x.1) ?_ ?_ ?_ ?_
      · rintro ⟨r, m⟩ hrm
        rw [Finset.mem_filter, Finset.mem_product] at hrm
        obtain ⟨hr1, _, hrSqf, hr30⟩ := hD_pos r hrm.1.1
        obtain ⟨hm1, _, hmSqf, hm30⟩ := hD_pos m hrm.1.2
        have hcml : Nat.Coprime m l := hrm.2.2.2.coprime_dvd_right (dvd_mul_right l r)
        have hcmr : Nat.Coprime m r := hrm.2.2.2.coprime_dvd_right (dvd_mul_left r l)
        have hrmD : r * m ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hm1,
            (Nat.le_mul_of_pos_left (r * m) hl1).trans hrm.2.1⟩,
           (Nat.squarefree_mul hcmr.symm).mpr ⟨hrSqf, hmSqf⟩, hr30.mul_left hm30⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hrmD, hrm.2.1, hrm.2.2.1.mul_left hcml⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right r m, (Nat.mul_pos hr1 hm1).ne'⟩⟩
      · rintro ⟨r1, m1⟩ h1 ⟨r2, m2⟩ h2 heq
        rw [Finset.mem_filter, Finset.mem_product] at h1 h2
        obtain ⟨hr1, _, _, _⟩ := hD_pos r1 h1.1.1
        have hr_eq : r1 = r2 := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
        have hmul_eq : r1 * m1 = r2 * m2 := congrArg Sigma.fst heq
        rw [hr_eq] at hmul_eq
        have hr2_pos : 0 < r2 := by omega
        exact Prod.ext hr_eq (mul_left_cancel₀ hr2_pos.ne' hmul_eq)
      · rintro ⟨u, r⟩ hur
        rw [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hur
        rcases hur with ⟨⟨huD, hluz, hcul⟩, hru, hu0⟩
        obtain ⟨hu1, huz, huSqf, hu30⟩ := hD_pos u huD
        have hr1 : 1 ≤ r := by
          by_contra h0; have : r = 0 := by omega
          rw [this, zero_dvd_iff] at hru; exact hu0 hru
        have hm1 : 1 ≤ u / r := Nat.div_pos (Nat.le_of_dvd hu1 hru) hr1
        have hrD : r ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hr1, (Nat.le_of_dvd hu1 hru).trans huz⟩,
           huSqf.squarefree_of_dvd hru, hu30.coprime_dvd_left hru⟩
        have hmD : u / r ∈ D := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hm1, (Nat.div_le_self u r).trans huz⟩,
           huSqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hru),
           hu30.coprime_dvd_left (Nat.div_dvd_of_dvd hru)⟩
        have hcr_m : Nat.Coprime (u / r) r := (sqf_coprime_div huSqf hru).symm
        have hcr_l : Nat.Coprime r l := hcul.coprime_dvd_left hru
        have hcm_l : Nat.Coprime (u / r) l := hcul.coprime_dvd_left (Nat.div_dvd_of_dvd hru)
        refine ⟨(r, u / r), ?_, Sigma.ext (Nat.mul_div_cancel' hru) (by simp)⟩
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hrD, hmD⟩, ?_, hcr_l, hcm_l.mul_right hcr_m⟩
        rwa [Nat.mul_div_cancel' hru]
      · rintro ⟨r, m⟩ hrm
        rw [Finset.mem_filter, Finset.mem_product] at hrm
        have hcmr : Nat.Coprime r m := (hrm.2.2.2.coprime_dvd_right (dvd_mul_left r l)).symm
        rw [Nat.totient_mul hcmr]; push_cast; ring
    have hstep3 : ∑ u ∈ D.filter (fun u => l * u ≤ z ∧ Nat.Coprime u l),
        (1 / (u.totient : ℝ)) * ∑ r ∈ u.divisors, mu r = 1 := by
      have hterm_u : ∀ u ∈ D.filter (fun u => l * u ≤ z ∧ Nat.Coprime u l),
          (1 / (u.totient : ℝ)) * ∑ r ∈ u.divisors, mu r = if u = 1 then (1 : ℝ) else 0 := by
        intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨hu1, _, huSqf, _⟩ := hD_pos u hu.1
        rw [sum_mu_divisors_sqf huSqf (by omega)]
        by_cases hu_eq : u = 1
        · subst hu_eq; simp
        · simp [hu_eq]
      rw [Finset.sum_congr rfl hterm_u, Finset.sum_ite_eq']
      have h1mem : 1 ∈ D.filter (fun u => l * u ≤ z ∧ Nat.Coprime u l) :=
        Finset.mem_filter.mpr ⟨h1D, by simpa using hlz, Nat.coprime_one_left l⟩
      simp [h1mem]
    change S_inner = mu l / (L * (l.totient : ℝ))
    rw [hstep1, hstep2, hstep3, mul_one]
  let P60 := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % 60 ∈ R)
  let A60 := (Finset.Icc 1 X).filter (fun n => n % 60 ∈ R)
  have hP_split : P60.card ≤ z + (P60.filter (fun p => z < p)).card := by
    have hsub : P60 = P60.filter (fun p => p ≤ z) ∪ P60.filter (fun p => z < p) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hpz : p ≤ z
      · simp [hpz, show ¬ z < p by omega]
      · simp [hpz, show z < p by omega]
    have hle_z : (P60.filter (fun p => p ≤ z)).card ≤ z := by
      have hs : P60.filter (fun p => p ≤ z) ⊆ Finset.Icc 1 z := fun p hp => by
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.1.1, hp.2⟩
      exact (Finset.card_le_card hs).trans (by simp)
    have hcard_le := Finset.card_union_le (P60.filter (fun p => p ≤ z)) (P60.filter (fun p => z < p))
    rw [← hsub] at hcard_le
    omega
  have hP_le_R : ((P60.filter (fun p => z < p)).card : ℝ) ≤
      ∑ n ∈ A60, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 := by
    have hP_sub : P60.filter (fun p => z < p) ⊆ A60 := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨hp.1.1, hp.1.2.2⟩
    have hwt : ∀ n ∈ P60.filter (fun p => z < p),
        (1 : ℝ) ≤ (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      have hp_prime : p.Prime := hp.1.2.1
      have hzp : z < p := hp.2
      have hterm : ∀ d ∈ D, (if d ∣ p then lam d else 0) = (if d = 1 then (1 : ℝ) else 0) := by
        intro d hd
        obtain ⟨hd1, hdz, _, _⟩ := hD_pos d hd
        by_cases hdp : d ∣ p
        · have hd1_eq : d = 1 := by
            rcases (Nat.dvd_prime hp_prime).mp hdp with rfl | rfl
            · rfl
            · omega
          rw [hd1_eq]; simp [hlam1]
        · have hdne : d ≠ 1 := fun h => hdp (h ▸ one_dvd p)
          simp [hdp, hdne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [h1D]
    calc ((P60.filter (fun p => z < p)).card : ℝ)
        = ∑ _n ∈ P60.filter (fun p => z < p), (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ P60.filter (fun p => z < p), (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 :=
          Finset.sum_le_sum hwt
      _ ≤ ∑ n ∈ A60, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => sq_nonneg _
  have hQ_expand : ∑ n ∈ A60, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 =
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) := by
    have hsq : ∀ n : ℕ, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 =
        ∑ d1 ∈ D, ∑ d2 ∈ D, (if Nat.lcm d1 d2 ∣ n then lam d1 * lam d2 else 0) := fun n => by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
      by_cases h1 : d1 ∣ n <;> by_cases h2 : d2 ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
    rw [Finset.sum_congr rfl (fun n _ => hsq n), Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hQ_bound : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
      ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) ≤
      (R.card : ℝ) * (X : ℝ) / 60 * (∑ d1 ∈ D, ∑ d2 ∈ D, (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) +
      (R.card : ℝ) * (D.card : ℝ) ^ 2 := by
    have hpair : ∀ d1 ∈ D, ∀ d2 ∈ D,
        lam d1 * lam d2 * ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) ≤
        (R.card : ℝ) * (X : ℝ) / 60 * ((lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) + (R.card : ℝ) := by
      intro d1 hd1 d2 hd2
      obtain ⟨h11, _, _, h130⟩ := hD_pos d1 hd1
      obtain ⟨h21, _, _, h230⟩ := hD_pos d2 hd2
      have hm1 : 1 ≤ Nat.lcm d1 d2 := Nat.one_le_iff_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
      have hm30 : Nat.Coprime (Nat.lcm d1 d2) 30 := (h130.mul_left h230).coprime_dvd_left (Nat.lcm_dvd_mul d1 d2)
      have herr := block_count_mod60_err R hR X (Nat.lcm d1 d2) hm1 hm30
      have hA_eq : A60.filter (fun n => Nat.lcm d1 d2 ∣ n) =
          (Finset.Icc 1 X).filter (fun n => n % 60 ∈ R ∧ Nat.lcm d1 d2 ∣ n) := by
        ext n; simp only [A60, Finset.mem_filter]; tauto
      rw [hA_eq]
      have hlam_p : |lam d1 * lam d2| ≤ 1 := by
        rw [abs_mul]; nlinarith [hlam_abs d1 hd1, hlam_abs d2 hd2, abs_nonneg (lam d1), abs_nonneg (lam d2)]
      let err := (((Finset.Icc 1 X).filter (fun n => n % 60 ∈ R ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
        (R.card : ℝ) * (X : ℝ) / (60 * (Nat.lcm d1 d2 : ℝ))
      have herr_mul : lam d1 * lam d2 * err ≤ (R.card : ℝ) := by
        have h1 : lam d1 * lam d2 * err ≤ |lam d1 * lam d2| * |err| := by
          rw [← abs_mul]; exact le_abs_self _
        have h2 : |lam d1 * lam d2| * |err| ≤ 1 * (R.card : ℝ) :=
          mul_le_mul hlam_p herr (abs_nonneg _) (by positivity)
        linarith
      have hsub_eq : lam d1 * lam d2 * (((Finset.Icc 1 X).filter (fun n =>
          n % 60 ∈ R ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
          (R.card : ℝ) * (X : ℝ) / 60 * ((lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) = lam d1 * lam d2 * err := by
        dsimp only [err]; ring
      linarith [hsub_eq, herr_mul]
    calc ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ)
        ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, ((R.card : ℝ) * (X : ℝ) / 60 * ((lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) + (R.card : ℝ)) :=
          Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hpair d1 hd1 d2 hd2
      _ = (R.card : ℝ) * (X : ℝ) / 60 * (∑ d1 ∈ D, ∑ d2 ∈ D, (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) +
            (R.card : ℝ) * (D.card : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hQ_eval : ∑ d1 ∈ D, ∑ d2 ∈ D, (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ) = 1 / L := by
    have hsplit_lcm : ∀ d1 ∈ D, ∀ d2 ∈ D,
        (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ) =
        ∑ l ∈ D, (if l ∣ d1 ∧ l ∣ d2 then
          (l.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0) := by
      intro d1 hd1 d2 hd2
      obtain ⟨h11, h1z, h1Sqf, h130⟩ := hD_pos d1 hd1
      obtain ⟨h21, _, _, _⟩ := hD_pos d2 hd2
      have hgcd_ne0 : Nat.gcd d1 d2 ≠ 0 := Nat.gcd_ne_zero_left (by omega)
      have hgcd_lcm : (Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d1 d2
      have hd1_ne0 : (d1 : ℝ) ≠ 0 := by positivity
      have hd2_ne0 : (d2 : ℝ) ≠ 0 := by positivity
      have hlcm_ne0 : (Nat.lcm d1 d2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
      have h1 : (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ) =
          (Nat.gcd d1 d2 : ℝ) * ((lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ))) := by
        field_simp [hlcm_ne0, hd1_ne0, hd2_ne0]
        linear_combination (lam d1 * lam d2) * hgcd_lcm.symm
      rw [h1]
      have hdiv_eq : (Nat.gcd d1 d2).divisors = D.filter (fun l => l ∣ d1 ∧ l ∣ d2) := by
        ext l
        rw [Nat.mem_divisors, Nat.dvd_gcd_iff, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hl_d1, hl_d2⟩, _⟩
          have hl1 : 1 ≤ l := by
            by_contra h0; have : l = 0 := by omega
            rw [this, zero_dvd_iff] at hl_d1; omega
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, (Nat.le_of_dvd h11 hl_d1).trans h1z⟩,
            h1Sqf.squarefree_of_dvd hl_d1, h130.coprime_dvd_left hl_d1⟩, hl_d1, hl_d2⟩
        · rintro ⟨_, hl_d1, hl_d2⟩
          exact ⟨⟨hl_d1, hl_d2⟩, hgcd_ne0⟩
      have htot : (Nat.gcd d1 d2 : ℝ) = ∑ l ∈ D.filter (fun l => l ∣ d1 ∧ l ∣ d2), (l.totient : ℝ) := by
        rw [← hdiv_eq]; exact_mod_cast (Nat.sum_totient (Nat.gcd d1 d2)).symm
      rw [htot, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => hsplit_lcm d1 hd1 d2 hd2]
    have hswap1 : (∑ d1 ∈ D, ∑ d2 ∈ D, ∑ l ∈ D, (if l ∣ d1 ∧ l ∣ d2 then
        (l.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0)) =
        ∑ l ∈ D, (l.totient : ℝ) * (∑ d1 ∈ D.filter (fun d => l ∣ d), lam d1 / (d1 : ℝ)) *
          (∑ d2 ∈ D.filter (fun d => l ∣ d), lam d2 / (d2 : ℝ)) := by
      have h1 : ∀ d1 ∈ D, (∑ d2 ∈ D, ∑ l ∈ D, (if l ∣ d1 ∧ l ∣ d2 then
          (l.totient : ℝ) * (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) else 0)) =
          ∑ l ∈ D, (if l ∣ d1 then (l.totient : ℝ) * (lam d1 / (d1 : ℝ)) *
            ∑ d2 ∈ D.filter (fun d => l ∣ d), lam d2 / (d2 : ℝ) else 0) := by
        intro d1 _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hld1 : l ∣ d1
        · simp only [hld1, true_and, ↓reduceIte, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d2 _ => ?_
          split_ifs <;> ring
        · simp only [hld1, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap1]
    have hterm_l : ∀ l ∈ D,
        (l.totient : ℝ) * (∑ d1 ∈ D.filter (fun d => l ∣ d), lam d1 / (d1 : ℝ)) *
          (∑ d2 ∈ D.filter (fun d => l ∣ d), lam d2 / (d2 : ℝ)) =
        (1 / L ^ 2) * (1 / (l.totient : ℝ)) := fun l hl => by
      obtain ⟨hl1, _, _, _⟩ := hD_pos l hl
      have hlt_pos : (0 : ℝ) < (l.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hl1)
      rw [hdiag l hl]
      have hmu2 : mu l * mu l = 1 := by simp [mu, ← pow_add, ← two_mul]
      calc (l.totient : ℝ) * (mu l / (L * (l.totient : ℝ))) * (mu l / (L * (l.totient : ℝ)))
          = (mu l * mu l) * ((l.totient : ℝ) / ((L * (l.totient : ℝ)) * (L * (l.totient : ℝ)))) := by ring
        _ = 1 * ((l.totient : ℝ) / ((L * (l.totient : ℝ)) * (L * (l.totient : ℝ)))) := by rw [hmu2]
        _ = (1 / L ^ 2) * (1 / (l.totient : ℝ)) := by field_simp [hL_pos.ne', hlt_pos.ne']
    rw [Finset.sum_congr rfl hterm_l, ← Finset.mul_sum]
    change (1 / L ^ 2) * L = 1 / L
    field_simp [hL_pos.ne']
  have hP_cardR : (P60.card : ℝ) ≤ (z : ℝ) + ((P60.filter (fun p => z < p)).card : ℝ) := by
    exact_mod_cast hP_split
  have hR_bound : ((P60.filter (fun p => z < p)).card : ℝ) ≤
      (R.card : ℝ) * (X : ℝ) / 60 * (1 / L) + (R.card : ℝ) * (D.card : ℝ) ^ 2 := by
    calc ((P60.filter (fun p => z < p)).card : ℝ)
        ≤ ∑ n ∈ A60, (∑ d ∈ D, (if d ∣ n then lam d else 0)) ^ 2 := hP_le_R
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
            ((A60.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) := hQ_expand
      _ ≤ (R.card : ℝ) * (X : ℝ) / 60 * (∑ d1 ∈ D, ∑ d2 ∈ D, (lam d1 * lam d2) / (Nat.lcm d1 d2 : ℝ)) +
            (R.card : ℝ) * (D.card : ℝ) ^ 2 := hQ_bound
      _ = (R.card : ℝ) * (X : ℝ) / 60 * (1 / L) + (R.card : ℝ) * (D.card : ℝ) ^ 2 := by rw [hQ_eval]
  calc (P60.card : ℝ) ≤ (z : ℝ) + ((P60.filter (fun p => z < p)).card : ℝ) := hP_cardR
    _ ≤ (z : ℝ) + ((R.card : ℝ) * (X : ℝ) / 60 * (1 / L) + (R.card : ℝ) * (D.card : ℝ) ^ 2) := by
        linarith [hR_bound]
    _ = (z : ℝ) + (R.card : ℝ) * (X : ℝ) / (60 * L) + (R.card : ℝ) * (D.card : ℝ) ^ 2 := by ring

private lemma d_eq_fast {z : ℕ} (hz : z ≤ 300) :
    (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 30) =
    (Finset.Icc 1 z).filter (fun d => Nat.Coprime d 30 ∧ d % 49 ≠ 0 ∧ d % 121 ≠ 0 ∧
      d % 169 ≠ 0 ∧ d % 289 ≠ 0) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, hdSqf, hd30⟩
    refine ⟨h1, hd30, ?_, ?_, ?_, ?_⟩
    · intro h49; exact (by decide : ¬ IsUnit 7) (hdSqf 7 (by omega))
    · intro h121; exact (by decide : ¬ IsUnit 11) (hdSqf 11 (by omega))
    · intro h169; exact (by decide : ¬ IsUnit 13) (hdSqf 13 (by omega))
    · intro h289; exact (by decide : ¬ IsUnit 17) (hdSqf 17 (by omega))
  · rintro ⟨h1, hd30, h49, h121, h169, h289⟩
    refine ⟨h1, ?_, hd30⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp ⟨k, hpk⟩
    have hp17 : p ≤ 17 := by
      by_contra hp18
      have : 18 ≤ p := by omega
      have h18 : 324 ≤ p * p := by nlinarith
      have hpos_k : 1 ≤ k := by
        by_contra hk; have : k = 0 := by omega
        rw [this, mul_zero] at hpk; omega
      have : 324 ≤ d := by nlinarith
      omega
    have hndvd : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro hpeq <;> subst hpeq
      · have : 2 ∣ Nat.gcd d 30 := Nat.dvd_gcd ⟨2 * k, by linarith⟩ (by decide)
        rw [hd30] at this; exact absurd this (by decide)
      · have : 3 ∣ Nat.gcd d 30 := Nat.dvd_gcd ⟨3 * k, by linarith⟩ (by decide)
        rw [hd30] at this; exact absurd this (by decide)
      · have : 5 ∣ Nat.gcd d 30 := Nat.dvd_gcd ⟨5 * k, by linarith⟩ (by decide)
        rw [hd30] at this; exact absurd this (by decide)
    have hcases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
      have hpr := hp
      have hplt : p < 18 := by omega
      interval_cases p <;> first | exact absurd hpr (by decide) | omega
    rcases hcases with rfl | rfl | rfl | rfl <;> omega

private lemma sum_inv_totient_ge_of_nat (D : Finset ℕ) (S : ℕ)
    (hS : S ≤ ∑ d ∈ D, 1000000 / d.totient) :
    (S : ℝ) / 1000000 ≤ ∑ d ∈ D, (1 / (d.totient : ℝ)) := by
  have h1 : (S : ℝ) ≤ ∑ d ∈ D, (1000000 / d.totient : ℕ) := by exact_mod_cast hS
  have h2 : ∀ d ∈ D, ((1000000 / d.totient : ℕ) : ℝ) ≤ 1000000 * (1 / (d.totient : ℝ)) := fun d _ => by
    by_cases hdt : d.totient = 0
    · simp [hdt]
    · have hpos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdt)
      rw [mul_one_div, le_div_iff₀ hpos]
      exact_mod_cast Nat.div_mul_le_self 1000000 d.totient
  have h3 : (S : ℝ) ≤ 1000000 * ∑ d ∈ D, (1 / (d.totient : ℝ)) := by
    rw [Finset.mul_sum]
    push_cast at h1
    exact h1.trans (Finset.sum_le_sum h2)
  linarith

private lemma d29_bound :
    ((Finset.Icc 1 29).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card = 8 ∧
    (1549222 : ℝ) / 1000000 ≤
      ∑ d ∈ (Finset.Icc 1 29).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
        (1 / (d.totient : ℝ)) := by
  rw [d_eq_fast (by decide)]
  let D := (Finset.Icc 1 29).filter (fun d => Nat.Coprime d 30 ∧ d % 49 ≠ 0 ∧ d % 121 ≠ 0 ∧
    d % 169 ≠ 0 ∧ d % 289 ≠ 0)
  have hdec : D.card = 8 ∧ ∑ d ∈ D, 1000000 / d.totient = 1549222 := by decide +kernel
  exact ⟨hdec.1, sum_inv_totient_ge_of_nat D 1549222 (le_of_eq hdec.2.symm)⟩

private lemma d100_bound :
    ((Finset.Icc 1 100).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card = 25 ∧
    (1854689 : ℝ) / 1000000 ≤
      ∑ d ∈ (Finset.Icc 1 100).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
        (1 / (d.totient : ℝ)) := by
  rw [d_eq_fast (by decide)]
  let D := (Finset.Icc 1 100).filter (fun d => Nat.Coprime d 30 ∧ d % 49 ≠ 0 ∧ d % 121 ≠ 0 ∧
    d % 169 ≠ 0 ∧ d % 289 ≠ 0)
  have hdec : D.card = 25 ∧ ∑ d ∈ D, 1000000 / d.totient = 1854689 := by decide +kernel
  exact ⟨hdec.1, sum_inv_totient_ge_of_nat D 1854689 (le_of_eq hdec.2.symm)⟩

private lemma d300_bound :
    ((Finset.Icc 1 300).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card = 76 ∧
    (2151904 : ℝ) / 1000000 ≤
      ∑ d ∈ (Finset.Icc 1 300).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
        (1 / (d.totient : ℝ)) := by
  rw [d_eq_fast (by decide)]
  let D := (Finset.Icc 1 300).filter (fun d => Nat.Coprime d 30 ∧ d % 49 ≠ 0 ∧ d % 121 ≠ 0 ∧
    d % 169 ≠ 0 ∧ d % 289 ≠ 0)
  have hdec : D.card = 76 ∧ ∑ d ∈ D, 1000000 / d.totient = 2151904 := by decide +kernel
  exact ⟨hdec.1, sum_inv_totient_ge_of_nat D 2151904 (le_of_eq hdec.2.symm)⟩

private lemma log_lt_of_pow_lt {a : ℝ} {p q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (h : a ^ q < (2.718 : ℝ) ^ p) :
    Real.log a < (p : ℝ) / (q : ℝ) := by
  have he : (2.718 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hexp : Real.exp 1 ^ p = Real.exp (p : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hlt : a ^ q < Real.exp (p : ℝ) := by
    by_cases hp : p = 0
    · subst hp; simp at h ⊢; exact h
    · exact h.trans ((pow_lt_pow_left₀ he (by norm_num) hp).trans_eq hexp)
  have hlog := Real.log_lt_log (pow_pos ha q) hlt
  rw [Real.log_pow, Real.log_exp] at hlog
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hq)).mpr (by linarith)

private lemma prime_le_100_cases {q : ℕ} (hq : q.Prime) (hq100 : q ≤ 100) :
    q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  have hlt : q < 101 := by omega
  interval_cases q <;> first | exact absurd hq (by decide) | decide

private lemma prime_le_97_gt6_cases {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h97 : p ≤ 97) :
    p ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  have hlt : p < 98 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | decide

private lemma prime_gt_5_mod60_mem_R16 {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    p % 60 ∈ ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ) := by
  have hcop60 : Nat.Coprime p 60 := by
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    have : p ≤ 60 := Nat.le_of_dvd (by decide) hd
    have hdiv60 : 60 % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have hlt61 : p < 61 := by omega
    interval_cases p <;> first | exact absurd hp (by decide) | omega
  have hmod_cop : Nat.Coprime (p % 60) 60 := by
    change Nat.gcd (p % 60) 60 = 1
    rw [← Nat.gcd_rec 60 p, Nat.gcd_comm]
    exact hcop60
  have hfilter : (Finset.range 60).filter (fun r => Nat.Coprime r 60) =
      ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ) := by decide
  rw [← hfilter, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.mod_lt p (by decide), hmod_cop⟩

private lemma data_10k_all :
    1226 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
      p % 60 ∈ ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ))).card ∧
    (307 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
        p % 60 ∈ ({11, 23, 47, 59} : Finset ℕ))).card ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ ({11, 23, 47, 59} : Finset ℕ)) →
        ∑ p ∈ S, (1 / (p : ℝ)) ≤ (368796 : ℝ) / 1000000) ∧
    (229 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
        p % 60 ∈ ({23, 47, 59} : Finset ℕ))).card ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ ({23, 47, 59} : Finset ℕ)) →
        ∑ p ∈ S, (1 / (p : ℝ)) ≤ (218945 : ℝ) / 1000000) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 100 < p ∧ p ≤ 10000) →
      ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ≤ (682664 : ℝ) / 1000000) := by
  let p7 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
  let noDiv (n : ℕ) : Bool := p7.foldr (fun q r => q * q > n || (n % q != 0 && r)) true
  let isP7 (n : ℕ) : Bool := 7 ≤ n && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && noDiv n
  let r3f (n : ℕ) : Bool := let m := n % 60; m == 23 || m == 47 || m == 59
  let r4f (n : ℕ) : Bool := n % 60 == 11 || r3f n
  let step1 (n : ℕ) (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
    if isP7 n then
      let m := n % 60
      let r3 := m == 23 || m == 47 || m == 59
      let r4 := m == 11 || r3
      let w := (1000000 + n - 1) / n
      (acc.1 + 1,
       acc.2.1 + (if r4 then 1 else 0),
       acc.2.2.1 + (if r4 then w else 0),
       acc.2.2.2.1 + (if r3 then 1 else 0),
       acc.2.2.2.2.1 + (if r3 then w else 0),
       acc.2.2.2.2.2 + (if 101 ≤ n then (1000000 + n - 2) / (n - 1) else 0))
    else acc
  have hdec : (List.range 100).foldl
      (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc)
      (0, 0, 0, 0, 0, 0) = (1226, 307, 368796, 229, 218945, 682664) := by decide +kernel
  let f1 (n : ℕ) : ℕ := if isP7 n then 1 else 0
  let f2 (n : ℕ) : ℕ := if isP7 n && r4f n then 1 else 0
  let f3 (n : ℕ) : ℕ := if isP7 n && r4f n then (1000000 + n - 1) / n else 0
  let f4 (n : ℕ) : ℕ := if isP7 n && r3f n then 1 else 0
  let f5 (n : ℕ) : ℕ := if isP7 n && r3f n then (1000000 + n - 1) / n else 0
  let f6 (n : ℕ) : ℕ := if isP7 n && decide (101 ≤ n) then (1000000 + n - 2) / (n - 1) else 0
  have hproj_in : ∀ (L : List ℕ) (init : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
      (L.foldl (fun acc x => step1 x acc) init).1 = L.foldl (fun a x => a + f1 x) init.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.1 = L.foldl (fun a x => a + f2 x) init.2.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.2.1 = L.foldl (fun a x => a + f3 x) init.2.2.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.2.2.1 = L.foldl (fun a x => a + f4 x) init.2.2.2.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.2.2.2.1 = L.foldl (fun a x => a + f5 x) init.2.2.2.2.1 ∧
      (L.foldl (fun acc x => step1 x acc) init).2.2.2.2.2 = L.foldl (fun a x => a + f6 x) init.2.2.2.2.2 := by
    intro L
    induction L with
    | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      have hxs := ih (step1 x init)
      have hst : (step1 x init).1 = init.1 + f1 x ∧
          (step1 x init).2.1 = init.2.1 + f2 x ∧
          (step1 x init).2.2.1 = init.2.2.1 + f3 x ∧
          (step1 x init).2.2.2.1 = init.2.2.2.1 + f4 x ∧
          (step1 x init).2.2.2.2.1 = init.2.2.2.2.1 + f5 x ∧
          (step1 x init).2.2.2.2.2 = init.2.2.2.2.2 + f6 x := by
        dsimp only [step1, f1, f2, f3, f4, f5, f6, r4f, r3f]
        by_cases hP : isP7 x = true
        · by_cases h11 : (x % 60 == 11) = true <;>
            by_cases hr3 : (x % 60 == 23 || x % 60 == 47 || x % 60 == 59) = true <;>
            by_cases h101 : 101 ≤ x <;> simp [hP, h11, hr3, h101]
        · simp [hP]
      rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2] at hxs
      exact hxs
  have hproj_out : ∀ (B : List ℕ) (init : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f1 (100 * b + i + 1)) a) init.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f2 (100 * b + i + 1)) a) init.2.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.2.1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f3 (100 * b + i + 1)) a) init.2.2.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.2.2.1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f4 (100 * b + i + 1)) a) init.2.2.2.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.2.2.2.1 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f5 (100 * b + i + 1)) a) init.2.2.2.2.1 ∧
      (B.foldl (fun acc b => (List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) acc) init).2.2.2.2.2 =
        B.foldl (fun a b => (List.range 100).foldl (fun a2 i => a2 + f6 (100 * b + i + 1)) a) init.2.2.2.2.2 := by
    intro B
    induction B with
    | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons b bs ih =>
      intro init
      simp only [List.foldl_cons]
      have hbs := ih ((List.range 100).foldl (fun acc2 i => step1 (100 * b + i + 1) acc2) init)
      have hmap : ∀ (g : ℕ → ℕ) (L : List ℕ) (a0 : ℕ),
          (L.map (fun i => 100 * b + i + 1)).foldl (fun a x => a + g x) a0 =
          L.foldl (fun a i => a + g (100 * b + i + 1)) a0 := by
        intro g L
        induction L with
        | nil => intro _; rfl
        | cons z zs ihL => intro a0; simp [ihL]
      have hin := hproj_in ((List.range 100).map (fun i => 100 * b + i + 1)) init
      have hfold_lmap : ∀ (acc0 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
          ((List.range 100).map (fun i => 100 * b + i + 1)).foldl (fun acc x => step1 x acc) acc0 =
          (List.range 100).foldl (fun acc i => step1 (100 * b + i + 1) acc) acc0 := by
        have hgen : ∀ (L : List ℕ) (acc0 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
            (L.map (fun i => 100 * b + i + 1)).foldl (fun acc x => step1 x acc) acc0 =
            L.foldl (fun acc i => step1 (100 * b + i + 1) acc) acc0 := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons z zs ihz => intro a0; simp [ihz]
        exact hgen (List.range 100)
      rw [hfold_lmap] at hin
      rw [hmap f1, hmap f2, hmap f3, hmap f4, hmap f5, hmap f6] at hin
      rw [hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2] at hbs
      exact hbs
  have hfold_inner : ∀ (h : ℕ → ℕ) (a k init : ℕ),
      (List.range k).foldl (fun acc i => acc + h (a + i)) init = init + ∑ n ∈ Finset.Ico a (a + k), h n := by
    intro h a k
    induction k with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, ih]
      have hsplit : Finset.Ico a (a + (k + 1)) = insert (a + k) (Finset.Ico a (a + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp; ring
  have hfold_outer : ∀ (h : ℕ → ℕ) (m init : ℕ),
      (List.range m).foldl (fun acc b => (List.range 100).foldl (fun acc2 i => acc2 + h (100 * b + i + 1)) acc) init =
        init + ∑ n ∈ Finset.Ico 1 (100 * m + 1), h n := by
    intro h m
    induction m with
    | zero => intro init; simp
    | succ m ih =>
      intro init
      rw [List.range_succ (n := m), List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      have hin := hfold_inner h (100 * m + 1) 100 (init + ∑ n ∈ Finset.Ico 1 (100 * m + 1), h n)
      have hrew : (List.range 100).foldl (fun acc2 i => acc2 + h (100 * m + i + 1))
          (init + ∑ n ∈ Finset.Ico 1 (100 * m + 1), h n) =
          (List.range 100).foldl (fun acc2 i => acc2 + h (100 * m + 1 + i))
          (init + ∑ n ∈ Finset.Ico 1 (100 * m + 1), h n) := by
        congr 1; ext acc2 i; ring_nf
      rw [hrew, hin]
      have hsplit : Finset.Ico 1 (100 * (m + 1) + 1) =
          Finset.Ico 1 (100 * m + 1) ∪ Finset.Ico (100 * m + 1) (100 * m + 1 + 100) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 1 (100 * m + 1)) (Finset.Ico (100 * m + 1) (100 * m + 1 + 100)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      ring
  have hp_proj := hproj_out (List.range 100) (0, 0, 0, 0, 0, 0)
  rw [hdec] at hp_proj
  have hIco_eq : Finset.Ico 1 (100 * 100 + 1) = Finset.Icc 1 10000 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum_f1 : ∑ n ∈ Finset.Icc 1 10000, f1 n = 1226 := by
    have := (hfold_outer f1 100 0).symm.trans hp_proj.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f2 : ∑ n ∈ Finset.Icc 1 10000, f2 n = 307 := by
    have := (hfold_outer f2 100 0).symm.trans hp_proj.2.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f3 : ∑ n ∈ Finset.Icc 1 10000, f3 n = 368796 := by
    have := (hfold_outer f3 100 0).symm.trans hp_proj.2.2.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f4 : ∑ n ∈ Finset.Icc 1 10000, f4 n = 229 := by
    have := (hfold_outer f4 100 0).symm.trans hp_proj.2.2.2.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f5 : ∑ n ∈ Finset.Icc 1 10000, f5 n = 218945 := by
    have := (hfold_outer f5 100 0).symm.trans hp_proj.2.2.2.2.1.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hsum_f6 : ∑ n ∈ Finset.Icc 1 10000, f6 n = 682664 := by
    have := (hfold_outer f6 100 0).symm.trans hp_proj.2.2.2.2.2.symm
    rw [hIco_eq, zero_add] at this; exact this
  have hnoDiv_iff : ∀ n : ℕ, noDiv n = true ↔ ∀ q ∈ p7, q * q > n ∨ n % q ≠ 0 := by
    intro n
    dsimp only [noDiv]
    have hgen : ∀ L : List ℕ, L.Pairwise (· ≤ ·) →
        (L.foldr (fun q r => decide (q * q > n) || (n % q != 0 && r)) true = true ↔
          ∀ q ∈ L, q * q > n ∨ n % q ≠ 0) := by
      intro L hL
      induction L with
      | nil => simp
      | cons q qs ih =>
        rw [List.pairwise_cons] at hL
        simp only [List.foldr_cons, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
          ne_eq, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp, ih hL.2]
        constructor
        · rintro (hgt | ⟨hne, hrest⟩)
          · refine ⟨Or.inl hgt, fun r hr => Or.inl ?_⟩
            have hqr : q ≤ r := hL.1 r hr
            have : q * q ≤ r * r := Nat.mul_le_mul hqr hqr
            omega
          · exact ⟨Or.inr hne, hrest⟩
        · rintro ⟨hgt | hne, hrest⟩
          · exact Or.inl hgt
          · exact Or.inr ⟨hne, hrest⟩
    exact hgen p7 (by decide)
  have hisP7_iff : ∀ p ∈ Finset.Icc 1 10000, isP7 p = true ↔ (p.Prime ∧ 7 ≤ p) := by
    intro p hpIcc
    rw [Finset.mem_Icc] at hpIcc
    have hp10k : p ≤ 10000 := hpIcc.2
    dsimp only [isP7]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, hnoDiv_iff]
    constructor
    · rintro ⟨⟨⟨⟨hp7, hp2⟩, hp3⟩, hp5⟩, hnd⟩
      refine ⟨?_, hp7⟩
      by_contra hnp
      let q := p.minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by omega)
      have hq_sq : q * q ≤ p := by
        have := Nat.minFac_sq_le_self (by omega) hnp
        simpa [sq] using this
      have hq_le : q ≤ 100 := by
        by_contra h101
        have : 101 ≤ q := by omega
        have : 10201 ≤ q * q := by nlinarith
        omega
      have hqm : p % q = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
      by_cases hq2 : q = 2
      · exact hp2 (hq2 ▸ hqm)
      · by_cases hq3 : q = 3
        · exact hp3 (hq3 ▸ hqm)
        · by_cases hq5 : q = 5
          · exact hp5 (hq5 ▸ hqm)
          · have hq7 : 7 ≤ q := by
              have := hq_pr.two_le
              by_contra hlt7
              have : q < 7 := by omega
              interval_cases q <;> first | exact absurd hq_pr (by decide) | omega
            have hq97 : q ≤ 97 := by
              by_contra h98
              have : 98 ≤ q := by omega
              interval_cases q <;> exact absurd hq_pr (by decide)
            have hq_fin := prime_le_97_gt6_cases hq_pr hq7 hq97
            have hq_list : q ∈ p7 := by
              simp only [p7, List.mem_cons, List.not_mem_nil, or_false]
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hq_fin
            rcases hnd q hq_list with hgt | hne
            · omega
            · exact hne hqm
    · rintro ⟨hp, hp7⟩
      have hnd2 : p % 2 ≠ 0 := fun h => by
        have : p = 2 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      have hnd3 : p % 3 ≠ 0 := fun h => by
        have : p = 3 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      have hnd5 : p % 5 ≠ 0 := fun h => by
        have : p = 5 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      refine ⟨⟨⟨⟨hp7, hnd2⟩, hnd3⟩, hnd5⟩, fun q hq => ?_⟩
      have hq7 : 7 ≤ q := by
        have hmem : q ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
          dsimp [p7] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hge : ∀ x ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ), 7 ≤ x := by decide
        exact hge q hmem
      by_cases hgt : q * q > p
      · left; exact hgt
      · right
        have hle : q * q ≤ p := by omega
        have hq_lt : q < p := by nlinarith
        intro hqm
        have hqp : q ∣ p := Nat.dvd_of_mod_eq_zero hqm
        rcases (Nat.dvd_prime hp).mp hqp with hq1 | rfl
        · omega
        · omega
  let R16 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59}
  let R4 : Finset ℕ := {11, 23, 47, 59}
  let R3 : Finset ℕ := {23, 47, 59}
  have hisP7_R16 : ∀ p ∈ Finset.Icc 1 10000, isP7 p = true ↔ (p.Prime ∧ p % 60 ∈ R16) := fun p hpIcc => by
    rw [hisP7_iff p hpIcc]
    constructor
    · rintro ⟨hp, hp7⟩; exact ⟨hp, prime_gt_5_mod60_mem_R16 hp (by omega)⟩
    · rintro ⟨hp, hmod⟩
      refine ⟨hp, ?_⟩
      by_contra hlt7
      have hp6 : p ≤ 6 := by omega
      interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hmod (by decide)
  have hr4_iff : ∀ n : ℕ, r4f n = true ↔ n % 60 ∈ R4 := fun n => by
    dsimp only [r4f, r3f, R4]
    simp only [Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hr3_iff : ∀ n : ℕ, r3f n = true ↔ n % 60 ∈ R3 := fun n => by
    dsimp only [r3f, R3]
    simp only [Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have h16_card : 1226 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧ p % 60 ∈ R16)).card := by
    rw [Finset.card_filter]
    have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R16 then 1 else 0) =
        ∑ p ∈ Finset.Icc 1 10000, f1 p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only [f1]
      by_cases hp1 : p.Prime ∧ p % 60 ∈ R16
      · rw [if_pos hp1, if_pos ((hisP7_R16 p hp).mpr hp1)]
      · rw [if_neg hp1, if_neg (fun h => hp1 ((hisP7_R16 p hp).mp h))]
    rw [hcongr, hsum_f1]
  have hr4_sub_r16 : R4 ⊆ R16 := by decide
  have hr3_sub_r16 : R3 ⊆ R16 := by decide
  let T4 := (Finset.Icc 1 10000).filter (fun p => p.Prime ∧ p % 60 ∈ R4)
  have hT4_card : 307 ≤ T4.card := by
    dsimp only [T4]
    rw [Finset.card_filter]
    have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R4 then 1 else 0) =
        ∑ p ∈ Finset.Icc 1 10000, f2 p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only [f2]
      by_cases h : p.Prime ∧ p % 60 ∈ R4
      · have h1 := (hisP7_R16 p hp).mpr ⟨h.1, hr4_sub_r16 h.2⟩
        have h2 := (hr4_iff p).mpr h.2
        simp [h, h1, h2]
      · have hn : ¬ (isP7 p = true ∧ r4f p = true) := fun ⟨h1, h2⟩ =>
          h ⟨((hisP7_R16 p hp).mp h1).1, (hr4_iff p).mp h2⟩
        simp only [Bool.and_eq_true]
        rw [if_neg h, if_neg hn]
    rw [hcongr, hsum_f2]
  have hT4_sum : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ R4) →
      ∑ p ∈ S, (1 / (p : ℝ)) ≤ (368796 : ℝ) / 1000000 := by
    intro S hS
    have hsub : S ⊆ T4 := fun p hpS => by
      obtain ⟨hp, hp10k, hmod⟩ := hS p hpS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp10k⟩, hp, hmod⟩
    have hsum_le : ∑ p ∈ S, (1 / (p : ℝ)) ≤ ∑ p ∈ T4, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hterm : ∀ p ∈ T4, (1 / (p : ℝ)) ≤ (((1000000 + p - 1) / p : ℕ) : ℝ) / 1000000 := fun p hp => by
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have hnat : 1000000 ≤ p * ((1000000 + p - 1) / p) := by
        have hlt := Nat.lt_mul_div_succ (1000000 + p - 1) hp_pos
        have heq : p * ((1000000 + p - 1) / p + 1) = p * ((1000000 + p - 1) / p) + p := by ring
        rw [heq] at hlt
        omega
      have hreal : (1000000 : ℝ) ≤ (p : ℝ) * (((1000000 + p - 1) / p : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [div_le_div_iff₀ hpR (by norm_num)]
      linarith
    have hT4_nat : ∑ p ∈ T4, (1000000 + p - 1) / p = 368796 := by
      dsimp only [T4]
      rw [Finset.sum_filter]
      have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R4 then (1000000 + p - 1) / p else 0) =
          ∑ p ∈ Finset.Icc 1 10000, f3 p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp only [f3]
        by_cases h : p.Prime ∧ p % 60 ∈ R4
        · have h1 := (hisP7_R16 p hp).mpr ⟨h.1, hr4_sub_r16 h.2⟩
          have h2 := (hr4_iff p).mpr h.2
          simp [h, h1, h2]
        · have hn : ¬ (isP7 p = true ∧ r4f p = true) := fun ⟨h1, h2⟩ =>
            h ⟨((hisP7_R16 p hp).mp h1).1, (hr4_iff p).mp h2⟩
          simp only [Bool.and_eq_true]
          rw [if_neg h, if_neg hn]
      rw [hcongr, hsum_f3]
    calc ∑ p ∈ S, (1 / (p : ℝ))
        ≤ ∑ p ∈ T4, (1 / (p : ℝ)) := hsum_le
      _ ≤ ∑ p ∈ T4, (((1000000 + p - 1) / p : ℕ) : ℝ) / 1000000 := Finset.sum_le_sum hterm
      _ = (∑ p ∈ T4, (((1000000 + p - 1) / p : ℕ) : ℝ)) / 1000000 := (Finset.sum_div _ _ _).symm
      _ = (368796 : ℝ) / 1000000 := by
          have : (∑ p ∈ T4, (((1000000 + p - 1) / p : ℕ) : ℝ)) = (368796 : ℝ) := by exact_mod_cast hT4_nat
          rw [this]
  let T3 := (Finset.Icc 1 10000).filter (fun p => p.Prime ∧ p % 60 ∈ R3)
  have hT3_card : 229 ≤ T3.card := by
    dsimp only [T3]
    rw [Finset.card_filter]
    have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R3 then 1 else 0) =
        ∑ p ∈ Finset.Icc 1 10000, f4 p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only [f4]
      by_cases h : p.Prime ∧ p % 60 ∈ R3
      · have h1 := (hisP7_R16 p hp).mpr ⟨h.1, hr3_sub_r16 h.2⟩
        have h2 := (hr3_iff p).mpr h.2
        simp [h, h1, h2]
      · have hn : ¬ (isP7 p = true ∧ r3f p = true) := fun ⟨h1, h2⟩ =>
          h ⟨((hisP7_R16 p hp).mp h1).1, (hr3_iff p).mp h2⟩
        simp only [Bool.and_eq_true]
        rw [if_neg h, if_neg hn]
    rw [hcongr, hsum_f4]
  have hT3_sum : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 10000 ∧ p % 60 ∈ R3) →
      ∑ p ∈ S, (1 / (p : ℝ)) ≤ (218945 : ℝ) / 1000000 := by
    intro S hS
    have hsub : S ⊆ T3 := fun p hpS => by
      obtain ⟨hp, hp10k, hmod⟩ := hS p hpS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp10k⟩, hp, hmod⟩
    have hsum_le : ∑ p ∈ S, (1 / (p : ℝ)) ≤ ∑ p ∈ T3, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hterm : ∀ p ∈ T3, (1 / (p : ℝ)) ≤ (((1000000 + p - 1) / p : ℕ) : ℝ) / 1000000 := fun p hp => by
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have hnat : 1000000 ≤ p * ((1000000 + p - 1) / p) := by
        have hlt := Nat.lt_mul_div_succ (1000000 + p - 1) hp_pos
        have heq : p * ((1000000 + p - 1) / p + 1) = p * ((1000000 + p - 1) / p) + p := by ring
        rw [heq] at hlt
        omega
      have hreal : (1000000 : ℝ) ≤ (p : ℝ) * (((1000000 + p - 1) / p : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [div_le_div_iff₀ hpR (by norm_num)]
      linarith
    have hT3_nat : ∑ p ∈ T3, (1000000 + p - 1) / p = 218945 := by
      dsimp only [T3]
      rw [Finset.sum_filter]
      have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ p % 60 ∈ R3 then (1000000 + p - 1) / p else 0) =
          ∑ p ∈ Finset.Icc 1 10000, f5 p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp only [f5]
        by_cases h : p.Prime ∧ p % 60 ∈ R3
        · have h1 := (hisP7_R16 p hp).mpr ⟨h.1, hr3_sub_r16 h.2⟩
          have h2 := (hr3_iff p).mpr h.2
          simp [h, h1, h2]
        · have hn : ¬ (isP7 p = true ∧ r3f p = true) := fun ⟨h1, h2⟩ =>
            h ⟨((hisP7_R16 p hp).mp h1).1, (hr3_iff p).mp h2⟩
          simp only [Bool.and_eq_true]
          rw [if_neg h, if_neg hn]
      rw [hcongr, hsum_f5]
    calc ∑ p ∈ S, (1 / (p : ℝ))
        ≤ ∑ p ∈ T3, (1 / (p : ℝ)) := hsum_le
      _ ≤ ∑ p ∈ T3, (((1000000 + p - 1) / p : ℕ) : ℝ) / 1000000 := Finset.sum_le_sum hterm
      _ = (∑ p ∈ T3, (((1000000 + p - 1) / p : ℕ) : ℝ)) / 1000000 := (Finset.sum_div _ _ _).symm
      _ = (218945 : ℝ) / 1000000 := by
          have : (∑ p ∈ T3, (((1000000 + p - 1) / p : ℕ) : ℝ)) = (218945 : ℝ) := by exact_mod_cast hT3_nat
          rw [this]
  let T101 := (Finset.Icc 1 10000).filter (fun p => p.Prime ∧ 101 ≤ p)
  have hT101_sum : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 100 < p ∧ p ≤ 10000) →
      ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ≤ (682664 : ℝ) / 1000000 := by
    intro S hS
    have hsub : S ⊆ T101 := fun p hpS => by
      obtain ⟨hp, hp100, hp10k⟩ := hS p hpS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp10k⟩, hp, by omega⟩
    have hsum_le : ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ≤ ∑ p ∈ T101, (1 / ((p : ℝ) - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
        have hp101 : 101 ≤ p := (Finset.mem_filter.mp hp).2.2
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
        positivity
    have hterm : ∀ p ∈ T101, (1 / ((p : ℝ) - 1)) ≤ (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ) / 1000000 := fun p hp => by
      have hp101 : 101 ≤ p := (Finset.mem_filter.mp hp).2.2
      have hm1_pos : 0 < p - 1 := by omega
      have hm1R : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
        linarith
      have hm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hnat : 1000000 ≤ (p - 1) * ((1000000 + p - 2) / (p - 1)) := by
        have hlt := Nat.lt_mul_div_succ (1000000 + p - 2) hm1_pos
        have heq : (p - 1) * ((1000000 + p - 2) / (p - 1) + 1) =
            (p - 1) * ((1000000 + p - 2) / (p - 1)) + (p - 1) := by ring
        rw [heq] at hlt
        omega
      have hreal : (1000000 : ℝ) ≤ ((p : ℝ) - 1) * (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ) := by
        have : (1000000 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [hm1_cast] at this
      rw [div_le_div_iff₀ hm1R (by norm_num)]
      linarith
    have hT101_nat : ∑ p ∈ T101, (1000000 + p - 2) / (p - 1) = 682664 := by
      dsimp only [T101]
      rw [Finset.sum_filter]
      have hcongr : ∑ p ∈ Finset.Icc 1 10000, (if p.Prime ∧ 101 ≤ p then (1000000 + p - 2) / (p - 1) else 0) =
          ∑ p ∈ Finset.Icc 1 10000, f6 p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp only [f6]
        by_cases h : p.Prime ∧ 101 ≤ p
        · have h1 := (hisP7_iff p hp).mpr ⟨h.1, by omega⟩
          simp [h, h1]
        · have hn : ¬ (isP7 p = true ∧ 101 ≤ p) := fun ⟨h1, h2⟩ =>
            h ⟨((hisP7_iff p hp).mp h1).1, h2⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [if_neg h, if_neg hn]
      rw [hcongr, hsum_f6]
    calc ∑ p ∈ S, (1 / ((p : ℝ) - 1))
        ≤ ∑ p ∈ T101, (1 / ((p : ℝ) - 1)) := hsum_le
      _ ≤ ∑ p ∈ T101, (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ) / 1000000 := Finset.sum_le_sum hterm
      _ = (∑ p ∈ T101, (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ)) / 1000000 := (Finset.sum_div _ _ _).symm
      _ = (682664 : ℝ) / 1000000 := by
          have : (∑ p ∈ T101, (((1000000 + p - 2) / (p - 1) : ℕ) : ℝ)) = (682664 : ℝ) := by exact_mod_cast hT101_nat
          rw [this]
  exact ⟨h16_card, ⟨hT4_card, hT4_sum⟩, ⟨hT3_card, hT3_sum⟩, hT101_sum⟩

private lemma p60_16_10000_data :
    1226 ≤ ((Finset.Icc 1 10000).filter (fun p => p.Prime ∧
      p % 60 ∈ ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59} : Finset ℕ))).card :=
  data_10k_all.1

private lemma primes_101_10000_inv_m1 :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 100 < p ∧ p ≤ 10000) →
      ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ≤ (682664 : ℝ) / 1000000 :=
  data_10k_all.2.2.2


/- ## Section 3b: Refined tail sum bounds for R4 (E = 1000), R3 (E = 10000), and R16 (L) -/

private lemma sum_Ioc_split {f : ℕ → ℝ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ j ∈ Finset.Ioc a c, f j = (∑ j ∈ Finset.Ioc a b, f j) + ∑ j ∈ Finset.Ioc b c, f j := by
  have hunion : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
    ext j; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) :=
    Finset.disjoint_left.mpr fun j h1 h2 => by
      rw [Finset.mem_Ioc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_Ioc_sub_shift_le (K a b : ℕ) (hKa : K < a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, (1 / ((j : ℝ) - (K : ℝ))) ≤
      Real.log (((b : ℝ) - (K : ℝ)) / ((a : ℝ) - (K : ℝ))) := by
  have haK_pos : (0 : ℝ) < (a : ℝ) - (K : ℝ) := by
    have : (K : ℝ) < (a : ℝ) := by exact_mod_cast hKa
    linarith
  have hstep : ∀ j : ℕ, a < j →
      1 / ((j : ℝ) - (K : ℝ)) ≤
        Real.log ((j : ℝ) - (K : ℝ)) - Real.log (((j - 1 : ℕ) : ℝ) - (K : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := by omega
    have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    have hjK_pos : (0 : ℝ) < (j : ℝ) - (K : ℝ) := by
      have : (a : ℝ) < (j : ℝ) := by exact_mod_cast hj
      linarith
    have hjmK_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) - (K : ℝ) := by
      rw [hjm1]
      have : (a : ℝ) ≤ (j : ℝ) - 1 := by exact_mod_cast (by omega : a ≤ j - 1)
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hjmK_pos hjK_pos)
    rw [Real.log_div hjmK_pos.ne' hjK_pos.ne', hjm1] at hlog
    have hid : (((j : ℝ) - 1 - (K : ℝ)) / ((j : ℝ) - (K : ℝ)) - 1) =
        -(1 / ((j : ℝ) - (K : ℝ))) := by
      field_simp [hjK_pos.ne']; ring
    rw [hjm1]; linarith
  have htele : ∑ j ∈ Finset.Ioc a b, (1 / ((j : ℝ) - (K : ℝ))) ≤
      Real.log ((b : ℝ) - (K : ℝ)) - Real.log ((a : ℝ) - (K : ℝ)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hsplit : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Ioc a b := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hs := hstep (b + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs
      push_cast at hs ⊢
      linarith
  have hbK_pos : (0 : ℝ) < (b : ℝ) - (K : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  rw [Real.log_div hbK_pos.ne' haK_pos.ne']
  exact htele

private lemma tail_fin_sel_bound (R : Finset ℕ) (hR : ∀ r ∈ R, r < 60)
    (q j D P_lim : ℕ) (L_val R_inv : ℝ) (hD : 1 ≤ D)
    (hL_pos : 0 < L_val) (hR_pos : 0 < R_inv)
    (hR_coef : (R.card : ℝ) / 60 = 1 / R_inv)
    (hD_card : ((Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).card = P_lim)
    (hD_L : L_val ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d 30),
      (1 / (d.totient : ℝ)))
    (hm_gt : D + R.card * P_lim ^ 2 < j)
    (hrank : j ≤ ((Finset.Icc 1 q).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card)
    (hq_pos : 0 < q) :
    1 / (q : ℝ) ≤ 1 / (R_inv * L_val * ((j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2))) := by
  let Dset := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)
  have hsel := selberg_pi60_le R hR q D hD
  have hj_le : (j : ℝ) ≤
      (D : ℝ) + (R.card : ℝ) * (q : ℝ) / (60 * ∑ d ∈ Dset, (1 / (d.totient : ℝ))) +
        (R.card : ℝ) * (Dset.card : ℝ) ^ 2 := by
    have hjR : (j : ℝ) ≤ (((Finset.Icc 1 q).filter (fun p => p.Prime ∧ p % 60 ∈ R)).card : ℝ) := by
      exact_mod_cast hrank
    exact hjR.trans hsel
  have hDset_card : (Dset.card : ℝ) = (P_lim : ℝ) := by exact_mod_cast hD_card
  have hdiv_le : (R.card : ℝ) * (q : ℝ) / (60 * ∑ d ∈ Dset, (1 / (d.totient : ℝ))) ≤
      (q : ℝ) / (R_inv * L_val) := by
    have hrew1 : (R.card : ℝ) * (q : ℝ) / (60 * ∑ d ∈ Dset, (1 / (d.totient : ℝ))) =
        (q : ℝ) * ((R.card : ℝ) / 60) / ∑ d ∈ Dset, (1 / (d.totient : ℝ)) := by ring
    have hrew2 : (q : ℝ) * (1 / R_inv) / ∑ d ∈ Dset, (1 / (d.totient : ℝ)) =
        (q : ℝ) / (R_inv * ∑ d ∈ Dset, (1 / (d.totient : ℝ))) := by ring
    rw [hrew1, hR_coef, hrew2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hD_L hR_pos.le)
  have hj_lt : (D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2 < (j : ℝ) := by
    exact_mod_cast hm_gt
  have hdiff_pos : 0 < (j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2) := by linarith
  have hdiff_le : (j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2) ≤ (q : ℝ) / (R_inv * L_val) := by
    rw [hDset_card] at hj_le
    linarith
  have hmul : R_inv * L_val * ((j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2)) ≤ (q : ℝ) := by
    have := mul_le_mul_of_nonneg_left hdiff_le (mul_pos hR_pos hL_pos).le
    rw [mul_div_cancel₀ _ (mul_pos hR_pos hL_pos).ne'] at this
    exact this
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hden_pos : 0 < R_inv * L_val * ((j : ℝ) - ((D : ℝ) + (R.card : ℝ) * (P_lim : ℝ) ^ 2)) :=
    mul_pos (mul_pos hR_pos hL_pos) hdiff_pos
  exact one_div_le_one_div_of_le hden_pos hmul

private lemma tail_Ioc_shift_bound (ub : ℕ → ℝ) (K a b p q : ℕ) (coef rhs_hi : ℝ)
    (hKa : K < a) (hab : a ≤ b) (hq : 0 < q) (hcoef : 0 ≤ coef)
    (hub : ∀ j ∈ Finset.Ioc a b, ub j = coef / ((j : ℝ) - (K : ℝ)))
    (hpow : (((b : ℝ) - (K : ℝ)) / ((a : ℝ) - (K : ℝ))) ^ q < (2.718 : ℝ) ^ p)
    (hrhs : coef * ((p : ℝ) / (q : ℝ)) ≤ rhs_hi) :
    ∑ j ∈ Finset.Ioc a b, ub j ≤ rhs_hi := by
  have hsum_eq : ∑ j ∈ Finset.Ioc a b, ub j = coef * ∑ j ∈ Finset.Ioc a b, (1 / ((j : ℝ) - (K : ℝ))) := by
    rw [Finset.sum_congr rfl hub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have haK_pos : (0 : ℝ) < (a : ℝ) - (K : ℝ) := by
    have : (K : ℝ) < (a : ℝ) := by exact_mod_cast hKa
    linarith
  have hbK_pos : (0 : ℝ) < (b : ℝ) - (K : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hlog : Real.log (((b : ℝ) - (K : ℝ)) / ((a : ℝ) - (K : ℝ))) < (p : ℝ) / (q : ℝ) :=
    log_lt_of_pow_lt (div_pos hbK_pos haK_pos) hq hpow
  have h1 := (sum_Ioc_sub_shift_le K a b hKa hab).trans hlog.le
  have h2 := mul_le_mul_of_nonneg_left h1 hcoef
  rw [← hsum_eq] at h2
  exact h2.trans hrhs

/- ## Section 4: Euler product and rank bounds on L -/

private lemma sum_divisors_factor_split {L p k : ℕ} (hp : p.Prime) (hL0 : L ≠ 0)
    (hk : k = padicValNat p L) (hnd : ¬ p ∣ L / p ^ k) (f : ℕ → ℝ)
    (hf_mul : ∀ a b : ℕ, f (a * b) = f a * f b) :
    ∑ d ∈ L.divisors, f d =
      (∑ a ∈ Finset.range (k + 1), f (p ^ a)) * ∑ b ∈ (L / p ^ k).divisors, f b := by
  have : Fact p.Prime := ⟨hp⟩
  have hpk : p ^ k ∣ L := hk ▸ pow_padicValNat_dvd
  set M := L / p ^ k
  have hM0 : M ≠ 0 := fun h => hL0 (by
    have := Nat.mul_div_cancel' hpk
    rw [show L / p ^ k = M from rfl, h, mul_zero] at this
    exact this.symm)
  have hL_eq : p ^ k * M = L := Nat.mul_div_cancel' hpk
  have padic_pow_mul : ∀ a b : ℕ, b ≠ 0 → ¬ p ∣ b → padicValNat p (p ^ a * b) = a := by
    intro a b hb0 hnb
    have hcop : ∀ c : ℕ, Nat.Coprime (p ^ c) b := fun c =>
      (hp.coprime_iff_not_dvd.mpr hnb).pow_left c
    have hle : padicValNat p (p ^ a * b) ≤ a := by
      have hdvd : p ^ padicValNat p (p ^ a * b) ∣ p ^ a * b := pow_padicValNat_dvd
      have hda : p ^ padicValNat p (p ^ a * b) ∣ p ^ a :=
        (hcop _).dvd_of_dvd_mul_right hdvd
      have hpow_le : p ^ padicValNat p (p ^ a * b) ≤ p ^ a := Nat.le_of_dvd (pow_pos hp.pos a) hda
      by_contra hlt
      have hgt : a < padicValNat p (p ^ a * b) := Nat.lt_of_not_le hlt
      have : p ^ a < p ^ padicValNat p (p ^ a * b) := Nat.pow_lt_pow_right hp.one_lt hgt
      omega
    have hge : a ≤ padicValNat p (p ^ a * b) :=
      (padicValNat_dvd_iff_le (mul_ne_zero (pow_ne_zero a hp.ne_zero) hb0)).mp (dvd_mul_right _ _)
    exact le_antisymm hle hge
  have hdiv_eq : L.divisors = (Finset.range (k + 1) ×ˢ M.divisors).image (fun x => p ^ x.1 * x.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hdL, _⟩
      have hd0 : d ≠ 0 := fun h => hL0 (zero_dvd_iff.mp (h ▸ hdL))
      let a := padicValNat p d
      have hpa : p ^ a ∣ d := pow_padicValNat_dvd
      let b := d / p ^ a
      have hb0 : b ≠ 0 := fun h => hd0 (by
        have := Nat.mul_div_cancel' hpa
        rw [show d / p ^ a = b from rfl, h, mul_zero] at this
        exact this.symm)
      have hnb : ¬ p ∣ b := fun hpb => by
        have hpa1 : p ^ (a + 1) ∣ d := by
          have := mul_dvd_mul_left (p ^ a) hpb
          rwa [Nat.mul_div_cancel' hpa, ← pow_succ] at this
        have : a + 1 ≤ a := (padicValNat_dvd_iff_le hd0).mp hpa1
        omega
      have ha_le : a ≤ k := by
        have hpaL : p ^ a ∣ p ^ k * M := hL_eq ▸ (hpa.trans hdL)
        have hpa_pk : p ^ a ∣ p ^ k := (hp.coprime_iff_not_dvd.mpr hnd).pow_left a |>.dvd_of_dvd_mul_right hpaL
        have hpow_le : p ^ a ≤ p ^ k := Nat.le_of_dvd (pow_pos hp.pos k) hpa_pk
        by_contra hlt
        have hgt : k < a := Nat.lt_of_not_le hlt
        have : p ^ k < p ^ a := Nat.pow_lt_pow_right hp.one_lt hgt
        omega
      have hbM : b ∣ M := by
        have hbm : b ∣ p ^ k * M := hL_eq ▸ ((Nat.div_dvd_of_dvd hpa).trans hdL)
        have hcop_b : Nat.Coprime b (p ^ k) := (hp.coprime_iff_not_dvd.mpr hnb).symm.pow_right k
        exact hcop_b.dvd_of_dvd_mul_left hbm
      refine ⟨(a, b), ⟨Nat.lt_succ_of_le ha_le, hbM, hM0⟩, Nat.mul_div_cancel' hpa⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hbM, _⟩, rfl⟩
      refine ⟨?_, hL0⟩
      rw [← hL_eq]
      exact mul_dvd_mul (pow_dvd_pow p (Nat.lt_succ_iff.mp ha)) hbM
  have hinj : ∀ x ∈ (Finset.range (k + 1) ×ˢ M.divisors),
      ∀ y ∈ (Finset.range (k + 1) ×ˢ M.divisors),
      p ^ x.1 * x.2 = p ^ y.1 * y.2 → x = y := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    rw [Finset.mem_product, Nat.mem_divisors] at h1 h2
    have hb1_0 : b1 ≠ 0 := fun h => hM0 (zero_dvd_iff.mp (h ▸ h1.2.1))
    have hb2_0 : b2 ≠ 0 := fun h => hM0 (zero_dvd_iff.mp (h ▸ h2.2.1))
    have hnb1 : ¬ p ∣ b1 := fun hd => hnd (hd.trans h1.2.1)
    have hnb2 : ¬ p ∣ b2 := fun hd => hnd (hd.trans h2.2.1)
    have ha_eq : a1 = a2 := by
      calc a1 = padicValNat p (p ^ a1 * b1) := (padic_pow_mul a1 b1 hb1_0 hnb1).symm
        _ = padicValNat p (p ^ a2 * b2) := by rw [heq]
        _ = a2 := padic_pow_mul a2 b2 hb2_0 hnb2
    rw [ha_eq] at heq
    have hb_eq : b1 = b2 := mul_left_cancel₀ (pow_ne_zero a2 hp.ne_zero) heq
    exact Prod.ext ha_eq hb_eq
  rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product]
  simp_rw [hf_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_divisors_inv_le_prod_primeFactors (L : ℕ) (hL0 : L ≠ 0) :
    ∑ d ∈ L.divisors, (1 / (d : ℝ)) ≤
      ∏ p ∈ L.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases hL1 : L = 1
    · subst hL1; simp
    · have hL_gt : 1 < L := by omega
      obtain ⟨p, hp, hpL⟩ := Nat.exists_prime_and_dvd hL_gt.ne'
      have : Fact p.Prime := ⟨hp⟩
      let k := padicValNat p L
      let M := L / p ^ k
      have hk_pos : 1 ≤ k := one_le_padicValNat_of_dvd hL0 hpL
      have hpk : p ^ k ∣ L := pow_padicValNat_dvd
      have hM0 : M ≠ 0 := fun h => hL0 (by
        have := Nat.mul_div_cancel' hpk
        rw [show L / p ^ k = M from rfl, h, mul_zero] at this
        exact this.symm)
      have hnd : ¬ p ∣ M := fun hpm => by
        have hpk1 : p ^ (k + 1) ∣ L := by
          have := mul_dvd_mul_left (p ^ k) hpm
          rwa [Nat.mul_div_cancel' hpk, ← pow_succ] at this
        have : k + 1 ≤ k := (padicValNat_dvd_iff_le hL0).mp hpk1
        omega
      have hM_lt : M < L := Nat.div_lt_self (Nat.pos_of_ne_zero hL0) (Nat.one_lt_pow (Nat.ne_of_gt hk_pos) hp.one_lt)
      have hf_mul : ∀ a b : ℕ, (1 / ((a * b : ℕ) : ℝ)) = (1 / (a : ℝ)) * (1 / (b : ℝ)) := fun a b => by
        rw [Nat.cast_mul]; ring
      have hsplit := sum_divisors_factor_split hp hL0 rfl hnd (fun d => 1 / (d : ℝ)) hf_mul
      have hgeom : ∑ a ∈ Finset.range (k + 1), (1 / ((p ^ a : ℕ) : ℝ)) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hr_lt : (1 / (p : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hp1
        have h1r : 0 < 1 - (1 / (p : ℝ)) := sub_pos.mpr hr_lt
        have hsum_cast : ∑ a ∈ Finset.range (k + 1), (1 / ((p ^ a : ℕ) : ℝ)) =
            ∑ a ∈ Finset.range (k + 1), (1 / (p : ℝ)) ^ a := by
          refine Finset.sum_congr rfl fun a _ => by rw [Nat.cast_pow, one_div_pow]
        rw [hsum_cast, geom_sum_eq hr_lt.ne]
        have hnn : 0 ≤ (1 / (p : ℝ)) ^ (k + 1) := by positivity
        have hnum : (1 / (p : ℝ)) ^ (k + 1) - 1 ≥ -1 := by linarith
        have hsub : 1 - (1 / (p : ℝ)) ^ (k + 1) ≤ 1 := by linarith
        have hdiv : ((1 / (p : ℝ)) ^ (k + 1) - 1) / (1 / (p : ℝ) - 1) =
            (1 - (1 / (p : ℝ)) ^ (k + 1)) / (1 - 1 / (p : ℝ)) := by
          rw [← neg_div_neg_eq]; ring
        rw [hdiv]
        calc (1 - (1 / (p : ℝ)) ^ (k + 1)) / (1 - 1 / (p : ℝ))
            ≤ 1 / (1 - 1 / (p : ℝ)) := div_le_div_of_nonneg_right hsub h1r.le
          _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp [hp1.ne']
      have hih := ih M hM_lt hM0
      have hpf_eq : L.primeFactors = insert p M.primeFactors := by
        have hL_eq : p ^ k * M = L := Nat.mul_div_cancel' hpk
        rw [← hL_eq, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hM0,
          Nat.primeFactors_pow p (Nat.ne_of_gt hk_pos), hp.primeFactors, Finset.singleton_union]
      have hp_not_M : p ∉ M.primeFactors := fun hm => hnd (Nat.dvd_of_mem_primeFactors hm)
      have hM_nn : 0 ≤ ∑ b ∈ M.divisors, (1 / (b : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
      have hp_pos : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        positivity
      rw [hsplit, hpf_eq, Finset.prod_insert hp_not_M]
      exact mul_le_mul hgeom hih hM_nn hp_pos

private lemma prod_5_97_data :
    ∏ p ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ),
      ((p : ℝ) / ((p : ℝ) - 1)) ≤ (2770453 : ℝ) / 1000000 ∧
    ∏ p ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ),
      ((p : ℝ) / ((p : ℝ) - 1)) ≤ (2216363 : ℝ) / 1000000 := by
  let P5 : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  let P7 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  have h5_dec : (∏ p ∈ P5, p) * 1000000 ≤ 2770453 * (∏ p ∈ P5, (p - 1)) := by decide +kernel
  have h7_dec : (∏ p ∈ P7, p) * 1000000 ≤ 2216363 * (∏ p ∈ P7, (p - 1)) := by decide +kernel
  have h5_pos_nat : 0 < ∏ p ∈ P5, (p - 1) := by decide
  have h7_pos_nat : 0 < ∏ p ∈ P7, (p - 1) := by decide
  have hP5_2 : ∀ x ∈ P5, 2 ≤ x := by decide
  have hP7_2 : ∀ x ∈ P7, 2 ≤ x := by decide
  have h5_eq : ∏ p ∈ P5, ((p : ℝ) / ((p : ℝ) - 1)) =
      ((∏ p ∈ P5, p : ℕ) : ℝ) / ((∏ p ∈ P5, (p - 1) : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := hP5_2 p hp
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have h7_eq : ∏ p ∈ P7, ((p : ℝ) / ((p : ℝ) - 1)) =
      ((∏ p ∈ P7, p : ℕ) : ℝ) / ((∏ p ∈ P7, (p - 1) : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := hP7_2 p hp
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  constructor
  · rw [h5_eq, div_le_div_iff₀ (Nat.cast_pos.mpr h5_pos_nat) (by norm_num)]
    exact_mod_cast h5_dec
  · rw [h7_eq, div_le_div_iff₀ (Nat.cast_pos.mpr h7_pos_nat) (by norm_num)]
    exact_mod_cast h7_dec

private lemma exp_rat_lt (p q : ℕ) (B : ℝ) (hq : 0 < q) (hB : 0 < B)
    (hpow : (2.7182818286 : ℝ) ^ p < B ^ q) :
    Real.exp ((p : ℝ) / (q : ℝ)) < B := by
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : Real.exp ((p : ℝ) / (q : ℝ)) ^ q = Real.exp 1 ^ p := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    field_simp [hqR.ne']
  have h2 : Real.exp 1 ^ p < B ^ q := by
    by_cases hp : p = 0
    · subst hp; simp at hpow ⊢; exact hpow
    · exact (pow_lt_pow_left₀ he (Real.exp_pos 1).le hp).trans hpow
  exact lt_of_pow_lt_pow_left₀ q hB.le (h1.trans_lt h2)

private lemma prod_le_superset_of_one_le {f : ℕ → ℝ} {A B : Finset ℕ}
    (hsub : A ⊆ B) (h1 : ∀ x ∈ B, 1 ≤ f x) :
    ∏ x ∈ A, f x ≤ ∏ x ∈ B, f x := by
  rw [← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
  have hA_nn : 0 ≤ ∏ x ∈ A, f x := Finset.prod_nonneg fun x hx => by linarith [h1 x (hsub hx)]
  have hrest : 1 ≤ ∏ x ∈ B \ A, f x := by
    have hgen : ∀ S : Finset ℕ, (∀ x ∈ S, 1 ≤ f x) → 1 ≤ ∏ x ∈ S, f x := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s has ih =>
        intro hmem
        rw [Finset.prod_insert has]
        exact one_le_mul_of_one_le_of_one_le (hmem a (Finset.mem_insert_self a s))
          (ih fun x hx => hmem x (Finset.mem_insert_of_mem hx))
    exact hgen (B \ A) fun x hx => h1 x (Finset.sdiff_subset hx)
  exact le_mul_of_one_le_left hA_nn hrest

private lemma geom_sum_mul_sub (t : ℝ) (k : ℕ) :
    (∑ a ∈ Finset.range (k + 1), t ^ a) * (1 - t) = 1 - t ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private lemma chi3_sum_divisors_pos (L : ℕ) (hL0 : L ≠ 0) (hn3 : ¬ (3 ∣ L)) :
    0 < ∑ d ∈ L.divisors, (if d % 3 = 1 then (1 : ℝ) else if d % 3 = 2 then -1 else 0) / (d : ℝ) := by
  let chi3 : ℕ → ℝ := fun n => if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
  have chi3_mul : ∀ a b : ℕ, chi3 (a * b) = chi3 a * chi3 b := fun a b => by
    dsimp only [chi3]
    rw [Nat.mul_mod]
    have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
    have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
    interval_cases ha' : a % 3 <;> interval_cases hb' : b % 3 <;> norm_num
  have hchi3_pow : ∀ a p : ℕ, chi3 (p ^ a) = (chi3 p) ^ a := fun a p => by
    induction a with
    | zero => simp [chi3]
    | succ a ih => rw [pow_succ, pow_succ, chi3_mul, ih]
  change 0 < ∑ d ∈ L.divisors, chi3 d / (d : ℝ)
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases hL1 : L = 1
    · subst hL1; simp [chi3]
    · have hL_gt : 1 < L := by omega
      obtain ⟨p, hp, hpL⟩ := Nat.exists_prime_and_dvd hL_gt.ne'
      have hp_ne3 : p ≠ 3 := fun h => hn3 (h ▸ hpL)
      have : Fact p.Prime := ⟨hp⟩
      let k := padicValNat p L
      let M := L / p ^ k
      have hk_pos : 1 ≤ k := one_le_padicValNat_of_dvd hL0 hpL
      have hpk : p ^ k ∣ L := pow_padicValNat_dvd
      have hM0 : M ≠ 0 := fun h => hL0 (by
        have := Nat.mul_div_cancel' hpk
        rw [show L / p ^ k = M from rfl, h, mul_zero] at this
        exact this.symm)
      have hnd : ¬ p ∣ M := fun hpm => by
        have hpk1 : p ^ (k + 1) ∣ L := by
          have := mul_dvd_mul_left (p ^ k) hpm
          rwa [Nat.mul_div_cancel' hpk, ← pow_succ] at this
        have : k + 1 ≤ k := (padicValNat_dvd_iff_le hL0).mp hpk1
        omega
      have hn3_M : ¬ (3 ∣ M) := fun h3M => hn3 (h3M.trans (Nat.div_dvd_of_dvd hpk))
      have hM_lt : M < L := Nat.div_lt_self (Nat.pos_of_ne_zero hL0) (Nat.one_lt_pow (Nat.ne_of_gt hk_pos) hp.one_lt)
      have hf_mul : ∀ a b : ℕ, (chi3 (a * b) / ((a * b : ℕ) : ℝ)) =
          (chi3 a / (a : ℝ)) * (chi3 b / (b : ℝ)) := fun a b => by
        rw [chi3_mul, Nat.cast_mul]; ring
      have hsplit := sum_divisors_factor_split hp hL0 rfl hnd (fun d => chi3 d / (d : ℝ)) hf_mul
      have hp3_mod : p % 3 = 1 ∨ p % 3 = 2 := by
        have h3m : p % 3 ≠ 0 := fun h0 => hp_ne3 ((Nat.Prime.dvd_iff_eq hp (by decide)).mp (Nat.dvd_of_mod_eq_zero h0))
        omega
      let t : ℝ := chi3 p / (p : ℝ)
      have ht_bounds : -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        rcases hp3_mod with h1 | h2
        · have hchi : chi3 p = 1 := by simp [chi3, h1]
          dsimp [t]; rw [hchi]
          constructor
          · linarith [show (0 : ℝ) < 1 / (p : ℝ) by positivity]
          · exact one_div_le_one_div_of_le (by norm_num) hp2
        · have hchi : chi3 p = -1 := by simp [chi3, h2]
          dsimp [t]; rw [hchi]
          have hneg : (-1 : ℝ) / (p : ℝ) = -(1 / (p : ℝ)) := by ring
          constructor
          · have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
            linarith [hneg]
          · have : (0 : ℝ) < 1 / (p : ℝ) := by positivity
            linarith [hneg]
      have hsum_cast : ∑ a ∈ Finset.range (k + 1), chi3 (p ^ a) / ((p ^ a : ℕ) : ℝ) =
          ∑ a ∈ Finset.range (k + 1), t ^ a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hchi3_pow, Nat.cast_pow, div_pow]
      have hpow_lt : t ^ (k + 1) < 1 := by
        have habs : |t| ≤ 1 / 2 := abs_le.mpr ht_bounds
        have hp1 : |t| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg t) habs (k + 1)
        have hp2 : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
        have hlt1 : t ^ (k + 1) ≤ |t| ^ (k + 1) := by
          rw [← abs_pow]; exact le_abs_self _
        linarith
      have hfactor_pos : 0 < ∑ a ∈ Finset.range (k + 1), t ^ a := by
        have hmul := geom_sum_mul_sub t k
        have h1t : 0 < 1 - t := by linarith [ht_bounds.2]
        have hnum : 0 < 1 - t ^ (k + 1) := by linarith
        nlinarith only [hmul, h1t, hnum]
      rw [hsplit, hsum_cast]
      exact mul_pos hfactor_pos (ih M hM_lt hM0 hn3_M)

private lemma L_sum_divisors_ge_sharp {n m p q L k : ℕ}
    (hsqf : Squarefree n) (hp_gt : 10 ^ 9 < p) (hq_gt : 10 ^ 9 < q)
    (hm_pf : m.primeFactors = (n.primeFactors.erase q).erase p)
    (hm_primes : ∀ r ∈ m.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (hsum : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ))
    (hL_def : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) :
    L ≠ 0 ∧ ¬ (3 ∣ L) ∧
      ((4 * (k : ℝ) - 667 / 500 : ℝ) < ∑ d ∈ L.divisors, (1 / (d : ℝ))) ∧
      ((4 * (k : ℚ) - 667 / 500 : ℚ) < ∑ d ∈ L.divisors, (1 / (d : ℚ))) := by
  have hL_props : ∀ S : Finset ℕ, (∀ r ∈ S, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59) →
      S.lcm (fun r => (r - 1) / 2) ≠ 0 ∧ ¬ (3 ∣ S.lcm (fun r => (r - 1) / 2)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      obtain ⟨ih0, ih3⟩ := ih fun r hr => hS r (Finset.mem_insert_of_mem hr)
      have ha_pos : (a - 1) / 2 ≠ 0 := by
        rcases hS a (Finset.mem_insert_self a s) with rfl | h11 | h23 | h47 | h59 <;> omega
      have ha3 : ¬ (3 ∣ (a - 1) / 2) := by
        rcases hS a (Finset.mem_insert_self a s) with rfl | h11 | h23 | h47 | h59 <;> omega
      rw [Finset.lcm_insert]
      refine ⟨Nat.lcm_ne_zero ha_pos ih0, fun hd => ?_⟩
      have hm : 3 ∣ ((a - 1) / 2) * s.lcm (fun r => (r - 1) / 2) := hd.trans (Nat.lcm_dvd_mul _ _)
      rcases (by decide : Nat.Prime 3).dvd_mul.mp hm with h1 | h2
      · exact ha3 h1
      · exact ih3 h2
  obtain ⟨hL0, hn3_L⟩ := hL_props m.primeFactors hm_primes
  rw [← hL_def] at hL0 hn3_L
  let chi3 : ℕ → ℝ := fun n => if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
  have hchi_pos : 0 < ∑ d ∈ L.divisors, chi3 d / (d : ℝ) := chi3_sum_divisors_pos L hL0 hn3_L
  let D1 := L.divisors.filter (fun d => d % 3 = 1)
  let D2 := L.divisors.filter (fun d => d % 3 = 2)
  have hdiv_part : D1 ∪ D2 = L.divisors ∧ Disjoint D1 D2 := by
    refine ⟨?_, Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
    ext d
    simp only [D1, D2, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨hdL, hL0'⟩
      have hnd3 : d % 3 ≠ 0 := fun h0 => hn3_L ((Nat.dvd_of_mod_eq_zero h0).trans hdL)
      have hlt3 : d % 3 < 3 := Nat.mod_lt d (by decide)
      rcases (by omega : d % 3 = 1 ∨ d % 3 = 2) with h1 | h2
      · left; exact ⟨⟨hdL, hL0'⟩, h1⟩
      · right; exact ⟨⟨hdL, hL0'⟩, h2⟩
  have hD1_eq : ∑ d ∈ D1, chi3 d / (d : ℝ) = ∑ d ∈ D1, (1 / (d : ℝ)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : d % 3 = 1 := (Finset.mem_filter.mp hd).2
    simp [chi3, hd1]
  have hD2_eq : ∑ d ∈ D2, chi3 d / (d : ℝ) = - ∑ d ∈ D2, (1 / (d : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd2 : d % 3 = 2 := (Finset.mem_filter.mp hd).2
    simp [chi3, hd2, neg_div]
  have hS1_gt_S2 : ∑ d ∈ D2, (1 / (d : ℝ)) < ∑ d ∈ D1, (1 / (d : ℝ)) := by
    rw [← hdiv_part.1, Finset.sum_union hdiv_part.2, hD1_eq, hD2_eq] at hchi_pos
    linarith only [hchi_pos]
  have hdiv_gt_2D2 : 2 * ∑ d ∈ D2, (1 / (d : ℝ)) < ∑ d ∈ L.divisors, (1 / (d : ℝ)) := by
    rw [← hdiv_part.1, Finset.sum_union hdiv_part.2]
    linarith only [hS1_gt_S2]
  let Sm := m.primeFactors.erase 3
  have hmap_D2 : Sm.image (fun r : ℕ => (r - 1) / 2) ⊆ D2 := fun d hd => by
    rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
    rw [Finset.mem_erase] at hr
    have hrm := hm_primes r hr.2
    have hmod : (r - 1) / 2 % 3 = 2 := by
      rcases hrm with rfl | h11 | h23 | h47 | h59
      · exact absurd rfl hr.1
      · omega
      · omega
      · omega
      · omega
    have hdvd : (r - 1) / 2 ∣ L := by rw [hL_def]; exact Finset.dvd_lcm hr.2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hL0⟩, hmod⟩
  have hinj_Sm : ∀ r1 ∈ Sm, ∀ r2 ∈ Sm, (r1 - 1) / 2 = (r2 - 1) / 2 → r1 = r2 := fun r1 h1 r2 h2 heq => by
    rw [Finset.mem_erase] at h1 h2
    have hr1 : r1 % 2 = 1 := by
      rcases hm_primes r1 h1.2 with rfl | h11 | h23 | h47 | h59 <;> first | exact absurd rfl h1.1 | omega
    have hr2 : r2 % 2 = 1 := by
      rcases hm_primes r2 h2.2 with rfl | h11 | h23 | h47 | h59 <;> first | exact absurd rfl h2.1 | omega
    omega
  have hSm_le_D2 : ∑ r ∈ Sm, (1 / (r : ℝ)) ≤ (1 / 2 : ℝ) * ∑ d ∈ D2, (1 / (d : ℝ)) := by
    have hterm : ∀ r ∈ Sm, (1 / (r : ℝ)) ≤ (1 / 2 : ℝ) * (1 / (((r - 1) / 2 : ℕ) : ℝ)) := fun r hr => by
      rw [Finset.mem_erase] at hr
      have hr11 : 11 ≤ r ∧ r % 2 = 1 := by
        rcases hm_primes r hr.2 with rfl | h11 | h23 | h47 | h59 <;> first | exact absurd rfl hr.1 | omega
      have hd_pos : 0 < (r - 1) / 2 := by omega
      have h2d_lt : 2 * ((r - 1) / 2) ≤ r := by omega
      have hden_pos : (0 : ℝ) < 2 * (((r - 1) / 2 : ℕ) : ℝ) := by positivity
      have hleR : 2 * (((r - 1) / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2d_lt
      calc (1 / (r : ℝ)) ≤ 1 / (2 * (((r - 1) / 2 : ℕ) : ℝ)) := one_div_le_one_div_of_le hden_pos hleR
        _ = (1 / 2 : ℝ) * (1 / (((r - 1) / 2 : ℕ) : ℝ)) := by ring
    have himg : ∑ d ∈ Sm.image (fun r : ℕ => (r - 1) / 2), (1 / (d : ℝ)) =
        ∑ r ∈ Sm, (1 / (((r - 1) / 2 : ℕ) : ℝ)) := Finset.sum_image hinj_Sm
    have hsub_le : ∑ d ∈ Sm.image (fun r : ℕ => (r - 1) / 2), (1 / (d : ℝ)) ≤ ∑ d ∈ D2, (1 / (d : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hmap_D2 fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    calc ∑ r ∈ Sm, (1 / (r : ℝ))
        ≤ ∑ r ∈ Sm, (1 / 2 : ℝ) * (1 / (((r - 1) / 2 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) * ∑ r ∈ Sm, (1 / (((r - 1) / 2 : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ = (1 / 2 : ℝ) * ∑ d ∈ Sm.image (fun r : ℕ => (r - 1) / 2), (1 / (d : ℝ)) := by rw [himg]
      _ ≤ (1 / 2 : ℝ) * ∑ d ∈ D2, (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hsub_le (by norm_num)
  have hsumR : (k : ℝ) < ∑ r ∈ n.primeFactors, (1 / (r : ℝ)) := by
    have hn0 : n ≠ 0 := hsqf.ne_zero
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hq := congrArg (Rat.cast (K := ℝ)) hsum
    rw [Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_natCast] at hq
    have hterm : ∑ r ∈ n.primeFactors, ((1 / (r : ℚ) : ℚ) : ℝ) = ∑ r ∈ n.primeFactors, (1 / (r : ℝ)) := by
      refine Finset.sum_congr rfl fun r _ => ?_; simp
    rw [hterm] at hq
    have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
    linarith only [hq, hinv_pos]
  have hsub_n : n.primeFactors ⊆ insert p (insert q (insert 3 Sm)) := fun r hr => by
    by_cases hrp : r = p
    · subst hrp; simp
    · by_cases hrq : r = q
      · subst hrq; simp
      · by_cases hr3 : r = 3
        · subst hr3; simp
        · have hrm : r ∈ m.primeFactors := by
            rw [hm_pf, Finset.mem_erase, Finset.mem_erase]
            exact ⟨hrp, hrq, hr⟩
          have hrSm : r ∈ Sm := Finset.mem_erase.mpr ⟨hr3, hrm⟩
          simp [hrSm]
  have hinsert_le : ∀ (a : ℕ) (S : Finset ℕ),
      ∑ x ∈ insert a S, (1 / (x : ℝ)) ≤ 1 / (a : ℝ) + ∑ x ∈ S, (1 / (x : ℝ)) := fun a S => by
    by_cases ha : a ∈ S
    · rw [Finset.insert_eq_of_mem ha]
      have : (0 : ℝ) ≤ 1 / (a : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
      linarith only [this]
    · rw [Finset.sum_insert ha]
  have hp_inv : 1 / (p : ℝ) ≤ (1 : ℝ) / 1000000000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp_gt.le)
  have hq_inv : 1 / (q : ℝ) ≤ (1 : ℝ) / 1000000000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq_gt.le)
  have hn_le : ∑ r ∈ n.primeFactors, (1 / (r : ℝ)) ≤
      1 / (p : ℝ) + 1 / (q : ℝ) + 1 / 3 + ∑ r ∈ Sm, (1 / (r : ℝ)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_n (f := fun r : ℕ => 1 / (r : ℝ))
      fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have h2 := hinsert_le p (insert q (insert 3 Sm))
    have h3 := hinsert_le q (insert 3 Sm)
    have h4 := hinsert_le 3 Sm
    linarith only [h1, h2, h3, h4]
  have hSm_ge : (k : ℝ) - 667 / 2000 < ∑ r ∈ Sm, (1 / (r : ℝ)) := by
    linarith only [hsumR, hn_le, hp_inv, hq_inv]
  have hdiv_ge : (4 * (k : ℝ) - 667 / 500 : ℝ) < ∑ d ∈ L.divisors, (1 / (d : ℝ)) := by
    linarith only [hSm_ge, hSm_le_D2, hdiv_gt_2D2]
  have hdiv_geQ : (4 * (k : ℚ) - 667 / 500 : ℚ) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) := by
    have hcast : ((4 * (k : ℚ) - 667 / 500 : ℚ) : ℝ) < ((∑ d ∈ L.divisors, (1 / (d : ℚ)) : ℚ) : ℝ) := by
      push_cast; exact hdiv_ge
    exact (Rat.cast_lt (K := ℝ)).mp hcast
  exact ⟨hL0, hn3_L, hdiv_ge, hdiv_geQ⟩

private lemma L_gt_sum_gen (N hi p q : ℕ) (hhi_eq : 1226 + N = hi) (hhi_ge : 608000 ≤ hi)
    (hq : 0 < q)
    (hpow : (((hi : ℝ) - (92716 : ℝ)) / ((608000 : ℝ) - (92716 : ℝ))) ^ q < (2.718 : ℝ) ^ p)
    {P_gt : Finset ℕ} (hP_gt : ∀ r ∈ P_gt, r.Prime ∧ 10000 < r) (hcard : P_gt.card ≤ N) :
    ∑ r ∈ P_gt, (1 / (r : ℝ)) ≤
      (1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
        (18 * 16000000 : ℝ) / (7 * 111281340) +
        ((p : ℝ) * 16000000) / ((q : ℝ) * 129114240) := by
  let R16 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59}
  have hR16 : ∀ r ∈ R16, r < 60 := by decide
  have hR16_16 : R16.card = 16 := by decide
  have hR16_coef : (R16.card : ℝ) / 60 = 1 / ((15 : ℝ) / 4) := by
    have : (R16.card : ℝ) = 16 := by exact_mod_cast hR16_16
    rw [this]; norm_num
  let m := P_gt.card
  let e : Fin m ↪o ℕ := P_gt.orderEmbOfFin rfl
  have hsum_eq : ∑ r ∈ P_gt, (1 / (r : ℝ)) = ∑ i : Fin m, (1 / ((e i : ℕ) : ℝ)) := by
    have himg_eq : Finset.univ.image e = P_gt := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem P_gt rfl i
      · rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
    rw [← himg_eq, Finset.sum_image (fun i1 _ i2 _ heq => e.injective heq)]
  let ub : ℕ → ℝ := fun j =>
    if j ≤ 3000 then (1 : ℝ) / 10000
    else if j ≤ 56000 then (16000000 : ℝ) / (92953320 * ((j : ℝ) - 1053))
    else if j ≤ 608000 then (16000000 : ℝ) / (111281340 * ((j : ℝ) - 10100))
    else (16000000 : ℝ) / (129114240 * ((j : ℝ) - 92716))
  have hub_nn : ∀ j : ℕ, 1227 ≤ j → 0 ≤ ub j := fun j hj => by
    simp only [ub]
    split_ifs
    · positivity
    · have : (1053 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1053 < j)
      have : (0 : ℝ) < (j : ℝ) - 1053 := by linarith only [this]
      positivity
    · have : (10100 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 10100 < j)
      have : (0 : ℝ) < (j : ℝ) - 10100 := by linarith only [this]
      positivity
    · have : (92716 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 92716 < j)
      have : (0 : ℝ) < (j : ℝ) - 92716 := by linarith only [this]
      positivity
  have hterm_le : ∀ i : Fin m, (1 / ((e i : ℕ) : ℝ)) ≤ ub (1227 + (i : ℕ)) := by
    intro i
    let j := 1227 + (i : ℕ)
    have hrank : j ≤ ((Finset.Icc 1 (e i)).filter (fun r => r.Prime ∧ r % 60 ∈ R16)).card := by
      have he_mem : e i ∈ P_gt := Finset.orderEmbOfFin_mem P_gt rfl i
      obtain ⟨_, he_gt⟩ := hP_gt (e i) he_mem
      let T0 := (Finset.Icc 1 10000).filter (fun r => r.Prime ∧ r % 60 ∈ R16)
      let Qi : Finset ℕ := (Finset.range ((i : ℕ) + 1)).attach.image
        (fun k => e ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)
      have hT0_sub : T0 ⊆ (Finset.Icc 1 (e i)).filter (fun r => r.Prime ∧ r % 60 ∈ R16) := fun r hr => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        exact ⟨⟨hr.1.1, hr.1.2.trans he_gt.le⟩, hr.2⟩
      have hQi_sub : Qi ⊆ (Finset.Icc 1 (e i)).filter (fun r => r.Prime ∧ r % 60 ∈ R16) := fun r hr => by
        rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
        have hk_le : (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin P_gt.card) ≤ i :=
          Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))
        obtain ⟨hk_pr, hk_gt⟩ := hP_gt (e ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)
          (Finset.orderEmbOfFin_mem P_gt rfl _)
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hk_pr.one_lt.le, e.monotone hk_le⟩, hk_pr, prime_gt_5_mod60_mem_R16 hk_pr (by omega)⟩
      have hdisj : Disjoint T0 Qi := Finset.disjoint_left.mpr fun r h1 h2 => by
        rw [Finset.mem_filter, Finset.mem_Icc] at h1
        rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
        obtain ⟨_, hk_gt⟩ := hP_gt (e ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩)
          (Finset.orderEmbOfFin_mem P_gt rfl _)
        omega
      have hQi_card : Qi.card = (i : ℕ) + 1 := by
        have hinj : Function.Injective (fun k : {x // x ∈ Finset.range ((i : ℕ) + 1)} =>
            e ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          intro k1 k2 heq
          have hfk := e.injective heq
          have hv : k1.1 = k2.1 := by simpa using congrArg Fin.val hfk
          exact Subtype.ext hv
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]
      have hT0_card : 1226 ≤ T0.card := p60_16_10000_data
      calc j = 1226 + ((i : ℕ) + 1) := by dsimp [j]; ring
        _ ≤ T0.card + Qi.card := by omega
        _ = (T0 ∪ Qi).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ _ := Finset.card_le_card (Finset.union_subset hT0_sub hQi_sub)
    obtain ⟨he_pr, he_gt⟩ := hP_gt (e i) (Finset.orderEmbOfFin_mem P_gt rfl i)
    dsimp only [ub]
    split_ifs with h1 h2 h3
    · have : (10000 : ℝ) ≤ ((e i : ℕ) : ℝ) := by exact_mod_cast he_gt.le
      exact one_div_le_one_div_of_le (by norm_num) this
    · have hfin := tail_fin_sel_bound R16 hR16 (e i) j 29 8 (1549222 / 1000000) (15 / 4) (by decide)
        (by norm_num) (by norm_num) hR16_coef d29_bound.1 d29_bound.2 (by rw [hR16_16]; omega) hrank he_pr.pos
      rw [show ((R16.card : ℝ) * ((8 : ℕ) : ℝ) ^ 2) = 16 * 64 by rw [show (R16.card : ℝ) = 16 by exact_mod_cast hR16_16]; norm_num,
        show ((29 : ℕ) : ℝ) + 16 * 64 = 1053 by norm_num] at hfin
      refine hfin.trans_eq ?_
      rw [show (15 / 4 : ℝ) * (1549222 / 1000000) * ((j : ℝ) - 1053) =
        (92953320 * ((j : ℝ) - 1053)) / 16000000 by ring, one_div_div]
    · have hfin := tail_fin_sel_bound R16 hR16 (e i) j 100 25 (1854689 / 1000000) (15 / 4) (by decide)
        (by norm_num) (by norm_num) hR16_coef d100_bound.1 d100_bound.2 (by rw [hR16_16]; omega) hrank he_pr.pos
      rw [show ((R16.card : ℝ) * ((25 : ℕ) : ℝ) ^ 2) = 16 * 625 by rw [show (R16.card : ℝ) = 16 by exact_mod_cast hR16_16]; norm_num,
        show ((100 : ℕ) : ℝ) + 16 * 625 = 10100 by norm_num] at hfin
      refine hfin.trans_eq ?_
      rw [show (15 / 4 : ℝ) * (1854689 / 1000000) * ((j : ℝ) - 10100) =
        (111281340 * ((j : ℝ) - 10100)) / 16000000 by ring, one_div_div]
    · have hfin := tail_fin_sel_bound R16 hR16 (e i) j 300 76 (2151904 / 1000000) (15 / 4) (by decide)
        (by norm_num) (by norm_num) hR16_coef d300_bound.1 d300_bound.2 (by rw [hR16_16]; omega) hrank he_pr.pos
      rw [show ((R16.card : ℝ) * ((76 : ℕ) : ℝ) ^ 2) = 16 * 5776 by rw [show (R16.card : ℝ) = 16 by exact_mod_cast hR16_16]; norm_num,
        show ((300 : ℕ) : ℝ) + 16 * 5776 = 92716 by norm_num] at hfin
      refine hfin.trans_eq ?_
      rw [show (15 / 4 : ℝ) * (2151904 / 1000000) * ((j : ℝ) - 92716) =
        (129114240 * ((j : ℝ) - 92716)) / 16000000 by ring, one_div_div]
  have hsum_ub : ∑ i : Fin m, ub (1227 + (i : ℕ)) ≤ ∑ j ∈ Finset.Ioc 1226 hi, ub j := by
    have hbij : ∑ i : Fin m, ub (1227 + (i : ℕ)) = ∑ j ∈ Finset.Ioc 1226 (1226 + m), ub j := by
      refine Finset.sum_bij (fun i _ => 1227 + (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i _; rw [Finset.mem_Ioc]; omega
      · intro i1 _ i2 _ heq; ext; omega
      · intro j hj; rw [Finset.mem_Ioc] at hj
        refine ⟨⟨j - 1227, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro i _; rfl
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by omega : 1226 + m ≤ hi))
      fun j hj _ => ?_
    rw [Finset.mem_Ioc] at hj
    exact hub_nn j (by omega)
  have hsub_1226_3k : ∑ j ∈ Finset.Ioc 1226 3000, ub j = (1774 : ℝ) / 10000 := by
    have hterm : ∀ j ∈ Finset.Ioc 1226 3000, ub j = (1 : ℝ) / 10000 := fun j hj => by
      rw [Finset.mem_Ioc] at hj; simp [ub, hj.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ioc]
    norm_num
  have hsub_3k_56k : ∑ j ∈ Finset.Ioc 3000 56000, ub j ≤ (27 * 16000000 : ℝ) / (8 * 92953320) :=
    tail_Ioc_shift_bound ub 1053 3000 56000 27 8 (16000000 / 92953320) _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 3000 := by omega
        dsimp only [ub]; rw [if_neg h1, if_pos hj.2, div_eq_mul_inv, mul_inv_rev]; ring) (by norm_num) (by norm_num)
  have hsub_56k_608k : ∑ j ∈ Finset.Ioc 56000 608000, ub j ≤ (18 * 16000000 : ℝ) / (7 * 111281340) :=
    tail_Ioc_shift_bound ub 10100 56000 608000 18 7 (16000000 / 111281340) _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 3000 := by omega
        have h2 : ¬ j ≤ 56000 := by omega
        dsimp only [ub]; rw [if_neg h1, if_neg h2, if_pos hj.2, div_eq_mul_inv, mul_inv_rev]; ring) (by norm_num) (by norm_num)
  have hsub_608k_hi : ∑ j ∈ Finset.Ioc 608000 hi, ub j ≤ ((p : ℝ) * 16000000) / ((q : ℝ) * 129114240) :=
    tail_Ioc_shift_bound ub 92716 608000 hi p q (16000000 / 129114240) _
      (by norm_num) hhi_ge hq (by norm_num) (fun j hj => by
        rw [Finset.mem_Ioc] at hj
        have h1 : ¬ j ≤ 3000 := by omega
        have h2 : ¬ j ≤ 56000 := by omega
        have h3 : ¬ j ≤ 608000 := by omega
        dsimp only [ub]; rw [if_neg h1, if_neg h2, if_neg h3, div_eq_mul_inv, mul_inv_rev]; ring) hpow
      (le_of_eq (by ring))
  have hcomb : ∑ j ∈ Finset.Ioc 1226 hi, ub j ≤
      (1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
        (18 * 16000000 : ℝ) / (7 * 111281340) +
        ((p : ℝ) * 16000000) / ((q : ℝ) * 129114240) := by
    rw [sum_Ioc_split (by norm_num : 1226 ≤ 3000) (by omega : 3000 ≤ hi)]
    rw [sum_Ioc_split (by norm_num : 3000 ≤ 56000) (by omega : 56000 ≤ hi)]
    rw [sum_Ioc_split (by norm_num : 56000 ≤ 608000) hhi_ge]
    linarith only [hsub_1226_3k, hsub_3k_56k, hsub_56k_608k, hsub_608k_hi]
  calc ∑ r ∈ P_gt, (1 / (r : ℝ)) = ∑ i : Fin m, (1 / ((e i : ℕ) : ℝ)) := hsum_eq
    _ ≤ ∑ i : Fin m, ub (1227 + (i : ℕ)) := Finset.sum_le_sum fun i _ => hterm_le i
    _ ≤ ∑ j ∈ Finset.Ioc 1226 hi, ub j := hsum_ub
    _ ≤ _ := hcomb

private lemma prod_div_sub_one_le_exp {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp (∑ p ∈ S, (1 / ((p : ℝ) - 1))) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun p hp => by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := hS p hp; omega : 1 < p)
    positivity) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have heq : (p : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) + 1 := by field_simp [hp1_ne]; ring
  rw [heq]
  exact Real.add_one_le_exp _


private lemma L_card_ge_flex (Psm_num num N hi p q a b : ℕ) (P_base : Finset ℕ)
    (hPsm_pos : 0 < Psm_num) (hhi_eq : 1226 + N = hi) (hhi_ge : 608000 ≤ hi)
    (hq : 0 < q) (hb : 0 < b) (hnum_pos : 0 < num)
    (hP_base_2 : ∀ x ∈ P_base, 2 ≤ x)
    (hP_base_prod : ∏ r ∈ P_base, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (Psm_num : ℝ) / 1000000)
    (hpow : (((hi : ℝ) - (92716 : ℝ)) / ((608000 : ℝ) - (92716 : ℝ))) ^ q < (2.718 : ℝ) ^ p)
    (hexp_sum_le : (682664 : ℝ) / 1000000 +
      (10001 / 10000 : ℝ) * ((1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
        (18 * 16000000 : ℝ) / (7 * 111281340) +
        ((p : ℝ) * 16000000) / ((q : ℝ) * 129114240)) ≤ (a : ℝ) / (b : ℝ))
    (hexp_pow : (2.7182818286 : ℝ) ^ a < (((num : ℝ) * 1000000) / (500 * (Psm_num : ℝ))) ^ b)
    {L : ℕ} (hsm_sub : L.primeFactors.filter (fun r => r ≤ 100) ⊆ P_base)
    (hprod : (num : ℝ) / 500 < ∏ l ∈ L.primeFactors, ((l : ℝ) / ((l : ℝ) - 1))) :
    N ≤ L.primeFactors.card := by
  by_contra hlt
  have hcard_lt : L.primeFactors.card ≤ N := by omega
  let P_sm := L.primeFactors.filter (fun r => r ≤ 100)
  let P_mid := L.primeFactors.filter (fun r => 100 < r ∧ r ≤ 10000)
  let P_gt := L.primeFactors.filter (fun r => 10000 < r)
  have hpart1 : L.primeFactors = P_sm ∪ (P_mid ∪ P_gt) := by
    ext r
    simp only [P_sm, P_mid, P_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hr
      by_cases h1 : r ≤ 100
      · exact Or.inl ⟨hr, h1⟩
      · by_cases h2 : r ≤ 10000
        · exact Or.inr (Or.inl ⟨hr, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hr, by omega⟩)
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hdisj1 : Disjoint P_sm (P_mid ∪ P_gt) := Finset.disjoint_left.mpr fun r h1 h2 => by
    simp only [P_sm, P_mid, P_gt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint P_mid P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hsm_prod : ∏ r ∈ P_sm, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (Psm_num : ℝ) / 1000000 := by
    have h1 := prod_le_superset_of_one_le (f := fun r : ℕ => (r : ℝ) / ((r : ℝ) - 1)) hsm_sub fun r hr => by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hP_base_2 r hr
      rw [one_le_div (by linarith only [hr2])]
      linarith only [hr2]
    exact h1.trans hP_base_prod
  have hmid_exp : ∏ r ∈ P_mid, ((r : ℝ) / ((r : ℝ) - 1)) ≤ Real.exp ((682664 : ℝ) / 1000000) := by
    have h1 := prod_div_sub_one_le_exp (S := P_mid) fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).two_le
    have h2 := primes_101_10000_inv_m1 P_mid fun r hr => by
      rw [Finset.mem_filter] at hr
      exact ⟨Nat.prime_of_mem_primeFactors hr.1, hr.2.1, hr.2.2⟩
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hgt_inv : ∑ r ∈ P_gt, (1 / ((r : ℝ) - 1)) ≤ (10001 / 10000 : ℝ) * ∑ r ∈ P_gt, (1 / (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr10k : 10001 ≤ r := (Finset.mem_filter.mp hr).2
    have hrR : (0 : ℝ) < (r : ℝ) := by positivity
    have hm1R : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (10001 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10k
      linarith only [this]
    rw [show (10001 / 10000 : ℝ) * (1 / (r : ℝ)) = 10001 / (10000 * (r : ℝ)) by ring,
      div_le_div_iff₀ hm1R (by positivity)]
    have : (10001 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10k
    linarith only [this]
  have hgt_sum := L_gt_sum_gen N hi p q hhi_eq hhi_ge hq hpow (fun r hr => by
    rw [Finset.mem_filter] at hr
    exact ⟨Nat.prime_of_mem_primeFactors hr.1, hr.2⟩) ((Finset.card_le_card (Finset.filter_subset (fun r => 10000 < r) L.primeFactors)).trans hcard_lt)
  have hgt_exp : ∏ r ∈ P_gt, ((r : ℝ) / ((r : ℝ) - 1)) ≤ Real.exp
      ((10001 / 10000 : ℝ) * ((1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
        (18 * 16000000 : ℝ) / (7 * 111281340) +
        ((p : ℝ) * 16000000) / ((q : ℝ) * 129114240))) := by
    have h1 := prod_div_sub_one_le_exp (S := P_gt) fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).two_le
    have h2 : ∑ r ∈ P_gt, (1 / ((r : ℝ) - 1)) ≤
        (10001 / 10000 : ℝ) * ((1774 : ℝ) / 10000 + (27 * 16000000 : ℝ) / (8 * 92953320) +
          (18 * 16000000 : ℝ) / (7 * 111281340) +
          ((p : ℝ) * 16000000) / ((q : ℝ) * 129114240)) :=
      hgt_inv.trans (mul_le_mul_of_nonneg_left hgt_sum (by norm_num))
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hPsmR_pos : (0 : ℝ) < (Psm_num : ℝ) := Nat.cast_pos.mpr hPsm_pos
  have hB_pos : (0 : ℝ) < ((num : ℝ) * 1000000) / (500 * (Psm_num : ℝ)) := by
    have : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum_pos
    positivity
  have hexp_lt : Real.exp ((a : ℝ) / (b : ℝ)) < ((num : ℝ) * 1000000) / (500 * (Psm_num : ℝ)) :=
    exp_rat_lt a b _ hb hB_pos hexp_pow
  have hfull_prod : ∏ l ∈ L.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) ≤
      ((Psm_num : ℝ) / 1000000) * Real.exp ((a : ℝ) / (b : ℝ)) := by
    rw [hpart1, Finset.prod_union hdisj1, Finset.prod_union hdisj2]
    have hmid_nn : 0 ≤ ∏ r ∈ P_mid, ((r : ℝ) / ((r : ℝ) - 1)) := Finset.prod_nonneg fun r hr => by
      have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).one_lt
      positivity
    have hgt_nn : 0 ≤ ∏ r ∈ P_gt, ((r : ℝ) / ((r : ℝ) - 1)) := Finset.prod_nonneg fun r hr => by
      have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).one_lt
      positivity
    have hmg := mul_le_mul hmid_exp hgt_exp hgt_nn (Real.exp_pos _).le
    rw [← Real.exp_add] at hmg
    have hmg' := hmg.trans (Real.exp_le_exp.mpr hexp_sum_le)
    exact mul_le_mul hsm_prod hmg' (mul_nonneg hmid_nn hgt_nn) (by positivity)
  have hlt_num : ((Psm_num : ℝ) / 1000000) * Real.exp ((a : ℝ) / (b : ℝ)) < (num : ℝ) / 500 := by
    have h1 := mul_lt_mul_of_pos_left hexp_lt (by positivity : (0 : ℝ) < (Psm_num : ℝ) / 1000000)
    have h2 : ((Psm_num : ℝ) / 1000000) * (((num : ℝ) * 1000000) / (500 * (Psm_num : ℝ))) = (num : ℝ) / 500 := by
      field_simp [hPsmR_pos.ne']
    linarith only [h1, h2]
  linarith only [hprod, hfull_prod, hlt_num]


private lemma sm_primeFactors_sub_P_all {L : ℕ} (hnot2 : ¬ (2 ∣ L)) (hL3 : ¬ (3 ∣ L)) :
    L.primeFactors.filter (fun r => r ≤ 100) ⊆
      ({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  intro r hr
  rw [Finset.mem_filter] at hr
  have hr_pr := Nat.prime_of_mem_primeFactors hr.1
  have hr_dvd := Nat.dvd_of_mem_primeFactors hr.1
  have hne2 : r ≠ 2 := fun h => hnot2 (h ▸ hr_dvd)
  have hne3 : r ≠ 3 := fun h => hL3 (h ▸ hr_dvd)
  by_cases h5 : r = 5
  · subst h5; decide
  · have hr7 : 7 ≤ r := by
      have hr2 := hr_pr.two_le
      by_contra hlt7
      have : r < 7 := by omega
      interval_cases r <;> first | exact absurd hr_pr (by decide) | omega
    have hr97 : r ≤ 97 := by
      by_contra h98
      have hlo : 98 ≤ r := by omega
      have hhi : r ≤ 100 := hr.2
      interval_cases r <;> exact absurd hr_pr (by decide)
    have hmem := prime_le_97_gt6_cases hr_pr hr7 hr97
    exact Finset.mem_insert_of_mem hmem

private lemma of_thirteen_dvd_L {n m L : ℕ} (hn0 : n ≠ 0)
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) (hL2 : 2 * L ∣ n - 1)
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (h13L : 13 ∣ L) : n % 13 = 1 ∧ ¬ (13 ∣ n) ∧ ∃ r ∈ m.primeFactors, r % 156 = 131 := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have h13n1 : 13 ∣ n - 1 := dvd_trans h13L (dvd_trans (dvd_mul_left L 2) hL2)
  have hn13m : n % 13 = 1 := by obtain ⟨t, ht⟩ := h13n1; omega
  have hnot13n : ¬ (13 ∣ n) := by omega
  have h13lcm : 13 ∣ m.primeFactors.lcm (fun r => (r - 1) / 2) := by rwa [← hL]
  obtain ⟨r, hrm, h13r⟩ := exists_mem_dvd_of_prime_dvd_lcm (by decide : Nat.Prime 13) h13lcm
  have hr156 : r % 156 = 131 := by
    obtain ⟨t, ht⟩ := h13r
    rcases hprimes r (hm_sub hrm) with rfl | h11 | h23 | h47 | h59 <;> omega
  exact ⟨hn13m, hnot13n, r, hrm, hr156⟩

private lemma of_not_thirteen_dvd_L {n m L : ℕ}
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (hnot13L : ¬ (13 ∣ L)) : ∀ r ∈ m.primeFactors, r % 13 ≠ 1 := by
  intro r hrm h13
  apply hnot13L
  rw [hL]
  have h13r : 13 ∣ (r - 1) / 2 := by
    have hro : r % 2 = 1 := by rcases hprimes r (hm_sub hrm) with rfl | h11 | h23 | h47 | h59 <;> omega
    exact ⟨(r - 1) / 26, by omega⟩
  exact dvd_trans h13r (Finset.dvd_lcm hrm)

private lemma of_seventeen_dvd_L {n m L : ℕ} (hn0 : n ≠ 0)
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) (hL2 : 2 * L ∣ n - 1)
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (h17L : 17 ∣ L) : n % 17 = 1 ∧ ¬ (17 ∣ n) ∧ ∃ r ∈ m.primeFactors, r % 204 = 35 := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have h17n1 : 17 ∣ n - 1 := dvd_trans h17L (dvd_trans (dvd_mul_left L 2) hL2)
  have hn17m : n % 17 = 1 := by obtain ⟨t, ht⟩ := h17n1; omega
  have hnot17n : ¬ (17 ∣ n) := by omega
  have h17lcm : 17 ∣ m.primeFactors.lcm (fun r => (r - 1) / 2) := by rwa [← hL]
  obtain ⟨r, hrm, h17r⟩ := exists_mem_dvd_of_prime_dvd_lcm (by decide : Nat.Prime 17) h17lcm
  have hr204 : r % 204 = 35 := by
    obtain ⟨t, ht⟩ := h17r
    rcases hprimes r (hm_sub hrm) with rfl | h11 | h23 | h47 | h59 <;> omega
  exact ⟨hn17m, hnot17n, r, hrm, hr204⟩

private lemma of_not_seventeen_dvd_L {n m L : ℕ}
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (hnot17L : ¬ (17 ∣ L)) : ∀ r ∈ m.primeFactors, r % 17 ≠ 1 := by
  intro r hrm h17
  apply hnot17L
  rw [hL]
  have h17r : 17 ∣ (r - 1) / 2 := by
    have hro : r % 2 = 1 := by rcases hprimes r (hm_sub hrm) with rfl | h11 | h23 | h47 | h59 <;> omega
    exact ⟨(r - 1) / 34, by omega⟩
  exact dvd_trans h17r (Finset.dvd_lcm hrm)

def H1 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  Squarefree n → n % 180 = 111 → P.card % 8 = 1 → 10 ^ 1200000 ≤ P.card →
  (∀ p ∈ P, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  n % 27 = (9 * (P.card + 7) + 3) % 27 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q)
    let D := ∑ r ∈ m.primeFactors, m / r
    let A := m - D % m
    let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
    A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧
    m % 12 = 3 ∧ ¬ (9 ∣ m) ∧
    ((m % 8 = 7 ∧ A % 48 = 17) ∨ (m % 8 = 3 ∧ A % 48 = 41)) ∧
    Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
    p < A ^ 2 ∧ m < A ^ 3 ∧ 16 * q < m ∧ m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
    7 * 10 ^ 1200000 < L ∧ 210 * 10 ^ 1200000 < p ∧ 7 * 10 ^ 800000 < A ∧ 49 * 10 ^ 2000000 < q ∧ 367 * 10 ^ 2400000 < m ∧
    15 * q ^ 2 < m * p ∧ 15 * n ^ 2 < 8 * A ^ 15 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
    10 ^ (P.card - 1) < n ∧ 10 ^ L.primeFactors.card < L ∧ 2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
    (15333 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
    30 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ 5 ∣ L ∧ ¬ (7 ∣ L) ∧ ¬ (11 ∣ L) ∧
    (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1 ∧ r % 11 ≠ 1) ∧
    13 ∣ L ∧ 17 ∣ L ∧ ¬ (13 ∣ n) ∧ ¬ (17 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 156 = 131) ∧ (∃ r ∈ m.primeFactors, r % 204 = 35) ∧ 42 * 10 ^ 7 ≤ L.primeFactors.card ∧ P.card - 2 ≤ L.divisors.card ∧
    (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧ 30 * L < p ∧ A * L < q ∧
    2 * m * L ≤ p * q ∧ 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2 ∧ 15 * L ^ 2 < 2 * A ^ 3) →
  False

def H2 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  Squarefree n → n % 180 = 111 → P.card % 8 = 1 → 10 ^ 1200000 ≤ P.card →
  (∀ p ∈ P, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  n % 27 = (9 * (P.card + 7) + 3) % 27 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q)
    let D := ∑ r ∈ m.primeFactors, m / r
    let A := m - D % m
    let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
    A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧
    m % 12 = 3 ∧ ¬ (9 ∣ m) ∧
    ((m % 8 = 7 ∧ A % 48 = 17) ∨ (m % 8 = 3 ∧ A % 48 = 41)) ∧
    Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
    p < A ^ 2 ∧ m < A ^ 3 ∧ 16 * q < m ∧ m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
    7 * 10 ^ 1200000 < L ∧ 210 * 10 ^ 1200000 < p ∧ 7 * 10 ^ 800000 < A ∧ 49 * 10 ^ 2000000 < q ∧ 367 * 10 ^ 2400000 < m ∧
    15 * q ^ 2 < m * p ∧ 15 * n ^ 2 < 8 * A ^ 15 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
    10 ^ (P.card - 1) < n ∧ 10 ^ L.primeFactors.card < L ∧ 2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
    (15333 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
    30 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ 5 ∣ L ∧ ¬ (7 ∣ L) ∧ ¬ (11 ∣ L) ∧
    (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1 ∧ r % 11 ≠ 1) ∧
    13 ∣ L ∧ ¬ (17 ∣ L) ∧ ¬ (13 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 156 = 131) ∧ (∀ r ∈ m.primeFactors, r % 17 ≠ 1) ∧ 67 * 10 ^ 7 ≤ L.primeFactors.card ∧ P.card - 2 ≤ L.divisors.card ∧
    (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧ 30 * L < p ∧ A * L < q ∧
    2 * m * L ≤ p * q ∧ 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2 ∧ 15 * L ^ 2 < 2 * A ^ 3) →
  False

def H3 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  Squarefree n → n % 180 = 111 → P.card % 8 = 1 → 10 ^ 1200000 ≤ P.card →
  (∀ p ∈ P, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  n % 27 = (9 * (P.card + 7) + 3) % 27 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q)
    let D := ∑ r ∈ m.primeFactors, m / r
    let A := m - D % m
    let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
    A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧
    m % 12 = 3 ∧ ¬ (9 ∣ m) ∧
    ((m % 8 = 7 ∧ A % 48 = 17) ∨ (m % 8 = 3 ∧ A % 48 = 41)) ∧
    Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
    p < A ^ 2 ∧ m < A ^ 3 ∧ 16 * q < m ∧ m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
    7 * 10 ^ 1200000 < L ∧ 210 * 10 ^ 1200000 < p ∧ 7 * 10 ^ 800000 < A ∧ 49 * 10 ^ 2000000 < q ∧ 367 * 10 ^ 2400000 < m ∧
    15 * q ^ 2 < m * p ∧ 15 * n ^ 2 < 8 * A ^ 15 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
    10 ^ (P.card - 1) < n ∧ 10 ^ L.primeFactors.card < L ∧ 2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
    (15333 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
    30 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ 5 ∣ L ∧ ¬ (7 ∣ L) ∧ ¬ (11 ∣ L) ∧
    (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1 ∧ r % 11 ≠ 1) ∧
    ¬ (13 ∣ L) ∧ 17 ∣ L ∧ ¬ (17 ∣ n) ∧ (∀ r ∈ m.primeFactors, r % 13 ≠ 1) ∧ (∃ r ∈ m.primeFactors, r % 204 = 35) ∧ 84 * 10 ^ 7 ≤ L.primeFactors.card ∧ P.card - 2 ≤ L.divisors.card ∧
    (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧ 30 * L < p ∧ A * L < q ∧
    2 * m * L ≤ p * q ∧ 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2 ∧ 15 * L ^ 2 < 2 * A ^ 3) →
  False

def H4 : Prop :=
  ∀ n : ℕ, let P := n.primeFactors;
  Squarefree n → n % 180 = 111 → P.card % 8 = 1 → 10 ^ 1200000 ≤ P.card →
  (∀ p ∈ P, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
  (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
  (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
  n % 27 = (9 * (P.card + 7) + 3) % 27 →
  ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
  (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
    let m := n / (p * q)
    let D := ∑ r ∈ m.primeFactors, m / r
    let A := m - D % m
    let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
    A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧
    m % 12 = 3 ∧ ¬ (9 ∣ m) ∧
    ((m % 8 = 7 ∧ A % 48 = 17) ∨ (m % 8 = 3 ∧ A % 48 = 41)) ∧
    Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
    p < A ^ 2 ∧ m < A ^ 3 ∧ 16 * q < m ∧ m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
    7 * 10 ^ 1200000 < L ∧ 210 * 10 ^ 1200000 < p ∧ 7 * 10 ^ 800000 < A ∧ 49 * 10 ^ 2000000 < q ∧ 367 * 10 ^ 2400000 < m ∧
    15 * q ^ 2 < m * p ∧ 15 * n ^ 2 < 8 * A ^ 15 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
    10 ^ (P.card - 1) < n ∧ 10 ^ L.primeFactors.card < L ∧ 2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
    (15333 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
    ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
    30 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ 5 ∣ L ∧ ¬ (7 ∣ L) ∧ ¬ (11 ∣ L) ∧
    (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1 ∧ r % 11 ≠ 1) ∧
    ¬ (13 ∣ L) ∧ ¬ (17 ∣ L) ∧ (∀ r ∈ m.primeFactors, r % 13 ≠ 1 ∧ r % 17 ≠ 1) ∧ 13 * 10 ^ 8 ≤ L.primeFactors.card ∧ P.card - 2 ≤ L.divisors.card ∧
    (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧ 30 * L < p ∧ A * L < q ∧
    2 * m * L ≤ p * q ∧ 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2 ∧ 15 * L ^ 2 < 2 * A ^ 3) →
  False

/- ## Section 6: assembly -/

lemma main_core {n p q m D A L : ℕ}
    (hm : m = n / (p * q)) (hD : D = ∑ r ∈ m.primeFactors, m / r)
    (hA : A = m - D % m) (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hsqf : Squarefree n) (hn_mod : n % 180 = 111) (hcard8 : n.primeFactors.card % 8 = 1) (hcardE : 10 ^ 1200000 ≤ n.primeFactors.card)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (hdvd : ∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1))
    (hnodiv : ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1)))
    (hn27 : n % 27 = (9 * (n.primeFactors.card + 7) + 3) % 27)
    (hsum8 : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = 8)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p < q)
    (hqmax : ∀ r ∈ n.primeFactors, r ≤ q) (hpmax : ∀ r ∈ n.primeFactors.erase q, r ≤ p)
    (hbal : A * (p * q) + 1 = m * (p + q)) (hDA : D + A = 8 * m)
    (hm12 : m % 12 = 3) (hn9m : ¬ (9 ∣ m))
    (hmod48 : (m % 8 = 7 ∧ A % 48 = 17) ∨ (m % 8 = 3 ∧ A % 48 = 41))
    (hcop_Am : Nat.Coprime A m) (hcop_m2L : Nat.Coprime m (2 * L))
    (hpA : p < A ^ 2) (hmA : m < A ^ 3) (h16 : 16 * q < m)
    (hmAp : m < A * p) (hAp2m : A * p < 2 * m) (h2mAq : 2 * m < A * q)
    (hL_lo : 7 * 10 ^ 1200000 < L) (hp_lo : 210 * 10 ^ 1200000 < p) (hA_lo : 7 * 10 ^ 800000 < A) (hq_lo : 49 * 10 ^ 2000000 < q) (hm_lo : 367 * 10 ^ 2400000 < m)
    (h15q : 15 * q ^ 2 < m * p) (h15n : 15 * n ^ 2 < 8 * A ^ 15)
    (hprod_eq : (A * p - m) * (A * q - m) = m ^ 2 - A)
    (hpow : 10 ^ (n.primeFactors.card - 1) < n) (hL_pow : 10 ^ L.primeFactors.card < L)
    (hL2 : 2 * L ∣ n - 1) (hnot2 : ¬ (2 ∣ L)) (hL3 : ¬ (3 ∣ L))
    (hsumQ : (15333 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)))
    (hLint : (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)))
    (hqp : 30 * A * ((q - p) / 2) ^ 2 < m ^ 2) (h5L : 5 ∣ L) (h7L : ¬ (7 ∣ L)) (h11L : ¬ (11 ∣ L))
    (hwit1 : ∃ r ∈ m.primeFactors, r % 60 = 11) (hwit2 : ∀ r ∈ m.primeFactors, r % 7 ≠ 1 ∧ r % 11 ≠ 1)
    (hdiv_card : n.primeFactors.card - 2 ≤ L.divisors.card)
    (hr_le : ∀ r ∈ m.primeFactors, r ≤ 2 * L + 1)
    (h30L : 30 * L < p) (hALq : A * L < q) (h2mL : 2 * m * L ≤ p * q)
    (h15AL : 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2) (h15LA : 15 * L ^ 2 < 2 * A ^ 3)
    (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) : False := by
  have hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p := by
    rw [hm]; exact (cofactor_pf_eq hsqf hp hq hpq).1
  have hm_sub : m.primeFactors ⊆ n.primeFactors := fun r hr => by
    rw [hm_pf_eq] at hr
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hL0 : L ≠ 0 := fun h0 => hnot2 (by rw [h0]; exact dvd_zero 2)
  have hsumR : (15333 : ℝ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℝ)) := by
    have hcast : (((15333 : ℚ) / 500 : ℚ) : ℝ) < ((∑ d ∈ L.divisors, (1 / (d : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hsumQ
    simpa using hcast
  have hprod : (15333 : ℝ) / 500 < ∏ l ∈ L.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) :=
    lt_of_lt_of_le hsumR (sum_divisors_inv_le_prod_primeFactors L hL0)
  let P_no5 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  let P_all : Finset ℕ := insert 5 P_no5
  have hP_all_2 : ∀ x ∈ P_all, 2 ≤ x := by decide
  have hsm_all : L.primeFactors.filter (fun r => r ≤ 100) ⊆ P_all := sm_primeFactors_sub_P_all hnot2 hL3
  have hprod_all : ∏ r ∈ P_all, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (2770454 : ℝ) / 1000000 := by
    have h5not : (5 : ℕ) ∉ P_no5 := by decide
    rw [Finset.prod_insert h5not]
    have hfull : ∏ r ∈ P_no5, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (2216363 : ℝ) / 1000000 := prod_5_97_data.2
    have h5v : ((5 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) - 1) = (5 : ℝ) / 4 := by norm_num
    rw [h5v]; linarith only [hfull]
  let P_no7 := P_all.erase 7
  have hP_no7_2 : ∀ x ∈ P_no7, 2 ≤ x := fun x hx => hP_all_2 x (Finset.mem_of_mem_erase hx)
  have hsm_no7 : L.primeFactors.filter (fun r => r ≤ 100) ⊆ P_no7 := fun r hr =>
    Finset.mem_erase.mpr ⟨fun h => h7L (h ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1), hsm_all hr⟩
  have hprod_no7 : ∏ r ∈ P_no7, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (2374675 : ℝ) / 1000000 := by
    have h7m : 7 ∈ P_all := by decide
    have hsplit : ((7 : ℕ) : ℝ) / (((7 : ℕ) : ℝ) - 1) * ∏ r ∈ P_no7, ((r : ℝ) / ((r : ℝ) - 1)) =
        ∏ r ∈ P_all, ((r : ℝ) / ((r : ℝ) - 1)) := Finset.mul_prod_erase P_all (fun r : ℕ => (r : ℝ) / ((r : ℝ) - 1)) h7m
    have hprev := hprod_all; rw [← hsplit] at hprev
    have h7v : ((7 : ℕ) : ℝ) / (((7 : ℕ) : ℝ) - 1) = (7 : ℝ) / 6 := by norm_num
    rw [h7v] at hprev; linarith only [hprev]
  let P_base := P_no7.erase 11
  have hP_base_2 : ∀ x ∈ P_base, 2 ≤ x := fun x hx => hP_no7_2 x (Finset.mem_of_mem_erase hx)
  have hsm_base : L.primeFactors.filter (fun r => r ≤ 100) ⊆ P_base := fun r hr =>
    Finset.mem_erase.mpr ⟨fun h => h11L (h ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1), hsm_no7 hr⟩
  have hprod_base : ∏ r ∈ P_base, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (2158796 : ℝ) / 1000000 := by
    have h11m : 11 ∈ P_no7 := by decide
    have hsplit : ((11 : ℕ) : ℝ) / (((11 : ℕ) : ℝ) - 1) * ∏ r ∈ P_base, ((r : ℝ) / ((r : ℝ) - 1)) =
        ∏ r ∈ P_no7, ((r : ℝ) / ((r : ℝ) - 1)) := Finset.mul_prod_erase P_no7 (fun r : ℕ => (r : ℝ) / ((r : ℝ) - 1)) h11m
    have hprev := hprod_no7; rw [← hsplit] at hprev
    have h11v : ((11 : ℕ) : ℝ) / (((11 : ℕ) : ℝ) - 1) = (11 : ℝ) / 10 := by norm_num
    rw [h11v] at hprev; linarith only [hprev]
  by_cases h13L : 13 ∣ L
  · obtain ⟨_, hnot13n, hex156⟩ := of_thirteen_dvd_L hsqf.ne_zero hL hL2 hm_sub hprimes h13L
    by_cases h17L : 17 ∣ L
    · obtain ⟨_, hnot17n, hex204⟩ := of_seventeen_dvd_L hsqf.ne_zero hL hL2 hm_sub hprimes h17L
      have hL_card : 42 * 10 ^ 7 ≤ L.primeFactors.card :=
        L_card_ge_flex 2158796 15333 (42 * 10 ^ 7) 420001226 47 7 45 17 P_base
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hP_base_2 hprod_base (by norm_num) (by norm_num) (by norm_num) hsm_base hprod
      subst hL hA hD hm
      exact h1 n hsqf hn_mod hcard8 hcardE hprimes hdvd hnodiv hn27 hsum8
        ⟨p, q, hp, hq, hpq, hqmax, hpmax, hbal, hDA, hm12, hn9m, hmod48,
          hcop_Am, hcop_m2L, hpA, hmA, h16, hmAp, hAp2m, h2mAq, hL_lo, hp_lo, hA_lo, hq_lo, hm_lo,
          h15q, h15n, hprod_eq, hpow, hL_pow, hL2, hnot2, hL3, hsumQ, hLint,
          hqp, h5L, h7L, h11L, hwit1, hwit2, h13L, h17L, hnot13n, hnot17n, hex156, hex204,
          hL_card, hdiv_card, hr_le, h30L, hALq, h2mL, h15AL, h15LA⟩
    · have hno17m := of_not_seventeen_dvd_L hL hm_sub hprimes h17L
      let P_no17 := P_base.erase 17
      have hP_no17_2 : ∀ x ∈ P_no17, 2 ≤ x := fun x hx => hP_base_2 x (Finset.mem_of_mem_erase hx)
      have hsm_no17 : L.primeFactors.filter (fun r => r ≤ 100) ⊆ P_no17 := fun r hr =>
        Finset.mem_erase.mpr ⟨fun h => h17L (h ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1), hsm_base hr⟩
      have hprod_no17 : ∏ r ∈ P_no17, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (2031808 : ℝ) / 1000000 := by
        have h17m : 17 ∈ P_base := by decide
        have hsplit : ((17 : ℕ) : ℝ) / (((17 : ℕ) : ℝ) - 1) * ∏ r ∈ P_no17, ((r : ℝ) / ((r : ℝ) - 1)) =
            ∏ r ∈ P_base, ((r : ℝ) / ((r : ℝ) - 1)) :=
          Finset.mul_prod_erase P_base (fun r : ℕ => (r : ℝ) / ((r : ℝ) - 1)) h17m
        have hprev := hprod_base; rw [← hsplit] at hprev
        have h17v : ((17 : ℕ) : ℝ) / (((17 : ℕ) : ℝ) - 1) = (17 : ℝ) / 16 := by norm_num
        rw [h17v] at hprev; linarith only [hprev]
      have hL_card : 67 * 10 ^ 7 ≤ L.primeFactors.card :=
        L_card_ge_flex 2031808 15333 (67 * 10 ^ 7) 670001226 36 5 46 17 P_no17
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hP_no17_2 hprod_no17 (by norm_num) (by norm_num) (by norm_num) hsm_no17 hprod
      subst hL hA hD hm
      exact h2 n hsqf hn_mod hcard8 hcardE hprimes hdvd hnodiv hn27 hsum8
        ⟨p, q, hp, hq, hpq, hqmax, hpmax, hbal, hDA, hm12, hn9m, hmod48,
          hcop_Am, hcop_m2L, hpA, hmA, h16, hmAp, hAp2m, h2mAq, hL_lo, hp_lo, hA_lo, hq_lo, hm_lo,
          h15q, h15n, hprod_eq, hpow, hL_pow, hL2, hnot2, hL3, hsumQ, hLint,
          hqp, h5L, h7L, h11L, hwit1, hwit2, h13L, h17L, hnot13n, hex156, hno17m,
          hL_card, hdiv_card, hr_le, h30L, hALq, h2mL, h15AL, h15LA⟩
  · have hno13m := of_not_thirteen_dvd_L hL hm_sub hprimes h13L
    let P_no13 := P_base.erase 13
    have hP_no13_2 : ∀ x ∈ P_no13, 2 ≤ x := fun x hx => hP_base_2 x (Finset.mem_of_mem_erase hx)
    have hsm_no13 : L.primeFactors.filter (fun r => r ≤ 100) ⊆ P_no13 := fun r hr =>
      Finset.mem_erase.mpr ⟨fun h => h13L (h ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1), hsm_base hr⟩
    have hprod_no13 : ∏ r ∈ P_no13, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (1992735 : ℝ) / 1000000 := by
      have h13m : 13 ∈ P_base := by decide
      have hsplit : ((13 : ℕ) : ℝ) / (((13 : ℕ) : ℝ) - 1) * ∏ r ∈ P_no13, ((r : ℝ) / ((r : ℝ) - 1)) =
          ∏ r ∈ P_base, ((r : ℝ) / ((r : ℝ) - 1)) :=
        Finset.mul_prod_erase P_base (fun r : ℕ => (r : ℝ) / ((r : ℝ) - 1)) h13m
      have hprev := hprod_base; rw [← hsplit] at hprev
      have h13v : ((13 : ℕ) : ℝ) / (((13 : ℕ) : ℝ) - 1) = (13 : ℝ) / 12 := by norm_num
      rw [h13v] at hprev; linarith only [hprev]
    by_cases h17L : 17 ∣ L
    · obtain ⟨_, hnot17n, hex204⟩ := of_seventeen_dvd_L hsqf.ne_zero hL hL2 hm_sub hprimes h17L
      have hL_card : 84 * 10 ^ 7 ≤ L.primeFactors.card :=
        L_card_ge_flex 1992735 15333 (84 * 10 ^ 7) 840001226 37 5 41 15 P_no13
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hP_no13_2 hprod_no13 (by norm_num) (by norm_num) (by norm_num) hsm_no13 hprod
      subst hL hA hD hm
      exact h3 n hsqf hn_mod hcard8 hcardE hprimes hdvd hnodiv hn27 hsum8
        ⟨p, q, hp, hq, hpq, hqmax, hpmax, hbal, hDA, hm12, hn9m, hmod48,
          hcop_Am, hcop_m2L, hpA, hmA, h16, hmAp, hAp2m, h2mAq, hL_lo, hp_lo, hA_lo, hq_lo, hm_lo,
          h15q, h15n, hprod_eq, hpow, hL_pow, hL2, hnot2, hL3, hsumQ, hLint,
          hqp, h5L, h7L, h11L, hwit1, hwit2, h13L, h17L, hnot17n, hno13m, hex204,
          hL_card, hdiv_card, hr_le, h30L, hALq, h2mL, h15AL, h15LA⟩
    · have hno17m := of_not_seventeen_dvd_L hL hm_sub hprimes h17L
      let P_no13_17 := P_no13.erase 17
      have hP_no13_17_2 : ∀ x ∈ P_no13_17, 2 ≤ x := fun x hx => hP_no13_2 x (Finset.mem_of_mem_erase hx)
      have hsm_no13_17 : L.primeFactors.filter (fun r => r ≤ 100) ⊆ P_no13_17 := fun r hr =>
        Finset.mem_erase.mpr ⟨fun h => h17L (h ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1), hsm_no13 hr⟩
      have hprod_no13_17 : ∏ r ∈ P_no13_17, ((r : ℝ) / ((r : ℝ) - 1)) ≤ (1875516 : ℝ) / 1000000 := by
        have h17m : 17 ∈ P_no13 := by decide
        have hsplit : ((17 : ℕ) : ℝ) / (((17 : ℕ) : ℝ) - 1) * ∏ r ∈ P_no13_17, ((r : ℝ) / ((r : ℝ) - 1)) =
            ∏ r ∈ P_no13, ((r : ℝ) / ((r : ℝ) - 1)) :=
          Finset.mul_prod_erase P_no13 (fun r : ℕ => (r : ℝ) / ((r : ℝ) - 1)) h17m
        have hprev := hprod_no13; rw [← hsplit] at hprev
        have h17v : ((17 : ℕ) : ℝ) / (((17 : ℕ) : ℝ) - 1) = (17 : ℝ) / 16 := by norm_num
        rw [h17v] at hprev; linarith only [hprev]
      have hL_card : 13 * 10 ^ 8 ≤ L.primeFactors.card :=
        L_card_ge_flex 1875516 15333 (13 * 10 ^ 8) 1300001226 55 7 39 14 P_no13_17
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hP_no13_17_2 hprod_no13_17 (by norm_num) (by norm_num) (by norm_num) hsm_no13_17 hprod
      have hno13_17m : ∀ r ∈ m.primeFactors, r % 13 ≠ 1 ∧ r % 17 ≠ 1 := fun r hr => ⟨hno13m r hr, hno17m r hr⟩
      subst hL hA hD hm
      exact h4 n hsqf hn_mod hcard8 hcardE hprimes hdvd hnodiv hn27 hsum8
        ⟨p, q, hp, hq, hpq, hqmax, hpmax, hbal, hDA, hm12, hn9m, hmod48,
          hcop_Am, hcop_m2L, hpA, hmA, h16, hmAp, hAp2m, h2mAq, hL_lo, hp_lo, hA_lo, hq_lo, hm_lo,
          h15q, h15n, hprod_eq, hpow, hL_pow, hL2, hnot2, hL3, hsumQ, hLint,
          hqp, h5L, h7L, h11L, hwit1, hwit2, h13L, h17L, hno13_17m,
          hL_card, hdiv_card, hr_le, h30L, hALq, h2mL, h15AL, h15LA⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n
  dsimp only [OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H3_R1_H3_R1_H2_R1.H4]
  intro hsqf hn_mod hcard8 hcardE hprimes hdvd hnodiv hn27 hsum8 hex
  obtain ⟨p, q, hp, hq, hpq, hqmax, hpmax, hbody⟩ := hex
  obtain ⟨hbal, hDA, hm12, hn9m, _hu4, _hv4, hmod48, hcop_Am, hcop_m2L, hpA, hmA, h16,
    hmAp, hAp2m, h2mAq, hL_lo, hp_lo, hA_lo, hq_lo, hm_lo, h15q, _h15Aq, h15n, hprod_eq, _hu_lo,
    hpow, hL_pow, hL2, hnot2, hL3, hsumQ, hLint, hqp, h5L, h7L, h11L, hwit1, hwit2,
    _hLcard_old, hdiv_card, hr_le, h30L, hALq, h2mL, h15AL, h15LA⟩ := hbody
  exact main_core rfl rfl rfl rfl hsqf hn_mod hcard8 hcardE hprimes hdvd hnodiv hn27 hsum8
    hp hq hpq hqmax hpmax hbal hDA hm12 hn9m hmod48 hcop_Am hcop_m2L hpA hmA h16
    hmAp hAp2m h2mAq hL_lo hp_lo hA_lo hq_lo hm_lo h15q h15n hprod_eq hpow hL_pow
    hL2 hnot2 hL3 hsumQ hLint hqp h5L h7L h11L hwit1 hwit2
    hdiv_card hr_le h30L hALq h2mL h15AL h15LA h1 h2 h3 h4

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
