import OMAReductions.R_oeis_a098058_R1_H2_R1_H2_R1

open scoped BigOperators

namespace OEISA098058H2

/-! ### Section 1: Basic Squarefree, Prime-Factor, and Divisor Identities -/

private lemma prod_primeFactors_of_squarefree {r : ℕ} (hr : Squarefree r) :
    ∏ q ∈ r.primeFactors, q = r := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hfact := Nat.prod_factorization_pow_eq_self hr0
  conv_rhs => rw [← hfact, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdvd : q ∣ r := Nat.dvd_of_mem_primeFactors hq
  have hle : r.factorization q ≤ 1 := by
    by_contra hgt
    have hsq : q * q ∣ r := by
      have h2 : q ^ 2 ∣ r := (hqp.pow_dvd_iff_le_factorization hr0).mpr (by omega)
      simpa [sq] using h2
    have hq1 := Nat.isUnit_iff.mp (hr q hsq)
    have hq2 := hqp.two_le
    omega
  have hge : 1 ≤ r.factorization q := (hqp.dvd_iff_one_le_factorization hr0).mp hdvd
  have heq : r.factorization q = 1 := by omega
  rw [heq, pow_one]

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq_not_mem ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq_not_mem]
    have hcop : q.Coprime (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hq (hS' p hp)).mpr (fun heq => hq_not_mem (heq ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, ih hS'⟩

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq_not_mem ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hprod_ne : ∏ p ∈ S, p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hS' p hp).ne_zero
    rw [Finset.prod_insert hq_not_mem, Nat.primeFactors_mul hq.ne_zero hprod_ne,
      hq.primeFactors, ih hS']
    ext x; simp

private lemma coprime_div_of_squarefree {e a : ℕ} (he : Squarefree e) (ha : a ∣ e) :
    a.Coprime (e / a) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let g := a.gcd (e / a)
  have hgsq : g * g ∣ e := by
    rw [← Nat.mul_div_cancel' ha]
    exact mul_dvd_mul (Nat.gcd_dvd_left a (e / a)) (Nat.gcd_dvd_right a (e / a))
  exact hne (Nat.isUnit_iff.mp (he g hgsq))

private lemma sum_divisors_prod_primeFactors {d : ℕ} (hd : Squarefree d) (f : ℕ → ℝ) :
    ∑ k ∈ d.divisors, ∏ p ∈ k.primeFactors, f p = ∏ p ∈ d.primeFactors, (1 + f p) := by
  have hpow : ∏ p ∈ d.primeFactors, (1 + f p) =
      ∑ T ∈ d.primeFactors.powerset, ∏ p ∈ T, f p := by
    rw [Finset.prod_one_add]
  rw [hpow]
  refine Finset.sum_bij (fun k _ => k.primeFactors) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hk) hd.ne_zero
  · intro k₁ hk₁ k₂ hk₂ heq
    have hsf1 : Squarefree k₁ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hk₁)
    have hsf2 : Squarefree k₂ := hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hk₂)
    rw [← prod_primeFactors_of_squarefree hsf1, ← prod_primeFactors_of_squarefree hsf2, heq]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT hp)
    let k := ∏ p ∈ T, p
    have hk_pf : k.primeFactors = T := primeFactors_prod_primes hTprime
    have hk_dvd : k ∣ d := by
      rw [← prod_primeFactors_of_squarefree hd]
      exact Finset.prod_dvd_prod_of_subset T d.primeFactors id hT
    exact ⟨k, Nat.mem_divisors.mpr ⟨hk_dvd, hd.ne_zero⟩, hk_pf⟩
  · intro _ _; rfl

private lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Finset.mem_union, Nat.mem_primeFactors, ne_eq, Nat.lcm_eq_zero_iff]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    by_cases h1 : p ∣ a
    · exact Or.inl ⟨hp, h1, ha⟩
    · right
      refine ⟨hp, ?_, hb⟩
      have hmul : p ∣ a * b := hdvd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
      exact (hp.dvd_mul.mp hmul).resolve_left h1
  · rintro (⟨hp, hdvd, _⟩ | ⟨hp, hdvd, _⟩)
    · exact ⟨hp, hdvd.trans (Nat.dvd_lcm_left a b), by push Not; exact ⟨ha, hb⟩⟩
    · exact ⟨hp, hdvd.trans (Nat.dvd_lcm_right a b), by push Not; exact ⟨ha, hb⟩⟩

private lemma primeFactors_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  simp only [Finset.mem_inter, Nat.mem_primeFactors, ne_eq]
  have hg0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨⟨hp, hdvd.trans (Nat.gcd_dvd_left a b), ha⟩, ⟨hp, hdvd.trans (Nat.gcd_dvd_right a b), hb⟩⟩
  · rintro ⟨⟨hp, h1, _⟩, ⟨_, h2, _⟩⟩
    exact ⟨hp, Nat.dvd_gcd h1 h2, hg0⟩

/-! ### Section 2: General `r`-Tuple Selberg Sieve Engine -/

private def sieveSet (P₀ z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p)

private noncomputable def hVal (r d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (r : ℝ) / (p : ℝ)

private noncomputable def gVal (r d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (r : ℝ) / ((p : ℝ) - (r : ℝ))

private noncomputable def selbergS (P₀ r z : ℕ) : ℝ :=
  ∑ d ∈ sieveSet P₀ z, gVal r d

private lemma one_mem_sieveSet {P₀ z : ℕ} (hz : 1 ≤ z) : 1 ∈ sieveSet P₀ z := by
  simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_rfl, hz⟩, squarefree_one, by simp⟩

private lemma mem_sieveSet_of_dvd {P₀ z d k : ℕ} (hd : d ∈ sieveSet P₀ z) (hk : k ∣ d) :
    k ∈ sieveSet P₀ z := by
  simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
  have hk0 : k ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hk; omega
  have hk_le : k ≤ z := (Nat.le_of_dvd (by omega) hk).trans hd.1.2
  refine ⟨⟨Nat.pos_of_ne_zero hk0, hk_le⟩, hd.2.1.squarefree_of_dvd hk, fun p hp => ?_⟩
  exact hd.2.2 p (Nat.primeFactors_mono hk (by omega) hp)

private lemma hVal_pos {P₀ r d : ℕ} (hr : 1 ≤ r) (hd : ∀ p ∈ d.primeFactors, P₀ < p)
    (hP : r ≤ P₀) : 0 < hVal r d := by
  unfold hVal
  refine Finset.prod_pos fun p hp => ?_
  have h1 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h2 : (0 : ℝ) < (p : ℝ) := by
    have := hd p hp
    exact_mod_cast (show 0 < p by omega)
  exact div_pos h1 h2

private lemma gVal_pos {P₀ r d : ℕ} (hr : 1 ≤ r) (hd : ∀ p ∈ d.primeFactors, P₀ < p)
    (hP : r ≤ P₀) : 0 < gVal r d := by
  unfold gVal
  refine Finset.prod_pos fun p hp => ?_
  have h1 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlt : r < p := lt_of_le_of_lt hP (hd p hp)
  have h2 : (0 : ℝ) < (p : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (p : ℝ) := by exact_mod_cast hlt
    linarith
  exact div_pos h1 h2

private lemma selbergS_pos {P₀ r z : ℕ} (hr : 1 ≤ r) (hP : r ≤ P₀) (hz : 1 ≤ z) :
    0 < selbergS P₀ r z := by
  have h1 : (1 : ℝ) ≤ selbergS P₀ r z := by
    have hmem := one_mem_sieveSet (P₀ := P₀) hz
    calc (1 : ℝ) = gVal r 1 := by simp [gVal]
      _ ≤ ∑ d ∈ sieveSet P₀ z, gVal r d :=
          Finset.single_le_sum (f := gVal r) (fun d hd =>
            (gVal_pos hr (Finset.mem_filter.mp hd).2.2 hP).le) hmem
  linarith

private lemma gVal_mul_of_coprime {r a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    gVal r (a * b) = gVal r a * gVal r b := by
  unfold gVal
  rw [Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hpdvd : p ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
  rw [hcop.gcd_eq_one] at hpdvd
  exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one hpdvd

private lemma hVal_lcm_mul_gcd {r a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hVal r (Nat.lcm a b) * hVal r (Nat.gcd a b) = hVal r a * hVal r b := by
  unfold hVal
  rw [primeFactors_lcm ha hb, primeFactors_gcd ha hb]
  exact Finset.prod_union_inter

private lemma inv_hVal_eq_sum_inv_gVal {P₀ r d : ℕ} (hr : 1 ≤ r) (_hP : r ≤ P₀)
    (hd_sf : Squarefree d) (_hd_P : ∀ p ∈ d.primeFactors, P₀ < p) :
    1 / hVal r d = ∑ k ∈ d.divisors, 1 / gVal r k := by
  have h1 : ∀ k ∈ d.divisors, 1 / gVal r k = ∏ p ∈ k.primeFactors, ((p : ℝ) - (r : ℝ)) / (r : ℝ) := by
    intro k hk
    unfold gVal
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => by rw [inv_div]
  rw [Finset.sum_congr rfl h1, sum_divisors_prod_primeFactors hd_sf]
  unfold hVal
  rw [one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_div]
  field_simp [hr0]
  ring

private lemma gVal_div_hVal_eq_sum_gVal {P₀ r d : ℕ} (hr : 1 ≤ r) (hP : r ≤ P₀)
    (hd_sf : Squarefree d) (hd_P : ∀ p ∈ d.primeFactors, P₀ < p) :
    gVal r d / hVal r d = ∑ a ∈ d.divisors, gVal r a := by
  have hsum := sum_divisors_prod_primeFactors hd_sf (fun p => (r : ℝ) / ((p : ℝ) - (r : ℝ)))
  change ∑ a ∈ d.divisors, gVal r a = ∏ p ∈ d.primeFactors, (1 + (r : ℝ) / ((p : ℝ) - (r : ℝ))) at hsum
  rw [hsum]
  unfold gVal hVal
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlt : r < p := lt_of_le_of_lt hP (hd_P p hp)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpr0 : (p : ℝ) - (r : ℝ) ≠ 0 := by
    have : (r : ℝ) < (p : ℝ) := by exact_mod_cast hlt
    linarith
  field_simp [hr0, hp0, hpr0]
  ring

private noncomputable def selbergY (P₀ r z k : ℕ) : ℝ :=
  if k ∈ sieveSet P₀ z then
    (ArithmeticFunction.moebius k : ℝ) * gVal r k / selbergS P₀ r z
  else 0

private noncomputable def selbergLam (P₀ r z e : ℕ) : ℝ :=
  (1 / hVal r e) * ∑ m ∈ (sieveSet P₀ z).filter (fun m => e ∣ m),
    (ArithmeticFunction.moebius (m / e) : ℝ) * selbergY P₀ r z m

private lemma selbergLam_one (P₀ r z : ℕ) (hr : 1 ≤ r) (hP : r ≤ P₀) (hz : 1 ≤ z) :
    selbergLam P₀ r z 1 = 1 := by
  have hS : selbergS P₀ r z ≠ 0 := (selbergS_pos hr hP hz).ne'
  unfold selbergLam
  simp only [hVal, Nat.primeFactors_one, Finset.prod_empty, div_one, one_mul,
    one_dvd, Finset.filter_true, Nat.div_one]
  have hterm : ∀ m ∈ sieveSet P₀ z,
      (ArithmeticFunction.moebius m : ℝ) * selbergY P₀ r z m =
        gVal r m / selbergS P₀ r z := by
    intro m hm
    have hsf : Squarefree m := (Finset.mem_filter.mp hm).2.1
    have hmu2 : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
    simp only [selbergY, hm, ite_true]
    have h1 : (ArithmeticFunction.moebius m : ℝ) *
        ((ArithmeticFunction.moebius m : ℝ) * gVal r m / selbergS P₀ r z) =
        ((ArithmeticFunction.moebius m : ℝ) ^ 2) * gVal r m / selbergS P₀ r z := by ring
    rw [h1, hmu2, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  exact div_self hS

private lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ m.divisors, (ArithmeticFunction.moebius t : ℝ) = if m = 1 then 1 else 0 := by
  have hint : ∑ t ∈ m.divisors, (ArithmeticFunction.moebius t : ℤ) = if m = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h
    rw [← h]
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
      ArithmeticFunction.moebius x * ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htdvd : t ∣ m := Nat.dvd_of_mem_divisors ht
    have hdiv_ne : m / t ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' htdvd
      rw [h0, mul_zero] at this
      omega
    simp [hdiv_ne]
  have hcast : ((∑ t ∈ m.divisors, (ArithmeticFunction.moebius t : ℤ) : ℤ) : ℝ) =
      ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hint
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

private lemma selbergLam_inversion (P₀ r z k : ℕ) (hr : 1 ≤ r) (hP : r ≤ P₀)
    (hk : k ∈ sieveSet P₀ z) :
    ∑ e ∈ (sieveSet P₀ z).filter (fun e => k ∣ e), selbergLam P₀ r z e * hVal r e =
      selbergY P₀ r z k := by
  have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hcancel : ∀ e ∈ (sieveSet P₀ z).filter (fun e => k ∣ e),
      selbergLam P₀ r z e * hVal r e =
        ∑ m ∈ (sieveSet P₀ z).filter (fun m => e ∣ m),
          (ArithmeticFunction.moebius (m / e) : ℝ) * selbergY P₀ r z m := by
    intro e he
    have heD : e ∈ sieveSet P₀ z := (Finset.mem_filter.mp he).1
    have hh0 : hVal r e ≠ 0 := (hVal_pos hr (Finset.mem_filter.mp heD).2.2 hP).ne'
    unfold selbergLam
    field_simp [hh0]
  rw [Finset.sum_congr rfl hcancel]
  have hswap :
      ∑ e ∈ (sieveSet P₀ z).filter (fun e => k ∣ e),
        ∑ m ∈ (sieveSet P₀ z).filter (fun m => e ∣ m),
          (ArithmeticFunction.moebius (m / e) : ℝ) * selbergY P₀ r z m =
      ∑ m ∈ (sieveSet P₀ z).filter (fun m => k ∣ m),
        (∑ e ∈ (sieveSet P₀ z).filter (fun e => k ∣ e ∧ e ∣ m),
          (ArithmeticFunction.moebius (m / e) : ℝ)) * selbergY P₀ r z m := by
    trans (∑ e ∈ (sieveSet P₀ z).filter (fun e => k ∣ e),
      ∑ m ∈ (sieveSet P₀ z).filter (fun m => k ∣ m),
        if e ∣ m then (ArithmeticFunction.moebius (m / e) : ℝ) * selbergY P₀ r z m else 0)
    · refine Finset.sum_congr rfl fun e he => ?_
      have hke : k ∣ e := (Finset.mem_filter.mp he).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hm, hem⟩ => ⟨⟨hm, hke.trans hem⟩, hem⟩, fun ⟨⟨hm, _⟩, hem⟩ => ⟨hm, hem⟩⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Finset.mem_filter]
      tauto
  rw [hswap]
  have hinner : ∀ m ∈ (sieveSet P₀ z).filter (fun m => k ∣ m),
      (∑ e ∈ (sieveSet P₀ z).filter (fun e => k ∣ e ∧ e ∣ m),
        (ArithmeticFunction.moebius (m / e) : ℝ)) * selbergY P₀ r z m =
      if m = k then selbergY P₀ r z k else 0 := by
    intro m hm
    have hmD : m ∈ sieveSet P₀ z := (Finset.mem_filter.mp hm).1
    have hkm : k ∣ m := (Finset.mem_filter.mp hm).2
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmD).1).1
    have hmk_pos : 1 ≤ m / k := by
      have := Nat.mul_div_cancel' hkm
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at this; omega
    have hbij : ∑ e ∈ (sieveSet P₀ z).filter (fun e => k ∣ e ∧ e ∣ m),
        (ArithmeticFunction.moebius (m / e) : ℝ) =
        ∑ t ∈ (m / k).divisors, (ArithmeticFunction.moebius t : ℝ) := by
      refine Finset.sum_bij (fun e _ => m / e) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        simp only [Finset.mem_filter] at he
        rw [Nat.mem_divisors]
        refine ⟨?_, by omega⟩
        obtain ⟨u, rfl⟩ := he.2.1
        obtain ⟨v, hv⟩ := he.2.2
        have hv' : m / k = u * v := by
          rw [hv, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
        have hme : m / (k * u) = v := by
          rw [hv, Nat.mul_div_cancel_left _ (by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp he.1).1).1; omega)]
        rw [hv', hme]
        exact dvd_mul_left v u
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter] at he₁ he₂
        have h1 : e₁ * (m / e₁) = m := Nat.mul_div_cancel' he₁.2.2
        have h2 : e₂ * (m / e₂) = m := Nat.mul_div_cancel' he₂.2.2
        have hpos : 0 < m / e₁ :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
        exact Nat.eq_of_mul_eq_mul_right hpos
          (calc e₁ * (m / e₁) = m := h1
            _ = e₂ * (m / e₂) := h2.symm
            _ = e₂ * (m / e₁) := by rw [heq])
      · intro t ht
        have htdvd : t ∣ m / k := Nat.dvd_of_mem_divisors ht
        have ht_pos : 0 < t := Nat.pos_of_mem_divisors ht
        let e := m / t
        have ht_dvd_m : t ∣ m := by
          obtain ⟨v, hv⟩ := htdvd
          exact ⟨k * v, by rw [← Nat.mul_div_cancel' hkm, hv]; ring⟩
        have he_dvd_m : e ∣ m := Nat.div_dvd_of_dvd ht_dvd_m
        have hk_dvd_e : k ∣ e := by
          obtain ⟨v, hv⟩ := htdvd
          have hmul : m = t * (k * v) := by rw [← Nat.mul_div_cancel' hkm, hv]; ring
          refine ⟨v, ?_⟩
          show m / t = k * v
          rw [hmul, Nat.mul_div_cancel_left _ ht_pos]
        have heD : e ∈ sieveSet P₀ z := mem_sieveSet_of_dvd hmD he_dvd_m
        exact ⟨e, Finset.mem_filter.mpr ⟨heD, hk_dvd_e, he_dvd_m⟩,
          Nat.div_div_self ht_dvd_m (by omega)⟩
    rw [hbij, sum_moebius_divisors (m / k) hmk_pos]
    by_cases hmk1 : m / k = 1
    · have hm_eq : m = k := by
        have := Nat.mul_div_cancel' hkm
        rw [hmk1, mul_one] at this
        exact this.symm
      rw [if_pos hmk1, if_pos hm_eq, one_mul, hm_eq]
    · have hm_ne : m ≠ k := by
        intro heq; subst heq; rw [Nat.div_self (by omega)] at hmk1; exact hmk1 rfl
      rw [if_neg hmk1, if_neg hm_ne, zero_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [hk]

private lemma selberg_diag (P₀ r z : ℕ) (hr : 1 ≤ r) (hP : r ≤ P₀) (hz : 1 ≤ z) :
    ∑ e₁ ∈ sieveSet P₀ z, ∑ e₂ ∈ sieveSet P₀ z,
      selbergLam P₀ r z e₁ * selbergLam P₀ r z e₂ * hVal r (Nat.lcm e₁ e₂) =
      1 / selbergS P₀ r z := by
  let D := sieveSet P₀ z
  have hS : selbergS P₀ r z ≠ 0 := (selbergS_pos hr hP hz).ne'
  have hlcm : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
      selbergLam P₀ r z e₁ * selbergLam P₀ r z e₂ * hVal r (Nat.lcm e₁ e₂) =
        ∑ k ∈ D, if k ∣ e₁ ∧ k ∣ e₂ then
          (1 / gVal r k) * (selbergLam P₀ r z e₁ * hVal r e₁) * (selbergLam P₀ r z e₂ * hVal r e₂)
        else 0 := by
    intro e₁ he₁ e₂ he₂
    have he₁_info := Finset.mem_filter.mp he₁
    have he₂_info := Finset.mem_filter.mp he₂
    have he₁_ne : e₁ ≠ 0 := he₁_info.2.1.ne_zero
    have he₂_ne : e₂ ≠ 0 := he₂_info.2.1.ne_zero
    have hgcd_sf : Squarefree (Nat.gcd e₁ e₂) :=
      he₁_info.2.1.squarefree_of_dvd (Nat.gcd_dvd_left e₁ e₂)
    have hgcd_P : ∀ p ∈ (Nat.gcd e₁ e₂).primeFactors, P₀ < p := fun p hp =>
      he₁_info.2.2 p (Nat.primeFactors_mono (Nat.gcd_dvd_left e₁ e₂) he₁_ne hp)
    have hhg_ne : hVal r (Nat.gcd e₁ e₂) ≠ 0 := (hVal_pos hr hgcd_P hP).ne'
    have hmul := hVal_lcm_mul_gcd (r := r) he₁_ne he₂_ne
    have hinv := inv_hVal_eq_sum_inv_gVal hr hP hgcd_sf hgcd_P
    have hdiv_eq : D.filter (fun k => k ∣ e₁ ∧ k ∣ e₂) = (Nat.gcd e₁ e₂).divisors := by
      ext k
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hgcd_ne : Nat.gcd e₁ e₂ ≠ 0 := Nat.gcd_ne_zero_left he₁_ne
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨Nat.dvd_gcd h1 h2, hgcd_ne⟩
      · rintro ⟨hk, _⟩
        have h1 : k ∣ e₁ := hk.trans (Nat.gcd_dvd_left e₁ e₂)
        have h2 : k ∣ e₂ := hk.trans (Nat.gcd_dvd_right e₁ e₂)
        exact ⟨mem_sieveSet_of_dvd he₁ h1, h1, h2⟩
    rw [← Finset.sum_filter, hdiv_eq]
    have hfactor : ∑ k ∈ (Nat.gcd e₁ e₂).divisors,
        (1 / gVal r k) * (selbergLam P₀ r z e₁ * hVal r e₁) * (selbergLam P₀ r z e₂ * hVal r e₂) =
        (∑ k ∈ (Nat.gcd e₁ e₂).divisors, 1 / gVal r k) *
          ((selbergLam P₀ r z e₁ * hVal r e₁) * (selbergLam P₀ r z e₂ * hVal r e₂)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor, ← hinv]
    have hstep : hVal r (Nat.lcm e₁ e₂) = hVal r e₁ * hVal r e₂ * (1 / hVal r (Nat.gcd e₁ e₂)) := by
      field_simp [hhg_ne]
      linarith
    rw [hstep]
    ring
  calc ∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam P₀ r z e₁ * selbergLam P₀ r z e₂ * hVal r (Nat.lcm e₁ e₂)
      = ∑ e₁ ∈ D, ∑ e₂ ∈ D, ∑ k ∈ D,
          if k ∣ e₁ ∧ k ∣ e₂ then
            (1 / gVal r k) * (selbergLam P₀ r z e₁ * hVal r e₁) * (selbergLam P₀ r z e₂ * hVal r e₂)
          else 0 := by
        refine Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => hlcm e₁ he₁ e₂ he₂
    _ = ∑ k ∈ D, ∑ e₁ ∈ D, ∑ e₂ ∈ D,
          if k ∣ e₁ ∧ k ∣ e₂ then
            (1 / gVal r k) * (selbergLam P₀ r z e₁ * hVal r e₁) * (selbergLam P₀ r z e₂ * hVal r e₂)
          else 0 := by
        trans ∑ e₁ ∈ D, ∑ k ∈ D, ∑ e₂ ∈ D,
            if k ∣ e₁ ∧ k ∣ e₂ then
              (1 / gVal r k) * (selbergLam P₀ r z e₁ * hVal r e₁) * (selbergLam P₀ r z e₂ * hVal r e₂)
            else 0
        · refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
    _ = ∑ k ∈ D, (1 / gVal r k) *
          (∑ e₁ ∈ D.filter (fun e => k ∣ e), selbergLam P₀ r z e₁ * hVal r e₁) *
          (∑ e₂ ∈ D.filter (fun e => k ∣ e), selbergLam P₀ r z e₂ * hVal r e₂) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hinner : ∀ e₁ ∈ D,
            (∑ e₂ ∈ D, if k ∣ e₁ ∧ k ∣ e₂ then
              (1 / gVal r k) * (selbergLam P₀ r z e₁ * hVal r e₁) * (selbergLam P₀ r z e₂ * hVal r e₂)
            else 0) =
            if k ∣ e₁ then
              (1 / gVal r k) * (selbergLam P₀ r z e₁ * hVal r e₁) *
                (∑ e₂ ∈ D.filter (fun e => k ∣ e), selbergLam P₀ r z e₂ * hVal r e₂)
            else 0 := by
          intro e₁ _
          by_cases h1 : k ∣ e₁
          · simp only [h1, true_and, ite_true, ← Finset.sum_filter, Finset.mul_sum]
          · simp only [h1, false_and, ite_false, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ k ∈ D, (1 / gVal r k) * selbergY P₀ r z k * selbergY P₀ r z k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [selbergLam_inversion P₀ r z k hr hP hk]
    _ = ∑ k ∈ D, gVal r k / (selbergS P₀ r z) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hsf : Squarefree k := (Finset.mem_filter.mp hk).2.1
        have hg_ne : gVal r k ≠ 0 := (gVal_pos hr (Finset.mem_filter.mp hk).2.2 hP).ne'
        have hmu2 : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
        have hk' : k ∈ sieveSet P₀ z := hk
        simp only [selbergY, hk', ite_true]
        field_simp [hg_ne, hS]
        linear_combination hmu2
    _ = 1 / selbergS P₀ r z := by
        rw [← Finset.sum_div]
        change selbergS P₀ r z / (selbergS P₀ r z) ^ 2 = 1 / selbergS P₀ r z
        field_simp [hS]

private lemma abs_selbergLam_le_one (P₀ r z e : ℕ) (hr : 1 ≤ r) (hP : r ≤ P₀) (hz : 1 ≤ z)
    (he : e ∈ sieveSet P₀ z) : |selbergLam P₀ r z e| ≤ 1 := by
  have he_info := Finset.mem_filter.mp he
  have he_pos : 1 ≤ e := (Finset.mem_Icc.mp he_info.1).1
  have he_sf : Squarefree e := he_info.2.1
  have he_P : ∀ p ∈ e.primeFactors, P₀ < p := he_info.2.2
  have hS_pos : 0 < selbergS P₀ r z := selbergS_pos hr hP hz
  let T := (sieveSet P₀ z).filter (fun t => t ≤ z / e ∧ e.Coprime t)
  have hsum_eq : ∑ m ∈ (sieveSet P₀ z).filter (fun m => e ∣ m),
      (ArithmeticFunction.moebius (m / e) : ℝ) * selbergY P₀ r z m =
      (ArithmeticFunction.moebius e : ℝ) * gVal r e / selbergS P₀ r z *
        ∑ t ∈ T, gVal r t := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun t _ => e * t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [T, Finset.mem_filter] at ht
      have ht_info := Finset.mem_filter.mp ht.1
      have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht_info.1).1
      rw [Finset.mem_filter]
      refine ⟨?_, dvd_mul_right e t⟩
      simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩,
        (Nat.squarefree_mul ht.2.2).mpr ⟨he_sf, ht_info.2.1⟩, ?_⟩
      · calc e * t ≤ e * (z / e) := Nat.mul_le_mul_left e ht.2.1
          _ ≤ z := Nat.mul_div_le z e
      · intro p hp
        rw [Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hp
        exact hp.elim (he_P p) (ht_info.2.2 p)
    · intro t₁ _ t₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left (by omega) heq
    · intro m hm
      rw [Finset.mem_filter] at hm
      have hm_info := Finset.mem_filter.mp hm.1
      have hm_le : m ≤ z := (Finset.mem_Icc.mp hm_info.1).2
      let t := m / e
      have hmul : e * t = m := Nat.mul_div_cancel' hm.2
      have ht_dvd : t ∣ m := Nat.div_dvd_of_dvd hm.2
      have htD : t ∈ sieveSet P₀ z := mem_sieveSet_of_dvd hm.1 ht_dvd
      have ht_le : t ≤ z / e := Nat.div_le_div_right hm_le
      have hcop : e.Coprime t := coprime_div_of_squarefree hm_info.2.1 hm.2
      exact ⟨t, Finset.mem_filter.mpr ⟨htD, ht_le, hcop⟩, hmul⟩
    · intro t ht
      simp only [T, Finset.mem_filter] at ht
      have ht_info := Finset.mem_filter.mp ht.1
      have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht_info.1).1
      have hetD : e * t ∈ sieveSet P₀ z := by
        simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
          (Nat.mul_le_mul_left e ht.2.1).trans (Nat.mul_div_le z e)⟩,
          (Nat.squarefree_mul ht.2.2).mpr ⟨he_sf, ht_info.2.1⟩, fun p hp => ?_⟩
        rw [Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hp
        exact hp.elim (he_P p) (ht_info.2.2 p)
      have hdiv : e * t / e = t := Nat.mul_div_cancel_left t (by omega)
      have hmu_mul : (ArithmeticFunction.moebius (e * t) : ℝ) =
          (ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius t : ℝ) := by
        exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ht.2.2
      have hmu2 : (ArithmeticFunction.moebius t : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree ht_info.2.1
      have hg_mul : gVal r (e * t) = gVal r e * gVal r t :=
        gVal_mul_of_coprime (by omega) (by omega) ht.2.2
      simp only [selbergY, hetD, ite_true, hdiv, hmu_mul, hg_mul]
      have h1 : (ArithmeticFunction.moebius t : ℝ) *
          ((ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius t : ℝ) *
            (gVal r e * gVal r t) / selbergS P₀ r z) =
          ((ArithmeticFunction.moebius t : ℝ) ^ 2) *
            ((ArithmeticFunction.moebius e : ℝ) * gVal r e / selbergS P₀ r z * gVal r t) := by
        ring
      rw [h1, hmu2, one_mul]
  have hlam : selbergLam P₀ r z e =
      (ArithmeticFunction.moebius e : ℝ) / selbergS P₀ r z *
        ((gVal r e / hVal r e) * ∑ t ∈ T, gVal r t) := by
    unfold selbergLam
    rw [hsum_eq]
    ring
  have hmu_abs : |(ArithmeticFunction.moebius e : ℝ)| = 1 := by
    have h2 : (ArithmeticFunction.moebius e : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree he_sf
    have h3 : |(ArithmeticFunction.moebius e : ℝ)| ^ 2 = 1 := by rw [sq_abs, h2]
    nlinarith [abs_nonneg (ArithmeticFunction.moebius e : ℝ)]
  have hprod_le : (gVal r e / hVal r e) * ∑ t ∈ T, gVal r t ≤ selbergS P₀ r z := by
    rw [gVal_div_hVal_eq_sum_gVal hr hP he_sf he_P, Finset.sum_mul_sum, ← Finset.sum_product']
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (e.divisors ×ˢ T : Finset (ℕ × ℕ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, T, Finset.mem_filter] at hx₁ hx₂
      have ha₁ : x₁.1 ∣ e := Nat.dvd_of_mem_divisors hx₁.1
      have ha₂ : x₂.1 ∣ e := Nat.dvd_of_mem_divisors hx₂.1
      have hgcd₁ : Nat.gcd (x₁.1 * x₁.2) e = x₁.1 := by
        have h1 : Nat.gcd x₁.2 e = 1 := hx₁.2.2.2.symm.gcd_eq_one
        have hcop : e.Coprime x₁.2 := hx₁.2.2.2
        have h2 := Nat.Coprime.gcd_mul_right_cancel x₁.1 hcop.symm
        rw [h2, Nat.gcd_eq_left ha₁]
      have hgcd₂ : Nat.gcd (x₂.1 * x₂.2) e = x₂.1 := by
        have hcop : e.Coprime x₂.2 := hx₂.2.2.2
        have h2 := Nat.Coprime.gcd_mul_right_cancel x₂.1 hcop.symm
        rw [h2, Nat.gcd_eq_left ha₂]
      have hfst : x₁.1 = x₂.1 := by rw [← hgcd₁, heq, hgcd₂]
      have ha₁_pos : 0 < x₁.1 := Nat.pos_of_mem_divisors hx₁.1
      have hsnd : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left ha₁_pos (by rwa [← hfst] at heq)
      exact Prod.ext hfst hsnd
    have hmaps : ∀ x ∈ (e.divisors ×ˢ T : Finset (ℕ × ℕ)), x.1 * x.2 ∈ sieveSet P₀ z := by
      rintro ⟨a, t⟩ hx
      simp only [Finset.mem_product, T, Finset.mem_filter] at hx
      have ha_dvd : a ∣ e := Nat.dvd_of_mem_divisors hx.1
      have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors hx.1
      have ha_le : a ≤ e := Nat.le_of_dvd (by omega) ha_dvd
      have ht_info := Finset.mem_filter.mp hx.2.1
      have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht_info.1).1
      have hcop : a.Coprime t := hx.2.2.2.coprime_dvd_left ha_dvd
      simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩,
        (Nat.squarefree_mul hcop).mpr ⟨he_sf.squarefree_of_dvd ha_dvd, ht_info.2.1⟩, ?_⟩
      · calc a * t ≤ e * (z / e) := Nat.mul_le_mul ha_le hx.2.2.1
          _ ≤ z := Nat.mul_div_le z e
      · intro p hp
        rw [Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hp
        rcases hp with hpa | hpt
        · exact he_P p (Nat.primeFactors_mono ha_dvd (by omega) hpa)
        · exact ht_info.2.2 p hpt
    have hterm : ∑ x ∈ e.divisors ×ˢ T, gVal r x.1 * gVal r x.2 =
        ∑ x ∈ e.divisors ×ˢ T, gVal r (x.1 * x.2) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_product, T, Finset.mem_filter] at hx
      have ha_pos : 0 < x.1 := Nat.pos_of_mem_divisors hx.1
      have ht_pos : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx.2.1).1).1
      have hcop : x.1.Coprime x.2 := hx.2.2.2.coprime_dvd_left (Nat.dvd_of_mem_divisors hx.1)
      exact (gVal_mul_of_coprime ha_pos.ne' (by omega) hcop).symm
    rw [hterm, ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d hd _ =>
      (gVal_pos hr (Finset.mem_filter.mp hd).2.2 hP).le)
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    exact hmaps x hx
  have hprod_nonneg : 0 ≤ (gVal r e / hVal r e) * ∑ t ∈ T, gVal r t := by
    refine mul_nonneg (div_nonneg (gVal_pos hr he_P hP).le (hVal_pos hr he_P hP).le) ?_
    exact Finset.sum_nonneg fun t ht =>
      (gVal_pos hr (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2 hP).le
  rw [hlam, abs_mul, abs_div, hmu_abs, abs_of_pos hS_pos, abs_of_nonneg hprod_nonneg,
    one_div, inv_mul_eq_div, div_le_one hS_pos]
  exact hprod_le

/-! ### Section 3: Lower Bound on `selbergS P₀ r z` via `r^{Ω(n)} / n` -/

private def bigOmega (n : ℕ) : ℕ :=
  n.factorization.sum (fun _ e => e)

private lemma bigOmega_one : bigOmega 1 = 0 := by
  simp [bigOmega]

private lemma bigOmega_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : bigOmega (p ^ k) = k := by
  unfold bigOmega
  rw [Nat.factorization_pow, hp.factorization]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by rfl)]

private lemma bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma sum_geom_ratio_le (r q M : ℕ) (hq : r < q) :
    ∑ k ∈ Finset.Icc 1 M, ((r : ℝ) / (q : ℝ)) ^ k ≤ (r : ℝ) / ((q : ℝ) - (r : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqr : (0 : ℝ) < (q : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (q : ℝ) := by exact_mod_cast hq
    linarith
  have heq : ∑ k ∈ Finset.Icc 1 M, ((r : ℝ) / (q : ℝ)) ^ k =
      ((r : ℝ) - (r : ℝ) * ((r : ℝ) / (q : ℝ)) ^ M) / ((q : ℝ) - (r : ℝ)) := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      rw [pow_succ]
      field_simp [hq0.ne', hqr.ne']
      ring
  rw [heq, div_le_div_iff_of_pos_right hqr]
  have hnonneg : (0 : ℝ) ≤ (r : ℝ) * ((r : ℝ) / (q : ℝ)) ^ M := by positivity
  linarith

private lemma sum_rpow_bigOmega_of_primeFactors_eq_le (r M : ℕ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ r < q) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n.primeFactors = S),
      ((r : ℝ) ^ bigOmega n) / (n : ℝ) ≤
      ∏ q ∈ S, (r : ℝ) / ((q : ℝ) - (r : ℝ)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_singleton]
      by_contra hne
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd n, by omega⟩
      rw [hn.2] at hmem
      exact Finset.notMem_empty _ hmem
    calc ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n.primeFactors = ∅),
          ((r : ℝ) ^ bigOmega n) / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), ((r : ℝ) ^ bigOmega n) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp [bigOmega_one]
  | @insert q S hq_not_mem ih =>
    have hq_info := hS q (Finset.mem_insert_self q S)
    have hq : q.Prime := hq_info.1
    have hqr : r < q := hq_info.2
    have hS' : ∀ p ∈ S, p.Prime ∧ r < p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq_not_mem]
    let A := (Finset.Icc 1 M).filter (fun n => n.primeFactors = insert q S)
    let B := (Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 M).filter (fun m => m.primeFactors = S))
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ (n.factorization q))
    have hf_maps : ∀ n ∈ A, f n ∈ B := by
      intro n hn
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hq_in : q ∈ n.primeFactors := by rw [hn.2]; exact Finset.mem_insert_self q S
      have hk_pos : 1 ≤ n.factorization q :=
        (hq.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq_in)
      have hdvd : q ^ (n.factorization q) ∣ n := Nat.ordProj_dvd n q
      have hk_le : n.factorization q ≤ M := by
        have h1 : n.factorization q < 2 ^ (n.factorization q) := Nat.lt_two_pow_self
        have h2 : 2 ^ (n.factorization q) ≤ q ^ (n.factorization q) :=
          Nat.pow_le_pow_left hq.two_le _
        have h3 : q ^ (n.factorization q) ≤ n := Nat.le_of_dvd (by omega) hdvd
        omega
      set k := n.factorization q
      set m := n / q ^ k
      have hmul : q ^ k * m = n := Nat.mul_div_cancel' hdvd
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hmul; omega
      have hm_le : m ≤ M := (Nat.div_le_self n _).trans hn.1.2
      have hq_ndvd_m : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn0
      have hm_pf : m.primeFactors = S := by
        ext p
        constructor
        · intro hp
          have hp' := Nat.mem_primeFactors.mp hp
          have hp_in_n : p ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp'.1, hp'.2.1.trans (by rw [← hmul]; exact dvd_mul_left m _), hn0⟩
          rw [hn.2, Finset.mem_insert] at hp_in_n
          rcases hp_in_n with rfl | hpS
          · exact absurd hp'.2.1 hq_ndvd_m
          · exact hpS
        · intro hpS
          have hp_in_n : p ∈ n.primeFactors := by rw [hn.2]; exact Finset.mem_insert_of_mem hpS
          have hp' := Nat.mem_primeFactors.mp hp_in_n
          have hp_ne_q : p ≠ q := fun h => hq_not_mem (h ▸ hpS)
          have hcop : p.Coprime (q ^ k) := ((Nat.coprime_primes hp'.1 hq).mpr hp_ne_q).pow_right k
          have hp_dvd_m : p ∣ m := hcop.dvd_of_dvd_mul_left (hmul ▸ hp'.2.1)
          exact Nat.mem_primeFactors.mpr ⟨hp'.1, hp_dvd_m, by omega⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩⟩
    have hf_inj : Set.InjOn f A := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : f n₁ = f n₂ := heq
      have hfst : n₁.factorization q = n₂.factorization q := congrArg Prod.fst h1
      have hsnd : n₁ / q ^ (n₁.factorization q) = n₂ / q ^ (n₂.factorization q) := congrArg Prod.snd h1
      have hm1 : q ^ (n₁.factorization q) * (n₁ / q ^ (n₁.factorization q)) = n₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ q)
      have hm2 : q ^ (n₂.factorization q) * (n₂ / q ^ (n₂.factorization q)) = n₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ q)
      rw [← hm1, ← hm2, hsnd, hfst]
    have hsum_A : ∑ n ∈ A, ((r : ℝ) ^ bigOmega n) / (n : ℝ) =
        ∑ x ∈ A.image f, ((r : ℝ) / (q : ℝ)) ^ x.1 * (((r : ℝ) ^ bigOmega x.2) / (x.2 : ℝ)) := by
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      set k := n.factorization q
      set m := n / q ^ k
      have hmul : q ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
      have hm_ne : m ≠ 0 := fun hm0 => by rw [hm0, mul_zero] at hmul; omega
      have hq_ne : q ^ k ≠ 0 := pow_ne_zero k hq.ne_zero
      have hom : bigOmega n = k + bigOmega m := by
        rw [← hmul, bigOmega_mul hq_ne hm_ne, bigOmega_prime_pow hq k]
      have hcast : (n : ℝ) = (q : ℝ) ^ k * (m : ℝ) := by exact_mod_cast hmul.symm
      rw [hom, pow_add, hcast, div_pow]
      ring
    have hsub : A.image f ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      exact hf_maps n hn
    calc ∑ n ∈ A, ((r : ℝ) ^ bigOmega n) / (n : ℝ)
        = ∑ x ∈ A.image f, ((r : ℝ) / (q : ℝ)) ^ x.1 * (((r : ℝ) ^ bigOmega x.2) / (x.2 : ℝ)) := hsum_A
      _ ≤ ∑ x ∈ B, ((r : ℝ) / (q : ℝ)) ^ x.1 * (((r : ℝ) ^ bigOmega x.2) / (x.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (∑ k ∈ Finset.Icc 1 M, ((r : ℝ) / (q : ℝ)) ^ k) *
          (∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors = S),
            ((r : ℝ) ^ bigOmega m) / (m : ℝ)) := by
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ ((r : ℝ) / ((q : ℝ) - (r : ℝ))) * ∏ p ∈ S, (r : ℝ) / ((p : ℝ) - (r : ℝ)) := by
          refine mul_le_mul (sum_geom_ratio_le r q M hqr) (ih hS')
            (Finset.sum_nonneg fun _ _ => by positivity) ?_
          have : (r : ℝ) < (q : ℝ) := by exact_mod_cast hqr
          exact div_nonneg (by positivity) (by linarith)

private lemma sum_rough_rpow_bigOmega_le_selbergS (P₀ r z : ℕ) (hP : r ≤ P₀) :
    ∑ n ∈ (Finset.Icc 1 z).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p),
      ((r : ℝ) ^ bigOmega n) / (n : ℝ) ≤ selbergS P₀ r z := by
  let R := (Finset.Icc 1 z).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p)
  let rad : ℕ → ℕ := fun n => ∏ q ∈ n.primeFactors, q
  have hmaps : ∀ n ∈ R, rad n ∈ sieveSet P₀ z := by
    intro n hn
    simp only [R, Finset.mem_filter, Finset.mem_Icc] at hn
    have hsf : Squarefree (rad n) :=
      squarefree_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hpos : 1 ≤ rad n := Nat.pos_of_ne_zero hsf.ne_zero
    have hle : rad n ≤ z := (Nat.le_of_dvd (by omega) hdvd).trans hn.1.2
    have hpf : (rad n).primeFactors = n.primeFactors :=
      primeFactors_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)
    simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpos, hle⟩, hsf, fun p hp => hn.2 p (hpf ▸ hp)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold selbergS
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_info := Finset.mem_filter.mp hd
  have hsub : R.filter (fun n => rad n = d) ⊆
      (Finset.Icc 1 z).filter (fun n => n.primeFactors = d.primeFactors) := by
    intro n hn
    simp only [R, Finset.mem_filter] at hn ⊢
    refine ⟨hn.1.1, ?_⟩
    have hpf : (rad n).primeFactors = n.primeFactors :=
      primeFactors_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)
    rw [← hpf, hn.2]
  calc ∑ n ∈ R.filter (fun n => rad n = d), ((r : ℝ) ^ bigOmega n) / (n : ℝ)
      ≤ ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = d.primeFactors),
          ((r : ℝ) ^ bigOmega n) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ gVal r d :=
        sum_rpow_bigOmega_of_primeFactors_eq_le r z d.primeFactors fun q hq =>
          ⟨Nat.prime_of_mem_primeFactors hq, lt_of_le_of_lt hP (hd_info.2.2 q hq)⟩

private lemma sum_geom_nat_le_succ_pow (m e : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (e + 1), m ^ j ≤ (m + 1) ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ j ∈ Finset.range (k + 1), m ^ (j + 1) =
        m * ∑ j ∈ Finset.range (k + 1), m ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [hshift, pow_zero]
    have h1 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow k (m + 1) (by omega)
    calc m * (∑ j ∈ Finset.range (k + 1), m ^ j) + 1
        ≤ m * (m + 1) ^ k + (m + 1) ^ k := by
          have := Nat.mul_le_mul_left m ih
          omega
      _ = (m + 1) ^ (k + 1) := by rw [pow_succ']; ring

private lemma sum_divisors_pow_bigOmega_le (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∑ d ∈ N.divisors, m ^ bigOmega d ≤ (m + 1) ^ bigOmega N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h1 : N = 1
    · subst h1; simp [bigOmega_one]
    · have hN0 : N ≠ 0 := by omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      let e := N.factorization p
      have he_pos : 1 ≤ e := (hp.dvd_iff_one_le_factorization hN0).mp (Nat.minFac_dvd N)
      let M := N / p ^ e
      have hmul : p ^ e * M = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
      have hpe_pos : 1 < p ^ e := by
        have hp2 : 2 ≤ p := hp.two_le
        calc 1 < 2 ^ 1 := by decide
          _ ≤ p ^ 1 := Nat.pow_le_pow_left hp2 1
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he_pos
      have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hM_lt : M < N := by
        calc M = 1 * M := (one_mul M).symm
          _ < p ^ e * M := Nat.mul_lt_mul_of_pos_right hpe_pos (by omega)
          _ = N := hmul
      have hcop : (p ^ e).Coprime M := by
        refine Nat.Coprime.pow_left e ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hN0)
      have hbij : ∑ d ∈ N.divisors, m ^ bigOmega d =
          (∑ a ∈ (p ^ e).divisors, m ^ bigOmega a) * (∑ b ∈ M.divisors, m ^ bigOmega b) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
        · rintro ⟨a, b⟩ hx
          rw [Finset.mem_product] at hx
          exact Nat.mem_divisors.mpr ⟨hmul ▸ mul_dvd_mul (Nat.dvd_of_mem_divisors hx.1)
            (Nat.dvd_of_mem_divisors hx.2), hN0⟩
        · rintro ⟨a₁, b₁⟩ hx₁ ⟨a₂, b₂⟩ hx₂ heq
          rw [Finset.mem_product] at hx₁ hx₂
          dsimp only at heq
          have ha₁ := Nat.dvd_of_mem_divisors hx₁.1
          have ha₂ := Nat.dvd_of_mem_divisors hx₂.1
          have hb₁ := Nat.dvd_of_mem_divisors hx₁.2
          have hb₂ := Nat.dvd_of_mem_divisors hx₂.2
          have hg1 : Nat.gcd (a₁ * b₁) (p ^ e) = a₁ := by
            have h := Nat.Coprime.gcd_mul_right_cancel a₁ (hcop.coprime_dvd_right hb₁).symm
            rw [h, Nat.gcd_eq_left ha₁]
          have hg2 : Nat.gcd (a₂ * b₂) (p ^ e) = a₂ := by
            have h := Nat.Coprime.gcd_mul_right_cancel a₂ (hcop.coprime_dvd_right hb₂).symm
            rw [h, Nat.gcd_eq_left ha₂]
          have ha : a₁ = a₂ := by rw [← hg1, heq, hg2]
          have ha_pos : 0 < a₁ := Nat.pos_of_mem_divisors hx₁.1
          have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha_pos (by rwa [← ha] at heq)
          exact Prod.ext ha hb
        · intro d hd
          have hd_dvd : d ∣ p ^ e * M := hmul.symm ▸ Nat.dvd_of_mem_divisors hd
          let a := Nat.gcd d (p ^ e)
          let b := Nat.gcd d M
          have hab : a * b = d := by
            have h1 := hcop.gcd_mul d
            rw [hmul, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)] at h1
            exact h1.symm
          exact ⟨(a, b), Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d (p ^ e), pow_ne_zero e hp.ne_zero⟩,
             Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M, by omega⟩⟩, hab⟩
        · rintro ⟨a, b⟩ hx
          rw [Finset.mem_product] at hx
          have ha0 : a ≠ 0 := (Nat.pos_of_mem_divisors hx.1).ne'
          have hb0 : b ≠ 0 := (Nat.pos_of_mem_divisors hx.2).ne'
          rw [bigOmega_mul ha0 hb0, pow_add]
      have hpe_sum : ∑ a ∈ (p ^ e).divisors, m ^ bigOmega a =
          ∑ j ∈ Finset.range (e + 1), m ^ j := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Function.Embedding.coeFn_mk, bigOmega_prime_pow hp j]
      have hpe_le : ∑ a ∈ (p ^ e).divisors, m ^ bigOmega a ≤ (m + 1) ^ e := by
        rw [hpe_sum]
        exact sum_geom_nat_le_succ_pow m e hm
      have hM_le : ∑ b ∈ M.divisors, m ^ bigOmega b ≤ (m + 1) ^ bigOmega M :=
        ih M hM_lt hM_pos
      have homN : bigOmega N = e + bigOmega M := by
        rw [← hmul, bigOmega_mul (pow_ne_zero e hp.ne_zero) (by omega), bigOmega_prime_pow hp e]
      rw [hbij, homN, pow_add]
      exact Nat.mul_le_mul hpe_le hM_le

private lemma pow_rough_harmonic_le_sum_bigOmega (P₀ Y m : ℕ) (hm : 1 ≤ m) :
    (∑ a ∈ (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / (a : ℝ)) ^ m ≤
      ∑ n ∈ (Finset.Icc 1 (Y ^ m)).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p),
        ((m : ℝ) ^ bigOmega n) / (n : ℝ) := by
  let R : ℕ → Finset ℕ := fun B => (Finset.Icc 1 B).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p)
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.cast_one, one_pow]
    exact le_rfl
  | succ t ht ih =>
    have hnonneg : 0 ≤ ∑ a ∈ R Y, (1 : ℝ) / (a : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [pow_succ]
    calc (∑ a ∈ R Y, (1 : ℝ) / (a : ℝ)) ^ t * (∑ a ∈ R Y, (1 : ℝ) / (a : ℝ))
        ≤ (∑ n ∈ R (Y ^ t), ((t : ℝ) ^ bigOmega n) / (n : ℝ)) * (∑ a ∈ R Y, (1 : ℝ) / (a : ℝ)) :=
          mul_le_mul_of_nonneg_right ih hnonneg
      _ = ∑ x ∈ R (Y ^ t) ×ˢ R Y, ((t : ℝ) ^ bigOmega x.1) / ((x.1 * x.2 : ℕ) : ℝ) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl fun x _ => ?_
          push_cast; ring
      _ ≤ ∑ N ∈ R (Y ^ (t + 1)), (((t + 1 : ℕ) : ℝ) ^ bigOmega N) / (N : ℝ) := by
          have hmaps : ∀ x ∈ R (Y ^ t) ×ˢ R Y, x.1 * x.2 ∈ R (Y ^ (t + 1)) := by
            rintro ⟨n, a⟩ hx
            simp only [R, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
            refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩, ?_⟩
            · rw [pow_succ]; exact Nat.mul_le_mul hx.1.1.2 hx.2.1.2
            · intro p hp
              rw [Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hp
              exact hp.elim (hx.1.2 p) (hx.2.2 p)
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun N hN => ?_
          have hN_pos : 1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1
          have hfib : ∑ x ∈ (R (Y ^ t) ×ˢ R Y).filter (fun x => x.1 * x.2 = N),
              ((t : ℝ) ^ bigOmega x.1) / ((x.1 * x.2 : ℕ) : ℝ) =
              (∑ x ∈ (R (Y ^ t) ×ˢ R Y).filter (fun x => x.1 * x.2 = N),
                ((t : ℝ) ^ bigOmega x.1)) / (N : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [(Finset.mem_filter.mp hx).2]
          rw [hfib]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
          have hinj : Set.InjOn Prod.fst
              (((R (Y ^ t) ×ˢ R Y).filter (fun x => x.1 * x.2 = N)) : Set (ℕ × ℕ)) := by
            rintro ⟨n₁, a₁⟩ hx₁ ⟨n₂, a₂⟩ hx₂ hfst
            dsimp only at hfst
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, R,
              Finset.mem_Icc] at hx₁ hx₂
            have hn₁_pos : 0 < n₁ := by omega
            have ha : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left hn₁_pos
              (calc n₁ * a₁ = N := hx₁.2
                _ = n₂ * a₂ := hx₂.2.symm
                _ = n₁ * a₂ := by rw [hfst])
            exact Prod.ext hfst ha
          have hsub : ((R (Y ^ t) ×ˢ R Y).filter (fun x => x.1 * x.2 = N)).image Prod.fst ⊆
              N.divisors := by
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨⟨n, a⟩, hx, rfl⟩
            exact Nat.mem_divisors.mpr ⟨⟨a, (Finset.mem_filter.mp hx).2.symm⟩, by omega⟩
          have hsum_img : ∑ x ∈ (R (Y ^ t) ×ˢ R Y).filter (fun x => x.1 * x.2 = N),
              ((t : ℝ) ^ bigOmega x.1) =
              ∑ d ∈ ((R (Y ^ t) ×ˢ R Y).filter (fun x => x.1 * x.2 = N)).image Prod.fst,
                ((t : ℝ) ^ bigOmega d) := (Finset.sum_image (f := fun d => ((t : ℝ) ^ bigOmega d)) hinj).symm
          rw [hsum_img]
          calc ∑ d ∈ ((R (Y ^ t) ×ˢ R Y).filter (fun x => x.1 * x.2 = N)).image Prod.fst,
                ((t : ℝ) ^ bigOmega d)
              ≤ ∑ d ∈ N.divisors, ((t : ℝ) ^ bigOmega d) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ ≤ (((t + 1 : ℕ) : ℝ) ^ bigOmega N) := by
                exact_mod_cast sum_divisors_pow_bigOmega_le t N ht hN_pos

private lemma log_le_harmonic (M : ℕ) :
    Real.log ((M : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
  induction M with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hstep : Real.log (((t + 1 : ℕ) : ℝ) + 1) - Real.log ((t : ℝ) + 1) ≤
        1 / ((t + 1 : ℕ) : ℝ) := by
      push_cast
      rw [← Real.log_div (by linarith) ht1.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (t : ℝ) + 1 + 1) ht1)
      have hdiv : ((t : ℝ) + 1 + 1) / ((t : ℝ) + 1) - 1 = 1 / ((t : ℝ) + 1) := by
        field_simp; ring
      linarith
    linarith

private lemma rough_harmonic_ge (P₀ Y : ℕ) :
    let W := ∏ p ∈ (Finset.Icc 1 P₀).filter Nat.Prime, p
    (1 / (2 * (W : ℝ))) * Real.log ((((Y - 1) / W : ℕ) : ℝ) + 1) ≤
      ∑ a ∈ (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / (a : ℝ) := by
  intro W
  have hW_pos : 1 ≤ W :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Finset.mem_filter.mp hp).2.ne_zero)
  let M := (Y - 1) / W
  let img := (Finset.Icc 1 M).image (fun m => W * m + 1)
  have hsub : img ⊆ (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : W * m ≤ W * M := Nat.mul_le_mul_left W hm.2
      have h2 : W * M ≤ Y - 1 := Nat.mul_div_le (Y - 1) W
      have hY1 : 1 ≤ Y := by
        by_contra hY0
        have : Y - 1 = 0 := by omega
        have : M = 0 := by dsimp [M]; rw [this]; simp
        omega
      omega
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpdvd := Nat.dvd_of_mem_primeFactors hp
      by_contra hle
      have hpW : p ∣ W := Finset.dvd_prod_of_mem id
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, by omega⟩, hpp⟩)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right (hpW.trans (dvd_mul_right W m))).mp hpdvd
      exact hpp.not_dvd_one hp1
  have hinj : Set.InjOn (fun m => W * m + 1) (Finset.Icc 1 M : Set ℕ) := by
    intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)
  have h1 : (1 / (2 * (W : ℝ))) * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤
      ∑ a ∈ img, (1 : ℝ) / (a : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_image hinj]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    have hWR : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
    have hleft : (1 / (2 * (W : ℝ))) * (1 / (m : ℝ)) = 1 / (2 * (W : ℝ) * (m : ℝ)) := by ring
    rw [hleft]
    push_cast
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have h2 : ∑ a ∈ img, (1 : ℝ) / (a : ℝ) ≤
      ∑ a ∈ (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / (a : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h3 := log_le_harmonic M
  have hW_posR : (0 : ℝ) < 1 / (2 * (W : ℝ)) := by positivity
  calc (1 / (2 * (W : ℝ))) * Real.log ((M : ℝ) + 1)
      ≤ (1 / (2 * (W : ℝ))) * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) :=
        mul_le_mul_of_nonneg_left h3 hW_posR.le
    _ ≤ ∑ a ∈ img, (1 : ℝ) / (a : ℝ) := h1
    _ ≤ _ := h2

/-! ### Section 4: CRT Counting of `r`-Tuple Divisibility on `[N, 2N)` -/

private def tupleDiv (shifts : Finset ℕ) (q t : ℕ) : Prop :=
  ∀ p ∈ q.primeFactors, ∃ a ∈ shifts, p ∣ t + a

private instance (shifts : Finset ℕ) (q t : ℕ) : Decidable (tupleDiv shifts q t) := by
  unfold tupleDiv; infer_instance

private lemma card_tupleDiv_prime (shifts : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hdist : ∀ a ∈ shifts, ∀ b ∈ shifts, a ≡ b [MOD p] → a = b) :
    ((Finset.range p).filter (fun t => ∃ a ∈ shifts, p ∣ t + a)).card = shifts.card := by
  symm
  refine Finset.card_bij (fun a _ => (p - a % p) % p) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hp.pos, a, ha, ?_⟩
    have hlt : a % p < p := Nat.mod_lt a hp.pos
    have hmod : ((p - a % p) % p + a) % p = 0 := by
      have h1 : ((p - a % p) % p + a) % p = (p - a % p + a % p) % p := by
        rw [Nat.add_mod, Nat.mod_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [h1, Nat.sub_add_cancel hlt.le, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero hmod
  · intro a₁ ha₁ a₂ ha₂ heq
    apply hdist a₁ ha₁ a₂ ha₂
    change a₁ % p = a₂ % p
    have h1 : a₁ % p < p := Nat.mod_lt a₁ hp.pos
    have h2 : a₂ % p < p := Nat.mod_lt a₂ hp.pos
    by_cases hz1 : a₁ % p = 0 <;> by_cases hz2 : a₂ % p = 0
    · omega
    · rw [hz1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (show p - a₂ % p < p by omega)] at heq
      omega
    · rw [hz2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (show p - a₁ % p < p by omega)] at heq
      omega
    · rw [Nat.mod_eq_of_lt (show p - a₁ % p < p by omega),
        Nat.mod_eq_of_lt (show p - a₂ % p < p by omega)] at heq
      omega
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    rcases ht.2 with ⟨a, ha, hdvd⟩
    refine ⟨a, ha, ?_⟩
    have hmod : (t + a) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hta : (t + a % p) % p = 0 := by
      rwa [Nat.add_mod, Nat.mod_eq_of_lt ht.1] at hmod
    have ha_lt : a % p < p := Nat.mod_lt a hp.pos
    by_cases hz : a % p = 0
    · rw [hz, Nat.sub_zero, Nat.mod_self]
      rw [hz, add_zero, Nat.mod_eq_of_lt ht.1] at hta
      exact hta.symm
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hsum : t + a % p = p := by
        have hlt2 : t + a % p < 2 * p := by omega
        have hpos : 0 < t + a % p := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hta
        have hk1 : k = 1 := by nlinarith
        nlinarith
      omega

private lemma card_tupleDiv_range (shifts : Finset ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ∀ a ∈ shifts, ∀ b ∈ shifts, a ≡ b [MOD p] → a = b) :
    ((Finset.range (∏ p ∈ S, p)).filter
      (fun t => ∀ p ∈ S, ∃ a ∈ shifts, p ∣ t + a)).card = shifts.card ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : (Finset.range (∏ p ∈ (∅ : Finset ℕ), p)).filter
        (fun t => ∀ p ∈ (∅ : Finset ℕ), ∃ a ∈ shifts, p ∣ t + a) = {0} := by
      ext x; simp
    rw [h1]; simp
  | @insert p S hp_not ih =>
    have hp_info := hS p (Finset.mem_insert_self p S)
    have hp : p.Prime := hp_info.1
    have hS' : ∀ q ∈ S, q.Prime ∧ ∀ a ∈ shifts, ∀ b ∈ shifts, a ≡ b [MOD q] → a = b :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not, Finset.card_insert_of_notMem hp_not, pow_succ']
    set M := ∏ q ∈ S, q
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => (hS' q hq).1.pos
    have hcop : p.Coprime M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hS' q hq).1).mpr (fun heq => hp_not (heq ▸ hq))
    have hprod : (((Finset.range p).filter (fun t => ∃ a ∈ shifts, p ∣ t + a)) ×ˢ
        ((Finset.range M).filter (fun t => ∀ q ∈ S, ∃ a ∈ shifts, q ∣ t + a))).card =
        shifts.card * shifts.card ^ S.card := by
      rw [Finset.card_product, card_tupleDiv_prime shifts hp hp_info.2, ih hS']
    rw [← hprod]
    refine Finset.card_bij (fun t _ => (t % p, t % M)) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt t hp.pos, ?_⟩, ⟨Nat.mod_lt t hM_pos, ?_⟩⟩
      · obtain ⟨a, ha, hdvd⟩ := ht.2 p (Finset.mem_insert_self p S)
        refine ⟨a, ha, ?_⟩
        exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hdvd)
      · intro q hq
        obtain ⟨a, ha, hdvd⟩ := ht.2 q (Finset.mem_insert_of_mem hq)
        have hqM : q ∣ M := Finset.dvd_prod_of_mem id hq
        refine ⟨a, ha, ?_⟩
        exact Nat.dvd_of_mod_eq_zero (by
          rw [Nat.add_mod, Nat.mod_mod_of_dvd t hqM, ← Nat.add_mod]
          exact Nat.mod_eq_zero_of_dvd hdvd)
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
      have h1 : t₁ ≡ t₂ [MOD p] := congrArg Prod.fst heq
      have h2 : t₁ ≡ t₂ [MOD M] := congrArg Prod.snd heq
      have h12 : t₁ ≡ t₂ [MOD p * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      change t₁ % (p * M) = t₂ % (p * M) at h12
      rwa [Nat.mod_eq_of_lt ht₁.1, Nat.mod_eq_of_lt ht₂.1] at h12
    · rintro ⟨r₁, r₂⟩ hr
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range] at hr
      let cr := Nat.chineseRemainder hcop r₁ r₂
      let t := cr.val % (p * M)
      have ht_lt : t < p * M := Nat.mod_lt _ (Nat.mul_pos hp.pos hM_pos)
      have ht_m1 : t % p = r₁ := by
        have h1 : t ≡ cr.val [MOD p] :=
          ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr (Nat.mod_modEq _ _)).1
        change t % p = cr.val % p at h1
        rw [h1, cr.property.1, Nat.mod_eq_of_lt hr.1.1]
      have ht_m2 : t % M = r₂ := by
        have h2 : t ≡ cr.val [MOD M] :=
          ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr (Nat.mod_modEq _ _)).2
        change t % M = cr.val % M at h2
        rw [h2, cr.property.2, Nat.mod_eq_of_lt hr.2.1]
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, ?_⟩, Prod.ext ht_m1 ht_m2⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · obtain ⟨a, ha, hdvd⟩ := hr.1.2
        have hr1 : r₁ < q := hr.1.1
        have hdvd' : q ∣ r₁ + a := hdvd
        refine ⟨a, ha, Nat.dvd_of_mod_eq_zero ?_⟩
        rw [Nat.add_mod, ht_m1, ← Nat.mod_eq_of_lt hr1, ← Nat.add_mod]
        exact Nat.mod_eq_zero_of_dvd hdvd'
      · obtain ⟨a, ha, hdvd⟩ := hr.2.2 q hqS
        have hdvd' : q ∣ r₂ + a := hdvd
        have hqM : q ∣ M := Finset.dvd_prod_of_mem id hqS
        refine ⟨a, ha, Nat.dvd_of_mod_eq_zero ?_⟩
        rw [Nat.add_mod, ← Nat.mod_mod_of_dvd t hqM, ht_m2, ← Nat.add_mod]
        exact Nat.mod_eq_zero_of_dvd hdvd'

private lemma card_tupleDiv_Ico_sub_le (shifts : Finset ℕ) (N q : ℕ)
    (hq_sf : Squarefree q)
    (hdist : ∀ p ∈ q.primeFactors, ∀ a ∈ shifts, ∀ b ∈ shifts, a ≡ b [MOD p] → a = b) :
    |(((Finset.Ico N (2 * N)).filter (tupleDiv shifts q)).card : ℝ) -
        (N : ℝ) * hVal shifts.card q| ≤ (shifts.card : ℝ) ^ q.primeFactors.card := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_sf.ne_zero
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hper : ∀ t : ℕ, tupleDiv shifts q t ↔ tupleDiv shifts q (t % q) := by
    intro t
    unfold tupleDiv
    refine forall₂_congr fun p hp => exists_congr fun a => and_congr_right fun _ => ?_
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    constructor <;> intro h
    · exact Nat.dvd_of_mod_eq_zero (by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd t hpq, ← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h)
    · exact Nat.dvd_of_mod_eq_zero (by
        rw [Nat.add_mod, ← Nat.mod_mod_of_dvd t hpq, ← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h)
  let B := ((Finset.range q).filter (tupleDiv shifts q)).card
  have hB_eq : B = shifts.card ^ q.primeFactors.card := by
    have hq_eq : ∏ p ∈ q.primeFactors, p = q := prod_primeFactors_of_squarefree hq_sf
    have h1 : B = ((Finset.range (∏ p ∈ q.primeFactors, p)).filter
        (fun t => ∀ p ∈ q.primeFactors, ∃ a ∈ shifts, p ∣ t + a)).card := by
      dsimp only [B]
      rw [hq_eq]
      rfl
    rw [h1]
    exact card_tupleDiv_range shifts q.primeFactors fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, hdist p hp⟩
  -- Period counting on any block [A, A + q)
  have hblock : ∀ A : ℕ, ((Finset.Ico A (A + q)).filter (tupleDiv shifts q)).card = B := by
    intro A
    refine Finset.card_bij (fun t _ => t % q) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt t hq_pos), (hper t).mp ht.2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
      have h1 : t₁ % q = t₂ % q := heq
      have hdiv1 : q * (t₁ / q) + t₁ % q = t₁ := Nat.div_add_mod t₁ q
      have hdiv2 : q * (t₂ / q) + t₂ % q = t₂ := Nat.div_add_mod t₂ q
      have hq1 : t₁ / q = t₂ / q := by nlinarith
      nlinarith
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      let t := A + (r + q - A % q) % q
      have ht_mod : t % q = r := by
        dsimp only [t]
        have hA_lt : A % q < q := Nat.mod_lt A hq_pos
        have h1 : A % q + (r + q - A % q) = r + q := by omega
        have h2 : (A + (r + q - A % q) % q) % q = (A % q + (r + q - A % q)) % q := by
          rw [Nat.add_mod, Nat.mod_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        rw [h2, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, (hper t).mpr (ht_mod ▸ hr.2)⟩, ht_mod⟩
      have := Nat.mod_lt (r + q - A % q) hq_pos
      omega
  have hmult : ∀ m : ℕ, ((Finset.Ico N (N + m * q)).filter (tupleDiv shifts q)).card = m * B := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hsplit : Finset.Ico N (N + (j + 1) * q) =
          Finset.Ico N (N + j * q) ∪ Finset.Ico (N + j * q) (N + j * q + q) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ico]
        have : (j + 1) * q = j * q + q := by ring
        omega
      have hdisj : Disjoint (Finset.Ico N (N + j * q)) (Finset.Ico (N + j * q) (N + j * q + q)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Ico] at hx1 hx2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj), ih, hblock (N + j * q)]
      ring
  let m := N / q
  have hlo_sub : Finset.Ico N (N + m * q) ⊆ Finset.Ico N (2 * N) := by
    intro x hx
    rw [Finset.mem_Ico] at hx ⊢
    have : m * q ≤ N := Nat.div_mul_le_self N q
    omega
  have hhi_sub : Finset.Ico N (2 * N) ⊆ Finset.Ico N (N + (m + 1) * q) := by
    intro x hx
    rw [Finset.mem_Ico] at hx ⊢
    have hlt : N < (m + 1) * q := by
      dsimp only [m]
      rw [mul_comm]
      exact Nat.lt_mul_div_succ N hq_pos
    omega
  have hcard_lo : m * B ≤ ((Finset.Ico N (2 * N)).filter (tupleDiv shifts q)).card := by
    rw [← hmult m]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hlo_sub)
  have hcard_hi : ((Finset.Ico N (2 * N)).filter (tupleDiv shifts q)).card ≤ (m + 1) * B := by
    rw [← hmult (m + 1)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hhi_sub)
  have hval_eq : hVal shifts.card q = (B : ℝ) / (q : ℝ) := by
    rw [hB_eq]
    unfold hVal
    rw [Finset.prod_div_distrib, Finset.prod_const]
    have hq_prod : ∏ p ∈ q.primeFactors, (p : ℝ) = (q : ℝ) := by
      rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hq_sf]
    rw [hq_prod]
    push_cast; rfl
  have hm_lo : (N : ℝ) / (q : ℝ) - 1 < (m : ℝ) := by
    have hlt : N < (m + 1) * q := by
      dsimp only [m]
      rw [mul_comm]
      exact Nat.lt_mul_div_succ N hq_pos
    have hltR : (N : ℝ) < ((m : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hlt
    have : (N : ℝ) / (q : ℝ) < (m : ℝ) + 1 := (div_lt_iff₀ hqR).mpr hltR
    linarith
  have hm_hi : (m : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
    have hle : (m : ℝ) * (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N q
    exact (le_div_iff₀ hqR).mpr hle
  have hcard_loR : (m : ℝ) * (B : ℝ) ≤ (((Finset.Ico N (2 * N)).filter (tupleDiv shifts q)).card : ℝ) := by
    exact_mod_cast hcard_lo
  have hcard_hiR : (((Finset.Ico N (2 * N)).filter (tupleDiv shifts q)).card : ℝ) ≤ ((m : ℝ) + 1) * (B : ℝ) := by
    exact_mod_cast hcard_hi
  have hBR : (B : ℝ) = (shifts.card : ℝ) ^ q.primeFactors.card := by exact_mod_cast hB_eq
  rw [hval_eq, ← hBR, abs_le]
  have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have h1 : ((N : ℝ) / (q : ℝ) - 1) * (B : ℝ) ≤ (m : ℝ) * (B : ℝ) :=
    mul_le_mul_of_nonneg_right hm_lo.le hB_nonneg
  have h2 : ((m : ℝ) + 1) * (B : ℝ) ≤ ((N : ℝ) / (q : ℝ) + 1) * (B : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hB_nonneg
  constructor <;> nlinarith [show (N : ℝ) * ((B : ℝ) / (q : ℝ)) = ((N : ℝ) / (q : ℝ)) * (B : ℝ) by ring]

/-! ### Section 5: Selberg Sieve Upper Bound for `shifts` on `[N, 2N)` -/

private lemma selberg_tuple_upper_bound (P₀ N z : ℕ) (shifts : Finset ℕ)
    (hr : 1 ≤ shifts.card) (hP : shifts.card ≤ P₀) (hz1 : 1 ≤ z) (hzN : z < N)
    (hdist : ∀ p : ℕ, p.Prime → P₀ < p → ∀ a ∈ shifts, ∀ b ∈ shifts, a ≡ b [MOD p] → a = b) :
    (((Finset.Ico N (2 * N)).filter (fun t => ∀ a ∈ shifts, (t + a).Prime)).card : ℝ) ≤
      (N : ℝ) / selbergS P₀ shifts.card z + (z : ℝ) ^ 4 := by
  let r := shifts.card
  let D := sieveSet P₀ z
  let T := (Finset.Ico N (2 * N)).filter (fun t => ∀ a ∈ shifts, (t + a).Prime)
  let lam := selbergLam P₀ r z
  -- For every t ∈ T, the Selberg sum equals 1
  have hT_one : ∀ t ∈ T, (∑ e ∈ D, if tupleDiv shifts e t then lam e else 0) = 1 := by
    intro t ht
    have ht_info := Finset.mem_filter.mp ht
    have ht_ge : N ≤ t := (Finset.mem_Ico.mp ht_info.1).1
    have hterm : ∀ e ∈ D, (if tupleDiv shifts e t then lam e else 0) = if e = 1 then 1 else 0 := by
      intro e he
      by_cases he1 : e = 1
      · subst he1
        have htd : tupleDiv shifts 1 t := by simp [tupleDiv]
        rw [if_pos htd, if_pos rfl]
        exact selbergLam_one P₀ r z hr hP hz1
      · have hntd : ¬ tupleDiv shifts e t := by
          intro htd
          have he_pos : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
          have he_le : e ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).2
          have hp_mem : e.minFac ∈ e.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he1, Nat.minFac_dvd e, by omega⟩
          obtain ⟨a, ha, hdvd⟩ := htd e.minFac hp_mem
          have hpr : (t + a).Prime := ht_info.2 a ha
          have hp_prime : e.minFac.Prime := Nat.minFac_prime he1
          have hp_le : e.minFac ≤ z := (Nat.le_of_dvd (by omega) (Nat.minFac_dvd e)).trans he_le
          have hlt : e.minFac < t + a := by omega
          rcases hpr.eq_one_or_self_of_dvd e.minFac hdvd with h1 | hself
          · exact hp_prime.ne_one h1
          · omega
        rw [if_neg hntd, if_neg he1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [D, one_mem_sieveSet hz1]
  have hcard_le : (T.card : ℝ) ≤
      ∑ t ∈ Finset.Ico N (2 * N), (∑ e ∈ D, if tupleDiv shifts e t then lam e else 0) ^ 2 := by
    have h1 : (T.card : ℝ) = ∑ t ∈ T, (∑ e ∈ D, if tupleDiv shifts e t then lam e else 0) ^ 2 := by
      have : ∑ t ∈ T, (∑ e ∈ D, if tupleDiv shifts e t then lam e else 0) ^ 2 = ∑ _ ∈ T, (1 : ℝ) :=
        Finset.sum_congr rfl fun t ht => by rw [hT_one t ht, one_pow]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  -- Expand the square and swap summation order
  have hexpand : ∑ t ∈ Finset.Ico N (2 * N), (∑ e ∈ D, if tupleDiv shifts e t then lam e else 0) ^ 2 =
      ∑ e₁ ∈ D, ∑ e₂ ∈ D, lam e₁ * lam e₂ *
        (((Finset.Ico N (2 * N)).filter (tupleDiv shifts (Nat.lcm e₁ e₂))).card : ℝ) := by
    have hsq : ∀ t ∈ Finset.Ico N (2 * N),
        (∑ e ∈ D, if tupleDiv shifts e t then lam e else 0) ^ 2 =
        ∑ e₁ ∈ D, ∑ e₂ ∈ D,
          if tupleDiv shifts (Nat.lcm e₁ e₂) t then lam e₁ * lam e₂ else 0 := by
      intro t _
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => ?_
      have he₁_ne : e₁ ≠ 0 := (Finset.mem_filter.mp he₁).2.1.ne_zero
      have he₂_ne : e₂ ≠ 0 := (Finset.mem_filter.mp he₂).2.1.ne_zero
      have hiff : tupleDiv shifts (Nat.lcm e₁ e₂) t ↔ tupleDiv shifts e₁ t ∧ tupleDiv shifts e₂ t := by
        unfold tupleDiv
        rw [primeFactors_lcm he₁_ne he₂_ne]
        simp only [Finset.mem_union]
        exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
          fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
      by_cases h1 : tupleDiv shifts e₁ t <;> by_cases h2 : tupleDiv shifts e₂ t
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mpr ⟨h1, h2⟩)]
      · rw [if_pos h1, if_neg h2, mul_zero, if_neg (fun h => h2 (hiff.mp h).2)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (hiff.mp h).1)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (hiff.mp h).1)]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Split into main term and error term
  let mainSum := ∑ e₁ ∈ D, ∑ e₂ ∈ D, lam e₁ * lam e₂ * ((N : ℝ) * hVal r (Nat.lcm e₁ e₂))
  let errSum := ∑ e₁ ∈ D, ∑ e₂ ∈ D, lam e₁ * lam e₂ *
    ((((Finset.Ico N (2 * N)).filter (tupleDiv shifts (Nat.lcm e₁ e₂))).card : ℝ) -
      (N : ℝ) * hVal r (Nat.lcm e₁ e₂))
  have hsplit : ∑ e₁ ∈ D, ∑ e₂ ∈ D, lam e₁ * lam e₂ *
        (((Finset.Ico N (2 * N)).filter (tupleDiv shifts (Nat.lcm e₁ e₂))).card : ℝ) =
      mainSum + errSum := by
    dsimp only [mainSum, errSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₂ _ => by ring
  have hmain_eq : mainSum = (N : ℝ) / selbergS P₀ r z := by
    dsimp only [mainSum]
    have hfactor : ∑ e₁ ∈ D, ∑ e₂ ∈ D, lam e₁ * lam e₂ * ((N : ℝ) * hVal r (Nat.lcm e₁ e₂)) =
        (N : ℝ) * ∑ e₁ ∈ D, ∑ e₂ ∈ D, lam e₁ * lam e₂ * hVal r (Nat.lcm e₁ e₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => by ring
    rw [hfactor, selberg_diag P₀ r z hr hP hz1]
    ring
  have herr_le : errSum ≤ (z : ℝ) ^ 4 := by
    have hterm_le : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
        lam e₁ * lam e₂ *
          ((((Finset.Ico N (2 * N)).filter (tupleDiv shifts (Nat.lcm e₁ e₂))).card : ℝ) -
            (N : ℝ) * hVal r (Nat.lcm e₁ e₂)) ≤ (z : ℝ) ^ 2 := by
      intro e₁ he₁ e₂ he₂
      have he₁_info := Finset.mem_filter.mp he₁
      have he₂_info := Finset.mem_filter.mp he₂
      have he₁_ne : e₁ ≠ 0 := he₁_info.2.1.ne_zero
      have he₂_ne : e₂ ≠ 0 := he₂_info.2.1.ne_zero
      have hlcm_sf : Squarefree (Nat.lcm e₁ e₂) := by
        have hlcm_pf := primeFactors_lcm he₁_ne he₂_ne
        have h1 : ∀ p : ℕ, p.Prime → ¬ p * p ∣ Nat.lcm e₁ e₂ := by
          intro p hp hp2
          have hmul : Nat.gcd e₁ e₂ * Nat.lcm e₁ e₂ = e₁ * e₂ := Nat.gcd_mul_lcm e₁ e₂
          have hcop_or : p ^ 2 ∣ e₁ ∨ p ^ 2 ∣ e₂ := by
            -- lcm has exponent max(v_p(e1), v_p(e2)) ≤ 1 since e1, e2 squarefree
            have hle1 : e₁.factorization p ≤ 1 := by
              by_contra hgt
              have hsq : p * p ∣ e₁ := by
                have := (hp.pow_dvd_iff_le_factorization he₁_ne).mpr (by omega : 2 ≤ e₁.factorization p)
                simpa [sq] using this
              have := Nat.isUnit_iff.mp (he₁_info.2.1 p hsq)
              have := hp.two_le; omega
            have hle2 : e₂.factorization p ≤ 1 := by
              by_contra hgt
              have hsq : p * p ∣ e₂ := by
                have := (hp.pow_dvd_iff_le_factorization he₂_ne).mpr (by omega : 2 ≤ e₂.factorization p)
                simpa [sq] using this
              have := Nat.isUnit_iff.mp (he₂_info.2.1 p hsq)
              have := hp.two_le; omega
            have hlcm_fac : (Nat.lcm e₁ e₂).factorization p = max (e₁.factorization p) (e₂.factorization p) := by
              have h := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_lcm he₁_ne he₂_ne)
              simpa [Finsupp.sup_apply] using h
            have hge2 : 2 ≤ (Nat.lcm e₁ e₂).factorization p := by
              have hsq' : p ^ 2 ∣ Nat.lcm e₁ e₂ := by simpa [sq] using hp2
              exact (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero he₁_ne he₂_ne)).mp hsq'
            omega
          rcases hcop_or with h | h
          · exact hp.ne_one (Nat.isUnit_iff.mp (he₁_info.2.1 p (by simpa [sq] using h)))
          · exact hp.ne_one (Nat.isUnit_iff.mp (he₂_info.2.1 p (by simpa [sq] using h)))
        rw [Nat.squarefree_iff_prime_squarefree]
        exact h1
      have hlcm_P : ∀ p ∈ (Nat.lcm e₁ e₂).primeFactors, P₀ < p := by
        intro p hp
        rw [primeFactors_lcm he₁_ne he₂_ne, Finset.mem_union] at hp
        exact hp.elim (he₁_info.2.2 p) (he₂_info.2.2 p)
      have hcount := card_tupleDiv_Ico_sub_le shifts N (Nat.lcm e₁ e₂) hlcm_sf
        (fun p hp => hdist p (Nat.prime_of_mem_primeFactors hp) (hlcm_P p hp))
      have hlam1 : |lam e₁| ≤ 1 := abs_selbergLam_le_one P₀ r z e₁ hr hP hz1 he₁
      have hlam2 : |lam e₂| ≤ 1 := abs_selbergLam_le_one P₀ r z e₂ hr hP hz1 he₂
      have hrpow_le : (r : ℝ) ^ (Nat.lcm e₁ e₂).primeFactors.card ≤ (z : ℝ) ^ 2 := by
        have hnat : r ^ (Nat.lcm e₁ e₂).primeFactors.card ≤ Nat.lcm e₁ e₂ := by
          calc r ^ (Nat.lcm e₁ e₂).primeFactors.card
              = ∏ _ ∈ (Nat.lcm e₁ e₂).primeFactors, r := (Finset.prod_const r).symm
            _ ≤ ∏ p ∈ (Nat.lcm e₁ e₂).primeFactors, p := by
                refine Finset.prod_le_prod' fun p hp => ?_
                have := hlcm_P p hp; omega
            _ = Nat.lcm e₁ e₂ := prod_primeFactors_of_squarefree hlcm_sf
        have hlcm_le : Nat.lcm e₁ e₂ ≤ z ^ 2 := by
          have h1 : Nat.lcm e₁ e₂ ≤ e₁ * e₂ :=
            Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero he₁_ne) (Nat.pos_of_ne_zero he₂_ne))
              (Nat.lcm_dvd (dvd_mul_right e₁ e₂) (dvd_mul_left e₂ e₁))
          have he1_le : e₁ ≤ z := (Finset.mem_Icc.mp he₁_info.1).2
          have he2_le : e₂ ≤ z := (Finset.mem_Icc.mp he₂_info.1).2
          calc Nat.lcm e₁ e₂ ≤ e₁ * e₂ := h1
            _ ≤ z * z := Nat.mul_le_mul he1_le he2_le
            _ = z ^ 2 := (sq z).symm
        exact_mod_cast hnat.trans hlcm_le
      calc lam e₁ * lam e₂ *
              ((((Finset.Ico N (2 * N)).filter (tupleDiv shifts (Nat.lcm e₁ e₂))).card : ℝ) -
                (N : ℝ) * hVal r (Nat.lcm e₁ e₂))
          ≤ |lam e₁ * lam e₂ *
              ((((Finset.Ico N (2 * N)).filter (tupleDiv shifts (Nat.lcm e₁ e₂))).card : ℝ) -
                (N : ℝ) * hVal r (Nat.lcm e₁ e₂))| := le_abs_self _
        _ = |lam e₁| * |lam e₂| *
              |(((Finset.Ico N (2 * N)).filter (tupleDiv shifts (Nat.lcm e₁ e₂))).card : ℝ) -
                (N : ℝ) * hVal r (Nat.lcm e₁ e₂)| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * (z : ℝ) ^ 2 := by
            have h12 : |lam e₁| * |lam e₂| ≤ 1 * 1 :=
              mul_le_mul hlam1 hlam2 (abs_nonneg _) zero_le_one
            exact mul_le_mul h12 (hcount.trans hrpow_le) (abs_nonneg _) (by norm_num)
        _ = (z : ℝ) ^ 2 := by ring
    have hD_card : (D.card : ℝ) ≤ (z : ℝ) := by
      have h1 : D.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at h1
      exact_mod_cast (show D.card ≤ z by omega)
    calc errSum
        ≤ ∑ _ ∈ D, ∑ _ ∈ D, (z : ℝ) ^ 2 :=
          Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun e₂ he₂ => hterm_le e₁ he₁ e₂ he₂
      _ = (D.card : ℝ) * ((D.card : ℝ) * (z : ℝ) ^ 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) := by
          have h1 : (D.card : ℝ) * (z : ℝ) ^ 2 ≤ (z : ℝ) * (z : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hD_card (sq_nonneg _)
          exact mul_le_mul hD_card h1 (by positivity) (Nat.cast_nonneg z)
      _ = (z : ℝ) ^ 4 := by ring
  linarith

/-! ### Section 6: Elementary Growth Bounds and Main Assembly -/

private lemma mul_succ_le_two_pow (C m : ℕ) (hm : 2 * C + 4 ≤ m) :
    C * (m + 1) ≤ 2 ^ m := by
  have hbase : ∀ c : ℕ, c * (2 * c + 5) ≤ 2 ^ (2 * c + 4) := by
    intro c
    induction c with
    | zero => decide
    | succ t ih =>
      by_cases ht : t = 0
      · subst ht; decide
      · have ht1 : 1 ≤ t := by omega
        have h1 : (t + 1) * (2 * (t + 1) + 5) ≤ 4 * (t * (2 * t + 5)) := by nlinarith
        have h2 : 2 ^ (2 * (t + 1) + 4) = 4 * 2 ^ (2 * t + 4) := by
          rw [show 2 * (t + 1) + 4 = (2 * t + 4) + 2 by omega, pow_add]; ring
        linarith [Nat.mul_le_mul_left 4 ih]
  induction m, hm using Nat.le_induction with
  | base => exact hbase C
  | succ t ht ih =>
    have h1 : C * (t + 2) ≤ 2 * (C * (t + 1)) := by nlinarith
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    linarith [Nat.mul_le_mul_left 2 ih]

private lemma pow_succ_le_two_pow_div_five (r k : ℕ) (hr : 1 ≤ r)
    (hk : 5 * r * (10 * r + 4) ≤ k) : (k + 1) ^ r ≤ 2 ^ (k / 5) := by
  let m := k / (5 * r)
  have hm : 2 * (5 * r) + 4 ≤ m := by
    have : 10 * r + 4 ≤ k / (5 * r) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  have h1 : k + 1 ≤ 5 * r * (m + 1) := by
    have := Nat.lt_mul_div_succ k (show 0 < 5 * r by omega)
    dsimp only [m]
    omega
  have h2 : 5 * r * (m + 1) ≤ 2 ^ m := mul_succ_le_two_pow (5 * r) m hm
  have h3 : (k + 1) ^ r ≤ (2 ^ m) ^ r := Nat.pow_le_pow_left (h1.trans h2) r
  have h4 : m * r ≤ k / 5 := by
    have : m * (5 * r) ≤ k := Nat.div_mul_le_self k (5 * r)
    have : 5 * (m * r) ≤ k := by nlinarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr (by linarith)
  calc (k + 1) ^ r ≤ (2 ^ m) ^ r := h3
    _ = 2 ^ (m * r) := (pow_mul 2 m r).symm
    _ ≤ 2 ^ (k / 5) := Nat.pow_le_pow_right (by decide) h4

private lemma selbergS_lower_bound (P₀ r : ℕ) (hr : 1 ≤ r) (hP : r ≤ P₀) :
    ∃ (u₁ K₁ : ℕ), ∀ k ≥ K₁,
      ((k + 1 : ℝ) ^ r) ≤ (u₁ : ℝ) * selbergS P₀ r (2 ^ (k / 5)) := by
  let W := ∏ p ∈ (Finset.Icc 1 P₀).filter Nat.Prime, p
  have hW_pos : 1 ≤ W :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Finset.mem_filter.mp hp).2.ne_zero)
  let B := Nat.log 2 (2 * W) + 2
  let K₁ := 20 * r * (B + 2)
  let u₁ := (80 * r * W) ^ r
  refine ⟨u₁, K₁, fun k hk => ?_⟩
  let z := 2 ^ (k / 5)
  let Y := 2 ^ (k / (5 * r))
  have hYr_le : Y ^ r ≤ z := by
    dsimp only [Y, z]
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by decide) ?_
    have h1 : (k / (5 * r)) * (5 * r) ≤ k := Nat.div_mul_le_self k (5 * r)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr (by nlinarith)
  have h1 : (∑ a ∈ (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p),
      (1 : ℝ) / (a : ℝ)) ^ r ≤ selbergS P₀ r z := by
    calc (∑ a ∈ (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p),
          (1 : ℝ) / (a : ℝ)) ^ r
        ≤ ∑ n ∈ (Finset.Icc 1 (Y ^ r)).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p),
            ((r : ℝ) ^ bigOmega n) / (n : ℝ) :=
          pow_rough_harmonic_le_sum_bigOmega P₀ Y r hr
      _ ≤ ∑ n ∈ (Finset.Icc 1 z).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p),
            ((r : ℝ) ^ bigOmega n) / (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          exact ⟨⟨hn.1.1, hn.1.2.trans hYr_le⟩, hn.2⟩
      _ ≤ selbergS P₀ r z := sum_rough_rpow_bigOmega_le_selbergS P₀ r z hP
  have hk' : 20 * r * (B + 2) ≤ k := hk
  -- Show (Y - 1) / W + 1 ≥ 2 ^ (k / (10 * r))
  have he_ge : B ≤ k / (10 * r) := by
    have : (10 * r) * B ≤ k := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have h2B : 2 * W < 2 ^ B := by
    dsimp only [B]
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * W)
    have hle : 2 ^ (Nat.log 2 (2 * W) + 1) ≤ 2 ^ (Nat.log 2 (2 * W) + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hhalf_exp : k / (10 * r) + B ≤ k / (5 * r) := by
    have h1 : 2 * (k / (10 * r)) ≤ k / (5 * r) := by
      have : (k / (10 * r)) * (10 * r) ≤ k := Nat.div_mul_le_self k (10 * r)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  have hM_ge : 2 ^ (k / (10 * r)) ≤ (Y - 1) / W + 1 := by
    have hY_ge : 2 ^ (k / (10 * r)) * (2 * W) ≤ Y := by
      calc 2 ^ (k / (10 * r)) * (2 * W)
          ≤ 2 ^ (k / (10 * r)) * 2 ^ B := Nat.mul_le_mul_left _ h2B.le
        _ = 2 ^ (k / (10 * r) + B) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (k / (5 * r)) := Nat.pow_le_pow_right (by decide) hhalf_exp
    have h2pow : 1 ≤ 2 ^ (k / (10 * r)) := Nat.one_le_pow _ _ (by decide)
    have hY1 : 2 ^ (k / (10 * r)) * W ≤ Y - 1 := by
      have hposW : 1 ≤ 2 ^ (k / (10 * r)) * W :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hmul2 : 2 ^ (k / (10 * r)) * (2 * W) = 2 * (2 ^ (k / (10 * r)) * W) := by ring
      omega
    have hdiv : 2 ^ (k / (10 * r)) ≤ (Y - 1) / W :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hY1
    omega
  have hlog_ge : ((k + 1 : ℝ) / (40 * (r : ℝ))) ≤
      Real.log ((((Y - 1) / W : ℕ) : ℝ) + 1) := by
    have h2m_pos : (0 : ℝ) < ((2 ^ (k / (10 * r)) : ℕ) : ℝ) := by positivity
    have hM_geR : ((2 ^ (k / (10 * r)) : ℕ) : ℝ) ≤ (((Y - 1) / W : ℕ) : ℝ) + 1 := by
      exact_mod_cast hM_ge
    have hlog1 : Real.log ((2 ^ (k / (10 * r)) : ℕ) : ℝ) ≤
        Real.log ((((Y - 1) / W : ℕ) : ℝ) + 1) := Real.log_le_log h2m_pos hM_geR
    have hlog2 : Real.log ((2 ^ (k / (10 * r)) : ℕ) : ℝ) =
        ((k / (10 * r) : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hdiv_ge : ((k + 1 : ℝ) / (20 * (r : ℝ))) ≤ ((k / (10 * r) : ℕ) : ℝ) := by
      have hk_ge : 20 * r ≤ k := by nlinarith
      have hlt : k < (k / (10 * r) + 1) * (10 * r) := by
        rw [mul_comm]; exact Nat.lt_mul_div_succ k (show 0 < 10 * r by omega)
      have h20 : k + 1 ≤ 20 * r * (k / (10 * r)) := by
        have hq : 2 ≤ k / (10 * r) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
        nlinarith
      have h20R : (k : ℝ) + 1 ≤ (20 * (r : ℝ)) * ((k / (10 * r) : ℕ) : ℝ) := by exact_mod_cast h20
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 20 * (r : ℝ))]
      linarith
    calc (k + 1 : ℝ) / (40 * (r : ℝ))
        = ((k + 1 : ℝ) / (20 * (r : ℝ))) * (1 / 2) := by ring
      _ ≤ ((k / (10 * r) : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul hdiv_ge hlog2_ge (by norm_num) (Nat.cast_nonneg _)
      _ = Real.log ((2 ^ (k / (10 * r)) : ℕ) : ℝ) := hlog2.symm
      _ ≤ Real.log ((((Y - 1) / W : ℕ) : ℝ) + 1) := hlog1
  have hrough := rough_harmonic_ge P₀ Y
  dsimp only at hrough
  have hstep : ((k + 1 : ℝ) / (80 * (r : ℝ) * (W : ℝ))) ≤
      ∑ a ∈ (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ n.primeFactors, P₀ < p), (1 : ℝ) / (a : ℝ) := by
    calc (k + 1 : ℝ) / (80 * (r : ℝ) * (W : ℝ))
        = (1 / (2 * (W : ℝ))) * ((k + 1 : ℝ) / (40 * (r : ℝ))) := by ring
      _ ≤ (1 / (2 * (W : ℝ))) * Real.log ((((Y - 1) / W : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ ≤ _ := hrough
  have hpow_le : ((k + 1 : ℝ) / (80 * (r : ℝ) * (W : ℝ))) ^ r ≤ selbergS P₀ r z :=
    (pow_le_pow_left₀ (by positivity) hstep r).trans h1
  rw [div_pow, div_le_iff₀ (by positivity)] at hpow_le
  have hu1_eq : (u₁ : ℝ) = (80 * (r : ℝ) * (W : ℝ)) ^ r := by
    dsimp only [u₁]; push_cast; ring
  rw [hu1_eq, mul_comm]
  exact hpow_le

end OEISA098058H2

theorem OMA.solution : OMA.R_oeis_a098058_R1_H2_R1_H2_R1.H2 := by
  intro L
  let D := 2 * ∏ j ∈ Finset.range (L + 2), (2 * j + 1)
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact Nat.mul_pos (by decide) (Finset.prod_pos fun j _ => by omega)
  let r := L + 2
  let P₀ := max (L * D) r
  have hr : 1 ≤ r := by omega
  have hP : r ≤ P₀ := le_max_right _ _
  obtain ⟨u₁, K₁, hS_lb⟩ := OEISA098058H2.selbergS_lower_bound P₀ r hr hP
  let K₂ := 5 * r * (10 * r + 4)
  refine ⟨u₁ + 1, max (max K₁ K₂) 10, fun k hk h hh _ hndvd => ?_⟩
  change h < L * D at hh
  change ¬ D ∣ h at hndvd
  have hk1 : K₁ ≤ k := ((le_max_left K₁ K₂).trans (le_max_left _ _)).trans hk
  have hk2 : K₂ ≤ k := ((le_max_right K₁ K₂).trans (le_max_left _ _)).trans hk
  have hk10 : 10 ≤ k := (le_max_right _ _).trans hk
  let N := 2 ^ k
  let z := 2 ^ (k / 5)
  have hz1 : 1 ≤ z := Nat.one_le_pow _ _ (by decide)
  have hzN : z < N := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  let shifts : Finset ℕ := insert h ((Finset.range (L + 1)).image (fun i => i * D))
  have hh_not : h ∉ (Finset.range (L + 1)).image (fun i => i * D) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact hndvd ⟨i, by linarith⟩
  have hshifts_card : shifts.card = r := by
    dsimp only [shifts, r]
    rw [Finset.card_insert_of_notMem hh_not, Finset.card_image_of_injective _ (fun i₁ i₂ heq =>
      Nat.eq_of_mul_eq_mul_right hD_pos heq), Finset.card_range]
  have hshifts_le : ∀ a ∈ shifts, a ≤ L * D := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · omega
    · rcases Finset.mem_image.mp ha' with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      exact Nat.mul_le_mul_right D (by omega)
  have hdist : ∀ p : ℕ, p.Prime → P₀ < p → ∀ a ∈ shifts, ∀ b ∈ shifts, a ≡ b [MOD p] → a = b := by
    intro p _ hp a ha b hb hmod
    have ha_lt : a < p := lt_of_le_of_lt ((hshifts_le a ha).trans (le_max_left _ _)) hp
    have hb_lt : b < p := lt_of_le_of_lt ((hshifts_le b hb).trans (le_max_left _ _)) hp
    change a % p = b % p at hmod
    rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
  have hcard_eq :
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun t => ∀ i : Fin (L + 1), (t + i.val * D).Prime)).filter
        (fun t => (t + h).Prime)).card =
      ((Finset.Ico N (2 * N)).filter (fun t => ∀ a ∈ shifts, (t + a).Prime)).card := by
    congr 1
    have h2N : 2 ^ (k + 1) = 2 * N := by dsimp only [N]; rw [pow_succ']
    rw [h2N]
    ext t
    simp only [Finset.mem_filter, shifts, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨htI, hall⟩, hth⟩
      refine ⟨htI, fun a ha => ?_⟩
      rcases ha with rfl | ⟨i, hi, rfl⟩
      · exact hth
      · exact hall ⟨i, hi⟩
    · rintro ⟨htI, hall⟩
      refine ⟨⟨htI, fun i => hall (i.val * D) (Or.inr ⟨i.val, i.isLt, rfl⟩)⟩,
        hall h (Or.inl rfl)⟩
  rw [hcard_eq]
  have hsieve := OEISA098058H2.selberg_tuple_upper_bound P₀ N z shifts
    (by rw [hshifts_card]; exact hr) (by rw [hshifts_card]; exact hP) hz1 hzN hdist
  rw [hshifts_card] at hsieve
  have hS_pos : 0 < OEISA098058H2.selbergS P₀ r z := OEISA098058H2.selbergS_pos hr hP hz1
  have hS_k := hS_lb k hk1
  have hmain : ((k + 1 : ℝ) ^ r) * ((N : ℝ) / OEISA098058H2.selbergS P₀ r z) ≤
      (u₁ : ℝ) * (N : ℝ) := by
    have h1 : (k + 1 : ℝ) ^ r / OEISA098058H2.selbergS P₀ r z ≤ (u₁ : ℝ) :=
      (div_le_iff₀ hS_pos).mpr hS_k
    calc ((k + 1 : ℝ) ^ r) * ((N : ℝ) / OEISA098058H2.selbergS P₀ r z)
        = ((k + 1 : ℝ) ^ r / OEISA098058H2.selbergS P₀ r z) * (N : ℝ) := by ring
      _ ≤ (u₁ : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)
  have herr : ((k + 1 : ℝ) ^ r) * (z : ℝ) ^ 4 ≤ (N : ℝ) := by
    have hpow : (k + 1) ^ r ≤ 2 ^ (k / 5) :=
      OEISA098058H2.pow_succ_le_two_pow_div_five r k hr hk2
    have hnat : (k + 1) ^ r * z ^ 4 ≤ N := by
      calc (k + 1) ^ r * z ^ 4 ≤ 2 ^ (k / 5) * (2 ^ (k / 5)) ^ 4 :=
            Nat.mul_le_mul_right _ hpow
        _ = 2 ^ (k / 5 + 4 * (k / 5)) := by rw [← pow_mul, ← pow_add, mul_comm (k / 5) 4]
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hfinalR : (((k + 1) ^ r *
      ((Finset.Ico N (2 * N)).filter (fun t => ∀ a ∈ shifts, (t + a).Prime)).card : ℕ) : ℝ) ≤
      (((u₁ + 1) * N : ℕ) : ℝ) := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hsieve (show (0 : ℝ) ≤ (k + 1 : ℝ) ^ r by positivity)
    linarith
  exact_mod_cast hfinalR
