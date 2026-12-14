import FormalConjectures.Wikipedia.AgohGiuga

/-!
The elementary characterization below is adapted from the previous proof on main,
commit e865cf52eeab6a0faf5a5b7e6da1a576eec03b8d by futurum-dev (Claude Opus 5.5).
The original proof was contributed by Minimisthupper in PR #1359.
The numerical step here uses binary branching on a list of candidate prime
factors. Inclusion removes candidates forbidden by the normal-set property.
-/

namespace AgohGiugaDigits1700

open scoped Nat

/- ### Part 1: Giuga's elementary characterization of strong Giuga numbers -/

private lemma sum_pow_zmod_eq_zero_of_not_dvd {p k : ℕ} [Fact p.Prime] (hk : ¬ (p - 1 ∣ k)) :
    ∑ x : ZMod p, x ^ k = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
    intro h
    have h1 : g ^ k = 1 := by
      ext
      simpa [Units.val_pow_eq_pow_val] using h
    rw [← orderOf_dvd_iff_pow_eq_one, hord] at h1
    exact hk h1
  have hmul : (g : ZMod p) ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
    rw [Finset.mul_sum]
    have hbij : ∑ x : ZMod p, ((g : ZMod p) * x) ^ k = ∑ x : ZMod p, x ^ k := by
      refine Fintype.sum_bijective (fun x : ZMod p => (g : ZMod p) * x) ?_ _ _ (fun _ => rfl)
      exact (Units.mulLeft g).bijective
    simpa [mul_pow] using hbij
  have hsub : ((g : ZMod p) ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgk_ne)

private lemma sum_pow_zmod_eq_neg_one_of_dvd {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k)
    (hk : p - 1 ∣ k) :
    ∑ x : ZMod p, x ^ k = -1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, rfl⟩ := hk
  have hterm : ∀ x : ZMod p, x ^ ((p - 1) * m) = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · subst hx
      exact zero_pow (Nat.ne_of_gt hk0)
    · rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hcard : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    have h1 : Finset.univ.filter (fun x : ZMod p => ¬ x = 0) = Finset.univ.erase (0 : ZMod p) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hcard, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

private lemma sum_Ioo_zmod_eq {a p : ℕ} (ha : 1 < a) (hp : p ∣ a) :
    ((∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) =
      ((a / p : ℕ) : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) := by
  have ha1 : a - 1 ≠ 0 := by omega
  have hIoo : ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) = ∑ i ∈ Finset.range a, i ^ (a - 1) := by
    rw [Finset.range_eq_Ico]
    have hsub : Finset.Ioo 0 a = (Finset.Ico 0 a).erase 0 := by
      ext x
      simp [Finset.mem_Ioo, Finset.mem_erase]
      omega
    rw [hsub]
    have h0 : (0 : ℕ) ∈ Finset.Ico 0 a := by simp; omega
    rw [← Finset.add_sum_erase _ _ h0, zero_pow ha1, zero_add]
  rw [hIoo, Nat.cast_sum]
  obtain ⟨m, hm⟩ := hp
  have hm_eq : a / p = m := by
    by_cases hp0 : p = 0
    · subst hp0; simp at hm; omega
    · rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp0)]
  rw [hm_eq]
  have hsum : ∀ n : ℕ,
      ∑ i ∈ Finset.range (p * n), ((i : ℕ) : ZMod p) ^ (a - 1) =
        (n : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Nat.cast_add, Nat.cast_mul]
  simpa [hm] using hsum m

private lemma sum_range_zmod_eq_univ (p k : ℕ) [NeZero p] :
    ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
  refine Finset.sum_bij (fun r _ => (r : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro r₁ hr₁ r₂ hr₂ h
    rw [Finset.mem_range] at hr₁ hr₂
    have := congr_arg ZMod.val h
    simpa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] using this
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

private lemma strongGiuga_props {a : ℕ} (ha : AgohGiuga.IsStrongGiuga a) :
    (1 < a) ∧
    (Squarefree a) ∧
    (∀ p ∈ a.primeFactors, p % 2 = 1 ∧ 3 ≤ p) ∧
    (∀ p ∈ a.primeFactors, ∀ q ∈ a.primeFactors, ¬ (p ∣ q - 1)) ∧
    (a + 1 ≤ ∑ p ∈ a.primeFactors, a / p) := by
  obtain ⟨hcomp, hdvd_sum⟩ := ha
  have ha1 : 1 < a := hcomp.1
  have ha_not_prime : ¬ a.Prime := hcomp.2
  have ha0 : a ≠ 0 := by omega
  have h1 : ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) ∧ p ∣ (a / p - 1) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hzero : ((1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hpa.trans hdvd_sum)
    rw [Nat.cast_add, Nat.cast_one, sum_Ioo_zmod_eq ha1 hpa, sum_range_zmod_eq_univ] at hzero
    have hpm1 : (p - 1) ∣ (a - 1) := by
      by_contra hnot
      rw [sum_pow_zmod_eq_zero_of_not_dvd hnot, mul_zero, add_zero] at hzero
      exact one_ne_zero hzero
    refine ⟨hpm1, ?_⟩
    rw [sum_pow_zmod_eq_neg_one_of_dvd (by omega) hpm1] at hzero
    have hap_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    have hcast : ((a / p - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hap_pos, Nat.cast_one]
      linear_combination -hzero
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hpm1 : ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) := fun p hp => (h1 p hp).1
  have hgiuga : ∀ p ∈ a.primeFactors, p ∣ (a / p - 1) := fun p hp => (h1 p hp).2
  have hsq : Squarefree a := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    have hpa : p ∣ a := (dvd_mul_left p p).trans (by simpa [sq] using hp2)
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    have hdiv1 : p ∣ a / p - 1 := hgiuga p hmem
    have hdiv2 : p ∣ a / p := by
      obtain ⟨k, hk⟩ := hp2
      have : a / p = p * k := by
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨k, this⟩
    have hap_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    have : p ∣ 1 := by
      have hsub := Nat.dvd_sub hdiv2 hdiv1
      rwa [Nat.sub_sub_self hap_pos] at hsub
    exact hp.not_dvd_one this
  have hprod : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
  have hcard2 : 2 ≤ a.primeFactors.card := by
    by_contra hlt
    have hlt' : a.primeFactors.card < 2 := Nat.lt_of_not_ge hlt
    interval_cases hc : a.primeFactors.card
    · rw [Finset.card_eq_zero] at hc
      rw [hc, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hmem : p ∈ a.primeFactors := by rw [hp]; simp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
      rw [hp, Finset.prod_singleton] at hprod
      exact ha_not_prime (hprod ▸ hprime)
  have hodd_all : ∀ p ∈ a.primeFactors, p % 2 = 1 ∧ 3 ≤ p := by
    have h2not : 2 ∉ a.primeFactors := by
      intro h2
      obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_mem_ne (by omega : 1 < a.primeFactors.card) 2
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_odd : 2 ∣ p - 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact absurd rfl hp_ne
        · omega
      have h2_am1 : 2 ∣ a - 1 := hp_odd.trans (hpm1 p hp_mem)
      have h2_a : 2 ∣ a := Nat.dvd_of_mem_primeFactors h2
      have : 2 ∣ 1 := by
        have := Nat.dvd_sub h2_a h2_am1
        rwa [Nat.sub_sub_self (by omega)] at this
      omega
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ne2 : p ≠ 2 := fun h => h2not (h ▸ hp_mem)
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp_ne2
    · exact ⟨hodd, by have := hp.two_le; omega⟩
  have hnorm : ∀ p ∈ a.primeFactors, ∀ q ∈ a.primeFactors, ¬ (p ∣ q - 1) := by
    intro p hp q hq hpq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_a : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hp_am1 : p ∣ a - 1 := hpq.trans (hpm1 q hq)
    have : p ∣ 1 := by
      have := Nat.dvd_sub hp_a hp_am1
      rwa [Nat.sub_sub_self (by omega)] at this
    exact hp_prime.not_dvd_one this
  have hsum_ge : a + 1 ≤ ∑ p ∈ a.primeFactors, a / p := by
    have hge2 : 2 ≤ ∑ p ∈ a.primeFactors, a / p := by
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < a.primeFactors.card)
      have hpair : ({p₁, p₂} : Finset ℕ) ⊆ a.primeFactors := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun p => a / p) hpair
      rw [Finset.sum_pair hne] at hle
      have hp1_le : 1 ≤ a / p₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp₁))
        (Nat.prime_of_mem_primeFactors hp₁).pos
      have hp2_le : 1 ≤ a / p₂ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp₂))
        (Nat.prime_of_mem_primeFactors hp₂).pos
      omega
    set M := (∑ p ∈ a.primeFactors, a / p) - 1
    have hM_pos : 0 < M := by omega
    have hM_dvd : a ∣ M := by
      rw [← hprod, Nat.prod_primeFactors_dvd_iff hM_pos.ne']
      intro q hq
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_of_mem_primeFactors hq, ?_, hM_pos.ne'⟩
      have hsplit : ∑ p ∈ a.primeFactors, a / p = a / q + ∑ p ∈ a.primeFactors.erase q, a / p :=
        (Finset.add_sum_erase _ _ hq).symm
      have haq_pos : 1 ≤ a / q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq))
        (Nat.prime_of_mem_primeFactors hq).pos
      have hM_eq : M = (a / q - 1) + ∑ p ∈ a.primeFactors.erase q, a / p := by
        dsimp [M]; rw [hsplit]; omega
      rw [hM_eq]
      refine dvd_add (hgiuga q hq) (Finset.dvd_sum fun p hp => ?_)
      have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ a.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hp_ne
      have hpq : p * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hq)
      obtain ⟨k, hk⟩ := hpq
      refine ⟨k, ?_⟩
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp_prime.pos]
    have ha_le_M : a ≤ M := Nat.le_of_dvd hM_pos hM_dvd
    omega
  exact ⟨ha1, hsq, hodd_all, hnorm, hsum_ge⟩

private def chkDiv (n d : ℕ) (k : Bool) : Bool :=
  match Nat.beq (Nat.mod n d) 0 with
  | true => Nat.beq n d
  | false => k

private lemma chkDiv_eq_true_of_prime {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) {k : Bool}
    (hk : k = true) : chkDiv p d k = true := by
  unfold chkDiv
  cases h : Nat.beq (Nat.mod p d) 0 with
  | false => exact hk
  | true =>
    have hmod : p % d = 0 := Nat.beq_eq.mp h
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have heq : p = d := ((hp.eq_one_or_self_of_dvd d hdvd).resolve_left (by omega)).symm
    exact Nat.beq_eq.mpr heq

private def isCandOdd (n : ℕ) : Bool :=
  chkDiv n 3 (chkDiv n 5 (chkDiv n 7 (chkDiv n 11 (chkDiv n 13 (chkDiv n 17 (chkDiv n 19
  (chkDiv n 23 (chkDiv n 29 (chkDiv n 31 (chkDiv n 37 (chkDiv n 41 (chkDiv n 43 (chkDiv n 47
  (chkDiv n 53 (chkDiv n 59 (chkDiv n 61 (chkDiv n 67 (chkDiv n 71 (chkDiv n 73 (chkDiv n 79
  (chkDiv n 83 (chkDiv n 89 (chkDiv n 97 (chkDiv n 101 true))))))))))))))))))))))))

private lemma isCandOdd_of_prime {p : ℕ} (hp : p.Prime) : isCandOdd p = true := by
  unfold isCandOdd
  repeat apply chkDiv_eq_true_of_prime hp (by omega)
  rfl


private def LAM : ℕ := 1000000
private def TARGET_L : ℕ := 90720
private def BUDGET : ℕ := 909280

private def logWeight (p : ℕ) : ℕ := 16 * Nat.log 2 p

private lemma two_pow_eval_le (p : ℕ) (hp : 1 ≤ p) : 2 ^ logWeight p ≤ p ^ 16 := by
  rw [logWeight, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

private def weightOf (p : ℕ) : ℕ := (LAM + (p - 1)) / p - logWeight p

private lemma weightOf_eq_zero_of_ge {p : ℕ} (hp : 6000 ≤ p) : weightOf p = 0 := by
  have hlog : 12 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
  have hc : (LAM + (p - 1)) / p < 168 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    unfold LAM
    omega
  unfold weightOf logWeight
  omega

private lemma lam_le_mul_eval_add_weight {p : ℕ} (hp : 1 ≤ p) :
    LAM ≤ p * (logWeight p + weightOf p) := by
  have hmod := Nat.div_add_mod (LAM + (p - 1)) p
  have hlt := Nat.mod_lt (LAM + (p - 1)) (by omega : 0 < p)
  apply le_trans (show LAM ≤ p * ((LAM + (p - 1)) / p) by omega)
  exact Nat.mul_le_mul_left _ (by unfold weightOf; omega)

private lemma digits_of_weight_bound {a : ℕ}
    (ha : AgohGiuga.IsStrongGiuga a)
    (hw : ∑ p ∈ a.primeFactors.filter (· < 6000), weightOf p ≤ BUDGET) :
    1701 ≤ (Nat.digits 10 a).length := by
  obtain ⟨ha1, hsq, hodd, _, hsum_ge⟩ := strongGiuga_props ha
  set S := a.primeFactors
  have hprod : ∏ p ∈ S, p = a := Nat.prod_primeFactors_of_squarefree hsq
  have hw_all : ∑ p ∈ S, weightOf p ≤ BUDGET := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not S (· < 6000) weightOf).symm
    have hzero : ∑ p ∈ S.filter (fun x => ¬ x < 6000), weightOf p = 0 :=
      Finset.sum_eq_zero fun p hp => weightOf_eq_zero_of_ge (by
        have := (Finset.mem_filter.mp hp).2; omega)
    rw [hsplit, hzero, add_zero]
    exact hw
  have hterm : ∀ p ∈ S, LAM * (a / p) ≤ a * (logWeight p + weightOf p) := by
    intro p hp
    have hp3 : 3 ≤ p := (hodd p hp).2
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hmul : p * (a / p) = a := Nat.mul_div_cancel' hpa
    calc
      LAM * (a / p) ≤ (p * (logWeight p + weightOf p)) * (a / p) :=
        Nat.mul_le_mul_right _ (lam_le_mul_eval_add_weight (by omega))
      _ = (p * (a / p)) * (logWeight p + weightOf p) := by ring
      _ = a * (logWeight p + weightOf p) := by rw [hmul]
  have hsum_ineq : LAM * (a + 1) ≤ a * (∑ p ∈ S, logWeight p + ∑ p ∈ S, weightOf p) := by
    calc
      LAM * (a + 1) ≤ LAM * ∑ p ∈ S, a / p := Nat.mul_le_mul_left _ hsum_ge
      _ = ∑ p ∈ S, LAM * (a / p) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ S, a * (logWeight p + weightOf p) := Finset.sum_le_sum hterm
      _ = a * ∑ p ∈ S, (logWeight p + weightOf p) := (Finset.mul_sum _ _ _).symm
      _ = a * (∑ p ∈ S, logWeight p + ∑ p ∈ S, weightOf p) := by rw [Finset.sum_add_distrib]
  have hlam_lt : LAM < ∑ p ∈ S, logWeight p + ∑ p ∈ S, weightOf p := by
    have h1 : a * LAM < a * (∑ p ∈ S, logWeight p + ∑ p ∈ S, weightOf p) := by
      have : LAM * (a + 1) = a * LAM + LAM := by ring
      have : 0 < LAM := by decide
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hL_ge : TARGET_L ≤ ∑ p ∈ S, logWeight p := by
    have : LAM - BUDGET = TARGET_L := by decide
    omega
  have hpow2 : 2 ^ TARGET_L ≤ a ^ 16 := by
    calc
      2 ^ TARGET_L ≤ 2 ^ (∑ p ∈ S, logWeight p) := Nat.pow_le_pow_right (by norm_num) hL_ge
      _ = ∏ p ∈ S, 2 ^ logWeight p := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ S, p ^ 16 := Finset.prod_le_prod' fun p hp =>
        two_pow_eval_le p (by have := (hodd p hp).2; omega)
      _ = (∏ p ∈ S, p) ^ 16 := Finset.prod_pow S 16 (fun p => p)
      _ = a ^ 16 := by rw [hprod]
  have h10 : (10 ^ 1700) ^ 16 ≤ 2 ^ TARGET_L := by
    have hstep : 10 ^ 1700 ≤ 2 ^ 5670 := by
      calc
        10 ^ 1700 ≤ 10 ^ 1701 := Nat.pow_le_pow_right (by decide) (by decide)
        _ = (10 ^ 3) ^ 567 := (pow_mul 10 3 567)
        _ ≤ (2 ^ 10) ^ 567 := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ 5670 := (pow_mul 2 10 567).symm
    rw [show TARGET_L = 5670 * 16 by rfl, pow_mul]
    exact Nat.pow_le_pow_left hstep _
  have ha_ge : 10 ^ 1700 ≤ a :=
    (Nat.pow_le_pow_iff_left (by norm_num : 16 ≠ 0)).mp (h10.trans hpow2)
  have hlt_dig : 1700 < (Nat.digits 10 a).length :=
    (Nat.lt_digits_length_iff (by norm_num : 1 < 10) a).mpr ha_ge
  omega


private def candidates : List ℕ :=
  ((List.range 2999).map (fun i => 2 * i + 3)).filter isCandOdd

private def branchBound : ℕ → List ℕ → ℕ
  | 0, ps => (ps.map weightOf).sum
  | _ + 1, [] => 0
  | d + 1, p :: ps =>
    max (branchBound d ps)
      (weightOf p + branchBound d (ps.filter (fun q => (q - 1) % p != 0)))

private lemma sum_le_list (ps : List ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ∈ ps) :
    ∑ p ∈ S, weightOf p ≤ (ps.map weightOf).sum := by
  induction ps generalizing S with
  | nil =>
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 (by simpa using hS)
    simp [this]
  | cons p ps ih =>
    by_cases hp : p ∈ S
    · rw [← Finset.add_sum_erase S weightOf hp]
      exact Nat.add_le_add_left (ih _ fun q hq =>
        (List.mem_cons.1 (hS q (Finset.mem_of_mem_erase hq))).resolve_left
          (Finset.ne_of_mem_erase hq)) _
    · have h := ih S fun q hq =>
        (List.mem_cons.1 (hS q hq)).resolve_left (fun eq => hp (eq ▸ hq))
      simpa only [List.map_cons, List.sum_cons] using h.trans (Nat.le_add_left _ _)

private lemma branch_sound (d : ℕ) (ps : List ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ∈ ps)
    (hn : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q - 1) :
    ∑ p ∈ S, weightOf p ≤ branchBound d ps := by
  induction d generalizing ps S with
  | zero => exact sum_le_list ps S hS
  | succ d ih =>
    cases ps with
    | nil =>
      exact sum_le_list [] S hS
    | cons p ps =>
      by_cases hp : p ∈ S
      · rw [← Finset.add_sum_erase S weightOf hp]
        refine (Nat.add_le_add_left (ih _ _ ?_ ?_) _).trans (le_max_right _ _)
        · intro q hq
          have hqS := Finset.mem_of_mem_erase hq
          refine List.mem_filter.2 ⟨?_, ?_⟩
          · exact (List.mem_cons.1 (hS q hqS)).resolve_left (Finset.ne_of_mem_erase hq)
          · simpa only [bne_iff_ne] using
              (fun h => hn p hp q hqS (Nat.dvd_of_mod_eq_zero h) : (q - 1) % p ≠ 0)
        · exact fun q hq r hr => hn q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr)
      · exact (ih ps S (fun q hq =>
          (List.mem_cons.1 (hS q hq)).resolve_left (fun eq => hp (eq ▸ hq))) hn).trans
          (le_max_left _ _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma branch_computation : branchBound 8 candidates ≤ BUDGET := by
  decide +kernel

theorem digits_ge_1700 (a : ℕ) (ha : AgohGiuga.IsStrongGiuga a) :
    1701 ≤ (Nat.digits 10 a).length := by
  obtain ⟨_, _, hodd, hnorm, _⟩ := strongGiuga_props ha
  apply digits_of_weight_bound ha
  refine (branch_sound 8 candidates _ ?_ ?_).trans branch_computation
  · intro p hp
    obtain ⟨hpa, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpodd, hp3⟩ := hodd p hpa
    refine List.mem_filter.2 ⟨?_, isCandOdd_of_prime (Nat.prime_of_mem_primeFactors hpa)⟩
    refine List.mem_map.2 ⟨(p - 3) / 2, List.mem_range.2 (by omega), by omega⟩
  · exact fun p hp q hq => hnorm p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1

end AgohGiugaDigits1700

theorem OMA.solution : type_of% @AgohGiuga.agoh_giuga.variants._1700_le_digits_length_of_isStrongGiuga :=
  AgohGiugaDigits1700.digits_ge_1700
