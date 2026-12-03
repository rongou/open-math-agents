import OMAStatements.S_oeis_a336701
import Mathlib

namespace OMA.R_oeis_a336701_R1
open Finset ArithmeticFunction
open OMA.S_oeis_a336701 (oddPart)

private lemma oddpart_odd {n : ℕ} (hn : 0 < n) : Odd (oddPart n) :=
  Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')

private lemma split_eq (n : ℕ) : 2 ^ n.factorization 2 * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

private lemma oddpart_eq_self {n : ℕ} (hn : Odd n) : oddPart n = n :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (Or.inr hn.not_two_dvd_nat)

private lemma mersenne_sigma (a : ℕ) : sigma 1 (2 ^ a) + 1 = 2 ^ (a + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa using geom_sum_mul_add (1 : ℕ) (a+1)

private lemma parts_sigma {a m : ℕ} (hm : Odd m) :
    sigma 1 (2 ^ a * m) = sigma 1 (2 ^ a) * sigma 1 m :=
  isMultiplicative_sigma.map_mul_of_coprime (hm.coprime_two_left.pow_left a)

private lemma square_of_odd_sigma {m : ℕ} (hm : Odd m) (hs : Odd (sigma 1 m)) :
    IsSquare m := by
  have hfact (p : ℕ) (hp : p ∈ m.primeFactors) : Even (m.factorization p) := by
    by_contra he
    have hoa := (Nat.even_or_odd (m.factorization p)).resolve_left he
    have hop : Odd p := ((Nat.prime_of_mem_primeFactors hp).eq_two_or_odd').resolve_left (by
      intro heq
      subst p
      exact hm.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have hdiv : 2 ∣ ∑ i ∈ range (m.factorization p + 1), p^i := by
      have hz : (p : ZMod 2) = 1 := by
        rw [← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff']
        simpa using Nat.odd_iff.mp hop
      apply (ZMod.natCast_eq_zero_iff _ 2).1
      push_cast
      simp only [hz, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_zero_iff _ 2).2 (hoa.add_odd odd_one).two_dvd
    apply hs.not_two_dvd_nat
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.pos.ne']
    simp only [mul_one]
    exact hdiv.trans (dvd_prod_of_mem (fun p => ∑ i ∈ range (m.factorization p + 1), p ^ i) hp)
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  rw [← pow_two, ← prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm.pos.ne'
    _ = _ := prod_congr rfl (fun p hp => by
      obtain ⟨u, hu⟩ := hfact p hp
      rw [← pow_mul, show m.factorization p / 2 * 2 = m.factorization p by omega])

/-- Cattaneo's exclusion of even quasiperfect numbers. The reduction to
a sum of two squares follows @baenregod's desk note #534775. -/
private lemma even_not_quasiperfect {k : ℕ} (hk : 0 < k) (he : Even k) :
    sigma 1 k ≠ 2*k+1 := by
  intro hs
  let a := k.factorization 2
  let m := oddPart k
  have ha : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization hk.ne').mp he.two_dvd
  have hm : Odd m := oddpart_odd hk
  have hde : 2^a*m=k := split_eq k
  let D := sigma 1 (2^a)
  have hD : D+1=2^(a+1) := mersenne_sigma a
  have hσ : sigma 1 k = D * sigma 1 m := by
    rw [← hde]
    exact parts_sigma hm
  have hsodd : Odd (sigma 1 m) := (Nat.odd_mul.mp (show Odd (D * sigma 1 m) by
    rw [← hσ, hs]
    exact ⟨k,rfl⟩)).2
  obtain ⟨t, ht⟩ := square_of_odd_sigma hm hsodd
  have h4 : D % 4 = 3 := by
    have : 4 ∣ 2^(a+1) := pow_dvd_pow 2 (by omega : 2≤a+1)
    omega
  have hdiv : D ∣ 2*k+1 := by
    rw [← hs, hσ]
    exact dvd_mul_right _ _
  have hexact : 2 * k + 1 = D * m + (t^2 + 1) := by
    rw [pow_succ] at hD
    rw [← hde, pow_two, ← ht]
    nlinarith [congrArg (fun x => x * m) hD]
  rw [hexact] at hdiv
  have hsqdiv := (Nat.dvd_add_iff_right (dvd_mul_right D m)).mpr hdiv
  have hsq : IsSquare (-1 : ZMod D) := by
    have hz := (ZMod.natCast_eq_zero_iff _ D).2 hsqdiv
    push_cast at hz
    exact ⟨(t : ZMod D), by linear_combination -hz⟩
  obtain ⟨x,y,hxy⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsq
  have bin (u : ℕ) : u^2 % 4 = 0 ∨ u^2 % 4 = 1 := by
    have := u.mod_lt (by decide : 0 < 4)
    rw [Nat.pow_mod]
    interval_cases u%4 <;> decide
  have hx := bin x
  have hy := bin y
  rw [hxy,Nat.add_mod] at h4
  omega

private lemma original_constraint {k : ℕ} (hk : 0 < k) (he : Even k)
    (h : oddPart (1 + oddPart (OMA.S_oeis_a336701.sigma k)) = oddPart (1 + k)) :
    ∃ v w : ℕ, 0 < w ∧ 2 ≤ v+w ∧ sigma 1 k + 2^v = 2^(v+w) * (k+1) := by
  have hS : OMA.S_oeis_a336701.sigma k = sigma 1 k := (sigma_one_apply k).symm
  rw [hS, oddpart_eq_self (odd_one.add_even he)] at h
  let v := (sigma 1 k).factorization 2
  let j := oddPart (sigma 1 k)
  let w := (1 + j).factorization 2
  have hj : Odd j := oddpart_odd (sigma_pos 1 k hk.ne')
  have hw : 0 < w := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 1+j ≠ 0)).mp
    (odd_one.add_odd hj).two_dvd
  have hkv : 2^v*j=sigma 1 k := split_eq _
  have hjw := split_eq (1+j)
  change 2^w*oddPart (1+j)=1+j at hjw
  have heq : sigma 1 k + 2^v = 2^(v+w) * (k+1) := by
    rw [h, add_comm 1 k] at hjw
    rw [pow_add, mul_assoc, hjw, mul_add, mul_one, hkv, add_comm]
  refine ⟨v, w, hw, ?_, heq⟩
  by_contra! hsmall
  have hv : v = 0 := by omega
  have hw1 : w = 1 := by omega
  rw [hv, hw1] at heq
  norm_num at heq
  exact even_not_quasiperfect hk he (by omega)

/-- Every even candidate is strictly 4-abundant. -/
private theorem four_abundant {k : ℕ} (hk : 0 < k) (he : Even k)
    (h : oddPart (1 + oddPart (OMA.S_oeis_a336701.sigma k)) = oddPart (1 + k)) :
    4*k < sigma 1 k := by
  obtain ⟨v,w,hw,hs,heq⟩ := original_constraint hk he h
  have hle : 4 ≤ 2^(v+w) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs
  have hlt : 2^v < 2^(v+w) := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega)
  rw [mul_add, mul_one] at heq
  nlinarith [Nat.mul_le_mul_right k hle]


private lemma core_bound {k : ℕ} (hk : 0 < k) (he : Even k)
    (h : oddPart (1 + oddPart (OMA.S_oeis_a336701.sigma k)) = oddPart (1 + k)) :
    let a := k.factorization 2
    let m := oddPart k
    ∃ v w : ℕ, 0 < w ∧ 2 ≤ v+w ∧ sigma 1 k + 2^v = 2^(v+w) * (k+1) ∧
      2^(v+w-1) * m < sigma 1 m := by
  let a := k.factorization 2
  let m := oddPart k
  have hm : Odd m := oddpart_odd hk
  have hde : 2^a*m=k := split_eq k
  let D := sigma 1 (2^a)
  have hD : D+1=2^(a+1) := mersenne_sigma a
  have hσ : sigma 1 k = D * sigma 1 m := by
    rw [← hde]
    exact parts_sigma hm
  obtain ⟨v,w,hw,hs,heq⟩ := original_constraint hk he h
  refine ⟨v,w,hw,hs,heq,?_⟩
  have hsv : 2^v < 2^(v+w) := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega)
  rw [mul_add, mul_one,hσ, ← hde] at heq
  have hpow : 2^(v+w) = 2 * 2^(v+w-1) := by
    rw [← pow_succ', show v+w-1+1 = v+w by omega]
  have hvp : 2^(v+w) * (2^a*m) = (D+1) * (2^(v+w-1)*m) := by
    rw [hpow,hD,pow_succ]
    ring
  rw [hvp] at heq
  by_contra! hle
  have hmle := Nat.mul_le_mul_left D hle
  nlinarith

private def ratio (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private lemma ratio_nonneg (p : ℕ) : 0 ≤ ratio p := by
  unfold ratio
  by_cases hp : p = 0
  · subst p; norm_num
  · have h1 : (1 : ℚ) ≤ p := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hp)
    exact div_nonneg (by positivity) (by linarith)

private lemma ratio_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ratio q ≤ ratio p := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (show 1<p by omega)
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold ratio
  apply (div_le_div_iff₀ (by linarith : (0 : ℚ) < q-1) (by linarith : (0 : ℚ) < p-1)).2
  linarith

private lemma ratio_sq_bound {p : ℕ} (hp : 3 ≤ p) :
    (ratio p)^2 ≤ (p : ℚ) / ((p : ℚ)-2) := by
  have h2 : (2 : ℚ) < p := by exact_mod_cast (show 2<p by omega)
  unfold ratio
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℚ) < p-1)) (by linarith)).2
  ring_nf
  linarith

private lemma odd_card_before {a : ℕ} (ha3 : 3 ≤ a) (ha : Odd a) (s : Finset ℕ)
    (h : ∀ p ∈ s, 3 ≤ p ∧ Odd p ∧ p<a) : 2*s.card+3 ≤ a := by
  obtain ⟨j,hj⟩ := ha
  have hcard : s.card ≤ ((range (j-1)) : Finset ℕ).card := by
    apply card_le_card_of_injOn (fun p : ℕ => (p-1)/2-1)
    · intro p hp
      have ⟨h3,ho,hlt⟩ := h p hp
      obtain ⟨u,hu⟩ := ho
      change (p-1)/2-1 ∈ range (j-1)
      exact mem_range.mpr (by omega)
    · intro p hp q hq heq
      change (p-1)/2-1 = (q-1)/2-1 at heq
      have ⟨h3, ho, _⟩ := h p hp
      have ⟨h3', ho', _⟩ := h q hq
      obtain ⟨u,hu⟩ := ho
      obtain ⟨v,hv⟩ := ho'
      omega
  rw [card_range] at hcard
  omega

/-- An elementary telescoping estimate for any finite set of odd integers
starting at least at three. -/
private lemma odd_ratios (s : Finset ℕ) (h : ∀ p ∈ s, 3 ≤ p ∧ Odd p) :
    (∏ p ∈ s, (ratio p)^2) ≤ 2 * (s.card : ℚ) + 1 := by
  induction s using induction_on_max with
  | empty => simp
  | @insert a s hlt ih =>
    have ha := h a (mem_insert_self a s)
    have hn : a ∉ s := fun hs => (hlt a hs).false
    have hsmall : ∀ p ∈ s, 3 ≤ p ∧ Odd p := fun p hp => h p (mem_insert_of_mem hp)
    have hbound := odd_card_before ha.1 ha.2 s (fun p hp => ⟨(hsmall p hp).1, (hsmall p hp).2, hlt p hp⟩)
    have hbound' : 2 * (s.card : ℚ) + 3 ≤ a := by exact_mod_cast hbound
    have ha2 : (2 : ℚ) < a := by exact_mod_cast (show 2<a by omega)
    rw [prod_insert hn, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    calc
      (ratio a)^2 * ∏ p ∈ s, (ratio p)^2 ≤ (ratio a)^2 * (2 * (s.card : ℚ) + 1) :=
        mul_le_mul_of_nonneg_left (ih hsmall) (sq_nonneg _)
      _ ≤ ((a : ℚ) / ((a : ℚ)-2)) * (2 * (s.card : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right (ratio_sq_bound ha.1) (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by linarith : (0 : ℚ) < a-2)).2
        nlinarith


private lemma sigma_ratio_le_prod {m : ℕ} (hm : Odd m) :
    (sigma 1 m : ℚ) / (m : ℚ) ≤ ∏ p ∈ m.primeFactors, ratio p := by
  have hproduct : (sigma 1 m : ℚ) =
      ∏ p ∈ m.primeFactors, (∑ i ∈ range (m.factorization p + 1), (p : ℚ)^i) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.pos.ne']
    push_cast
    simp only [mul_one]
  have hmProd : (m : ℚ) = ∏ p ∈ m.primeFactors, (p : ℚ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.pos.ne'
  rw [hproduct, hmProd, ← prod_div_distrib]
  apply prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    have hp2 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hq : (0 : ℚ) < p := by linarith
    let a := m.factorization p
    change (∑ j ∈ range (a+1), (p : ℚ) ^ j) / (p : ℚ)^a ≤ ratio p
    unfold ratio
    apply (div_le_div_iff₀ (pow_pos hq a) (by linarith)).2
    rw [geom_sum_mul, pow_succ]
    linarith

private lemma small_support_ratios (s : Finset ℕ) (h : ∀ p ∈ s, 3 ≤ p ∧ Odd p)
    (hs : s.card ≤ 2) : (∏ p ∈ s, ratio p) ≤ 15/8 := by
  induction s using induction_on_max with
  | empty => norm_num
  | @insert a s hlt ih =>
    have ha := h a (mem_insert_self a s)
    have hn : a ∉ s := fun hs => (hlt a hs).false
    have hsmall : ∀ p ∈ s, 3 ≤ p ∧ Odd p := fun p hp => h p (mem_insert_of_mem hp)
    have hbound := odd_card_before ha.1 ha.2 s (fun p hp => ⟨(hsmall p hp).1, (hsmall p hp).2, hlt p hp⟩)
    rw [card_insert_of_notMem hn] at hs
    rw [prod_insert hn]
    rcases s.eq_empty_or_nonempty with hse | hsne
    · rw [hse, prod_empty, mul_one]
      exact (ratio_antitone (by decide : 2 ≤ 3) ha.1).trans (by norm_num [ratio])
    · have hc : s.card = 1 := by have := card_pos.mpr hsne; omega
      obtain ⟨p,hp⟩ := hsne
      have hsq : s = {p} := by
        symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
        rw [hc, card_singleton]
      rw [hsq, prod_singleton]
      have h1 : ratio a ≤ 5/4 := by
        exact (ratio_antitone (by decide : 2 ≤ 5) (by omega)).trans (by norm_num [ratio])
      have h2 : ratio p ≤ 3/2 :=
        (ratio_antitone (by decide : 2 ≤ 3) (hsmall p hp).1).trans (by norm_num [ratio])
      calc
        ratio a * ratio p ≤ (5/4) * (3/2) :=
          mul_le_mul h1 h2 (ratio_nonneg p) (by norm_num)
        _ = _ := by norm_num

private lemma odd_prime_of_odd {m : ℕ} (hm : Odd m) :
    ∀ p ∈ m.primeFactors, 3 ≤ p ∧ Odd p := by
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have ho := hp'.eq_two_or_odd'.resolve_left (by
    intro h; subst p
    exact hm.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  exact ⟨by have := hp'.two_le; have := Nat.odd_iff.mp ho; omega, ho⟩

/-- The odd part of an even candidate has at least three distinct primes.
For total dyadic exponent (s=v+w), its squared abundancy forces
(4^{s-1}<2omega(m)+1). -/
private theorem many_odd_factors {k : ℕ} (hk : 0 < k) (he : Even k)
    (h : oddPart (1 + oddPart (OMA.S_oeis_a336701.sigma k)) = oddPart (1 + k)) :
    let m := oddPart k
    3 ≤ m.primeFactors.card ∧
      ∃ v w : ℕ, 0 < w ∧ 2 ≤ v+w ∧ sigma 1 k + 2^v = 2^(v+w) * (k+1) ∧
        2^(v+w-1)*m < sigma 1 m ∧
        4^(v+w-1) < 2*m.primeFactors.card+1 := by
  let m := oddPart k
  have hm : Odd m := oddpart_odd hk
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm.pos
  obtain ⟨v,w,hw,hs,heq,hmb⟩ := core_bound hk he h
  change 2^(v+w-1)*m < sigma 1 m at hmb
  have hlt : (2 : ℚ)^(v+w-1) < (sigma 1 m : ℚ)/(m : ℚ) := by
    exact (lt_div_iff₀ hm0).2 (by exact_mod_cast hmb)
  have h2 : (2 : ℚ) ≤ (2 : ℚ)^(v+w-1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show 1 ≤ v+w-1 by omega)
  have hu := sigma_ratio_le_prod hm
  have hprimeOdd := odd_prime_of_odd hm
  refine ⟨?_,v,w,hw,hs,heq,hmb,?_⟩
  · change 3 ≤ m.primeFactors.card
    by_contra! hlow
    have hsmall := small_support_ratios m.primeFactors hprimeOdd (by omega)
    linarith
  · have hprod := hlt.trans_le hu
    have hlt2 : ((2 : ℚ)^(v+w-1))^2 < (∏ p ∈ m.primeFactors, ratio p)^2 := by
      gcongr
    rw [← prod_pow] at hlt2
    have htt := hlt2.trans_le (odd_ratios m.primeFactors hprimeOdd)
    rw [pow_right_comm, show (2 : ℚ)^2 = 4 by norm_num] at htt
    exact_mod_cast htt


/-- The remaining exponent-two case, restricted to abundant odd parts
with at least three distinct primes. -/
def H1 : Prop :=
  ∀ k v w : ℕ, 0 < k → Even k → 0 < w → v+w = 2 →
    3 ≤ (oddPart k).primeFactors.card →
    2 * oddPart k < sigma 1 (oddPart k) →
    sigma 1 k + 2^v ≠ 2^(v+w) * (k+1)

/-- The remaining higher exponents, with the corresponding abundance
and exponential lower bound on distinct odd primes. -/
def H2 : Prop :=
  ∀ k v w : ℕ, 0 < k → Even k → 0 < w → 3 ≤ v+w →
    2^(v+w-1) * oddPart k < sigma 1 (oddPart k) →
    4^(v+w-1) < 2 * (oddPart k).primeFactors.card + 1 →
    sigma 1 k + 2^v ≠ 2^(v+w) * (k+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336701.main := by
  intro h1 h2 k hk h
  rcases Nat.even_or_odd k with he | ho
  · exfalso
    obtain ⟨hr,v,w,hw,hs,heq,hm,hr'⟩ := many_odd_factors hk he h
    by_cases ht : v+w = 2
    · have hpow : 2^(v+w-1) = (2 : ℕ) := by rw [ht]; decide
      rw [hpow] at hm
      exact h1 k v w hk he hw ht hr hm heq
    · exact h2 k v w hk he hw (by omega) hm hr' heq
  · exact ho

end OMA.R_oeis_a336701_R1
