import OMAReductions.R_oeis_a348506_R1
import Mathlib

/-!
# Prime-power restrictions for the unitary divisor sum

Factor both divisor sums, and cancel all prime factors of exponent one.
For a remaining prime p of exponent e the ratio of its two factors is
strictly below p/(p−1). A quotient c ≥ 3 can therefore occur only when
c times the product of p−1 is smaller than the product of p, over the
remaining primes.

The same quotient must have an exact 2-adic valuation. An odd prime of
even exponent contributes −1, and an odd prime of odd exponent contributes
v₂(e+1)−1. The prime 2 contributes zero. The remaining statements exclude
an odd quotient and an even quotient under these necessary conditions.

Source: OEIS A348506.
-/
namespace OMA.R_oeis_a348506_R1_H2_R1

open Nat Finset OMA.S_oeis_a348506

private def pairs (n : ℕ) := n.divisorsAntidiagonal.filter (fun a => a.1.Coprime a.2)

private theorem in_pairs (n : ℕ) (a : ℕ × ℕ) :
    a ∈ pairs n ↔ a.1 * a.2 = n ∧ n ≠ 0 ∧ a.1.Coprime a.2 := by
  simp [pairs, and_assoc]

private theorem usigma_eq (n : ℕ) : usigma n = ∑ a ∈ pairs n, a.1 := by
  unfold pairs usigma
  rw [← Nat.map_div_right_divisors]
  simp only [Finset.filter_map, Finset.sum_map]
  rfl

private theorem take_left {a b c d : ℕ} (h : (a*b).Coprime (c*d)) :
    Nat.gcd (a*b) (a*c) = a := by
  rw [Nat.gcd_mul_left, (h.coprime_mul_left.coprime_mul_right_right).gcd_eq_one, mul_one]

private theorem coprime_mul_pair (m n : ℕ) (h : m.Coprime n) :
    usigma (m*n) = usigma m * usigma n := by
  rw [usigma_eq, usigma_eq, usigma_eq, sum_mul_sum, ← sum_product']
  symm
  apply sum_nbij (fun a : (ℕ × ℕ) × (ℕ × ℕ) => (a.1.1*a.2.1, a.1.2*a.2.2))
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ht
    simp only [mem_product, in_pairs] at ht ⊢
    rcases ht with ⟨⟨rfl, hm, hab⟩, ⟨rfl, hn, hcd⟩⟩
    refine ⟨by ring, mul_ne_zero hm hn, ?_⟩
    exact (hab.mul_right (h.coprime_mul_right.coprime_mul_left_right)).mul_left
      ((h.symm.coprime_mul_right.coprime_mul_left_right).mul_right hcd)
  · intro u hu v hv he
    rcases u with ⟨⟨a,b⟩,⟨c,d⟩⟩
    rcases v with ⟨⟨e,f⟩,⟨g,i⟩⟩
    simp only [mem_coe, mem_product, in_pairs] at hu hv
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have recov {m n x y z w : ℕ} (h : m.Coprime n) (hm : x*y=m) (hn : z*w=n) :
        Nat.gcd m (x*z) = x := by
      rw [← hm]
      exact take_left (hm ▸ hn ▸ h)
    have ha := recov h hu.1.1 hu.2.1
    have hb := recov h ((mul_comm b a).trans hu.1.1) ((mul_comm d c).trans hu.2.1)
    have hc := recov h.symm hu.2.1 hu.1.1
    have hd := recov h.symm ((mul_comm d c).trans hu.2.1) ((mul_comm b a).trans hu.1.1)
    have he' := recov h hv.1.1 hv.2.1
    have hf := recov h ((mul_comm f e).trans hv.1.1) ((mul_comm i g).trans hv.2.1)
    have hg := recov h.symm hv.2.1 hv.1.1
    have hi := recov h.symm ((mul_comm i g).trans hv.2.1) ((mul_comm f e).trans hv.1.1)
    change a*c = e*g at h1
    change b*d = f*i at h2
    rw [mul_comm c a] at hc
    rw [mul_comm g e] at hg
    rw [mul_comm d b] at hd
    rw [mul_comm i f] at hi
    have : a = e := ha.symm.trans ((congrArg (Nat.gcd m) h1).trans he')
    have : b = f := hb.symm.trans ((congrArg (Nat.gcd m) h2).trans hf)
    have : c = g := hc.symm.trans ((congrArg (Nat.gcd n) h1).trans hg)
    have : d = i := hd.symm.trans ((congrArg (Nat.gcd n) h2).trans hi)
    simp_all
  · rintro ⟨a,b⟩ hab
    simp only [mem_coe, in_pairs] at hab
    exact ⟨((a.gcd m,b.gcd m),(a.gcd n,b.gcd n)), by
      have hm : m ≠ 0 := left_ne_zero_of_mul hab.2.1
      have hn : n ≠ 0 := right_ne_zero_of_mul hab.2.1
      have hgm := gcd_mul_gcd_of_coprime_of_mul_eq_mul h hab.1
      have hgn := gcd_mul_gcd_of_coprime_of_mul_eq_mul h.symm (hab.1.trans (mul_comm _ _))
      refine ⟨?_, ?_⟩
      · simp only [mem_coe, mem_product, in_pairs]
        exact ⟨⟨hgm, hm, hab.2.2.coprime_dvd_left (Nat.gcd_dvd_left _ _) |>.coprime_dvd_right (Nat.gcd_dvd_left _ _)⟩,
          ⟨hgn, hn, hab.2.2.coprime_dvd_left (Nat.gcd_dvd_left _ _) |>.coprime_dvd_right (Nat.gcd_dvd_left _ _)⟩⟩
      · change (a.gcd m * a.gcd n, b.gcd m * b.gcd n) = (a,b)
        rw [← h.gcd_mul, ← h.gcd_mul, ← hab.1, gcd_mul_right_right, gcd_mul_left_right]⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ _
    rfl

private theorem usigma_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    usigma (p ^ e) = 1 + p ^ e := by
  rw [usigma_eq]
  have hne : p ^ e ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt he.ne')
  have hsets : pairs (p ^ e) = {(1, p ^ e), (p ^ e, 1)} := by
    ext ⟨a,b⟩
    simp only [in_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hmul, _, hc⟩
      by_cases ha : a = 1
      · left
        subst a
        simpa using hmul
      by_cases hb : b = 1
      · right
        subst b
        simp_all
      have da : a ∣ p ^ e := ⟨b, hmul.symm⟩
      have db : b ∣ p ^ e := ⟨a, by simpa [mul_comm] using hmul.symm⟩
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp da
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp db
      have hip : i ≠ 0 := by rintro rfl; simp_all
      have hjp : j ≠ 0 := by rintro rfl; simp_all
      have hda := hi.symm ▸ dvd_pow_self p hip
      have hdb := hj.symm ▸ dvd_pow_self p hjp
      have hf := Nat.dvd_gcd hda hdb
      rw [hc.gcd_eq_one] at hf
      exact False.elim (hp.ne_one (Nat.dvd_one.mp hf))
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [hp.ne_zero]
  rw [hsets, Finset.sum_insert, Finset.sum_singleton]
  simp [hne.symm]

theorem product_formula (n : ℕ) (hn : n ≠ 0) :
    usigma n = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization usigma coprime_mul_pair (by simp [usigma, Finset.filter_singleton]) hn]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  exact usigma_power (Nat.prime_of_mem_primeFactors hp) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)))



private def S (k : ℕ) := k.primeFactors.filter (fun p => 2 ≤ k.factorization p)

private def geo (p e : ℕ) := ∑ i ∈ Finset.range (e+1), p^i
private def edge (p e : ℕ) := 1+p^e

private theorem geo_pos (p e : ℕ) : 0 < geo p e := by
  unfold geo
  have h := Finset.single_le_sum (f := fun i : ℕ => p^i)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ e))
  simpa using (Nat.succ_le_iff.mp (by simpa using h))

private theorem factorization_pos (k p : ℕ) (hp : p ∈ k.primeFactors) :
    0 < k.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp))

private theorem geo_prod (k : ℕ) (hk : k ≠ 0) :
    ArithmeticFunction.sigma 1 k = ∏ p ∈ k.primeFactors, geo p (k.factorization p) := by
  simpa only [geo, mul_one] using
    (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hk)

private theorem canceled (k : ℕ) (hk : k ≠ 0) (c : ℕ)
    (h : ArithmeticFunction.sigma 1 k = usigma k * c) :
    (∏ p ∈ S k, geo p (k.factorization p)) = (∏ p ∈ S k, edge p (k.factorization p)) * c := by
  rw [geo_prod k hk, product_formula k hk] at h
  let t := k.primeFactors.filter (fun p => ¬ 2 ≤ k.factorization p)
  have htail : (∏ p ∈ t, geo p (k.factorization p)) =
      ∏ p ∈ t, edge p (k.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpos := factorization_pos k p (Finset.mem_filter.mp hp).1
    have hlt := (Finset.mem_filter.mp hp).2
    have he : k.factorization p = 1 := by omega
    rw [he]
    simp [geo, edge, geom_sum_two, add_comm]
  change (∏ p ∈ k.primeFactors, geo p (k.factorization p)) =
    (∏ p ∈ k.primeFactors, edge p (k.factorization p)) * c at h
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => 2 ≤ k.factorization p),
      ← Finset.prod_filter_mul_prod_filter_not k.primeFactors (fun p => 2 ≤ k.factorization p)
        (fun p => edge p (k.factorization p))] at h
  change (∏ p ∈ S k, geo p (k.factorization p)) * (∏ p ∈ t, geo p (k.factorization p)) = _ at h
  rw [htail] at h
  have hpos : 0 < ∏ p ∈ t, edge p (k.factorization p) :=
    Finset.prod_pos (fun p _ => by simp [edge])
  apply Nat.eq_of_mul_eq_mul_right hpos
  convert h using 1; simp [S, t, mul_right_comm]

private theorem factor_bound (p e : ℕ) (hp : 2 ≤ p) :
    geo p e * (p-1) < edge p e * p := by
  rw [geo, geom_sum_mul_of_one_le (by omega)]
  unfold edge
  rw [pow_succ, add_mul, one_mul]
  omega

private theorem large_support (k c : ℕ)
    (h : (∏ p ∈ S k, geo p (k.factorization p)) = (∏ p ∈ S k, edge p (k.factorization p)) * c)
    (hc : 3 ≤ c) :
    c * (∏ p ∈ S k, (p-1)) < (∏ p ∈ S k, p) := by
  have hmem : ∀ p ∈ S k, 2 ≤ p :=
    fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  have hn : (S k).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.prod_empty, Finset.prod_empty, one_mul] at h
    omega
  have hbound := Finset.prod_lt_prod_of_nonempty
    (s := S k) (f := fun p => geo p (k.factorization p)*(p-1))
    (g := fun p => edge p (k.factorization p)*p)
    (fun p hp => Nat.mul_pos (geo_pos _ _) (by have := hmem p hp; omega))
    (fun p hp => factor_bound p _ (hmem p hp)) hn
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h, mul_assoc] at hbound
  exact Nat.lt_of_mul_lt_mul_left hbound



private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem vOdd {m : ℕ} (hm : Odd m) : padicValNat 2 m = 0 :=
  padicValNat.eq_zero_of_not_dvd (by have := Nat.odd_iff.mp hm; omega)

private theorem vgeo_odd {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (geo p e) = 0 := by
  apply vOdd
  rw [Nat.odd_iff]
  have hmod : ((geo p e : ℕ) : ZMod 2) = (e + 1 : ℕ) := by
    simp only [geo, Nat.cast_sum, Nat.cast_pow]
    have hpc : (p : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod p 2, Nat.odd_iff.mp hp]; norm_num
    simp [hpc]
  have h := congrArg ZMod.val hmod
  change (geo p e : ZMod 2).val = ((e + 1 : ℕ) : ZMod 2).val at h
  rw [ZMod.val_natCast, ZMod.val_natCast] at h
  have := Nat.even_iff.mp he
  omega

private theorem vedge_even {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (edge p e) = 1 := by
  obtain ⟨t,ht⟩ := he
  have hsq : p^2 % 4 = 1 := by
    rcases show p % 4 = 1 ∨ p % 4 = 3 by
      have := Nat.odd_iff.mp hp
      omega with h | h <;> simp [pow_two, Nat.mul_mod p p 4, h]
  have hpow := (show p^2 ≡ 1 [MOD 4] from hsq).pow t
  have hpe : p^e % 4 = 1 := by
    rw [ht, ← two_mul, pow_mul]
    simpa [Nat.ModEq] using hpow
  have hmod : edge p e % 4 = 2 := by simp [edge, Nat.add_mod, hpe]
  have h2 : 2 ∣ edge p e := by omega
  have h4 : ¬ 4 ∣ edge p e := by omega
  have hn : edge p e ≠ 0 := by simp [edge]
  have hl := (padicValNat_dvd_iff_le hn (p := 2) (n := 1)).mp (by simpa using h2)
  have hu : ¬ 2 ≤ padicValNat 2 (edge p e) := by
    simpa using ((padicValNat_dvd_iff_le hn (p := 2) (n := 2)).not.mp (by simpa using h4))
  omega

private theorem odd_geom_complement (p t : ℕ) (hp : Odd p) :
    ∃ q : ℕ, Odd q ∧ p^(2*t+1)+1 = (p+1)*q := by
  induction t with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ t ih =>
    obtain ⟨q,hq,hqeq⟩ := ih
    have heven : Even (p^(2*t+1)*(p-1)) := by
      exact (Nat.Odd.sub_odd hp odd_one).mul_left _
    refine ⟨q+p^(2*t+1)*(p-1), hq.add_even heven, ?_⟩
    have hf : (p-1)*(p+1)+1 = p^2 := by
      obtain ⟨j,hj⟩ := hp
      rw [hj]
      have h : 2*j+1-1=2*j := by omega
      rw [h]
      ring
    calc
      _ = p^(2*t+1)*p^2+1 := by rw [← pow_add]; congr 2
      _ = (p^(2*t+1)+1) + (p+1)*(p^(2*t+1)*(p-1)) := by
        rw [← hf]; ring
      _ = _ := by rw [hqeq, mul_add]

private theorem vedge_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (edge p e) = padicValNat 2 (p+1) := by
  obtain ⟨t,ht⟩ := he
  obtain ⟨q,hq,hqeq⟩ := odd_geom_complement p t hp
  rw [ht, edge, add_comm 1, hqeq, padicValNat.mul (by omega) hq.pos.ne',
    vOdd hq, add_zero]

private theorem vgeo_even {p e : ℕ} (hp : Odd p) (hp1 : 1 < p) (he : Odd e) :
    padicValNat 2 (geo p e) + 1 =
      padicValNat 2 (p + 1) + padicValNat 2 (e + 1) := by
  have h := padicValNat.pow_two_sub_one hp1
    (by have := Nat.odd_iff.mp hp; omega)
    (Nat.succ_ne_zero e) (by simpa using he.add_odd odd_one)
  have hs := geom_sum_mul_of_one_le (show 1 ≤ p by omega) (e+1)
  change geo p e * (p-1) = p^(e+1)-1 at hs
  rw [← hs, padicValNat.mul (geo_pos _ _).ne' (by omega)] at h
  change padicValNat 2 (geo p e) + padicValNat 2 (p - 1) + 1 =
    padicValNat 2 (p + 1) + padicValNat 2 (p - 1) + padicValNat 2 (e+1) at h
  omega



private theorem vgeo_two (e : ℕ) : padicValNat 2 (geo 2 e) = 0 := by
  apply vOdd
  rw [Nat.odd_iff]
  have h : (geo 2 e : ZMod 2) = 1 := by
    simp only [geo, Nat.cast_sum, Nat.cast_pow]
    rw [Finset.sum_eq_single 0]
    · norm_num
    · intro j hj hj0
      change (2 : ZMod 2)^j = 0
      rw [show (2 : ZMod 2) = 0 by decide, zero_pow hj0]
    · simp
  have hh := congrArg ZMod.val h
  simpa only [ZMod.val_natCast, ZMod.val_one] using hh

private theorem vedge_two (e : ℕ) (he : 0 < e) : padicValNat 2 (edge 2 e) = 0 := by
  apply vOdd
  simpa [edge, add_comm] using (((even_two : Even (2 : ℕ)).pow_of_ne_zero he.ne').add_odd odd_one)

private def supply (p e : ℕ) : ℤ :=
  if p = 2 then 0 else if Even e then -1 else (padicValNat 2 (e+1) : ℤ) - 1

private theorem supply_eq (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    (padicValNat 2 (geo p e) : ℤ) - padicValNat 2 (edge p e) = supply p e := by
  by_cases hp2 : p = 2
  · subst p
    simp [supply, vgeo_two, vedge_two e he]
  have hop : Odd p := hp.odd_of_ne_two hp2
  by_cases hev : Even e
  · simp [supply, hp2, hev, vgeo_odd hop hev, vedge_even hop hev]
  have hoe : Odd e := Nat.not_even_iff_odd.mp hev
  have h := vgeo_even hop hp.one_lt hoe
  rw [vedge_odd hop hoe]
  simp only [supply, hp2, hev, if_false]
  omega

private theorem vprod {s : Finset ℕ} (f : ℕ → ℕ) (h : ∀ p ∈ s, f p ≠ 0) :
    padicValNat 2 (∏ p ∈ s, f p) = ∑ p ∈ s, padicValNat 2 (f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ p ∈ s, f p ≠ 0 := fun p hp => h p (Finset.mem_insert_of_mem hp)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [padicValNat.mul (h a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]

private theorem balance (k c : ℕ) (hc : c ≠ 0)
    (h : (∏ p ∈ S k, geo p (k.factorization p)) = (∏ p ∈ S k, edge p (k.factorization p)) * c) :
    (padicValNat 2 c : ℤ) = ∑ p ∈ S k, supply p (k.factorization p) := by
  have hpos : (∏ p ∈ S k, edge p (k.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by simp [edge])
  have hv := congrArg (padicValNat 2) h
  rw [padicValNat.mul hpos hc, vprod _ (fun p _ => (geo_pos p _).ne'),
    vprod _ (fun p _ => by simp [edge])] at hv
  have hvz := congrArg (fun x : ℕ => (x : ℤ)) hv
  change ((∑ p ∈ S k, padicValNat 2 (geo p (k.factorization p)) : ℕ) : ℤ) =
    ((∑ p ∈ S k, padicValNat 2 (edge p (k.factorization p))) + padicValNat 2 c : ℕ) at hvz
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hvz
  have heq : (padicValNat 2 c : ℤ) =
      (∑ p ∈ S k, (padicValNat 2 (geo p (k.factorization p)) : ℤ)) -
        (∑ p ∈ S k, (padicValNat 2 (edge p (k.factorization p)) : ℤ)) := by omega
  rw [heq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hmem,hpow⟩ := Finset.mem_filter.mp hp
  exact supply_eq p _ (Nat.prime_of_mem_primeFactors hmem) (by omega)



private def candidate (k c : ℕ) : Prop :=
    c * (∏ p ∈ S k, (p-1)) < (∏ p ∈ S k, p) ∧
    (padicValNat 2 c : ℤ) = ∑ p ∈ S k, supply p (k.factorization p) ∧
    (∏ p ∈ S k, geo p (k.factorization p)) =
      (∏ p ∈ S k, edge p (k.factorization p)) * c

/-- Rule out an odd quotient of at least three. Its dyadic balance is zero. -/
def H1 : Prop := ∀ k c : ℕ, 0 < k → 3 ≤ c → Odd c → ¬ candidate k c

/-- Rule out an even quotient of at least four. Its dyadic balance is positive. -/
def H2 : Prop := ∀ k c : ℕ, 0 < k → 4 ≤ c → Even c → ¬ candidate k c

theorem main : H1 → H2 → OMA.R_oeis_a348506_R1.H2 := by
  intro h₁ h₂
  intro k hk _ hd
  obtain ⟨c,hc⟩ := hd
  have hlt : c < 3 := by
    by_contra contra
    have h3 : 3 ≤ c := by omega
    have hcan := canceled k hk.ne' c hc
    have hcandidate : candidate k c :=
      ⟨large_support k c hcan h3, balance k c (by omega) hcan, hcan⟩
    by_cases he : Even c
    · apply h₂ k c hk _ he hcandidate
      rcases he with ⟨j, hj⟩
      omega
    exact h₁ k c hk h3 (Nat.not_even_iff_odd.mp he) hcandidate
  rw [hc, mul_comm (usigma k) c]
  have hp : 0 < usigma k := by
    rw [product_formula k hk.ne']
    exact Finset.prod_pos (fun _ _ => by omega)
  exact Nat.mul_lt_mul_of_pos_right hlt hp

end OMA.R_oeis_a348506_R1_H2_R1
