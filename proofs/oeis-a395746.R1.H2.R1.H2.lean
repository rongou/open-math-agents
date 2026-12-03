import OMAReductions.R_oeis_a395746_R1_H2_R1
import Mathlib

/-!
When the least prime p is 3 modulo 4, quadratic reciprocity shows that
p is a nonsquare at every larger prime factor q. The equations at p
therefore fix the exact power of two dividing q−1, independently of q.
Since (q+1)/2 divides n, this common valuation forces p to divide it.
A cyclotomic argument and LTE then lift the divisibility to the full
p-power in n. The equation at p forces that power to divide 1 or 3.
-/

namespace A395746LeastPrime

open Finset

private theorem cyclotomic_prime {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hb : 2 < b) :
    ∃ t : ℕ, t.Prime ∧ t ∣ b ^ p + 1 ∧ t % p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpo := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨d, hd⟩ : b + 1 ∣ b ^ p + 1 := by
    simpa using hpo.nat_add_dvd_pow_add_pow b 1
  have hd0 : d ≠ 0 := by
    intro h; rw [h, mul_zero] at hd; omega
  have hdp : padicValNat p d ≤ 1 := by
    by_cases hpb : p ∣ b + 1
    · have hpn : ¬ p ∣ b := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hpb h)
      have hval := padicValNat.pow_add_pow (p := p) hpo
        (x := b) (y := 1) hpb hpn hpo
      simp only [one_pow, padicValNat_self, hd,
        padicValNat.mul (by omega : b + 1 ≠ 0) hd0] at hval
      omega
    · have hnd : ¬ p ∣ d := by
        intro h
        have hf : p ∣ b ^ p + 1 := hd ▸ dvd_mul_of_dvd_right h _
        apply hpb
        apply (ZMod.natCast_eq_zero_iff (b+1) p).mp
        have hcast := (ZMod.natCast_eq_zero_iff (b ^ p + 1) p).mpr hf
        push_cast at hcast ⊢
        simpa only [ZMod.pow_card] using hcast
      rw [padicValNat.eq_zero_of_not_dvd hnd]
      omega
  have hbig : p < d := by
    have hpow : p * (b + 1) < b ^ p + 1 := by
      have hgen (k : ℕ) (hk : 3 ≤ k) : k * (b + 1) < b ^ k + 1 := by
        induction k, hk using Nat.le_induction with
        | base =>
          have h := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (show 3 ≤ b by omega) 2)
          rw [← pow_succ] at h
          change 9 * b ≤ b ^ 3 at h
          omega
        | succ k hk ih =>
          rw [pow_succ, mul_comm (b ^ k)]
          have h₁ := Nat.mul_le_mul_right (b + 1) (show k + 1 ≤ b * k by
            exact (show k + 1 ≤ 2 * k by omega).trans
              (Nat.mul_le_mul_right k (by omega)))
          rw [mul_assoc] at h₁
          exact h₁.trans_lt (by
            have h₂ := Nat.mul_le_mul_left b (show k * (b + 1) ≤ b ^ k by omega)
            omega)
      exact hgen p (by omega)
    rw [hd, mul_comm p] at hpow
    exact Nat.lt_of_mul_lt_mul_left hpow
  have hx : ∃ t : ℕ, t.Prime ∧ t ∣ d ∧ t ≠ p := by
    by_contra! h
    have hk := Nat.eq_prime_pow_of_unique_prime_dvd hd0 (p := p) (fun {t} => h t)
    have hk₁ : d.primeFactorsList.length ≤ 1 := by
      conv at hdp => lhs; arg 2; rw [hk]
      rwa [padicValNat.prime_pow] at hdp
    have hdle : d ≤ p := by
      calc d = p ^ d.primeFactorsList.length := hk
        _ ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hk₁
        _ = p := pow_one _
    omega
  obtain ⟨t, ht, htd, htp⟩ := hx
  have htd' : t ∣ b ^ p + 1 := by rw [hd]; exact dvd_mul_of_dvd_right htd _
  let _ : Fact t.Prime := ⟨ht⟩
  let x : ZMod t := -(b : ZMod t)
  have hxpow : x ^ p = 1 := by
    have he := (ZMod.natCast_eq_zero_iff (b ^ p + 1) t).mpr htd'
    push_cast at he
    change (-(b : ZMod t)) ^ p = 1
    rw [hpo.neg_pow]
    linear_combination -he
  have hgeom : ∑ i ∈ Finset.range p, (-(b : ℤ)) ^ i = (d : ℤ) := by
    have h := geom_sum_mul_neg (-(b : ℤ)) p
    rw [hpo.neg_pow] at h
    have hd' : (b : ℤ) ^ p + 1 = ((b : ℤ) + 1) * d := by exact_mod_cast hd
    apply mul_right_cancel₀ (show (b : ℤ) + 1 ≠ 0 by positivity)
    linear_combination h + hd'
  have hx1 : x ≠ 1 := by
    intro he
    have hgz := congrArg (fun z : ℤ => (z : ZMod t)) hgeom
    push_cast at hgz
    change (∑ i ∈ Finset.range p, x ^ i) = (d : ZMod t) at hgz
    simp [he, (ZMod.natCast_eq_zero_iff d t).mpr htd] at hgz
    exact htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp
      ((ZMod.natCast_eq_zero_iff p t).mp hgz))
  have horder : orderOf x = p := orderOf_eq_prime hxpow hx1
  have hne : x ≠ 0 := fun h => by
    rw [h, zero_pow hp.ne_zero] at hxpow
    exact zero_ne_one hxpow
  have hdiv : p ∣ t - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hne
  exact ⟨t, ht, htd', by
    obtain ⟨k, hk⟩ := hdiv
    have ht1 : t = 1 + p * k := by have := ht.two_le; omega
    rw [ht1, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)⟩

private theorem transfer_power {p q r a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 2 < q) (hr : Odd r) (hqp : p ∣ q + 1)
    (hpow : p ^ a ∣ q ^ r + 1)
    (hforbid : ∀ t : ℕ, t.Prime → t ∣ q ^ r + 1 → t % p ≠ 1) :
    p ^ a ∣ q + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ q := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hqp h)
  have hnr : ¬ p ∣ r := by
    rintro ⟨k, hk⟩
    have hkodd : Odd k := (Nat.odd_mul.mp (hk ▸ hr)).2
    have hb : 2 < q ^ k := hq.trans_le (le_self_pow (by omega) hkodd.pos.ne')
    obtain ⟨t, ht, htd, htm⟩ := cyclotomic_prime hp hp2 hb
    exact hforbid t ht (by simpa [hk, pow_mul, mul_comm p k] using htd) htm
  have hval := padicValNat.pow_add_pow (p := p) (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega)))
    (x := q) (y := 1) hqp hnd hr
  rw [one_pow, padicValNat.eq_zero_of_not_dvd hnr, add_zero] at hval
  rw [hp.pow_dvd_iff_le_factorization (by omega), Nat.factorization_def _ hp, ← hval,
    ← Nat.factorization_def _ hp, ← hp.pow_dvd_iff_le_factorization (by omega)]
  exact hpow

private def Equations (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, ∃ r : ℕ, 1 ≤ r ∧ p ^ n.factorization p * (p ^ r + 1) = 2 * n

private theorem pow_dvd_other {n p q r : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    p ^ n.factorization p ∣ q ^ r + 1 := by
  have hc := Nat.coprime_pow_primes (n.factorization p) (n.factorization q)
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hne
  apply hc.dvd_of_dvd_mul_left
  rw [h]
  exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) 2

private theorem prime_mem_of_dvd_shift {n q r t : ℕ} (hn : Odd n)
    (ht : t.Prime) (ht2 : 2 < t)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n)
    (hdiv : t ∣ q ^ r + 1) : t ∈ n.primeFactors := by
  have huv : t ∣ 2 * n := h ▸ dvd_mul_of_dvd_right hdiv _
  refine Nat.mem_primeFactors.mpr ⟨ht, (ht.dvd_mul.mp huv).resolve_left ?_, hn.pos.ne'⟩
  exact fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega

private theorem odd_prime_gt_two {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 2 < p := by
  have h₂ := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra! h
  have he : p = 2 := by omega
  have hd := Nat.dvd_of_mem_primeFactors hp
  subst p
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hd)

private theorem anchor_bound {n p c r : ℕ} {S : Finset ℕ}
    (hn : Odd n) (hp : p ∈ n.primeFactors) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hS : S.Nonempty) (hsub : S ⊆ n.primeFactors)
    (hval : p ^ r + 1 = c * ∏ q ∈ S, q ^ n.factorization q)
    (hlift : ∀ q ∈ S, p ^ n.factorization p ∣ q + 1) :
    p ^ n.factorization p ∣ c - 1 ∨ p ^ n.factorization p ∣ c + 1 := by
  classical
  let a := n.factorization p
  let m := p ^ a
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 := odd_prime_gt_two hn hp
  have hcop : (2 : ℕ).Coprime m :=
    (Nat.coprime_primes Nat.prime_two hp').mpr (by omega) |>.pow_right _
  have hge : a ≤ r := by
    obtain ⟨q, hq⟩ := hS
    have hq' := Nat.prime_of_mem_primeFactors (hsub hq)
    have hqpow : q ∣ q ^ n.factorization q :=
      dvd_pow_self q (hq'.factorization_pos_of_dvd hn.pos.ne'
        (Nat.dvd_of_mem_primeFactors (hsub hq))).ne'
    have hdiv : q ∣ p ^ r + 1 := by
      rw [hval]
      exact dvd_mul_of_dvd_right
        (hqpow.trans (Finset.dvd_prod_of_mem (fun j => j ^ n.factorization j) hq)) _
    have hqeven : 2 ∣ q + 1 := by
      have hod := Nat.odd_iff.mp (hq'.odd_of_ne_two (by
        have := odd_prime_gt_two hn (hsub hq); omega))
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hbound := Nat.le_of_dvd (by omega : 0 < q + 1)
      (hcop.mul_dvd_of_dvd_of_dvd hqeven (hlift q hq))
    by_contra! hlt
    have hpow : p ^ r < m := Nat.pow_lt_pow_right hp'.one_lt hlt
    have hqle := Nat.le_of_dvd (by positivity : 0 < p ^ r + 1) hdiv
    have hm : 1 < m := by
      dsimp [m]
      exact one_lt_pow₀ hp'.one_lt (by omega)
    omega
  have hzpow : (p : ZMod m) ^ r = 0 := by
    exact_mod_cast ((ZMod.natCast_eq_zero_iff (p ^ r) m).mpr (pow_dvd_pow p hge))
  have hzval : (1 : ZMod m) = (c : ZMod m) * ∏ q ∈ S, (q : ZMod m) ^ n.factorization q := by
    have hh := congrArg (fun k : ℕ => (k : ZMod m)) hval
    push_cast at hh
    simpa [hzpow] using hh
  have hzterms : ∀ q ∈ S, (q : ZMod m) = -1 := by
    intro q hq
    apply eq_neg_of_add_eq_zero_left
    have hh := (ZMod.natCast_eq_zero_iff (q + 1) m).mpr (hlift q hq)
    simpa using hh
  rw [Finset.prod_congr rfl (fun q hq => congrArg (fun z : ZMod m =>
    z ^ n.factorization q) (hzterms q hq)), Finset.prod_pow_eq_pow_sum] at hzval
  rcases neg_one_pow_eq_or (ZMod m) (∑ q ∈ S, n.factorization q) with hs | hs
  · simp only [hs, mul_one] at hzval
    left
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hc, Nat.cast_one, ← hzval, sub_self]
  · simp only [hs, mul_neg, mul_one] at hzval
    right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hzval, add_neg_cancel]

private theorem erase_factor {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n = p ^ n.factorization p * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := by
  conv_rhs => rw [mul_comm, Finset.prod_erase_mul _ _ hp]
  exact Nat.prod_primeFactors_pow_factorization (Nat.mem_primeFactors.mp hp).2.2

private theorem half_plus_one {n q r : ℕ} (hn : Odd n) (hq : q ∈ n.primeFactors)
    (hr : Odd r) (he : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    ∃ d : ℕ, q + 1 = 2 * d ∧ d ∣ n ∧ d < q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hq2 := odd_prime_gt_two hn hq
  obtain ⟨d, hd⟩ : 2 ∣ q + 1 := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hdiv : q + 1 ∣ 2 * n := by
    rw [← he]
    apply dvd_mul_of_dvd_right
    simpa using hr.nat_add_dvd_pow_add_pow q 1
  rw [hd] at hdiv
  exact ⟨d, hd, (Nat.dvd_of_mul_dvd_mul_left (by decide) hdiv), by omega⟩

private theorem mod_four_of_even_shift {t p r : ℕ} (ht : t.Prime) (ht2 : 2 < t)
    (hr : Even r) (hd : t ∣ p ^ r + 1) : t % 4 = 1 := by
  let _ : Fact t.Prime := ⟨ht⟩
  let _ : NeZero (t : ℕ) := ⟨ht.ne_zero⟩
  obtain ⟨k, hk⟩ := hr
  let x : ZMod t := (p : ZMod t) ^ k
  have hx : x ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (p ^ r + 1) t).mpr hd
    apply eq_neg_of_add_eq_zero_left
    push_cast at h
    simpa [x, hk, pow_add, pow_two] using h
  have hne : (-1 : ZMod t) ≠ 1 := by
    intro h
    have h' : (2 : ZMod t) = 0 := by linear_combination -h
    have htd := (ZMod.natCast_eq_zero_iff 2 t).mp (by exact_mod_cast h')
    have := Nat.le_of_dvd (by decide : 0 < 2) htd
    omega
  have hx4 : x ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hx]; norm_num
  have hxo : orderOf x = 4 := by
    have hoa : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
    have hob : ¬ orderOf x ∣ 2 := fun h => hne (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    obtain ⟨j, hj, hje⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hoa
    have hj2 : j = 2 := by
      by_contra hh
      apply hob
      rw [hje, ← pow_one (2 : ℕ)]
      exact pow_dvd_pow 2 (by omega)
    simp [hje, hj2]
  have hnonzero : x ≠ 0 := fun h => by rw [h] at hx4; norm_num at hx4
  have hdiv : 4 ∣ t - 1 := hxo ▸ ZMod.orderOf_dvd_card_sub_one hnonzero
  have := Nat.mod_eq_zero_of_dvd hdiv
  omega

theorem no_prime_one_mod {n p t : ℕ} (hn : Odd n) (he : Equations n)
    (hp : p ∈ n.primeFactors) (ht : t ∈ n.primeFactors) : t % p ≠ 1 := by
  intro htm
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ t := by rintro rfl; simp at htm
  obtain ⟨s, _, hs⟩ := he t ht
  have ha := hp'.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp)
  have hdiv : p ∣ t ^ s + 1 :=
    (dvd_pow_self p ha.ne').trans (pow_dvd_other hp ht hne hs)
  have hte : t ≡ 1 [MOD p] := htm.trans (Nat.mod_eq_of_lt hp'.one_lt).symm
  have hs' := (hte.pow s).add_right 1
  have h2mod : (t ^ s + 1) % p = 2 % p := by simpa [Nat.ModEq] using hs'
  have h2div : p ∣ 2 := Nat.dvd_of_mod_eq_zero (h2mod.symm.trans (Nat.mod_eq_zero_of_dvd hdiv))
  have hp2 := Nat.le_of_dvd (by decide : 0 < 2) h2div
  exact (not_le_of_gt (odd_prime_gt_two hn hp)) hp2

private theorem odd_other_exponent {n p q r : ℕ} (hn : Odd n)
    (hp : p ∈ n.primeFactors) (hmod : p % 4 = 3)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (he : q ^ n.factorization q * (q ^ r + 1) = 2 * n) : Odd r := by
  rcases Nat.even_or_odd r with hr | hr
  · have hp' := Nat.prime_of_mem_primeFactors hp
    have ha := hp'.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hdiv := (dvd_pow_self p ha.ne').trans (pow_dvd_other hp hq hne he)
    have := mod_four_of_even_shift hp' (odd_prime_gt_two hn hp) hr hdiv
    omega
  · exact hr

private theorem two_valuation_of_dvd_twice {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hde : d ∣ 2 * e) (hne : ¬ d ∣ e) :
    d.factorization 2 = e.factorization 2 + 1 := by
  have hle := (Nat.factorization_le_iff_dvd hd (mul_ne_zero (by decide) he)).mpr hde
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) he, Nat.prime_two.factorization] at hle
  have hv := hle 2
  simp at hv
  by_contra hbad
  apply hne
  apply (Nat.factorization_le_iff_dvd hd he).mp
  intro p
  rcases eq_or_ne p 2 with rfl | hneq
  · omega
  · simpa [Finsupp.single_eq_of_ne hneq] using hle p

private theorem order_two_valuation {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hr : 1 ≤ r)
    {x : ZMod q} (hx : ¬ IsSquare x) (hp : x ^ r = -1) :
    (q - 1).factorization 2 = r.factorization 2 + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨hq2⟩
  have hx0 : x ≠ 0 := fun h => hx (h ▸ IsSquare.zero)
  have hpow2 : x ^ (2 * r) = 1 := by rw [mul_comm, pow_mul, hp]; norm_num
  have hd0 : orderOf x ≠ 0 := (orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * r, by omega, hpow2⟩)).ne'
  have hnod : ¬ orderOf x ∣ r := by
    rw [orderOf_dvd_iff_pow_eq_one, hp]
    exact ZMod.neg_one_ne_one
  have hfirst := two_valuation_of_dvd_twice hd0 (by omega : r ≠ 0)
    (orderOf_dvd_of_pow_eq_one hpow2) hnod
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hhalf : 2 * (q / 2) = q - 1 := by omega
  have hdvd : orderOf x ∣ 2 * (q / 2) := hhalf ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have hneq : ¬ orderOf x ∣ q / 2 := fun h =>
    hx ((ZMod.euler_criterion q hx0).mpr (orderOf_dvd_iff_pow_eq_one.mp h))
  have hsecond := two_valuation_of_dvd_twice hd0 (by omega : q / 2 ≠ 0) hdvd hneq
  rw [← hhalf, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by omega : q / 2 ≠ 0),
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same]
  omega

private theorem shift_pow_eq_neg_one {p q r : ℕ} (h : q ∣ p ^ r + 1) :
    (p : ZMod q) ^ r = -1 := by
  have hc := (ZMod.natCast_eq_zero_iff (p ^ r + 1) q).mpr h
  push_cast at hc
  exact eq_neg_of_add_eq_zero_left hc

private theorem larger_valuation {n p r : ℕ} (hn : Odd n) (he : Equations n)
    (hp : p ∈ n.primeFactors) (hmod : p % 4 = 3)
    (hmin : ∀ q ∈ n.primeFactors, p ≤ q)
    (hr : 1 ≤ r) (hpr : p ^ n.factorization p * (p ^ r + 1) = 2 * n) :
    ∀ q ∈ n.primeFactors, p < q → (q - 1).factorization 2 = r.factorization 2 + 1 := by
  intro q hq hlt
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Fact q.Prime := ⟨pq⟩
  have hm4 := OMA.R_oeis_a395746_R1_H2_R1.all_but_least_mod_four hn he hp hmin q hq hlt
  obtain ⟨s, _, hqs⟩ := he q hq
  have hqmod : (q : ZMod p) ^ s = -1 := by
    have ha := pp.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    exact shift_pow_eq_neg_one ((dvd_pow_self p ha.ne').trans
      (pow_dvd_other hp hq hlt.ne hqs))
  have hqnsq : ¬ IsSquare (q : ZMod p) := by
    rintro ⟨y, hy⟩
    apply (ZMod.exists_sq_eq_neg_one_iff.mp ?_) hmod
    refine ⟨y ^ s, ?_⟩
    rw [← hqmod, hy, mul_pow]
  have hpnsq : ¬ IsSquare (p : ZMod q) := fun hs =>
    hqnsq ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hm4 (by
      have := odd_prime_gt_two hn hp
      omega)).mp hs)
  have ha := pq.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
  exact order_two_valuation pq (odd_prime_gt_two hn hq) hr hpnsq
    (shift_pow_eq_neg_one ((dvd_pow_self q ha.ne').trans
      (pow_dvd_other hq hp hlt.ne' hpr)))

private theorem divisor_one_mod {d m : ℕ} (hd : d ≠ 0)
    (h : ∀ t ∈ d.primeFactors, t ≡ 1 [MOD m]) : d ≡ 1 [MOD m] := by
  have hc : (d : ZMod m) = 1 := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd]
    push_cast
    apply Finset.prod_eq_one
    intro t ht
    have hz : (t : ZMod m) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff t 1 m).mpr (h t ht)
    simp [hz]
  exact (ZMod.natCast_eq_natCast_iff d 1 m).mp (by simpa using hc)

theorem no_least_three_mod_four {n p : ℕ} (hn : Odd n)
    (hcard : 3 ≤ n.primeFactors.card) (hn3 : ¬ 3 ∣ n) (he : Equations n)
    (hp : p ∈ n.primeFactors) (hmod : p % 4 = 3)
    (hmin : ∀ q ∈ n.primeFactors, p ≤ q) : False := by
  classical
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨r, hr, hpr⟩ := he p hp
  let c := r.factorization 2 + 1
  let m : ℕ := 2 ^ c
  have hc := larger_valuation hn he hp hmod hmin hr hpr
  let S := n.primeFactors.erase p
  have hS : S.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hp
    change 0 < (n.primeFactors.erase p).card
    omega)
  have hmem (q : ℕ) (hq : q ∈ S) : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hlt (q : ℕ) (hq : q ∈ S) : p < q :=
    lt_of_le_of_ne (hmin q (hmem q hq)) (Finset.ne_of_mem_erase hq).symm
  have hpred (q : ℕ) (hq : q ∈ S) : m ∣ q - 1 := by
    dsimp [m, c]
    rw [← hc q (hmem q hq) (hlt q hq)]
    exact Nat.ordProj_dvd _ _
  have hlift (q : ℕ) (hq : q ∈ S) : p ^ n.factorization p ∣ q + 1 := by
    obtain ⟨s, hs, hqs⟩ := he q (hmem q hq)
    have hsodd := odd_other_exponent hn hp hmod (hmem q hq) (hlt q hq).ne hqs
    obtain ⟨d, hd, hdn, hdlt⟩ := half_plus_one hn (hmem q hq) hsodd hqs
    have hdp : p ∣ d := by
      by_contra hdp
      have hdpos : d ≠ 0 := by omega
      have hdm := divisor_one_mod (m := m) hdpos (by
        intro t ht
        obtain ⟨htp, htd, _⟩ := Nat.mem_primeFactors.mp ht
        have htn := Nat.mem_primeFactors.mpr ⟨htp, htd.trans hdn, hn.pos.ne'⟩
        have hne : t ≠ p := fun h => hdp (h ▸ htd)
        exact ((Nat.modEq_iff_dvd' (by have := htp.two_le; omega)).mpr
          (hpred t (Finset.mem_erase.mpr ⟨hne, htn⟩))).symm)
      have hm := hdm.symm.dvd'
      have hm' : 2 * m ∣ q - 1 := by
        have hh := Nat.mul_dvd_mul_left 2 hm
        convert hh using 1
        omega
      have hf := (Nat.prime_two.pow_dvd_iff_le_factorization (by
        have := odd_prime_gt_two hn (hmem q hq); omega : q - 1 ≠ 0)).mp (show
          2 ^ (c+1) ∣ q - 1 by simpa [m, pow_succ, mul_comm] using hm')
      have hv := hc q (hmem q hq) (hlt q hq)
      dsimp [c] at hf
      omega
    have hpq : p ∣ q+1 := hd ▸ dvd_mul_of_dvd_right hdp 2
    refine transfer_power hpp (odd_prime_gt_two hn hp) (odd_prime_gt_two hn (hmem q hq)) hsodd
      hpq (pow_dvd_other hp (hmem q hq) (hlt q hq).ne hqs) ?_
    intro t ht htd htm
    have htt : 2 < t := by
      have ht2 := ht.two_le
      by_contra! hh
      have ht' : t = 2 := by omega
      have hp2 := odd_prime_gt_two hn hp
      subst t
      rw [Nat.mod_eq_of_lt hp2] at htm
      omega
    exact no_prime_one_mod hn he hp (prime_mem_of_dvd_shift hn ht htt hqs htd) htm
  have hprod : p ^ r + 1 = 2 * ∏ q ∈ S, q ^ n.factorization q := by
    have h := congrArg (2 * ·) (erase_factor hp)
    rw [← hpr] at h
    rw [mul_left_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos _) h
  have hbound := anchor_bound hn hp hr (by decide : 1 ≤ 2) hS hmem hprod hlift
  have hpos := hpp.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hdvd : p ∣ p ^ n.factorization p := dvd_pow_self p hpos.ne'
  rcases hbound with h | h
  · exact hpp.not_dvd_one (hdvd.trans h)
  · have heq := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hdvd.trans h)
    exact hn3 (heq ▸ Nat.dvd_of_mem_primeFactors hp)


end A395746LeastPrime

theorem OMA.solution : OMA.R_oeis_a395746_R1_H2_R1.H2 := by
  intro n hn hc _ hn3 he hex
  obtain ⟨p, hp, hmod, hmin, _⟩ := hex
  exact A395746LeastPrime.no_least_three_mod_four hn hc hn3 he hp hmod hmin
