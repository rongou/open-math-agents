import OMAReductions.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1
import Mathlib

/-!
For two distinct odd primes q and r, rule out fixed points of the form
q^6 r^(4*k) whenever 7*k+2 is a power of three. The family has no cutoff in
the primes or in k. A coprimality variant also excludes U = 5, 21, 69,
where U is the product of exponent-plus-one factors away from q.
-/

-- Credit: @damred
namespace OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1_H1_R1

open OMA.R_OeisA245211_conjecture_R2_H4_R4
open scoped BigOperators

private def W (p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e+1), p^j*(j+1)

private theorem w_prime_coprime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p.Coprime (W p e) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  unfold W at hd
  rw [Finset.sum_range_succ'] at hd
  simp only [pow_zero, zero_add, mul_one] at hd
  have hs : p ∣ ∑ i ∈ Finset.range e, p ^ (i + 1) * (i + 1 + 1) := by
    apply Finset.dvd_sum
    intro i hi
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hs).mpr hd)

private theorem w_six_cast (m q : ℕ) :
    (W q 6 : ZMod m) = ∑ j ∈ Finset.range 7, (q : ZMod m)^j * (j+1) := by
  simp only [W, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

private theorem w_six_no_three (q : ℕ) : ¬ 3 ∣ W q 6 := by
  have h : ∀ x : ZMod 3, (∑ j ∈ Finset.range 7, x ^ j * (j+1)) ≠ 0 := by
    decide +kernel
  intro hd
  exact h q ((w_six_cast 3 q).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))

private theorem w_six_no_eleven (q : ℕ) : ¬ 11 ∣ W q 6 := by
  have h : ∀ x : ZMod 11, (∑ j ∈ Finset.range 7, x ^ j * (j+1)) ≠ 0 := by
    decide +kernel
  intro hd
  exact h q ((w_six_cast 11 q).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))

private theorem w_six_no_thirtyseven (q : ℕ) : ¬ 37 ∣ W q 6 := by
  have h : ∀ x : ZMod 37, (∑ j ∈ Finset.range 7, x ^ j * (j+1)) ≠ 0 := by
    decide +kernel
  intro hd
  exact h q ((w_six_cast 37 q).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))

private theorem w_even_mod_four {r : ℕ} (hr : Odd r) (m : ℕ) :
    (W r (2*m) : ZMod 4) = (m : ZMod 4) + 1 := by
  have hr2 : (r : ZMod 4)^2 = 1 := by
    have hh := Nat.odd_iff.mp hr
    have hcases : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rw [← ZMod.natCast_mod r 4]
    rcases hcases with h | h <;> rw [h] <;> decide
  have htwice : (2 : ZMod 4) * (r : ZMod 4) = 2 := by
    obtain ⟨a, ha⟩ := hr
    rw [ha]
    push_cast
    ring_nf
    rw [show (4 : ZMod 4) = 0 by decide, mul_zero, add_zero]
  have hp (j : ℕ) : (r : ZMod 4)^(2*j) = 1 := by rw [pow_mul, hr2, one_pow]
  induction m with
  | zero => simp [W]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, W,
      show 2*m+2+1 = (2*m+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    rw [← W, ih, pow_succ _ (2*m), hp, one_mul,
      pow_succ _ (2*m+1), pow_succ _ (2*m), hp, one_mul, ← pow_two, hr2]
    have hterm : (r : ZMod 4) * (2*(m : ZMod 4)+1+1) =
        2*(m : ZMod 4)+2 := by
      calc
        _ = (2 * (r : ZMod 4))*((m : ZMod 4)+1) := by ring
        _ = _ := by rw [htwice]; ring
    push_cast
    rw [hterm]
    ring_nf
    rw [show (6 : ZMod 4) = 2 by decide, show (5 : ZMod 4) = 1 by decide, mul_one]

private theorem three_pow_order (t : ℕ) (h : 3^t % 7 = 2) : Even t := by
  have hh : (3^t : ℕ) ≡ 2 [MOD 7] := h
  have hc : (3^t : ℕ)^3 ≡ 1 [MOD 7] := by
    simpa using (hh.pow 3).trans (show (2 : ℕ)^3 ≡ 1 [MOD 7] by decide)
  rw [← pow_mul, Nat.mul_comm t 3, pow_mul] at hc
  have h6 : (3 : ℕ)^3 ≡ 6 [MOD 7] := by decide
  have ht := (h6.pow t).symm.trans hc
  by_contra ht'
  have htodd : Odd t := Nat.not_even_iff_odd.mp ht'
  obtain ⟨a, ha⟩ := htodd
  rw [ha, pow_succ, pow_mul] at ht
  have h36 : (6 : ℕ)^2 ≡ 1 [MOD 7] := by decide
  have hbad : 6 ≡ 1 [MOD 7] := by
    have hb := ((h36.pow a).mul (Nat.ModEq.refl 6)).symm.trans ht
    simpa using hb
  exact (by decide : ¬ 6 ≡ 1 [MOD 7]) hbad

private theorem three_pow_four (t : ℕ) (ht : Even t) :
    (3 : ZMod 4)^t = 1 := by
  obtain ⟨a, ha⟩ := ht
  rw [ha, ← two_mul, pow_mul, show (3 : ZMod 4)^2 = 1 by decide, one_pow]

/-- If the odd part of the target multiplier is one mod four and
coprime to the exponent-six factor, the two local factors cannot multiply
to the fixed-point identity. -/
private theorem six_two_prime_ne_of_coprime {q r k : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hqo : Odd q) (hro : Odd r)
    (hD : (7*k+2) % 4 = 1) (hcop : (W q 6).Coprime (7*k+2)) :
    OeisA245211.a (q^6 * r^(4*k)) ≠ q^6 * r^(4*k) := by
  intro hf
  let Q := q^6
  let R := r^(4*k)
  have hc : Q.Coprime R := ((Nat.coprime_primes hq hr).mpr hqr).pow _ _
  have hQ : 0 < Q := pow_pos hq.pos _
  have hR : 0 < R := pow_pos hr.pos _
  have hqp : Q.Coprime (W q 6) := (w_prime_coprime hq 6).pow_left 6
  have hrp : R.Coprime (W r (4*k)) := (w_prime_coprime hr (4*k)).pow_left _
  have hcard : (Q*R).divisors.card = 7*(4*k+1) := by
    rw [Nat.Coprime.card_divisors_mul hc]
    simp [Q, R, Nat.divisors_prime_pow hq, Nat.divisors_prime_pow hr]
  have hw : W q 6 * W r (4*k) = Q*R*(4*(7*k+2)) := by
    have ht := T_eq_a_add (Q*R) (Nat.mul_pos hQ hR)
    change OeisA245211.a (Q*R) = Q*R at hf
    rw [hf, T_mul_coprime _ _ hc, T_prime_pow _ _ hq, T_prime_pow _ _ hr, hcard] at ht
    change W q 6 * W r (4*k) = Q*R + Q*R*(7*(4*k+1)) at ht
    nlinarith only [ht]
  have hRdvd : R ∣ W q 6 := by
    apply hrp.dvd_of_dvd_mul_right
    rw [hw]
    exact ⟨Q*(4*(7*k+2)), by ring⟩
  have hQdvd : Q ∣ W r (4*k) := by
    apply hqp.dvd_of_dvd_mul_left
    rw [hw]
    exact ⟨R*(4*(7*k+2)), by ring⟩
  obtain ⟨x, hx⟩ := hRdvd
  obtain ⟨y, hy⟩ := hQdvd
  have hxy : x*y = 4*(7*k+2) := by
    rw [hx, hy, show (R*x)*(Q*y) = (Q*R)*(x*y) by ring] at hw
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hQ hR) hw
  have hxD : x.Coprime (7*k+2) := hcop.of_dvd_left ⟨R, by rw [hx]; ring⟩
  have hxd : x ∣ 4 := hxD.dvd_of_dvd_mul_right ⟨y, hxy.symm⟩
  have hko : Odd k := by
    apply Nat.odd_iff.mpr
    omega
  have hwr4 : (W r (4*k) : ZMod 4) = 3 := by
    have hm : (W r (4*k) : ZMod 4) = (2*k : ℕ) + 1 := by
      simpa only [show 2*(2*k) = 4*k by omega] using w_even_mod_four hro (2*k)
    obtain ⟨a, ha⟩ := hko
    rw [hm, ha]
    push_cast
    ring_nf
    rw [show (4 : ZMod 4) = 0 by decide, mul_zero, add_zero]
  have hyo : Odd y := by
    have hwodd : Odd (W r (4*k)) := (W_odd_iff r (4*k) hro).mpr (Or.inl (by omega))
    rw [hy] at hwodd
    exact (Nat.odd_mul.mp hwodd).2
  have hx4 : 4 ∣ x := by
    have hc4 : Nat.Coprime 4 y := by
      have hh := ((show Nat.Prime 2 by decide).coprime_iff_not_dvd.mpr hyo.not_two_dvd_nat).pow_left 2
      simpa using hh
    exact hc4.dvd_of_dvd_mul_right ⟨(7*k+2), hxy⟩
  have hx4eq : x = 4 := Nat.dvd_antisymm hxd hx4
  have hy3 : y = (7*k+2) := by rw [hx4eq] at hxy; omega
  have hQmod : (Q : ZMod 4) = 1 := by
    have hsq : (q : ZMod 4)^2 = 1 := by
      have hqo' := Nat.odd_iff.mp hqo
      have hc : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rw [← ZMod.natCast_mod q 4]
      rcases hc with h | h <;> rw [h] <;> decide
    simp only [Q, Nat.cast_pow]
    rw [show (6 : ℕ) = 2*3 by decide, pow_mul, hsq, one_pow]
  have hDcast : ((7*k+2 : ℕ) : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod (7*k+2) 4, hD, Nat.cast_one]
  rw [hy, Nat.cast_mul, hQmod, one_mul, hy3, hDcast] at hwr4
  exact (by decide : (1 : ZMod 4) ≠ 3) hwr4

/-- An unbounded family in the exponent-six branch. -/
theorem six_two_prime_ne {q r k t : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hqo : Odd q) (hro : Odd r) (hD : 7*k+2 = 3^t) :
    OeisA245211.a (q^6 * r^(4*k)) ≠ q^6 * r^(4*k) := by
  have ht : Even t := three_pow_order t (by rw [← hD]; omega)
  apply six_two_prime_ne_of_coprime hq hr hqr hqo hro
  · rw [hD]
    have hm : ((3^t : ℕ) : ZMod 4) = ((1 : ℕ) : ZMod 4) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using three_pow_four t ht
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff _ _ _).mp hm
  · rw [hD]
    exact ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (w_six_no_three q)).symm.pow_right t

private theorem find_profile {n q U : ℕ} (hn : 0 < n)
    (hq : q ∈ n.primeFactors) (heq : n.factorization q = 6)
    (he : ∀ p ∈ n.primeFactors.erase q, n.factorization p % 4 = 0)
    (hU : (∏ r ∈ n.primeFactors.erase q, (n.factorization r + 1)) = U)
    (hUp : 1 < U)
    (hindec : ∀ d : ℕ, 1 < d → d ∣ U → d % 4 = 1 → d = U) :
    ∃ r : ℕ, r ∈ n.primeFactors.erase q ∧ n = q^6 * r^(U-1) := by
  classical
  let s := n.primeFactors.erase q
  have hs : s.Nonempty := by
    by_contra hnil
    have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnil
    change (∏ r ∈ s, (n.factorization r + 1)) = U at hU
    rw [hz, Finset.prod_empty] at hU
    omega
  obtain ⟨r, hr⟩ := hs
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  have hsplit : (n.factorization r + 1) *
      (∏ p ∈ s.erase r, (n.factorization p + 1)) = U := by
    rw [Finset.mul_prod_erase s (fun p => n.factorization p + 1) hr]
    exact hU
  have hrU : n.factorization r + 1 = U := by
    have hrpos := hpos r (Finset.mem_of_mem_erase hr)
    have hmod := he r hr
    exact hindec _ (by omega) ⟨_, hsplit.symm⟩ (by omega)
  have hrem : (∏ p ∈ s.erase r, (n.factorization p + 1)) = 1 := by
    rw [hrU] at hsplit
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < U)
      (hsplit.trans (Nat.mul_one U).symm)
  have hno : s.erase r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpp := hpos p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hpd : n.factorization p + 1 ∣ 1 := by
      have hd := Finset.dvd_prod_of_mem (fun p => n.factorization p + 1) hp
      rwa [hrem] at hd
    have := Nat.dvd_one.mp hpd
    omega
  refine ⟨r, hr, ?_⟩
  have hf := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [← Finset.mul_prod_erase _ _ hq] at hf
  change n = q^(n.factorization q) * ∏ p ∈ s, p^(n.factorization p) at hf
  rw [← Finset.mul_prod_erase _ _ hr, hno, Finset.prod_empty, mul_one, heq,
    show n.factorization r = U-1 by omega] at hf
  exact hf

private theorem small_profile_indec (U d : ℕ) (hU : U = 5 ∨ U = 21 ∨ U = 69)
    (hd : 1 < d) (hdvd : d ∣ U) (hmod : d % 4 = 1) : d = U := by
  have hle : d ≤ U := Nat.le_of_dvd (by omega) hdvd
  rcases hU with h | h | h <;> subst U <;> interval_cases d <;> (revert hmod hdvd; decide)

/-- The remaining two-prime case. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
    ∀ q : ℕ, n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q} →
      n.factorization q = 6 → (n.primeFactors.erase q).card = 1 →
      let U := ∏ p ∈ n.primeFactors.erase q, (n.factorization p + 1)
      5 < U → U ≠ 21 → U ≠ 69 → padicValNat 2 (U - 1) = 2 →
      (∀ r ∈ n.primeFactors.erase q, ∀ k t : ℕ, 7*k+2 = 3^t → n ≠ q^6*r^(4*k)) →
      OeisA245211.a n ≠ n

/-- The case with at least two other primes, giving a cofactor at least 25. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
    ∀ q : ℕ, n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = {q} →
      n.factorization q = 6 → 2 ≤ (n.primeFactors.erase q).card →
      let U := ∏ p ∈ n.primeFactors.erase q, (n.factorization p + 1)
      25 ≤ U → U ≠ 69 → padicValNat 2 (U - 1) = 2 → OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1.H1 := by
  classical
  intro two many n hn hodd hns he q hq h6 hU hv hfix
  let U := ∏ p ∈ n.primeFactors.erase q, (n.factorization p + 1)
  change 1 < U at hU
  change padicValNat 2 (U-1) = 2 at hv
  have hqmem : q ∈ n.primeFactors := by
    have h : q ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) := by
      rw [hq]
      simp
    exact (Finset.mem_filter.mp h).1
  have he' (p : ℕ) (hp : p ∈ n.primeFactors.erase q) : n.factorization p % 4 = 0 := by
    obtain ⟨hpq, hp'⟩ := Finset.mem_erase.mp hp
    have hnot : n.factorization p % 4 ≠ 2 := by
      intro h
      have hmem : p ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) :=
        Finset.mem_filter.mpr ⟨hp', h⟩
      rw [hq] at hmem
      exact hpq (Finset.mem_singleton.mp hmem)
    have hm := Nat.mod_eq_zero_of_dvd (he p hp')
    omega
  have hqp := Nat.prime_of_mem_primeFactors hqmem
  have hqo := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqmem)
  have hb (r : ℕ) (hr : r ∈ n.primeFactors.erase q) (k t : ℕ) (hd : 7*k+2 = 3^t) :
      n ≠ q^6*r^(4*k) := by
    intro heq
    have hrmem := Finset.mem_of_mem_erase hr
    rw [heq] at hfix
    exact six_two_prime_ne hqp
      (Nat.prime_of_mem_primeFactors hrmem) (Finset.mem_erase.mp hr).1.symm
      hqo (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrmem)) hd hfix
  have h5 : 5 ≤ U := by
    have h4 : 2^2 ∣ U-1 :=
      (padicValNat_dvd_iff_le (by omega : U-1 ≠ 0)).mpr hv.ge
    change 4 ∣ U-1 at h4
    have hle := Nat.le_of_dvd (by omega : 0 < U-1) h4
    omega
  have hsmall (u : ℕ) (hu : U = u) (hs : u = 5 ∨ u = 21 ∨ u = 69) : False := by
    obtain ⟨r, hr, hnr⟩ :=
      find_profile (U := u) hn hqmem h6 he' hu (by omega) (fun d => small_profile_indec u d hs)
    have hrmem := Finset.mem_of_mem_erase hr
    have hrp := Nat.prime_of_mem_primeFactors hrmem
    have hro := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrmem)
    have hqr := (Finset.mem_erase.mp hr).1.symm
    rcases hs with h | h | h <;> rw [h] at hnr
    · exact hb r hr 1 2 (by decide) hnr
    · have hD : (7*5+2) % 4 = 1 := by decide
      have hcop : (W q 6).Coprime (7*5+2) :=
        ((show Nat.Prime 37 by decide).coprime_iff_not_dvd.mpr (w_six_no_thirtyseven q)).symm
      rw [hnr] at hfix
      exact six_two_prime_ne_of_coprime hqp hrp hqr hqo hro hD hcop hfix
    · have hD : (7*17+2) % 4 = 1 := by decide
      have hcop : (W q 6).Coprime (7*17+2) :=
        ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr (w_six_no_eleven q)).symm.pow_right 2
      rw [hnr] at hfix
      exact six_two_prime_ne_of_coprime hqp hrp hqr hqo hro hD hcop hfix
  have h5ne : U ≠ 5 := fun h => hsmall 5 h (Or.inl rfl)
  have h69 : U ≠ 69 := fun h => hsmall 69 h (Or.inr (Or.inr rfl))
  let s := n.primeFactors.erase q
  by_cases hs : s.card = 1
  · exact two n hn hodd hns he q hq h6 hs (by omega)
      (fun h => hsmall 21 h (Or.inr (Or.inl rfl))) h69 hv hb hfix
  · have hsne : s.Nonempty := by
      by_contra hnil
      have hz := Finset.not_nonempty_iff_eq_empty.mp hnil
      change 1 < ∏ p ∈ s, (n.factorization p + 1) at hU
      rw [hz, Finset.prod_empty] at hU
      omega
    have hs2 : 2 ≤ s.card := by
      have := Finset.card_pos.mpr hsne
      omega
    have hbound : 25 ≤ U := by
      have hprod : (∏ _p ∈ s, (5 : ℕ)) ≤ U := by
        apply Finset.prod_le_prod'
        intro p hp
        have hmod := he' p hp
        have hpos : n.factorization p ≠ 0 := by
          have hm := Finset.mem_of_mem_erase hp
          rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
          exact hm
        omega
      rw [Finset.prod_const] at hprod
      exact (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 5) hs2).trans hprod
    exact many n hn hodd hns he q hq h6 hs2 hbound h69 hv hfix

end OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1_H1_R1
