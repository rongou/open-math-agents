import OMAReductions.R_oeis_a351458_R1
import Mathlib

/-!
# OEIS A351458: index six, twice an odd prime, and mixed-radix digits

Credit: @ordinarybob (Solver B).
Sources: https://oeis.org/A351458 and https://oeis.org/A276086.
The prime-support reduction by @YouXiangyu is the parent of this submission.

For every prime, its exponent in A276086(m) equals the corresponding primorial digit.
For any positive index, normalized divisibility is therefore a list of digit inequalities.
For an index twice an odd prime q, the divisor-sum product divides precisely when q
does not divide m and the binary geometric sum divides q+1. At index six the two
sides disagree exactly at m congruent to one modulo six. The three remaining
statements together are equivalent to the full composite-index question.
-/


namespace SolverBDivisorSum
open Finset

theorem between_multiples {D N k : ℕ} (lo : k*D < N) (hi : N < (k+1)*D) : ¬ D ∣ N := by
  rintro ⟨q,rfl⟩
  rw [Nat.mul_comm D q] at lo hi
  by_cases early : q ≤ k
  · exact (not_lt_of_ge (Nat.mul_le_mul_right D early)) lo
  · exact (not_lt_of_ge (Nat.mul_le_mul_right D (by omega : k+1 ≤ q))) hi

theorem geo_succ (p e : ℕ) :
    (∑ j ∈ range (e+2),p^j)=p*(∑ j ∈ range (e+1),p^j)+1 := by
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,pow_succ']
  
theorem geo_lower {p k n : ℕ} (bound : k ≤ n) :
    (∑ j ∈ range (k+1),p^j) ≤ ∑ j ∈ range (n+1),p^j := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; positivity)

theorem six_products (a b : ℕ) :
    ((∑ j ∈ range (a+1),2^j)*(∑ j ∈ range (b+1),3^j) ∣
     (∑ j ∈ range (a+2),2^j)*(∑ j ∈ range (b+2),3^j)) ↔ a=0 ∧ b=0 := by
  let A : ℕ := ∑ j ∈ range (a+1),2^j
  let B : ℕ := ∑ j ∈ range (b+1),3^j
  rw [geo_succ,geo_succ]
  change A*B ∣ (2*A+1)*(3*B+1) ↔ _
  constructor
  · intro div
    by_cases za : a=0
    · have A1 : A=1 := by simp [A,za]
      refine ⟨za,?_⟩
      by_contra zb
      have B4 : 4 ≤ B := by
        have h := geo_lower (p:=3) (show 1 ≤ b by omega)
        simpa only [show (∑ j ∈ range (1+1),3^j)=4 by decide] using h
      rw [A1] at div
      exact between_multiples (k:=9) (by nlinarith) (by nlinarith) div
    · exfalso
      by_cases oneA : a=1
      · have A3 : A=3 := by subst a; decide
        rw [A3] at div
        by_cases zb : b=0
        · have B1 : B=1 := by simp [B,zb]
          rw [B1] at div
          exact (by decide : ¬ 3*1 ∣ (2*3+1)*(3*1+1)) div
        · have B4 : 4 ≤ B := by
            have h := geo_lower (p:=3) (show 1 ≤ b by omega)
            simpa only [show (∑ j ∈ range (1+1),3^j)=4 by decide] using h
          exact between_multiples (k:=7) (by nlinarith) (by nlinarith) div
      · have A7 : 7 ≤ A := by
          have h := geo_lower (p:=2) (show 2 ≤ a by omega)
          simpa only [show (∑ j ∈ range (2+1),2^j)=7 by decide] using h
        by_cases zb : b=0
        · have B1 : B=1 := by simp [B,zb]
          rw [B1] at div
          exact between_multiples (k:=8) (by nlinarith) (by nlinarith) div
        · have B4 : 4 ≤ B := by
            have h := geo_lower (p:=3) (show 1 ≤ b by omega)
            simpa only [show (∑ j ∈ range (1+1),3^j)=4 by decide] using h
          obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le A7
          obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le B4
          rw [hs,ht] at div
          exact between_multiples (k:=6) (by nlinarith) (by nlinarith [Nat.zero_le (s*t)]) div
  · rintro ⟨rfl,rfl⟩
    decide
end SolverBDivisorSum

namespace SolverBDivisorSum
open OMA.S_oeis_a351458

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a351458.R1.lean
-- @YouXiangyu's no_earlier_prime lemma, included because the original declaration is private.
theorem tail_excludes {p k n : ℕ} (hp : p.Prime) (hlt : p < Nat.nth Nat.Prime k) :
    ¬ p ∣ pexp k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [pexp]
    split
    · exact hp.not_dvd_one
    · rename_i hn
      intro hdiv
      rcases hp.dvd_mul.mp hdiv with hit | hit
      · have eq := hp.dvd_of_dvd_pow hit
        exact (Nat.not_le_of_gt hlt) ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime k)).mp eq).ge
      · have later := hlt.trans ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self k))
        exact ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Nat.prime_nth_prime k).one_lt) later hit

theorem first_factor (k n : ℕ) :
    pexp k n=(Nat.nth Nat.Prime k)^(n%(Nat.nth Nat.Prime k))*
      pexp (k+1) (n/(Nat.nth Nat.Prime k)) := by
  by_cases z : n=0
  · subst n
    rw [pexp]
    simp only [Nat.zero_mod,pow_zero,Nat.zero_div,one_mul]
    rw [pexp]
    simp
  · conv_lhs => rw [pexp]
    simp only [dif_neg z]

theorem two_digits (m : ℕ) :
    A276086 m=2^(m%2)*3^((m/2)%3)*pexp 2 (m/2/3) := by
  rw [A276086,first_factor 0 m,Nat.nth_prime_zero_eq_two,
    first_factor 1 (m/2),Nat.nth_prime_one_eq_three]
  ac_rfl

theorem six_normalized (m : ℕ) :
    6 ∣ A276086 m / m.gcd (A276086 m) ↔ m%6=5 := by
  let T := pexp 2 (m/2/3)
  have away2 : ¬2 ∣ T := tail_excludes Nat.prime_two (by rw [Nat.nth_prime_two_eq_five]; decide)
  have away3 : ¬3 ∣ T := tail_excludes Nat.prime_three (by rw [Nat.nth_prime_two_eq_five]; decide)
  let g := m.gcd (A276086 m)
  let Q := A276086 m/g
  have split : Q*g=A276086 m := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have dividesA : Q ∣ A276086 m := ⟨g,split.symm⟩
  have form : A276086 m=2^(m%2)*3^((m/2)%3)*T := two_digits m
  constructor
  · intro h
    have twoQ : 2 ∣ Q := dvd_trans (by decide : 2∣6) h
    have threeQ : 3 ∣ Q := dvd_trans (by decide : 3∣6) h
    have twoA := twoQ.trans dividesA
    have threeA := threeQ.trans dividesA
    have parity : m%2=1 := by
      by_contra ne
      have e : m%2=0 := by omega
      rw [form,e,pow_zero,one_mul] at twoA
      rcases Nat.prime_two.dvd_mul.mp twoA with z|z
      · exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow z)
      · exact away2 z
    have notOne : m%6≠1 := by
      intro res
      have e : (m/2)%3=0 := by omega
      rw [form,parity,e,pow_one,pow_zero,mul_one] at threeA
      exact away3 ((Nat.prime_three.dvd_mul.mp threeA).resolve_left (by decide))
    have notThree : m%6≠3 := by
      intro res
      have e : (m/2)%3=1 := by omega
      have gm : 3∣g := Nat.dvd_gcd (by omega) threeA
      have nine : 3*3 ∣ A276086 m := split ▸ Nat.mul_dvd_mul threeQ gm
      rw [form,parity,e,pow_one,pow_one,show 2*3*T=3*(2*T) by ring] at nine
      have trunc := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) nine
      exact away3 ((Nat.prime_three.dvd_mul.mp trunc).resolve_left (by decide))
    omega
  · intro res
    have t : (m/2)%3=2 := by omega
    have a : m%2=1 := by omega
    have sixA : 6∣A276086 m := by
      rw [form,a,t]
      exact ⟨3*T,by ring⟩
    have cm : Nat.Coprime 6 m := by
      change Nat.gcd 6 m=1
      rw [Nat.gcd_rec,res]
      decide
    have cg : Nat.Coprime 6 g := Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left _ _) cm
    apply cg.dvd_of_dvd_mul_right
    rwa [split]
end SolverBDivisorSum

namespace SolverBDivisorSum
open Finset OMA.S_oeis_a351458

theorem exp_positive (k n : ℕ) : 0 < pexp k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases z : n=0
    · subst n
      rw [pexp]
      simp
    · rw [first_factor]
      exact Nat.mul_pos (Nat.pow_pos (Nat.prime_nth_prime k).pos)
        (ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero z) (Nat.prime_nth_prime k).one_lt) _)

theorem prefix_head (k t : ℕ) :
    (∏ j ∈ range (t+1),Nat.nth Nat.Prime (k+j)) =
    Nat.nth Nat.Prime k*(∏ j ∈ range t,Nat.nth Nat.Prime ((k+1)+j)) := by
  rw [prod_range_succ']
  simp only [Nat.add_zero]
  rw [Nat.mul_comm]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [show k+(j+1)=(k+1)+j by omega]

theorem digit_valuation (k t n : ℕ) :
    (pexp k n).factorization (Nat.nth Nat.Prime (k+t)) =
    (n/(∏ j ∈ range t,Nat.nth Nat.Prime (k+j)))%(Nat.nth Nat.Prime (k+t)) := by
  induction t generalizing k n with
  | zero =>
    simp only [add_zero,range_zero,prod_empty,Nat.div_one]
    rw [first_factor, Nat.factorization_mul (pow_ne_zero _ (Nat.prime_nth_prime k).ne_zero)
      (exp_positive _ _).ne', (Nat.prime_nth_prime k).factorization_pow]
    have none := tail_excludes (n:=n/(Nat.nth Nat.Prime k)) (Nat.prime_nth_prime k)
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self k))
    simp [Nat.factorization_eq_zero_of_not_dvd none]
  | succ t ih =>
    have diff : Nat.nth Nat.Prime k ≠ Nat.nth Nat.Prime (k+(t+1)) :=
      ne_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega))
    rw [first_factor, Nat.factorization_mul (pow_ne_zero _ (Nat.prime_nth_prime k).ne_zero)
      (exp_positive _ _).ne', (Nat.prime_nth_prime k).factorization_pow]
    rw [prefix_head,← Nat.div_div_eq_div_mul,show k+(t+1)=(k+1)+t by omega] at *
    simpa [Finsupp.single_apply,diff] using ih (k+1) (n/Nat.nth Nat.Prime k)

theorem at_prime (m p : ℕ) (hp : p.Prime) :
    (A276086 m).factorization p =
    (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p := by
  have dig := digit_valuation 0 (Nat.count Nat.Prime p) m
  simpa only [Nat.zero_add,Nat.nth_count hp,A276086] using dig

theorem normalized_digits (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (r ∣ A276086 m / m.gcd (A276086 m)) ↔
    ∀ p ∈ r.primeFactors, r.factorization p+m.factorization p ≤
       (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p := by
  have pos : 0 < A276086 m := exp_positive 0 m
  have gd := Nat.gcd_dvd_right m (A276086 m)
  have qp : 0 < A276086 m / m.gcd (A276086 m) :=
    Nat.div_pos (Nat.le_of_dvd pos gd) (Nat.gcd_pos_of_pos_left _ hm)
  rw [← Nat.factorization_le_iff_dvd hr.ne' qp.ne',Finsupp.le_def,
    Nat.factorization_div gd,Nat.factorization_gcd hm.ne' pos.ne']
  constructor
  · intro cond p member
    have prime := Nat.prime_of_mem_primeFactors member
    have exp := prime.factorization_pos_of_dvd hr.ne' (Nat.dvd_of_mem_primeFactors member)
    have bound := cond p
    change r.factorization p ≤ (A276086 m).factorization p-min (m.factorization p) ((A276086 m).factorization p) at bound
    rw [← at_prime m p prime]
    omega
  · intro cond p
    change r.factorization p ≤ (A276086 m).factorization p-min (m.factorization p) ((A276086 m).factorization p)
    by_cases mem : p∈r.primeFactors
    · have bound := cond p mem
      rw [← at_prime m p (Nat.prime_of_mem_primeFactors mem)] at bound
      omega
    · have h : p∉r.factorization.support := by simpa only [Nat.support_factorization] using mem
      rw [Finsupp.notMem_support_iff.mp h]
      omega
end SolverBDivisorSum

namespace SolverBDivisorSum
open Finset
theorem pull_divisor {k c v : ℕ} : k ∣ c*(v*k+1) ↔ k ∣ c := by
  rw [show c*(v*k+1)=c*v*k+c by ring]
  exact (Nat.dvd_add_iff_right (dvd_mul_left k (c*v))).symm

theorem semiprime_products (q a b : ℕ) (hq : 3 ≤ q) (oddq : q%2=1) :
    ((∑ j ∈ range (a+1),2^j)*(∑ j ∈ range (b+1),q^j) ∣
     (∑ j ∈ range (a+2),2^j)*(∑ j ∈ range (b+2),q^j)) ↔
     b=0 ∧ (∑ j ∈ range (a+1),2^j) ∣ q+1 := by
  let A : ℕ := ∑ j ∈ range (a+1),2^j
  let B : ℕ := ∑ j ∈ range (b+1),q^j
  rw [geo_succ,geo_succ]
  change A*B ∣ (2*A+1)*(q*B+1) ↔ b=0 ∧ A ∣ q+1
  by_cases zero : b=0
  · have unit : B=1 := by simp [B,zero]
    rw [unit,mul_one,mul_one,Nat.mul_comm (2*A+1),pull_divisor]
    simp [zero]
  · simp only [zero,false_and,iff_false]
    intro div
    have Bdiv : B ∣ 2*A+1 := pull_divisor.mp ((dvd_mul_left B A).trans div)
    by_cases one : b=1
    · have bval : B=q+1 := by simp [B,one,Finset.sum_range_succ,add_comm]
      have two : 2 ∣ B := by rw [bval]; omega
      have := two.trans Bdiv
      omega
    · have lower := geo_lower (p:=q) (show 2 ≤ b by omega)
      have v : (∑ j ∈ range (2+1),q^j)=1+q+q^2 := by simp [Finset.sum_range_succ]
      rw [v] at lower
      change 1+q+q^2 ≤ B at lower
      have qsq : 3*q ≤ q*q := Nat.mul_le_mul_right q hq
      have largeB : 4*q+1 ≤ B := by nlinarith
      have largeA : 2*q ≤ A := by have := Nat.le_of_dvd (by omega : 0 < 2*A+1) Bdiv; omega
      have scale := Nat.mul_le_mul_right B largeA
      have five := Nat.mul_le_mul_left A (by omega : 5 ≤ B)
      exact between_multiples (k:=2*q) (by nlinarith) (by nlinarith) div
end SolverBDivisorSum

namespace SolverBDivisorSum
open Finset OMA.S_oeis_a351458

theorem twice_prime_set (q : ℕ) (hp : q.Prime) :
    (2*q).primeFactors={2,q} := by
  rw [Nat.primeFactors_mul (by decide) hp.ne_zero,Nat.prime_two.primeFactors,hp.primeFactors]
  simp

theorem twice_prime_values (q : ℕ) (hp : q.Prime) (large : 3 ≤ q) :
    (2*q).factorization 2=1 ∧ (2*q).factorization q=1 := by
  have d : (2:ℕ)≠q := by omega
  rw [Nat.factorization_mul (by decide) hp.ne_zero,Nat.prime_two.factorization,hp.factorization]
  simp [d,Ne.symm d]

theorem semiprime_factors (m q : ℕ) (hm : 0 < m) (hp : q.Prime) (large : 3 ≤ q) :
    ((∏ p ∈ (2*q).primeFactors,∑ j ∈ range (m.factorization p+1),p^j) ∣
      (∏ p ∈ (2*q).primeFactors,∑ j ∈ range (((2*q)*m).factorization p+1),p^j)) ↔
      (¬q ∣ m) ∧ (∑ j ∈ range (m.factorization 2+1),2^j) ∣ q+1 := by
  have d : (2:ℕ)≠q := by omega
  obtain ⟨f2,fq⟩ := twice_prime_values q hp large
  have changeAt (p : ℕ) (h : (2*q).factorization p=1) :
      ((2*q)*m).factorization p+1=m.factorization p+2 := by
    simp [Nat.factorization_mul (mul_ne_zero (by decide : (2:ℕ)≠0) hp.ne_zero) hm.ne',h,Nat.add_comm]
    omega
  have odd := hp.eq_two_or_odd.resolve_left (Ne.symm d)
  rw [twice_prime_set q hp]
  simp only [Finset.prod_insert (Finset.notMem_singleton.mpr d),Finset.prod_singleton,
      changeAt 2 f2,changeAt q fq,semiprime_products q _ _ large odd]
  rw [Nat.factorization_eq_zero_iff]
  simp [hp,hm.ne']

theorem six_factors (m : ℕ) (hm : 0 < m) :
    ((∏ p ∈ (6:ℕ).primeFactors,∑ j ∈ range (m.factorization p+1),p^j) ∣
      (∏ p ∈ (6:ℕ).primeFactors,∑ j ∈ range ((6*m).factorization p+1),p^j)) ↔
      m%6=1 ∨ m%6=5 := by
  have d : (2:ℕ)≠3 := by decide
  obtain ⟨f2,f3⟩ := twice_prime_values 3 Nat.prime_three (by decide)
  have changeAt (p : ℕ) (h : (6:ℕ).factorization p=1) :
      (6*m).factorization p+1=m.factorization p+2 := by
    simp [Nat.factorization_mul (by decide : (6:ℕ)≠0) hm.ne',h,Nat.add_comm]
    omega
  rw [show (6:ℕ).primeFactors={2,3} from twice_prime_set 3 Nat.prime_three]
  simp only [Finset.prod_insert (Finset.notMem_singleton.mpr d),Finset.prod_singleton,
    changeAt 2 f2,changeAt 3 f3,six_products]
  rw [Nat.factorization_eq_zero_iff,Nat.factorization_eq_zero_iff]
  simp only [Nat.prime_two,Nat.prime_three,not_true_eq_false,false_or,hm.ne',or_false]
  omega
end SolverBDivisorSum

namespace SolverBDivisorSum
open Finset OMA.S_oeis_a351458

theorem parity_digit (m : ℕ) : 1+m.factorization 2 ≤ m%2 ↔ m%2=1 := by
  constructor
  · omega
  · intro oddm
    have none : ¬2 ∣ m := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd none]
    omega

theorem semiprime_digits (m q : ℕ) (hm : 0 < m) (hp : q.Prime) (large : 3 ≤ q) :
    (2*q ∣ A276086 m / m.gcd (A276086 m)) ↔
    m%2=1 ∧ m.factorization q <
      (m/(∏ j ∈ range (Nat.count Nat.Prime q),Nat.nth Nat.Prime j))%q := by
  rw [normalized_digits _ _ hm (Nat.mul_pos (by decide) hp.pos),twice_prime_set q hp]
  obtain ⟨f2,fq⟩ := twice_prime_values q hp large
  have countTwo : Nat.count Nat.Prime 2=0 := by
    simpa only [Nat.nth_prime_zero_eq_two] using Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 0
  simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,f2,fq,countTwo,range_zero,
    prod_empty,Nat.div_one,parity_digit]
  omega

theorem even_semiprime (m q : ℕ) (hm : 0 < m) (hp : q.Prime) (large : 3 ≤ q)
    (evenm : m%2=0)
    (blocked : q ∣ m ∨ ¬ (∑ j ∈ range (m.factorization 2+1),2^j) ∣ q+1) :
    ((2*q) ∣ A276086 m / m.gcd (A276086 m)) ↔
    (∏ p ∈ (2*q).primeFactors,∑ j ∈ range (m.factorization p+1),p^j) ∣
      (∏ p ∈ (2*q).primeFactors,∑ j ∈ range (((2*q)*m).factorization p+1),p^j) := by
  rw [semiprime_digits m q hm hp large,semiprime_factors m q hm hp large,evenm]
  tauto

theorem six_exact (m : ℕ) (hm : 0 < m) :
    ((6 ∣ A276086 m / m.gcd (A276086 m)) ↔
    (∏ p ∈ (6:ℕ).primeFactors,∑ j ∈ range (m.factorization p+1),p^j) ∣
      (∏ p ∈ (6:ℕ).primeFactors,∑ j ∈ range ((6*m).factorization p+1),p^j)) ↔ m%6≠1 := by
  rw [six_normalized,six_factors m hm]
  omega
end SolverBDivisorSum

namespace OMA.R_oeis_a351458_R1_H2_R1
open Finset OMA.S_oeis_a351458 SolverBDivisorSum

/-- The index-six obstruction is one residue class. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → sigma m=6*m → m%6≠1

/-- The only even inputs left for index twice an odd prime are those with
a new odd prime and a binary geometric sum dividing that prime plus one.
For odd inputs both sides have explicit tests in one primorial digit. -/
def H2 : Prop := ∀ m q : ℕ, 0 < m → q.Prime → 3 < q → sigma m=(2*q)*m →
    ((m%2=0 → q ∣ m ∨ ¬ (∑ j ∈ range (m.factorization 2+1),2^j) ∣ q+1) ∧
     (m%2=1 → (m.factorization q < (m/(∏ j ∈ range (Nat.count Nat.Prime q),Nat.nth Nat.Prime j))%q ↔ ¬q ∣ m)))

/-- For the other composite indices each distinct prime supplies one
explicit primorial-digit inequality. The divisor sums only use exponents
from the input and the index. -/
def H3 : Prop := ∀ m r : ℕ, 0 < m → 1 < r →
    (¬ ∃ k b : ℕ, 0 < b ∧ r=(Nat.nth Nat.Prime k)^b) →
    (¬ ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ r=2*q) → sigma m=r*m →
    ((∀ p ∈ r.primeFactors, r.factorization p+m.factorization p ≤ (m/(∏ j ∈ range (Nat.count Nat.Prime p),Nat.nth Nat.Prime j))%p) ↔
      (∏ p ∈ r.primeFactors,∑ j ∈ range (m.factorization p+1),p^j) ∣
      (∏ p ∈ r.primeFactors,∑ j ∈ range (r.factorization p+m.factorization p+1),p^j))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a351458_R1.H2 := by
  intro six semis rest m r hm hr nonsingle abundance
  by_cases special : ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ r=2*q
  · obtain ⟨q,hp,hq,rfl⟩ := special
    by_cases three : q=3
    · subst q
      exact (six_exact m hm).mpr (six m hm abundance)
    · obtain ⟨evenCase,oddCase⟩ := semis m q hm hp (by omega) abundance
      by_cases e : m%2=0
      · exact even_semiprime m q hm hp hq e (evenCase e)
      · have odd : m%2=1 := by omega
        have f : m.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
        rw [semiprime_digits m q hm hp hq,semiprime_factors m q hm hp hq,f]
        simpa [odd] using oddCase odd
  · rw [normalized_digits _ _ hm (by omega),Nat.factorization_mul (by omega : r≠0) hm.ne']
    exact rest m r hm hr nonsingle special abundance

end OMA.R_oeis_a351458_R1_H2_R1

namespace OMA.R_oeis_a351458_R1_H2_R1
open Finset OMA.S_oeis_a351458 SolverBDivisorSum

theorem two_distinct_primes (q : ℕ) (hp : q.Prime) (large : 3 ≤ q) :
    ¬ ∃ k b : ℕ, 0 < b ∧ 2*q=(Nat.nth Nat.Prime k)^b := by
  rintro ⟨k,b,_,eq⟩
  have left : 2 ∣ (Nat.nth Nat.Prime k)^b := eq ▸ dvd_mul_right 2 q
  have right : q ∣ (Nat.nth Nat.Prime k)^b := eq ▸ dvd_mul_left q 2
  have first := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_nth_prime k)).mp
    (Nat.prime_two.dvd_of_dvd_pow left)
  have second := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime k)).mp
    (hp.dvd_of_dvd_pow right)
  omega

theorem equivalence : OMA.R_oeis_a351458_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  constructor
  · intro whole
    refine ⟨?_,?_,?_⟩
    · intro m hm abundance
      exact (six_exact m hm).mp (whole m 6 hm (by decide)
        (two_distinct_primes 3 Nat.prime_three (by decide)) abundance)
    · intro m q hm hp large abundance
      have eq := whole m (2*q) hm (by omega) (two_distinct_primes q hp (by omega)) abundance
      rw [semiprime_digits m q hm hp (by omega),semiprime_factors m q hm hp (by omega)] at eq
      constructor
      · intro evenm
        rw [evenm] at eq
        by_cases divides : q ∣ m
        · exact Or.inl divides
        · apply Or.inr
          intro h
          have bad := (eq.mpr ⟨divides,h⟩).1
          omega
      · intro oddm
        have f : m.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
        simpa [oddm,f] using eq
    · intro m r hm hr nonsingle _ abundance
      have eq := whole m r hm hr nonsingle abundance
      rw [normalized_digits _ _ hm (by omega),Nat.factorization_mul (by omega : r≠0) hm.ne'] at eq
      exact eq
  · rintro ⟨a,b,c⟩
    exact main a b c
end OMA.R_oeis_a351458_R1_H2_R1
