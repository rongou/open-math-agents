import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-! v3(n) = 13 and v2(n) = 2^t * u with t >= 33 and u odd: then u = 1.

Credits. The certificate framework (namespaces ZFrontier, ZSearch, ZComponents) and the 60-node tree for the key
<3,2,8,{}> are taken from pull request 64891 of @ptc-prover-bot (the sibling step with 2^20 exactly dividing v2(n)),
itself a parametric form of @drdedge's merged exponent-7 proof
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1. The lemmas near_mersenne and moduli are copied from
@drdedge's merged proof of the exponent-7 analogue of this step,
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1 (namespace SevenGap there), and the lemma
zero_marked below follows the idea of SevenZero.zero_forest in that file.

What is new here. With T = 2^t the pull request needs T + 1 composite, which is unknown when t is a power of two
(2^t + 1 is then a Fermat number). The only place where it is used is the complement component without factors of
three, where a Mersenne prime 2^(T+1) - 1 could occur as a leaf. If 4 divides t, that prime is 1 mod 3 and 6 mod 11,
so the only prime r of the component with 2^(T+1) - 1 dividing r + 1 has r + 1 >= 8 (2^(T+1) - 1) (the multipliers 2,
4 and 6 give a multiple of 11, a multiple of 3, and a successor divisible by 3). Its weight, the Mersenne leaves with
exponent at least T + 3 and the mark itself are together too light (zero_marked). If 4 does not divide t then 3 or 5
divides 2^t + 1 and the argument of the pull request applies.

Forced primes {5,7,13,17,19,103,617,398581}; the rest satisfies (2^a+1) prod(p+1) = 2^(a-14) 3^9 prod p. -/

namespace ZFrontier
open Finset

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

theorem step_shape {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end ZFrontier

namespace ZFrontier
open Finset

def oddShift (y : ℕ) := (y+1)/2^((y+1).factorization 2)

theorem least_has_no_child {P : Finset ℕ} {y : ℕ} (pr : ∀q∈P,q.Prime ∧ 3<q)
    (hy : y∈P) (least : ∀q∈P,y≤q) : ∀q∈P,¬q∣y+1 := by
  intro q hq d
  have y2 : y≠2 := by have := (pr y hy).2; omega
  have q2 : q≠2 := by have := (pr q hq).2; omega
  have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2 (pr y hy).1 y2 d
  have := least q hq
  have := (pr q hq).2
  omega

end ZFrontier

namespace ZFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end ZFrontier

namespace ZFrontier
open Finset

/-- Any nonnegative set of endpoint prices and a price per unit of 3-adic
    valuation give an upper bound on the combined weight of the leaves. -/
theorem price_bound {S X : Finset ℕ} {c : ℕ} {rate : ℚ}
    {charge : ℕ → ℕ} {uses : ℕ → Finset ℕ} {weight price : ℕ → ℚ}
    (rate0 : 0≤rate) (price0 : ∀f∈X,0≤price f)
    (within : ∀y∈S,uses y⊆X)
    (unique : ∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total : (∑y∈S,charge y) ≤ c)
    (localBound : ∀y∈S,weight y ≤ (charge y:ℚ)*rate+∑f∈uses y,price f) :
    (∑y∈S,weight y) ≤ (c:ℚ)*rate+∑f∈X,price f := by
  classical
  have rows (y) (hy:y∈S) : (∑f∈uses y,price f) =
      ∑f∈X,if f∈uses y then price f else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨within y hy h,h⟩,fun h => h.2⟩
  have cols (f) (hf:f∈X) : (∑y∈S,if f∈uses y then price f else 0) ≤ price f := by
    rw [←Finset.sum_filter]
    have card : (S.filter (fun y => f∈uses y)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y hy z hz =>
        unique f hf y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (price0 f hf)).trans_eq (one_mul _)
  have endpoints : (∑y∈S,∑f∈uses y,price f) ≤ ∑f∈X,price f := by
    simp_rw [Finset.sum_congr rfl rows, Finset.sum_comm (s:=S) (t:=X)]
    exact Finset.sum_le_sum cols
  have numeric : (∑y∈S,(charge y:ℚ)) ≤ (c:ℚ) := by exact_mod_cast total
  calc
    (∑y∈S,weight y) ≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f) :=
      Finset.sum_le_sum localBound
    _ ≤ (c:ℚ)*rate+∑f∈X,price f := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right numeric rate0) endpoints

end ZFrontier

namespace ZFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD

end ZFrontier

namespace ZSearch
def powMod (b e m : Nat) : Nat :=
  if e = 0 then 1%m else
    let h := powMod b (e/2) m
    let t := (h*h)%m
    if e%2 == 1 then (t*b)%m else t
termination_by e

def possiblePrime (p : Nat) : Bool := Id.run do
  if p ≤ 1 then return false
  for t in [2,3,5,7,11,13,17,19,23,29,31] do
    if p%t == 0 then return p == t
  return [2,3,5,7,11].all (fun t => powMod t p p == t%p)


theorem powMod_correct (b e m : ℕ) : powMod b e m = b^e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split
    · rename_i h
      simp [h]
    · rename_i ne
      have small : e/2<e := by omega
      rw [ih _ small]
      by_cases parity : e%2=1
      · simp only [parity,beq_self_eq_true,ite_true]
        have ex : e = e/2+e/2+1 := by omega
        conv_rhs => rw [ex,pow_succ,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]
      · have ex : e=e/2+e/2 := by omega
        have eq : (e%2==1)=false := by simpa using parity
        simp only [eq,Bool.false_eq_true,ite_false]
        conv_rhs => rw [ex,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]

theorem fermat_necessary {p : ℕ} (hp : p.Prime) (b : ℕ) :
    powMod b p p = b % p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [powMod_correct]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

set_option maxHeartbeats 1000000 in
theorem prime_passes {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  have big : ¬p≤1 := by have := hp.two_le; omega
  have test (b : ℕ) : (powMod b p p == b%p)=true := by simp [fermat_necessary hp]
  have trial (t : ℕ) (ht:t.Prime) (d : p%t=0) : (p==t)=true := by
    have h := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero d)
    simp [h]
  by_cases tiny : p≤31
  · interval_cases p <;> first | decide +kernel | norm_num at hp
  have nd (t : ℕ) (ht : t.Prime) (lt : t≤31) : p%t≠0 := by
    intro dv
    have e := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero dv)
    omega
  have v2 := nd 2 (by norm_num) (by decide)
  have v3 := nd 3 (by norm_num) (by decide)
  have v5 := nd 5 (by norm_num) (by decide)
  have v7 := nd 7 (by norm_num) (by decide)
  have v11 := nd 11 (by norm_num) (by decide)
  have v13 := nd 13 (by norm_num) (by decide)
  have v17 := nd 17 (by norm_num) (by decide)
  have v19 := nd 19 (by norm_num) (by decide)
  have v23 := nd 23 (by norm_num) (by decide)
  have v29 := nd 29 (by norm_num) (by decide)
  have v31 := nd 31 (by norm_num) (by decide)
  simp [possiblePrime,big,List.forIn_cons,List.forIn_nil,test,v2,v3,v5,v7,v11,v13,v17,v19,v23,v29,v31]

end ZSearch

namespace ZFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : oddShift y ∣ 3^c*(∏f∈X,f)) :
    1≤(oddShift y).factorization 3 ∨ ∃f∈X,f∣oddShift y := by
  have nz : oddShift y≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣oddShift y; rw [eq]; exact dvd_zero _)
  have ne : oddShift y≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*oddShift y = y+1 at h
    simpa [eq] using h.symm
  let f := (oddShift y).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣oddShift y := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩

end ZFrontier

/-! The initial balance: strip the primes forced by 1 + 3^13. -/
namespace ZComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 2000000 in
theorem stripped {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (ex:n.factorization 3=13) :
    let a:=padicValNat 2 n
    ∃P : Finset ℕ,(∀p∈P,p.Prime ∧ 3<p ∧ p∉({5,7,13,17,19,103,617,398581}:Finset ℕ)) ∧
      (2^a+1)*32768*(∏p∈P,(p+1))=2^(a+1)*19683*(∏p∈P,p) := by
  classical
  dsimp only
  rw [←Nat.factorization_def n Nat.prime_two]
  let a:=n.factorization 2
  have nn := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2≤n.factorization r := fun g => r3 ((kernel r).mp
      ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [ex] at E
  change (2^a+1)*(1+3^13)*(∏p∈Q,(p+1))=2^(a+1)*3^13*∏p∈Q,p at E
  have F := facts hp (prime_dvd_three_pow (e:=13)) E
  have down {p q : ℕ} (pP:p∈Q) (pq:q.Prime) (n2:q≠2) (n3:q≠3) (d:q∣p+1) : q∈Q :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p398581 : 398581∈Q := F.2.2.2.2.2.2.1 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := down (q:=17) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p19 := down (q:=19) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p617 := down (q:=617) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p5 := down (q:=5) p19 (by norm_num) (by decide) (by decide) (by decide)
  have p103 := down (q:=103) p617 (by norm_num) (by decide) (by decide) (by decide)
  have p13 := down (q:=13) p103 (by norm_num) (by decide) (by decide) (by decide)
  have p7 := down (q:=7) p13 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {5,7,13,17,19,103,617,398581}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I,insert_subset_iff,p398581,p17,p19,p617,p5,p103,p13,p7]
  have balance : (2^a+1)*32768*(∏q∈P,(q+1)) = 2^(a+1)*19683*∏q∈P,q := by
    rw [←prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at E
    change (2^a+1)*(1+3^13)*((∏q∈P,(q+1))*(∏q∈I,(q+1))) =
      2^(a+1)*3^13*((∏q∈P,q)*(∏q∈I,q)) at E
    have va : (∏q∈I,(q+1))=6197424864583680 := by decide +kernel
    have vb : (∏q∈I,q)=3722655948517415 := by decide +kernel
    rw [va,vb] at E
    apply Nat.eq_of_mul_eq_mul_left (n:=301535131829910615) (by decide)
    linear_combination E
  refine ⟨P,?_,balance⟩
  intro p h
  obtain ⟨hQ,hI⟩ := mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p≠3 := by simpa using (mem_filter.mp hQ).2
  exact ⟨pr.1,by omega,hI⟩

end ZComponents

/-! Partition the prime successors according to two factors of the external source. -/
namespace ZComponents
open Finset

theorem partition_source (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 3<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

end ZComponents

/-! Charge and successor bounds for a component of an arbitrary external source. -/
namespace ZComponents
open Finset ZFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem comp_budget {F m c D : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P) (term : ∀y∈T,∀q∈P,¬q∣y+1) : (∏y∈T,oddShift y)∣3^c*(∏f∈X,f) := by
  let v := ∏y∈T,oddShift y
  have divshift (y : ℕ) : oddShift y ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd oddShift (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d := h.trans (dvd_mul_left (∏q∈P,(q+1)) (F*D))
  rw [E] at d
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq:q∈P) : v.Coprime q := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y hy
    exact (((pr q hq).1.coprime_iff_not_dvd).mpr
      (fun d=>term y hy q hq (d.trans (divshift y)))).symm
  exact (cop2.pow_right m).dvd_of_dvd_mul_left ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d)

theorem component_step {F m c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape : p+1=2^k*3^j*(∏q∈U,q))
    (E : F*D*(∏q∈P,(q+1)) = 2^m*(3^c*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    F*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^m*(3^(c-j)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^c = 3^j*3^(c-j) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

theorem component_coordinates {F m c D y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (oddShift y).factorization 3
    let U := X.filter (fun f=>f∣oddShift y)
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have mass := comp_budget pr balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : oddShift y ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape⟩ := step_shape px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : oddShift y = 3^j*(∏f∈U,f) := by
    unfold oddShift
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (oddShift y).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣oddShift y) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩

theorem component_price {F m c D lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((oddShift y).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣oddShift y),price f := by
  classical
  let U := X.filter (fun f=>f∣oddShift y)
  let j := (oddShift y).factorization 3
  have st : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have ledger := comp_budget pr balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := component_coordinates pr px x2 x3 balance hy terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply (tail y (by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]

theorem component_gap {F m D c : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (apart : ∀q∈P,q∉X)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (closeF : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m)
    (below : (D:ℚ)/(3^c*(∏f∈X,f):ℕ) ≤ 1) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀q∈L,∀r∈P,¬r∣q+1) ∧
      1-(D:ℚ)/(3^c*(∏f∈X,f):ℕ)-2/(2:ℚ)^100 ≤ ∑q∈L,2/((q:ℚ)-1) := by
  let K := 3^c*(∏f∈X,f)
  let N := insert 2 (insert 3 X)
  have kn : 0<K := Nat.mul_pos (by positivity) (prod_pos fun f hf=>(px f hf).pos)
  have kq : (0:ℚ)<K := by exact_mod_cast kn
  have pw : (0:ℚ)<(2:ℚ)^m := by positivity
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have kpr (p : ℕ) (hp:p.Prime) (dvd:p∣2^m*K) : p∈N := by
    rcases hp.dvd_mul.mp dvd with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)))
    apply mem_insert_of_mem
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨f,hf,df⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq hp (px f hf)).mp df) ▸ hf)
  have doubling : (2^0+1)*(F*D)*(∏q∈P,(q+1))=2^(0+1)*(2^m*K)*(∏q∈P,q) := by
    change F*D*(∏q∈P,(q+1))=2^m*K*(∏q∈P,q) at E
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) E
  let weight := fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,lp,leaf,lower⟩ := master_gen (m:=0) pp kpr (Nat.mul_pos (by positivity) kn) doubling weight
    (fun q hq=>⟨one_add_le_B (pr q hq).1.two_le, le_rfl⟩) (fun _ _ _ _ _ _ bad=> (bad rfl).elim)
  refine ⟨L,lp,?_,?_⟩
  · intro q hq r hr d
    have rh := leaf q hq r (pp r hr).1 (pp r hr).2 d
    rcases mem_insert.mp rh with e|h
    · exact (pp r hr).2 e
    · rcases mem_insert.mp h with e|h
      · have := (pr r hr).2; omega
      · exact apart r hr h
  have hw q (hq:q∈L) : 1 ≤ weight q := by
    have v := one_add_le_B (pr q (lp hq)).1.two_le
    dsimp [weight]; linarith [show 0≤1/(q:ℚ) by positivity]
  let x := ((F:ℚ)*D)/((2:ℚ)^m*K)
  have xx : 0≤x := by dsimp [x]; positivity
  have chain : 1 ≤ x*(∏q∈L,weight q) := by
    push_cast at lower
    norm_num at lower
    dsimp [x]; linarith only [lower]
  have sumB := gap_of_prod hw xx chain
  have rate : x ≤ (D:ℚ)/K+2/(2:ℚ)^100 := by
    change (D:ℚ)/K ≤ 1 at below
    have err := mul_le_mul_of_nonneg_left below (by norm_num : 0≤2/(2:ℚ)^100)
    have fbound := (div_le_iff₀ pw).mpr closeF
    calc x = ((F:ℚ)/(2:ℚ)^m)*((D:ℚ)/K) := by dsimp [x]; ring
         _ ≤ (1+2/(2:ℚ)^100)*((D:ℚ)/K) := mul_le_mul_of_nonneg_right fbound (by positivity)
         _ ≤ _ := by linarith only [err]
  have sumEq : (∑q∈L,(weight q-1)) = ∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl
    intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (lp hq)).2
    dsimp [weight]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [sumEq] at sumB
  change 1-(D:ℚ)/K-2/(2:ℚ)^100≤_
  linarith

end ZComponents

/-! A finite certificate for components with a prescribed supply of threes. -/
namespace ZComponents
open Finset ZFrontier

structure Key where
  b : ℕ
  c : ℕ
  D : ℕ
  X : Finset ℕ
  deriving DecidableEq

structure Realizes (t : Key) where
  F : ℕ
  m : ℕ
  P : Finset ℕ
  source_pos : 0<F
  lo : (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F
  hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m
  pr : ∀q∈P,q.Prime ∧ 3<q ∧ t.b<q ∧ q∉({5,7,13,17,19,103,617,398581}:Finset ℕ)
  ends : ∀f∈t.X,f.Prime ∧ 3<f ∧ f≤t.b
  balance : F*t.D*(∏q∈P,(q+1))=2^m*(3^t.c*(∏f∈t.X,f))*(∏q∈P,q)

abbrev Impossible (t : Key) := Realizes t → False
def shape (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
def child (t : Key) (k j : ℕ) (U : Finset ℕ) : Key :=
  let y:=shape k j U
  ⟨y,t.c-j,t.D*2^k,insert y (t.X \ U)⟩

def sameKey (s t : Key) : Bool :=
  s.b == t.b && s.c == t.c && s.D == t.D && decide (s.X=t.X)

theorem sameKey_iff {s t : Key} : sameKey s t=true ↔ s=t := by
  cases s; cases t
  simp [sameKey,and_assoc]

theorem abundant (t : Key) (num : (1+1/(2:ℚ)^100)*(3^t.c*(∏f∈t.X,f):ℕ)<t.D) : Impossible t := by
  intro r
  let K:=3^t.c*(∏f∈t.X,f)
  have pp : 0<∏q∈r.P,q := prod_pos (fun q h=>(r.pr q h).1.pos)
  have lifts : (∏q∈r.P,q)≤∏q∈r.P,(q+1) := prod_le_prod' (fun _ _ => Nat.le_succ _)
  have h : r.F*t.D≤2^r.m*K := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ lifts).trans_eq r.balance) pp
  have hq : (r.F:ℚ)*t.D≤(2:ℚ)^r.m*K := by exact_mod_cast h
  have upper := mul_le_mul_of_nonneg_right r.lo (show (0:ℚ)≤K by positivity)
  have pos : (0:ℚ)<r.F := by exact_mod_cast r.source_pos
  change (1+1/(2:ℚ)^100)*(K:ℚ)<t.D at num
  nlinarith only [hq,upper,mul_pos pos (sub_pos.mpr num)]

structure Data where
  z : ℕ
  H : ℕ
  e : ℕ
  rate : ℚ
  cost : ℕ→ℚ

def PriceOK (t : Key) (h : Data) : Prop :=
  2≤h.H ∧ 2≤h.e ∧ (t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)≤1 ∧
  2/((h.H:ℚ)-1)≤h.rate ∧ (∀f∈t.X,2/((h.H:ℚ)-1)≤h.cost f) ∧
  (∀k : Fin h.e,let q:=2^k.val-1; q<h.z ∨ q∈({5,7,13,17,19,103,617,398581}:Finset ℕ) ∨ ZSearch.possiblePrime q=false) ∧
  8/(3*((2:ℚ)^h.e-2))+((t.c:ℚ)*h.rate+∑f∈t.X,h.cost f)<
   1-(t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)-2/(2:ℚ)^100

def Table (t : Key) (h : Data) : Prop :=
  ∀k : Fin ((h.H+1).log2+1), ∀j : Fin (t.c+1), ∀U∈t.X.powerset,
    let q:=shape k j U
    1≤k.val → h.z≤q → q≤h.H → j.val≠0 ∨ U.Nonempty →
    (2/((q:ℚ)-1) ≤ (j.val:ℚ)*h.rate+∑f∈U,h.cost f) ∨ ZSearch.possiblePrime q=false

def Edges (t : Key) (z : ℕ) (kids : List Key) : Prop :=
  ∀k : Fin ((z+1).log2+1),∀j : Fin (t.c+1),∀U∈t.X.powerset,
    let y:=shape k j U
    1≤k.val → t.b<y → y<z → y∉({5,7,13,17,19,103,617,398581}:Finset ℕ) →
    kids.any (sameKey (child t k j U))=true ∨ ZSearch.possiblePrime y=false

set_option synthInstance.maxSize 1024 in
instance (t : Key) (h : Data) : Decidable (PriceOK t h) := by unfold PriceOK; infer_instance
instance (t : Key) (h : Data) : Decidable (Table t h) := by unfold Table; infer_instance
instance (t : Key) (z : ℕ) (xs : List Key) : Decidable (Edges t z xs) := by unfold Edges; infer_instance

theorem price_cut {t : Key} {h : Data} (ok : PriceOK t h) (table : Table t h)
    (r : Realizes t) (allBig : ∀q∈r.P,h.z≤q) : False := by
  classical
  obtain ⟨Hmin,he,below,cr,cp,mt,close⟩:=ok
  have pr (q) (hq:q∈r.P) := And.intro (r.pr q hq).1 (r.pr q hq).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  have apart (q) (hq:q∈r.P) (xin:q∈t.X) := (Nat.not_le_of_lt (r.pr q hq).2.2.1) (r.ends q xin).2.2
  obtain ⟨L,sub,term,gap⟩ := component_gap pr px apart r.balance r.hi below
  have pos : 0<(h.H:ℚ)-1 := by
    have : (2:ℚ)≤h.H := by exact_mod_cast Hmin
    linarith
  have cb : 0≤2/((h.H:ℚ)-1) := by positivity
  have cover (y) (hy:y∈r.P) (trm:∀q∈r.P,¬q∣y+1) (nm : ¬∃k:ℕ,y+1=2^k) :
      2/((y:ℚ)-1) ≤ ((oddShift y).factorization 3:ℚ)*h.rate+∑f∈t.X.filter (fun f=>f∣oddShift y),h.cost f := by
    apply component_price (H:=h.H) pr px x2 x3 r.balance cb cr cp _ _ hy trm nm (allBig y hy)
    · intro q hq
      have qt : (h.H:ℚ)<q := by exact_mod_cast hq
      rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) pos]; linarith
    · intro k j U hu
      dsimp only
      intro kp lo hi prime used
      rcases table k j U hu kp lo hi used with good|bad
      · exact good
      · exact False.elim (Bool.noConfusion (bad.symm.trans (ZSearch.prime_passes prime)))
  have expFloor (q) (hq:q∈r.P) (k:ℕ) (eq:q+1=2^k) : h.e≤k := by
    by_contra! less
    have test := mt ⟨k,less⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    rcases test with a|a|a
    · exact (Nat.not_lt_of_ge (allBig q hq)) a
    · exact (r.pr q hq).2.2.2 a
    · exact Bool.noConfusion (a.symm.trans (ZSearch.prime_passes (pr q hq).1))
  let M := L.filter (fun q=>∃k:ℕ,q+1=2^k)
  let T := L.filter (fun q=>¬∃k:ℕ,q+1=2^k)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈L ∧ ¬∃ k:ℕ,q+1=2^k)
  have tsub : T⊆r.P := fun q hq=>sub (ot q hq).1
  have nz (q) (_:q∈T) : oddShift q≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣oddShift q; rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation nz px x3 (comp_budget pr r.balance tsub (fun y hy=>term y (ot y hy).1))
  let W := fun q : ℕ=>2/((q:ℚ)-1)
  have tB : (∑q∈T,W q) ≤ (t.c:ℚ)*h.rate+∑f∈t.X,h.cost f := by
    apply price_bound (cb.trans cr) (fun f hf=>cb.trans (cp f hf)) (fun q _=>filter_subset _ t.X)
      (fun f hf q hq s hs dq ds=>one f hf q hq s hs (mem_filter.mp dq).2 (mem_filter.mp ds).2) charge
    intro q hq
    exact cover q (tsub hq) (term q (ot q hq).1) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^h.e-2)) := by
    apply mersenne_excess_sum he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := sub qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈L,W q := sum_filter_add_sum_filter_not _ _ _
  change _ ≤ ∑q∈L,W q at gap
  linarith only [gap,close,split,tB,mB]

theorem certify {t : Key} {h : Data} {kids : List Key}
    (ok : PriceOK t h) (tab : Table t h) (edges : Edges t h.z kids)
    (children : ∀k∈kids, Impossible k) : Impossible t := by
  intro r
  by_cases big : ∀q∈r.P,h.z≤q
  · exact price_cut ok tab r big
  push_neg at big
  obtain ⟨q,hq,smallq⟩:=big
  let p:=r.P.min' ⟨q,hq⟩
  have pm : p∈r.P := r.P.min'_mem _
  have least (v) (hv:v∈r.P) : p≤v := r.P.min'_le v hv
  have small := (least q hq).trans_lt smallq
  have pr (v) (hv:v∈r.P) := And.intro (r.pr v hv).1 (r.pr v hv).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  obtain ⟨k,kp,kz,jc,us,sh⟩ := component_coordinates pr px x2 x3 r.balance pm
    (least_has_no_child pr pm least) (Nat.le_of_lt small)
  let U:=t.X.filter (fun f=>f∣oddShift p)
  let j:=(oddShift p).factorization 3
  have y : shape k j U=p := by unfold shape; change p+1=2^k*3^j*(∏f∈U,f) at sh; rw [←sh]; omega
  obtain good|bad := edges ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us kp
    (y ▸ (r.pr p pm).2.2.1) (y ▸ small) (y ▸ (r.pr p pm).2.2.2)
  · obtain ⟨v,hv,qv⟩:=List.any_eq_true.mp good
    have member : child t k j U∈kids := (sameKey_iff.mp qv) ▸ hv
    apply children _ member
    change Realizes ⟨shape k j U,t.c-j,t.D*2^k,insert (shape k j U) (t.X \ U)⟩
    rw [y]
    have gt := (r.pr p pm).2.2.1
    have fresh : p∉t.X := fun h => (Nat.not_le_of_lt gt) (r.ends p h).2.2
    refine ⟨r.F,r.m,r.P.erase p,r.source_pos,r.lo,r.hi,?_,?_,?_⟩
    · intro f hf
      have hh := r.pr f (mem_of_mem_erase hf)
      exact ⟨hh.1,hh.2.1,lt_of_le_of_ne (least f (mem_of_mem_erase hf)) (ne_of_mem_erase hf).symm,hh.2.2.2⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|h
      · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
      · have hh:=r.ends f (mem_sdiff.mp h).1
        exact ⟨hh.1,hh.2.1,hh.2.2.trans gt.le⟩
    · exact component_step pm fresh (mem_powerset.mp us) jc (fun f hf=>(px f hf).pos) sh r.balance
  · exact Bool.noConfusion (bad.symm.trans (ZSearch.prime_passes (y ▸ (pr p pm).1)))

end ZComponents

/-! A complementary component with zero ternary charge. -/
namespace ZComponents
open Finset ZFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_zero_complement {T G Y : ℕ} {P : Finset ℕ}
    (large : 6≤T) (nomark : 2^(T+1)-1∉P)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^6).trans (Nat.pow_le_pow_right (by decide) large)
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice W
    (fun q h=>⟨one_add_le_B (pr q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM (q) (hq:q∈L) : ∃k:ℕ,T+2≤k ∧ k%2=1 ∧ q+1=2^k := by
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := by
      intro e
      have e2 : q+1=2^(T+1) := e ▸ eq
      have same : 2^(T+1)-1=q := by omega
      exact nomark (same ▸ sub hq)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤T+2) allM
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,W q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^6).trans (Nat.pow_le_pow_right (by decide) large))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have strong : 3/(4*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-3 by linarith),
      mul_nonneg (sub_nonneg.mpr z8) (le_of_lt zp),zp]
  have denom : 0<3*(4*(Z:ℚ)-2) := by linarith
  have weak : (8:ℚ)/(3*(4*(Z:ℚ)-2))<3/(4*(Z:ℚ)) := by
    rw [div_lt_div_iff₀ denom (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+2)=4*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  linarith only [gap,tail,strong,weak]

end ZComponents

/-! A complementary component with zero ternary charge that contains the Mersenne prime 2^(T+1)-1. -/
namespace ZComponents
open Finset ZFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/- Copied from SevenGap.near_mersenne in the merged exponent-7 proof (@drdedge). -/
theorem near_mersenne {p r : ℕ} (pbig : 11<p) (p3 : p%3=1) (p11 : p%11=6)
    (pr : r.Prime) (oddp : Odd p) (oddr : Odd r) (div : p∣r+1) (free : ¬3∣r+1) :
    8*p≤r+1 := by
  obtain ⟨k,hk⟩ := div
  have even : 2∣p*k := by rw [←hk]; obtain ⟨v,hv⟩ := oddr; omega
  have ek : 2∣k := (Nat.prime_two.dvd_mul.mp even).resolve_left (by obtain ⟨i,hi⟩:=oddp; omega)
  by_contra! small
  have bound : k<8 := by
    by_contra! h
    have le := Nat.mul_le_mul_left p h
    rw [←hk,mul_comm p 8] at le
    omega
  have cases : k=0 ∨ k=2 ∨ k=4 ∨ k=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · omega
  · have d : 11∣r := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pr).mp d
    omega
  · have d : 3∣r := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d
    omega
  · exact free (by omega)

/- Copied from SevenGap.moduli in the merged exponent-7 proof (@drdedge). -/
theorem moduli {t : ℕ} (ht : 4≤t) (four : 4∣t) :
    let p := 2^(2^t+1)-1
    p%3=1 ∧ p%11=6 := by
  obtain ⟨k,hk⟩:=four
  have kpos : 0<k := by omega
  obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kpos)
  have step (i : ℕ) : (2:ℕ)^(4*(i+1))%10=6 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show 4*(i+1+1)=4*(i+1)+4 by omega,pow_add,Nat.mul_mod,ih]
      decide
  have b10 : (2:ℕ)^t%10=6 := by simpa [hk,hj,Nat.succ_eq_add_one] using step j
  have b2 : Even ((2:ℕ)^t) := even_iff_two_dvd.mpr (by simpa using (pow_dvd_pow (2:ℕ) (by omega : 1≤t)))
  have z11 : (2:ℕ)^(2^t+1)%11=7 := by
    have h := Nat.mod_add_div ((2:ℕ)^t) 10
    rw [b10] at h
    conv_lhs => rw [show 2^t+1=7+10*(2^t/10) by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
    rw [Nat.mul_mod, Nat.pow_mod 1024]
    norm_num
  have z3 : (2:ℕ)^(2^t+1)%3=2 := by
    obtain ⟨k,h⟩:=b2
    conv_lhs => rw [show (2:ℕ)^t+1=1+2*k by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
    rw [Nat.mul_mod, Nat.pow_mod 4]
    norm_num
  dsimp
  have hp : 0<(2:ℕ)^(2^t+1) := by positivity
  omega

/-- The arithmetic of `zero_marked`: with `z = 2^T >= 64`, complement source `g`, `(z+1) g = z y + 1`, the mark
`2z - 1` moved to the source side (`X = 2 z g / (y (2z-1))`), and leaf weights at most
`A1 = 8/(3(8z-2))` (Mersenne exponents at least `T+3`) plus `A2 = 1/(8z-5)` (one leaf above the mark). -/
theorem marked_numeric {z y g A1 A2 X : ℚ} (hz : 64≤z) (hy : z≤y) (eq : (z+1)*g=z*y+1)
    (hA1 : A1*(3*(8*z-2))=8) (hA2 : A2*(8*z-5)=1)
    (hX : X*(y*(2*z-1))=2*z*g) (key : 1-(A1+A2)≤X) : False := by
  have d3 : 0≤y*(2*z-1) := mul_nonneg (by linarith) (by linarith)
  have k1 : (1-(A1+A2))*(y*(2*z-1)) ≤ 2*z*g := by
    have h := mul_le_mul_of_nonneg_right key d3
    rwa [hX] at h
  have k2 : (1-(A1+A2))*(y*(2*z-1))*(z+1) ≤ 2*z*(z*y+1) := by
    have h := mul_le_mul_of_nonneg_right k1 (by linarith : (0:ℚ)≤z+1)
    have e : 2*z*g*(z+1)=2*z*(z*y+1) := by rw [←eq]; ring
    linarith only [h,e]
  have k3 : y*(z-1)-2*z ≤ (A1+A2)*(y*(2*z-1)*(z+1)) := by linarith only [k2]
  have D : (0:ℚ)≤3*(8*z-2)*(8*z-5) := mul_nonneg (by linarith) (by linarith)
  have hA : (A1+A2)*(3*(8*z-2)*(8*z-5))=88*z-46 := by
    linear_combination (8*z-5)*hA1+3*(8*z-2)*hA2
  have k4 : (y*(z-1)-2*z)*(3*(8*z-2)*(8*z-5)) ≤ (88*z-46)*(y*(2*z-1)*(z+1)) := by
    have h := mul_le_mul_of_nonneg_right k3 D
    have e : (A1+A2)*(y*(2*z-1)*(z+1))*(3*(8*z-2)*(8*z-5)) =
        ((A1+A2)*(3*(8*z-2)*(8*z-5)))*(y*(2*z-1)*(z+1)) := by ring
    rw [e,hA] at h
    exact h
  obtain ⟨d,hd,rfl⟩ := le_iff_exists_nonneg_add.mp hz
  obtain ⟨e,he,rfl⟩ := le_iff_exists_nonneg_add.mp hy
  nlinarith only [k4,hd,he,mul_nonneg hd he,pow_nonneg hd 2,pow_nonneg hd 3,pow_nonneg hd 4,
    mul_nonneg (pow_nonneg hd 2) he,mul_nonneg (pow_nonneg hd 3) he]

/-- The zero-charge complement cannot contain the Mersenne prime `p = 2^(T+1)-1` when `p` is 1 mod 3 and
6 mod 11: move `p` to the source side; the remaining leaves are Mersenne primes with exponent at least `T+3`
and at most one prime `r` with `p ∣ r+1`, for which `8p ≤ r+1`. -/
theorem zero_marked {T G Y p : ℕ} {P : Finset ℕ}
    (large : 6≤T) (evenT : Even T) (hp : p+1=2^(T+1)) (mark : p∈P)
    (m3 : p%3=1) (m11 : p%11=6)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  classical
  let Z : ℕ := 2^T
  have peq : p+1=2*Z := hp.trans (pow_succ' 2 T)
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z64 : 64≤Z := (by decide : 64≤2^6).trans (Nat.pow_le_pow_right (by decide) large)
  have z4 : 4≤Z := by omega
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏q∈P,(q+1))=2^(0+1)*Y*(∏q∈P,q) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  obtain ⟨closed,-,unique,-,-,-,-,-⟩ := facts (m:=0) pp only2 twice
  have n2 (c : ℕ) (h : c≠2) : c∉({2}:Finset ℕ) := fun m => h (mem_singleton.mp m)
  have free (q) (hq:q∈P) : ¬3∣q+1 := fun d =>
    (lt_irrefl 3) (pr 3 (closed 3 Nat.prime_three (by decide) (n2 3 (by decide)) q hq d)).2
  have pprime := (pr p mark).1
  have p2 : p≠2 := (pp p mark).2
  have twice' : (2^0+1)*(G*(p+1))*(∏q∈P.erase p,(q+1))=2^(0+1)*(Y*p)*(∏q∈P.erase p,q) := by
    have e := balance
    rw [←mul_prod_erase P (fun q=>q+1) mark,←mul_prod_erase P (fun q=>q) mark] at e
    linear_combination 2*e
  have known (c : ℕ) (pc:c.Prime) (d:c∣Y*p) : c∈({2,p}:Finset ℕ) := by
    rcases pc.dvd_mul.mp d with h|h
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (only2 c pc h)))
    · exact mem_insert_of_mem (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc pprime).mp h))
  have pp' (q) (hq:q∈P.erase p) : q.Prime ∧ q≠2 := pp q (mem_of_mem_erase hq)
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp' known (Nat.mul_pos yp pprime.pos) twice' W
    (fun q h=>⟨one_add_le_B (pp' q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have inP (q) (hq:q∈L) : q∈P := mem_of_mem_erase (sub hq)
  have neP (q) (hq:q∈L) : q≠p := ne_of_mem_erase (sub hq)
  let M := L.filter (fun q=>∃k:ℕ,q+1=2^k)
  let H := L.filter (fun q=>¬∃k:ℕ,q+1=2^k)
  have allM (q) (hq:q∈M) : ∃k:ℕ,T+3≤k ∧ k%2=1 ∧ q+1=2^k := by
    obtain ⟨ql,k,eq⟩ := mem_filter.mp hq
    have qprime := (pr q (inP q ql)).1
    have qbig := (pr q (inP q ql)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (inP q ql)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := by
      intro e
      have e2 : q+1=2^(T+1) := e ▸ eq
      exact neP q ql (by omega)
    obtain ⟨w,hw⟩ := evenT
    exact ⟨k,by omega,kodd,eq⟩
  have hH (q) (hq:q∈H) : p∣q+1 := by
    obtain ⟨ql,nm⟩ := mem_filter.mp hq
    by_contra nd
    apply nm
    apply two_pow_of_no_odd_prime
    intro c pc c2 d
    rcases mem_insert.mp (leaf q ql c pc c2 d) with e|e
    · exact c2 e
    · exact nd ((mem_singleton.mp e) ▸ d)
  have hcard : H.card≤1 := Finset.card_le_one.mpr (fun q hq r hr =>
    unique p pprime p2 (n2 p p2) q (inP q (mem_filter.mp hq).1) r (inP r (mem_filter.mp hr).1)
      (hH q hq) (hH r hr))
  have zq : (64:ℚ)≤Z := by exact_mod_cast z64
  have oddp : Odd p := pprime.odd_of_ne_two p2
  have z5 : (0:ℚ)<8*(Z:ℚ)-5 := by linarith
  have hbound (q) (hq:q∈H) : 2/((q:ℚ)-1) ≤ 1/(8*(Z:ℚ)-5) := by
    have qP := inP q (mem_filter.mp hq).1
    have qprime := (pr q qP).1
    have gap := near_mersenne (by omega : 11<p) m3 m11 qprime oddp
      (qprime.odd_of_ne_two (pp q qP).2) (hH q hq) (free q qP)
    have qlow : 16*Z ≤ q+9 := by omega
    have qlowQ : 16*(Z:ℚ) ≤ (q:ℚ)+9 := by exact_mod_cast qlow
    have q1 : (0:ℚ)<(q:ℚ)-1 := by linarith
    rw [div_le_div_iff₀ q1 z5]
    linarith
  have c0 : (0:ℚ)≤1/(8*(Z:ℚ)-5) := le_of_lt (one_div_pos.mpr z5)
  have sumH : (∑q∈H,2/((q:ℚ)-1)) ≤ 1/(8*(Z:ℚ)-5) := calc
    (∑q∈H,2/((q:ℚ)-1)) ≤ ∑q∈H,1/(8*(Z:ℚ)-5) := Finset.sum_le_sum hbound
    _ = (H.card:ℚ)*(1/(8*(Z:ℚ)-5)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 1*(1/(8*(Z:ℚ)-5)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) c0
    _ = 1/(8*(Z:ℚ)-5) := one_mul _
  have tail := mersenne_excess_sum (by omega : 2≤T+3) allM
  have zpwr : (2:ℚ)^(T+3)=8*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pp' q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have x0 : (0:ℚ)≤((G*(p+1):ℕ):ℚ)/((Y*p:ℕ):ℚ) := by positivity
  have rhs : 1≤(((G*(p+1):ℕ):ℚ)/((Y*p:ℕ):ℚ))*(∏q∈L,W q) := by
    have e : (1+1/(2:ℚ)^0)*(((G*(p+1):ℕ):ℚ)/((Y*p:ℕ):ℚ))*(∏q∈L,W q) =
        2*((((G*(p+1):ℕ):ℚ)/((Y*p:ℕ):ℚ))*(∏q∈L,W q)) := by ring
    have low2 := low.trans_eq e
    linarith only [low2]
  have gap:=gap_of_prod wt x0 rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (inP q hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have split : (∑q∈M,2/((q:ℚ)-1))+(∑q∈H,2/((q:ℚ)-1)) = ∑q∈L,2/((q:ℚ)-1) :=
    sum_filter_add_sum_filter_not _ _ _
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have pq : (p:ℚ)=2*Z-1 := by
    have h : (p:ℚ)+1=2*Z := by exact_mod_cast peq
    linarith
  have yq : (0:ℚ)<Y := by linarith
  have xval : ((G*(p+1):ℕ):ℚ)/((Y*p:ℕ):ℚ) = (2*Z*G)/(Y*(2*Z-1)) := by
    push_cast; rw [pq]; ring
  rw [xval] at gap
  have d3 : (Y:ℚ)*(2*Z-1)≠0 := (mul_pos yq (by linarith)).ne'
  have a1p : (0:ℚ)<3*(8*(Z:ℚ)-2) := by linarith
  refine marked_numeric (z:=(Z:ℚ)) (y:=(Y:ℚ)) (g:=(G:ℚ))
    (A1:=8/(3*(8*(Z:ℚ)-2))) (A2:=1/(8*(Z:ℚ)-5)) (X:=(2*Z*G)/(Y*(2*Z-1))) zq yz eqQ
    (div_mul_cancel₀ _ a1p.ne') (div_mul_cancel₀ _ z5.ne') (div_mul_cancel₀ _ d3) ?_
  linarith only [gap,tail,sumH,split]

end ZComponents

/-! Identify the dyadic normalization of both source components. -/
namespace ZComponents
open Finset

def level (h : ℕ) := (3^h).log2

theorem levels {h : ℕ} (hh:h≤9) :
    2^(level h)≤3^h ∧ 3^h<2^(level h+1) ∧ level h≤14 := by
  interval_cases h <;> decide +kernel

theorem dyadic_split {A B a : ℕ} (eq : A*B=2^(a-14)*3^9) :
    ∃ u h : ℕ,u≤a-14 ∧ h≤9 ∧ A=2^u*3^h ∧ B=2^(a-14-u)*3^(9-h) := by
  have cd : A∣2^(a-14)*3^9 := eq ▸ dvd_mul_right A B
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul cd
  obtain ⟨u,hu,fu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨h,hh,gh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dg
  rw [fu,gh] at fg
  refine ⟨u,h,hu,hh,fg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=2^u*3^h) (by positivity)
  conv_lhs => rw [←fg,eq]
  have x : 2^(a-14)=2^u*2^(a-14-u) := by rw [←pow_add]; congr 1; omega
  have y : 3^9=3^h*3^(9-h) := by rw [←pow_add]; congr 1; omega
  rw [x,y]; ring

theorem source_le {F C : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (eq : F*(∏q∈P,(q+1))=C*(∏q∈P,q)) : F≤C := by
  have inc : (∏q∈P,q)≤∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq eq) (prod_pos pr)

theorem normalized {T a G u h : ℕ} (hh:h≤9) (tbig : 100≤T) (ta:T≤a)
    (factor : (2^T+1)*G=2^a+1) (lo : 2^T+1≤2^u*3^h)
    (hi : (2^u*3^h)*G≤2^(a-14)*3^9) : u+level h=T := by
  obtain ⟨low,high,_⟩:=levels hh
  have ga : 0<G := by
    by_contra! e
    have z:G=0 := by omega
    simp [z] at factor
  have pa : (16384:ℕ)*2^(a-14)=2^a := by
    calc 16384*2^(a-14) = 2^(14+(a-14)) := by rw [pow_add]; norm_num
         _ = 2^a := by congr 1; omega
  have up : 16384*(2^u*3^h)<19683*(2^T+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=G)
    have high' := Nat.mul_le_mul_left 16384 hi
    calc 16384*(2^u*3^h)*G ≤ 2^a*19683 := by
           calc _ = 16384*((2^u*3^h)*G) := by ring
                _ ≤ 16384*(2^(a-14)*3^9) := high'
                _ = 2^a*19683 := by rw [←pa]; ring
         _ < 19683*(2^T+1)*G := by nlinarith only [factor]
  apply Nat.le_antisymm
  · by_contra! more
    have lead : 2^(T+1)≤2^(u+level h) := Nat.pow_le_pow_right (by decide) more
    have cmp := Nat.mul_le_mul_left (2^u) low
    rw [pow_add 2 u (level h)] at lead
    have zz : 1048576≤(2:ℕ)^T := (by decide : 1048576≤2^20).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ] at lead
    omega
  · by_contra! less
    have lead : 2^(u+(level h+1))≤2^T := Nat.pow_le_pow_right (by decide) (by omega)
    have cmp:=Nat.mul_lt_mul_of_pos_left high (by positivity : 0<2^u)
    rw [pow_add] at lead
    omega

theorem source_errors {T a G : ℕ} (big:100≤T) (le:T≤a)
    (factor : (2^T+1)*G=2^a+1) :
    0<G ∧ (2:ℚ)^T ≤ (1+1/(2:ℚ)^100)*((2:ℚ)^T+1) ∧
    (2:ℚ)^T+1 ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^T ∧
    (2:ℚ)^(a-T) ≤ (1+1/(2:ℚ)^100)*G ∧
    (G:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^(a-T) := by
  let Z : ℕ := 2^T
  let Y : ℕ := 2^(a-T)
  have za : Z*Y=2^a := by dsimp [Y,Z]; rw [←pow_add]; congr 1; omega
  rw [←za] at factor
  change (Z+1)*G=Z*Y+1 at factor
  have g : 0<G := by
    by_contra! bad
    have hg:G=0 := by omega
    simp [hg] at factor
  have yy : 0<Y := by dsimp [Y]; positivity
  have bound : (2:ℕ)^100≤Z := Nat.pow_le_pow_right (by decide) big
  have eq : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have bnd : (2:ℚ)^100≤Z := by exact_mod_cast bound
  have zy : (0:ℚ)<Z := by dsimp [Z]; positivity
  have gy : G≤Y := by nlinarith only [factor,yy]
  have gyQ : (G:ℚ)≤Y := by exact_mod_cast gy
  have diff : 0≤(Y:ℚ)-G := sub_nonneg.mpr gyQ
  have diffZ:=mul_nonneg (sub_nonneg.mpr bnd) diff
  change 0<G ∧ (2:ℚ)^T≤_ ∧ _ ∧ _ ∧ _
  have zq : (Z:ℚ)=(2:ℚ)^T := by dsimp [Z]; push_cast; rfl
  have yq : (Y:ℚ)=(2:ℚ)^(a-T) := by dsimp [Y]; push_cast; rfl
  rw [←zq,←yq]
  refine ⟨g,?_,?_,?_,?_⟩
  · nlinarith only [zy]
  · linarith only [bnd]
  · nlinarith only [eq,diffZ]
  · linarith only [gyQ,show (0:ℚ)≤Y by positivity]


end ZComponents

/-! The exact bound: an odd multiple of T is at most T (T + 1 composite, or T even with the two congruences). -/
namespace ZComponents
open Finset

def component_root {h u d t F : ℕ} {P : Finset ℕ}
    (ht : u+d=t) (pf : 0<F)
    (lo : (2:ℚ)^t ≤ (1+1/(2:ℚ)^100)*F) (hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^t)
    (pr : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({5,7,13,17,19,103,617,398581}:Finset ℕ))
    (eq : F*(∏q∈P,(q+1))=2^u*3^h*(∏q∈P,q)) :
    Realizes ⟨3,h,2^d,∅⟩ := by
  refine ⟨F,t,P,pf,lo,hi,(fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩),(by simp),?_⟩
  dsimp only
  rw [←ht,pow_add]
  simp only [prod_empty,mul_one]
  linear_combination 2^d*eq

/-- Trees needed: ⟨3,2,8,∅⟩. -/
theorem exact_bound (key_2_8 : Impossible ⟨3,2,8,∅⟩)
    {T n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (ex:n.factorization 3=13)
    (tbig : 100≤T)
    (alt : ¬(T+1).Prime ∨ (Even T ∧ (2^(T+1)-1)%3=1 ∧ (2^(T+1)-1)%11=6))
    (res : padicValNat 2 n%(2*T)=T) : padicValNat 2 n ≤ T := by
  classical
  let a:=padicValNat 2 n
  change a%(2*T)=T at res
  change a≤T
  by_contra! greater
  let m:=a/(2*T)
  have hm : a=T*(2*m+1) := by
    have id:=Nat.mod_add_div a (2*T)
    rw [res] at id
    change T+2*T*m=a at id
    linear_combination -id
  have posm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro m0
    simp only [m0,mul_zero,zero_add,mul_one] at hm
    exact (Nat.ne_of_gt greater) hm
  have long : 3*T≤a := by nlinarith only [hm,Nat.mul_le_mul_left T posm]
  obtain ⟨P,pr,balance⟩:=stripped perfect rep ex
  change (2^a+1)*32768*(∏p∈P,(p+1))=2^(a+1)*19683*(∏p∈P,p) at balance
  have raw : (2^a+1)*(∏p∈P,(p+1))=2^(a-14)*3^9*(∏p∈P,p) := by
    have pow : (2:ℕ)^(a+1)=32768*2^(a-14) := by
      calc 2^(a+1)=2^(15+(a-14)) := by congr 1; omega
           _=32768*2^(a-14) := by rw [pow_add]; norm_num
    rw [pow] at balance
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<32768)
    linear_combination balance
  have fdiv : 2^T+1∣2^a+1 := by
    have odd : Odd (2*m+1) := ⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow (2^T) 1
    simpa only [one_pow,←pow_mul,←hm] using d
  obtain ⟨G,fac⟩:=fdiv
  have eqFG : (2^T+1)*G*(∏p∈P,(p+1))=2^(a-14)*3^9*(∏p∈P,p) := by rw [←fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P (2^T+1) G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2^u*3^h)*G ≤ 2^(a-14)*3^9 := (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized hh tbig greater.le fac.symm fl upper
  have lvS := (levels hh).2.2
  have compnorm : a-14-u + (14-level h)=a-T := by omega
  obtain ⟨gp,fl,fu,gl,gu⟩ := source_errors tbig greater.le fac.symm
  have lf := component_root norm (show 0<2^T+1 by positivity) (by exact_mod_cast fl) (by exact_mod_cast fu)
    (fun p hp=>pr p (lp hp)) left
  have rf := component_root compnorm gp gl gu (fun p hp=>pr p (rp hp)) right
  have hzero (hz:h=0) : False := by
    subst h
    have ll : level 0=0 := by decide
    rw [ll,Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
    omega
  have hfiv (hh5:h=9) : False := by
    subst h
    have l0 : 14-level 9=0 := by decide +kernel
    rw [l0,Nat.add_zero] at compnorm
    simp only [Nat.sub_self,pow_zero,mul_one,compnorm] at right
    have twoT : T≤a-T := by omega
    have ff : (2^T+1)*G=2^T*2^(a-T)+1 := by rw [←pow_add,show T+(a-T)=a by omega]; exact fac.symm
    have prR (p) (hp:p∈R) : p.Prime ∧ 3<p := ⟨(pr p (rp hp)).1,(pr p (rp hp)).2.1⟩
    have bigY : 2^T≤2^(a-T) := Nat.pow_le_pow_right (by decide) twoT
    by_cases mk : 2^(T+1)-1∈R
    · rcases alt with composite|⟨evenT,m3,m11⟩
      · exact composite (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=T+1) (by omega) (prR _ mk).1).2
      · exact zero_marked (by omega) evenT (Nat.sub_add_cancel Nat.one_le_two_pow) mk m3 m11
          bigY ff prR ⟨_,rfl⟩ right
    · exact no_zero_complement (by omega) mk bigY ff prR ⟨_,rfl⟩ right
  interval_cases h
  · exact hzero rfl
  · exact abundant _ (by decide +kernel) rf
  · exact key_2_8 lf
  · exact abundant _ (by decide +kernel) rf
  · exact abundant _ (by decide +kernel) rf
  · exact abundant _ (by decide +kernel) rf
  · exact abundant _ (by decide +kernel) rf
  · exact key_2_8 rf
  · exact abundant _ (by decide +kernel) rf
  · exact hfiv rfl

end ZComponents

/-! Explicit finite component certificates. Each closed finite test is checked by the kernel. -/
namespace ZComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_0 : Impossible ⟨61,1,8192,{47,61}⟩ := by
  apply certify (h:=⟨63,504,7,2/190,fun f=>if f=47 then 2/503 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1 : Impossible ⟨47,1,4096,{31,47}⟩ := by
  apply certify (h:=⟨63,252,7,2/190,fun f=>if f=31 then 2/251 else if f=47 then 2/251 else 0⟩) (kids:=[⟨61,1,8192,{47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2 : Impossible ⟨61,2,512,{61}⟩ := by
  apply certify (h:=⟨63,252,7,2/140,fun f=>if f=61 then 2/251 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_3 : Impossible ⟨31,2,256,{31}⟩ := by
  apply certify (h:=⟨63,126,7,2/125,fun f=>if f=31 then 2/125 else 0⟩) (kids:=[⟨47,1,4096,{31,47}⟩,⟨61,2,512,{61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1
  · exact node_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_4 : Impossible ⟨31,1,1024,{11,31}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_5 : Impossible ⟨127,1,4096,{11,127}⟩ := by
  apply certify (h:=⟨130,520,13,2/173,fun f=>if f=11 then 2/519 else if f=127 then 2/519 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_6 : Impossible ⟨23,0,256,{11,23}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_7 : Impossible ⟨6007,0,8388608,{11,127,6007}⟩ := by
  apply certify (h:=⟨6069,388416,13,2/388415,fun f=>if f=11 then 2/388415 else if f=127 then 2/388415 else if f=6007 then 2/388415 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_8 : Impossible ⟨751,0,1048576,{11,127,751}⟩ := by
  apply certify (h:=⟨6029,48232,13,2/48231,fun f=>if f=11 then 2/48231 else if f=127 then 2/48231 else if f=751 then 2/48231 else 0⟩) (kids:=[⟨6007,0,8388608,{11,127,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_9 : Impossible ⟨1033,0,131072,{127,1033}⟩ := by
  apply certify (h:=⟨1119,8952,13,2/8951,fun f=>if f=127 then 2/8951 else if f=1033 then 2/8262 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_10 : Impossible ⟨127,0,65536,{11,47,127}⟩ := by
  apply certify (h:=⟨1038,4152,13,2/4151,fun f=>if f=11 then 2/4151 else if f=47 then 2/4151 else if f=127 then 2/4151 else 0⟩) (kids:=[⟨751,0,1048576,{11,127,751}⟩,⟨1033,0,131072,{127,1033}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_8
  · exact node_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_11 : Impossible ⟨47,0,512,{11,47}⟩ := by
  apply certify (h:=⟨128,512,13,2/511,fun f=>if f=11 then 2/511 else if f=47 then 2/511 else 0⟩) (kids:=[⟨127,0,65536,{11,47,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_12 : Impossible ⟨127,1,16384,{43,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_13 : Impossible ⟨47,0,2048,{43,47}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_14 : Impossible ⟨191,0,8192,{43,191}⟩ := by
  apply certify (h:=⟨397,3176,13,2/3175,fun f=>if f=43 then 2/3175 else if f=191 then 2/3175 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_15 : Impossible ⟨257,0,256,{257}⟩ := by
  apply certify (h:=⟨259,1036,13,2/1035,fun f=>if f=257 then 2/1035 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_16 : Impossible ⟨43,1,128,{43}⟩ := by
  apply certify (h:=⟨258,1032,13,2/382,fun f=>if f=43 then 2/1031 else 0⟩) (kids:=[⟨127,1,16384,{43,127}⟩,⟨47,0,2048,{43,47}⟩,⟨191,0,8192,{43,191}⟩,⟨257,0,256,{257}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_12
  · exact node_13
  · exact node_14
  · exact node_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_17 : Impossible ⟨11,1,32,{11}⟩ := by
  apply certify (h:=⟨128,256,13,2/190,fun f=>if f=11 then 2/255 else 0⟩) (kids:=[⟨31,1,1024,{11,31}⟩,⟨127,1,4096,{11,127}⟩,⟨23,0,256,{11,23}⟩,⟨47,0,512,{11,47}⟩,⟨43,1,128,{43}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_4
  · exact node_5
  · exact node_6
  · exact node_11
  · exact node_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_18 : Impossible ⟨127,0,4194304,{23,31,47,127}⟩ := by
  apply certify (h:=⟨140,1120,13,2/1119,fun f=>if f=23 then 2/366 else if f=31 then 2/990 else if f=47 then 2/750 else if f=127 then 2/1119 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_19 : Impossible ⟨127,0,8388608,{23,47,61,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_20 : Impossible ⟨751,0,16777216,{61,367,751}⟩ := by
  apply certify (h:=⟨763,6104,13,2/6103,fun f=>if f=61 then 2/1950 else if f=367 then 2/6103 else if f=751 then 2/6006 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_21 : Impossible ⟨8191,0,1099511627776,{367,487,751,8191}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_22 : Impossible ⟨11743,0,4294967296,{487,751,11743}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_23 : Impossible ⟨15583,0,4294967296,{367,751,15583}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_24 : Impossible ⟨6007,0,1073741824,{367,487,6007}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_25 : Impossible ⟨751,0,134217728,{367,487,751}⟩ := by
  apply certify (h:=⟨26380,211040,17,2/211039,fun f=>if f=367 then 2/211039 else if f=487 then 2/211039 else if f=751 then 2/211039 else 0⟩) (kids:=[⟨8191,0,1099511627776,{367,487,751,8191}⟩,⟨11743,0,4294967296,{487,751,11743}⟩,⟨15583,0,4294967296,{367,751,15583}⟩,⟨6007,0,1073741824,{367,487,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_21
  · exact node_22
  · exact node_23
  · exact node_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_26 : Impossible ⟨8191,0,137438953472,{47,487,733,8191}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_27 : Impossible ⟨137803,0,8796093022208,{487,131071,137803}⟩ := by
  apply certify (h:=⟨149253,1194024,19,2/1194023,fun f=>if f=487 then 2/1194023 else if f=131071 then 2/1194023 else if f=137803 then 2/1194023 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_28 : Impossible ⟨131071,0,2199023255552,{47,487,733,131071}⟩ := by
  apply certify (h:=⟨138727,1109816,19,2/1109815,fun f=>if f=47 then 2/770046 else if f=487 then 2/1109815 else if f=733 then 2/1109815 else if f=131071 then 2/1109815 else 0⟩) (kids:=[⟨137803,0,8796093022208,{487,131071,137803}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_29 : Impossible ⟨751,0,268435456,{487,733,751}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_30 : Impossible ⟨15583,0,536870912,{47,733,15583}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_31 : Impossible ⟨733,0,16777216,{47,487,733}⟩ := by
  apply certify (h:=⟨132631,530524,19,2/530523,fun f=>if f=47 then 2/275604 else if f=487 then 2/530523 else if f=733 then 2/275604 else 0⟩) (kids:=[⟨8191,0,137438953472,{47,487,733,8191}⟩,⟨131071,0,2199023255552,{47,487,733,131071}⟩,⟨751,0,268435456,{487,733,751}⟩,⟨15583,0,536870912,{47,733,15583}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_26
  · exact node_28
  · exact node_29
  · exact node_30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_32 : Impossible ⟨487,0,8388608,{47,367,487}⟩ := by
  apply certify (h:=⟨1097,8776,13,2/8775,fun f=>if f=47 then 2/8775 else if f=367 then 2/8775 else if f=487 then 2/8775 else 0⟩) (kids:=[⟨751,0,134217728,{367,487,751}⟩,⟨733,0,16777216,{47,487,733}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_25
  · exact node_31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_33 : Impossible ⟨16381,0,140737488355328,{733,751,15607,16381}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_34 : Impossible ⟨15607,0,70368744177664,{733,751,8191,15607}⟩ := by
  apply certify (h:=⟨43101,344808,17,2/344807,fun f=>if f=733 then 2/344807 else if f=751 then 2/344807 else if f=8191 then 2/262110 else if f=15607 then 2/344807 else 0⟩) (kids:=[⟨16381,0,140737488355328,{733,751,15607,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_33
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_35 : Impossible ⟨16381,0,17592186044416,{733,751,1951,16381}⟩ := by
  apply certify (h:=⟨40500,324000,17,2/323999,fun f=>if f=733 then 2/323999 else if f=751 then 2/323999 else if f=1951 then 2/249726 else if f=16381 then 2/323999 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_36 : Impossible ⟨8191,0,8796093022208,{733,751,1951,8191}⟩ := by
  apply certify (h:=⟨18267,146136,17,2/146135,fun f=>if f=733 then 2/146135 else if f=751 then 2/146135 else if f=1951 then 2/146135 else if f=8191 then 2/146135 else 0⟩) (kids:=[⟨15607,0,70368744177664,{733,751,8191,15607}⟩,⟨16381,0,17592186044416,{733,751,1951,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_34
  · exact node_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_37 : Impossible ⟨8191,0,70368744177664,{733,1951,6007,8191}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_38 : Impossible ⟨131071,0,9007199254740992,{733,6007,15607,131071}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_39 : Impossible ⟨1048573,0,72057594037927936,{733,6007,15607,1048573}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_40 : Impossible ⟨524287,0,36028797018963968,{733,6007,15607,524287}⟩ := by
  apply certify (h:=⟨2418814,9675256,31,2/9675255,fun f=>if f=733 then 2/9675255 else if f=6007 then 2/9675255 else if f=15607 then 2/9675255 else if f=524287 then 2/9675255 else 0⟩) (kids:=[⟨1048573,0,72057594037927936,{733,6007,15607,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_41 : Impossible ⟨524287,0,1152921504606846976,{733,6007,499423,524287}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_42 : Impossible ⟨499423,0,2199023255552,{733,6007,499423}⟩ := by
  apply certify (h:=⟨2045396,8181584,31,2/8181583,fun f=>if f=733 then 2/8181583 else if f=6007 then 2/8181583 else if f=499423 then 2/8181583 else 0⟩) (kids:=[⟨524287,0,1152921504606846976,{733,6007,499423,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_41
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_43 : Impossible ⟨15607,0,68719476736,{733,6007,15607}⟩ := by
  apply certify (h:=⟨554557,2218228,31,2/2218227,fun f=>if f=733 then 2/2218227 else if f=6007 then 2/2218227 else if f=15607 then 2/2218227 else 0⟩) (kids:=[⟨131071,0,9007199254740992,{733,6007,15607,131071}⟩,⟨524287,0,36028797018963968,{733,6007,15607,524287}⟩,⟨499423,0,2199023255552,{733,6007,499423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_38
  · exact node_40
  · exact node_42
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_44 : Impossible ⟨6007,0,8589934592,{733,1951,6007}⟩ := by
  apply certify (h:=⟨22799,182392,17,2/182391,fun f=>if f=733 then 2/182391 else if f=1951 then 2/182391 else if f=6007 then 2/182391 else 0⟩) (kids:=[⟨8191,0,70368744177664,{733,1951,6007,8191}⟩,⟨15607,0,68719476736,{733,6007,15607}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_37
  · exact node_43
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_45 : Impossible ⟨1951,0,1073741824,{733,751,1951}⟩ := by
  apply certify (h:=⟨8238,65904,17,2/65903,fun f=>if f=733 then 2/65903 else if f=751 then 2/65903 else if f=1951 then 2/15606 else 0⟩) (kids:=[⟨8191,0,8796093022208,{733,751,1951,8191}⟩,⟨6007,0,8589934592,{733,1951,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_36
  · exact node_44
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_46 : Impossible ⟨751,0,33554432,{61,733,751}⟩ := by
  apply certify (h:=⟨2043,130752,13,2/130751,fun f=>if f=61 then 2/31230 else if f=733 then 2/130751 else if f=751 then 2/6006 else 0⟩) (kids:=[⟨1951,0,1073741824,{733,751,1951}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_45
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_47 : Impossible ⟨733,0,2097152,{47,61,733}⟩ := by
  apply certify (h:=⟨757,6056,13,2/6055,fun f=>if f=47 then 2/6055 else if f=61 then 2/1950 else if f=733 then 2/6055 else 0⟩) (kids:=[⟨751,0,33554432,{61,733,751}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_46
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_48 : Impossible ⟨367,0,1048576,{47,61,367}⟩ := by
  apply certify (h:=⟨758,3032,13,2/3031,fun f=>if f=47 then 2/3031 else if f=61 then 2/1950 else if f=367 then 2/3031 else 0⟩) (kids:=[⟨751,0,16777216,{61,367,751}⟩,⟨487,0,8388608,{47,367,487}⟩,⟨733,0,2097152,{47,61,733}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_20
  · exact node_32
  · exact node_47
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_49 : Impossible ⟨751,0,8388608,{23,487,751}⟩ := by
  apply certify (h:=⟨763,6104,13,2/6103,fun f=>if f=23 then 2/1470 else if f=487 then 2/6103 else if f=751 then 2/6006 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_50 : Impossible ⟨487,0,524288,{23,47,487}⟩ := by
  apply certify (h:=⟨753,3012,13,2/3011,fun f=>if f=23 then 2/1470 else if f=47 then 2/3011 else if f=487 then 2/3011 else 0⟩) (kids:=[⟨751,0,8388608,{23,487,751}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_49
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_51 : Impossible ⟨61,0,65536,{23,47,61}⟩ := by
  apply certify (h:=⟨488,1952,13,2/1951,fun f=>if f=23 then 2/1470 else if f=47 then 2/750 else if f=61 then 2/1950 else 0⟩) (kids:=[⟨127,0,8388608,{23,47,61,127}⟩,⟨367,0,1048576,{47,61,367}⟩,⟨487,0,524288,{23,47,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_19
  · exact node_48
  · exact node_50
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_52 : Impossible ⟨47,0,32768,{23,31,47}⟩ := by
  apply certify (h:=⟨129,516,13,2/515,fun f=>if f=23 then 2/366 else if f=31 then 2/515 else if f=47 then 2/515 else 0⟩) (kids:=[⟨127,0,4194304,{23,31,47,127}⟩,⟨61,0,65536,{23,47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_18
  · exact node_51
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_53 : Impossible ⟨191,0,33554432,{23,61,127,191}⟩ := by
  apply certify (h:=⟨195,1560,13,2/1559,fun f=>if f=23 then 2/366 else if f=61 then 2/486 else if f=127 then 2/1559 else if f=191 then 2/1559 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_54 : Impossible ⟨137,0,1048576,{61,127,137}⟩ := by
  apply certify (h:=⟨140,560,13,2/559,fun f=>if f=61 then 2/486 else if f=127 then 2/559 else if f=137 then 2/546 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_55 : Impossible ⟨127,1,524288,{23,61,127}⟩ := by
  apply certify (h:=⟨193,772,13,2/382,fun f=>if f=23 then 2/366 else if f=61 then 2/486 else if f=127 then 2/771 else 0⟩) (kids:=[⟨191,0,33554432,{23,61,127,191}⟩,⟨137,0,1048576,{61,127,137}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_53
  · exact node_54
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_56 : Impossible ⟨61,1,4096,{23,61}⟩ := by
  apply certify (h:=⟨128,256,13,2/190,fun f=>if f=23 then 2/255 else if f=61 then 2/255 else 0⟩) (kids:=[⟨127,1,524288,{23,61,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_55
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_57 : Impossible ⟨31,1,2048,{23,31}⟩ := by
  apply certify (h:=⟨63,504,7,2/190,fun f=>if f=23 then 2/366 else if f=31 then 2/503 else 0⟩) (kids:=[⟨47,0,32768,{23,31,47}⟩,⟨61,1,4096,{23,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_52
  · exact node_56
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_58 : Impossible ⟨23,1,64,{23}⟩ := by
  apply certify (h:=⟨32,512,7,2/46,fun f=>if f=23 then 2/366 else 0⟩) (kids:=[⟨31,1,2048,{23,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_57
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_59 : Impossible ⟨3,2,8,∅⟩ := by
  apply certify (h:=⟨32,64,7,2/46,fun f=>0⟩) (kids:=[⟨31,2,256,{31}⟩,⟨11,1,32,{11}⟩,⟨23,1,64,{23}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_3
  · exact node_17
  · exact node_58
theorem key_2_8_proof : Impossible ⟨3,2,8,∅⟩ := node_59
end ZComponents

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n t u perfect rep ex ht ou form
  have tpos : 0<(2:ℕ)^t := by positivity
  have big : 100≤(2:ℕ)^t :=
    (by decide : 100≤(2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have alt : ¬((2:ℕ)^t+1).Prime ∨
      (Even ((2:ℕ)^t) ∧ (2^((2:ℕ)^t+1)-1)%3=1 ∧ (2^((2:ℕ)^t+1)-1)%11=6) := by
    by_cases four : 4∣t
    · have m : (2^((2:ℕ)^t+1)-1)%3=1 ∧ (2^((2:ℕ)^t+1)-1)%11=6 :=
        ZComponents.moduli (by omega) four
      exact Or.inr ⟨even_iff_two_dvd.mpr (by simpa using (pow_dvd_pow (2:ℕ) (by omega : 1≤t))),m.1,m.2⟩
    · refine Or.inl (fun prime => ?_)
      rcases Nat.even_or_odd t with ev|od
      · obtain ⟨w,hw⟩ := ev
        have d5 : 5∣(2:ℕ)^t+1 :=
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one (by omega)
        have same := (Nat.prime_dvd_prime_iff_eq (by norm_num) prime).mp d5
        omega
      · obtain ⟨w,hw⟩ := od
        have d3 : 3∣(2:ℕ)^t+1 :=
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one (by omega)
        have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d3
        omega
  obtain ⟨j,hj⟩ := ou
  have res : padicValNat 2 n%(2*2^t)=2^t := by
    rw [form,hj,show (2:ℕ)^t*(2*j+1)=2^t+(2*2^t)*j by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have le := ZComponents.exact_bound ZComponents.key_2_8_proof perfect rep ex (T:=2^t) big alt res
  rw [form] at le
  by_contra ne
  have two : 2≤u := by omega
  have grow := Nat.mul_le_mul_left ((2:ℕ)^t) two
  omega
