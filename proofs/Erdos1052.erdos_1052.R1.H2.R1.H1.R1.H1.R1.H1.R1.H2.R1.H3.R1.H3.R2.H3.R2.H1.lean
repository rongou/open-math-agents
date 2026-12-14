import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H3_R2
import Mathlib.NumberTheory.Fermat

/-!
Component normalization for `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R2.H3.R2.H1`.

Using `SevenComponents.high_power` and `SevenComponents.stripped` (from the accepted proof of
`R2.H2`), any unitary perfect number with sole repeated odd prime `3` of exponent `7` and
`2 ^ 40 ∣ padicValNat 2 n`, `2 ^ 127 < padicValNat 2 n` has `padicValNat 2 n = 2 ^ t` with
`128 ≤ t`. Since `F_t = 2 ^ (2 ^ t) + 1 ≡ 2 (mod 3)`, `F_t` has a prime factor `q ≡ 2 (mod 3)`
satisfying `2 ^ (t + 2) ∣ q - 1` (hence `q ≥ 2 ^ 130 + 1`). Erasing `q` from the stripped
prime set yields `P` satisfying all seven conditions of `H1`.
-/

namespace SevenFrontier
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

end SevenFrontier

namespace SevenFrontier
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

end SevenFrontier

namespace SevenFrontier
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

end SevenFrontier

namespace SevenFrontier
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

end SevenFrontier

namespace SevenFrontier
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

end SevenFrontier

namespace SevenSearch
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

end SevenSearch

namespace SevenFrontier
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

end SevenFrontier

/- The initial balance uses only the exponent of 3 and squarefreeness away from 2 and 3. -/
namespace SevenComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 2000000 in
theorem stripped {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7) :
    let a:=padicValNat 2 n
    ∃P : Finset ℕ,(∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) ∧
      (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) := by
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
  rw [seven] at E
  change (2^a+1)*(1+3^7)*(∏p∈Q,(p+1))=2^(a+1)*3^7*∏p∈Q,p at E
  have F := facts hp (prime_dvd_three_pow (e:=7)) E
  have down {p q : ℕ} (pP:p∈Q) (pq:q.Prime) (n2:q≠2) (n3:q≠3) (d:q∣p+1) : q∈Q :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p547 : 547∈Q := F.2.2.2.2.2.2.1 547 (by norm_num) (by decide) (by decide) (by decide)
  have p137 := down (q:=137) p547 (by norm_num) (by decide) (by decide) (by decide)
  have p23 := down (q:=23) p137 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {23,137,547}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I,insert_subset_iff,p547,p137,p23]
  have balance : (2^a+1)*256*(∏q∈P,(q+1)) = 2^(a+1)*243*∏q∈P,q := by
    rw [←prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at E
    change (2^a+1)*(1+3^7)*((∏q∈P,(q+1))*(∏q∈I,(q+1))) =
      2^(a+1)*3^7*((∏q∈P,q)*(∏q∈I,q)) at E
    have va : (∏q∈I,(q+1))=1814976 := by decide +kernel
    have vb : (∏q∈I,q)=1723597 := by decide +kernel
    rw [va,vb] at E
    apply Nat.eq_of_mul_eq_mul_left (n:=15512373) (by decide)
    linear_combination E
  refine ⟨P,?_,balance⟩
  intro p h
  obtain ⟨hQ,hI⟩ := mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p≠3 := by simpa using (mem_filter.mp hQ).2
  exact ⟨pr.1,by omega,hI⟩

end SevenComponents

/- Partition the prime successors according to two factors of the external source. -/
namespace SevenComponents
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

end SevenComponents

/- Charge and successor bounds for a component of an arbitrary external source. -/
namespace SevenComponents
open Finset SevenFrontier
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

end SevenComponents

/- A finite certificate for components with a prescribed supply of threes. -/
namespace SevenComponents
open Finset SevenFrontier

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
  pr : ∀q∈P,q.Prime ∧ 3<q ∧ t.b<q ∧ q∉({23,137,547}:Finset ℕ)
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
  (∀k : Fin h.e,let q:=2^k.val-1; q<h.z ∨ q∈({23,137,547}:Finset ℕ) ∨ SevenSearch.possiblePrime q=false) ∧
  8/(3*((2:ℚ)^h.e-2))+((t.c:ℚ)*h.rate+∑f∈t.X,h.cost f)<
   1-(t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)-2/(2:ℚ)^100

def Table (t : Key) (h : Data) : Prop :=
  ∀k : Fin ((h.H+1).log2+1), ∀j : Fin (t.c+1), ∀U∈t.X.powerset,
    let q:=shape k j U
    1≤k.val → h.z≤q → q≤h.H → j.val≠0 ∨ U.Nonempty →
    (2/((q:ℚ)-1) ≤ (j.val:ℚ)*h.rate+∑f∈U,h.cost f) ∨ SevenSearch.possiblePrime q=false

def Edges (t : Key) (z : ℕ) (kids : List Key) : Prop :=
  ∀k : Fin ((z+1).log2+1),∀j : Fin (t.c+1),∀U∈t.X.powerset,
    let y:=shape k j U
    1≤k.val → t.b<y → y<z → y∉({23,137,547}:Finset ℕ) →
    kids.any (sameKey (child t k j U))=true ∨ SevenSearch.possiblePrime y=false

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
      · exact False.elim (Bool.noConfusion (bad.symm.trans (SevenSearch.prime_passes prime)))
  have expFloor (q) (hq:q∈r.P) (k:ℕ) (eq:q+1=2^k) : h.e≤k := by
    by_contra! less
    have test := mt ⟨k,less⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    rcases test with a|a|a
    · exact (Nat.not_lt_of_ge (allBig q hq)) a
    · exact (r.pr q hq).2.2.2 a
    · exact Bool.noConfusion (a.symm.trans (SevenSearch.prime_passes (pr q hq).1))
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
  push Not at big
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
  · exact Bool.noConfusion (bad.symm.trans (SevenSearch.prime_passes (y ▸ (pr p pm).1)))

end SevenComponents

/- A complementary component with zero ternary charge. -/
namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_zero_complement {T G Y : ℕ} {P : Finset ℕ}
    (large : 6≤T) (composite : ¬(T+1).Prime)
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
    have ne : k≠T+1 := fun e=>composite (e ▸ pk)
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

end SevenComponents

/- Identify the dyadic normalization of both source components. -/
namespace SevenComponents
open Finset

def level (h : ℕ) := (3^h).log2

theorem levels {h : ℕ} (hh:h≤5) :
    2^(level h)≤3^h ∧ 3^h<2^(level h+1) ∧ level h + level (5-h)=7 := by
  interval_cases h <;> decide +kernel

theorem dyadic_split {C D a : ℕ} (eq : C*D=2^(a-7)*3^5) :
    ∃ u h : ℕ,u≤a-7 ∧ h≤5 ∧ C=2^u*3^h ∧ D=2^(a-7-u)*3^(5-h) := by
  have cd : C∣2^(a-7)*3^5 := eq ▸ dvd_mul_right C D
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul cd
  obtain ⟨u,hu,fu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨h,hh,gh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dg
  rw [fu,gh] at fg
  refine ⟨u,h,hu,hh,fg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=2^u*3^h) (by positivity)
  conv_lhs => rw [←fg,eq]
  have x : 2^(a-7)=2^u*2^(a-7-u) := by rw [←pow_add]; congr 1; omega
  have y : 3^5=3^h*3^(5-h) := by rw [←pow_add]; congr 1; omega
  rw [x,y]; ring

theorem source_le {F C : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (eq : F*(∏q∈P,(q+1))=C*(∏q∈P,q)) : F≤C := by
  have inc : (∏q∈P,q)≤∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq eq) (prod_pos pr)

theorem normalized {T a G u h : ℕ} (hh:h≤5) (tbig : 100≤T) (ta:T≤a)
    (factor : (2^T+1)*G=2^a+1) (lo : 2^T+1≤2^u*3^h)
    (hi : (2^u*3^h)*G≤2^(a-7)*3^5) : u+level h=T := by
  obtain ⟨low,high,_⟩:=levels hh
  have ga : 0<G := by
    by_contra! e
    have z:G=0 := by omega
    simp [z] at factor
  have pa : (128:ℕ)*2^(a-7)=2^a := by
    calc 128*2^(a-7) = 2^(7+(a-7)) := by rw [pow_add]; norm_num
         _ = 2^a := by congr 1; omega
  have up : 128*(2^u*3^h)<243*(2^T+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=G)
    have high' := Nat.mul_le_mul_left 128 hi
    calc 128*(2^u*3^h)*G ≤ 2^a*243 := by
           calc _ = 128*((2^u*3^h)*G) := by ring
                _ ≤ 128*(2^(a-7)*3^5) := high'
                _ = 2^a*243 := by rw [←pa]; ring
         _ < 243*(2^T+1)*G := by nlinarith only [factor]
  apply Nat.le_antisymm
  · by_contra! more
    have lead : 2^(T+1)≤2^(u+level h) := Nat.pow_le_pow_right (by decide) more
    have cmp := Nat.mul_le_mul_left (2^u) low
    rw [pow_add 2 u (level h)] at lead
    have zz : 32≤(2:ℕ)^T := (by decide : 32≤2^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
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

end SevenComponents

/- Bounds for the two exact dyadic valuations of the even exponent. -/
namespace SevenComponents
open Finset

def component_root {h u t F : ℕ} {P : Finset ℕ}
    (ht : u+level h=t) (pf : 0<F)
    (lo : (2:ℚ)^t ≤ (1+1/(2:ℚ)^100)*F) (hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^t)
    (pr : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
    (eq : F*(∏q∈P,(q+1))=2^u*3^h*(∏q∈P,q)) :
    Realizes ⟨3,h,2^(level h),∅⟩ := by
  refine ⟨F,t,P,pf,lo,hi,(fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩),(by simp),?_⟩
  dsimp only
  rw [←ht,pow_add]
  simp only [prod_empty,mul_one]
  linear_combination 2^(level h)*eq

theorem exact_bound (one : Impossible ⟨3,1,2,∅⟩) (two : Impossible ⟨3,2,8,∅⟩)
    {T n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (tbig : 100≤T) (composite : ¬(T+1).Prime)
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
  obtain ⟨P,pr,balance⟩:=stripped perfect rep seven
  change (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) at balance
  have raw : (2^a+1)*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by
    have pow : (2:ℕ)^(a+1)=256*2^(a-7) := by
      calc 2^(a+1)=2^(8+(a-7)) := by congr 1; omega
           _=256*2^(a-7) := by rw [pow_add]; norm_num
    rw [pow] at balance
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<256)
    linear_combination balance
  have fdiv : 2^T+1∣2^a+1 := by
    have odd : Odd (2*m+1) := ⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow (2^T) 1
    simpa only [one_pow,←pow_mul,←hm] using d
  obtain ⟨G,fac⟩:=fdiv
  have eqFG : (2^T+1)*G*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by rw [←fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P (2^T+1) G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2^u*3^h)*G ≤ 2^(a-7)*3^5 := (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized hh tbig greater.le fac.symm fl upper
  have compnorm : a-7-u + level (5-h)=a-T := by have := (levels hh).2.2; omega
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
  have hfiv (hh5:h=5) : False := by
    subst h
    have l0 : level (5-5)=0 := by decide
    rw [l0,Nat.add_zero] at compnorm
    simp only [Nat.sub_self,pow_zero,mul_one,compnorm] at right
    have twoT : T≤a-T := by omega
    have ff : (2^T+1)*G=2^T*2^(a-T)+1 := by rw [←pow_add,show T+(a-T)=a by omega]; exact fac.symm
    exact no_zero_complement (by omega) composite (Nat.pow_le_pow_right (by decide) twoT) ff
        (fun p hp=>⟨(pr p (rp hp)).1,(pr p (rp hp)).2.1⟩) ⟨_,rfl⟩ right
  interval_cases h
  · exact hzero rfl
  · exact one lf
  · exact two lf
  · exact two rf
  · exact one rf
  · exact hfiv rfl

end SevenComponents

/- Explicit finite component certificates. Each closed finite test is checked by the kernel. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_0 : Impossible ⟨19,0,256,{13,19}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_1 : Impossible ⟨31,0,2048,{5,13,31}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_2 : Impossible ⟨103,0,8192,{79,103}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_3 : Impossible ⟨127,0,131072,{13,79,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_4 : Impossible ⟨157,0,2048,{13,157}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_5 : Impossible ⟨1663,0,1048576,{631,1663}⟩ := by
  apply certify (h:=⟨8191,81032,13,2/81031,fun f=>if f=631 then 2/81031 else if f=1663 then 2/81031 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_6 : Impossible ⟨631,0,8192,{13,631}⟩ := by
  apply certify (h:=⟨8191,44744,13,2/44743,fun f=>if f=13 then 2/44743 else if f=631 then 2/44743 else 0⟩) (kids:=[⟨1663,0,1048576,{631,1663}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_7 : Impossible ⟨1663,0,131072,{79,1663}⟩ := by
  apply certify (h:=⟨8191,25845,13,2/25844,fun f=>if f=79 then 2/10110 else if f=1663 then 2/25844 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_8 : Impossible ⟨79,0,1024,{13,79}⟩ := by
  apply certify (h:=⟨2053,20541,13,2/20540,fun f=>if f=13 then 2/2052 else if f=79 then 2/2052 else 0⟩) (kids:=[⟨103,0,8192,{79,103}⟩,⟨127,0,131072,{13,79,127}⟩,⟨157,0,2048,{13,157}⟩,⟨631,0,8192,{13,631}⟩,⟨1663,0,131072,{79,1663}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_1_2
  · exact node_1_3
  · exact node_1_4
  · exact node_1_6
  · exact node_1_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_9 : Impossible ⟨127,0,65536,{5,103,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_10 : Impossible ⟨103,0,512,{5,103}⟩ := by
  apply certify (h:=⟨823,10301,11,2/10300,fun f=>if f=5 then 2/1278 else if f=103 then 2/822 else 0⟩) (kids:=[⟨127,0,65536,{5,103,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_11 : Impossible ⟨127,0,8192,{5,13,127}⟩ := by
  apply certify (h:=⟨1039,9173,11,2/9172,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else if f=127 then 2/2538 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_12 : Impossible ⟨13,0,64,{5,13}⟩ := by
  apply certify (h:=⟨1039,3901,11,2/3900,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else 0⟩) (kids:=[⟨19,0,256,{13,19}⟩,⟨31,0,2048,{5,13,31}⟩,⟨79,0,1024,{13,79}⟩,⟨103,0,512,{5,103}⟩,⟨127,0,8192,{5,13,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_1_0
  · exact node_1_1
  · exact node_1_8
  · exact node_1_10
  · exact node_1_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_13 : Impossible ⟨37,0,8192,{7,31,37}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_14 : Impossible ⟨61,0,8192,{7,19,61}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_15 : Impossible ⟨127,0,524288,{7,19,31,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_16 : Impossible ⟨151,0,32768,{7,31,151}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_17 : Impossible ⟨991,0,134217728,{223,607,991}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_18 : Impossible ⟨1213,0,8388608,{31,223,1213}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_19 : Impossible ⟨1783,0,33554432,{31,607,1783}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_20 : Impossible ⟨8191,0,8796093022208,{223,607,7933,8191}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_21 : Impossible ⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_22 : Impossible ⟨155383,0,2199023255552,{223,63463,155383}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_23 : Impossible ⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩ := by
  apply certify (h:=⟨8662657,50097718,25,2/50097717,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/50097717 else if f=1048573 then 2/50097717 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_24 : Impossible ⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩ := by
  apply certify (h:=⟨8662657,31365738,25,2/31365737,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/31365737 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_25 : Impossible ⟨63463,0,274877906944,{223,19423,63463}⟩ := by
  apply certify (h:=⟨8662657,15702470,25,2/15702469,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/15702469 else 0⟩) (kids:=[⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩,⟨155383,0,2199023255552,{223,63463,155383}⟩,⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_21
  · exact node_1_22
  · exact node_1_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_26 : Impossible ⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩ := by
  apply certify (h:=⟨4194271,39061783,23,2/39061782,fun f=>if f=223 then 2/39061782 else if f=131071 then 2/4194270 else if f=155383 then 2/39061782 else if f=1015423 then 2/8123382 else if f=1048573 then 2/39061782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_27 : Impossible ⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩ := by
  apply certify (h:=⟨4194271,27626716,23,2/27626715,fun f=>if f=223 then 2/27626715 else if f=131071 then 2/4194270 else if f=155383 then 2/27626715 else if f=524287 then 2/16777182 else if f=1015423 then 2/8123382 else 0⟩) (kids:=[⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_26
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_28 : Impossible ⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩ := by
  apply certify (h:=⟨1048573,21213791,21,2/21213790,fun f=>if f=223 then 2/21213790 else if f=7933 then 2/21213790 else if f=131071 then 2/4194270 else if f=155383 then 2/21213790 else if f=524287 then 2/1048572 else 0⟩) (kids:=[⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_29 : Impossible ⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩ := by
  apply certify (h:=⟨1015423,13008419,21,2/13008418,fun f=>if f=223 then 2/13008418 else if f=7933 then 2/1015422 else if f=131071 then 2/4194270 else if f=155383 then 2/13008418 else 0⟩) (kids:=[⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_30 : Impossible ⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩ := by
  apply certify (h:=⟨524287,6356525,19,2/6356524,fun f=>if f=223 then 2/6356524 else if f=7933 then 2/1015422 else if f=19423 then 2/6356524 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_29
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_31 : Impossible ⟨155383,0,274877906944,{223,7933,155383}⟩ := by
  apply certify (h:=⟨524287,5080117,19,2/5080116,fun f=>if f=223 then 2/5080116 else if f=7933 then 2/1015422 else if f=155383 then 2/5080116 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_32 : Impossible ⟨19423,0,34359738368,{223,7933,19423}⟩ := by
  apply certify (h:=⟨524287,3462811,19,2/3462810,fun f=>if f=223 then 2/3462810 else if f=7933 then 2/1015422 else if f=19423 then 2/3462810 else 0⟩) (kids:=[⟨63463,0,274877906944,{223,19423,63463}⟩,⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩,⟨155383,0,274877906944,{223,7933,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_25
  · exact node_1_30
  · exact node_1_31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_33 : Impossible ⟨7933,0,1073741824,{223,607,7933}⟩ := by
  apply certify (h:=⟨63463,976339,17,2/976338,fun f=>if f=223 then 2/976338 else if f=607 then 2/976338 else if f=7933 then 2/63462 else 0⟩) (kids:=[⟨8191,0,8796093022208,{223,607,7933,8191}⟩,⟨19423,0,34359738368,{223,7933,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_20
  · exact node_1_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_34 : Impossible ⟨19423,0,281474976710656,{223,3967,16381,19423}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_35 : Impossible ⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_36 : Impossible ⟨126943,0,281474976710656,{223,607,16381,126943}⟩ := by
  apply certify (h:=⟨524287,11857091,19,2/11857090,fun f=>if f=223 then 2/11857090 else if f=607 then 2/11857090 else if f=16381 then 2/11857090 else if f=126943 then 2/11857090 else 0⟩) (kids:=[⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_37 : Impossible ⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩ := by
  apply certify (h:=⟨4194271,25217836,23,2/25217835,fun f=>if f=607 then 2/19886532 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/25217835 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_38 : Impossible ⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩ := by
  apply certify (h:=⟨2031103,24189052,21,2/24189051,fun f=>if f=223 then 2/7077126 else if f=607 then 2/17326206 else if f=3967 then 2/2031102 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/24189051 else 0⟩) (kids:=[⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_39 : Impossible ⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩ := by
  apply certify (h:=⟨1769281,19654962,21,2/19654961,fun f=>if f=223 then 2/1769280 else if f=607 then 2/17326206 else if f=3967 then 2/1769280 else if f=16381 then 2/19654961 else if f=131071 then 2/4194270 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_40 : Impossible ⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩ := by
  apply certify (h:=⟨1769281,12866126,21,2/12866125,fun f=>if f=223 then 2/1769280 else if f=607 then 2/12866125 else if f=3967 then 2/1769280 else if f=16381 then 2/12866125 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_41 : Impossible ⟨16381,0,8796093022208,{223,607,3967,16381}⟩ := by
  apply certify (h:=⟨524287,5470290,19,2/5470289,fun f=>if f=223 then 2/1769280 else if f=607 then 2/5470289 else if f=3967 then 2/1769280 else if f=16381 then 2/5470289 else 0⟩) (kids:=[⟨19423,0,281474976710656,{223,3967,16381,19423}⟩,⟨126943,0,281474976710656,{223,607,16381,126943}⟩,⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_34
  · exact node_1_36
  · exact node_1_40
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_42 : Impossible ⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_43 : Impossible ⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_44 : Impossible ⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_45 : Impossible ⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_46 : Impossible ⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_47 : Impossible ⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_48 : Impossible ⟨2147483647,0,713623846352979940529142984724747568191373312,{155383,524287,16248703,233803903,1073733343,2147483647}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_49 : Impossible ⟨5091590143,0,10889035741470030830827987437816582766592,{524287,16248703,233803903,1073733343,5091590143}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_50 : Impossible ⟨1073733343,0,332306998946228968225951765070086144,{155383,524287,16248703,233803903,1073733343}⟩ := by
  apply certify (h:=⟨478830393343,1964303603412,39,2/1964303603411,fun f=>if f=155383 then 2/1964303603411 else if f=524287 then 2/1964303603411 else if f=16248703 then 2/1964303603411 else if f=233803903 then 2/478830393342 else if f=1073733343 then 2/1964303603411 else 0⟩) (kids:=[⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩,⟨2147483647,0,713623846352979940529142984724747568191373312,{155383,524287,16248703,233803903,1073733343,2147483647}⟩,⟨5091590143,0,10889035741470030830827987437816582766592,{524287,16248703,233803903,1073733343,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_47
  · exact node_1_48
  · exact node_1_49
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_51 : Impossible ⟨5091590143,0,93536104789177786765035829293842113257979682750464,{524287,33554167,233803903,2079833983,2147483647,5091590143}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_52 : Impossible ⟨2147483647,0,2854495385411919762116571938898990272765493248,{155383,524287,33554167,233803903,2079833983,2147483647}⟩ := by
  apply certify (h:=⟨478830393343,3259579826996,39,2/3259579826995,fun f=>if f=155383 then 2/3259579826995 else if f=524287 then 2/3259579826995 else if f=33554167 then 2/3259579826995 else if f=233803903 then 2/478830393342 else if f=2079833983 then 2/3259579826995 else if f=2147483647 then 2/3259579826995 else 0⟩) (kids:=[⟨5091590143,0,93536104789177786765035829293842113257979682750464,{524287,33554167,233803903,2079833983,2147483647,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_51
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_53 : Impossible ⟨5091590143,0,43556142965880123323311949751266331066368,{524287,33554167,233803903,2079833983,5091590143}⟩ := by
  apply certify (h:=⟨300062221880,300062221879,39,2/300062221878,fun f=>if f=524287 then 2/300062221878 else if f=33554167 then 2/300062221878 else if f=233803903 then 2/300062221878 else if f=2079833983 then 2/300062221878 else if f=5091590143 then 2/300062221878 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_54 : Impossible ⟨2079833983,0,1329227995784915872903807060280344576,{155383,524287,33554167,233803903,2079833983}⟩ := by
  apply certify (h:=⟨181327283794,181327283793,39,2/181327283792,fun f=>if f=155383 then 2/181327283792 else if f=524287 then 2/181327283792 else if f=33554167 then 2/181327283792 else if f=233803903 then 2/181327283792 else if f=2079833983 then 2/181327283792 else 0⟩) (kids:=[⟨2147483647,0,2854495385411919762116571938898990272765493248,{155383,524287,33554167,233803903,2079833983,2147483647}⟩,⟨5091590143,0,43556142965880123323311949751266331066368,{524287,33554167,233803903,2079833983,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_52
  · exact node_1_53
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_55 : Impossible ⟨5091590143,0,730750818665451459101842416358141509827966271488,{524287,16248703,33554167,233803903,2147483647,5091590143}⟩ := by
  apply certify (h:=⟨317375572812,317375572811,39,2/317375572810,fun f=>if f=524287 then 2/317375572810 else if f=16248703 then 2/317375572810 else if f=33554167 then 2/317375572810 else if f=233803903 then 2/317375572810 else if f=2147483647 then 2/317375572810 else if f=5091590143 then 2/317375572810 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_56 : Impossible ⟨2147483647,0,22300745198530623141535718272648361505980416,{155383,524287,16248703,33554167,233803903,2147483647}⟩ := by
  apply certify (h:=⟨195508616781,195508616780,39,2/195508616779,fun f=>if f=155383 then 2/195508616779 else if f=524287 then 2/195508616779 else if f=16248703 then 2/195508616779 else if f=33554167 then 2/195508616779 else if f=233803903 then 2/195508616779 else if f=2147483647 then 2/195508616779 else 0⟩) (kids:=[⟨5091590143,0,730750818665451459101842416358141509827966271488,{524287,16248703,33554167,233803903,2147483647,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_55
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_57 : Impossible ⟨233803903,0,10384593717069655257060992658440192,{155383,524287,16248703,33554167,233803903}⟩ := by
  apply certify (h:=⟨5091590143,92104807201,33,2/92104807200,fun f=>if f=155383 then 2/5091590142 else if f=524287 then 2/92104807200 else if f=16248703 then 2/92104807200 else if f=33554167 then 2/92104807200 else if f=233803903 then 2/92104807200 else 0⟩) (kids:=[⟨1073733343,0,332306998946228968225951765070086144,{155383,524287,16248703,233803903,1073733343}⟩,⟨2079833983,0,1329227995784915872903807060280344576,{155383,524287,33554167,233803903,2079833983}⟩,⟨2147483647,0,22300745198530623141535718272648361505980416,{155383,524287,16248703,33554167,233803903,2147483647}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_50
  · exact node_1_54
  · exact node_1_56
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_58 : Impossible ⟨1108813087,0,83076749736557242056487941267521536,{8191,524287,16248703,1073733343,1108813087}⟩ := by
  apply certify (h:=⟨2079833983,26307781310,31,2/26307781309,fun f=>if f=8191 then 2/26307781309 else if f=524287 then 2/26307781309 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/26307781309 else if f=1108813087 then 2/26307781309 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_59 : Impossible ⟨1073733343,0,2596148429267413814265248164610048,{223,8191,155383,524287,16248703,1073733343}⟩ := by
  apply certify (h:=⟨2079833983,23132585535,31,2/23132585534,fun f=>if f=223 then 2/23132585534 else if f=8191 then 2/23132585534 else if f=155383 then 2/5091590142 else if f=524287 then 2/23132585534 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/23132585534 else 0⟩) (kids:=[⟨1108813087,0,83076749736557242056487941267521536,{8191,524287,16248703,1073733343,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_58
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_60 : Impossible ⟨1108813087,0,2596148429267413814265248164610048,{8191,524287,16248703,33554167,1108813087}⟩ := by
  apply certify (h:=⟨2079833983,20678384339,31,2/20678384338,fun f=>if f=8191 then 2/20678384338 else if f=524287 then 2/20678384338 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/20678384338 else if f=1108813087 then 2/20678384338 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_61 : Impossible ⟨33554167,0,81129638414606681695789005144064,{223,8191,155383,524287,16248703,33554167}⟩ := by
  apply certify (h:=⟨2079833983,19032261872,31,2/19032261871,fun f=>if f=223 then 2/19032261871 else if f=8191 then 2/19032261871 else if f=155383 then 2/5091590142 else if f=524287 then 2/19032261871 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/19032261871 else 0⟩) (kids:=[⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩,⟨233803903,0,10384593717069655257060992658440192,{155383,524287,16248703,33554167,233803903}⟩,⟨1073733343,0,2596148429267413814265248164610048,{223,8191,155383,524287,16248703,1073733343}⟩,⟨1108813087,0,2596148429267413814265248164610048,{8191,524287,16248703,33554167,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_1_46
  · exact node_1_57
  · exact node_1_59
  · exact node_1_60
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_62 : Impossible ⟨116916223,0,5316911983139663491615228241121378304,{8191,155383,524287,4194271,16248703,116916223}⟩ := by
  apply certify (h:=⟨2079833983,3773063754,31,2/3773063753,fun f=>if f=8191 then 2/3773063753 else if f=155383 then 2/3773063753 else if f=524287 then 2/3773063753 else if f=4194271 then 2/3773063753 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/3773063753 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_63 : Impossible ⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩ := by
  apply certify (h:=⟨233803903,2852514209,29,2/2852514208,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=155383 then 2/1108813086 else if f=524287 then 2/2852514208 else if f=4194271 then 2/2852514208 else if f=16248703 then 2/2079833982 else 0⟩) (kids:=[⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩,⟨33554167,0,81129638414606681695789005144064,{223,8191,155383,524287,16248703,33554167}⟩,⟨116916223,0,5316911983139663491615228241121378304,{8191,155383,524287,4194271,16248703,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_45
  · exact node_1_61
  · exact node_1_62
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_64 : Impossible ⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_65 : Impossible ⟨259979263,0,5316911983139663491615228241121378304,{155383,16777183,33554167,233803903,259979263}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_66 : Impossible ⟨2147483647,0,178405961588244985132285746181186892047843328,{126943,155383,16777183,233803903,1073733343,2147483647}⟩ := by
  apply certify (h:=⟨4159668223,65842841479,33,2/65842841478,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/65842841478 else if f=233803903 then 2/65842841478 else if f=1073733343 then 2/65842841478 else if f=2147483647 then 2/65842841478 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_67 : Impossible ⟨1073733343,0,83076749736557242056487941267521536,{126943,155383,16777183,233803903,1073733343}⟩ := by
  apply certify (h:=⟨4159668223,45353090215,33,2/45353090214,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/45353090214 else if f=233803903 then 2/45353090214 else if f=1073733343 then 2/45353090214 else 0⟩) (kids:=[⟨2147483647,0,178405961588244985132285746181186892047843328,{126943,155383,16777183,233803903,1073733343,2147483647}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_66
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_68 : Impossible ⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩ := by
  apply certify (h:=⟨2147483647,30866746425,31,2/30866746424,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/30866746424 else if f=33554167 then 2/30866746424 else if f=233803903 then 2/30866746424 else 0⟩) (kids:=[⟨259979263,0,5316911983139663491615228241121378304,{155383,16777183,33554167,233803903,259979263}⟩,⟨1073733343,0,83076749736557242056487941267521536,{126943,155383,16777183,233803903,1073733343}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_65
  · exact node_1_67
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_69 : Impossible ⟨1108813087,0,42535295865117307932921825928971026432,{8191,16777183,259979263,1073733343,1108813087}⟩ := by
  apply certify (h:=⟨2147483647,59476922167,31,2/59476922166,fun f=>if f=8191 then 2/59476922166 else if f=16777183 then 2/59476922166 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/59476922166 else if f=1108813087 then 2/59476922166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_70 : Impossible ⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩ := by
  apply certify (h:=⟨2147483647,41406886625,31,2/41406886624,fun f=>if f=223 then 2/41406886624 else if f=8191 then 2/41406886624 else if f=155383 then 2/5091590142 else if f=16777183 then 2/41406886624 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/41406886624 else 0⟩) (kids:=[⟨1108813087,0,42535295865117307932921825928971026432,{8191,16777183,259979263,1073733343,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_69
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_71 : Impossible ⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩ := by
  apply certify (h:=⟨2147483647,36817015503,31,2/36817015502,fun f=>if f=8191 then 2/36817015502 else if f=16777183 then 2/36817015502 else if f=33554167 then 2/36817015502 else if f=259979263 then 2/33277345662 else if f=1108813087 then 2/36817015502 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_72 : Impossible ⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩ := by
  apply certify (h:=⟨2147483647,29882974070,31,2/29882974069,fun f=>if f=223 then 2/29882974069 else if f=8191 then 2/29882974069 else if f=155383 then 2/5091590142 else if f=16777183 then 2/29882974069 else if f=33554167 then 2/29882974069 else if f=259979263 then 2/29882974069 else 0⟩) (kids:=[⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩,⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_70
  · exact node_1_71
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_73 : Impossible ⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩ := by
  apply certify (h:=⟨1108813087,15970568632,31,2/15970568631,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/15970568631 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/15970568631 else if f=1073733343 then 2/15970568631 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_74 : Impossible ⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩ := by
  apply certify (h:=⟨1108813087,13902699408,31,2/13902699407,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/13902699407 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/13902699407 else if f=33554167 then 2/13902699407 else 0⟩) (kids:=[⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩,⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩,⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩,⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_1_64
  · exact node_1_68
  · exact node_1_72
  · exact node_1_73
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_75 : Impossible ⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩ := by
  apply certify (h:=⟨259979263,3515893557,29,2/3515893556,fun f=>if f=8191 then 2/3515893556 else if f=126943 then 2/259979262 else if f=155383 then 2/3515893556 else if f=4194271 then 2/3515893556 else if f=16777183 then 2/3515893556 else if f=116916223 then 2/3515893556 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_76 : Impossible ⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩ := by
  apply certify (h:=⟨233803903,2703038436,29,2/2703038435,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=4194271 then 2/2703038435 else if f=16777183 then 2/2703038435 else 0⟩) (kids:=[⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩,⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_74
  · exact node_1_75
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_77 : Impossible ⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩ := by
  apply certify (h:=⟨116916223,1497059646,27,2/1497059645,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=524287 then 2/1497059645 else if f=33554167 then 2/1073733342 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_78 : Impossible ⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩ := by
  apply certify (h:=⟨116916223,1035194966,27,2/1035194965,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1035194965 else if f=524287 then 2/1035194965 else if f=4194271 then 2/1035194965 else 0⟩) (kids:=[⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩,⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩,⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_63
  · exact node_1_76
  · exact node_1_77
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_79 : Impossible ⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩ := by
  apply certify (h:=⟨16777183,365661220,25,2/365661219,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=131071 then 2/67108350 else if f=155383 then 2/365661219 else if f=524287 then 2/16777182 else if f=16248703 then 2/365661219 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_80 : Impossible ⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩ := by
  apply certify (h:=⟨16777183,298489166,25,2/298489165,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=155383 then 2/298489165 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩,⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩,⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩,⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_1_43
  · exact node_1_44
  · exact node_1_78
  · exact node_1_79
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_81 : Impossible ⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩ := by
  apply certify (h:=⟨16248703,156995919,25,2/156995918,fun f=>if f=223 then 2/116916222 else if f=126943 then 2/16248702 else if f=155383 then 2/156995918 else if f=2096893 then 2/156995918 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_82 : Impossible ⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩ := by
  apply certify (h:=⟨16248703,110880648,25,2/110880647,fun f=>if f=223 then 2/110880647 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=155383 then 2/110880647 else if f=2096893 then 2/110880647 else 0⟩) (kids:=[⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_81
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_83 : Impossible ⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩ := by
  apply certify (h:=⟨4194271,69844379,23,2/69844378,fun f=>if f=223 then 2/69844378 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/69844378 else if f=1048447 then 2/69844378 else 0⟩) (kids:=[⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_82
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_84 : Impossible ⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩ := by
  apply certify (h:=⟨4194271,40136133,23,2/40136132,fun f=>if f=223 then 2/40136132 else if f=8191 then 2/40136132 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/40136132 else 0⟩) (kids:=[⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩,⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩,⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_42
  · exact node_1_80
  · exact node_1_83
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_85 : Impossible ⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_86 : Impossible ⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_87 : Impossible ⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩ := by
  apply certify (h:=⟨636452863,13490773965,31,2/13490773964,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/13490773964 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/13490773964 else if f=536866807 then 2/13490773964 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_88 : Impossible ⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩ := by
  apply certify (h:=⟨636452863,10781517091,31,2/10781517090,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/10781517090 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/10781517090 else if f=116916223 then 2/10781517090 else 0⟩) (kids:=[⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_87
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_89 : Impossible ⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩ := by
  apply certify (h:=⟨554410111,6263464105,31,2/6263464104,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/6263464104 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=536866807 then 2/6263464104 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_90 : Impossible ⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩ := by
  apply certify (h:=⟨554410111,5609070657,31,2/5609070656,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/5609070656 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/5609070656 else 0⟩) (kids:=[⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩,⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_88
  · exact node_1_89
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_91 : Impossible ⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩ := by
  apply certify (h:=⟨636452863,4136263872,31,2/4136263871,fun f=>if f=19423 then 2/636452862 else if f=131071 then 2/4136263871 else if f=524221 then 2/4136263871 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/4136263871 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_92 : Impossible ⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩ := by
  apply certify (h:=⟨554410111,3055343892,31,2/3055343891,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=131071 then 2/3055343891 else if f=524221 then 2/3055343891 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else 0⟩) (kids:=[⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩,⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_90
  · exact node_1_91
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_93 : Impossible ⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩ := by
  apply certify (h:=⟨67108351,1060750139,27,2/1060750138,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/554410110 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=524221 then 2/1060750138 else if f=1048573 then 2/1060750138 else 0⟩) (kids:=[⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩,⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩,⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_85
  · exact node_1_86
  · exact node_1_92
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_94 : Impossible ⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩ := by
  apply certify (h:=⟨16248703,129666029,25,2/129666028,fun f=>if f=126943 then 2/16248702 else if f=524221 then 2/129666028 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else if f=8662657 then 2/17325312 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_95 : Impossible ⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩ := by
  apply certify (h:=⟨16248703,123528659,25,2/123528658,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/123528658 else if f=126943 then 2/16248702 else if f=524221 then 2/123528658 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_94
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_96 : Impossible ⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩ := by
  apply certify (h:=⟨8662657,95424496,25,2/95424495,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=524221 then 2/95424495 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩,⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_93
  · exact node_1_95
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_97 : Impossible ⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩ := by
  apply certify (h:=⟨4194271,30453807,23,2/30453806,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=524221 then 2/30453806 else 0⟩) (kids:=[⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_96
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_98 : Impossible ⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩ := by
  apply certify (h:=⟨4194271,49953506,23,2/49953505,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/49953505 else if f=1048573 then 2/49953505 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_99 : Impossible ⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩ := by
  apply certify (h:=⟨4194271,33834814,23,2/33834813,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/33834813 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_98
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_100 : Impossible ⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩ := by
  apply certify (h:=⟨4194271,18507556,23,2/18507555,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/18507555 else 0⟩) (kids:=[⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩,⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_97
  · exact node_1_99
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_101 : Impossible ⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩ := by
  apply certify (h:=⟨524287,10371026,19,2/10371025,fun f=>if f=223 then 2/8662656 else if f=8191 then 2/1048446 else if f=19423 then 2/8662656 else if f=126943 then 2/10371025 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩,⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_84
  · exact node_1_100
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_102 : Impossible ⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩ := by
  apply certify (h:=⟨16248703,69875454,25,2/69875453,fun f=>if f=223 then 2/69875453 else if f=126943 then 2/16248702 else if f=155383 then 2/69875453 else if f=524221 then 2/69875453 else if f=1048573 then 2/69875453 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_103 : Impossible ⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩ := by
  apply certify (h:=⟨16248703,40148445,25,2/40148444,fun f=>if f=223 then 2/40148444 else if f=126943 then 2/16248702 else if f=155383 then 2/40148444 else if f=524221 then 2/40148444 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_102
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_104 : Impossible ⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩ := by
  apply certify (h:=⟨16248703,19281638,25,2/19281637,fun f=>if f=223 then 2/19281637 else if f=126943 then 2/16248702 else if f=155383 then 2/19281637 else if f=524221 then 2/19281637 else 0⟩) (kids:=[⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_103
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_105 : Impossible ⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩ := by
  apply certify (h:=⟨524287,13208718,19,2/13208717,fun f=>if f=223 then 2/13208717 else if f=126943 then 2/13208717 else if f=155383 then 2/13208717 else if f=262111 then 2/13208717 else 0⟩) (kids:=[⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_104
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_106 : Impossible ⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩ := by
  apply certify (h:=⟨524287,8103937,19,2/8103936,fun f=>if f=223 then 2/8103936 else if f=8191 then 2/1048446 else if f=126943 then 2/8103936 else if f=155383 then 2/8103936 else 0⟩) (kids:=[⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_105
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_107 : Impossible ⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩ := by
  apply certify (h:=⟨262111,4905763,19,2/4905762,fun f=>if f=223 then 2/4905762 else if f=8191 then 2/262110 else if f=19423 then 2/4905762 else if f=126943 then 2/4905762 else 0⟩) (kids:=[⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩,⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_101
  · exact node_1_106
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_108 : Impossible ⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩ := by
  apply certify (h:=⟨14154247,122869984,25,2/122869983,fun f=>if f=155383 then 2/122869983 else if f=524221 then 2/122869983 else if f=1048573 then 2/122869983 else if f=1769281 then 2/14154246 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_109 : Impossible ⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩ := by
  apply certify (h:=⟨14154247,92697325,25,2/92697324,fun f=>if f=131071 then 2/67108350 else if f=155383 then 2/92697324 else if f=524221 then 2/92697324 else if f=1048573 then 2/92697324 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_108
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_110 : Impossible ⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩ := by
  apply certify (h:=⟨4194271,95807492,23,2/95807491,fun f=>if f=223 then 2/95807491 else if f=131071 then 2/4194270 else if f=155383 then 2/95807491 else if f=524221 then 2/95807491 else if f=1048573 then 2/95807491 else if f=2031103 then 2/16248822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_111 : Impossible ⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩ := by
  apply certify (h:=⟨4194271,65099832,23,2/65099831,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/65099831 else if f=524221 then 2/65099831 else if f=1048573 then 2/65099831 else 0⟩) (kids:=[⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩,⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_109
  · exact node_1_110
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_112 : Impossible ⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩ := by
  apply certify (h:=⟨4194271,46763523,23,2/46763522,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/46763522 else if f=524221 then 2/46763522 else if f=524287 then 2/16777182 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_113 : Impossible ⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩ := by
  apply certify (h:=⟨4194271,50064211,23,2/50064210,fun f=>if f=223 then 2/50064210 else if f=131071 then 2/4194270 else if f=155383 then 2/50064210 else if f=524221 then 2/50064210 else if f=524287 then 2/16777182 else if f=2031103 then 2/16248822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_114 : Impossible ⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩ := by
  apply certify (h:=⟨4194271,40164241,23,2/40164240,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/40164240 else if f=524221 then 2/40164240 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩,⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩,⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_111
  · exact node_1_112
  · exact node_1_113
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_115 : Impossible ⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩ := by
  apply certify (h:=⟨1769281,20467939,21,2/20467938,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/20467938 else if f=524221 then 2/20467938 else 0⟩) (kids:=[⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_114
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_116 : Impossible ⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩ := by
  apply certify (h:=⟨4194271,31266407,23,2/31266406,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/31266406 else if f=262111 then 2/31266406 else if f=1048573 then 2/31266406 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_117 : Impossible ⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩ := by
  apply certify (h:=⟨2031103,29038635,21,2/29038634,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/2031102 else if f=131071 then 2/4194270 else if f=155383 then 2/29038634 else if f=262111 then 2/29038634 else if f=1048573 then 2/29038634 else 0⟩) (kids:=[⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_116
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_118 : Impossible ⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩ := by
  apply certify (h:=⟨1769281,22740913,21,2/22740912,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/22740912 else if f=262111 then 2/22740912 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_117
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_119 : Impossible ⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩ := by
  apply certify (h:=⟨1769281,14275062,21,2/14275061,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/14275061 else if f=262111 then 2/14275061 else 0⟩) (kids:=[⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩,⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_115
  · exact node_1_118
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_120 : Impossible ⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩ := by
  apply certify (h:=⟨524287,8893422,19,2/8893421,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/1048446 else if f=131071 then 2/4194270 else if f=155383 then 2/8893421 else 0⟩) (kids:=[⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_119
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_121 : Impossible ⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩ := by
  apply certify (h:=⟨262111,5436279,19,2/5436278,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/5436278 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_120
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_122 : Impossible ⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩ := by
  apply certify (h:=⟨262111,4507257,19,2/4507256,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=155383 then 2/4507256 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_123 : Impossible ⟨19423,0,140737488355328,{223,3967,8191,19423}⟩ := by
  apply certify (h:=⟨262111,3307875,19,2/3307874,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/3307874 else 0⟩) (kids:=[⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩,⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩,⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_107
  · exact node_1_121
  · exact node_1_122
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_124 : Impossible ⟨8191,0,4398046511104,{223,607,3967,8191}⟩ := by
  apply certify (h:=⟨126943,1057276,17,2/1057275,fun f=>if f=223 then 2/1057275 else if f=607 then 2/1057275 else if f=3967 then 2/126942 else if f=8191 then 2/262110 else 0⟩) (kids:=[⟨16381,0,8796093022208,{223,607,3967,16381}⟩,⟨19423,0,140737488355328,{223,3967,8191,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_41
  · exact node_1_123
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_125 : Impossible ⟨19423,0,17179869184,{223,3967,19423}⟩ := by
  apply certify (h:=⟨126943,478626,17,2/478625,fun f=>if f=223 then 2/478625 else if f=3967 then 2/126942 else if f=19423 then 2/155382 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_126 : Impossible ⟨3967,0,536870912,{223,607,3967}⟩ := by
  apply certify (h:=⟨126943,354024,17,2/354023,fun f=>if f=223 then 2/354023 else if f=607 then 2/354023 else if f=3967 then 2/126942 else 0⟩) (kids:=[⟨7933,0,1073741824,{223,607,7933}⟩,⟨8191,0,4398046511104,{223,607,3967,8191}⟩,⟨19423,0,17179869184,{223,3967,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_33
  · exact node_1_124
  · exact node_1_125
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_127 : Impossible ⟨16381,0,68719476736,{31,223,607,16381}⟩ := by
  apply certify (h:=⟨19423,300034,15,2/300033,fun f=>if f=31 then 2/37632 else if f=223 then 2/300033 else if f=607 then 2/19422 else if f=16381 then 2/300033 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_128 : Impossible ⟨8191,0,34359738368,{31,223,607,8191}⟩ := by
  apply certify (h:=⟨19423,244154,15,2/244153,fun f=>if f=31 then 2/37632 else if f=223 then 2/244153 else if f=607 then 2/19422 else if f=8191 then 2/244153 else 0⟩) (kids:=[⟨16381,0,68719476736,{31,223,607,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_127
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_129 : Impossible ⟨607,0,4194304,{31,223,607}⟩ := by
  apply certify (h:=⟨19423,155662,15,2/155661,fun f=>if f=31 then 2/37632 else if f=223 then 2/155661 else if f=607 then 2/19422 else 0⟩) (kids:=[⟨991,0,134217728,{223,607,991}⟩,⟨1213,0,8388608,{31,223,1213}⟩,⟨1783,0,33554432,{31,607,1783}⟩,⟨3967,0,536870912,{223,607,3967}⟩,⟨8191,0,34359738368,{31,223,607,8191}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_1_17
  · exact node_1_18
  · exact node_1_19
  · exact node_1_126
  · exact node_1_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_130 : Impossible ⟨7927,0,268435456,{19,1783,7927}⟩ := by
  apply certify (h:=⟨8191,174828,13,2/174827,fun f=>if f=19 then 2/174827 else if f=1783 then 2/174827 else if f=7927 then 2/174827 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_131 : Impossible ⟨1783,0,33554432,{19,991,1783}⟩ := by
  apply certify (h:=⟨8191,132959,13,2/132958,fun f=>if f=19 then 2/37656 else if f=991 then 2/37656 else if f=1783 then 2/132958 else 0⟩) (kids:=[⟨7927,0,268435456,{19,1783,7927}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_130
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_132 : Impossible ⟨991,0,4194304,{19,223,991}⟩ := by
  apply certify (h:=⟨7927,64414,13,2/64413,fun f=>if f=19 then 2/37656 else if f=223 then 2/64413 else if f=991 then 2/7926 else 0⟩) (kids:=[⟨1783,0,33554432,{19,991,1783}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_131
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_133 : Impossible ⟨1783,0,1048576,{19,31,1783}⟩ := by
  apply certify (h:=⟨3967,45632,13,2/45631,fun f=>if f=19 then 2/45631 else if f=31 then 2/3966 else if f=1783 then 2/45631 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_134 : Impossible ⟨223,0,131072,{19,31,223}⟩ := by
  apply certify (h:=⟨3967,33434,13,2/33433,fun f=>if f=19 then 2/33433 else if f=31 then 2/3966 else if f=223 then 2/33433 else 0⟩) (kids:=[⟨607,0,4194304,{31,223,607}⟩,⟨991,0,4194304,{19,223,991}⟩,⟨1783,0,1048576,{19,31,1783}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_129
  · exact node_1_132
  · exact node_1_133
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_135 : Impossible ⟨1213,0,524288,{433,1213}⟩ := by
  apply certify (h:=⟨3463,33490,13,2/33489,fun f=>if f=433 then 2/3462 else if f=1213 then 2/33489 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_136 : Impossible ⟨607,0,262144,{433,607}⟩ := by
  apply certify (h:=⟨3463,22955,13,2/22954,fun f=>if f=433 then 2/3462 else if f=607 then 2/19422 else 0⟩) (kids:=[⟨1213,0,524288,{433,1213}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_135
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_137 : Impossible ⟨433,0,8192,{19,433}⟩ := by
  apply certify (h:=⟨3463,14104,13,2/14103,fun f=>if f=19 then 2/14103 else if f=433 then 2/3462 else 0⟩) (kids:=[⟨607,0,262144,{433,607}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_136
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_138 : Impossible ⟨991,0,4194304,{7,607,991}⟩ := by
  apply certify (h:=⟨1213,17913,11,2/17912,fun f=>if f=7 then 2/3582 else if f=607 then 2/1212 else if f=991 then 2/7926 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_139 : Impossible ⟨607,0,131072,{7,31,607}⟩ := by
  apply certify (h:=⟨1213,14251,11,2/14250,fun f=>if f=7 then 2/3582 else if f=31 then 2/3966 else if f=607 then 2/1212 else 0⟩) (kids:=[⟨991,0,4194304,{7,607,991}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_138
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_140 : Impossible ⟨991,0,131072,{7,19,991}⟩ := by
  apply certify (h:=⟨1063,12622,11,2/12621,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=991 then 2/7926 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_141 : Impossible ⟨31,0,4096,{7,19,31}⟩ := by
  apply certify (h:=⟨1063,10690,11,2/10689,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=31 then 2/3966 else 0⟩) (kids:=[⟨37,0,8192,{7,31,37}⟩,⟨61,0,8192,{7,19,61}⟩,⟨127,0,524288,{7,19,31,127}⟩,⟨151,0,32768,{7,31,151}⟩,⟨223,0,131072,{19,31,223}⟩,⟨433,0,8192,{19,433}⟩,⟨607,0,131072,{7,31,607}⟩,⟨991,0,131072,{7,19,991}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node_1_13
  · exact node_1_14
  · exact node_1_15
  · exact node_1_16
  · exact node_1_134
  · exact node_1_137
  · exact node_1_139
  · exact node_1_140
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_142 : Impossible ⟨73,0,512,{7,73}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_143 : Impossible ⟨223,0,1048576,{37,127,223}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_144 : Impossible ⟨127,0,32768,{7,37,127}⟩ := by
  apply certify (h:=⟨1777,18421,11,2/18420,fun f=>if f=7 then 2/1776 else if f=37 then 2/8286 else if f=127 then 2/1776 else 0⟩) (kids:=[⟨223,0,1048576,{37,127,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_143
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_145 : Impossible ⟨223,0,8192,{37,223}⟩ := by
  apply certify (h:=⟨1783,8391,11,2/8390,fun f=>if f=37 then 2/8390 else if f=223 then 2/1782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_146 : Impossible ⟨37,0,256,{7,37}⟩ := by
  apply certify (h:=⟨3583,5181,13,2/5180,fun f=>if f=7 then 2/3582 else if f=37 then 2/5180 else 0⟩) (kids:=[⟨73,0,512,{7,73}⟩,⟨127,0,32768,{7,37,127}⟩,⟨223,0,8192,{37,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_142
  · exact node_1_144
  · exact node_1_145
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_147 : Impossible ⟨127,0,16384,{7,19,127}⟩ := by
  apply certify (h:=⟨151,2333,9,2/2332,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else if f=127 then 2/1776 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_148 : Impossible ⟨19,0,128,{7,19}⟩ := by
  apply certify (h:=⟨151,1597,9,2/1596,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else 0⟩) (kids:=[⟨31,0,4096,{7,19,31}⟩,⟨37,0,256,{7,37}⟩,⟨127,0,16384,{7,19,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_141
  · exact node_1_146
  · exact node_1_147
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_149 : Impossible ⟨487,0,4294967296,{127,223,313,487}⟩ := by
  apply certify (h:=⟨1783,15677,11,2/15676,fun f=>if f=127 then 2/15676 else if f=223 then 2/1782 else if f=313 then 2/2502 else if f=487 then 2/15582 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_150 : Impossible ⟨313,0,536870912,{61,127,223,313}⟩ := by
  apply certify (h:=⟨1783,11202,11,2/11201,fun f=>if f=61 then 2/1950 else if f=127 then 2/11201 else if f=223 then 2/1782 else if f=313 then 2/2502 else 0⟩) (kids:=[⟨487,0,4294967296,{127,223,313,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_149
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_151 : Impossible ⟨487,0,2147483648,{127,157,223,487}⟩ := by
  apply certify (h:=⟨1783,9672,11,2/9671,fun f=>if f=127 then 2/9671 else if f=157 then 2/5022 else if f=223 then 2/1782 else if f=487 then 2/9671 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_152 : Impossible ⟨223,0,268435456,{61,127,157,223}⟩ := by
  apply certify (h:=⟨1783,7764,11,2/7763,fun f=>if f=61 then 2/1950 else if f=127 then 2/7763 else if f=157 then 2/5022 else if f=223 then 2/1782 else 0⟩) (kids:=[⟨313,0,536870912,{61,127,223,313}⟩,⟨487,0,2147483648,{127,157,223,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_150
  · exact node_1_151
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_153 : Impossible ⟨487,0,134217728,{7,127,313,487}⟩ := by
  apply certify (h:=⟨1777,8382,11,2/8381,fun f=>if f=7 then 2/1776 else if f=127 then 2/1776 else if f=313 then 2/2502 else if f=487 then 2/8381 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_154 : Impossible ⟨313,0,16777216,{7,61,127,313}⟩ := by
  apply certify (h:=⟨853,6912,11,2/6911,fun f=>if f=7 then 2/852 else if f=61 then 2/852 else if f=127 then 2/1776 else if f=313 then 2/2502 else 0⟩) (kids:=[⟨487,0,134217728,{7,127,313,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_153
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_155 : Impossible ⟨157,0,8388608,{7,61,127,157}⟩ := by
  apply certify (h:=⟨487,5434,9,2/5433,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=127 then 2/1776 else if f=157 then 2/5022 else 0⟩) (kids:=[⟨223,0,268435456,{61,127,157,223}⟩,⟨313,0,16777216,{7,61,127,313}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_152
  · exact node_1_154
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_156 : Impossible ⟨223,0,134217728,{61,79,127,223}⟩ := by
  apply certify (h:=⟨487,4829,9,2/4828,fun f=>if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/4828 else if f=223 then 2/1782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_157 : Impossible ⟨127,0,4194304,{7,61,79,127}⟩ := by
  apply certify (h:=⟨487,3818,9,2/3817,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/1776 else 0⟩) (kids:=[⟨157,0,8388608,{7,61,127,157}⟩,⟨223,0,134217728,{61,79,127,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_155
  · exact node_1_156
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_158 : Impossible ⟨223,0,2097152,{61,157,223}⟩ := by
  apply certify (h:=⟨313,3882,9,2/3881,fun f=>if f=61 then 2/486 else if f=157 then 2/312 else if f=223 then 2/1782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_159 : Impossible ⟨157,0,65536,{7,61,157}⟩ := by
  apply certify (h:=⟨313,3123,9,2/3122,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=157 then 2/312 else 0⟩) (kids:=[⟨223,0,2097152,{61,157,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_158
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_160 : Impossible ⟨79,0,32768,{7,61,79}⟩ := by
  apply certify (h:=⟨223,2447,9,2/2446,fun f=>if f=7 then 2/222 else if f=61 then 2/486 else if f=79 then 2/630 else 0⟩) (kids:=[⟨127,0,4194304,{7,61,79,127}⟩,⟨157,0,65536,{7,61,157}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_157
  · exact node_1_159
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_161 : Impossible ⟨139,0,1048576,{61,127,139}⟩ := by
  apply certify (h:=⟨277,2668,9,2/2667,fun f=>if f=61 then 2/486 else if f=127 then 2/2667 else if f=139 then 2/276 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_162 : Impossible ⟨127,0,262144,{5,7,61,127}⟩ := by
  apply certify (h:=⟨223,2410,9,2/2409,fun f=>if f=5 then 2/1278 else if f=7 then 2/222 else if f=61 then 2/486 else if f=127 then 2/1776 else 0⟩) (kids:=[⟨139,0,1048576,{61,127,139}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_161
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_163 : Impossible ⟨61,0,2048,{5,7,61}⟩ := by
  apply certify (h:=⟨139,1718,9,2/1717,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=61 then 2/486 else 0⟩) (kids:=[⟨79,0,32768,{7,61,79}⟩,⟨127,0,262144,{5,7,61,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_160
  · exact node_1_162
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_164 : Impossible ⟨127,0,2097152,{7,31,79,127}⟩ := by
  apply certify (h:=⟨157,2177,9,2/2176,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else if f=127 then 2/1776 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_165 : Impossible ⟨79,0,16384,{7,31,79}⟩ := by
  apply certify (h:=⟨157,1582,9,2/1581,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else 0⟩) (kids:=[⟨127,0,2097152,{7,31,79,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_164
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_166 : Impossible ⟨31,0,1024,{5,7,31}⟩ := by
  apply certify (h:=⟨127,1246,7,2/1245,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=31 then 2/432 else 0⟩) (kids:=[⟨61,0,2048,{5,7,61}⟩,⟨79,0,16384,{7,31,79}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_163
  · exact node_1_165
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_167 : Impossible ⟨7,0,32,{5,7}⟩ := by
  apply certify (h:=⟨79,701,7,2/700,fun f=>if f=5 then 2/78 else if f=7 then 2/138 else 0⟩) (kids:=[⟨13,0,64,{5,13}⟩,⟨19,0,128,{7,19}⟩,⟨31,0,1024,{5,7,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_12
  · exact node_1_148
  · exact node_1_166
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_168 : Impossible ⟨19,0,16,{19}⟩ := by
  apply certify (h:=⟨31,317,5,2/316,fun f=>if f=19 then 2/36 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_169 : Impossible ⟨5,0,4,{5}⟩ := by
  apply certify (h:=⟨31,251,5,2/250,fun f=>if f=5 then 2/78 else 0⟩) (kids:=[⟨7,0,32,{5,7}⟩,⟨19,0,16,{19}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_167
  · exact node_1_168
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_170 : Impossible ⟨103,0,262144,{43,61,103}⟩ := by
  apply certify (h:=⟨127,2357,7,2/2356,fun f=>if f=43 then 2/2356 else if f=61 then 2/486 else if f=103 then 2/822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_171 : Impossible ⟨61,0,32768,{13,43,61}⟩ := by
  apply certify (h:=⟨127,1794,7,2/1793,fun f=>if f=13 then 2/1116 else if f=43 then 2/1116 else if f=61 then 2/486 else 0⟩) (kids:=[⟨103,0,262144,{43,61,103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_170
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_172 : Impossible ⟨43,0,16384,{13,31,43}⟩ := by
  apply certify (h:=⟨103,1284,7,2/1283,fun f=>if f=13 then 2/102 else if f=31 then 2/990 else if f=43 then 2/1116 else 0⟩) (kids:=[⟨61,0,32768,{13,43,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_171
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_173 : Impossible ⟨61,0,8192,{11,13,61}⟩ := by
  apply certify (h:=⟨103,1150,7,2/1149,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_174 : Impossible ⟨31,0,4096,{11,13,31}⟩ := by
  apply certify (h:=⟨103,921,7,2/920,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=31 then 2/920 else 0⟩) (kids:=[⟨43,0,16384,{13,31,43}⟩,⟨61,0,8192,{11,13,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_172
  · exact node_1_173
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_175 : Impossible ⟨13,0,128,{11,13}⟩ := by
  apply certify (h:=⟨43,573,7,2/572,fun f=>if f=11 then 2/42 else if f=13 then 2/102 else 0⟩) (kids:=[⟨31,0,4096,{11,13,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_174
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_176 : Impossible ⟨11,0,64,{7,11}⟩ := by
  apply certify (h:=⟨31,356,5,2/355,fun f=>if f=7 then 2/222 else if f=11 then 2/42 else 0⟩) (kids:=[⟨13,0,128,{11,13}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_175
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_177 : Impossible ⟨13,1,32,{13}⟩ := by
  apply certify (h:=⟨31,335,5,2/46,fun f=>if f=13 then 2/102 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_178 : Impossible ⟨7,1,16,{7}⟩ := by
  apply certify (h:=⟨23,253,5,2/22,fun f=>if f=7 then 2/40 else 0⟩) (kids:=[⟨11,0,64,{7,11}⟩,⟨13,1,32,{13}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_176
  · exact node_1_177
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_179 : Impossible ⟨3,1,2,∅⟩ := by
  apply certify (h:=⟨11,151,5,2/10,fun f=>0⟩) (kids:=[⟨5,0,4,{5}⟩,⟨7,1,16,{7}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_169
  · exact node_1_178
theorem charge1_impossible : Impossible ⟨3,1,2,∅⟩ := node_1_179
end SevenComponents

/- Explicit finite component certificates. Each closed finite test is checked by the kernel. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_0 : Impossible ⟨5,1,16,{5}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_1 : Impossible ⟨7,2,64,{7}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_2 : Impossible ⟨31,1,1024,{11,31}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_3 : Impossible ⟨47,0,2048,{43,47}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_4 : Impossible ⟨127,1,16384,{43,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_5 : Impossible ⟨191,0,8192,{43,191}⟩ := by
  apply certify (h:=⟨5503,23466,13,2/23465,fun f=>if f=43 then 2/5502 else if f=191 then 2/23465 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_6 : Impossible ⟨257,0,256,{257}⟩ := by
  apply certify (h:=⟨4111,12851,13,2/12850,fun f=>if f=257 then 2/4110 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_7 : Impossible ⟨383,0,16384,{43,383}⟩ := by
  apply certify (h:=⟨1531,11626,11,2/11625,fun f=>if f=43 then 2/5502 else if f=383 then 2/1530 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_8 : Impossible ⟨43,1,128,{43}⟩ := by
  apply certify (h:=⟨1031,7741,11,2/6142,fun f=>if f=43 then 2/1030 else 0⟩) (kids:=[⟨47,0,2048,{43,47}⟩,⟨127,1,16384,{43,127}⟩,⟨191,0,8192,{43,191}⟩,⟨257,0,256,{257}⟩,⟨383,0,16384,{43,383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_2_3
  · exact node_2_4
  · exact node_2_5
  · exact node_2_6
  · exact node_2_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_9 : Impossible ⟨6007,0,8388608,{11,127,6007}⟩ := by
  apply certify (h:=⟨8191,185249,13,2/185248,fun f=>if f=11 then 2/185248 else if f=127 then 2/185248 else if f=6007 then 2/185248 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_10 : Impossible ⟨751,0,1048576,{11,127,751}⟩ := by
  apply certify (h:=⟨8191,128617,13,2/128616,fun f=>if f=11 then 2/128616 else if f=127 then 2/128616 else if f=751 then 2/128616 else 0⟩) (kids:=[⟨6007,0,8388608,{11,127,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_11 : Impossible ⟨1033,0,131072,{127,1033}⟩ := by
  apply certify (h:=⟨8191,66147,13,2/66146,fun f=>if f=127 then 2/66146 else if f=1033 then 2/8262 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_12 : Impossible ⟨127,0,65536,{11,47,127}⟩ := by
  apply certify (h:=⟨8191,37367,13,2/37366,fun f=>if f=11 then 2/37366 else if f=47 then 2/37366 else if f=127 then 2/37366 else 0⟩) (kids:=[⟨751,0,1048576,{11,127,751}⟩,⟨1033,0,131072,{127,1033}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_10
  · exact node_2_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_13 : Impossible ⟨47,0,512,{11,47}⟩ := by
  apply certify (h:=⟨751,6205,11,2/6204,fun f=>if f=11 then 2/1032 else if f=47 then 2/750 else 0⟩) (kids:=[⟨127,0,65536,{11,47,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_12
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_14 : Impossible ⟨131,0,16384,{127,131}⟩ := by
  apply certify (h:=⟨523,3946,11,2/3945,fun f=>if f=127 then 2/3945 else if f=131 then 2/522 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_15 : Impossible ⟨191,0,262144,{11,127,191}⟩ := by
  apply certify (h:=⟨3990,3989,13,2/3988,fun f=>if f=11 then 2/3988 else if f=127 then 2/3988 else if f=191 then 2/3988 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_16 : Impossible ⟨127,1,4096,{11,127}⟩ := by
  apply certify (h:=⟨263,3089,9,2/382,fun f=>if f=11 then 2/262 else if f=127 then 2/760 else 0⟩) (kids:=[⟨131,0,16384,{127,131}⟩,⟨191,0,262144,{11,127,191}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_14
  · exact node_2_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_17 : Impossible ⟨131,0,128,{131}⟩ := by
  apply certify (h:=⟨523,2184,11,2/2183,fun f=>if f=131 then 2/522 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_18 : Impossible ⟨11,1,32,{11}⟩ := by
  apply certify (h:=⟨191,1981,9,2/190,fun f=>if f=11 then 2/262 else 0⟩) (kids:=[⟨31,1,1024,{11,31}⟩,⟨43,1,128,{43}⟩,⟨47,0,512,{11,47}⟩,⟨127,1,4096,{11,127}⟩,⟨131,0,128,{131}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_2_2
  · exact node_2_8
  · exact node_2_13
  · exact node_2_16
  · exact node_2_17
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_19 : Impossible ⟨67,0,4096,{61,67}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_20 : Impossible ⟨487,0,16777216,{127,271,487}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_21 : Impossible ⟨541,0,4194304,{61,127,541}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_22 : Impossible ⟨1951,0,67108864,{127,271,1951}⟩ := by
  apply certify (h:=⟨8191,121447,13,2/121446,fun f=>if f=127 then 2/121446 else if f=271 then 2/34686 else if f=1951 then 2/15606 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_23 : Impossible ⟨271,0,2097152,{61,127,271}⟩ := by
  apply certify (h:=⟨8191,64316,13,2/64315,fun f=>if f=61 then 2/15492 else if f=127 then 2/15492 else if f=271 then 2/34686 else 0⟩) (kids:=[⟨487,0,16777216,{127,271,487}⟩,⟨541,0,4194304,{61,127,541}⟩,⟨1951,0,67108864,{127,271,1951}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_2_20
  · exact node_2_21
  · exact node_2_22
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_24 : Impossible ⟨1087,0,67108864,{127,487,1087}⟩ := by
  apply certify (h:=⟨8191,38894,13,2/38893,fun f=>if f=127 then 2/38893 else if f=487 then 2/15582 else if f=1087 then 2/38893 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_25 : Impossible ⟨487,0,1048576,{17,127,487}⟩ := by
  apply certify (h:=⟨8191,25762,13,2/25761,fun f=>if f=17 then 2/25761 else if f=127 then 2/25761 else if f=487 then 2/15582 else 0⟩) (kids:=[⟨1087,0,67108864,{127,487,1087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_26 : Impossible ⟨127,0,131072,{17,61,127}⟩ := by
  apply certify (h:=⟨1087,14704,11,2/14703,fun f=>if f=17 then 2/1086 else if f=61 then 2/1950 else if f=127 then 2/14703 else 0⟩) (kids:=[⟨271,0,2097152,{61,127,271}⟩,⟨487,0,1048576,{17,127,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_23
  · exact node_2_25
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_27 : Impossible ⟨487,0,131072,{271,487}⟩ := by
  apply certify (h:=⟨541,8750,11,2/8749,fun f=>if f=271 then 2/540 else if f=487 then 2/8749 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_28 : Impossible ⟨271,0,16384,{61,271}⟩ := by
  apply certify (h:=⟨541,6748,11,2/6747,fun f=>if f=61 then 2/1950 else if f=271 then 2/540 else 0⟩) (kids:=[⟨487,0,131072,{271,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_29 : Impossible ⟨61,0,1024,{17,61}⟩ := by
  apply certify (h:=⟨487,4787,9,2/4786,fun f=>if f=17 then 2/1086 else if f=61 then 2/486 else 0⟩) (kids:=[⟨67,0,4096,{61,67}⟩,⟨127,0,131072,{17,61,127}⟩,⟨271,0,16384,{61,271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_2_19
  · exact node_2_26
  · exact node_2_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_30 : Impossible ⟨127,0,262144,{31,67,127}⟩ := by
  apply certify (h:=⟨991,11294,11,2/11293,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else if f=127 then 2/7872 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_31 : Impossible ⟨67,0,2048,{31,67}⟩ := by
  apply certify (h:=⟨991,4298,11,2/4297,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else 0⟩) (kids:=[⟨127,0,262144,{31,67,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_32 : Impossible ⟨127,0,65536,{17,31,127}⟩ := by
  apply certify (h:=⟨271,3364,9,2/3363,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else if f=127 then 2/3363 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_33 : Impossible ⟨31,0,512,{17,31}⟩ := by
  apply certify (h:=⟨271,2109,9,2/2108,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else 0⟩) (kids:=[⟨61,0,1024,{17,61}⟩,⟨67,0,2048,{31,67}⟩,⟨127,0,65536,{17,31,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_2_29
  · exact node_2_31
  · exact node_2_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_34 : Impossible ⟨17,0,16,{17}⟩ := by
  apply certify (h:=⟨67,851,7,2/850,fun f=>if f=17 then 2/66 else 0⟩) (kids:=[⟨31,0,512,{17,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_33
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_35 : Impossible ⟨61,1,8192,{47,61}⟩ := by
  apply certify (h:=⟨127,1473,7,2/190,fun f=>if f=47 then 2/280 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_36 : Impossible ⟨47,1,4096,{31,47}⟩ := by
  apply certify (h:=⟨127,1113,7,2/190,fun f=>if f=31 then 2/742 else if f=47 then 2/280 else 0⟩) (kids:=[⟨61,1,8192,{47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_37 : Impossible ⟨61,2,512,{61}⟩ := by
  apply certify (h:=⟨71,1039,7,2/140,fun f=>if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_38 : Impossible ⟨31,2,256,{31}⟩ := by
  apply certify (h:=⟨71,850,7,2/140,fun f=>if f=31 then 2/556 else 0⟩) (kids:=[⟨47,1,4096,{31,47}⟩,⟨61,2,512,{61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_36
  · exact node_2_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_39 : Impossible ⟨3,2,8,∅⟩ := by
  apply certify (h:=⟨47,541,7,2/46,fun f=>0⟩) (kids:=[⟨5,1,16,{5}⟩,⟨7,2,64,{7}⟩,⟨11,1,32,{11}⟩,⟨17,0,16,{17}⟩,⟨31,2,256,{31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_2_0
  · exact node_2_1
  · exact node_2_18
  · exact node_2_34
  · exact node_2_38
theorem charge2_impossible : Impossible ⟨3,2,8,∅⟩ := node_2_39
end SevenComponents



/- The first possible parent of the exceptional Mersenne terminal is divisible by 11. -/
namespace SevenComponents

theorem dyadic_cycle (r : ℕ) : 2^(r+1)%30=
    (if r%4=0 then 2 else if r%4=1 then 4 else if r%4=2 then 8 else 16) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    have hr:=Nat.mod_lt r (by decide:0<4)
    rcases (by omega : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3) with h|h|h|h <;>
      simp [h,Nat.add_mod]

theorem first_parent_mod {r T : ℕ} (rpos : 0<r) (large : 100≤T) (dy : T=2^r)
    (prime : (T+1).Prime) : (2:ZMod 11)^(T+2)=3 := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt rpos)
  have e:=dyadic_cycle s
  rw [←dy] at e
  have h3 : T%3≠2 := by
    intro h
    have d : 3∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have f:3=T+1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d
    omega
  have h5 : T%5≠4 := by
    intro h
    have d : 5∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have f:5=T+1 := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp d
    omega
  have h30 : T%30=16 := by
    have x := Nat.mod_mod_of_dvd T (by decide : 3∣30)
    have y := Nat.mod_mod_of_dvd T (by decide : 5∣30)
    split at e <;> first | (rw [e] at x; norm_num at x; omega) | skip
    split at e <;> first | (rw [e] at y; norm_num at y; omega) | skip
    split at e <;> first | (rw [e] at x; norm_num at x; omega) | assumption
  have h10 := Nat.mod_mod_of_dvd T (by decide : 10∣30)
  rw [h30] at h10
  have exponent : T+2=10*(T/10)+8 := by omega
  rw [exponent,pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,one_mul]
  decide

end SevenComponents


/- A complementary component with zero ternary charge. -/
namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_dyadic_zero {T G Y r : ℕ} {P : Finset ℕ}
    (rpos : 0<r) (large : 100≤T) (dy : T=2^r)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  by_cases composite : ¬(T+1).Prime
  · exact no_zero_complement (by omega) composite big factor pr power balance
  have primeT := Classical.not_not.1 composite
  have residue := first_parent_mod rpos large dy primeT
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^6).trans (Nat.pow_le_pow_right (by decide) (by omega : 6≤T))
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
  let Q : ℕ := 2*Z-1
  have Qeq : Q+1=2*Z := by dsimp [Q]; omega
  have q4 : 4≤Q := by omega
  have mod3 (p) (hp:p∈P) : p%3=1 := by
    have no3 (t) (ht:t∈P) : ¬3∣t := fun dv=>by
      have e:3=t := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr t ht).1).mp dv
      have g:3<t := (pr t ht).2
      omega
    have neg : ¬3∣p+1 := by
      intro dv
      have divides := dv.trans ((dvd_prod_of_mem (fun v:ℕ=>v+1) hp).trans (dvd_mul_left _ G))
      rw [balance] at divides
      rcases Nat.prime_three.dvd_mul.mp divides with d|d
      · exact (by decide : 3∉({2}:Finset ℕ)) (only2 _ Nat.prime_three d)
      · obtain ⟨q,hq,dq⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
        exact no3 q hq dq
    have := no3 p hp
    omega
  have parents (p : ℕ) (pP:p∈P) (qP:Q∈P) (d:Q∣p+1) : 8*Q-1≤p := by
    obtain ⟨k,eq⟩:=d
    have p3:=mod3 p pP
    have q3:=mod3 Q qP
    have pOdd := (pr p pP).1.mod_two_eq_one_iff_ne_two.mpr (pp p pP).2
    have qOdd := (pr Q qP).1.mod_two_eq_one_iff_ne_two.mpr (pp Q qP).2
    have pa := congrArg (·%2) eq
    have pb := congrArg (·%3) eq
    simp only [Nat.add_mod,Nat.mul_mod,pOdd,qOdd,Nat.mod_mod,one_mul] at pa
    simp only [Nat.add_mod,Nat.mul_mod,p3,q3,Nat.mod_mod,one_mul] at pb
    by_cases big8 : 8≤k
    · have le : 8*Q≤p+1 := by simpa only [mul_comm 8 Q,eq] using Nat.mul_le_mul_left Q big8
      omega
    have k2 : k=2 := by omega
    rw [k2] at eq
    have peq : p+3=2^(T+2) := by rw [pow_add]; change p+3=Z*4; omega
    have cast := congrArg (fun v:ℕ=>(v:ZMod 11)) peq
    push_cast at cast
    rw [residue] at cast
    have dv : 11∣p := (ZMod.natCast_eq_zero_iff p 11).mp (by linear_combination cast)
    have e : 11=p := (Nat.prime_dvd_prime_iff_eq (by decide) (pr p pP).1).mp dv
    have gt:=floorP p pP
    have zz : 16≤Z := (by decide : 16≤2^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  let B : ℕ→ℚ := fun p=> if p=Q then 1+5/(4*(Q:ℚ)-1) else W p
  have qbound : (4:ℚ)≤Q := by exact_mod_cast q4
  have qbpos : (0:ℚ)<Q := by linarith
  have denomQ : 0<4*(Q:ℚ)-1 := by linarith
  have bEq : 1+5/(4*(Q:ℚ)-1)=(4*(Q:ℚ)+4)/(4*(Q:ℚ)-1) := by
    rw [show 4*(Q:ℚ)+4=(4*(Q:ℚ)-1)+5 by ring,add_div,div_self (ne_of_gt denomQ)]
  have bin (p) (hp:p∈P) : 1+1/(p:ℚ)≤B p ∧ B p≤W p := by
    by_cases same:p=Q
    · subst p
      simp only [B,if_true,ite_true]
      dsimp [W]
      constructor
      · apply add_le_add_right
        rw [div_le_div_iff₀ qbpos denomQ]; linarith
      · rw [bEq,div_le_div_iff₀ denomQ (by linarith)]; nlinarith
    · simpa [B,same,W] using (And.intro (one_add_le_B (pr p hp).1.two_le) (le_refl (W p)))
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice B bin (by
    intro p hp c hc dv _ small
    have same:c=Q := by by_contra different; exact small (by simp [B,W,different])
    subst c
    have pbound : 8*(Q:ℚ)-1≤(p:ℚ) := by
      have m:=parents p hp hc dv
      have a : 8*Q≤p+1 := by omega
      have ar : 8*(Q:ℚ)≤p+1 := by exact_mod_cast a
      linarith
    have use := (bin p hp).2
    have inc : 0≤1+1/(Q:ℚ) := by positivity
    apply (mul_le_mul_of_nonneg_left use inc).trans
    simp only [B,if_true,ite_true]
    dsimp [W]
    rw [show 1+1/(Q:ℚ)=((Q:ℚ)+1)/Q by rw [add_div,div_self (ne_of_gt qbpos)]]
    rw [bEq]
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    nlinarith only [mul_nonneg (by linarith : 0≤(Q:ℚ)+1) (sub_nonneg.mpr pbound)])
  have allM (q) (hq:q∈L.erase Q) : ∃k:ℕ,T+3≤k ∧ k%2=1 ∧ q+1=2^k := by
    have qo:=ne_of_mem_erase hq
    have hq:=mem_of_mem_erase hq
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
      intro ex
      rw [ex,pow_succ] at eq
      change q+1=Z*2 at eq
      exact qo (by omega)
    have ev : T%2=0 := by
      apply Nat.mod_eq_zero_of_dvd
      rw [dy]; exact dvd_pow_self 2 (by omega)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤T+3) allM
  have wt (q) (hq:q∈L) : 1≤B q := by
    apply le_trans _ (bin q (sub hq)).1
    linarith [show (0:ℚ)≤1/q by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,B q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have sumE : (∑q∈L.erase Q,(B q-1))=∑q∈L.erase Q,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub (mem_of_mem_erase hq))).2
    simp only [B,if_neg (ne_of_mem_erase hq),W]
    field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  have sumB : (∑q∈L,(B q-1)) ≤ 5/(4*(Q:ℚ)-1)+∑q∈L.erase Q,2/((q:ℚ)-1) := by
    by_cases h:Q∈L
    · calc _ = (B Q-1)+(∑q∈L.erase Q,(B q-1)) := (add_sum_erase _ _ h).symm
           _ ≤ _ := by rw [sumE]; simp [B]
    · rw [erase_eq_of_notMem h] at sumE ⊢
      rw [sumE]; linarith [div_nonneg (by norm_num : (0:ℚ)≤5) denomQ.le]
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^6).trans (Nat.pow_le_pow_right (by decide) (by omega : 6≤T)))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have z100 : (100:ℚ)≤Z := by exact_mod_cast ((by decide : 100≤(2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have strong : 49/(50*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-49 by linarith),
      mul_nonneg (sub_nonneg.mpr z100) (le_of_lt zp),zp]
  have qp : (Q:ℚ)+1=2*Z := by exact_mod_cast Qeq
  have p1 : (5:ℚ)/(4*(Q:ℚ)-1)≤16/(25*(Z:ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have p2 : (8:ℚ)/(3*(8*(Z:ℚ)-2))≤17/(50*(Z:ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+3)=8*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  have cap : (16:ℚ)/(25*(Z:ℚ))+17/(50*(Z:ℚ))=49/(50*(Z:ℚ)) := by field_simp; ring
  linarith only [p1,p2,tail,sumB,gap,cap,strong]

end SevenComponents


/- Restrictions on the full exponent-seven family. -/
namespace SevenComponents
open Finset

theorem component_input : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False := by
  intro h m F P choice pos lo hi pr eq
  have real : Realizes ⟨3,h,2^((3^h).log2),∅⟩ :=
    ⟨F,m,P,pos,lo,hi,fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩,by simp,by simpa using eq⟩
  rcases choice with rfl|rfl
  · exact charge1_impossible real
  · exact charge2_impossible real

theorem multiplier_bound (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {T n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (tbig : 100≤T) (zero : ∀ (G Y : ℕ) (P : Finset ℕ), 2^T≤Y → (2^T+1)*G=2^T*Y+1 →
    (∀p∈P,p.Prime ∧ 3<p) → (∃v:ℕ,Y=2^v) → G*(∏p∈P,(p+1))=Y*(∏p∈P,p) → False)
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
  obtain ⟨P,pr,balance⟩:=stripped perfect rep seven
  change (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) at balance
  have raw : (2^a+1)*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by
    have pow : (2:ℕ)^(a+1)=256*2^(a-7) := by
      calc 2^(a+1)=2^(8+(a-7)) := by congr 1; omega
           _=256*2^(a-7) := by rw [pow_add]; norm_num
    rw [pow] at balance
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<256)
    linear_combination balance
  have fdiv : 2^T+1∣2^a+1 := by
    have odd : Odd (2*m+1) := ⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow (2^T) 1
    simpa only [one_pow,←pow_mul,←hm] using d
  obtain ⟨G,fac⟩:=fdiv
  have eqFG : (2^T+1)*G*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by rw [←fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P (2^T+1) G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2^u*3^h)*G ≤ 2^(a-7)*3^5 := (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized hh tbig greater.le fac.symm fl upper
  have compnorm : a-7-u + level (5-h)=a-T := by have := (levels hh).2.2; omega
  obtain ⟨gp,fl,fu,gl,gu⟩ := source_errors tbig greater.le fac.symm
  have ex (h u t F : ℕ) (S : Finset ℕ) (choice : h=1 ∨ h=2) (norm : u+level h=t)
      (pos : 0<F) (lo : (2:ℚ)^t≤(1+1/(2:ℚ)^100)*F) (hi : (F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^t)
      (sp:∀p∈S,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
      (e:F*(∏q∈S,(q+1))=2^u*3^h*(∏q∈S,q)) : False := by
    apply unfeasible h t F S choice pos lo hi sp
    rw [←norm,pow_add]
    change F*2^(level h)*(∏q∈S,(q+1))=2^u*2^(level h)*3^h*(∏q∈S,q)
    linear_combination 2^(level h)*e
  have lf := fun ch => ex h u T (2^T+1) L ch norm (by positivity) (by exact_mod_cast fl) (by exact_mod_cast fu) (fun p hp=>pr p (lp hp)) left
  have rf := fun ch => ex (5-h) (a-7-u) (a-T) G R ch compnorm gp gl gu (fun p hp=>pr p (rp hp)) right
  have hzero (hz:h=0) : False := by
    subst h
    have ll : level 0=0 := by decide
    rw [ll,Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
    omega
  have hfiv (hh5:h=5) : False := by
    subst h
    have l0 : level (5-5)=0 := by decide
    rw [l0,Nat.add_zero] at compnorm
    simp only [Nat.sub_self,pow_zero,mul_one,compnorm] at right
    have twoT : T≤a-T := by omega
    have ff : (2^T+1)*G=2^T*2^(a-T)+1 := by rw [←pow_add,show T+(a-T)=a by omega]; exact fac.symm
    exact zero G _ R (Nat.pow_le_pow_right (by decide) twoT) ff
        (fun p hp=>⟨(pr p (rp hp)).1,(pr p (rp hp)).2.1⟩) ⟨_,rfl⟩ right
  interval_cases h
  · exact hzero rfl
  · exact lf (by decide)
  · exact lf (by decide)
  · exact rf (by decide)
  · exact rf (by decide)
  · exact hfiv rfl

theorem multiple_residue {a T k : ℕ} (pos:0<T) (odd:Odd k) (fact:a=T*k) : a%(2*T)=T := by
  obtain ⟨j,hj⟩:=odd
  rw [fact,hj,show T*(2*j+1)=T+(2*T)*j by ring,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem high_power_of_component_tables (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {n : ℕ} (perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (pos:0<padicValNat 2 n) (high:128∣padicValNat 2 n) :
    ∃ r : ℕ,7≤r ∧ padicValNat 2 n=2^r := by
  let a:=padicValNat 2 n
  let r:=a.factorization 2
  have hr : 7≤r := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt pos)).mp high
  let T:=2^r
  have t100 : 100≤T := (by decide : 100≤2^7).trans (Nat.pow_le_pow_right (by decide) hr)
  let k:=a/T
  have fac : a=T*k := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have nd : ¬2∣k := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt pos)
  have od : Odd k := by rw [Nat.odd_iff]; omega
  have bound := multiplier_bound unfeasible perfect rep seven t100
    (fun _ _ _=>no_dyadic_zero (by omega : 0<r) t100 (rfl:T=2^r)) (multiple_residue (by omega) od fac)
  exact ⟨r,hr,Nat.le_antisymm bound (Nat.le_of_dvd pos ⟨k,fac⟩)⟩

theorem odd_prime_of_component_tables (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {n : ℕ} (perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (large:10000≤padicValNat 2 n) (odd:Odd (padicValNat 2 n)) : (padicValNat 2 n).Prime := by
  let a:=padicValNat 2 n
  change a.Prime
  change 10000≤a at large
  by_contra comp
  let p:=a.minFac
  let T:=a/p
  have pp : p.Prime := Nat.minFac_prime (by omega : a≠1)
  have fac : a=T*p := (Nat.div_mul_cancel (Nat.minFac_dvd a)).symm
  have pT : p≤T := by
    have small := Nat.minFac_sq_le_self (by omega : 0<a) comp
    change p^2≤a at small
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    rw [←fac,←pow_two]; exact small
  have t100 : 100≤T := by
    by_contra! low
    have lim := Nat.mul_le_mul (by omega : T≤99) (pT.trans (by omega : T≤99))
    omega
  have oa := Nat.odd_iff.mp odd
  change a%2=1 at oa
  rw [fac,Nat.mul_mod] at oa
  have tmod : T%2=1 := by
    by_contra! bad
    have e : T%2=0 := by omega
    simp [e] at oa
  have pmod : p%2=1 := by rw [tmod,one_mul,Nat.mod_mod] at oa; exact oa
  have com : ¬(T+1).Prime := by
    intro hp
    have d:2∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d
    omega
  have upper := multiplier_bound unfeasible perfect rep seven t100
    (fun _ _ _=>no_zero_complement (by omega) com) (multiple_residue (by omega) (Nat.odd_iff.mpr pmod) fac)
  change a≤T at upper
  have bigger := Nat.mul_le_mul_left T pp.two_le
  omega

/-- Every positive exponent divisible by 128 is a pure power of two. -/
theorem high_power {n : ℕ} (perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (pos:0<padicValNat 2 n) (high:128∣padicValNat 2 n) :
    ∃ r : ℕ,7≤r ∧ padicValNat 2 n=2^r :=
  high_power_of_component_tables component_input perfect rep seven pos high

/-- Every odd exponent at least 10000 is prime. -/
theorem odd_large_prime {n : ℕ} (perfect:Erdos1052.IsUnitaryPerfect n)
    (rep:∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (large:10000≤padicValNat 2 n) (odd:Odd (padicValNat 2 n)) : (padicValNat 2 n).Prime :=
  odd_prime_of_component_tables component_input perfect rep seven large odd

end SevenComponents

namespace SevenNorm
open Finset
open scoped BigOperators

private theorem list_prod_mod_three (L : List ℕ) (hL : ∀ q ∈ L, q % 3 = 1) :
    L.prod % 3 = 1 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, Nat.mul_mod, hL a List.mem_cons_self,
      ih (fun q hq => hL q (List.mem_cons_of_mem a hq))]

private theorem exists_prime_dvd_mod_three_eq_two {m : ℕ} (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  have hm0 : m ≠ 0 := by omega
  by_contra hnone
  push Not at hnone
  have hall : ∀ q ∈ m.primeFactorsList, q % 3 = 1 := by
    intro q hq
    have hp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hd : q ∣ m := Nat.dvd_of_mem_primeFactorsList hq
    have hne2 : q % 3 ≠ 2 := hnone q hp hd
    have hne0 : q % 3 ≠ 0 := by
      intro h0
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3q).symm
      rw [hq3] at hd
      have : m % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    omega
  have h1 := list_prod_mod_three m.primeFactorsList hall
  rw [Nat.prod_primeFactorsList hm0] at h1
  omega

private theorem fermat_mod_three {t : ℕ} (ht : 1 ≤ t) :
    (2 ^ (2 ^ t) + 1) % 3 = 2 := by
  have hev : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
  obtain ⟨k, hk⟩ := hev
  rw [hk, pow_mul]
  have h4 : (2 ^ 2) ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  omega

private theorem not_sq_dvd_rhs {t : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ))
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) :
    ¬ (c * c ∣ 2 ^ (2 ^ t + 1) * 243 * ∏ p ∈ Q, p) := by
  intro hd
  have hcop2 : Nat.Coprime (c * c) (2 ^ (2 ^ t + 1)) := by
    have h1 : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
    exact (h1.mul_left h1).pow_right _
  have hcop3 : Nat.Coprime (c * c) 243 := by
    have h1 : Nat.Coprime c 3 := (Nat.coprime_primes hc Nat.prime_three).mpr hc3
    have h2 : Nat.Coprime (c * c) (3 ^ 5) := (h1.mul_left h1).pow_right 5
    simpa using h2
  have hd_prod : c * c ∣ ∏ p ∈ Q, p := (hcop2.mul_right hcop3).dvd_of_dvd_mul_left hd
  have hsq : Squarefree (∏ p ∈ Q, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
      (fun p hp => (hQ p hp).1.squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).mpr hne)
  exact hc.ne_one (Nat.isUnit_iff.mp (hsq c hd_prod))

private theorem prime_dvd_rhs_mem {t : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ))
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
    (hd : c ∣ 2 ^ (2 ^ t + 1) * 243 * ∏ p ∈ Q, p) : c ∈ Q := by
  have hcop2 : Nat.Coprime c (2 ^ (2 ^ t + 1)) :=
    ((Nat.coprime_primes hc Nat.prime_two).mpr hc2).pow_right _
  have hcop3 : Nat.Coprime c 243 := by
    have h1 : Nat.Coprime c (3 ^ 5) :=
      ((Nat.coprime_primes hc Nat.prime_three).mpr hc3).pow_right 5
    simpa using h1
  have hprod : c ∣ ∏ p ∈ Q, p := (hcop2.mul_right hcop3).dvd_of_dvd_mul_left hd
  obtain ⟨p, hpQ, hcp⟩ := (hc.prime.dvd_finsetProd_iff _).mp hprod
  have heq : c = p := (Nat.prime_dvd_prime_iff_eq hc (hQ p hpQ).1).mp hcp
  exact heq ▸ hpQ

end SevenNorm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H3_R2.H1 := by
  intro n hn hsole hseven hdvd40 hlarge
  have hpos : 0 < padicValNat 2 n := lt_trans (by positivity) hlarge
  have h128 : 128 ∣ padicValNat 2 n := dvd_trans (by norm_num) hdvd40
  obtain ⟨t, -, hpow⟩ := SevenComponents.high_power hn hsole hseven hpos h128
  have ht128 : 128 ≤ t := by
    by_contra hlt
    push Not at hlt
    have hle : 2 ^ t ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨Q, hQ, bal⟩ := SevenComponents.stripped hn hsole hseven
  rw [hpow] at bal
  obtain ⟨q, hq_prime, hq_dvd, hq_mod3⟩ :=
    SevenNorm.exists_prime_dvd_mod_three_eq_two (SevenNorm.fermat_mod_three (by omega : 1 ≤ t))
  have hfn : q ∣ Nat.fermatNumber t := hq_dvd
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hq_prime hfn
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simp at hk
      exact absurd hk hq_prime.ne_one
    · exact hp
  have hq_ge : 2 ^ 130 + 1 ≤ q := by
    have hpow130 : 2 ^ 130 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_right (2 ^ (t + 2)) hk_pos
    omega
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hqQ : q ∈ Q := by
    apply SevenNorm.prime_dvd_rhs_mem hQ hq_prime hq2 hq3
    rw [← bal]
    exact hq_dvd.trans (dvd_mul_of_dvd_left (dvd_mul_right _ 256) _)
  have hq_not_dvd_succ : ∀ p ∈ Q, ¬ q ∣ p + 1 := by
    intro p hp hqp
    have hd_prod : q ∣ ∏ r ∈ Q, (r + 1) := hqp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hp)
    have hqq : q * q ∣ (2 ^ (2 ^ t) + 1) * 256 * ∏ r ∈ Q, (r + 1) := by
      have h1 : q * q ∣ (2 ^ (2 ^ t) + 1) * ∏ r ∈ Q, (r + 1) := mul_dvd_mul hq_dvd hd_prod
      have h2 : (2 ^ (2 ^ t) + 1) * ∏ r ∈ Q, (r + 1) ∣ (2 ^ (2 ^ t) + 1) * 256 * ∏ r ∈ Q, (r + 1) :=
        ⟨256, by ring⟩
      exact h1.trans h2
    rw [bal] at hqq
    exact SevenNorm.not_sq_dvd_rhs hQ hq_prime hq2 hq3 hqq
  let P : Finset ℕ := Q.erase q
  have hprodQ : ∏ p ∈ Q, (1 + 1 / (p : ℚ)) =
      (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ (2 ^ t)) := by
    have hEqQ : (((2 ^ (2 ^ t) + 1) * 256 * ∏ p ∈ Q, (p + 1) : ℕ) : ℚ) =
        (((2 ^ (2 ^ t + 1) * 243 * ∏ p ∈ Q, p : ℕ) : ℚ)) := by
      exact_mod_cast bal
    push_cast at hEqQ
    have hdenQ : (∏ p ∈ Q, (p : ℚ)) ≠ 0 := by
      refine ne_of_gt (Finset.prod_pos (fun p hp => ?_))
      have := (hQ p hp).2.1
      positivity
    have hsplit : ∏ p ∈ Q, (1 + 1 / (p : ℚ)) =
        (∏ p ∈ Q, ((p : ℚ) + 1)) / (∏ p ∈ Q, (p : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp0 : (p : ℚ) ≠ 0 := by
        have := (hQ p hp).2.1
        positivity
      rw [eq_div_iff hp0, add_mul, one_mul, one_div_mul_cancel hp0]
    have h2t_pos : (0 : ℚ) < (2 : ℚ) ^ (2 ^ t) := by positivity
    have h2t_succ : (2 : ℚ) ^ (2 ^ t + 1) = 2 * (2 : ℚ) ^ (2 ^ t) := by rw [pow_succ']
    rw [hsplit]
    have h1 : (∏ p ∈ Q, ((p : ℚ) + 1)) / (∏ p ∈ Q, (p : ℚ)) =
        ((2 : ℚ) ^ (2 ^ t + 1) * 243) / (((2 : ℚ) ^ (2 ^ t) + 1) * 256) := by
      rw [div_eq_div_iff hdenQ (by positivity)]
      linear_combination hEqQ
    rw [h1, h2t_succ, div_eq_div_iff (by positivity) (by positivity)]
    have hmul2 : (2 : ℚ) ^ (2 ^ t) * (1 / (2 : ℚ) ^ (2 ^ t)) = 1 :=
      mul_one_div_cancel (ne_of_gt h2t_pos)
    linear_combination 486 * hmul2
  have hprodP : ∏ p ∈ P, (1 + 1 / (p : ℚ)) =
      (243 / 128 : ℚ) / ((1 + 1 / (2 : ℚ) ^ (2 ^ t)) * (1 + 1 / (q : ℚ))) := by
    have hmul := Finset.mul_prod_erase Q (fun p => 1 + 1 / (p : ℚ)) hqQ
    change (1 + 1 / (q : ℚ)) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) =
        ∏ p ∈ Q, (1 + 1 / (p : ℚ)) at hmul
    rw [hprodQ] at hmul
    have hqpos : (0 : ℚ) < 1 + 1 / (q : ℚ) := by positivity
    have h2pos : (0 : ℚ) < 1 + 1 / (2 : ℚ) ^ (2 ^ t) := by positivity
    rw [eq_div_iff (mul_ne_zero (ne_of_gt h2pos) (ne_of_gt hqpos))]
    have hmul' : (1 + 1 / (2 : ℚ) ^ (2 ^ t)) * ((1 + 1 / (q : ℚ)) * ∏ p ∈ P, (1 + 1 / (p : ℚ))) =
        (243 / 128 : ℚ) := by
      rw [hmul, mul_div_cancel₀ _ (ne_of_gt h2pos)]
    linear_combination hmul'
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hQ p (Finset.mem_of_mem_erase hp)
  · intro c hc hc2 hc3 p hp hcp
    have hpQ : p ∈ Q := Finset.mem_of_mem_erase hp
    have hcQ : c ∈ Q := by
      apply SevenNorm.prime_dvd_rhs_mem hQ hc hc2 hc3
      rw [← bal]
      exact (hcp.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hpQ)).trans (dvd_mul_left _ _)
    have hcq : c ≠ q := by
      intro heq
      subst heq
      exact hq_not_dvd_succ p hpQ hcp
    exact Finset.mem_erase.mpr ⟨hcq, hcQ⟩
  · intro c hc hc2 hc3 p hp r hr hcp hcr
    by_contra hne
    have hpQ : p ∈ Q := Finset.mem_of_mem_erase hp
    have hrQ : r ∈ Q := Finset.mem_of_mem_erase hr
    have hr_er : r ∈ Q.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hrQ⟩
    have hd2 : (p + 1) * (r + 1) ∣ ∏ s ∈ Q, (s + 1) := by
      rw [← Finset.mul_prod_erase Q (fun s => s + 1) hpQ]
      exact mul_dvd_mul_left (p + 1) (Finset.dvd_prod_of_mem (fun s => s + 1) hr_er)
    have hcc : c * c ∣ 2 ^ (2 ^ t + 1) * 243 * ∏ s ∈ Q, s := by
      rw [← bal]
      exact ((mul_dvd_mul hcp hcr).trans hd2).trans (dvd_mul_left _ _)
    exact SevenNorm.not_sq_dvd_rhs hQ hc hc2 hc3 hcc
  · intro c hc hc2 hc3 p hp hcc
    have hpQ : p ∈ Q := Finset.mem_of_mem_erase hp
    have hcc_rhs : c * c ∣ 2 ^ (2 ^ t + 1) * 243 * ∏ s ∈ Q, s := by
      rw [← bal]
      exact (hcc.trans (Finset.dvd_prod_of_mem (fun s => s + 1) hpQ)).trans (dvd_mul_left _ _)
    exact SevenNorm.not_sq_dvd_rhs hQ hc hc2 hc3 hcc_rhs
  · intro h35
    have h3q : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h36 : 3 ^ 6 ∣ ∏ p ∈ Q, (p + 1) := by
      rw [← Finset.mul_prod_erase Q (fun p => p + 1) hqQ]
      have hmul : 3 * 3 ^ 5 ∣ (q + 1) * ∏ p ∈ P, (p + 1) := mul_dvd_mul h3q h35
      simpa [pow_succ'] using hmul
    have h36_rhs : 3 ^ 6 ∣ 2 ^ (2 ^ t + 1) * 243 * ∏ p ∈ Q, p := by
      rw [← bal]
      exact h36.trans (dvd_mul_left _ _)
    have h3_dvd : 3 ∣ 2 ^ (2 ^ t + 1) * ∏ p ∈ Q, p := by
      have hrew : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (2 ^ t + 1) * ∏ p ∈ Q, p) := by
        have h1 : 3 ^ 6 = 3 ^ 5 * 3 := by norm_num
        have h2 : 2 ^ (2 ^ t + 1) * 243 * ∏ p ∈ Q, p = 3 ^ 5 * (2 ^ (2 ^ t + 1) * ∏ p ∈ Q, p) := by
          ring
        rw [← h1, ← h2]
        exact h36_rhs
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ 5)).mp hrew
    have hcop2 : Nat.Coprime 3 (2 ^ (2 ^ t + 1)) :=
      ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide)).pow_right _
    have hcopQ : Nat.Coprime 3 (∏ p ∈ Q, p) := by
      refine Nat.Coprime.prod_right (fun p hp => ?_)
      have hp' := hQ p hp
      exact (Nat.coprime_primes Nat.prime_three hp'.1).mpr (by have := hp'.2.1; omega)
    have h31 : 3 ∣ 1 := (hcop2.mul_right hcopQ).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 3) h3_dvd
    have hle : 3 ≤ 1 := Nat.le_of_dvd (by decide) h31
    omega
  · rw [hprodP]
    have h2t_ge : 130 ≤ 2 ^ t := by
      have h1 : 130 ≤ 2 ^ 8 := by norm_num
      have h2 : 2 ^ 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2pow_le : (2 : ℚ) ^ 130 ≤ (2 : ℚ) ^ (2 ^ t) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2t_ge
    have hq_le : (2 : ℚ) ^ 130 ≤ (q : ℚ) := by
      exact_mod_cast (show 2 ^ 130 ≤ q by omega)
    have hinv1 : 1 / (2 : ℚ) ^ (2 ^ t) ≤ 1 / (2 : ℚ) ^ 130 :=
      one_div_le_one_div_of_le (by positivity) h2pow_le
    have hinv2 : 1 / (q : ℚ) ≤ 1 / (2 : ℚ) ^ 130 :=
      one_div_le_one_div_of_le (by positivity) hq_le
    have hden_le : (1 + 1 / (2 : ℚ) ^ (2 ^ t)) * (1 + 1 / (q : ℚ)) ≤
        1 + 1 / (2 : ℚ) ^ 128 := by
      have hmul_le : (1 + 1 / (2 : ℚ) ^ (2 ^ t)) * (1 + 1 / (q : ℚ)) ≤
          (1 + 1 / (2 : ℚ) ^ 130) * (1 + 1 / (2 : ℚ) ^ 130) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hnum : (1 + 1 / (2 : ℚ) ^ 130) * (1 + 1 / (2 : ℚ) ^ 130) ≤
          1 + 1 / (2 : ℚ) ^ 128 := by norm_num
      exact hmul_le.trans hnum
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  · rw [hprodP, div_lt_iff₀ (by positivity)]
    have hq_gt1 : (1 : ℚ) < 1 + 1 / (q : ℚ) := by
      have : (0 : ℚ) < 1 / (q : ℚ) := by positivity
      linarith
    have h2_gt1 : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ (2 ^ t) := by
      have : (0 : ℚ) < 1 / (2 : ℚ) ^ (2 ^ t) := by positivity
      linarith
    have hprod_gt1 : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ (2 ^ t)) * (1 + 1 / (q : ℚ)) := by
      nlinarith
    linarith
