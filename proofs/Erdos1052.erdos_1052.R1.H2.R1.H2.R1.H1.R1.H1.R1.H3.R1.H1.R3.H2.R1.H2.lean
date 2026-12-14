import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1

/-!
# The 65537 branch with at most four repeated odd primes

We prove the uniform bound 255 on the exponent of 2. The compulsory
simple primes already account for most of the unitary abundancy. The
remaining simple primes form a divisor forest: a simple prime divides at
most one shift. A branch above a vertex t can double to 2t-1 or must
reach at least 8t-1. Screening the first two such doublings bounds the
contribution of each terminal.

The odd part of a terminal shift is either supported on the repeated primes
or uses distinct available compulsory children. For smooth terminals we
separate powers of two, a single repeated prime, and products of at least
two repeated primes. Finite integer certificates and geometric tails bound
the first two contributions. An Euler-product bound controls the third.
The final comparison contradicts unitary perfection for every allowed
number of repeated primes when the exponent of 2 is at least 256.

The proof uses the merged divisor-forest and smooth-reciprocal estimates
from the common parent reductions, including PRs 50131 and its ancestors.
All numerical comparisons below are verified by Lean's kernel.
-/

/- The divisor forest and exact rational abundancy of the simple odd components. -/

namespace ForestPhysical

open Finset

theorem classify {n p : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (hpn : p∈n.primeFactors) (odd : p≠2) : p∈P ∨ p∈S := by
  by_cases one : n.factorization p=1
  · exact Or.inl ((hp p).mpr ⟨hpn,odd,one⟩)
  · have pr := Nat.prime_of_mem_primeFactors hpn
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
    exact Or.inr ((hs p).mpr ⟨pr,odd,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

theorem ledger {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (odd : r≠2) :
    (∑ u ∈ n.primeFactors, (1+u^n.factorization u).factorization r) = n.factorization r := by
  have no : ¬r∣2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  have eqn := congrArg (fun x : ℕ => x.factorization r)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun q _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no,zero_add] at eqn
  exact eqn

theorem closure {n : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    {p c : ℕ} (pp : p∈P) (pr : c.Prime) (odd : c≠2) (dv : c∣p+1) : c∈P ∨ c∈S := by
  obtain ⟨pm,_,one⟩ := (hp p).mp pp
  have g := ledger hn pr odd
  have le := Finset.single_le_sum (f:=fun u : ℕ => (1+u^n.factorization u).factorization c)
    (fun _ _ => Nat.zero_le _) pm
  have pos := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  change 0 < (p+1).factorization c at pos
  rw [one,pow_one,add_comm 1,g] at le
  exact classify hn hs hp (Nat.mem_primeFactors.mpr ⟨pr,
    Nat.dvd_of_factorization_pos ((pos.trans_le le).ne'),hn.2.ne'⟩) odd

theorem squarefree {n : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    {p c : ℕ} (pp : p∈P) (cc : c∈P) : ¬ c^2∣p+1 := by
  obtain ⟨pm,_,one⟩ := (hp p).mp pp
  obtain ⟨cm,odd,cone⟩ := (hp c).mp cc
  have pr := Nat.prime_of_mem_primeFactors cm
  have le := Finset.single_le_sum (f:=fun u : ℕ => (1+u^n.factorization u).factorization c)
    (fun _ _ => Nat.zero_le _) pm
  rw [one,pow_one,add_comm 1,ledger hn pr odd,cone] at le
  intro dv
  have big : 2 ≤ (p+1).factorization c := (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp dv
  omega

theorem external {n : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    {p c u : ℕ} (pp : p∈P) (cc : c∈P) (um : u∈n.primeFactors) (ne : u≠p)
    (du : c∣1+u^n.factorization u) : ¬ c∣p+1 := by
  intro dp
  obtain ⟨pm,_,one⟩ := (hp p).mp pp
  obtain ⟨cm,odd,cone⟩ := (hp c).mp cc
  have pr := Nat.prime_of_mem_primeFactors cm
  let f := fun q : ℕ => (1+q^n.factorization q).factorization c
  have pu : 0 < f u := pr.factorization_pos_of_dvd (by positivity) du
  have pp' : 0 < f p := by
    simpa [f,one,add_comm] using pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) dp
  have le := Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨ne,um⟩ : u∈n.primeFactors.erase p)
  have h : ∑ q ∈ n.primeFactors,f q = 1 := (ledger hn pr odd).trans cone
  rw [←Finset.add_sum_erase _ _ pm] at h
  omega

theorem unique_incoming {n : ℕ} {P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    {p q c : ℕ} (pp : p∈P) (qq : q∈P) (cc : c∈P) (dp : c∣p+1) (dq : c∣q+1) : p=q := by
  by_contra h
  obtain ⟨qm,_,one⟩ := (hp q).mp qq
  exact external hn hp pp cc qm (Ne.symm h) (by simpa [one,add_comm] using dq) dp

theorem gain_identity {n : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (two : 2∈n.primeFactors) :
    (1+1/(2:ℚ)^n.factorization 2)*(∏ z ∈ S,(1+1/(z:ℚ)^n.factorization z))*
      (∏ p ∈ P,(1+1/(p:ℚ))) = 2 := by
  classical
  let f := fun p : ℕ => 1+1/(p:ℚ)^n.factorization p
  have npos : (n:ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  have whole : (∏ p ∈ n.primeFactors, f p) = 2 := by
    have numerator := congrArg (Nat.cast : ℕ → ℚ)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    have denominator := congrArg (Nat.cast : ℕ → ℚ)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne')
    push_cast at numerator denominator
    calc
      _ = (∏ p ∈ n.primeFactors,(1+(p:ℚ)^n.factorization p)) /
            (∏ p ∈ n.primeFactors,(p:ℚ)^n.factorization p) := by
        rw [←Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro p pm
        have pos : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors pm).ne_zero
        dsimp [f]
        field_simp [pos]
        ring
      _ = 2 := by rw [numerator,denominator]; field_simp
  have smem {z : ℕ} (hz : z∈S) : z∈n.primeFactors := by
    obtain ⟨pr,_,dv⟩ := (hs z).mp hz
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self z (by decide : 2≠0)).trans dv,hn.2.ne'⟩
  have dis : Disjoint S P := Finset.disjoint_left.mpr (fun z hS hP => by
    obtain ⟨pr,_,dv⟩ := (hs z).mp hS
    have := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp dv
    have := ((hp z).mp hP).2.2
    omega)
  have ns : 2∉S := fun h => ((hs 2).mp h).2.1 rfl
  have np : 2∉P := fun h => ((hp 2).mp h).2.1 rfl
  have eqn : n.primeFactors = insert 2 (S ∪ P) := by
    ext p
    simp only [mem_insert,mem_union]
    constructor
    · intro pm
      by_cases b : p=2
      · exact Or.inl b
      · exact Or.inr (classify hn hs hp pm b).symm
    · rintro (rfl|h|h)
      · exact two
      · exact smem h
      · exact ((hp p).mp h).1
  have pprod : (∏ p ∈ P,f p) = ∏ p ∈ P,(1+1/(p:ℚ)) :=
    prod_congr rfl fun p pm => by simp [f,((hp p).mp pm).2.2]
  rw [eqn,prod_insert (by simp [ns,np]),prod_union dis,pprod,←mul_assoc] at whole
  exact whole

end ForestPhysical

/- Bounds on the nonlinear odd parts of terminal shifts. -/
namespace ThirteenSmooth
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7

def sigma (S : Finset ℕ) : ℚ := ∑ r ∈ S, 1/(r:ℚ)

lemma product_lower (S : Finset ℕ) (x : ℕ → ℚ)
    (lo : ∀ r ∈ S, 0 ≤ x r) (hi : ∀ r ∈ S, x r ≤ 1) :
    1-(∑ r ∈ S,x r) ≤ ∏ r ∈ S,(1-x r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S fresh ih =>
    have h := ih (fun z hz => lo z (mem_insert_of_mem hz))
      (fun z hz => hi z (mem_insert_of_mem hz))
    have rlo := lo r (mem_insert_self _ _)
    have rhi := hi r (mem_insert_self _ _)
    have su : 0 ≤ ∑ z ∈ S,x z := sum_nonneg fun z hz => lo z (mem_insert_of_mem hz)
    rw [sum_insert fresh,prod_insert fresh]
    have mul := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr rhi)
    nlinarith [mul_nonneg rlo su]

lemma sigma_bound {S : Finset ℕ} (pr : ∀ z∈S,z.Prime)
    (cardmin : ∀ z∈S,S.card+3≤z)
    (rate : (∏ z ∈ S,((z:ℚ)+1)/(z-2-S.card)) ≤ 2101/2097) :
    sigma S ≤ 4/(2097*((S.card:ℚ)+3)) := by
  have e := KernelRestriction.euler_bound cardmin rate
  have smooth := smooth_recip S pr (insert 1 S) (fun u hu => by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨one_ne_zero,fun r hr d => (hr.not_dvd_one d).elim⟩
    · exact ⟨(pr u hu).ne_zero,fun r hr d => ((Nat.prime_dvd_prime_iff_eq hr (pr u hu)).mp d).symm ▸ hu⟩)
  have one : 1∉S := fun h => Nat.not_prime_one (pr 1 h)
  rw [sum_insert one] at smooth
  norm_num only [Nat.cast_one,div_one] at smooth
  unfold sigma
  linarith

lemma nonlinear {S U : Finset ℕ} (pr : ∀ r∈S,r.Prime)
    (valid : ∀ u∈U,u≠0 ∧ u≠1 ∧ u∉S ∧ ∀ r,r.Prime → r∣u → r∈S)
    (small : sigma S<1) :
    (∑ u∈U,1/(u:ℚ)) ≤ (sigma S)^2/(1-sigma S) := by
  have dis : Disjoint S U := disjoint_left.mpr fun {_} hS hU => (valid _ hU).2.2.1 hS
  have one : 1∉S∪U := by
    intro h
    rcases mem_union.mp h with hs|hu
    · exact Nat.not_prime_one (pr _ hs)
    · exact (valid _ hu).2.1 rfl
  have e := smooth_recip S pr (insert 1 (S∪U)) (fun u hu => by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨one_ne_zero,fun r hr d => (hr.not_dvd_one d).elim⟩
    rcases mem_union.mp hu with hs|hu
    · exact ⟨(pr u hs).ne_zero,fun r hr d => ((Nat.prime_dvd_prime_iff_eq hr (pr u hs)).mp d).symm ▸ hs⟩
    · exact ⟨(valid _ hu).1,(valid _ hu).2.2.2⟩)
  rw [sum_insert one,sum_union dis] at e
  norm_num only [Nat.cast_one,div_one] at e
  have unit (r : ℕ) (hr : r∈S) : (1:ℚ)<r := by exact_mod_cast (pr r hr).one_lt
  have g := product_lower S (fun r : ℕ => 1/(r:ℚ)) (fun _ _ => by positivity)
    (fun r hr => (div_le_one (by linarith [unit r hr])).mpr (unit r hr).le)
  have id : (∏ r∈S,(r:ℚ)/(r-1)) = 1/(∏ r∈S,(1-1/(r:ℚ))) := by
    rw [one_div,←prod_inv_distrib]
    apply prod_congr rfl
    intro r hr
    have h := unit r hr
    field_simp
  change 1-sigma S ≤ _ at g
  have inv := one_div_le_one_div_of_le (sub_pos.mpr small) g
  rw [id] at e
  change 1+(sigma S+_) ≤ _ at e
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  have b := (le_div_iff₀ (sub_pos.mpr small)).mp (e.trans inv)
  nlinarith only [b]

end ThirteenSmooth

namespace ThirteenDyadic
open Finset

def trunc (possible : ℕ → Bool) (f : ℕ → ℚ) (K u : ℕ) : ℚ :=
  (∑ j ∈ range K, if possible (2^(j+1)*u-1) then
    f (2^(j+1)*u-1)/((2:ℚ)^(j+1)*(u:ℚ)) else 0) + 2/((2:ℚ)^K*(u:ℚ))

def expTwo (t : ℕ) := (t+1).factorization 2
def part (t : ℕ) := (t+1)/2^(expTwo t)

lemma split (t : ℕ) : 2^(expTwo t)*part t = t+1 := by
  exact Nat.mul_div_cancel' (Nat.ordProj_dvd (t+1) 2)

lemma part_pos (t : ℕ) : 0<part t := by
  have := split t
  by_contra! h
  rw [show part t=0 by omega,mul_zero] at this
  omega

lemma exp_pos {t : ℕ} (even : 2∣t+1) : 0<expTwo t :=
  Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) even

lemma dyadic_tail (I : Finset ℕ) (K : ℕ) (late : ∀ i ∈ I, K < i) :
    (∑ i∈I,1/(2:ℚ)^i) ≤ 1/(2:ℚ)^K := by
  classical
  have interval (d : ℕ) :
      (∑ j∈range d,1/(2:ℚ)^(K+1+j)) = 1/(2:ℚ)^K-1/(2:ℚ)^(K+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ,ih,show K+1+d=K+d+1 by omega,Nat.add_succ,pow_succ]
      ring
  let N := I.sup id + 1
  have sub : I ⊆ (range N).image (fun j => K+1+j) := by
    intro i hi
    refine mem_image.mpr ⟨i-(K+1),mem_range.mpr ?_,by have := late i hi; omega⟩
    have le : i ≤ I.sup id := le_sup (f:=id) hi
    dsimp [N]
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => 1/(2:ℚ)^i) sub (by intros; positivity)
  rw [sum_image (by intro a ha b hb e; simpa using e),interval] at h
  linarith [show (0:ℚ)≤1/(2:ℚ)^(K+N) by positivity]

lemma full_fibre (I : Finset ℕ) (u : ℕ) (hu : 0<u) (f : ℕ → ℚ)
    (pos : ∀ i ∈ I, 0 < i) (cap : ∀ i∈I,f (2^i*u-1)≤2) :
    (∑ i∈I,f (2^i*u-1)/((2:ℚ)^i*u)) ≤ 2/(u:ℚ) := by
  have ur : (0:ℚ)<u := by exact_mod_cast hu
  have cmp := sum_le_sum (s:=I) (f:=fun i => f (2^i*u-1)/((2:ℚ)^i*u))
    (g:=fun i => (2/(u:ℚ))*(1/(2:ℚ)^i)) (fun i hi => by
      rw [show 2/(u:ℚ)*(1/(2:ℚ)^i)=2/((2:ℚ)^i*u) by ring]
      exact div_le_div_of_nonneg_right (cap i hi) (by positivity))
  rw [←mul_sum] at cmp
  have d := dyadic_tail I 0 pos
  rw [pow_zero,div_one] at d
  exact cmp.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left d (by positivity : (0:ℚ)≤2/u))

lemma trunc_fibre (I : Finset ℕ) (K u : ℕ) (hu : 0<u) (poss : ℕ → Bool) (f : ℕ → ℚ)
    (pos : ∀ i ∈ I, 0 < i) (yes : ∀ i∈I,poss (2^i*u-1)=true)
    (non : ∀ p,0≤f p) (cap : ∀ i∈I,f (2^i*u-1)≤2) :
    (∑ i∈I,f (2^i*u-1)/((2:ℚ)^i*u)) ≤ trunc poss f K u := by
  classical
  let L := I.filter (fun i => i≤K)
  let H := I.filter (fun i => ¬i≤K)
  let w := fun i : ℕ => f (2^i*u-1)/((2:ℚ)^i*u)
  let v := fun j : ℕ => if poss (2^(j+1)*u-1) then w (j+1) else 0
  have ur : (0:ℚ)<u := by exact_mod_cast hu
  have head : (∑ i∈L,w i) ≤ ∑ j∈range K,v j := by
    have sub : L.image (fun i => i-1) ⊆ range K := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨im,le⟩ := mem_filter.mp hi
      exact mem_range.mpr (by have := pos i im; omega)
    have bound := sum_le_sum_of_subset_of_nonneg (f:=v) sub (by
      intro j _ _
      dsimp [v,w]
      split_ifs
      · exact div_nonneg (non _) (by positivity)
      · rfl)
    rw [sum_image (by
      intro i hi j hj he
      have pi := pos i (mem_filter.mp hi).1
      have pj := pos j (mem_filter.mp hj).1
      change i-1=j-1 at he
      omega)] at bound
    calc
      _ = ∑ i∈L,v (i-1) := sum_congr rfl (fun i hi => by
        have im := (mem_filter.mp hi).1
        have eq : i-1+1=i := by have := pos i im; omega
        simp [v,eq,yes i im])
      _ ≤ _ := bound
  have tail : (∑ i∈H,w i) ≤ 2/((2:ℚ)^K*u) := by
    have b := sum_le_sum (s:=H) (f:=w) (g:=fun i => (2/(u:ℚ))*(1/(2:ℚ)^i)) (fun i hi => by
      rw [show 2/(u:ℚ)*(1/(2:ℚ)^i)=2/((2:ℚ)^i*u) by ring]
      exact div_le_div_of_nonneg_right (cap i (mem_filter.mp hi).1) (by positivity))
    rw [←mul_sum] at b
    have geom := dyadic_tail H K (fun i hi => Nat.lt_of_not_ge (mem_filter.mp hi).2)
    exact b.trans ((mul_le_mul_of_nonneg_left geom (by positivity : 0≤(2:ℚ)/u)).trans_eq (by ring))
  have splitSum := I.sum_filter_add_sum_filter_not (fun i => i≤K) w
  change (∑ i∈I,w i) ≤ (∑ j∈range K,v j)+_
  rw [←splitSum]
  exact add_le_add head tail

end ThirteenDyadic

-- Used after ThirteenDyadic and ThirteenSmooth in the submission.
namespace ThirteenPure
open Finset ThirteenDyadic

theorem fibre {T : Finset ℕ} (u : ℕ) (f : ℕ → ℚ) :
    (∑ t ∈ T.filter (fun t => part t=u),f t/((t:ℚ)+1)) =
    ∑ k ∈ (T.filter (fun t => part t=u)).image expTwo,
      f (2^k*u-1)/((2:ℚ)^k*u) := by
  let F := T.filter (fun t => part t=u)
  have h (t : ℕ) (ht : t∈F) : 2^(expTwo t)*u=t+1 := by
    rw [←(mem_filter.mp ht).2,split]
  rw [sum_image (by
    intro p hp q hq eq
    have p1 := h p hp
    have q1 := h q hq
    rw [eq] at p1
    omega)]
  apply sum_congr rfl
  intro p hp
  have e := h p hp
  have cast : (2:ℚ)^(expTwo p)*u=(p:ℚ)+1 := by exact_mod_cast e
  rw [e,cast,Nat.add_sub_cancel]

theorem budget {T S : Finset ℕ} (possible : ℕ → Bool) (f : ℕ → ℚ) (J K : ℕ)
    (pr : ∀ r∈S,r.Prime)
    (even : ∀ t∈T,2∣t+1)
    (hit : ∀ t∈T,possible t=true)
    (smooth : ∀ t∈T,∀ r,r.Prime → r≠2 → r∣t+1 → r∈S)
    (non : ∀ t,0≤f t) (maxf : ∀ t,f t≤2)
    (ss : ThirteenSmooth.sigma S<1) :
    (∑ t∈T,f t/((t:ℚ)+1)) ≤
      trunc possible f J 1 + (∑ r∈S,trunc possible f K r)
        + 2*(ThirteenSmooth.sigma S)^2/(1-ThirteenSmooth.sigma S) := by
  classical
  let O := (T.image part).filter (fun u => u≠1 ∧ u∉S)
  let A := insert 1 (S∪O)
  let h := fun u : ℕ => ∑ t ∈ T.filter (fun t => part t=u),f t/((t:ℚ)+1)
  let I := fun u : ℕ => (T.filter (fun t => part t=u)).image expTwo
  have geom (u L : ℕ) (hu : 0<u) : h u ≤ trunc possible f L u := by
    dsimp [h]
    rw [fibre]
    apply trunc_fibre _ _ _ hu _ _ _ _ non (fun _ _ => maxf _)
    · intro k hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      exact exp_pos (even p (mem_filter.mp hp).1)
    · intro k hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      rw [←(mem_filter.mp hp).2,split,Nat.add_sub_cancel]
      exact hit p (mem_filter.mp hp).1
  have g2 (u : ℕ) (hu : 0<u) : h u ≤ 2/(u:ℚ) := by
    dsimp [h]
    rw [fibre]
    apply full_fibre _ _ hu _ _ (fun _ _ => maxf _)
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact exp_pos (even p (mem_filter.mp hp).1)
  have valid (u : ℕ) (hu : u∈O) : u≠0 ∧ u≠1 ∧ u∉S ∧
      ∀ r,r.Prime → r∣u → r∈S := by
    obtain ⟨im,h1,hS⟩ := mem_filter.mp hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp im
    refine ⟨(part_pos p).ne',h1,hS,?_⟩
    intro r rp d
    have odd : r≠2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero _) d
    exact smooth p hp r rp odd (d.trans (Nat.ordCompl_dvd (p+1) 2))
  have maps (t : ℕ) (ht : t∈T) : part t∈A := by
    by_cases one : part t=1
    · simp [A,one]
    by_cases member : part t∈S
    · exact mem_insert_of_mem (mem_union_left _ member)
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr
        ⟨mem_image_of_mem _ ht,one,member⟩))
  have splitSum : ∑ u∈A,h u = ∑ t∈T,f t/((t:ℚ)+1) :=
    sum_fiberwise_of_maps_to maps _
  have dis : Disjoint S O := disjoint_left.mpr fun {_} hs ho => (valid _ ho).2.2.1 hs
  have one : 1∉S∪O := fun h => (mem_union.mp h).elim (fun hs => Nat.not_prime_one (pr _ hs))
    (fun ho => (valid _ ho).2.1 rfl)
  have a := geom 1 J (by decide)
  have b := sum_le_sum (s:=S) fun r hr => geom r K (pr r hr).pos
  have c := sum_le_sum (s:=O) fun u hu => g2 u (Nat.pos_of_ne_zero (valid u hu).1)
  have tail := ThirteenSmooth.nonlinear pr valid ss
  have twice := mul_le_mul_of_nonneg_left tail (by norm_num : (0:ℚ)≤2)
  have calcTail : (∑ u∈O,2/(u:ℚ)) ≤ 2*(ThirteenSmooth.sigma S)^2/(1-ThirteenSmooth.sigma S) := by
    simpa only [mul_sum,←mul_div_assoc,mul_one] using twice
  rw [←splitSum,show A=insert 1 (S∪O) from rfl,sum_insert one,sum_union dis]
  linarith only [a,b,c,calcTail]

end ThirteenPure

namespace ThirteenRates

def possible (t : ℕ) : Bool :=
  decide (1899≤t ∧ t%3=1 ∧ t≠7927 ∧ t≠8191 ∧ t.Coprime (Nat.factorial 211))

theorem possible_of {t : ℕ} (prime : t.Prime) (large : 1899≤t)
    (res : t%3=1) (h₁ : t≠7927) (h₂ : t≠8191) : possible t=true := by
  apply decide_eq_true
  refine ⟨large,res,h₁,h₂,prime.coprime_iff_not_dvd.mpr ?_⟩
  intro h
  have := (prime.dvd_factorial.mp h)
  omega

theorem possible_mod {t : ℕ} (ok : possible t=true) : t%3=1 :=
  (of_decide_eq_true ok).2.1

end ThirteenRates

/- Rational path bounds with a finite screen for consecutive doubling edges. -/

namespace ThirteenForest
open Finset

/-- A bound for a chain above a terminal, normalized by its shifted prime. -/
def coeff (possible : ℕ → Bool) : ℕ → ℕ → ℚ
  | 0, _ => 2
  | d + 1, t =>
    if possible (2*t-1) then 1 + coeff possible d (2*t-1)/2 else 5/4

theorem coeff_bounds (possible : ℕ → Bool) (d t : ℕ) :
    5/4 ≤ coeff possible d t ∧ coeff possible d t ≤ 2 := by
  induction d generalizing t with
  | zero => norm_num [coeff]
  | succ d ih =>
    have := ih (2*t-1)
    simp only [coeff]
    split <;> constructor <;> linarith

theorem coeff_succ_le (possible : ℕ → Bool) (d t : ℕ) :
    coeff possible (d+1) t ≤ coeff possible d t := by
  induction d generalizing t with
  | zero => exact (coeff_bounds possible 1 t).2
  | succ d ih =>
    have h := ih (2*t-1)
    simp only [coeff] at h ⊢
    split <;> linarith

theorem edge_gap {c p : ℕ} (pc : c.Prime) (oc : c ≠ 2) (pp : p.Prime) (op : p ≠ 2)
    (mc : c%3=1) (mp : p%3=1) (dvd : c ∣ p+1) : p+1=2*c ∨ 8*c ≤ p+1 := by
  obtain ⟨k,hk⟩ := dvd
  have cp := pc.odd_of_ne_two oc
  have qp := pp.odd_of_ne_two op
  have hc2 := Nat.odd_iff.mp cp
  have pp2 := Nat.odd_iff.mp qp
  have hp2 : (p+1)%2=0 := by omega
  have hp3 : (p+1)%3=2 := by omega
  rw [hk,Nat.mul_mod,hc2,one_mul,Nat.mod_mod] at hp2
  rw [hk,Nat.mul_mod,mc,one_mul,Nat.mod_mod] at hp3
  by_cases h : k=2
  · simp [hk,h,Nat.mul_comm]
  · right
    rw [hk,Nat.mul_comm 8]
    exact Nat.mul_le_mul_left c (by omega)

private theorem coeff_edge {possible : ℕ → Bool} {d c p : ℕ} (cm : 2≤c)
    (ok : possible p = true) (gap : p+1=2*c ∨ 8*c≤p+1) :
    (c:ℚ)*coeff possible d p ≤ (coeff possible d c - 1)*((p:ℚ)+1) := by
  have pb := coeff_bounds possible d p
  have cb := coeff_bounds possible d c
  rcases gap with near | far
  · have pc : 2*c-1=p := by omega
    have near' : (p:ℚ)+1=2*c := by exact_mod_cast near
    rw [near']
    have b : coeff possible d p ≤ 2 * (coeff possible d c-1) := by
      cases d with
      | zero => norm_num [coeff]
      | succ d =>
        have mono := coeff_succ_le possible d p
        conv_rhs => rw [coeff,pc,if_pos ok]
        linarith
    calc
      _ ≤ c * (2 * (coeff possible d c-1)) := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg c)
      _ = _ := by ring
  · have far' : 8*(c:ℚ)≤p+1 := by exact_mod_cast far
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) c) (sub_nonneg.mpr pb.2),
      mul_nonneg (sub_nonneg.mpr cb.1) (show (0:ℚ)≤p+1 by positivity)]

private theorem product_lower (T : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ t∈T, 0≤f t ∧ f t≤1) : 1-∑t∈T,f t ≤ ∏t∈T,(1-f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t T ht ih =>
    have ht' := hf t (mem_insert_self _ _)
    have hT (x) (hx : x ∈ T) := hf x (mem_insert_of_mem hx)
    have hsum : 0 ≤ ∑ x∈T,f x := sum_nonneg fun x hx => (hT x hx).1
    rw [sum_insert ht,prod_insert ht]
    calc
      _ ≤ (1-f t)*(1-∑x∈T,f x) := by nlinarith [mul_nonneg ht'.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hT) (by linarith)

/-- Select one nonmandatory child at every internal vertex. A simple prime
can be used by only one parent. The product over nonmandatory primes is thus
controlled by the terminal deficits, retaining the tested doubling steps. -/
theorem deficit_bound (U : Finset ℕ) (possible : ℕ → Bool) (d : ℕ)
    (members : ∀p∈U,p.Prime ∧ p≠2 ∧ p%3=1 ∧ possible p=true)
    (uniq : ∀p∈U,∀q∈U,∀c∈U,c∣p+1 → c∣q+1 → p=q) :
    1-(∏p∈U, (p:ℚ)/(p+1)) ≤
      ∑t∈U.filter (fun t => ∀c∈U,¬c∣t+1),coeff possible d t / ((t:ℚ)+1) := by
  classical
  let T := U.filter (fun t => ∀c∈U,¬c∣t+1)
  let f := fun t : ℕ => coeff possible d t / ((t:ℚ)+1)
  let B := fun t : ℕ => ((t:ℚ)+1) / ((t:ℚ)+1-coeff possible d t)
  let g := fun t : ℕ => if h : ∃ c∈U,c∣t+1 then h.choose else 0
  have nz : 0∉U := fun h => (members 0 h).1.ne_zero rfl
  have hit (t) : g t∈U ↔ ∃ c∈U,c∣t+1 := by
    dsimp only [g]
    split_ifs with h
    · exact iff_of_true h.choose_spec.1 h
    · exact iff_of_false nz h
  have divides (t) (m : g t∈U) : g t∣t+1 := by
    have h := (hit t).mp m
    simpa only [g,dif_pos h] using h.choose_spec.2
  have gap (t) (m : t∈U) (h : g t∈U) := edge_gap (members _ h).1 (members _ h).2.1
    (members _ m).1 (members _ m).2.1 (members _ h).2.2.1 (members _ m).2.2.1 (divides t h)
  have leaves : U.filter (fun t => g t∉U)=T := by
    ext t
    simp only [T,mem_filter,hit,not_exists,not_and]
  have pos (t) (m : t∈U) : (0:ℚ)<(t:ℚ)+1-coeff possible d t := by
    have : (2:ℚ)≤t := by exact_mod_cast (members t m).1.two_le
    linarith [(coeff_bounds possible d t).2]
  have gain (t) (m : t∈U) : 1+1/(t:ℚ)=((t:ℚ)+1)/t := by
    have h : (t:ℚ)≠0 := by exact_mod_cast (members t m).1.ne_zero
    field_simp
  have path : (∏t∈U,(1+1/(t:ℚ))) ≤ ∏t∈T,B t := by
    rw [←leaves]
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1.path_bound g B U.card U rfl
      (fun t m => (members t m).1.pos)
    · intro t m h
      have e := gap t m h
      have := (members _ h).1.two_le
      omega
    · intro t m u h c e
      exact uniq t m u h (g t) c (divides t c) (e ▸ divides u (e ▸ c))
    · intro t m
      rw [gain t m]
      dsimp only [B]
      apply div_le_div_of_nonneg_left (by positivity) (pos t m)
      linarith [(coeff_bounds possible d t).1]
    · intro t m h
      have ht := coeff_edge (d:=d) (members _ h).1.two_le (members _ m).2.2.2 (gap t m h)
      have cg : (0:ℚ)<g t := by exact_mod_cast (members _ h).1.pos
      rw [gain _ h]
      dsimp only [B]
      calc
        _ = ((g t:ℚ)+1) * (((t:ℚ)+1)/((g t:ℚ)*((t:ℚ)+1-coeff possible d t))) := by
          rw [div_mul_div_comm,mul_div_assoc]
        _ ≤ ((g t:ℚ)+1) * (1/((g t:ℚ)+1-coeff possible d (g t))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply (div_le_div_iff₀ (mul_pos cg (pos t m)) (pos _ h)).mpr
          linarith only [ht]
        _ = _ := by ring
  have pT : T⊆U := filter_subset ..
  have weights (t) (m : t∈T) : 0≤f t ∧ f t≤1 := by
    dsimp only [f]
    refine ⟨div_nonneg (by linarith [(coeff_bounds possible d t).1]) (by positivity),?_⟩
    apply (div_le_one (by positivity)).mpr
    linarith [pos t (pT m)]
  have inv := one_div_le_one_div_of_le (show (0:ℚ)<∏t∈U,(1+1/(t:ℚ)) from
    prod_pos fun _ _ => by positivity) path
  simp only [one_div,←Finset.prod_inv_distrib] at inv
  have left : (∏t∈T,(B t)⁻¹) = ∏t∈T,(1-f t) := by
    apply prod_congr rfl
    intro t m
    dsimp only [B,f]
    rw [inv_div]
    field_simp
  have right : (∏t∈U,(1+(t:ℚ)⁻¹)⁻¹) = ∏t∈U,(t:ℚ)/(t+1) := by
    apply prod_congr rfl
    intro t m
    simpa only [one_div,inv_div] using congrArg Inv.inv (gain t m)
  rw [left,right] at inv
  have lower := (product_lower T f weights).trans inv
  change 1-_ ≤ ∑t∈T,f t
  linarith

end ThirteenForest

/- Squarefree simple factors and distinct charges at the terminals of a divisor forest. -/

namespace ThirteenForest
open Finset

/-- A low child already used by a mandatory shift is unavailable elsewhere. -/
theorem free_child {P M A : Finset ℕ} {t c : ℕ} (mandatory : M⊆P)
    (used : ∀r∈M,r∉A → ∃q∈M,r∣q+1)
    (uniq : ∀p∈P,∀q∈P,∀r∈P,r∣p+1 → r∣q+1 → p=q)
    (ht : t∈P\M) (terminal : ∀r∈P\M,¬r∣t+1) (hc : c∈P) (dv : c∣t+1) : c∈A := by
  by_contra no
  have cm : c∈M := Classical.byContradiction fun h => terminal c (mem_sdiff.mpr ⟨hc,h⟩) dv
  obtain ⟨q,qm,qd⟩ := used c cm no
  have eqn := uniq t (mem_sdiff.mp ht).1 q (mandatory qm) c hc dv qd
  exact (mem_sdiff.mp ht).2 (eqn ▸ qm)

theorem occupied_without_7927 :
    ∀r∈({3,5,7,19,31,223,991,1783} : Finset ℕ),r∉({19,991,1783} : Finset ℕ) →
      ∃q∈({3,5,7,19,31,223,991,1783} : Finset ℕ),r∣q+1 := by decide

theorem occupied_with_7927 :
    ∀r∈({3,5,7,19,31,223,991,1783,7927} : Finset ℕ),r∉({19,1783,7927} : Finset ℕ) →
      ∃q∈({3,5,7,19,31,223,991,1783,7927} : Finset ℕ),r∣q+1 := by decide

/-- The part of a terminal shift supported on simple primes is squarefree.
Its remaining odd prime factors all belong to the repeated-prime set. -/
theorem terminal_shape {P S A : Finset ℕ} {t : ℕ} (tp : t.Prime) (ot : t≠2)
    (pr : ∀p∈P,p.Prime ∧ p≠2) (dis : Disjoint P S)
    (closure : ∀r,r.Prime → r≠2 → r∣t+1 → r∈P ∨ r∈S)
    (sq : ∀r∈P,¬r^2∣t+1) (free : ∀r∈P,r∣t+1 → r∈A) :
    ∃ (k m : ℕ) (C : Finset ℕ), 0 < k ∧ 0 < m ∧ m.primeFactors ⊆ S ∧ C ⊆ A ∧
      (∀r,r∈C ↔ r∈P ∧ r∣t+1) ∧ t+1=2^k*m*(∏r∈C,r) := by
  classical
  let x := t+1
  let D := x.primeFactors.erase 2
  let e := fun r : ℕ => r^x.factorization r
  let m := ∏r∈D.filter (fun r => r∈S), e r
  let C := D.filter (fun r => r∉S)
  have xn : x≠0 := Nat.succ_ne_zero t
  have htp := Nat.odd_iff.mp (tp.odd_of_ne_two ot)
  have dvd2 : 2∣x := by dsimp [x]; omega
  have p2 : 2∈x.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd2,xn⟩
  have ciff (r) : r∈C ↔ r∈P ∧ r∣t+1 := by
    constructor
    · intro h
      obtain ⟨rm,rs⟩ := mem_filter.mp h
      obtain ⟨r2,rd⟩ := mem_erase.mp rm
      have dv := Nat.dvd_of_mem_primeFactors rd
      exact ⟨(closure r (Nat.prime_of_mem_primeFactors rd) r2 dv).resolve_right rs,dv⟩
    · rintro ⟨rp,dv⟩
      have prr := pr r rp
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨prr.2,Nat.mem_primeFactors.mpr ⟨prr.1,dv,xn⟩⟩,
        fun rs => Finset.disjoint_left.mp dis rp rs⟩
  have simple (r) (h : r∈C) : e r=r := by
    obtain ⟨rp,dv⟩ := (ciff r).mp h
    have prime := (pr r rp).1
    have pos := prime.factorization_pos_of_dvd xn dv
    have upper : ¬2≤x.factorization r := fun le => sq r rp ((prime.pow_dvd_iff_le_factorization xn).mpr le)
    change r^x.factorization r=r
    rw [show x.factorization r=1 by omega,pow_one]
  have ms : m.primeFactors⊆S := by
    intro r rm
    have prime := Nat.prime_of_mem_primeFactors rm
    have dr := Nat.dvd_of_mem_primeFactors rm
    obtain ⟨p,hp,dv⟩ := (prime.prime.dvd_finsetProd_iff _).mp dr
    have pp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
    have eqn := (Nat.prime_dvd_prime_iff_eq prime pp).mp (prime.dvd_of_dvd_pow dv)
    exact eqn ▸ (mem_filter.mp hp).2
  have mp : 0 < m := by
    apply prod_pos
    intro r rm
    exact pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp rm).1)).pos _
  refine ⟨x.factorization 2,m,C,Nat.prime_two.factorization_pos_of_dvd xn dvd2,mp,ms,
    fun r h => free r ((ciff r).mp h).1 ((ciff r).mp h).2,ciff,?_⟩
  calc
    x = ∏r∈x.primeFactors, e r := Nat.prod_primeFactors_pow_factorization xn
    _ = e 2*(∏r∈D,e r) := (mul_prod_erase _ _ p2).symm
    _ = e 2*(m*(∏r∈C,e r)) := by
      rw [←prod_filter_mul_prod_filter_not D (fun r => r∈S) e]
    _ = _ := by rw [prod_congr rfl simple]; dsimp [e]; ring

/-- Charge a nonsmooth terminal to one of its simple children. No child can
be charged twice, even when the selected shift has multiple simple factors. -/
theorem terminal_split {T P A : Finset ℕ} (cost cap : ℕ → ℚ)
    (nonneg : ∀c∈A,0≤cap c) (free : ∀t∈T,∀c∈P,c∣t+1 → c∈A)
    (uniq : ∀t∈T,∀u∈T,∀c∈P,c∣t+1 → c∣u+1 → t=u)
    (budget : ∀t∈T,∀c∈P,c∣t+1 → cost t≤cap c) :
    ∑t∈T,cost t ≤ (∑t∈T.filter (fun t => ∀c∈P,¬c∣t+1),cost t) + ∑c∈A,cap c := by
  classical
  let pure := fun t : ℕ => ∀c∈P,¬c∣t+1
  let F := T.filter (fun t => ¬pure t)
  have choice (t) (h : t∈F) : ∃c∈P,c∣t+1 := by
    have := (mem_filter.mp h).2
    by_contra! empty
    exact this empty
  let g := fun t : ℕ => if h : t∈F then (choice t h).choose else 0
  have spec (t) (h : t∈F) : g t∈P ∧ g t∣t+1 := by
    simpa only [g,dif_pos h] using (choice t h).choose_spec
  have incl : F⊆T := filter_subset ..
  have inj : Set.InjOn g (F : Set ℕ) := by
    intro t ht u hu he
    exact uniq t (incl ht) u (incl hu) (g t) (spec t ht).1 (spec t ht).2 (he ▸ (spec u hu).2)
  have im : F.image g⊆A := by
    intro c cm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp cm
    exact free _ (incl ht) _ (spec t ht).1 (spec t ht).2
  have hF : (∑t∈F,cost t)≤∑c∈A,cap c := calc
    _ ≤ ∑t∈F,cap (g t) := sum_le_sum (fun t h => budget _ (incl h) _ (spec t h).1 (spec t h).2)
    _ = ∑c∈F.image g,cap c := (sum_image (f:=cap) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg im fun c cm _ => nonneg c cm
  have split := sum_filter_add_sum_filter_not T pure cost
  change (∑t∈T,cost t)≤(∑t∈T.filter pure,cost t)+_
  dsimp only [F] at hF
  linarith

end ThirteenForest

/- Assemble the relative divisor forest, pure terminals, and distinct mandatory-child charges. -/

namespace ThirteenForest
open Finset
open ThirteenRates (possible)

theorem extra_prime_possible {n : ℕ} {P M : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (low : ∀ q, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (mandatory : M⊆P) (base : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ M)
    (h7927 : 7927∈P → 7927∈M) (h8191 : ¬(8191∣n ∧ ¬8191^2∣n))
    {t : ℕ} (ht : t∈P\M) : t.Prime ∧ t≠2 ∧ t%3=1 ∧ possible t=true := by
  obtain ⟨tp,tm⟩ := mem_sdiff.mp ht
  obtain ⟨tf,ot,te⟩ := (hp t).mp tp
  have pr := Nat.prime_of_mem_primeFactors tf
  have dv := Nat.dvd_of_mem_primeFactors tf
  have large : 1899≤t := by
    by_contra! h
    rcases low t pr dv h with h|h|h|h|h|h|h|h|h
    · exact ot h
    all_goals exact tm (base (by simp [h]))
  have away : t≠8191 := by
    rintro rfl
    apply h8191 ⟨dv,?_⟩
    intro d
    have := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp d
    omega
  have r3 : t%3=1 := by
    have h0 : t%3≠0 := by
      intro z
      have eqn := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero z)
      omega
    have h2 : t%3≠2 := by
      intro z
      have d3 : 3∣t+1 := by omega
      have eqn := ForestPhysical.unique_incoming hn hp tp (mandatory (base (by decide : 5∈_)))
        (mandatory (base (by decide : 3∈_))) d3 (by decide)
      omega
    omega
  exact ⟨pr,ot,r3,ThirteenRates.possible_of pr large r3
    (fun eqn => tm (eqn ▸ h7927 (eqn ▸ tp))) away⟩

/-- The reciprocal deficit of every extra simple component is at most the
dyadic cost of the pure terminals plus one allowance per available child. -/
theorem physical_bound {n N : ℕ} {P S M A : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : ∀ q, q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (low : ∀ q, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (mandatory : M⊆P) (base : ({3,5,7,19,31,223,991,1783} : Finset ℕ)⊆M)
    (h7927 : 7927∈P → 7927∈M) (h8191 : ¬(8191∣n ∧ ¬8191^2∣n))
    (used : ∀r∈M,r∉A → ∃q∈M,r∣q+1)
    (least : ∀r∈S,N≤r) (sig : ThirteenSmooth.sigma S < 1)
    (cap : ℕ → ℚ) (nonneg : ∀c∈A,0≤cap c)
    (budget : ∀ {t c k m : ℕ} {C : Finset ℕ}, C⊆A → c∈C → 0 < k → (m=1 ∨ N ≤ m) →
      possible t=true → t+1=2^k*m*(∏r∈C,r) → coeff possible 2 t/((t:ℚ)+1)≤cap c) :
    1 - (∏p∈P\M,(p:ℚ)/(p+1)) ≤
      ThirteenDyadic.trunc possible (coeff possible 2) 32 1 +
      (∑r∈S,ThirteenDyadic.trunc possible (coeff possible 2) 8 r) +
      2*(ThirteenSmooth.sigma S)^2/(1-ThirteenSmooth.sigma S) + ∑c∈A,cap c := by
  classical
  let U := P\M
  let T := U.filter (fun t => ∀c∈U,¬c∣t+1)
  let Z := T.filter (fun t => ∀c∈P,¬c∣t+1)
  let f := coeff possible 2
  let cost := fun t : ℕ => f t / ((t:ℚ)+1)
  have up : U⊆P := sdiff_subset
  have tu : T⊆U := filter_subset ..
  have zt : Z⊆T := filter_subset ..
  have mbr (t) (ht : t∈U) := extra_prime_possible hn hp low mandatory base h7927 h8191 ht
  have simple (p) (pm : p∈P) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors ((hp p).mp pm).1,((hp p).mp pm).2.1⟩
  have unique (p) (pp : p∈P) (q) (qq : q∈P) (c) (cc : c∈P) :
      c∣p+1 → c∣q+1 → p=q := ForestPhysical.unique_incoming hn hp pp qq cc
  have path : 1 - (∏p∈U,(p:ℚ)/(p+1)) ≤ ∑t∈T,cost t :=
    deficit_bound U possible 2 mbr (fun p pm q qm c cm => unique p (up pm) q (up qm) c (up cm))
  have free (t) (tt : t∈T) (c) (cp : c∈P) (dv : c∣t+1) : c∈A :=
    free_child mandatory used unique (tu tt) (mem_filter.mp tt).2 cp dv
  have dis : Disjoint P S := disjoint_left.mpr fun {p} pp ps => by
    have h := (hs p).mp ps
    have := (h.1.pow_dvd_iff_le_factorization hn.2.ne').mp h.2.2
    have := ((hp p).mp pp).2.2
    omega
  have split : (∑t∈T,cost t) ≤ (∑t∈Z,cost t)+∑c∈A,cap c := by
    apply terminal_split cost cap nonneg free (fun t tt u ut => unique t (up (tu tt)) u (up (tu ut)))
    intro t tt c cp dv
    have pm := up (tu tt)
    obtain ⟨k,m,C,hk,hm,ms,ca,ci,shape⟩ := terminal_shape (simple t pm).1 (simple t pm).2
      simple dis (fun r rp r2 d => ForestPhysical.closure hn hs hp pm rp r2 d)
      (fun r rm => ForestPhysical.squarefree hn hp pm rm) (free t tt)
    have alt : m=1 ∨ N ≤ m := by
      by_cases one : m=1
      · exact Or.inl one
      · have prime := Nat.minFac_prime one
        have d := Nat.minFac_dvd m
        exact Or.inr ((least _ (ms (Nat.mem_primeFactors.mpr ⟨prime,d,hm.ne'⟩))).trans
          (Nat.le_of_dvd hm d))
    exact budget ca ((ci c).mpr ⟨cp,dv⟩) hk alt (mbr t (tu tt)).2.2.2 shape
  have pureCost := ThirteenPure.budget (T:=Z) (S:=S) possible f 32 8
    (fun r rm => ((hs r).mp rm).1) (fun t tz => by
      have m := mbr t (tu (zt tz))
      have odd := Nat.odd_iff.mp (m.1.odd_of_ne_two m.2.1)
      omega) (fun t tz => (mbr t (tu (zt tz))).2.2.2) (fun t tz r rp odd dv =>
        (ForestPhysical.closure hn hs hp (up (tu (zt tz))) rp odd dv).resolve_left
          (fun sp => (mem_filter.mp tz).2 r sp dv)) (fun t => by
            have h := (coeff_bounds possible 2 t).1
            dsimp only [f]
            linarith) (fun t => (coeff_bounds possible 2 t).2) sig
  exact path.trans (split.trans (add_le_add pureCost le_rfl))

end ThirteenForest

namespace ThirteenGain
open Finset

lemma inverse_loss (x : ℚ) (x0 : 0≤x) :
    0≤1-(1+x)⁻¹ ∧ 1-(1+x)⁻¹≤x ∧ 1-(1+x)⁻¹≤1 := by
  have u : 0<1+x := by linarith
  have lo : 0≤(1+x)⁻¹ := inv_nonneg.mpr u.le
  have hi : (1+x)⁻¹≤1 := by rw [←one_div]; exact (div_le_one u).mpr (by linarith)
  have eq := mul_inv_cancel₀ u.ne'
  constructor
  · linarith
  constructor
  · nlinarith [mul_nonneg x0 (sub_nonneg.mpr hi)]
  · linarith

lemma deficit {n L : ℕ} {P M S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hP : ∀ p,p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1)
    (a : 256≤n.factorization 2) (lpos : 0<L) (lower : ∀ r∈S,L≤r)
    (sub : M⊆P) :
    1-(∏ p∈M,(1+1/(p:ℚ)))/2 ≤
      (1-∏ p∈P\M,(p:ℚ)/(p+1)) + ThirteenSmooth.sigma S/L + 1/(2:ℚ)^256 := by
  classical
  let U := P\M
  let rep := fun r : ℕ => 1/(r:ℚ)^n.factorization r
  let b := 1/(2:ℚ)^n.factorization 2
  let E := ∏ p∈U,(p:ℚ)/(p+1)
  let R := ∏ r∈S,(1+rep r)⁻¹
  let B := (1+b)⁻¹
  let G := ∏ p∈M,(1+1/(p:ℚ))
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),hn.2.ne'⟩
  have balance := ForestPhysical.gain_identity hn hS hP two
  have epos {p : ℕ} (h : p∈P) : 0<(p:ℚ) :=
    by exact_mod_cast (Nat.prime_of_mem_primeFactors ((hP _).mp h).1).pos
  have uinv : (∏ p∈U,(1+1/(p:ℚ)))⁻¹=E := by
    rw [←prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    have h := epos (sdiff_subset hp)
    field_simp
  have all : (∏ p∈P,(1+1/(p:ℚ)))=(∏ p∈U,(1+1/(p:ℚ)))*G :=
    (prod_sdiff sub).symm
  change (1+b)*(∏ r∈S,(1+rep r))*(∏ p∈P,(1+1/(p:ℚ)))=2 at balance
  rw [all] at balance
  have identity : G/2=B*R*E := by
    dsimp only [B,R]
    rw [prod_inv_distrib,←uinv,←mul_inv_rev,←mul_inv_rev,←one_div]
    have bp : 0<1+b := by dsimp [b]; positivity
    have rp : 0<∏r∈S,(1+rep r) := prod_pos (fun _ _ => by dsimp [rep]; positivity)
    have up : 0<∏p∈U,(1+1/(p:ℚ)) := prod_pos (fun _ _ => by positivity)
    apply (div_eq_div_iff (by norm_num) (by positivity)).mpr
    linarith only [show G*((∏p∈U,(1+1/(p:ℚ)))*((∏r∈S,(1+rep r))*(1+b)))=2 by
      rw [←balance]; ring]
  have b0 : 0≤b := by dsimp [b]; positivity
  have bl := inverse_loss b b0
  have bc : 1-B ≤ 1/(2:ℚ)^256 := bl.2.1.trans (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ (by norm_num) a))
  have b1 : B≤1 := by dsimp [B]; linarith [bl.1]
  have rloss (r : ℕ) : 0≤1-(1+rep r)⁻¹ ∧ 1-(1+rep r)⁻¹≤rep r ∧ 1-(1+rep r)⁻¹≤1 :=
    inverse_loss _ (by dsimp [rep]; positivity)
  have prodL := ThirteenSmooth.product_lower S (fun r => 1-(1+rep r)⁻¹)
    (fun r _ => (rloss r).1) (fun r _ => (rloss r).2.2)
  simp only [sub_sub_cancel] at prodL
  change _≤R at prodL
  have hr : (1-R) ≤ ∑r∈S, rep r := by
    have le := sum_le_sum (s:=S) fun r _ => (rloss r).2.1
    linarith only [prodL,le]
  have reple (r : ℕ) (hr : r∈S) : rep r ≤ (1/(r:ℚ))/(L:ℚ) := by
    obtain ⟨p,_,d⟩ := (hS r).mp hr
    have er := (p.pow_dvd_iff_le_factorization hn.2.ne').mp d
    have rr : (1:ℚ)≤r := by exact_mod_cast p.one_lt.le
    have lr : (L:ℚ)≤r := by exact_mod_cast lower r hr
    have ll : (0:ℚ)<L := by exact_mod_cast lpos
    dsimp [rep]
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact (by nlinarith [mul_nonneg (sub_nonneg.mpr lr) (by positivity : (0:ℚ)≤r)] :
      (r:ℚ)*L≤r^2).trans (pow_le_pow_right₀ rr er)
  have rc := sum_le_sum (s:=S) reple
  rw [←sum_div] at rc
  change _ ≤ ThirteenSmooth.sigma S/L at rc
  have r0 : 0≤R := prod_nonneg fun r _ => by dsimp [rep]; positivity
  have r1 : R≤1 := by
    dsimp [R]
    apply prod_le_one (fun r _ => by dsimp [rep]; positivity)
    intro r _
    linarith [(rloss r).1]
  have ee : E≤1 := by
    apply prod_le_one (fun _ _ => by positivity)
    intro p _
    exact (div_le_one (by positivity)).mpr (by linarith)
  change 1-G/2 ≤ (1-E)+_+_
  rw [identity]
  nlinarith only [bc,hr,rc,mul_nonneg (sub_nonneg.mpr b1) r0,
    mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr r1),
    mul_nonneg (sub_nonneg.mpr ee)
      (sub_nonneg.mpr (show B*R≤1 by nlinarith [mul_nonneg (sub_nonneg.mpr b1) r0]))]

end ThirteenGain

namespace ThirteenBounds
open Finset

lemma lower_pair {S : Finset ℕ} (qmem : 65537∈S) (s : 3≤S.card)
    (adm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (rate : (∏ z∈S,((z:ℚ)+1)/(z-2-S.card))≤2101/2097) :
    ∀ r∈S,3310≤r := by
  let w := fun z : ℕ => ((z:ℚ)+1)/(z-2-S.card)
  have pos (z : ℕ) (h : z∈S) : 0<(z:ℚ)-2-S.card := by
    have b : (S.card:ℚ)+3≤z := by exact_mod_cast (adm z h).2
    linarith
  have un (z : ℕ) (h : z∈S) : 1≤w z := by
    apply (le_div_iff₀ (pos z h)).mpr
    simp only [one_mul]
    linarith [Nat.cast_nonneg (α:=ℚ) S.card]
  have weak (z : ℕ) (h : z∈S) : ((z:ℚ)+1)/(z-5)≤w z := by
    have b : (3:ℚ)≤S.card := by exact_mod_cast s
    have big : (128:ℚ)≤z := by exact_mod_cast (adm z h).1
    apply (div_le_div_iff₀ (by linarith) (pos z h)).mpr
    nlinarith [mul_nonneg (by linarith : 0≤(z:ℚ)+1) (sub_nonneg.mpr b)]
  intro r hr
  by_contra! low
  have ne : r≠65537 := by omega
  have incl : ({r,65537}:Finset ℕ)⊆S := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hr
    · rwa [mem_singleton.mp hz]
  have pair := prod_le_prod_of_subset_of_one_le (f:=w) incl (fun z h => (un z (incl h)).trans' zero_le_one)
    (fun z h _ => un z h)
  rw [prod_insert (by simpa using ne),prod_singleton] at pair
  have smallR : (r:ℚ)≤3309 := by exact_mod_cast (by omega : r≤3309)
  have big : (128:ℚ)≤r := by exact_mod_cast (adm r hr).1
  have mx : (3310:ℚ)/3304 ≤ ((r:ℚ)+1)/(r-5) := by
    apply (div_le_div_iff₀ (by norm_num) (by linarith)).mpr
    linarith
  have rq := mx.trans (weak r hr)
  have qq := weak 65537 qmem
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceSub] at qq
  have bad := mul_le_mul rq qq (by norm_num) ((un r hr).trans' zero_le_one)
  have no := (bad.trans pair).trans rate
  norm_num at no

lemma tails {S : Finset ℕ} (s : 2≤S.card) (L : ℕ) (least : 2626≤L)
    (sig : ThirteenSmooth.sigma S≤4/(2097*((S.card:ℚ)+3))) :
    2*(ThirteenSmooth.sigma S)^2/(1-ThirteenSmooth.sigma S) +
      ThirteenSmooth.sigma S/L + 1/(2:ℚ)^256 ≤ 1/1000000 := by
  let x := ThirteenSmooth.sigma S
  have nil : 0≤x := sum_nonneg fun _ _ => by positivity
  have ctr : (2:ℚ)≤S.card := by exact_mod_cast s
  have xx : x ≤ 4/10485 := sig.trans (by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith)
  have sq : x^2≤(4/10485:ℚ)^2 := by gcongr
  have nl : 2*x^2/(1-x) ≤ (2*(4/10485)^2)/(1-4/10485:ℚ) := by
    apply div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
  have lr : (2626:ℚ)≤L := by exact_mod_cast least
  have rep : x/(L:ℚ)≤(4/10485)/2626 := div_le_div₀ (by norm_num) xx (by norm_num) lr
  change 2*x^2/(1-x)+x/L+_≤_
  linarith only [nl,rep,show (2*(4/10485)^2)/(1-4/10485:ℚ)+(4/10485)/2626+1/(2:ℚ)^256≤1/1000000 by norm_num]

end ThirteenBounds

/- Eight dyadic exponents suffice to bound the total linear contribution of
any variable repeated prime in the two-prime branch. -/

namespace ThirteenS2
open Finset
open ThirteenRates (possible)
open ThirteenForest (coeff)

/-- At depth two the Graham coefficient is 10/8, 13/8, or 16/8. -/
def weight (p : ℕ) : ℕ :=
  if possible (2*p-1) then (if possible (2*(2*p-1)-1) then 16 else 13) else 10

lemma weight_value (p : ℕ) : (weight p:ℚ)/8 = coeff possible 2 p := by
  by_cases h : possible (2*p-1)=true <;> by_cases j : possible (2*(2*p-1)-1)=true <;>
    norm_num [weight,coeff,h,j]

def term (r i : ℕ) : ℕ :=
  let p := 2^(i+1)*r-1
  if possible p then weight p*2^(7-i) else 0

def score (r : ℕ) : ℕ := 16 + ∑ i∈range 8,term r i

lemma term_le (r i : ℕ) : term r i ≤ 16*2^(7-i) := by
  simp only [term,weight]
  split
  · apply Nat.mul_le_mul_right
    split
    · split <;> decide
    · decide
  · omega

lemma score_le (r : ℕ) : score r ≤ 4096 := by
  have h := sum_le_sum (s:=range 8) (fun i _ => term_le r i)
  have s : (∑ i∈range 8,16*2^(7-i):ℕ)=4080 := by decide
  dsimp only [score]
  omega

lemma single_term {r i : ℕ} (positive : 0<r) (index : i<8) :
    (if possible (2^(i+1)*r-1) then
      coeff possible 2 (2^(i+1)*r-1)/((2:ℚ)^(i+1)*r) else 0)
    = (term r i:ℚ)/(2048*r) := by
  by_cases active : possible (2^(i+1)*r-1)=true
  · rw [if_pos active,←weight_value]
    simp only [term,active,if_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hr : (r:ℚ)≠0 := by exact_mod_cast positive.ne'
    interval_cases i <;> norm_num <;> field_simp <;> ring
  · simp [term,active]

lemma trunc_eq {r : ℕ} (positive : 0<r) :
    (∑ i∈range 8, if possible (2^(i+1)*r-1) then
        coeff possible 2 (2^(i+1)*r-1)/((2:ℚ)^(i+1)*r) else 0)
      + 2/(2^8*(r:ℚ)) = (score r:ℚ)/(2048*r) := by
  simp_rw [sum_congr rfl (fun i hi => single_term positive (mem_range.mp hi))]
  rw [←sum_div]
  simp only [score,Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat]
  have hr : (r:ℚ)≠0 := by exact_mod_cast positive.ne'
  norm_num
  field_simp
  ring

/-- The inner 100-value certificates use only bounded natural arithmetic. -/
def checkAt (lo r : ℕ) : Bool :=
  let p := lo+r
  !p.Coprime (Nat.factorial 211) || decide (1000000*score p ≤ 335*(2048*p))

def block (b : ℕ) : Bool := (List.range 100).all (checkAt (2626+100*b))

theorem block_sound {r : ℕ} (pr : r.Prime) (low : 2626≤r) (high : r<6000)
    (good : ∀ b<34, block b=true) : 1000000*score r ≤ 335*(2048*r) := by
  let b := (r-2626)/100
  let j := (r-2626)%100
  have hb : b<34 := by dsimp [b]; omega
  have hj : j<100 := Nat.mod_lt _ (by decide)
  have eqn : 2626+100*b+j=r := by dsimp [b,j]; omega
  have h := List.all_eq_true.mp (good b hb) j (List.mem_range.mpr hj)
  have cop := pr.coprime_factorial_of_lt (show 211<r by omega)
  simpa [checkAt,eqn,cop] using h

theorem blocks (b : ℕ) (hb : b < 34) : block b = true := by
  interval_cases b <;> decide +kernel

theorem linear {r : ℕ} (pr : r.Prime) (low : 2626≤r) :
    (∑ i∈range 8, if possible (2^(i+1)*r-1) then
        coeff possible 2 (2^(i+1)*r-1)/((2:ℚ)^(i+1)*r) else 0)
      + 2/(2^8*(r:ℚ)) ≤ 335/1000000 := by
  rw [trunc_eq (by omega : 0<r)]
  have h : 1000000*score r ≤ 335*(2048*r) := by
    by_cases bound : r<6000
    · exact block_sound pr low bound blocks
    · have := score_le r
      omega
  have hr : 0<(r:ℚ) := by exact_mod_cast (by omega : 0<r)
  apply (div_le_div_iff₀ (mul_pos (by norm_num : (0:ℚ)<2048) hr)
    (by norm_num : (0:ℚ)<1000000)).mpr
  exact_mod_cast (by simpa [mul_comm] using h : score r*1000000≤335*(2048*r))

end ThirteenS2

/- The three charged children in each branch of the 7927 split. -/

namespace ThirteenS2
open Finset
open ThirteenForest (coeff)
open ThirteenRates (possible)

def base0 : Finset ℕ := {3,5,7,19,31,223,991,1783}
def base1 : Finset ℕ := insert 7927 base0
def free0 : Finset ℕ := {19,991,1783}
def free1 : Finset ℕ := {19,1783,7927}
def allowance (c : ℕ) := if c=1783 then 6 else if c=7927 then 1 else 34

/-- Check integer numerators at the sixteen potentially relevant exponents.
For greater exponents the smallest free child is already 19. -/
def chargeRow (C : Finset ℕ) (c : ℕ) : Bool :=
  (List.range 16).all fun j =>
    let size := 2^(j+1)*(∏ q∈C,q)
    !possible (size-1) || decide (1000000*weight (size-1) ≤ 8*(allowance c)*size)

theorem rows0 : ∀ C∈free0.powerset, ∀ c∈C, chargeRow C c=true := by decide +kernel
theorem rows1 : ∀ C∈free1.powerset, ∀ c∈C, chargeRow C c=true := by decide +kernel

lemma weighted {t n d : ℕ} (hd : 0<d) (h : 1000000*weight t ≤ 8*n*d) :
    coeff possible 2 t/(d:ℚ) ≤ (n:ℚ)/1000000 := by
  rw [←weight_value]
  have pos : 0<(d:ℚ) := by exact_mod_cast hd
  rw [div_div,div_le_div_iff₀ (mul_pos (by norm_num : (0:ℚ)<8) pos) (by norm_num)]
  exact_mod_cast (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h :
    weight t*1000000≤n*(8*d))

lemma bound_of_size {t c : ℕ} (enough : 2000000 ≤ allowance c*(t+1)) :
    coeff possible 2 t/((t:ℚ)+1) ≤ (allowance c:ℚ)/1000000 := by
  have hi := (ThirteenForest.coeff_bounds possible 2 t).2
  have h : (2000000:ℚ) ≤ (allowance c:ℚ)*((t:ℚ)+1) := by exact_mod_cast enough
  apply (div_le_div_iff₀ (by positivity : 0<(t:ℚ)+1) (by norm_num : (0:ℚ)<1000000)).mpr
  linarith

theorem charged {F C : Finset ℕ} {t c k m : ℕ}
    (subset : C⊆F) (cm : c∈C) (hk : 0<k) (caseM : m=1 ∨ 2626 ≤ m)
    (active : possible t=true) (shift : t+1=2^k*m*(∏ q∈C,q))
    (lo : ∀ q∈F, 19≤q) (mixed : ∀ q∈F,2000000≤allowance q*(2*2626*q))
    (rows : ∀ U∈F.powerset, ∀ q∈U,chargeRow U q=true) :
    coeff possible 2 t/((t:ℚ)+1) ≤ (allowance c:ℚ)/1000000 := by
  have cp : 19≤c := lo _ (subset cm)
  have nonzero : 0 < ∏ q∈C,q := prod_pos fun q h => by have := lo q (subset h); omega
  have child : c ≤ ∏ q∈C,q := Nat.le_of_dvd nonzero (dvd_prod_of_mem (fun i => i) cm)
  have pw : 2≤2^k := (Nat.pow_le_pow_right (by decide : 0<2) hk : 2^1≤2^k)
  rcases caseM with rfl|large
  · simp only [Nat.mul_one] at shift
    by_cases deep : 17≤k
    · have huge : 2^17≤2^k := Nat.pow_le_pow_right (by decide) deep
      have bound := Nat.mul_le_mul huge (cp.trans child)
      have positive : 1≤allowance c := by unfold allowance; split <;> (first | decide | split <;> decide)
      apply bound_of_size
      have weak := Nat.mul_le_mul_right (t+1) positive
      norm_num at bound
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      change t+1=2^(j+1)*(∏ q∈C,q) at shift
      have small : j∈List.range 16 := List.mem_range.mpr (by omega)
      have e := List.all_eq_true.mp (rows C (mem_powerset.mpr subset) c cm) j small
      have pred : 2^(j+1)*(∏ q∈C,q)-1=t := by omega
      simp only [pred,active,Bool.not_true,Bool.false_or,decide_eq_true_eq] at e
      rw [←shift] at e
      exact_mod_cast weighted (by omega : 0<t+1) e
  · have b : 2*2626*c≤t+1 := shift ▸ Nat.mul_le_mul (Nat.mul_le_mul pw large) child
    exact bound_of_size ((mixed c (subset cm)).trans (Nat.mul_le_mul_left _ b))

theorem charged_absent {C : Finset ℕ} {t c k m : ℕ}
    (subset : C⊆free0) (cm : c∈C) (hk : 0<k) (caseM : m=1 ∨ 2626 ≤ m)
    (active : possible t=true) (shift : t+1=2^k*m*(∏ q∈C,q)) :
    coeff possible 2 t/((t:ℚ)+1) ≤ (allowance c:ℚ)/1000000 :=
  charged subset cm hk caseM active shift (by decide) (by decide) rows0

theorem charged_present {C : Finset ℕ} {t c k m : ℕ}
    (subset : C⊆free1) (cm : c∈C) (hk : 0<k) (caseM : m=1 ∨ 2626 ≤ m)
    (active : possible t=true) (shift : t+1=2^k*m*(∏ q∈C,q)) :
    coeff possible 2 t/((t:ℚ)+1) ≤ (allowance c:ℚ)/1000000 :=
  charged subset cm hk caseM active shift (by decide) (by decide) rows1

theorem endpoint_absent :
    (∏ p∈base0,(1+1/(p:ℚ)))/2 + 429/1000000 < 1 := by decide +kernel

theorem endpoint_present :
    (∏ p∈base1,(1+1/(p:ℚ)))/2 + 396/1000000 < 1 := by decide +kernel

theorem charged_total0 : (∑ c∈free0,(allowance c:ℚ)/1000000)=74/1000000 := by decide +kernel
theorem charged_total1 : (∑ c∈free1,(allowance c:ℚ)/1000000)=41/1000000 := by decide +kernel

end ThirteenS2

namespace ThirteenRates
open Finset
open ThirteenS2 (weight weight_value term term_le score trunc_eq)
open ThirteenForest (coeff coeff_bounds)
open ThirteenDyadic (trunc)

def chargeCheck (K u ppm : ℕ) : Bool :=
  decide (2000000≤ppm*(2^(K+1)*u)) &&
  (List.range K).all (fun j =>
    let x := 2^(j+1)*u
    !possible (x-1) || decide (1000000*weight (x-1)≤ppm*(8*x)))

theorem chargeCheck_sound {K u ppm t k : ℕ} (verified : chargeCheck K u ppm=true)
    (_positive : 0<u) (dk : 0<k) (ok : possible t=true) (shape : t+1=2^k*u) :
    coeff possible 2 t/((t:ℚ)+1) ≤ ppm/1000000 := by
  simp only [chargeCheck,Bool.and_eq_true,decide_eq_true_eq] at verified
  have cast : (t:ℚ)+1=(2:ℚ)^k*u := by exact_mod_cast shape
  have tp : 0<(t:ℚ)+1 := by positivity
  apply (div_le_div_iff₀ tp (by norm_num : (0:ℚ)<1000000)).mpr
  by_cases bounded : k≤K
  · have hi : k-1<K := by omega
    have row := List.all_eq_true.mp verified.2 (k-1) (List.mem_range.mpr hi)
    have num : 2^k*u-1=t := by omega
    simp only [show k-1+1=k by omega,num,ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at row
    rw [←weight_value]
    have rr : (1000000:ℚ)*(weight t) ≤ (ppm:ℚ)*(8*((2:ℚ)^k*u)) := by exact_mod_cast row
    rw [←cast] at rr
    linarith
  · have pw := Nat.pow_le_pow_right (by decide : 0<2) (show K+1≤k by omega)
    have cap := verified.1.trans (Nat.mul_le_mul_left ppm (Nat.mul_le_mul_right u pw))
    rw [←shape] at cap
    have up : (2000000:ℚ) ≤ (ppm:ℚ)*((t:ℚ)+1) := by exact_mod_cast cap
    linarith [(coeff_bounds possible 2 t).2]

theorem mersenne : trunc possible (coeff possible 2) 32 1 ≤ 13/1000000 := by decide +kernel
theorem fermat : trunc possible (coeff possible 2) 8 65537 ≤ 5/1000000 := by decide +kernel

/-- A pure terminal containing one of the three distinguished free children
has odd part equal to that child times a subset of the two others. -/
theorem charge_fixed {C : Finset ℕ} {t k c : ℕ} (sub : C⊆{19,1783,7927}) (cm : c∈C)
    (dk : 0<k) (ok : possible t=true) (shape : t+1=2^k*(∏z∈C,z)) :
    coeff possible 2 t/((t:ℚ)+1) ≤ (if c=19 then 16 else if c=1783 then 6 else 1)/1000000 := by
  have check : ∀ C∈({19,1783,7927}:Finset ℕ).powerset, ∀ c∈C,
      chargeCheck 20 (∏z∈C,z) (if c=19 then 16 else if c=1783 then 6 else 1)=true := by decide +kernel
  have pos : 0<∏z∈C,z := prod_pos (fun z h => by
    have := sub h
    simp only [mem_insert,mem_singleton] at this
    omega)
  simpa only [Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one] using
    chargeCheck_sound (check C (mem_powerset.mpr sub) c cm) pos dk ok shape

def chargeAllowance (c : ℕ) : ℕ := if c=19 then 16 else if c=1783 then 6 else 1

/-- A singleton or compound free-child product spends the same budget on its
chosen child. Any additional repeated-prime factor is at least 3310. -/
theorem charged {C : Finset ℕ} {t k c m : ℕ} (sub : C⊆{19,1783,7927}) (cm : c∈C)
    (dk : 0<k) (smooth : m=1 ∨ 3310 ≤ m) (ok : possible t=true)
    (shape : t+1=2^k*m*(∏z∈C,z)) :
    coeff possible 2 t/((t:ℚ)+1) ≤ (chargeAllowance c:ℚ)/1000000 := by
  rcases smooth with rfl|large
  · rw [mul_one] at shape
    simpa only [chargeAllowance,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one] using
      charge_fixed sub cm dk ok shape
  · have pos (z : ℕ) (hz : z∈C) : 0<z := by
      have mem := sub hz
      simp only [mem_insert,mem_singleton] at mem
      omega
    have div := single_le_prod' (f:=fun q : ℕ => q) (fun q h => pos q h) cm
    have dy : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) dk
    have bound := Nat.mul_le_mul (Nat.mul_le_mul dy large) div
    have enough : ∀ c∈({19,1783,7927}:Finset ℕ),2000000≤chargeAllowance c*(2*3310*c) := by
      decide
    have nat := (enough c (sub cm)).trans (Nat.mul_le_mul_left (chargeAllowance c)
      (show 2*3310*c≤t+1 by simpa only [shape] using bound))
    have rq : (2000000:ℚ) ≤ (chargeAllowance c:ℚ)*((t:ℚ)+1) := by exact_mod_cast nat
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ)<1000000)).mpr
    linarith [(coeff_bounds possible 2 t).2]

theorem charged_total : (∑ c∈({19,1783,7927}:Finset ℕ),(chargeAllowance c:ℚ)/1000000) =
    23/1000000 := by decide +kernel

/-- The congruence condition allows at most one parity of dyadic exponents.
The resulting score cap is uniform beyond the finite search. -/
theorem score_periodic {r : ℕ} (rp : 0<r) : score r ≤ 2736 := by
  let w := fun i : ℕ => if (2^(i+1)*(r%3))%3=2 then 16*2^(7-i) else 0
  have cap (i : ℕ) : term r i≤w i := by
    by_cases keep : possible (2^(i+1)*r-1)=true
    · have res := possible_mod keep
      have nonzero : 0<2^(i+1)*r := by positivity
      have md : (2^(i+1)*r)%3=2 := by omega
      have eq : (2^(i+1)*(r%3))%3=2 := by simpa [Nat.mul_mod] using md
      change term r i ≤ (if (2^(i+1)*(r%3))%3=2 then 16*2^(7-i) else 0)
      rw [if_pos eq]
      exact term_le r i
    · simp only [term,if_neg keep,Nat.zero_le]
  have residues : ∀ a : Fin 3, (∑ i∈range 8, if (2^(i+1)*a.val)%3=2 then 16*2^(7-i) else 0) ≤ 2720 := by
    decide +kernel
  have bound : (∑ i∈range 8,w i)≤2720 := residues ⟨r%3,Nat.mod_lt _ (by decide)⟩
  have all := sum_le_sum (s:=range 8) (fun i _ => cap i)
  simp only [score]
  omega

def rateTest (r : ℕ) : Bool :=
  !r.Coprime (Nat.factorial 211) ||
    decide (1000000*score r ≤ 1638400000+2048*(if r=6841 then 62 else 44)*r)

def rateBlock (b : ℕ) : Bool :=
  (List.range 100).all (fun i => rateTest (3310+100*b+i))

theorem linear_of_blocks (blocks : ∀ b<89,rateBlock b=true) {r : ℕ}
    (prime : r.Prime) (large : 3310≤r) :
    trunc possible (coeff possible 2) 8 r ≤ (4/5)/r +
      (if r=6841 then 62 else 44)/1000000 := by
  change _+_≤_
  rw [trunc_eq (by omega : 0<r)]
  have nat : 1000000*score r ≤ 1638400000+2048*(if r=6841 then 62 else 44)*r := by
    by_cases finite : r<12210
    · let b := (r-3310)/100
      let j := (r-3310)%100
      have eq : 3310+100*b+j=r := by dsimp [b,j]; omega
      have row := List.all_eq_true.mp (blocks b (by dsimp [b]; omega)) j
        (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      have cop := prime.coprime_factorial_of_lt (show 211<r by omega)
      simpa [rateTest,eq,cop] using row
    · have crude := score_periodic (r:=r) (by omega)
      rw [if_neg (by omega)]
      omega
  have hr : 0<(r:ℚ) := by exact_mod_cast (by omega : 0<r)
  have nr : (1000000:ℚ)*(score r) ≤ 1638400000+
      2048*((if r=6841 then 62 else 44 : ℕ):ℚ)*r := by exact_mod_cast nat
  apply (div_le_iff₀ (show 0<2048*(r:ℚ) by positivity)).mpr
  split_ifs at nr ⊢ with h
  all_goals
    push_cast at nr
    have eq : ((4/5:ℚ)/r)*(2048*r) = 8192/5 := by field_simp; ring
    rw [add_mul,eq]
    linarith

end ThirteenRates

namespace ThirteenRates
theorem allRateBlocks : ∀ b<89, rateBlock b=true := by
  intro b hb
  interval_cases b <;> decide +kernel
theorem linear {r : ℕ} (prime : r.Prime) (large : 3310≤r) :
    ThirteenDyadic.trunc possible (ThirteenForest.coeff possible 2) 8 r ≤ (4/5)/r +
      (if r=6841 then 62 else 44)/1000000 := linear_of_blocks allRateBlocks prime large
end ThirteenRates

namespace ThirteenLinear

open Finset
open ThirteenDyadic (trunc)
open ThirteenForest (coeff)
open ThirteenRates (possible)

private def value (r : ℕ) := trunc possible (coeff possible 2) 8 r

private theorem split_sum {S : Finset ℕ} (hq : 65537∈S) (f : ℕ→ℚ) :
    (∑ r∈S,f r) = f 65537 + ∑ r∈S.erase 65537,f r := by
  simpa only [add_comm] using (sum_erase_add S f hq).symm

theorem sum_two {S : Finset ℕ} (hq : 65537∈S) (size : S.card=2)
    (pr : ∀ r∈S,r.Prime) (least : ∀ r∈S,2626≤r) :
    (∑ r∈S,trunc possible (coeff possible 2) 8 r) ≤ 340/1000000 := by
  change (∑ r∈S,value r) ≤ _
  rw [split_sum hq]
  have rest := sum_le_sum (s:=S.erase 65537) (g:=fun _ => (335:ℚ)/1000000)
    (fun r hr => ThirteenS2.linear (pr r (mem_of_mem_erase hr)) (least r (mem_of_mem_erase hr)))
  have count : (S.erase 65537).card=1 := by rw [card_erase_of_mem hq,size]
  simp only [sum_const,count,one_nsmul] at rest
  have q : value 65537 ≤ 5/1000000 := ThirteenRates.fermat
  change (∑ r∈S.erase 65537,value r) ≤ _ at rest
  linarith

/-- The exceptional prime 6841 can occur only once. -/
theorem sum_large {S : Finset ℕ} (hq : 65537∈S)
    (pr : ∀ r∈S,r.Prime) (least : ∀ r∈S,3310≤r) :
    (∑ r∈S,trunc possible (coeff possible 2) 8 r) ≤ 5/1000000
      + (4/5)*(ThirteenSmooth.sigma S-1/65537)
      + (44*((S.card:ℚ)-1)+18)/1000000 := by
  let F := S.erase 65537
  have positive : 0<S.card := card_pos.mpr ⟨_,hq⟩
  have count : (F.card:ℚ)=(S.card:ℚ)-1 := by
    rw [show F.card=S.card-1 from card_erase_of_mem hq, Nat.cast_sub (by omega)]
    norm_num
  have reciprocal : (∑ r∈F,1/(r:ℚ))=ThirteenSmooth.sigma S-1/65537 := by
    have split := split_sum hq (fun r => 1/(r:ℚ))
    change ThirteenSmooth.sigma S = 1/65537 + ∑ r∈F,1/(r:ℚ) at split
    linarith
  have rate (r : ℕ) (hr : r∈F) : value r ≤
      (4/5)*(1/(r:ℚ)) + 44/1000000 + (if r=6841 then 18/1000000 else 0) := by
    have h := ThirteenRates.linear (pr r (mem_of_mem_erase hr)) (least r (mem_of_mem_erase hr))
    change value r ≤ _ at h
    by_cases bad : r=6841 <;> simp only [bad,if_true,if_false] at h ⊢ <;>
      linarith only [h,show ((4/5:ℚ)/r)=(4/5)*(1/(r:ℚ)) from by ring]
  have extra : (∑ r∈F, if r=6841 then (18:ℚ)/1000000 else 0) ≤ 18/1000000 := by
    simp only [sum_ite_eq']
    split <;> norm_num
  have result := sum_le_sum rate
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,reciprocal,count] at result
  change (∑ r∈S,value r) ≤ _
  rw [split_sum hq]
  have q : value 65537 ≤ 5/1000000 := ThirteenRates.fermat
  change value 65537 + ∑ r∈F,value r ≤ _
  linarith

end ThirteenLinear

namespace ThirteenFinish
open Finset ThirteenS2

theorem impossible {n : ℕ} {S P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hP : ∀ q,q∈P ↔ q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1)
    (low : ∀ q,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (qmem : 65537∈S) (adm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (rate : (∏ z∈S,((z:ℚ)+1)/(z-2-S.card))≤2101/2097)
    (no8191 : ¬(8191∣n ∧ ¬8191^2∣n)) (sc : 2≤S.card) (up : S.card≤4)
    (missing : 7927∉P → S.card=2)
    (height : 256≤n.factorization 2) (base : base0⊆P) : False := by
  classical
  have pr (r : ℕ) (hr : r∈S) := ((hS r).mp hr).1
  have min0 := KernelRestriction.kernel_min_card (fun z hz => ⟨pr z hz,adm z hz⟩) rate
  have least (r : ℕ) (hr : r∈S) : 2626≤r := by have := min0 r hr; omega
  have sg := ThirteenSmooth.sigma_bound pr (fun z h => (adm z h).2) rate
  have small : ThirteenSmooth.sigma S<1 := sg.trans_lt (by
    apply (div_lt_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℚ) S.card])
  have mer := ThirteenRates.mersenne
  have used0 : ∀r∈base0,r∉free0 → ∃q∈base0,r∣q+1 := ThirteenForest.occupied_without_7927
  have used1 : ∀r∈base1,r∉free1 → ∃q∈base1,r∣q+1 := by
    rw [show base1=({3,5,7,19,31,223,991,1783,7927}:Finset ℕ) by decide]
    exact ThirteenForest.occupied_with_7927
  have extend : base0⊆base1 := subset_insert _ _
  by_cases has : 7927∈P
  · have incl : base1⊆P := insert_subset has base
    have yes : 7927∈P → 7927∈base1 := fun _ => mem_insert_self _ _
    by_cases two : S.card=2
    · have g := ThirteenGain.deficit hn hS hP height (L:=2626) (by decide) least incl
      have t := ThirteenBounds.tails sc 2626 (by decide) sg
      have h := ThirteenForest.physical_bound hn hS hP low incl extend yes no8191
        used1 least small (fun c => (allowance c:ℚ)/1000000) (fun _ _ => by positivity)
        (fun hC hc hk hm ht he => charged_present hC hc hk hm ht he)
      rw [charged_total1] at h
      have sum := ThirteenLinear.sum_two qmem two pr least
      linarith only [g,h,t,sum,mer,endpoint_present]
    · have large := ThirteenBounds.lower_pair qmem (show 3≤S.card by omega) adm rate
      have g := ThirteenGain.deficit hn hS hP height (L:=3310) (by decide) large incl
      have t := ThirteenBounds.tails sc 3310 (by decide) sg
      have h := ThirteenForest.physical_bound hn hS hP low incl extend yes no8191
        used1 large small (fun c => (ThirteenRates.chargeAllowance c:ℚ)/1000000)
        (fun _ _ => by positivity)
        (fun hC hc hk hm ht he => ThirteenRates.charged hC hc hk hm ht he)
      change _ ≤ _+∑ c∈({19,1783,7927}:Finset ℕ),(ThirteenRates.chargeAllowance c:ℚ)/1000000 at h
      rw [ThirteenRates.charged_total] at h
      have sum := ThirteenLinear.sum_large qmem pr large
      have G : (∏ p∈base1,(1+1/(p:ℚ)))/2=268435456/268542979 := by decide +kernel
      rw [G] at g
      rcases (show S.card=3 ∨ S.card=4 by omega) with sz|sz <;>
        rw [sz] at sum sg <;> norm_num only [Nat.cast_ofNat] at sum sg <;>
        linarith only [g,h,t,sum,sg,mer]
  · have two := missing has
    have h := ThirteenForest.physical_bound hn hS hP low base (Subset.rfl) (fun h => (has h).elim)
      no8191 used0 least small (fun c => (allowance c:ℚ)/1000000) (fun _ _ => by positivity)
      (fun hC hc hk hm ht he => charged_absent hC hc hk hm ht he)
    rw [charged_total0] at h
    have g := ThirteenGain.deficit hn hS hP height (L:=2626) (by decide) least base
    have t := ThirteenBounds.tails sc 2626 (by decide) sg
    have sum := ThirteenLinear.sum_two qmem two pr least
    linarith only [g,h,t,sum,mer,endpoint_absent]

end ThirteenFinish

namespace ThirteenFinish
open Finset

/-- The bound does not require any residue condition on the exponent of 65537. -/
theorem bounded {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (prod : (∏ z∈S,((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (low : ∀ q,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n)
    (h31 : 31∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (q2 : 65537^2∣n) (h8191 : ¬(8191∣n ∧ ¬8191^2∣n))
    (loCard : 2≤S.card) (hiCard : S.card≤4)
    (branch : ¬(7927∣n ∧ ¬7927^2∣n) → S.card=2) : padicValNat 2 n ≤ 255 := by
  classical
  by_contra! large
  have height : 256≤n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact large
  let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  have hP (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := mem_filter
  have simple {p : ℕ} (pr : p.Prime) (ot : p≠2) (dvd : p∣n) (nonsq : ¬p^2∣n) : p∈P :=
    (hP p).mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dvd,hn.2.ne'⟩,ot,
      Erdos1052R1H2.fact_one hn.2.ne' pr dvd nonsq⟩
  have qmem : 65537∈S := (hS 65537).mpr ⟨by norm_num,by decide,q2⟩
  have h7927case (outside : 7927∉P) : S.card=2 := by
    apply branch
    rintro ⟨dvd,no⟩
    exact outside (simple (by norm_num) (by decide) dvd no)
  have floor := KernelRestriction.kernel_min_card
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) prod
  have small (p : ℕ) (pr : p.Prime) (ot : p≠2) (hd : p∣n) (le : p≤1783) : p∈P := by
    apply simple pr ot hd
    intro sq
    have bound := floor p ((hS p).mpr ⟨pr,ot,sq⟩)
    clear * - bound le loCard
    omega
  have base : ThirteenS2.base0⊆P := by
    intro p pm
    simp only [ThirteenS2.base0,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply small <;> first | assumption | norm_num
  exact impossible hn hS hP low qmem adm prod h8191 loCard hiCard h7927case height base

end ThirteenFinish

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1.H2 := by
  refine ⟨255,?_⟩
  intro n hn _ S hS adm prod _ h3 h5 h7 h19 _ _ _ h31 low h223 h991 h1783 _ _ loCard
    _ q2 _ _ h8191 hiCard branch _
  exact ThirteenFinish.bounded hn hS adm prod low h3 h5 h7 h19 h31 h223 h991 h1783 q2
    h8191 loCard hiCard branch
