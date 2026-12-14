import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
import Mathlib

/-! The mixed Fermat case of reduction #68932.

For a = b*m with b = 2^(2^j) and m odd, split 2^a+1 into 2^b+1 and its
geometric quotient. A quotient component with zero 3-adic valuation would
have abundance (1+1/x)/(1+1/x^m) for x = 2^b. Isolate its smallest possible
Mersenne leaf 2*x-1. Congruences eliminate the first possible successors,
so this leaf and the remaining forest fall short of the required abundance.

The component decomposition, charge classification, and obstruction for the
component containing 11 are adapted from #68932, which draws on #46557,
#51201 and #62421. -/

namespace OMA.Mixed68932
open OMA.ThirteenComposite
open scoped BigOperators

def NoZero (b u : ℕ) : Prop := ∀ (T : Finset ℕ),
    (∀ q∈T,q.Prime ∧ q≠2 ∧ q≠3) →
    (∀ p∈T,∀ q,q.Prime → q≠2 → q∣p+1 → q∈T) →
    (∀ q∈T,∀ p∈T,∀ r∈T,q∣p+1 → q∣r+1 → p=r) →
    (∏ p∈T,(1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)

namespace EvenTower
open Finset E11ThreeTowerData
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_stages {b r : ℕ} (ob : Even b) (skip : NoZero b r) (orr : Odd r)
    (hb : 51≤b) (hr : 2≤r) :
    ∃ (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ),
      1*(∏i,C i)=2^(b*r)+1 ∧ (∑i,d i)=b*r ∧
      (C 0:ℚ)*1=F 0*(2:ℚ)^(d 0) ∧
      (∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) ∧
      (∀i,32/33≤F i) ∧
      (∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Even b ∧ NoZero b u ∧ 3≤b ∧ 2≤u ∧
        1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) ∧
      (∀i,F i≤1+1/(2:ℚ)^51) ∧ (∀i,1≤(1+1/(2:ℚ)^51)*F i) ∧ 1<F 0 ∧ C 0=2^b+1 := by
  let bump (n : ℕ) : ℚ := 1+1/(2:ℚ)^n
  let corr (b u : ℕ) : ℚ := bump (b*u)/bump b
  let c0 := 2^b+1
  have h0 : 2^b+1=1*c0 := by simp [c0]
  obtain ⟨c1,h1⟩ := extract_step b orr
  have l1 := le_mul b hr
  let C : Fin 2 → ℕ := ![c0,c1]
  let d : Fin 2 → ℕ := ![b,b*r-b]
  let F : Fin 2 → ℚ := ![bump b,corr b r]
  have tel : 1*(c0*c1)=2^(b*r)+1 := by rw [←mul_assoc,←h0,←h1]
  have zeroScalar : (c0:ℚ)*1=bump b*(2:ℚ)^b := by
    have spec : bump b*(2:ℚ)^b=(2:ℚ)^b+1 := bump_spec b
    rw [spec,mul_comm]
    exact_mod_cast h0.symm
  have haveFirst : (32/33:ℚ)≤bump b := (by norm_num : (32/33:ℚ)≤1).trans (bump_one b)
  have nextUpper {d u : ℕ} (hd : 51≤d) (hu : 2≤u) : corr d u≤bump 51 :=
    (corr_bounds (by omega : 5≤d) hu).2.trans (bump_one 51)
  have nextLower {d u : ℕ} (hd : 51≤d) : 1≤bump 51*corr d u := by
    have pos : 0≤corr d u := by unfold corr; exact div_nonneg (bump_pos _).le (bump_pos _).le
    calc 1 ≤ bump (d*u) := bump_one _
         _ = bump d*corr d u := by
           have nz : bump d≠0 := (bump_pos d).ne'
           unfold corr
           field_simp [nz]
         _ ≤ bump 51*corr d u := mul_le_mul_of_nonneg_right (bump_anti hd) pos
  refine ⟨C,d,F,?_,?_,zeroScalar,?_,?_,?_,?_,?_,?_,rfl⟩
  · simpa [C,Fin.prod_univ_two,Nat.mul_assoc] using tel
  · simp [d,Fin.sum_univ_two]
    omega
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact step_scalar hr h1
  · intro i
    fin_cases i <;> first | exact haveFirst | exact (corr_bounds (by omega : 5≤b) hr).1
  · intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact ⟨(corr_bounds (b:=b) (by omega) hr).2,b,r,ob,skip,by omega,hr,reciprocal b r⟩
  · intro i
    change F i≤bump 51
    fin_cases i <;> first | exact bump_anti hb | exact nextUpper hb hr
  · intro i
    change 1≤bump 51*F i
    fin_cases i
    · exact one_le_mul_of_one_le_of_one_le (bump_one 51) (bump_one b)
    · exact nextLower hb
  · change 1 < 1+1/(2:ℚ)^b
    have pp : (0:ℚ)<1/(2:ℚ)^b := by positivity
    linarith


end EvenTower

namespace EvenForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent (component_set component_primes component_factorization)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem unique_root {I : Type*} [Fintype I] [DecidableEq I] {S q : ℕ}
    (C : I → ℕ) (hprod : 1*∏ i,C i =S) (hq : q.Prime) (_hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣ ∏ i,C i := (hq.dvd_mul.mp hS).resolve_left
    hq.not_dvd_one
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact ((mul_dvd_mul hj hi).trans hd).mul_left 1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem membership_partition {I : Type*} {Q : Finset ℕ} {S : ℕ} (T : I → Finset ℕ)
    (up : ∀ q∈Q, q∣S ∨ ∃ r∈Q, q∣r+1 ∧ q<r)
    (root : ∀ q∈Q, q∣S → ∃! i, q∈T i)
    (edge : ∀ i, ∀ q∈Q, ∀ r∈Q, q∣r+1 → (q∈T i ↔ r∈T i)) :
    ∀ q∈Q, ∃! i, q∈T i := by
  classical
  intro q hq
  by_contra bad
  let Z := Q.filter (fun x => ¬∃! i, x∈T i)
  have hZ : Z.Nonempty := ⟨q,mem_filter.mpr ⟨hq,bad⟩⟩
  let m := Z.max' hZ
  obtain ⟨hmQ,hm⟩ := mem_filter.mp (Z.max'_mem hZ)
  change ¬∃! i,m∈T i at hm
  rcases up m hmQ with hs | ⟨r,hr,hd,hmr⟩
  · exact hm (root m hmQ hs)
  have hgood : ∃! i,r∈T i := by
    by_contra hn
    have hrZ : r∈Z := mem_filter.mpr ⟨hr,hn⟩
    exact (not_le_of_gt hmr) (Z.le_max' r hrZ)
  obtain ⟨i,hi,uniq⟩ := hgood
  exact hm ⟨i,(edge i m hmQ r hr hd).mpr hi,
    fun j hj => uniq j ((edge j m hmQ r hr hd).mp hj)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem grouped {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*32768*(∏ q∈Q,(q+1))=2^(a+1)*19683*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : 1*∏ i,C i=2^a+1) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) := by
  classical
  let S := 2^a+1
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣19683 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=9) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,_,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    change C i∣2^a+1
    rw [←src]
    exact (dvd_prod_of_mem C (mem_univ i)).mul_left 1
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*19683*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^15 at hh
        exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow hh)))
    · obtain ⟨r,hr,hd⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have h2 := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ r hr).1 (hQ r hr).2.1 hd
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨r,hr,hd,by omega⟩
  have ru (q : ℕ) (hq : q∈Q) (hs : q∣S) : ∃! i, q∈T i := by
    obtain ⟨i,hi,hu⟩ := unique_root C src (hQ q hq).1 (hQ q hq).2.2 hs
      (sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2))
    exact ⟨i,(rootT i q hq hs).mpr hi,fun j hj => hu j ((rootT j q hq hs).mp hj)⟩
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),?_,?_,qU⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by dsimp [S]; positivity)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣(2^a+1)*32768*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨32768,by change (2^a+1)*32768*(∏ q∈Q,(q+1))=((2^a+1)*(∏ q∈Q,(q+1)))*32768; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end EvenForest

namespace EvenForest

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
    (sub : ∀ i,T i ⊆ Q) (part : ∀ q∈Q, ∃! i,q∈T i) (f : ℕ → ℕ) :
    (∏ i, ∏ q∈T i,f q) = ∏ q∈Q,f q := by
  classical
  let color (q : ℕ) := if h : q∈Q then (part q h).choose else (0:Fin 2)
  have hc (q : ℕ) (hq : q∈Q) : q∈T (color q) := by simpa [color,hq] using (part q hq).choose_spec.1
  have fiber (i : Fin 2) : T i=Q.filter (fun q => color q=i) := by
    ext q
    constructor
    · intro hq
      have hQ := sub i hq
      exact mem_filter.mpr ⟨hQ,(part q hQ).unique (hc q hQ) hq⟩
    · intro h
      obtain ⟨hQ,e⟩ := mem_filter.mp h
      exact e ▸ hc q hQ
  simp_rw [fiber]
  exact Finset.prod_fiberwise_of_maps_to (g:=color) (t:=univ) (fun q _ => mem_univ _) f

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem val_mul {x y : ℕ} (h : 0<x) (k : 0<y) (p : ℕ) :
    (x*y).factorization p=x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul h.ne' k.ne',Finsupp.add_apply]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 1*(∏i,X i)*32768=2^(a+1)*19683*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+14=a ∧ (∑i,(X i).factorization 3)=9 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (1:ℕ).factorization p+(∑i,(X i).factorization p)+(32768:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(19683:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (1*(∏i,X i)*32768).factorization p=(2^(a+1)*19683*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (1:ℕ).factorization 2=0 by decide +kernel, show (32768:ℕ).factorization 2=15 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (19683:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (1:ℕ).factorization 3=0 by decide +kernel, show (32768:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (19683:ℕ).factorization 3=9 by decide +kernel] at hthree
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance_lt_three_halves {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime)
    (E : (2^a+1)*32768*(∏ q∈Q,(q+1))=2^(a+1)*19683*(∏q∈Q,q)) :
    (∏q∈Q,(1+1/(q:ℚ)))<3/2 := by
  have hp : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).pos
  rw [abundance hQ]
  apply (div_lt_iff₀ (by exact_mod_cast hp)).mpr
  have bound : 2*(∏ q∈Q,(q+1)) < 3*(∏ q∈Q,q) := by
    by_contra! bad
    have sm : 2*(2^(a+1)*19683) < 3*((2^a+1)*32768) := by rw [pow_succ]; omega
    have lt := Nat.mul_lt_mul_of_pos_right sm hp
    have ge := Nat.mul_le_mul_left ((2^a+1)*32768) bad
    nlinarith only [lt,ge,E]
  have cast : (2:ℚ)*((∏q∈Q,(q+1) : ℕ):ℚ)<3*((∏q∈Q,q : ℕ):ℚ) := by exact_mod_cast bound
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem data {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3)

    (E : (2^a+1)*32768*(∏ q∈Q,(q+1))=2^(a+1)*19683*(∏ q∈Q,q))
    (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ)
    (src : 1*(∏i,C i)=2^a+1) (degree : (∑i,d i)=a)
    (head : (C 0:ℚ)*1=F 0*(2:ℚ)^(d 0))
    (subsequent : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) (upper : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Even b ∧ NoZero b u ∧ 3≤b ∧ 2≤u ∧
      1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
 (above : 1<F 0) (small : F 0≤1+1/(2:ℚ)^51) :
    ∃ (T : Fin 2→Finset ℕ) (v : Fin 2→ℕ),
      (∀i,T i⊆Q) ∧ (∀q∈Q,∃!i,q∈T i) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      (∑i,v i)=9 ∧
      (∀i,(∑q∈T i,(q+1).factorization 3)+0≤v i) ∧
      (∀i,1≤(∏ p ∈ T i,(((p:ℚ)+1)/p)) ∧ (∏ p ∈ T i,(((p:ℚ)+1)/p))<2) ∧
      (∀i,let X:=(∏ p ∈ T i,(((p:ℚ)+1)/p))*F i
        (v i=2 ∧ X=9/8) ∨ (v i=7 ∧ X=2187/2048)) ∧
      (∀q : ℕ,q.Prime → q≠2 → q≠3 → q∣C 0 → q∈T 0) := by
  classical
  obtain ⟨T,sub,part,fac,closed,unique⟩ := grouped hQ E C src
  let X (i : Fin 2) := C i * ∏ q∈T i,(q+1)
  let t (i : Fin 2) := (X i).factorization 2
  let g (i : Fin 2) := (X i).factorization 3
  let v (i : Fin 2) := g i
  let A (i : Fin 2) : ℚ := ∏ q∈T i,(1+1/(q:ℚ))
  have cpos (i : Fin 2) : 0<C i := by
    have h : C i∣2^a+1 := by rw [←src]; exact (dvd_prod_of_mem C (mem_univ i)).mul_left 1
    exact Nat.pos_of_dvd_of_pos h (by positivity)
  have xpos (i : Fin 2) : 0<X i :=
    Nat.mul_pos (cpos i) (Finset.prod_pos fun q _ => by omega)
  have ef : 1*(∏i,X i)*32768=2^(a+1)*19683*(∏q∈Q,q) := by
    have hc : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,split_product sub part]
    calc _ = (1*∏i,C i)*32768*(∏q∈Q,(q+1)) := by rw [hc]; ring
         _ = _ := by rw [src,E]
  obtain ⟨sum2,sum3⟩ := budgets hQ X xpos ef
  have sumv : (∑i,v i)=9 := sum3
  have sumd : (∑i,t i)+14=∑i,d i := by rw [degree]; exact sum2
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 2) : 1≤A i := Finset.one_le_prod (fun q _ => one q)
  have hA3 (i : Fin 2) : A i<3/2 :=
    (Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ)) (sub i)
      (fun q _ => by positivity) (fun q _ _ => one q)).trans_lt
        (abundance_lt_three_halves (fun q hq => (hQ q hq).1) E)
  have hAl (i : Fin 2) : A i<2 := (hA3 i).trans (by norm_num)
  have raw (i : Fin 2) : A i*(C i:ℚ)=3^(g i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := Finset.prod_pos (fun q hq => (hQ q (sub i hq)).1.pos)
    have he : (C i:ℚ)*((∏q∈T i,(q+1) : ℕ):ℚ) =
        (2:ℚ)^(t i)*3^(g i)*((∏q∈T i,q : ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [abundance (fun q hq => (hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [he]
  have value (i : Fin 2) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    by_cases h : i=0
    · subst i
      rw [mul_one] at head
      rw [mul_assoc, ←head]
      exact raw 0
    · rw [mul_assoc,←subsequent i h]
      exact raw i
  have positive (i : Fin 2) : 1≤v i := by
    by_cases hi : i=0
    · subst i
      by_contra! hz
      have eq := value 0
      rw [show v 0=0 by omega,pow_zero,one_mul] at eq
      have gt : 1<A 0*F 0 := above.trans_le (le_mul_of_one_le_left (by linarith) (hA 0))
      have ub : A 0*F 0<2 := by
        have h := mul_le_mul_of_nonneg_left small (zero_le_one.trans (hA 0))
        have lim := hA3 0
        norm_num at h lim
        linarith
      by_cases hd : d 0 < t 0
      · have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : d 0+1≤t 0)
        rw [pow_succ,←eq] at h
        exact (not_le_of_gt (mul_lt_mul_of_pos_right ub (by positivity : (0:ℚ)<2^(d 0)))) (by simpa [mul_comm] using h)
      · have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : t 0≤d 0)
        have big := mul_lt_mul_of_pos_right gt (by positivity : (0:ℚ)<2^(d 0))
        linarith
    obtain ⟨hF,b,u,hbo,hskip,hb,hu,he⟩ := tail i hi
    by_contra! hn
    have hz : (X i).factorization 3=0 := by simpa [v,g,hi] using (show v i=0 by omega)
    have hclosed : ∀p∈T i,∀q,q.Prime → q≠2 → q∣p+1 → q∈T i := by
      intro p hp q pr h2 hdiv
      by_cases h3 : q=3
      · subst q
        have hd : 3∣X i :=
          (hdiv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)).mul_left (C i)
        have hbad := Nat.prime_three.factorization_pos_of_dvd (xpos i).ne' hd
        omega
      · exact closed i p hp q pr h2 h3 hdiv
    have obs : A i ≠ 1/F i := by
      rw [he]
      exact hskip (T i) (fun q hq => hQ q (sub i hq)) hclosed
        (fun q hq p hp r hr => unique q (sub i hq) p (sub i hp) r (sub i hr))
    exact (not_le_of_gt hn) (FourGeometricBlocks.positive_charge (hA i) (hAl i)
      (by linarith [upper i]) hF (value i) obs)
  have squares (i : Fin 2) (p : ℕ) (hp : p∈T i) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (q3 : q≠3)
      (_ : q∣p+1) : ¬q^2∣p+1 := by
    intro bad
    have off : q∉({3}:Finset ℕ) := by simpa using q3
    have bk : ∀r, r.Prime → r∣19683 → r∈({3}:Finset ℕ) :=
      prime_dvd_prime_pow (e:=9) Nat.prime_three
    have pair (r : ℕ) (hr : r∈Q) := And.intro (hQ r hr).1 (hQ r hr).2.1
    have dv := (show q*q∣p+1 by simpa [pow_two] using bad).trans
      (dvd_prod_of_mem (fun q : ℕ => q+1) (sub i hp))
    exact S_sq pair bk E pr q2 off (dv.mul_left _)
  have actual (i : Fin 2) : A i=(∏ p ∈ T i,(((p:ℚ)+1)/p)) := by
    apply Finset.prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (hQ q (sub i hq)).1.ne_zero
    field_simp
  have scalar := E11TwoScalar.two_blocks v t d A F positive sumv sumd hA upper value
  refine ⟨T,v,sub,part,closed,unique,squares,sumv,?_,?_,?_,?_⟩
  · intro i
    have pp : (∏q∈T i,(q+1))≠0 := (Finset.prod_pos (fun q _ => by omega)).ne'
    change (∑q∈T i,(q+1).factorization 3)+0≤(X i).factorization 3
    dsimp only [X]
    rw [Nat.factorization_mul (cpos i).ne' pp,Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q _ => by omega)]
    omega
  · intro i; rw [←actual]; exact ⟨hA i,hAl i⟩
  · intro i; rw [←actual]; exact scalar i
  · intro q pr h2 h3 dvd
    have hd : q ∣ X 0 := dvd.trans (dvd_mul_right _ _)
    have f := fac 0
    change X 0=2^(t 0)*3^(g 0)*(∏p∈T 0,p) at f
    rw [f] at hd
    rcases pr.dvd_mul.mp hd with h | h
    · rcases pr.dvd_mul.mp h with h | h
      · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)))
      · exact False.elim (h3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow h)))
    · obtain ⟨p,pm,pd⟩ := (pr.prime.dvd_finsetProd_iff _).mp h
      exact ((Nat.prime_dvd_prime_iff_eq pr (hQ p (sub 0 pm)).1).mp pd).symm ▸ pm

end EvenForest


namespace EvenPair
open Finset E5RemainderLeaves

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem impossible {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (eleven : 11∈Q) (no31 : 31∉Q)
    (E : (2^a+1)*32768*(∏q∈Q,(q+1))=2^(a+1)*19683*(∏q∈Q,q))
    (C d : Fin 2→ℕ) (F : Fin 2→ℚ) (source : 1*(∏i,C i)=2^a+1) (degrees : (∑i,d i)=a)
    (head : (C 0:ℚ)*1=F 0*(2:ℚ)^(d 0)) (next : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i))
    (lowerF : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃b u : ℕ,Even b ∧ NoZero b u ∧ 3≤b ∧ 2≤u ∧
         1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (upperF : ∀i,F i≤1+1/(2:ℚ)^51) (recipF : ∀i,1≤(1+1/(2:ℚ)^51)*F i) (above : 1<F 0)
    (seed : ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q∣C 0 ∧ 3∣q+1 ∧ 4∣q-1) : False := by
  classical
  obtain ⟨T,v,sub,part,closed,unique,square,sumv,spend,arange,rates,root0⟩ :=
    EvenForest.data hQ E C d F source degrees head next lowerF tail above (upperF 0)
  let A (i : Fin 2) := ∏ p ∈ T i,(((p:ℚ)+1)/p)
  let W (i : Fin 2) := ∑q∈T i,(q+1).factorization 3
  obtain ⟨i,has,_⟩ := part 11 eleven
  have ord (q : ℕ) (hq : q∈T i) := hQ q (sub i hq)
  have uniq (q : ℕ) (hq : q∈T i) (p : ℕ) (hp : p∈T i) (r : ℕ) (hr : r∈T i) :=
    unique q (sub i hq) p (sub i hp) r (sub i hr)
  have form : (∏q∈T i,(1+1/(q:ℚ)))=A i := by
    apply prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (ord q hq).1.ne_zero
    field_simp
  rcases rates i with ⟨hc,val⟩ | ⟨_,val⟩
  · have win := E11TwoScalar.window (zero_le_one.trans (arange i).1) (arange i).2.le
      (by norm_num : (9/8:ℚ)≤2) val (upperF i) (recipF i)
    have sp := spend i
    have cost : W i≤2 := by change W i+0≤v i at sp; omega
    apply E11NineEnd.no_window (T i) ord has (closed i) uniq (square i) cost
    · intro w2
      have ni : i≠0 := by
        intro eq
        obtain ⟨q,qp,q2,q3,qc,qpay,mod4⟩ := seed
        have here : q∈T i := by rw [eq]; exact root0 q qp q2 q3 qc
        have shape (p : ℕ) (pm : p∈T i) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31 :=
          ⟨(ord p pm).1,(ord p pm).2.1,(ord p pm).2.2,by rintro rfl; exact no31 (sub i pm)⟩
        obtain ⟨z,_,hz,payers⟩ := E1052FiveLeaves.classify_nine_eighths_component shape (closed i) uniq has w2
          (by change 9/8-1/32768≤A i; linarith [win.1])
          (by change A i≤9/8+1/32768; linarith [win.2])
        rcases payers q here qpay with hq | hq <;> omega
      rw [form]
      have mon := mul_le_mul_of_nonneg_left (tail i ni).1 (zero_le_one.trans (arange i).1)
      change A i*F i=9/8 at val
      change A i*F i≤A i*1 at mon
      linarith
    · rw [form]; linarith [win.1]
    · exact form ▸ win.2
  · have win := E11TwoScalar.window (zero_le_one.trans (arange i).1) (arange i).2.le
      (by norm_num : (2187/2048:ℚ)≤2) val (upperF i) (recipF i)
    have inc : ({11}:Finset ℕ)⊆T i := by simpa using has
    have bound : (1+1/(11:ℚ))≤∏ q∈T i,(1+1/(q:ℚ)) := by
      simpa using (prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ)) inc
        (fun _ _ => by positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity)))
    rw [form] at bound
    linarith [win.2]


end EvenPair

namespace EvenPair
theorem no_factorization {a b m : ℕ} {Q : Finset ℕ}
    (hq : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) (eleven : 11∈Q) (no31 : 31∉Q)
    (E : (2^a+1)*32768*(∏q∈Q,(q+1))=2^(a+1)*19683*(∏q∈Q,q))
    (eq : a=b*m) (ev : Even b) (hb : 51≤b) (om : Odd m) (hm : 2 ≤ m) (gap : NoZero b m) : False := by
  obtain ⟨C,d,F,src,deg,head,nxt,lo,tail,hi,recip,above,init⟩ := EvenTower.two_stages ev gap om hb hm
  rw [eq] at E
  apply impossible hq eleven no31 E C d F src deg head nxt lo tail hi recip above
  have evmod : b%2=0 := Nat.even_iff.mp ev
  obtain ⟨q,qp,qd,qr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ (OMA.ThirteenComposite.EvenPair.two_pow_mod_three_even evmod)
  have q2 : q≠2 := by
    intro h; subst q
    have h2 : 2∣2^b := dvd_pow_self _ (by omega)
    omega
  refine ⟨q,qp,q2,by omega,init ▸ qd,by omega,?_⟩
  exact OMA.ThirteenComposite.EvenPair.two_pow_succ_dvd_sub_one (s:=1) qp q2 qd (by simpa using (even_iff_two_dvd.mp ev))
end EvenPair

theorem step_of_gap (gap : ∀ j u : ℕ, 5 ≤ j → 2 ≤ u → NoZero (2^(2^j)) u) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro a U ha avoid pr seed eqn payer extra mult mixed
  obtain ⟨j,m,hj,hm,odd,ax,fermat,leaves⟩ := mixed
  obtain ⟨hQ,has,skip,E⟩ := OMA.ThirteenComposite.EvenPair.restore pr eqn
  have high : 51 ≤ (2:ℕ)^(2^j) := (by decide : 51 ≤ (2:ℕ)^32).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) hj))
  have ev : Even ((2:ℕ)^(2^j)) := Even.pow_of_ne_zero (by decide : Even 2) (by positivity)
  exact (EvenPair.no_factorization hQ has skip E ax ev high odd hm (gap j m hj hm)).elim

end OMA.Mixed68932

namespace OMA.Mixed68932

theorem base_mod_ten (j : ℕ) (hj : 2 ≤ j) : 2^(2^j) % 10 = 6 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2+(k+1)=(2+k)+1 by omega, pow_succ (2:ℕ) (2+k), pow_mul, Nat.pow_mod]
    rw [ih]

theorem eleven_dvd_next (j : ℕ) (hj : 2 ≤ j) :
    11 ∣ 2 * mersenne (2^(2^j)+1)-1 := by
  set b := 2^(2^j)
  have rem : b%10=6 := base_mod_ten j hj
  have form : b+2=10*(b/10)+8 := by omega
  have r : 2^(b+2)%11=3 := by
    rw [form,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have pos : 0 < (2:ℕ)^(b+1) := by positivity
  have dbl : (2:ℕ)^(b+2) = 2^(b+1)*2 := pow_succ _ _
  change 11 ∣ 2*(2^(b+1)-1)-1
  omega

end OMA.Mixed68932

namespace OMA.Mixed68932

/-- The first four even multiples of the smallest Mersenne leaf cannot be successors. -/
theorem first_successor_gap {b p : ℕ} (ev : Even b) (hb : 3 ≤ b)
    (h11 : 11 ∣ 2 * mersenne (b+1) - 1) (hp : p.Prime) (h2 : p ≠ 2)
    (h3 : ¬ 3 ∣ p+1) (hd : mersenne (b+1) ∣ p+1) :
    10 * mersenne (b+1) ≤ p+1 := by
  let r := mersenne (b+1)
  have hr : r + 1 = 2 ^ (b+1) := succ_mersenne _
  have rlarge : 15 ≤ r := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ b+1 by omega)
    norm_num at h
    omega
  obtain ⟨s, hs⟩ := ev
  let y := 2^s
  have yy : r+1=2*(y*y) := by
    rw [hr,hs, pow_succ, pow_add]
    dsimp [y]; ring
  have r3 : r%3=1 := by
    have t : 2^(b+1)%3=2 := by
      rw [show b+1=2*s+1 by omega,pow_succ,pow_mul,Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  obtain ⟨k, hk⟩ := hd
  change p+1 = r*k at hk
  change 10*r ≤ p+1
  by_contra! small
  have klt : k < 10 := Nat.lt_of_mul_lt_mul_left (show r*k<r*10 by rw [←hk,mul_comm r 10]; exact small)
  have re : r%2=1 := by omega
  have pe := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have ke : k%2=0 := by
    have hh := congrArg (fun n : ℕ => n%2) hk
    change (p+1)%2=(r*k)%2 at hh
    rw [Nat.mul_mod,re,one_mul,Nat.mod_mod] at hh
    omega
  have ks : k=2 ∨ k=4 ∨ k=6 ∨ k=8 := by
    have kn : k ≠ 0 := fun h => by rw [h, Nat.mul_zero] at hk; omega
    omega
  rcases ks with h | h | h | h <;> subst k
  · change 11 ∣ 2*r-1 at h11
    have he : 2*r-1=p := by omega
    have hd' : 11 ∣ p := he ▸ h11
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp hd'
    omega
  · have hd' : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd'
    omega
  · exact h3 (by omega)
  · have hy : 1 ≤ y := Nat.one_le_pow _ _ (by decide)
    have hf : p = (4*y-3)*(4*y+3) := by
      have ht : 4*y-3+3=4*y := by omega
      nlinarith only [hk,yy,congrArg (fun n : ℕ => n*(4*y+3)) ht]
    have hy2 : 2 ≤ y := by
      by_contra! h
      have e : y=1 := by omega
      rw [e] at yy; omega
    have hdvd : 4*y-3 ∣ p := ⟨4*y+3,hf⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · omega
    · have hpos : 0 < 4*y-3 := by omega
      have hgt := Nat.mul_lt_mul_of_pos_left (show 1 < 4*y+3 by omega) hpos
      omega

end OMA.Mixed68932

/- The zero-charge forest with the Mersenne leaf `p₀ = 2^(b+1)-1` present.

Let `b` be even and `x = 2^b`. A forest of primes above three, closed under odd
successor factors and with unique suppliers, cannot have abundance
`(1+1/x)/(1+1/x^u)`. Closure keeps the factor three out of every successor.

Every prime exceeds `x`. If `p₀` is absent, `no_zero_forest` of #68932 applies.
Otherwise remove `p₀` and run the path bound on the rest. The new leaves are the
old Mersenne leaves and at most one prime `q` with `p₀ ∣ q+1`.

* `first_successor_gap` gives `q+1 ≥ 10p₀`; the bound below uses only `q ≥ 8p₀-1`.
* The other Mersenne leaves have odd exponents at least `b+3`. The leaf
  `2^(b+3)-1` is bounded alone, and the rest by `leaf_bound` above `2^(b+3)`.

The total is about `1+31/(32x)`, below `(1+1/x)/(1+1/x^2)` for `x ≥ 256`. -/

namespace OMA.Mixed68932.Mass

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

private theorem two_pow_mod_three {m : ℕ} (h : Even m) : 2^m % 3 = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [← two_mul, pow_mul, Nat.pow_mod]
  norm_num

private theorem beta_le {q : ℕ} {Y : ℚ} (hY : 2 < Y) (hq : Y ≤ q) :
    ((q:ℚ)+1)/((q:ℚ)-1) ≤ (Y+1)/(Y-1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem prod_le_single {S : Finset ℕ} {f : ℕ → ℚ} {c : ℚ} (one : 1 ≤ c)
    (sub : ∀ q ∈ S, ∀ r ∈ S, q = r) (le : ∀ q ∈ S, f q ≤ c) : ∏ q ∈ S, f q ≤ c := by
  rcases S.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · simpa [h] using one
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun r hr => sub r hr q hq⟩,
      Finset.prod_singleton]
    exact le q hq

set_option maxHeartbeats 4000000 in
private theorem numeric {X : ℚ} (hX : 256 ≤ X) :
    (1+1/(2*X-1)) * (((16*X-9)+1)/((16*X-9)-1) * (((8*X-1)+1)/((8*X-1)-1) *
      (4*(8*X)/(4*(8*X)-3)))) < (1+1/X)/(1+1/X^2) := by
  have d1 : 0 < 2*X-1 := by linarith
  have d2 : 0 < 16*X-10 := by linarith
  have d3 : 0 < 8*X-2 := by linarith
  have d4 : 0 < 32*X-3 := by linarith
  have x0 : 0 < X := by linarith
  have eL : (1+1/(2*X-1)) * (((16*X-9)+1)/((16*X-9)-1) * (((8*X-1)+1)/((8*X-1)-1) *
      (4*(8*X)/(4*(8*X)-3)))) =
      (2*X*((16*X-8)*(8*X*(32*X)))) / ((2*X-1)*((16*X-10)*((8*X-2)*(32*X-3)))) := by
    field_simp
    ring
  have eR : (1+1/X)/(1+1/X^2) = X*(X+1)/(X^2+1) := by
    field_simp
  rw [eL, eR, div_lt_div_iff₀ (by positivity) (by positivity)]
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ X = t + 256 := ⟨X-256, by linarith, by ring⟩
  nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5,
    pow_nonneg ht 6]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The zero-charge forest of an even block `b ≥ 8` has no abundance
`(1+1/2^b)/(1+1/2^(b*u))`, whether or not the leaf `mersenne (b+1)` is present.
The only arithmetic input is that `11` divides `2*mersenne (b+1)-1`. -/
theorem no_mixed_forest {b u : ℕ} (ev : Even b) (hb : 8 ≤ b) (hu : 2 ≤ u)
    (eleven : 11 ∣ 2 * mersenne (b+1) - 1)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  have no3 (q : ℕ) (hq : q ∈ Q) : ¬ 3 ∣ q+1 := fun h =>
    (hQ 3 (closed q hq 3 Nat.prime_three (by decide) h)).2.2 rfl
  by_cases skip : mersenne (b+1) ∈ Q
  swap
  · exact OMA.ThirteenComposite.ForestMersenneTail.no_zero_forest ev (by omega) hu Q skip
      (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) closed unique
  intro value
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = mersenne (b+1) := ⟨_, rfl⟩
  rw [← hp0] at skip
  obtain ⟨X, hX⟩ : ∃ X : ℚ, X = (2:ℚ)^b := ⟨_, rfl⟩
  rw [← hX] at value
  have X256 : (256:ℚ) ≤ X := by
    rw [hX]
    calc (256:ℚ) = 2^8 := by norm_num
      _ ≤ 2^b := pow_le_pow_right₀ (by norm_num) hb
  have N256 : 256 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have p0succ : p0 + 1 = 2 * 2^b := by rw [hp0, succ_mersenne, pow_succ, mul_comm]
  have p0cast : (p0:ℚ) = 2*X - 1 := by
    have h := congrArg (fun n : ℕ => (n:ℚ)) p0succ
    push_cast at h
    rw [hX]
    linarith
  have h8 : (2:ℚ)^(b+3) = 8*X := by rw [hX]; ring
  have bev : b % 2 = 0 := Nat.even_iff.mp ev
  -- Every prime of `Q` lies above `2^b`.
  have single (q : ℕ) (hq : q ∈ Q) : 1 + 1/(q:ℚ) ≤ ∏ p ∈ Q, (1+1/(p:ℚ)) := by
    have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hq
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
      (fun i _ => by positivity) (fun i _ _ => by
        have h : 0 ≤ 1/(i:ℚ) := by positivity
        linarith)
    simpa using h
  have below : ∏ p ∈ Q, (1+1/(p:ℚ)) < 1 + 1/X := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/X^u := by positivity
    linarith
  have large (q : ℕ) (hq : q ∈ Q) : 2^b < q := by
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (hQ q hq).1.pos
    have hqB : (q:ℚ) ≤ X := by rw [hX]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [single q hq]
  -- The supplier of `p₀` is at least `10p₀-1` by `first_successor_gap`; `8p₀-1` suffices.
  have parent (q : ℕ) (hq : q ∈ Q) (hd : p0 ∣ q+1) : 8 * p0 ≤ q + 1 := by
    have h := first_successor_gap ev (by omega) eleven (hQ q hq).1 (hQ q hq).2.1 (no3 q hq)
      (by rw [← hp0]; exact hd)
    rw [← hp0] at h
    omega
  -- The path bound on `Q` without `p₀`.
  obtain ⟨g, hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let Q' := Q.erase p0
  have sub (p : ℕ) (hp : p ∈ Q') : p ∈ Q := Finset.mem_of_mem_erase hp
  have path := path_bound g β Q'.card Q' rfl (fun p hp => (hQ p (sub p hp)).1.pos)
    (fun p hp hc => by
      have h := two_mul_le (hQ _ (sub _ hc)).1 (hQ _ (sub _ hc)).2.1 (hQ p (sub p hp)).1
        (hQ p (sub p hp)).2.1 (hg p).1
      have := (hQ _ (sub _ hc)).1.two_le
      omega)
    (fun p hp r hr hc he =>
      unique (g p) (sub _ hc) p (sub p hp) r (sub r hr) (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p (sub p hp)).1.two_le)
    (fun p hp hc => B_step (hQ _ (sub _ hc)).1.two_le
      (two_mul_le (hQ _ (sub _ hc)).1 (hQ _ (sub _ hc)).2.1 (hQ p (sub p hp)).1
        (hQ p (sub p hp)).2.1 (hg p).1))
  let L := Q'.filter (fun q => g q ∉ Q')
  have leafQ (q : ℕ) (hq : q ∈ L) : q ∈ Q := sub q (Finset.mem_filter.mp hq).1
  have leafne (q : ℕ) (hq : q ∈ L) : q ≠ p0 :=
    Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1
  -- A leaf not supplying `p₀` is a Mersenne prime.
  have classify (q : ℕ) (hq : q ∈ L) (hnd : ¬ p0 ∣ q+1) : ∃ e, q+1 = 2^e := by
    obtain ⟨hQ'q, hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q = 1 := by
      by_contra hn
      obtain ⟨hprime, hodd, _⟩ := (hg q).2.2.1 hn
      have mem := closed q (sub q hQ'q) (g q) hprime hodd (hg q).1
      have eq : g q = p0 := by
        by_contra hne
        exact hgq (Finset.mem_erase.mpr ⟨hne, mem⟩)
      exact hnd (eq ▸ (hg q).1)
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  let L1 := L.filter (fun q => p0 ∣ q+1)
  let L2 := L.filter (fun q => ¬ p0 ∣ q+1)
  let L2a := L2.filter (fun q => q = 2^(b+3)-1)
  let L2b := L2.filter (fun q => ¬ q = 2^(b+3)-1)
  have βnn (S : Finset ℕ) (hS : ∀ q ∈ S, q ∈ Q) : 0 ≤ ∏ q ∈ S, β q :=
    Finset.prod_nonneg (fun q hq => by
      have h := (hQ q (hS q hq)).1.two_le
      have h' : (2:ℚ) ≤ q := by exact_mod_cast h
      exact div_nonneg (by linarith) (by linarith))
  have one_le {Y : ℚ} (hY : 2 < Y) : 1 ≤ (Y+1)/(Y-1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  -- The supplier leaf.
  have hL1 : ∏ q ∈ L1, β q ≤ ((16*X-9)+1)/((16*X-9)-1) := by
    apply prod_le_single (one_le (by linarith))
    · intro q hq r hr
      obtain ⟨hqL, hqd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hrL, hrd⟩ := Finset.mem_filter.mp hr
      exact unique p0 skip q (leafQ q hqL) r (leafQ r hrL) hqd hrd
    · intro q hq
      obtain ⟨hqL, hqd⟩ := Finset.mem_filter.mp hq
      have h := parent q (leafQ q hqL) hqd
      have h' : (8:ℚ)*p0 ≤ q+1 := by exact_mod_cast h
      exact beta_le (by linarith) (by rw [p0cast] at h'; linarith)
  -- The Mersenne leaf of exponent `b+3`.
  have hL2a : ∏ q ∈ L2a, β q ≤ ((8*X-1)+1)/((8*X-1)-1) := by
    apply prod_le_single (one_le (by linarith))
    · intro q hq r hr
      rw [(Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hr).2]
    · intro q hq
      have hq1 : q + 1 = 2^(b+3) := by
        have := (Finset.mem_filter.mp hq).2
        have : 0 < 2^(b+3) := by positivity
        omega
      have hc : (q:ℚ) + 1 = 8*X := by rw [← h8]; exact_mod_cast hq1
      exact beta_le (by linarith) (by linarith)
  -- The remaining Mersenne leaves lie above `2^(b+3)`.
  have hL2b : ∏ q ∈ L2b, β q ≤ 4*(8*X)/(4*(8*X)-3) := by
    have ob3 : Odd (b+3) := ev.add_odd (by decide)
    have h := OMA.ThirteenComposite.ForestMersenneTail.leaf_bound ob3 (by omega) L2b (fun q hq => by
      obtain ⟨hq2, hne⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hnd⟩ := Finset.mem_filter.mp hq2
      have hqQ := leafQ q hqL
      obtain ⟨e, he⟩ := classify q hqL hnd
      have ql := large q hqQ
      have eo : e % 2 = 1 := by
        by_contra h
        have m3 := two_pow_mod_three (m := e) (Nat.even_iff.mpr (by omega))
        have h3 : 3 ∣ q := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hqQ).1).mp h3
        omega
      have eb : b < e := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
      have e1 : e ≠ b+1 := by
        rintro rfl
        apply leafne q hqL
        have := pow_succ 2 b
        omega
      have e3 : e ≠ b+3 := by
        rintro rfl
        exact hne (by omega)
      have big := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+4 ≤ e by omega)
      have s4 : 2^(b+4) = 2^(b+3)*2 := by rw [← pow_succ]
      have pos : 0 < 2^(b+3) := by positivity
      exact ⟨(hQ q hqQ).1, by omega, e, he⟩)
    rw [h8] at h
    exact h
  -- Assemble the bound.
  have total : ∏ p ∈ Q, (1+1/(p:ℚ)) ≤
      (1+1/(2*X-1)) * (((16*X-9)+1)/((16*X-9)-1) * (((8*X-1)+1)/((8*X-1)-1) *
        (4*(8*X)/(4*(8*X)-3)))) := by
    have c2 : 0 ≤ ((8*X-1)+1)/((8*X-1)-1) := zero_le_one.trans (one_le (by linarith))
    have c1 : 0 ≤ ((16*X-9)+1)/((16*X-9)-1) := zero_le_one.trans (one_le (by linarith))
    have sL2b : ∀ q ∈ L2b, q ∈ Q := fun q hq =>
      leafQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have sL2a : ∀ q ∈ L2a, q ∈ Q := fun q hq =>
      leafQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    calc ∏ p ∈ Q, (1+1/(p:ℚ))
        = (1+1/(p0:ℚ)) * ∏ p ∈ Q', (1+1/(p:ℚ)) :=
          (Finset.mul_prod_erase Q (fun p : ℕ => 1+1/(p:ℚ)) skip).symm
      _ ≤ (1+1/(p0:ℚ)) * ∏ q ∈ L, β q :=
          mul_le_mul_of_nonneg_left path (by positivity)
      _ = (1+1/(2*X-1)) * ((∏ q ∈ L1, β q) * ((∏ q ∈ L2a, β q) * ∏ q ∈ L2b, β q)) := by
          rw [p0cast, Finset.prod_filter_mul_prod_filter_not L2,
            Finset.prod_filter_mul_prod_filter_not L]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by
            have : 0 < 2*X-1 := by linarith
            positivity)
          exact mul_le_mul hL1 (mul_le_mul hL2a hL2b (βnn L2b sL2b) c2)
            (mul_nonneg (βnn L2a sL2a) (βnn L2b sL2b)) c1
  have mono : (1+1/X)/(1+1/X^2) ≤ (1+1/X)/(1+1/X^u) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hi := one_div_le_one_div_of_le (by positivity : 0 < X^2)
      (pow_le_pow_right₀ (by linarith : 1 ≤ X) hu)
    linarith
  have num := numeric X256
  linarith

end OMA.Mixed68932.Mass

namespace OMA.Mixed68932

theorem noZero {b u : ℕ} (ev : Even b) (hb : 8 ≤ b) (hu : 2 ≤ u)
    (eleven : 11 ∣ 2 * mersenne (b+1) - 1) : NoZero b u :=
  fun T hT closed unique => Mass.no_mixed_forest ev hb hu eleven T hT closed unique

/-- End-to-end check: the gap closes the registered H2 of #68932. -/
theorem h2_closed :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 :=
  step_of_gap fun j _ hj hu => noZero
    (Even.pow_of_ne_zero (by decide : Even 2) (by positivity))
    ((by decide : 8 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_right (by decide)
      ((by decide : 3 ≤ 2^5).trans (Nat.pow_le_pow_right (by decide) hj))))
    hu (eleven_dvd_next j (by omega))

end OMA.Mixed68932

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 := OMA.Mixed68932.h2_closed
