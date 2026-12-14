import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1_H1_R1
import Mathlib

-- Reuses the three-component abundancy proof and its supporting lemmas from
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1.lean.
-- A finite bound on the prime support and total multiplicity bounds the exponent.

namespace BinarySourceComponent

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- After grouping, only two and three can occur outside the simple component. -/
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

namespace ForestMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
theorem no_zero_component {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := leaf_bound hb hb3 L (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hA : A ≤ 4*B/(4*B-3) := graham.trans ht
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
theorem no_zero_forest {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hb hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end ForestMersenneTail

open scoped BigOperators

namespace FourGeometricBlocks

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A block of zero charge would have the reciprocal of its correction as its
abundance. The Mersenne-tail bound excludes precisely that value. -/
theorem positive_charge {v t d : ℕ} {A F : ℚ} (hA : 1 ≤ A) (hAs : A < 2)
    (hF : 1/2 < F) (hFs : F ≤ 1)
    (value : A*F*(2:ℚ)^d=3^v*2^t) (obstruction : A ≠ 1/F) : 1 ≤ v := by
  by_contra! hzero
  have hv : v=0 := by omega
  rw [hv,pow_zero,one_mul] at value
  have hFp : 0 < F := by linarith
  have hupper : A*F < 2 := by
    have h := mul_le_mul_of_nonneg_left hFs (show 0 ≤ A by linarith)
    linarith
  have hlower : 1/2 < A*F := hF.trans_le (le_mul_of_one_le_left hFp.le hA)
  have he : d=t := by
    rcases lt_trichotomy d t with h | e | h
    · have hpow : (2:ℚ)^(d+1) ≤ 2^t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ←value] at hpow
      have hlt := mul_lt_mul_of_pos_right hupper (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow]
    · exact e
    · have hpow : (2:ℚ)^(t+1) ≤ 2^d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hpow
      have hlt := mul_lt_mul_of_pos_right hlower (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow,value]
  rw [he] at value
  apply obstruction
  apply (eq_div_iff hFp.ne').mpr
  apply mul_right_cancel₀ (show (2:ℚ)^t ≠ 0 by positivity)
  simpa using value

end FourGeometricBlocks

namespace E1052ElevenForced
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cap_mono :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    ∀ {q r : ℕ} (_hq : 2 ≤ q) (_hqr : q ≤ r),
    cap r ≤ cap q := by
  intro cap q r hq hqr
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have b : (q:ℚ) ≤ r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<r-1) (by linarith : (0:ℚ)<q-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma raw_le_cap :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    ∀ {q : ℕ} (_hq : 2 ≤ q),
    1+1/(q:ℚ) ≤ cap q := by
  intro cap q hq
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have e : (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by field_simp
  unfold cap
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma weight_eq_of_not_small :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}
    ∀ {p : ℕ} (_hp : p ∉ small),
    weight p=cap p := by
  intro cap weight small p hp
  simp only [small, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  rcases hp with ⟨h3,h7,h5,h19,h37,h73,h23,h47,h31,h61,h127,h53,h71⟩
  simp only [weight,if_neg h3,if_neg h7,if_neg h5,if_neg h19,if_neg h37,if_neg h73,if_neg h23,if_neg h47,if_neg h31,if_neg h61,if_neg h127,if_neg h53,if_neg h71]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem weight_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let _small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}
    ∀ {p : ℕ} (_hprime : p.Prime) (_h3 : p≠3) (_h7 : p≠7),
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p := by
  intro cap weight small p hprime h3 h7
  by_cases hs : p ∈ small
  · simp only [small, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight,cap] at *
  · have eq : weight p=cap p := weight_eq_of_not_small hs
    rw [eq]
    exact ⟨raw_le_cap hprime.two_le,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem active_closed :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let active : Finset ℕ := {5,19,37,73,23,47,31,61,127,53,71}
    ∀ {c : ℕ} (_h : c∈active),
    (∀ k : Fin 8, (c*k.val-1).Prime → (1+1/(c:ℚ))*weight (c*k.val-1) ≤ weight c) ∧
    2 ≤ 8*c-1 ∧ (1+1/(c:ℚ))*cap (8*c-1) ≤ weight c := by
  intro cap weight active c h
  simp only [active,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem weight_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let _small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}
    let _active : Finset ℕ := {5,19,37,73,23,47,31,61,127,53,71}
    ∀ {p c : ℕ} (_hp : p.Prime) (_hp3 : p ≠ 3) (_hp7 : p ≠ 7) (_hc3 : c≠3) (_hc7 : c≠7) (_hd : c ∣ p+1) (_hw : weight c ≠ cap c),
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  intro cap weight small active p c hp hp3 hp7 hc3 hc7 hd hw
  have hs : c ∈ small := by
    by_contra h
    exact hw (weight_eq_of_not_small h)
  have ha : c ∈ active := by
    simp only [small,active,Finset.mem_insert,Finset.mem_singleton] at hs ⊢
    tauto
  have h := active_closed ha
  obtain ⟨k,hk⟩ := hd
  have eq : p=c*k-1 := by omega
  by_cases hb : k<8
  · have result := h.1 ⟨k,hb⟩
    change (c*k-1).Prime → (1+1/(c:ℚ))*weight (c*k-1) ≤ weight c at result
    rw [←eq] at result
    exact result hp
  · have mul := Nat.mul_le_mul_left c (by omega : 8≤k)
    rw [Nat.mul_comm c 8] at mul
    have d := (weight_bounds hp hp3 hp7).2.trans (cap_mono h.2.1 (by omega : 8*c-1≤p))
    exact (mul_le_mul_of_nonneg_left d (by positivity)).trans h.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem regular_bound :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let regularRate : ℚ := 95/94
    ∀ {q : ℕ} (_hq : q.Prime) (_h2 : q≠2) (_h5 : q≠5) (_h7 : q≠7) (_h11:q≠11) (_h17:q≠17) (_h23:q≠23) (_h47:q≠47) (_h3 : 3 ∣ q+1) (_hs : ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3),
    weight q ≤ regularRate^((q+1).factorization 3) := by
  intro cap weight regularRate q hq h2 h5 h7 h11 h17 h23 h47 h3 hs
  by_cases hl : 191≤q
  · have wd := (weight_bounds hq (by omega) h7).2
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    have hu : (1:ℚ) ≤ regularRate := by norm_num [regularRate]
    calc
      weight q ≤ cap 191 := wd.trans (cap_mono (by decide) hl)
      _ ≤ regularRate := by norm_num [cap, regularRate]
      _ = regularRate^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu hv
  · have check : ∀ p : Fin 191, p.val.Prime → p.val≠2 → p.val≠5 →
          p.val≠7 → p.val≠11 → p.val≠17 → p.val≠23 → p.val≠47 →
          3 ∣ p.val+1 → (∀ r ∈ (p.val+1).primeFactors, r=2 ∨ r=3) →
          weight p.val ≤ regularRate^((p.val+1).factorization 3) := by decide +kernel
    exact check ⟨q,by omega⟩ hq h2 h5 h7 h11 h17 h23 h47 h3 hs

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem mixed_bound :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let regularRate : ℚ := 95/94
    ∀ (S : Finset ℕ) (_roots : ∀ q ∈ S, q.Prime ∧ q≠2 ∧ q≠7 ∧ q≠11 ∧ q≠17 ∧ 3 ∣ q+1 ∧
        ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3) (_budget : ∑ q ∈ S,(q+1).factorization 3 ≤ 7),
    ∏ q ∈ S, weight q ≤ (128/97:ℚ)*(18/17)*(36/35)*regularRate^4 := by
  intro cap weight regularRate S roots budget
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := weight p / regularRate
  have hunit : (1:ℚ) ≤ regularRate := by norm_num [regularRate]
  have hfix : ∀ p ∈ ({5,23,47}:Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num [correction,regularRate,weight]
  have hq (q : ℕ) (hq : q∈S) : weight q ≤ regularRate^(v q)*
      (if q=5 then correction 5 else 1)*(if q=23 then correction 23 else 1)*
      (if q=47 then correction 47 else 1) := by
    obtain ⟨pr,h2,h7,h11,h17,h3,hs⟩ := roots q hq
    by_cases a : q=5
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    have val : weight q≤regularRate^((q+1).factorization 3) := regular_bound pr h2 a h7 h11 h17 b c h3 hs
    simpa [a,b,c,v] using val
  have factor (p : ℕ) (hp : p ∈ ({5,23,47}:Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 5 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S,regularRate^(v q)) ≤ regularRate^7 := by
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hunit budget
  have pos (p : ℕ) (hp : p∈({5,23,47}:Finset ℕ)) :
      0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact zero_le_one.trans (hfix p hp) | norm_num
  have posWeight (q : ℕ) (h : q ∈ S) : 0 ≤ weight q := by
    obtain ⟨pr,_,h7,_,_,hd,_⟩ := roots q h
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (weight_bounds pr (by omega) h7).1
  have bound := Finset.prod_le_prod posWeight hq
  simp only [prod_mul_distrib] at bound
  have p5 := pos 5 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, regularRate^(v q) :=
    prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc
    _ ≤ _ := bound
    _ ≤ regularRate^7*correction 5*correction 23*correction 47 := by
      gcongr
    _ = _ := by norm_num [regularRate,correction,weight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem three_budget {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠3) (odd : a%2=1)
    (E : (2^a+1)*8192*∏ p∈Q,(p+1)=2^(a+1)*6561*∏ p∈Q,p) :
    ∑ q∈Q,(q+1).factorization 3 ≤ 7 := by
  have h3seed : 3 ∣ 2^a+1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr odd)
    simpa only [one_pow] using h
  have hn : 3 * (∏ q∈Q,(q+1)) ∣ 2^(a+1)*6561*∏ q∈Q,q := by
    rw [←E]
    exact mul_dvd_mul (h3seed.trans (dvd_mul_right _ _)) (dvd_refl _)
  have nz (q : ℕ) (hq : q∈Q) : q ≠ 0 := (hQ q hq).1.ne_zero
  have pos (q : ℕ) (_ : q∈Q) : q+1≠0 := by omega
  have hp : (∏ q∈Q,q) ≠ 0 := prod_ne_zero_iff.mpr nz
  have hs : (∏ q∈Q,(q+1)) ≠ 0 := prod_ne_zero_iff.mpr pos
  have hr : 2^(a+1)*6561*(∏ q∈Q,q) ≠ 0 := Nat.mul_ne_zero (by positivity) hp
  have v := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by decide : 3≠0) hs) hr).mpr hn 3
  have hq0 (q : ℕ) (hq : q∈Q) : q.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq (show Nat.Prime 3 by decide) (hQ q hq).1).mp d).symm)
  have ht : (2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow d))
  have hk : Nat.factorization 6561 3=8 := by decide +kernel
  have hthree : Nat.factorization 3 3=1 := by decide +kernel
  have hz : ∑ q∈Q,q.factorization 3=0 := sum_eq_zero hq0
  rw [Nat.factorization_mul (by decide) hs, Finsupp.add_apply, hthree,
    Nat.factorization_prod_apply pos, Nat.factorization_mul (by positivity) hp, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
    Nat.factorization_prod_apply nz, ht, hk, hz] at v
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- An odd exponent in the residual exponent-eleven balance forces eleven. -/
theorem eleven_after_strip :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let _weight (q : ℕ) : ℚ :=
      if q=3 then 1 else
      if q=7 then 1 else
      if q=5 then 128/97 else
      if q=19 then 320/291 else
      if q=37 then 304/291 else
      if q=73 then 296/291 else
      if q=23 then 18/17 else
      if q=47 then 36/35 else
      if q=31 then 256/243 else
      if q=61 then 248/243 else
      if q=127 then 96/95 else
      if q=53 then 36/35 else
      if q=71 then 48/47 else
      cap q
    let _regularRate : ℚ := 95/94
    ∀ {a : ℕ} {Q : Finset ℕ} (_ha : 10≤a) (_odd : a%2=1) (_hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠7 ∧ q≠17) (_E : (2^a+1)*8192*∏ p∈Q,(p+1) = 2^(a+1)*6561*∏ p∈Q,p),
    11∈Q := by
  intro cap weight regularRate a Q ha odd hQ E
  classical
  by_contra h11
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c∣6561 → c∈({3}:Finset ℕ) at bk
  have hb (p : ℕ) (hp : p∈Q) : 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p :=
    weight_bounds (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩)
    bk (by decide) E weight hb (fun p hp c hc hd _ hne =>
      weight_step (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
        (hQ c hc).2.2.1 (hQ c hc).2.2.2.1 hd hne)
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q∈M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hpr hc2 hd
    exact hnd ((mem_singleton.mp (leaf q hql c hpr hc2 hd)) ▸ hd)
  have mB := mersenne_bound weight M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have hp : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1,(hb q hq).2⟩)
    (by norm_num [weight])
  have sub : T⊆Q := (filter_subset _ _).trans hL
  have tb := three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) odd E
  have sm : ∑ q∈T,(q+1).factorization 3 ≤ 7 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have tB := mixed_bound T (fun q h => by
    obtain ⟨pr,h2,h3,h7,h17⟩ := hQ q (sub h)
    exact ⟨pr,h2,h7,fun he => h11 (he ▸ sub h),h17,(mem_filter.mp h).2,
      fun c hc => or_iff_not_imp_left.mpr (fun hc2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 c (Nat.prime_of_mem_primeFactors hc)
          hc2 (Nat.dvd_of_mem_primeFactors hc)))⟩) sm
  have eq : (∏ q∈T,weight q)*(∏ q∈M,weight q)=∏ q∈L,weight q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←eq] at main
  have mp : 0 ≤ ∏ q∈M,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1
  have tp : 0 ≤ ∏ q∈T,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (sub h)).1
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q∈T,weight q)*(∏ q∈M,weight q)) ≤
      (1025/1024)*(8192/6561)*(((128/97)*(18/17)*(36/35)*regularRate^4)*
      ((weight 3*weight 7*weight 31*weight 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [weight,regularRate]
  exact (not_lt_of_ge main) upper

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The simple odd prime factors in the original exponent-eleven balance contain eleven
whenever the two-adic exponent is odd. -/
theorem eleven_in_simple_primes {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P) (odd : a%2=1)
    (E : (2^a+1)*(1+3^11)*∏ p∈P,(p+1) = 2^(a+1)*3^11*∏ p∈P,p) : 11∈P := by
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have hF := E1052Strip.forced_fixed s1 s7
  have E' := E1052Strip.strip_eleven hF E
  have low := ElevenLeaves.twelve_after_strip (fun q hq => hP q (sdiff_subset hq)) E'
  apply (sdiff_subset : P \ {7,17,67,83,331,661} ⊆ P)
  apply eleven_after_strip (by omega) odd _ E'
  intro q hq
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
  exact ⟨(hP q hq).1,(hP q hq).2,fun e => h3 (e ▸ hq),
    fun e => hn (by simp [e]),fun e => hn (by simp [e])⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Eleven divides every unitary-perfect integer whose sole repeated odd prime is three
with exponent eleven, provided the two-adic exponent is odd. -/
theorem eleven_dvd_unitary (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (odd : padicValNat 2 n%2=1) : 11 ∣ n := by
  have hn0 : n≠0 := h.2.ne'
  have hs : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hi : ¬ 2 ≤ n.factorization r := fun hh =>
      hr3 ((hiff r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hp3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn0⟩
  have ha : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP,E⟩ := kernel_balance_one h hp3 (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r∈({3}:Finset ℕ)) := by simp
  rw [he,ha] at E
  have hp := eleven_in_simple_primes hP h3P odd E
  exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)

end E1052ElevenForced

namespace E11ThreeBlockScalar

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem degree_cap {v t d : ℕ} (hv : 1 ≤ v) (hv6 : v ≤ 6)
    {A F : ℚ} (hA : 1 ≤ A) (hF : 32/33 ≤ F)
    (value : A * F * 2^d = (3:ℚ)^v * 2^t) : d ≤ t + 3*v/2 := by
  by_contra! h
  have small : (3:ℚ)^v < (32/33)*(2:ℚ)^(3*v/2+1) := by
    interval_cases v <;> norm_num
  have large : (2:ℚ)^(t+(3*v/2+1)) ≤ 2^d :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at large
  have hFpos : 0 ≤ F := by linarith
  have mult := hF.trans (le_mul_of_one_le_left hFpos hA)
  have hcomp := mul_le_mul_of_nonneg_right mult (show (0:ℚ) ≤ 2^d by positivity)
  rw [value] at hcomp
  have hfrac := mul_le_mul_of_nonneg_left large (show (0:ℚ) ≤ 32/33 by norm_num)
  have tiny := mul_lt_mul_of_pos_right small (show (0:ℚ) < 2^t by positivity)
  nlinarith only [tiny,hcomp,hfrac]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Three positive charges of total eight attain their exact binary deficits:
two components have normalized abundance nine eighths, one has 81/64. -/
theorem three_blocks (v t d : Fin 3 → ℕ) (A F : Fin 3 → ℚ)
    (pos : ∀i,1≤v i) (total : ∑i,v i=8) (degrees : (∑i,t i)+12=∑i,d i)
    (one : ∀i,1≤A i) (correction : ∀i,32/33≤F i)
    (value : ∀i,A i*F i*2^(d i)=(3:ℚ)^(v i)*2^(t i)) :
    ∀i, (v i=2 ∧ A i*F i=9/8) ∨ (v i=4 ∧ A i*F i=81/64) := by
  have hv : v 0+v 1+v 2=8 := by simpa [Fin.sum_univ_three,add_assoc] using total
  have hd : (t 0+t 1+t 2)+12=d 0+d 1+d 2 := by simpa [Fin.sum_univ_three,add_assoc] using degrees
  have p0 := pos 0
  have p1 := pos 1
  have p2 := pos 2
  have cap (i : Fin 3) (small : v i≤6) := degree_cap (pos i) small (one i) (correction i) (value i)
  have c0 := cap 0 (by omega)
  have c1 := cap 1 (by omega)
  have c2 := cap 2 (by omega)
  have floors : 12≤3*v 0/2+3*v 1/2+3*v 2/2 := by omega
  have table : ∀ x y z : Fin 7, 1≤x.val → 1≤y.val → 1≤z.val →
      x.val+y.val+z.val=8 → 12≤3*x.val/2+3*y.val/2+3*z.val/2 →
      (x.val=2 ∨ x.val=4) ∧ (y.val=2 ∨ y.val=4) ∧ (z.val=2 ∨ z.val=4) := by
    decide +kernel
  have ev := table ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ ⟨v 2,by omega⟩ p0 p1 p2 hv floors
  change (v 0=2 ∨ v 0=4) ∧ (v 1=2 ∨ v 1=4) ∧ (v 2=2 ∨ v 2=4) at ev
  have ha (i : Fin 3) : (v i=2 ∨ v i=4) ∧ d i=t i+3*(v i)/2 := by
    have all : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases all with rfl|rfl|rfl
    · exact ⟨ev.1,by omega⟩
    · exact ⟨ev.2.1,by omega⟩
    · exact ⟨ev.2.2,by omega⟩
  intro i
  obtain ⟨c,dk⟩ := ha i
  have x := value i
  rcases c with c|c
  · left
    rw [c] at dk x
    norm_num at dk x
    rw [dk,pow_add] at x
    have h := mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
      (show A i*F i*8 * 2^(t i) = 9*2^(t i) by nlinarith only [x])
    exact ⟨c,by linarith⟩
  · right
    rw [c] at dk x
    norm_num at dk x
    rw [dk,pow_add] at x
    have h := mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
      (show A i*F i*64 * 2^(t i) = 81*2^(t i) by nlinarith only [x])
    exact ⟨c,by linarith⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_bounds {A F : ℚ} (one : 1≤A) (eq : A*F=9/8)
    (highF : F≤1+1/(2:ℚ)^51) (lowF : 1≤(1+1/(2:ℚ)^51)*F) :
    9/8-1/32768≤A ∧ A≤9/8+1/(2:ℚ)^50 := by
  have a := mul_le_mul_of_nonneg_left highF (show 0≤A by linarith)
  have b := mul_le_mul_of_nonneg_left lowF (show 0≤A by linarith)
  norm_num at a b ⊢
  constructor <;> nlinarith only [eq,a,b]

end E11ThreeBlockScalar

namespace E11ThreeTowerData

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_pos :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    0 < bump n := by
  intro bump n
  unfold bump
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_one :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    1 ≤ bump n := by
  intro bump n
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_spec :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  intro bump n
  unfold bump
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_anti :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ {a b : ℕ} (_h : a ≤ b),
    bump b ≤ bump a := by
  intro bump a b h
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corr_bounds :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u),
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  intro bump corr b u hb hu
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ (b u : ℕ),
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  intro bump corr b u
  simp [corr, bump, pow_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stage_data :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u) (_ob : Odd b),
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') := by
  intro bump corr b u hb hu ob
  exact ⟨(corr_bounds hb hu).2, b, u, ob, by omega, hu, reciprocal b u⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem step_scalar :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u c : ℕ} (_hu : 2 ≤ u) (_hc : 2^(b*u)+1 = (2^b+1)*c),
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  intro bump corr b u c hu hc
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    have spec (m : ℕ) : bump m*(2:ℚ)^m=(2:ℚ)^m+1 := bump_spec m
    simpa only [spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end E11ThreeTowerData

namespace E11ThreeTower

open Finset
open E11ThreeTowerData


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem split_three (L : List ℕ) (long : 3 ≤ L.length) (positive : L.prod ≠ 0)
    (large : ∀ x ∈ L, 2 ≤ x) :
    ∃ r s u : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ 2 ≤ u ∧ L.prod = r * s * u := by
  rcases L with _ | ⟨r, L⟩
  · simp at long
  rcases L with _ | ⟨s, L⟩
  · simp at long
  rcases L with _ | ⟨z, L⟩
  · simp at long
  have hz : 2 ≤ z := large z (by simp)
  have hn : L.prod ≠ 0 := by
    intro h
    simp [h] at positive
  have hmul : z ≤ z * L.prod := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left z (show 1 ≤ L.prod by omega)
  refine ⟨r, s, z * L.prod, large r (by simp), large s (by simp), hz.trans hmul, ?_⟩
  simp [Nat.mul_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group any three or more prime factors into three odd multipliers. One
of them is at least 51 as soon as the original product exceeds 50 cubed. -/
theorem three_factors {a : ℕ} (oa : Odd a) (ha : 50^3<a)
    (many : 3≤a.primeFactorsList.length) :
    ∃b r s : ℕ, Odd b ∧ Odd r ∧ Odd s ∧ 51≤b ∧ 2≤r ∧ 2≤ s ∧ a=b*r*s := by
  have nz : a≠0 := by omega
  have prod := Nat.prod_primeFactorsList nz
  obtain ⟨r,s,u,hr,hs,hu,split⟩ := split_three a.primeFactorsList many
    (by rwa [prod]) (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le)
  have eq : a=r*s*u := prod.symm.trans split
  obtain ⟨ors,ou⟩ := Nat.odd_mul.mp (eq ▸ oa)
  obtain ⟨orr,os⟩ := Nat.odd_mul.mp ors
  have large : 51≤r ∨ 51≤ s ∨ 51≤u := by
    by_contra! small
    have lim := Nat.mul_le_mul (Nat.mul_le_mul (show r≤50 by omega) (show s≤50 by omega))
      (show u≤50 by omega)
    norm_num at ha lim
    omega
  rcases large with l|l|l
  · exact ⟨r,s,u,orr,os,ou,l,hs,hu,eq⟩
  · exact ⟨s,r,u,os,orr,ou,l,hr,hu,eq.trans (by ring)⟩
  · exact ⟨u,r,s,ou,orr,os,l,hr,hs,eq.trans (by ring)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The three successive odd geometric factors and all their correction bounds. -/
theorem three_stages :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let _corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b r s : ℕ} (_ob : Odd b) (_orr : Odd r) (_os : Odd s) (_hb : 51≤b) (_hr : 2≤r) (_hs : 2≤ s),
    ∃ (C d : Fin 3 → ℕ) (F : Fin 3 → ℚ),
      3*(∏i,C i)=2^(b*r*s)+1 ∧ (∑i,d i)=b*r*s ∧
      (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0) ∧
      (∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) ∧
      (∀i,32/33≤F i) ∧
      (∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Odd b ∧ 3≤b ∧ 2≤u ∧
        1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) ∧
      (∀i,F i≤1+1/(2:ℚ)^51) ∧ (∀i,1≤(1+1/(2:ℚ)^51)*F i) := by
  intro bump corr b r s ob orr os hb hr hs
  obtain ⟨c0,h0⟩ : (3:ℕ)∣2^b+1 := by
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 ob
  obtain ⟨c1,h1⟩ := extract_step b orr
  obtain ⟨c2,h2⟩ := extract_step (b*r) os
  have l1 := le_mul b hr
  have l2 := le_mul (b*r) hs
  let C : Fin 3 → ℕ := ![c0,c1,c2]
  let d : Fin 3 → ℕ := ![b,b*r-b,b*r*s-b*r]
  let F : Fin 3 → ℚ := ![bump b,corr b r,corr (b*r) s]
  have tel : 3*(c0*c1*c2)=2^(b*r*s)+1 := by
    calc _ = ((3*c0)*c1)*c2 := by ring
         _ = _ := by rw [←h0,←h1,←h2]
  have zeroScalar : (c0:ℚ)*3=bump b*(2:ℚ)^b := by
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
           have nz : bump d ≠ 0 := (bump_pos d).ne'
           unfold corr
           field_simp [nz]
         _ ≤ bump 51*corr d u := mul_le_mul_of_nonneg_right (bump_anti hd) pos
  refine ⟨C,d,F,?_,?_,zeroScalar,?_,?_,?_,?_,?_⟩
  · simpa [C,Fin.prod_univ_three,Nat.mul_assoc] using tel
  · simp [d,Fin.sum_univ_three]
    omega
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact step_scalar hr h1 | exact step_scalar hs h2
  · intro i
    fin_cases i <;> first | exact haveFirst | exact (corr_bounds (by omega : 5≤b) hr).1 |
      exact (corr_bounds (by omega : 5≤b*r) hs).1
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact stage_data (by omega : 5≤b) hr ob |
      exact stage_data (by omega : 5≤b*r) hs (ob.mul orr)
  · intro i
    change F i≤bump 51
    fin_cases i <;> first | exact bump_anti hb | exact nextUpper hb hr | exact nextUpper (hb.trans l1) hs
  · intro i
    change 1≤bump 51*F i
    fin_cases i
    · exact one_le_mul_of_one_le_of_one_le (bump_one 51) (bump_one b)
    · exact nextLower hb
    · exact nextLower (hb.trans l1)

end E11ThreeTower

namespace E11ThreeForest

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
    (C : I → ℕ) (hprod : 3*∏ i,C i =S) (hq : q.Prime) (hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣ ∏ i,C i := (hq.dvd_mul.mp hS).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact ((mul_dvd_mul hj hi).trans hd).mul_left 3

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
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q))
    (C : Fin 3 → ℕ) (src : 3*∏ i,C i=2^a+1) :
    ∃ T : Fin 3 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) := by
  classical
  let S := 2^a+1
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣6561 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,_,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 3) : C i∣S := by
    change C i∣2^a+1
    rw [←src]
    exact (dvd_prod_of_mem C (mem_univ i)).mul_left 3
  have groups (i : Fin 3) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*6561*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^13 at hh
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
    have hsub : X∣(2^a+1)*8192*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨8192,by change (2^a+1)*8192*(∏ q∈Q,(q+1))=((2^a+1)*(∏ q∈Q,(q+1)))*8192; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end E11ThreeForest

namespace E11ThreeForest

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem split_product {Q : Finset ℕ} {T : Fin 3 → Finset ℕ}
    (sub : ∀ i,T i ⊆ Q) (part : ∀ q∈Q, ∃! i,q∈T i) (f : ℕ → ℕ) :
    (∏ i, ∏ q∈T i,f q) = ∏ q∈Q,f q := by
  classical
  let color (q : ℕ) := if h : q∈Q then (part q h).choose else (0:Fin 3)
  have hc (q : ℕ) (hq : q∈Q) : q∈T (color q) := by simpa [color,hq] using (part q hq).choose_spec.1
  have fiber (i : Fin 3) : T i=Q.filter (fun q => color q=i) := by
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
    (X : Fin 3 → ℕ) (hX : ∀i,0<X i)
    (E : 3*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+12=a ∧ (∑i,(X i).factorization 3)+1=8 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (3:ℕ).factorization p+(∑i,(X i).factorization p)+(8192:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(6561:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (3*(∏i,X i)*8192).factorization p=(2^(a+1)*6561*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (3:ℕ).factorization 2=0 by decide +kernel, show (8192:ℕ).factorization 2=13 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (6561:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (3:ℕ).factorization 3=1 by decide +kernel, show (8192:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (6561:ℕ).factorization 3=8 by decide +kernel] at hthree
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance_lt_two {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q)) :
    (∏ q∈Q,(1+1/(q:ℚ)))<2 := by
  have hp : 0<∏ q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).pos
  rw [abundance hQ]
  apply (div_lt_iff₀ (by exact_mod_cast hp)).mpr
  suffices hn : (∏ q∈Q,(q+1)) < 2*(∏ q∈Q,q) by exact_mod_cast hn
  by_contra! h
  have small : 2^(a+1)*6561 < (2^a+1)*8192*2 := by rw [pow_succ]; omega
  have hlt := Nat.mul_lt_mul_of_pos_right small hp
  have hle := Nat.mul_le_mul_left ((2^a+1)*8192) h
  rw [E] at hle
  nlinarith only [hlt,hle]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_three_blocks :
    let NoLowWindow : Prop :=
      ∀T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ q≠3) → 11∈T →
        (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) →
        (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
        (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) →
        ((∑p∈T,(p+1).factorization 3)≤2) →
        ((∑p∈T,(p+1).factorization 3)=2 → (9/8:ℚ)≤∏q∈T,(1+1/(q:ℚ))) →
        ((9/8-1/32768:ℚ)≤∏q∈T,(1+1/(q:ℚ))) →
        ((∏q∈T,(1+1/(q:ℚ)))≤9/8+1/(2:ℚ)^50) → False
    ∀ {a : ℕ} {Q : Finset ℕ} (_hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3) (_five : 5∈Q) (_eleven : 11∈Q) (_noWindow : NoLowWindow) (_E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q)) (C d : Fin 3 → ℕ) (F : Fin 3 → ℚ) (_src : 3*(∏i,C i)=2^a+1) (_degree : (∑i,d i)=a) (_head : (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0)) (_subsequent : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) (_upper : ∀i,32/33≤F i) (_tail : ∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Odd b ∧ 3≤b ∧ 2≤u ∧
      1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) (_hiF : ∀i,F i≤1+1/(2:ℚ)^51) (_loF : ∀i,1≤(1+1/(2:ℚ)^51)*F i),
    False := by
  intro NoLowWindow a Q hQ five eleven noWindow E C d F src degree head subsequent upper tail hiF loF
  classical
  obtain ⟨T,sub,part,fac,closed,unique⟩ := grouped hQ E C src
  let X (i : Fin 3) := C i * ∏ q∈T i,(q+1)
  let t (i : Fin 3) := (X i).factorization 2
  let g (i : Fin 3) := (X i).factorization 3
  let v (i : Fin 3) := g i + if i=0 then 1 else 0
  let A (i : Fin 3) : ℚ := ∏ q∈T i,(1+1/(q:ℚ))
  have cpos (i : Fin 3) : 0<C i := by
    have h : C i∣2^a+1 := by rw [←src]; exact (dvd_prod_of_mem C (mem_univ i)).mul_left 3
    exact Nat.pos_of_dvd_of_pos h (by positivity)
  have xpos (i : Fin 3) : 0<X i :=
    Nat.mul_pos (cpos i) (Finset.prod_pos fun q _ => by omega)
  have ef : 3*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q) := by
    have hc : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,split_product sub part]
    calc _ = (3*∏i,C i)*8192*(∏q∈Q,(q+1)) := by rw [hc]; ring
         _ = _ := by rw [src,E]
  obtain ⟨sum2,sum3⟩ := budgets hQ X xpos ef
  have sumv : (∑i,v i)=8 := by
    simp only [v,Finset.sum_add_distrib]
    simpa [g] using sum3
  have sumd : (∑i,t i)+12=∑i,d i := by rw [degree]; exact sum2
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 3) : 1≤A i := Finset.one_le_prod (fun q _ => one q)
  have hAl (i : Fin 3) : A i<2 :=
    (Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ)) (sub i)
      (fun q _ => by positivity) (fun q _ _ => one q)).trans_lt
        (abundance_lt_two (fun q hq => (hQ q hq).1) E)
  have raw (i : Fin 3) : A i*(C i:ℚ)=3^(g i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := Finset.prod_pos (fun q hq => (hQ q (sub i hq)).1.pos)
    have he : (C i:ℚ)*((∏q∈T i,(q+1) : ℕ):ℚ) =
        (2:ℚ)^(t i)*3^(g i)*((∏q∈T i,q : ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [abundance (fun q hq => (hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [he]
  have value (i : Fin 3) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    by_cases h : i=0
    · subst i
      rw [mul_assoc,←head,show v 0=g 0+1 by simp [v],pow_succ]
      nlinarith only [raw 0]
    · rw [mul_assoc,←subsequent i h,show v i=g i by simp [v,h],raw i]
  have positive (i : Fin 3) : 1≤v i := by
    by_cases hi : i=0
    · subst i; simp [v]
    obtain ⟨hF,b,u,hbo,hb,hu,he⟩ := tail i hi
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
      exact ForestMersenneTail.no_zero_forest hbo hb hu (T i)
        (fun q hq => ⟨(hQ q (sub i hq)).1,(hQ q (sub i hq)).2.1⟩) hclosed
        (fun q hq p hp r hr => unique q (sub i hq) p (sub i hp) r (sub i hr))
    exact (not_le_of_gt hn) (FourGeometricBlocks.positive_charge (hA i) (hAl i)
      (by linarith [upper i]) hF (value i) obs)

  obtain ⟨j,fiveJ,_⟩ := part 5 five
  obtain ⟨i,elevenI,_⟩ := part 11 eleven
  have subsetValue {k : Fin 3} {S : Finset ℕ} (s : S⊆T k) :
      (∏q∈S,(1+1/(q:ℚ)))≤A k :=
    Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ)) s
      (fun q _ => by positivity) (fun q _ _ => one q)
  have c := E11ThreeBlockScalar.three_blocks v t d A F positive sumv sumd hA upper value
  have fiveRaw : (6/5:ℚ)≤A j := by
    have h := subsetValue (show ({5}:Finset ℕ)⊆T j by simpa using fiveJ)
    norm_num at h ⊢
    exact h
  have highJ : v j=4 ∧ A j*F j=81/64 := by
    rcases c j with h|h
    · have high := mul_le_mul fiveRaw (upper j) (by norm_num : (0:ℚ)≤32/33) (by linarith [hA j])
      exfalso; linarith [h.2]
    · exact h
  have ne : i≠j := by
    intro same
    subst i
    have sub : ({5,11}:Finset ℕ)⊆T j := by simp [insert_subset_iff,fiveJ,elevenI]
    have pair := subsetValue sub
    norm_num [Finset.prod_insert] at pair
    have hi := mul_le_mul pair (upper j) (by norm_num : (0:ℚ)≤32/33) (by linarith [hA j])
    linarith [highJ.2]
  have lowI : v i=2 ∧ A i*F i=9/8 := by
    apply (c i).resolve_right
    intro hi
    have q := hi.1
    have r := highJ.1
    have third : ∀ a b : Fin 3, ∃c : Fin 3, c≠a ∧ c≠b := by decide
    obtain ⟨w,wi,wj⟩ := third i j
    have sub : ({i,j,w}:Finset (Fin 3))⊆univ := subset_univ _
    have h := sum_le_sum_of_subset_of_nonneg (f:=v) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [ne,wi.symm]),sum_insert (by simp [wj.symm]),sum_singleton,sumv,q,r] at h
    have pw := positive w
    omega
  have window := E11ThreeBlockScalar.low_bounds (hA i) lowI.2 (hiF i) (loF i)
  let W := ∑q∈T i,(q+1).factorization 3
  have Wle : W≤g i := by
    have posprod : (∏q∈T i,(q+1))≠0 := (Finset.prod_pos (fun q h => by omega)).ne'
    dsimp [W,g,X]
    rw [Nat.factorization_mul (cpos i).ne' posprod,Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q _ => by omega)]
    omega
  have gle : g i≤v i := by simp [v]
  have costs : W≤2 := Wle.trans (gle.trans lowI.1.le)
  have lowIf (w2 : W=2) : (9/8:ℚ)≤A i := by
    have ni : i≠0 := by
      intro d0
      have plus : v i=g i+1 := by simp [v,d0]
      omega
    have below := (tail i ni).1
    have mult := mul_le_mul_of_nonneg_left below (show 0≤A i by linarith [hA i])
    rw [lowI.2,mul_one] at mult
    exact mult
  have square (p : ℕ) (hp : p∈T i) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (q3 : q≠3)
      (_ : q∣p+1) : ¬q^2∣p+1 := by
    intro bad
    have off : q∉({3}:Finset ℕ) := by simpa using q3
    have bk : ∀r, r.Prime → r∣6561 → r∈({3}:Finset ℕ) :=
      prime_dvd_prime_pow (e:=8) Nat.prime_three
    have pair (r : ℕ) (hr : r∈Q) := And.intro (hQ r hr).1 (hQ r hr).2.1
    have dv := (show q*q∣p+1 by simpa [pow_two] using bad).trans
      (dvd_prod_of_mem (fun q : ℕ => q+1) (sub i hp))
    exact S_sq pair bk E pr q2 off (dv.mul_left _)
  exact noWindow (T i) (fun q h => hQ q (sub i h)) elevenI
    (closed i) (fun q hq p hp r hr => unique q (sub i hq) p (sub i hp) r (sub i hr))
    square costs lowIf window.1 window.2

end E11ThreeForest

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cap_mono :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    ∀ {q r : ℕ} (_hq : 2≤q) (_hqr : q≤r),
    cap r ≤ cap q := by
  intro cap q r hq hqr
  have a : (2:ℚ)≤q := by exact_mod_cast hq
  have b : (q:ℚ)≤r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<r-1) (by linarith : (0:ℚ)<q-1)).2
  nlinarith

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma eleven_default :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let elevenCustom : Finset ℕ := {3,31,5,7,13,17,19,23,37,47,67,73,103,127,137}
    ∀ {q : ℕ} (_hq : q∉elevenCustom),
    elevenWeight q=cap q := by
  intro cap elevenWeight elevenCustom q hq
  simp only [elevenCustom,mem_insert,mem_singleton,not_or] at hq
  rcases hq with ⟨h3,h31,h5,h7,h13,h17,h19,h23,h37,h47,h67,h73,h103,h127,h137⟩
  simp only [elevenWeight,if_neg h3,if_neg h31,if_neg h5,if_neg h7,if_neg h13,if_neg h17,if_neg h19,if_neg h23,if_neg h37,if_neg h47,if_neg h67,if_neg h73,if_neg h103,if_neg h127,if_neg h137]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem eleven_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let _elevenCustom : Finset ℕ := {3,31,5,7,13,17,19,23,37,47,67,73,103,127,137}
    ∀ {p : ℕ} (_hp : p.Prime) (_h3 : p≠3) (_h31 : p≠31),
    1+1/(p:ℚ) ≤ elevenWeight p ∧ elevenWeight p ≤ cap p := by
  intro cap elevenWeight elevenCustom p hp h3 h31
  by_cases h : p∈elevenCustom
  · simp only [elevenCustom,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [elevenWeight,cap] at *
  · have eq : elevenWeight p=cap p := eleven_default h
    rw [eq]
    exact ⟨one_add_le_B hp.two_le,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem eleven_steps :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let elevenActive : Finset ℕ := {5,7,13,17,19,23,37,47,67,73,103,127,137}
    ∀ (q : ℕ) (_hq : q∈elevenActive),
    (∀ k : Fin 16, (q*k.val-1).Prime →
      (1+1/(q:ℚ))*elevenWeight (q*k.val-1) ≤ elevenWeight q) ∧
    2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1) ≤ elevenWeight q := by
  intro cap elevenWeight elevenActive q hq
  simp only [elevenActive,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem eleven_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let _elevenCustom : Finset ℕ := {3,31,5,7,13,17,19,23,37,47,67,73,103,127,137}
    let _elevenActive : Finset ℕ := {5,7,13,17,19,23,37,47,67,73,103,127,137}
    ∀ {p q : ℕ} (_hp : p.Prime) (_hp3 : p≠3) (_hp31 : p≠31) (_hq3 : q≠3) (_hq31 : q≠31) (_hd : q∣p+1) (_hne : elevenWeight q≠cap q),
    (1+1/(q:ℚ))*elevenWeight p ≤ elevenWeight q := by
  intro cap elevenWeight elevenCustom elevenActive p q hp hp3 hp31 hq3 hq31 hd hne
  have hc : q∈elevenCustom := by by_contra h; exact hne (eleven_default h)
  have ha : q∈elevenActive := by
    simp only [elevenCustom,elevenActive,mem_insert,mem_singleton] at hc ⊢
    tauto
  obtain ⟨hfinite,hzone,htail⟩ := eleven_steps q ha
  obtain ⟨k,hk⟩ := hd
  have h : p=q*k-1 := by omega
  by_cases low : k<16
  · have hh := hfinite ⟨k,low⟩
    change (q*k-1).Prime → (1+1/(q:ℚ))*elevenWeight (q*k-1) ≤ elevenWeight q at hh
    rw [←h] at hh
    exact hh hp
  · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
    rw [Nat.mul_comm q 16] at le
    have bound := (eleven_bounds hp hp3 hp31).2.trans
      (cap_mono hzone (by omega : 16*q-1≤p))
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans htail

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma large_le_eleven :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    ∀ (p : ℕ),
    largeWeight p ≤ elevenWeight p := by
  intro cap elevenWeight largeWeight p
  by_cases x : p=11
  · subst p; decide +kernel
  by_cases y : p=43
  · subst p; decide +kernel
  simp [largeWeight,x,y]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma large_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    ∀ {p : ℕ} (_pr : p.Prime) (_h3 : p≠3) (_h31 : p≠31),
    1+1/(p:ℚ)≤largeWeight p ∧ largeWeight p≤cap p := by
  intro cap elevenWeight largeWeight p pr h3 h31
  have upper := (large_le_eleven p).trans (eleven_bounds pr h3 h31).2
  refine ⟨?_,upper⟩
  by_cases x : p=11
  · subst p; decide +kernel
  by_cases y : p=43
  · subst p; decide +kernel
  simpa [largeWeight,x,y] using (eleven_bounds pr h3 h31).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma large_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    ∀ {p q : ℕ} (_pr : p.Prime) (_hp3 : p≠3) (_hp31 : p≠31) (_hq3 : q≠3) (_hq31 : q≠31) (_hd : q∣p+1) (_diff : largeWeight q≠cap q),
    (1+1/(q:ℚ))*largeWeight p ≤ largeWeight q := by
  intro cap elevenWeight largeWeight p q pr hp3 hp31 hq3 hq31 hd diff
  by_cases special : q=11 ∨ q=43
  · have chk : (∀ k : Fin 8, (q*k.val-1).Prime →
        (1+1/(q:ℚ))*largeWeight (q*k.val-1)≤largeWeight q) ∧
        2≤8*q-1 ∧ (1+1/(q:ℚ))*cap (8*q-1)≤largeWeight q := by
      rcases special with rfl|rfl <;> decide +kernel
    obtain ⟨k,hk⟩ := hd
    have eq : p=q*k-1 := by omega
    by_cases low : k<8
    · have finite := chk.1 ⟨k,low⟩
      change (q*k-1).Prime → (1+1/(q:ℚ))*largeWeight (q*k-1)≤largeWeight q at finite
      rw [←eq] at finite
      exact finite pr
    · have le := Nat.mul_le_mul_left q (by omega : 8≤k)
      rw [Nat.mul_comm q 8] at le
      have val := (large_bounds pr hp3 hp31).2.trans (cap_mono chk.2.1 (by omega : 8*q-1≤p))
      exact (mul_le_mul_of_nonneg_left val (by positivity)).trans chk.2.2
  · rw [not_or] at special
    have same : largeWeight q=elevenWeight q := by simp [largeWeight,special.1,special.2]
    rw [same] at diff ⊢
    exact (mul_le_mul_of_nonneg_left (large_le_eleven p) (by positivity)).trans
      (eleven_step pr hp3 hp31 hq3 hq31 hd diff)

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham terminal-path bound on any closed component with unique
incoming ordinary factors. A terminal prime has no ordinary odd children. -/
theorem component_frontier {T : Finset ℕ} (β : ℕ → ℚ)
    (hT : ∀p∈T, p.Prime ∧ p≠2)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hb : ∀p∈T, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/(p-1:ℚ))
    (step : ∀p∈T, ∀q∈T, q∣p+1 → β q≠((q:ℚ)+1)/(q-1:ℚ) →
      (1+1/(q:ℚ))*β p≤β q) :
    ∃L : Finset ℕ, L⊆T ∧
      (∀p∈L, ∀q, q.Prime → q≠2 → q∣p+1 → q=3) ∧
      (∏p∈T,(((p:ℚ)+1)/p))≤∏q∈L,β q := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({3}:Finset ℕ)
  let L := T.filter (fun p => g p∉T)
  have subL : L⊆T := filter_subset _ _
  have gmem {p : ℕ} (hp : p∈T) (ng : g p≠1) : g p∈T := by
    obtain ⟨pr,n2,n3⟩ := (hg p).2.2.1 ng
    exact closed p hp (g p) pr n2 (by simpa using n3) (hg p).1
  have edges (p : ℕ) (hp : p∈T) (hm : g p∈T) : 2*(g p)≤p+1 :=
    two_mul_le (hT _ hm).1 (hT _ hm).2 (hT p hp).1 (hT p hp).2 (hg p).1
  refine ⟨L,subL,?_,?_⟩
  · intro p hp q pr n2 hd
    have ng := (mem_filter.mp hp).2
    have eq : g p=1 := by by_contra hn; exact ng (gmem (subL hp) hn)
    exact mem_singleton.mp ((hg p).2.1 eq q pr n2 hd)
  · have path : (∏p∈T,(1+1/(p:ℚ)))≤∏q∈L,β q := by
      apply path_bound g β T.card T rfl (fun p hp => (hT p hp).1.pos)
      · intro p hp gh
        have lo := (hT _ gh).1.two_le
        have lim := edges p hp gh
        omega
      · intro p hp r hr gh eq
        exact unique (g p) gh p hp r hr (hg p).1 (eq ▸ (hg r).1)
      · intro p hp
        exact (hb p hp).1
      · intro p hp gh
        by_cases eq : β (g p)=(((g p:ℕ):ℚ)+1)/((g p:ℕ)-1:ℚ)
        · rw [eq]
          exact (mul_le_mul_of_nonneg_left (hb p hp).2 (by positivity)).trans
            (B_step (hT _ gh).1.two_le (edges p hp gh))
        · exact step p hp (g p) gh (hg p).1 eq
    have ratios : (∏p∈T,(((p:ℚ)+1)/p))=∏p∈T,(1+1/(p:ℚ)) :=
      prod_congr rfl fun p hp => by
        have pn : (p:ℚ)≠0 := by exact_mod_cast (hT p hp).1.ne_zero
        rw [add_div,div_self pn]
    exact ratios.trans_le path

end E1052FiveLeaves
namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem low_le_large :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let lowWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 180/163 else 28/25) else
      if q=43 then 77/75 else if q=109 then 165/163 else
      if q=383 then 256/255 else largeWeight q
    ∀ (no43 : Bool) (q : ℕ),
    lowWeight no43 q≤largeWeight q := by
  intro cap elevenWeight largeWeight lowWeight no43 q
  by_cases e : q=11
  · subst q; cases no43 <;> decide +kernel
  by_cases f : q=43
  · subst q; cases no43 <;> decide +kernel
  by_cases h : q=109
  · subst q; cases no43 <;> decide +kernel
  by_cases m : q=383
  · subst q; cases no43 <;> decide +kernel
  simp [lowWeight,e,f,h,m]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem low_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let lowWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 180/163 else 28/25) else
      if q=43 then 77/75 else if q=109 then 165/163 else
      if q=383 then 256/255 else largeWeight q
    ∀ (mode : Bool) {p : ℕ} (_pr : p.Prime) (_n3 : p≠3) (_n31 : p≠31),
    1+1/(p:ℚ)≤lowWeight mode p ∧ lowWeight mode p≤cap p := by
  intro cap elevenWeight largeWeight lowWeight mode p pr n3 n31
  refine ⟨?_,(low_le_large mode p).trans (large_bounds pr n3 n31).2⟩
  by_cases e : p=11
  · subst p; cases mode <;> decide +kernel
  by_cases f : p=43
  · subst p; cases mode <;> decide +kernel
  by_cases h : p=109
  · subst p; cases mode <;> decide +kernel
  by_cases m : p=383
  · subst p; cases mode <;> decide +kernel
  have raw : 1+1/(p:ℚ)≤largeWeight p := (large_bounds pr n3 n31).1
  simpa [lowWeight,e,f,h,m] using raw

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem low_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let lowWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 180/163 else 28/25) else
      if q=43 then 77/75 else if q=109 then 165/163 else
      if q=383 then 256/255 else largeWeight q
    ∀ (mode : Bool) {p q : ℕ} (_pr : p.Prime) (_n3 : p≠3) (_n31 : p≠31) (_n257 : p≠257) (_n131 : p≠131) (_n43 : mode=true → p≠43) (_q3 : q≠3) (_q31 : q≠31) (_dvd : q∣p+1) (_diff : lowWeight mode q≠cap q),
    (1+1/(q:ℚ))*lowWeight mode p≤lowWeight mode q := by
  intro cap elevenWeight largeWeight lowWeight mode p q pr n3 n31 n257 n131 n43 q3 q31 dvd diff
  by_cases special : q=11 ∨ q=43 ∨ q=109 ∨ q=383
  · have chk : (∀k : Fin 16, (q*k.val-1).Prime → q*k.val-1≠257 → q*k.val-1≠131 →
        (mode=true → q*k.val-1≠43) →
        (1+1/(q:ℚ))*lowWeight mode (q*k.val-1)≤lowWeight mode q) ∧
        2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1)≤lowWeight mode q := by
      rcases special with rfl|rfl|rfl|rfl <;> cases mode <;> decide +kernel
    obtain ⟨k,hk⟩ := dvd
    have eq : p=q*k-1 := by omega
    by_cases low : k<16
    · have test := chk.1 ⟨k,low⟩
      change (q*k-1).Prime → q*k-1≠257 → q*k-1≠131 → (mode=true → q*k-1≠43) →
        (1+1/(q:ℚ))*lowWeight mode (q*k-1)≤lowWeight mode q at test
      rw [←eq] at test
      exact test pr n257 n131 n43
    · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
      rw [Nat.mul_comm q 16] at le
      have bound := (low_bounds mode pr n3 n31).2.trans (cap_mono chk.2.1 (by omega))
      exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans chk.2.2
  · simp only [not_or] at special
    have same : lowWeight mode q=largeWeight q := by
      simp [lowWeight,special.1,special.2.1,special.2.2.1,special.2.2.2]
    rw [same] at diff ⊢
    exact (mul_le_mul_of_nonneg_left (low_le_large mode p) (by positivity)).trans
      (large_step pr n3 n31 q3 q31 dvd diff)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem two_payer_mode :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let _lowWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 180/163 else 28/25) else
      if q=43 then 77/75 else if q=109 then 165/163 else
      if q=383 then 256/255 else largeWeight q
    ∀ (mode : Bool) {T : Finset ℕ} {z : ℕ} (_hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31) (_closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) (_unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r) (_hz : z∈T ∨ z=509) (_big : 508≤z ∨ z=383) (_h11 : 11∈T) (_no7 : 7∉T) (_off43 : mode=true → 43∉T) (_off127 : mode=false → 127∉T) (_onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z),
    (∏p∈T,(((p:ℚ)+1)/p))<9/8-1/32768 := by
  intro cap elevenWeight largeWeight lowWeight mode T z hT closed unique hz big h11 no7 off43 off127 onlyPay
  classical
  have no257 : 257∉T := by
    intro h
    have bad := onlyPay 257 h (by decide)
    omega
  have no131 : 131∉T := by
    intro h
    have bad := onlyPay 131 h (by decide)
    omega
  have hb {p : ℕ} (hp : p∈T) := low_bounds mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
  obtain ⟨L,subL,leaf,path⟩ := component_frontier (lowWeight mode)
    (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩) closed unique (fun _ h => hb h)
    (fun p hp q hq hd diff => low_step mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
      (fun eq => no257 (eq ▸ hp)) (fun eq => no131 (eq ▸ hp)) (fun m eq => off43 m (eq ▸ hp))
      (hT q hq).2.2.1 (hT q hq).2.2.2 hd diff)
  let U := L.erase z
  let M := U.erase 11
  have subU : U⊆T := (erase_subset _ _).trans subL
  have subM : M⊆T := (erase_subset _ _).trans subU
  have mform {q : ℕ} (hq : q∈M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c pr n2 hd
    have hU := mem_of_mem_erase hq
    have hL := mem_of_mem_erase hU
    have eq := leaf q hL c pr n2 hd
    rcases onlyPay q (subM hq) (eq ▸ hd) with e|e
    · exact (mem_erase.mp hq).1 e
    · exact (mem_erase.mp hU).1 e
  let β (p : ℕ) := if p=7 ∨ (p=127 ∧ mode=false) then (1:ℚ) else lowWeight mode p
  have same {q : ℕ} (hq : q∈M) : β q=lowWeight mode q := by
    apply if_neg
    rintro (eq|⟨eq,m⟩)
    · exact no7 (eq ▸ subM hq)
    · exact off127 m (eq ▸ subM hq)
  have mer := mersenne_bound β M (fun q h => (hT q (subM h)).1) (fun _ h => mform h)
    (fun q h => by rw [same h]; exact ⟨lt_of_lt_of_le (by positivity) (hb (subM h)).1,(hb (subM h)).2⟩)
    (by cases mode <;> decide +kernel)
  have special : β 3*β 7*β 31*β 127=(if mode then (96/95:ℚ) else 1) := by
    cases mode <;> decide +kernel
  have eqprod := prod_congr (s₁:=M) (s₂:=M) rfl fun _ h => same h
  rw [eqprod,special] at mer
  have bound_erase {V : Finset ℕ} (s : V⊆T) {w : ℕ} (hw : w∈T) :
      (∏q∈V,lowWeight mode q)≤lowWeight mode w*(∏q∈V.erase w,lowWeight mode q) := by
    by_cases hv : w∈V
    · exact le_of_eq (mul_prod_erase V (lowWeight mode) hv).symm
    · rw [erase_eq_of_notMem hv]
      have atw : 1≤lowWeight mode w := by
        have h : (0:ℚ)≤1/(w:ℚ) := by positivity
        linarith [(hb hw).1]
      have pos : 0≤∏q∈V,lowWeight mode q := prod_nonneg fun q h =>
        (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (s h)).1
      simpa using mul_le_mul_of_nonneg_right atw pos
  have zp : z.Prime ∧ z≠3 ∧ z≠31 := by
    rcases hz with hm|rfl
    · exact ⟨(hT z hm).1,(hT z hm).2.2.1,(hT z hm).2.2.2⟩
    · decide
  have zz : lowWeight mode z≤cap 508 := by
    rcases big with hi|rfl
    · exact (low_bounds mode zp.1 zp.2.1 zp.2.2).2.trans (cap_mono (by decide) hi)
    · cases mode <;> decide +kernel
  have initial : (∏q∈L,lowWeight mode q)≤lowWeight mode z*(∏q∈U,lowWeight mode q) := by
    by_cases me : z∈T
    · exact bound_erase subL me
    have missing : z∉L := fun he => me (subL he)
    dsimp [U]
    rw [erase_eq_of_notMem missing]
    have one : 1≤lowWeight mode z :=
      (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(z:ℚ))).trans
        (low_bounds mode zp.1 zp.2.1 zp.2.2).1
    exact le_mul_of_one_le_left (prod_nonneg fun q h =>
      (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (subL h)).1) one
  have eleven : lowWeight mode 11=(if mode then (180/163:ℚ) else 28/25) := by cases mode <;> decide +kernel
  have pU : 0≤∏q∈U,lowWeight mode q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (subU h)).1
  have start := ((path.trans initial).trans (mul_le_mul_of_nonneg_right zz pU))
  have second := (bound_erase subU h11).trans (mul_le_mul_of_nonneg_left mer
    ((by positivity : (0:ℚ)≤1+1/(11:ℚ)).trans (hb h11).1))
  rw [eleven] at second
  have final := start.trans (mul_le_mul_of_nonneg_left second (by norm_num [cap]))
  have numeric : cap 508*((if mode then (180/163:ℚ) else 28/25)*
      ((if mode then (96/95:ℚ) else 1)*(2048/2047)))<9/8-1/32768 := by
    cases mode <;> norm_num [cap]
  exact final.trans_lt numeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A component in the narrow window around nine eighths cannot have just
eleven and a large source prime as its 3-paying primes. -/
theorem no_large_with_eleven_at_nine_eighths {T : Finset ℕ} {z : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hz : z∈T ∨ z=509) (big : 508≤z ∨ z=383) (h11 : 11∈T)
    (onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z)
    (low : (9/8-1/32768:ℚ)≤∏p∈T,(((p:ℚ)+1)/p))
    (high : (∏p∈T,(((p:ℚ)+1)/p))≤9/8+1/32768) : False := by
  classical
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have one {p : ℕ} (hp : p∈T) : 1≤f p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (hT p hp).1.pos
    dsimp [f]
    exact (le_div_iff₀ pos).mpr (by linarith)
  have subset_value {V : Finset ℕ} (v : V⊆T) : (∏p∈V,f p)≤∏p∈T,f p :=
    prod_le_prod_of_subset_of_one_le v (fun _ h => zero_le_one.trans (one (v h))) (fun _ h _ => one h)
  have no7 : 7∉T := by
    intro h7
    have one7 : ({7}:Finset ℕ)⊆T := by simpa using h7
    have bad := (subset_value one7).trans high
    norm_num [f] at bad
  by_cases n43 : 43∈T
  · have no127 : 127∉T := by
      intro h127
      have three : ({11,43,127}:Finset ℕ)⊆T := by
        simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨h11,n43,h127⟩
      have bad := (subset_value three).trans high
      norm_num [f,Finset.prod_insert] at bad
    exact (not_lt_of_ge low) (two_payer_mode false hT closed unique hz big h11 no7 (by simp) (fun _ => no127) onlyPay)
  · exact (not_lt_of_ge low) (two_payer_mode true hT closed unique hz big h11 no7 (fun _ => n43) (by simp) onlyPay)

end E1052FiveLeaves
namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem term_bounds :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let terminalWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 10/9 else 64/57) else
      if q=43 then 176/171 else if q=257 then 172/171 else largeWeight q
    ∀ (mode : Bool) {p : ℕ} (_pr : p.Prime) (_n3 : p≠3) (_n31 : p≠31),
    1+1/(p:ℚ)≤terminalWeight mode p ∧ terminalWeight mode p≤largeWeight p := by
  intro cap elevenWeight largeWeight terminalWeight mode p pr n3 n31
  by_cases x : p=11
  · subst p; cases mode <;> decide +kernel
  by_cases y : p=43
  · subst p; cases mode <;> decide +kernel
  by_cases w : p=257
  · subst p; cases mode <;> decide +kernel
  simp only [terminalWeight,if_neg x,if_neg y,if_neg w]
  exact ⟨(large_bounds pr n3 n31).1,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem term_step :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let terminalWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 10/9 else 64/57) else
      if q=43 then 176/171 else if q=257 then 172/171 else largeWeight q
    ∀ (mode : Bool) {p q : ℕ} (_pr : p.Prime) (_n3 : p≠3) (_n31 : p≠31) (_n43 : mode=true → p≠43) (_q3 : q≠3) (_q31 : q≠31) (_dvd : q∣p+1) (_diff : terminalWeight mode q≠cap q),
    (1+1/(q:ℚ))*terminalWeight mode p≤terminalWeight mode q := by
  intro cap elevenWeight largeWeight terminalWeight mode p q pr n3 n31 n43 q3 q31 dvd diff
  by_cases special : q=11 ∨ q=43 ∨ q=257
  · have chk : (∀k : Fin 16, (q*k.val-1).Prime → (mode=true → q*k.val-1≠43) →
        (1+1/(q:ℚ))*terminalWeight mode (q*k.val-1)≤terminalWeight mode q) ∧
        2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1)≤terminalWeight mode q := by
      rcases special with rfl|rfl|rfl <;> cases mode <;> decide +kernel
    obtain ⟨k,hk⟩ := dvd
    have eq : p=q*k-1 := by omega
    by_cases low : k<16
    · have test := chk.1 ⟨k,low⟩
      change (q*k-1).Prime → (mode=true → q*k-1≠43) →
        (1+1/(q:ℚ))*terminalWeight mode (q*k-1)≤terminalWeight mode q at test
      rw [←eq] at test
      exact test pr n43
    · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
      rw [Nat.mul_comm q 16] at le
      have capP := (term_bounds mode pr n3 n31).2.trans (large_bounds pr n3 n31).2
      have bound := capP.trans (cap_mono chk.2.1 (by omega))
      exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans chk.2.2
  · simp only [not_or] at special
    have same : terminalWeight mode q=largeWeight q := by
      simp [terminalWeight,special.1,special.2.1,special.2.2]
    rw [same] at diff ⊢
    exact (mul_le_mul_of_nonneg_left (term_bounds mode pr n3 n31).2 (by positivity)).trans
      (large_step pr n3 n31 q3 q31 dvd diff)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem no_other_terminal :
    let cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    let elevenWeight (q : ℕ) : ℚ :=
      if q=3 then 1 else if q=31 then 1 else
      if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
      if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
      if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
      if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
      if q=137 then 92/91 else cap q
    let largeWeight (p : ℕ) : ℚ :=
      if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p
    let _terminalWeight (no43 : Bool) (q : ℕ) : ℚ :=
      if q=11 then (if no43 then 10/9 else 64/57) else
      if q=43 then 176/171 else if q=257 then 172/171 else largeWeight q
    ∀ (mode : Bool) {T : Finset ℕ} {z : ℕ} (_hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31) (_closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) (_unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r) (_h11 : 11∈T) (_no7 : 7∉T) (_off43 : mode=true → 43∉T) (_off127 : mode=false → 127∉T) (_onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z) (_child : ∃c, c.Prime ∧ c≠2 ∧ c≠3 ∧ c∣z+1),
    (∏p∈T,(((p:ℚ)+1)/p))<9/8-1/32768 := by
  intro cap elevenWeight largeWeight terminalWeight mode T z hT closed unique h11 no7 off43 off127 onlyPay child
  classical
  obtain ⟨c,pr,n2,n3,cd⟩ := child
  have hb {p : ℕ} (hp : p∈T) :
      1+1/(p:ℚ)≤terminalWeight mode p ∧ terminalWeight mode p≤cap p := by
    obtain ⟨lo,hi⟩ := term_bounds mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
    exact ⟨lo,hi.trans (large_bounds (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2).2⟩
  obtain ⟨L,subL,leaf,path⟩ := component_frontier (terminalWeight mode)
    (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩) closed unique (fun _ h => hb h)
    (fun p hp q hq hd diff => term_step mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
      (fun m eq => off43 m (eq ▸ hp)) (hT q hq).2.2.1 (hT q hq).2.2.2 hd diff)
  let M := L.erase 11
  have subM : M⊆T := (erase_subset _ _).trans subL
  have mform {q : ℕ} (hq : q∈M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro r rp r2 rd
    have hL := mem_of_mem_erase hq
    have eq := leaf q hL r rp r2 rd
    rcases onlyPay q (subM hq) (eq ▸ rd) with e|e
    · exact (mem_erase.mp hq).1 e
    · exact n3 (leaf z (e ▸ hL) c pr n2 cd)
  let β (p : ℕ) := if p=7 ∨ (p=127 ∧ mode=false) then (1:ℚ) else terminalWeight mode p
  have same {q : ℕ} (hq : q∈M) : β q=terminalWeight mode q := by
    apply if_neg
    rintro (eq|⟨eq,m⟩)
    · exact no7 (eq ▸ subM hq)
    · exact off127 m (eq ▸ subM hq)
  have mer := mersenne_bound β M (fun q h => (hT q (subM h)).1) (fun _ h => mform h)
    (fun q h => by rw [same h]; exact ⟨lt_of_lt_of_le (by positivity) (hb (subM h)).1,(hb (subM h)).2⟩)
    (by cases mode <;> decide +kernel)
  have special : β 3*β 7*β 31*β 127=(if mode then (96/95:ℚ) else 1) := by
    cases mode <;> decide +kernel
  have equalprod := prod_congr (s₁:=M) (s₂:=M) rfl fun _ h => same h
  rw [equalprod,special] at mer
  have factor : (∏q∈L,terminalWeight mode q)≤terminalWeight mode 11*(∏q∈M,terminalWeight mode q) := by
    by_cases hv : 11∈L
    · exact le_of_eq (mul_prod_erase L (terminalWeight mode) hv).symm
    · have eq : M=L := erase_eq_of_notMem hv
      rw [eq]
      have atw : 1≤terminalWeight mode 11 := by cases mode <;> decide +kernel
      have nonneg : 0≤∏q∈L,terminalWeight mode q := prod_nonneg fun q h =>
        (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (subL h)).1
      simpa using mul_le_mul_of_nonneg_right atw nonneg
  have h11p : 0≤terminalWeight mode 11 := (by positivity : (0:ℚ)≤1+1/(11:ℚ)).trans (hb h11).1
  have final := (path.trans factor).trans (mul_le_mul_of_nonneg_left mer h11p)
  have numeric : terminalWeight mode 11*((if mode then (96/95:ℚ) else 1)*(2048/2047))<9/8-1/32768 := by
    cases mode <;> decide +kernel
  exact final.trans_lt numeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- If a near-nine-eighths component spends exactly one ternary unit at
eleven and exactly one at another prime, this other prime is 47 or 191. -/
theorem second_nine_eighths_payer {T : Finset ℕ} {z : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hz : z∈T) (hne : z≠11) (h11 : 11∈T) (vz : (z+1).factorization 3=1)
    (onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z)
    (low : (9/8-1/32768:ℚ)≤∏p∈T,(((p:ℚ)+1)/p))
    (high : (∏p∈T,(((p:ℚ)+1)/p))≤9/8+1/32768) : z=47 ∨ z=191 := by
  classical
  have noLarge := fun (large : 508≤z ∨ z=383) =>
    no_large_with_eleven_at_nine_eighths hT closed unique (Or.inl hz) large h11 onlyPay low high
  have small : z<508 := by by_contra! large; exact noLarge (Or.inl large)
  have n383 : z≠383 := fun eq => noLarge (Or.inr eq)
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have one {p : ℕ} (hp : p∈T) : 1≤f p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (hT p hp).1.pos
    dsimp [f]
    exact (le_div_iff₀ pos).mpr (by linarith)
  have subset_value {V : Finset ℕ} (v : V⊆T) : (∏p∈V,f p)≤∏p∈T,f p :=
    prod_le_prod_of_subset_of_one_le v (fun _ h => zero_le_one.trans (one (v h))) (fun _ h _ => one h)
  have not7 : 7∉T := by
    intro h7
    have s : ({7}:Finset ℕ)⊆T := by simpa using h7
    have h := (subset_value s).trans high
    norm_num [f] at h
  have n5 : z≠5 := by
    intro eq
    have s : ({5}:Finset ℕ)⊆T := by simpa [eq] using hz
    have h := (subset_value s).trans high
    norm_num [f] at h
  have n23 : z≠23 := by
    rintro rfl
    have s : ({11,23}:Finset ℕ)⊆T := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨h11,hz⟩
    have h := (subset_value s).trans high
    norm_num [f,Finset.prod_insert] at h
  have terminal : ∀r∈(z+1).primeFactors, r=2 ∨ r=3 := by
    intro r hr
    by_contra! bad
    have other : ∃c, c.Prime ∧ c≠2 ∧ c≠3 ∧ c∣z+1 :=
      ⟨r,Nat.prime_of_mem_primeFactors hr,bad.1,bad.2,Nat.dvd_of_mem_primeFactors hr⟩
    by_cases h43 : 43∈T
    · have not127 : 127∉T := by
        intro h127
        have s : ({11,43,127}:Finset ℕ)⊆T := by
          simp only [insert_subset_iff,singleton_subset_iff]
          exact ⟨h11,h43,h127⟩
        have h := (subset_value s).trans high
        norm_num [f,Finset.prod_insert] at h
      exact (not_lt_of_ge low) (no_other_terminal false hT closed unique h11 not7 (by simp) (fun _ => not127) onlyPay other)
    · exact (not_lt_of_ge low) (no_other_terminal true hT closed unique h11 not7 (fun _ => h43) (by simp) onlyPay other)
  have sn : z+1≠0 := by omega
  have div3 : 3∣z+1 := by
    simpa only [pow_one] using
      (Nat.prime_three.pow_dvd_iff_le_factorization sn).mpr (show 1≤(z+1).factorization 3 by omega)
  obtain ⟨k,hk⟩ := div3
  obtain ⟨e,he⟩ : ∃e,k=2^e := by
    apply two_pow_of_no_odd_prime
    intro r pr n2 rd
    have rs : r∣z+1 := rd.trans (Dvd.intro_left 3 hk.symm)
    have r3 := (terminal r (Nat.mem_primeFactors.mpr ⟨pr,rs,sn⟩)).resolve_left n2
    subst r
    have square : 3^2∣z+1 := by
      rw [hk]
      simpa only [pow_two] using mul_dvd_mul (dvd_refl 3) rd
    have two := (Nat.prime_three.pow_dvd_iff_le_factorization sn).mp square
    omega
  have form : z+1=3*2^e := hk.trans (by rw [he])
  have short : e<8 := by
    by_contra! big
    have lower := Nat.pow_le_pow_right (by decide : 0<2) big
    norm_num at lower
    omega
  have finite : ∀i:Fin 8, let p:=3*2^i.val-1
      p.Prime → p≠2 → p≠5 → p≠11 → p≠23 → p≠383 → p=47 ∨ p=191 := by decide +kernel
  have answer := finite ⟨e,short⟩
  change (3*2^e-1).Prime → 3*2^e-1≠2 → 3*2^e-1≠5 → 3*2^e-1≠11 → 3*2^e-1≠23 →
      3*2^e-1≠383 → 3*2^e-1=47 ∨ 3*2^e-1=191 at answer
  rw [show 3*2^e-1=z by omega] at answer
  exact answer (hT _ hz).1 (hT _ hz).2.1 n5 hne n23 n383

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- With exactly two valuation units in the component, its entire support
of 3-paying primes is eleven and one of the two specified terminal primes. -/
theorem classify_nine_eighths_component :
    let _cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
    ∀ {T : Finset ℕ} (_hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31) (_closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) (_unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r) (_h11 : 11∈T) (_total : ∑p∈T,(p+1).factorization 3=2) (_low : (9/8-1/32768:ℚ)≤∏p∈T,(((p:ℚ)+1)/p)) (_high : (∏p∈T,(((p:ℚ)+1)/p))≤9/8+1/32768),
    ∃z∈T, (z=47 ∨ z=191) ∧ ∀p∈T, 3∣p+1 → p=11 ∨ p=z := by
  intro cap T hT closed unique h11 total low high
  classical
  let v (p : ℕ) := (p+1).factorization 3
  let V := T.erase 11
  have split := sum_erase_add T v h11
  have at11 : v 11=1 := by decide +kernel
  change ∑p∈T,v p=2 at total
  change (∑p∈V,v p)+v 11=∑p∈T,v p at split
  have sumV : ∑p∈V,v p=1 := by omega
  obtain ⟨z,hz,hn⟩ : ∃z∈V, v z≠0 := by
    by_contra! zero
    have eq := sum_eq_zero zero
    omega
  have cap := (single_le_sum (f:=v) (fun i _ => Nat.zero_le _) hz).trans_eq sumV
  have vz : v z=1 := by omega
  have splitZ := sum_erase_add V v hz
  have empty : ∑p∈V.erase z,v p=0 := by omega
  have hzt := mem_of_mem_erase hz
  have nz := (mem_erase.mp hz).1
  have support (p : ℕ) (hp : p∈T) (hd : 3∣p+1) : p=11 ∨ p=z := by
    by_contra! other
    have remain : p∈V.erase z := mem_erase.mpr ⟨other.2,mem_erase.mpr ⟨other.1,hp⟩⟩
    have zero := (single_le_sum (f:=v) (fun i _ => Nat.zero_le _) remain).trans_eq empty
    have pos : 0<v p := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    omega
  exact ⟨z,hzt,second_nine_eighths_payer hT closed unique hzt nz h11 vz support low high,support⟩

end E1052FiveLeaves


namespace E5RemainderLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Once the known nodes include every ternary donor, each remaining terminal
is Mersenne or has all of its odd successor factors in the known set. Two
different terminals use disjoint sets of these known nodes. -/
theorem remainder_bound :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    ∀ {Q K : Finset ℕ} (_sub : K⊆Q) (_valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (_paid : ∀ p∈Q,3∣p+1 → p∈K) (_closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) (_unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x),
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  intro abundance cap Q K sub valid paid closed unique
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,cap p := by
    apply path_bound g cap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    have either : q=3 ∨ q∈K := by simpa [N] using (hg p).2.1 he q pr q2 hd
    rcases either with rfl|hk
    · exact False.elim ((mem_sdiff.mp hpR).2 (paid p (rQ hpR) hd))
    · exact hk
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr))
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,cap p)*(∏p∈M,cap p)=∏p∈L,cap p := prod_filter_mul_prod_filter_not _ _ _
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)

end E5RemainderLeaves

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_mersenne :
    let smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}
    ∀ {p e : ℕ} (_h : p.Prime) (_eq : p+1=2^e) (_small : p<2^29-1),
    p∈smallMersenne := by
  intro smallMersenne p e h eq small
  have bound : e≤28 := by
    by_contra! large
    have w : (2:ℕ)^29≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  interval_cases e <;> first | decide +kernel | norm_num at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cap_anti :
    let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    ∀ {p q : ℕ} (_hp : 2≤p) (_h : p≤q),
    cap q≤cap p := by
  intro cap p q hp h
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem one_cap :
    let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    ∀ {p : ℕ} (_h : 2≤p),
    1≤cap p := by
  intro cap p h
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem base_product :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    ∀ {Q K : Finset ℕ} (_sub : K⊆Q) (_valid : ∀p∈Q,0<p) {p : ℕ} (_mem : p∈Q) (_outside : p∉K),
    abundance K*(((p:ℚ)+1)/p) ≤ abundance Q := by
  intro abundance Q K sub valid p mem outside
  have inclusion : insert p K⊆Q := insert_subset_iff.mpr ⟨mem,sub⟩
  have good (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    apply (one_le_div (show (0:ℚ)<q by exact_mod_cast valid q hq)).2
    linarith
  have h := prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) inclusion
    (fun _ hm => zero_le_one.trans (good _ (inclusion hm))) (fun _ hm _ => good _ hm)
  rw [prod_insert outside, mul_comm] at h
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem powers_form {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀ q, q.Prime → q≠2 → q∣p+1 → ¬q^2∣p+1) :
    let W := (p+1).primeFactors.erase 2
    p+1=2^(p+1).factorization 2*(∏ q∈W,q) := by
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with bad|good; exact False.elim (ne bad); omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have exp (q : ℕ) (hq : q∈(p+1).primeFactors.erase 2) : (p+1).factorization q=1 := by
    obtain ⟨h2, hf⟩ := mem_erase.mp hq
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have x := qp.factorization_pos_of_dvd pos d
    have y : ¬2≤(p+1).factorization q := fun high => simplicity q qp h2 d ((qp.pow_dvd_iff_le_factorization pos).2 high)
    omega
  have rem : (∏q∈(p+1).primeFactors.erase 2,q^(p+1).factorization q)=∏q∈(p+1).primeFactors.erase 2,q := by
    apply prod_congr rfl
    intro q hq
    rw [exp q hq,pow_one]
  have factor := mul_prod_erase (p+1).primeFactors (fun q:ℕ => q^(p+1).factorization q) htwo
  rw [all,rem] at factor
  exact factor.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Finite checks over subsets of the available parent labels and binary
exponents at most 31 certify a numerical bound for a fixed known set. -/
theorem finite_upper :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    let smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}
    let roots (K : Finset ℕ) : Finset ℕ := K.filter (fun q => ∀ p∈K,¬q∣p+1)
    ∀ {Q K D J : Finset ℕ} {hi : ℚ} (f : ℕ → ℕ) (_sub : K⊆Q) (_ban : Disjoint Q D) (_valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (_paid : ∀p∈Q,3∣p+1 → p∈K) (_closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) (_unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x) (_square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) (_high : abundance Q≤hi) (_Jpos : ∀p∈J,2≤p) (_sizes : ∀k∈roots K,2≤f k ∧ f k≤2^30) (_mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p)) (_cert : ∀W∈(roots K).powerset, ∀ wn : W.Nonempty, ∀e : Fin 32,
      let p := 2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨
        p%3≠1 ∨ ¬p.Prime),
    abundance Q ≤ abundance K*((∏q∈roots K,cap (f q))*((∏p∈J,cap p)*(536870912/536870908))) := by
  intro abundance cap smallMersenne roots Q K D J hi f sub ban valid paid closed unique square high Jpos sizes mers cert
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := remainder_bound sub valid paid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  have resp (p : ℕ) (hp : p∈H) :
      ∃q∈roots K,q∣p+1 ∧ f q≤p := by
    obtain ⟨q,hq,qd⟩ := (support p hp).1
    have r := subH hp
    have pq := (mem_sdiff.mp r).1
    have pk := (mem_sdiff.mp r).2
    have vu:=valid p pq
    let W := (p+1).primeFactors.erase 2
    have wmem : q∈W := mem_erase.mpr ⟨(valid q (sub hq)).2.1,
      Nat.mem_primeFactors.mpr ⟨(valid q (sub hq)).1,qd,by omega⟩⟩
    have wn : W.Nonempty := ⟨q,wmem⟩
    have subW : W⊆roots K := by
      intro x hx
      obtain ⟨hne,hf⟩:=mem_erase.mp hx
      have d:=Nat.dvd_of_mem_primeFactors hf
      have hk: x∈K := (support p hp).2 x (Nat.prime_of_mem_primeFactors hf) hne d
      exact mem_filter.mpr ⟨hk,unused p hp x hk d⟩
    have form := powers_form vu.1 vu.2.1 (fun u pu u2 ud => by
      by_cases h3:u=3
      · subst u; exact False.elim (pk (paid p pq ud))
      · exact square p pq u pu u2 h3 ud)
    change p+1=2^(p+1).factorization 2*(∏q∈W,q) at form
    have mk := W.min'_mem wn
    have fr := sizes _ (subW mk)
    refine ⟨_,subW mk,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mk),?_⟩
    by_contra! lt
    have prodPositive : 0<∏q∈W,q := prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos)
    have bpow := Nat.mul_le_mul_left (2^(p+1).factorization 2) (show 1≤∏q∈W,q by omega)
    simp only [Nat.mul_one] at bpow
    have ep : (p+1).factorization 2<32 := by
      by_contra! hh
      have z := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have res := cert W (mem_powerset.mpr subW) wn ⟨_,ep⟩
    change f (W.min' wn)≤2^(p+1).factorization 2*(∏q∈W,q)-1 ∨ _ at res
    have eq : 2^(p+1).factorization 2*(∏q∈W,q)-1=p := by omega
    simp only [eq] at res
    have rem := ok p r
    have nzero : p%3≠0 := by
      intro h
      exact vu.2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three vu.1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have no3 : ¬3∣p+1 := fun h => pk (paid p pq h)
    have residue : p%3=1 := by omega
    rcases res with v|v|v|v|v|v
    · omega
    · exact rem.1 v
    · exact rem.2.1 v
    · exact (not_lt_of_ge rem.2.2) v
    · exact v residue
    · exact v vu.1
  choose! g gr gd ge using resp
  have inj : Set.InjOn g ↑H := by
    intro x hx y hy eq
    exact uniq x hx y hy (g x) (mem_filter.mp (gr x hx)).1 (gd x hx) (eq ▸ gd y hy)
  have im : H.image g⊆roots K := by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
    exact gr p hp
  have hpBound : (∏p∈H,cap p)≤∏q∈roots K,cap (f q) := by
    calc _ ≤ ∏p∈H,cap (f (g p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p hp).two_le))
          (fun p hp => cap_anti (sizes _ (gr p hp)).1 (ge p hp))
      _ = ∏x∈H.image g,cap (f x) := (prod_image (f:=fun x : ℕ => cap (f x)) inj).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le im
         (fun _ hx => zero_le_one.trans (one_cap (sizes _ (im hx)).1)) (fun _ hx _ => one_cap (sizes _ hx).1)
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=cap) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,cap p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,cap p)*(∏p∈V,cap p)=∏p∈M,cap p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,cap p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤∏p∈roots K,cap (f p) := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (sizes p hp).1))
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace E5Payer47
open Finset E5RemainderLeaves
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node8 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,127} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47} : Finset ℕ)) (D:=({3,5,7,31,61,127} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 424 else if x=47 then 424 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node7 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,751,1033} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127} : Finset ℕ)) (D:=({3,5,7,31,61,751,1033} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 3723 else if x=47 then 3723 else if x=127 then 3723 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node6 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127,1033} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,751} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127,1033} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127,1033} : Finset ℕ)) (D:=({3,5,7,31,61,751} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=127 then 6209 else if x=1033 then 6209 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node5 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,751} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 1033∈Q
  · apply node6 v ?_ ban
    rw [show ({11,47,127,1033} : Finset ℕ)=insert 1033 ({11,47,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node7 v sub
    rw [show ({3,5,7,31,61,751,1033} : Finset ℕ)=insert 1033 ({3,5,7,31,61,751} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node4 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127,751} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61,6007} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127,751} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127,751} : Finset ℕ)) (D:=({3,5,7,31,61,6007} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 21342 else if x=127 then 21342 else if x=751 then 21342 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node3 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127,751,6007} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127,751,6007} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127,751,6007} : Finset ℕ)) (D:=({3,5,7,31,61} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 52316 else if x=127 then 52316 else if x=6007 then 52316 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node2 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127,751} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 6007∈Q
  · apply node3 v ?_ ban
    rw [show ({11,47,127,751,6007} : Finset ℕ)=insert 6007 ({11,47,127,751} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node4 v sub
    rw [show ({3,5,7,31,61,6007} : Finset ℕ)=insert 6007 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node1 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47,127} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 751∈Q
  · apply node2 v ?_ ban
    rw [show ({11,47,127,751} : Finset ℕ)=insert 751 ({11,47,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node5 v sub
    rw [show ({3,5,7,31,61,751} : Finset ℕ)=insert 751 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node0 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,47} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 127∈Q
  · apply node1 v ?_ ban
    rw [show ({11,47,127} : Finset ℕ)=insert 127 ({11,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node8 v sub
    rw [show ({3,5,7,31,61,127} : Finset ℕ)=insert 127 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=47) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_el : 11∈Q) (_z : 47∈Q) (_ban : Disjoint Q ({3,5,7,31,61}:Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v el z ban
  exact node0 v (by simp [insert_subset_iff,el,z]) ban

end E5Payer47

namespace E5Cubic191
open Finset E5RemainderLeaves
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node2 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=191) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,191} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,43,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,191} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,191} : Finset ℕ)) (D:=({3,5,7,31,43,61} : Finset ℕ)) (J:=({127,8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 420 else if x=191 then 420 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node1 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=191) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,43,191} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,43,191} : Finset ℕ) := by
    rcases v.2.1 p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,43,191} : Finset ℕ)) (D:=({3,5,7,31,61} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=43 then 1742 else if x=191 then 1742 else 2) sub ban v.1 confined v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.2.2.2.2.2.1) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node0 :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=191) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_sub : ({11,191} : Finset ℕ) ⊆ Q) (_ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v sub ban
  by_cases h : 43∈Q
  · apply node1 v ?_ ban
    rw [show ({11,43,191} : Finset ℕ)=insert 43 ({11,191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node2 v sub
    rw [show ({3,5,7,31,43,61} : Finset ℕ)=insert 43 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    let upperLimit : ℚ := 9/8+1/(2:ℚ)^50
    let Inputs (Q : Finset ℕ) : Prop :=
      (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧
      (∀p∈Q,3∣p+1 → p=11 ∨ p=191) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      ((9/8:ℚ)≤abundance Q) ∧
      (abundance Q≤upperLimit)
    ∀ {Q : Finset ℕ} (_v : Inputs Q) (_el : 11∈Q) (_z : 191∈Q) (_ban : Disjoint Q ({3,5,7,31,61}:Finset ℕ)),
    False := by
  intro abundance upperLimit Inputs Q v el z ban
  exact node0 v (by simp [insert_subset_iff,el,z]) ban

end E5Cubic191



namespace E5CubicObstruction

open Finset E5RemainderLeaves

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem small_primes_absent :
    let abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    ∀ {Q : Finset ℕ} (_ordinary : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (_eleven : 11∈Q) (_closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) (_hi : abundance Q≤9/8+1/(2:ℚ)^50),
    Disjoint Q ({3,5,7,31,61}:Finset ℕ) := by
  intro abundance Q ordinary eleven closed hi
  have at_least (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    have pos : 0<(q:ℚ) := by exact_mod_cast (ordinary q hq).1.pos
    apply (one_le_div pos).2
    linarith
  have too_large {p : ℕ} (hp : p∈Q)
      (large : 9/8+1/(2:ℚ)^50<abundance {11,p}) : False := by
    have sub : ({11,p}:Finset ℕ)⊆Q := by simp [insert_subset_iff,eleven,hp]
    have le : abundance {11,p}≤abundance Q :=
      prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) sub
        (fun _ hm => zero_le_one.trans (at_least _ (sub hm)))
        (fun _ hm _ => at_least _ hm)
    exact (not_lt_of_ge (le.trans hi)) large
  have excl : 31∉Q := fun h => too_large h (by decide +kernel)
  refine disjoint_left.mpr ?_
  intro p hp hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact (ordinary 3 hp).2.2 rfl
  · exact too_large hp (by decide +kernel)
  · exact too_large hp (by decide +kernel)
  · exact excl hp
  · exact excl (closed 61 hp 31 (by decide) (by decide) (by decide) (by decide))

end E5CubicObstruction

namespace E11NineEnd

open Finset E5RemainderLeaves

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_window :
    let NoLowWindow : Prop :=
      ∀T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ q≠3) → 11∈T →
        (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) →
        (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
        (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) →
        ((∑p∈T,(p+1).factorization 3)≤2) →
        ((∑p∈T,(p+1).factorization 3)=2 → (9/8:ℚ)≤∏q∈T,(1+1/(q:ℚ))) →
        ((9/8-1/32768:ℚ)≤∏q∈T,(1+1/(q:ℚ))) →
        ((∏q∈T,(1+1/(q:ℚ)))≤9/8+1/(2:ℚ)^50) → False
    let _abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
    NoLowWindow := by
  intro NoLowWindow abundance T ordinary eleven closed unique square cost whenTwo low high
  have forma : (∏p∈T,(1+1/(p:ℚ)))=abundance T := by
    apply prod_congr rfl
    intro p hm
    have nz : (p:ℚ)≠0 := by exact_mod_cast (ordinary p hm).1.ne_zero
    field_simp
  rw [forma] at low high whenTwo
  have away := E5CubicObstruction.small_primes_absent ordinary eleven closed high
  have shape (p : ℕ) (hp : p∈T) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31 := by
    obtain ⟨pr,p2,p3⟩ := ordinary p hp
    refine ⟨pr,p2,p3,?_⟩
    rintro rfl
    exact disjoint_left.mp away hp (by decide)
  have weak : abundance T≤9/8+1/32768 := high.trans (by norm_num)
  by_cases two : (∑p∈T,(p+1).factorization 3)=2
  · obtain ⟨x,xm,which,support⟩ := E1052FiveLeaves.classify_nine_eighths_component
      shape closed unique eleven two low weak
    rcases which with rfl|rfl
    · exact E5Payer47.exclusion ⟨ordinary,support,closed,unique,square,whenTwo two,high⟩ eleven xm away
    · exact E5Cubic191.exclusion ⟨ordinary,support,closed,unique,square,whenTwo two,high⟩ eleven xm away
  · let v (p : ℕ) := (p+1).factorization 3
    have at11 : v 11=1 := by decide +kernel
    have s := sum_erase_add T v eleven
    change (∑p∈T,v p)≤2 at cost
    change ¬(∑p∈T,v p)=2 at two
    have empty : (∑p∈T.erase 11,v p)=0 := by omega
    have sole (p : ℕ) (hp : p∈T) (dd : 3∣p+1) : p=11 ∨ p=509 := by
      by_cases same : p=11
      · exact Or.inl same
      have pm := mem_erase.mpr ⟨same,hp⟩
      have le := single_le_sum (f:=v) (fun q _ => Nat.zero_le (v q)) pm
      have paid : 0<v p := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dd
      omega
    exact E1052FiveLeaves.no_large_with_eleven_at_nine_eighths shape closed unique (z:=509) (Or.inr rfl) (Or.inl (by decide))
      eleven sole low weak

end E11NineEnd

namespace E11Multiplicity


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stripped_kernel (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) :
    ∃ Q : Finset ℕ, (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) ∧ 5∈Q ∧ 11∈Q ∧
      (2^(padicValNat 2 n)+1)*8192*(∏q∈Q,(q+1))=
        2^(padicValNat 2 n+1)*6561*(∏q∈Q,q) := by
  classical
  have nz : n≠0 := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have hp := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬2≤n.factorization r := fun hh =>
      h3 ((repeated r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization nz).mpr hh⟩)
    omega
  have h3n : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,nz⟩
  obtain ⟨hP,E⟩ := kernel_balance_one perfect h3pf (by decide) simple
  rw [eleven,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  have hP3 : 3∉P := by simp [P]
  have hp5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,nz⟩
  have h5P : 5∈P := by simp [P,hp5]
  have kernel : ∀q : ℕ,q.Prime → q∣3^11 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP kernel E
  have fixed := E1052Strip.forced_fixed child seed
  have stripped := E1052Strip.strip_eleven fixed E
  let Q := P \ {7,17,67,83,331,661}
  have h11 := E1052ElevenForced.eleven_in_simple_primes hP hP3 odd E
  refine ⟨Q,?_,?_,?_,stripped⟩
  · intro q hq
    have pm : q∈P := (mem_sdiff.mp hq).1
    exact ⟨(hP q pm).1,(hP q pm).2,fun h => hP3 (h ▸ pm)⟩
  · exact mem_sdiff.mpr ⟨h5P,by decide⟩
  · exact mem_sdiff.mpr ⟨h11,by decide⟩

end E11Multiplicity

namespace E11Multiplicity
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- At most two prime factors, counted with multiplicity, occur in a
large odd binary exponent when three is the sole repeated odd prime,
its exponent is eleven, and five divides the unitary-perfect number. -/
theorem two_total (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (eleven : n.factorization 3=11) (five : 5∣n)
    (odd : padicValNat 2 n%2=1) (large : 50^3<padicValNat 2 n) :
    (padicValNat 2 n).primeFactorsList.length≤2 := by
  by_contra! many
  obtain ⟨b,r,s,ob,orr,os,hb,hr,hs,eq⟩ :=
    E11ThreeTower.three_factors (Nat.odd_iff.mpr odd) large (by omega)
  obtain ⟨C,d,F,src,deg,head,subseq,floor,tail,high,low⟩ :=
    E11ThreeTower.three_stages ob orr os hb hr hs
  obtain ⟨Q,hQ,h5,h11,E⟩ := stripped_kernel n perfect repeated eleven five odd
  rw [eq] at E
  exact E11ThreeForest.no_three_blocks hQ h5 h11 E11NineEnd.no_window E C d F
    src deg head subseq floor tail high low

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem prime_or_square {a : ℕ} (nz : a≠0) (large : 1<a)
    (card : a.primeFactors.card≤1) (few : a.primeFactorsList.length≤2) :
    a.Prime ∨ ∃p,p.Prime ∧ a=p^2 := by
  have prod := Nat.prod_primeFactorsList nz
  have prime : ∀q∈a.primeFactorsList,q.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  have same : ∀q∈a.primeFactorsList,∀r∈a.primeFactorsList,q=r := by
    intro q hq r hr
    exact (Finset.card_le_one.mp card) q (by simpa using hq) r (by simpa using hr)
  generalize eq : a.primeFactorsList=L at few prod prime same
  rcases L with _ | ⟨p,L⟩
  · simp at prod; omega
  rcases L with _ | ⟨r,L⟩
  · have pr := prime p (by simp)
    simp at prod
    exact Or.inl (prod ▸ pr)
  rcases L with _ | ⟨s,L⟩
  · have pr := prime p (by simp)
    have eq := same p (by simp) r (by simp)
    subst r
    exact Or.inr ⟨p,pr,by simpa [pow_two] using prod.symm⟩
  · simp at few

end E11Multiplicity

private theorem bounded_product (L : List ℕ) (few : L.length ≤ 2)
    (small : ∀ p ∈ L, p ≤ 65535) : L.prod ≤ 65535 ^ 2 := by
  rcases L with _ | ⟨p, L⟩
  · norm_num
  rcases L with _ | ⟨q, L⟩
  · have hp := small p (by simp)
    simpa using hp.trans (by norm_num : (65535 : ℕ) ≤ 65535 ^ 2)
  rcases L with _ | ⟨r, L⟩
  · have hp := small p (by simp)
    have hq := small q (by simp)
    simpa [pow_two] using Nat.mul_le_mul hp hq
  · simp only [List.length_cons] at few
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1_H1_R1.H1 := by
  refine ⟨65535 ^ 2, ?_⟩
  intro n admissible small
  rcases admissible with
    ⟨perfect, repeated, eleven, _, _, _, _, five, large, odd, rest⟩
  have few := E11Multiplicity.two_total
    n perfect repeated eleven five odd (by norm_num at large ⊢; omega)
  have nz : padicValNat 2 n ≠ 0 := by
    norm_num at large
    omega
  have bounded : ∀ p ∈ (padicValNat 2 n).primeFactorsList, p ≤ 65535 := by
    intro p hp
    exact small p (by simpa using hp)
  calc
    padicValNat 2 n = (padicValNat 2 n).primeFactorsList.prod :=
      (Nat.prod_primeFactorsList nz).symm
    _ ≤ 65535 ^ 2 := bounded_product _ few bounded
