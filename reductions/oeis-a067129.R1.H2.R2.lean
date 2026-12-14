import OMAReductions.R_oeis_a067129_R1
import Mathlib

/-!
# Joint prime support of the neighbors of an even A067129 term

For even `k`, the prime factors of `k-3` and `k+3` larger than three are disjoint.
If `3 ∤ k`, their union contains at least sixteen primes, one neighbor contains at
least twelve, and that neighbor is at least 2180460221945005. If `3 ∣ k`, their
union still contains at least ten primes above three, one neighbor has at least
eight such primes as well as three itself, and that neighbor is at least 3234846615.

@BigBastid's PR #174333 proves an earlier individual prime-count bound and
supplies the Euler-product and ordered-support arguments adapted here.
@nixhound's December 2 desk note on this leaf derives the strict product
obstruction when three does not divide the center. Here the disjoint union
also bounds the product from above when both neighbors have small support.
At least one neighbor has at most one factor of three because they differ by six.
This yields the two remaining cases according to which neighbor is large.
-/

namespace OMA.R_oeis_a067129_R1_H2_R2
open OMA.S_oeis_a067129 (sigma IsTerm)
open Finset

theorem ordered_ge_of_count (s : Finset ℕ) {m : ℕ} (he : s.card=m)
    (i : Fin m) (t : ℕ) (allowed : ℕ → Prop) [DecidablePred allowed]
    (hall : ∀ x ∈ s, allowed x)
    (hc : ((range t).filter allowed).card ≤ i.val) :
    t ≤ s.orderEmbOfFin he i := by
  let e := s.orderEmbOfFin he
  by_contra! h
  have hi : i.val+1 ≤ m := i.isLt
  have hsub : (Finset.univ : Finset (Fin (i.val+1))).map
      ((Fin.castLEEmb hi).trans e.toEmbedding) ⊆
      (range t).filter allowed := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    change e (Fin.castLE hi j) ∈ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ((e.monotone ?_).trans_lt h), ?_⟩
    · exact show j.val ≤ i.val by omega
    · exact hall _ (s.orderEmbOfFin_mem he _)
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
  omega

theorem ratio_anti {a p : ℕ} (ha : 1 < a) (hap : a ≤ p) :
    (p:ℚ)/(p-1) ≤ (a:ℚ)/(a-1) := by
  have ha' : (1:ℚ) < a := by exact_mod_cast ha
  have hp' : (1:ℚ) < p := by exact_mod_cast ha.trans_le hap
  have hap' : (a:ℚ) ≤ p := by exact_mod_cast hap
  apply (div_le_div_iff₀ (by linarith : 0 < (p:ℚ)-1) (by linarith : 0 < (a:ℚ)-1)).mpr
  nlinarith only [hap']

theorem ratio_one {p:ℕ} (hp:1 < p) : (1:ℚ) ≤ (p:ℚ)/(p-1) := by
  have pos : 0 < (p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hp)
  apply (le_div_iff₀ pos).mpr
  linarith

/-- Ordered prime factors bound the Euler product above and the support product below. -/
theorem ranked_products (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p)
    (L : ℕ → ℕ) (n : ℕ) (rank : ∀ i < n, 1 < L i ∧ ((range (L i)).filter (fun p : ℕ => p.Prime ∧ 5≤p)).card ≤ i) :
    (s.card ≤ n → (∏ p∈s, (p:ℚ)/(p-1)) ≤ ∏ i∈range n, (L i:ℚ)/(L i-1)) ∧
    (n ≤ s.card → (∏ i∈range n, L i) ≤ ∏ p∈s, p) := by
  let e := s.orderEmbOfFin (rfl : s.card=s.card)
  have lr (i : Fin s.card) (hn : i.val < n) : L i.val ≤ e i :=
    ordered_ge_of_count s rfl i (L i.val) (fun p => p.Prime ∧ 5≤p) hs (rank i.val hn).2
  constructor
  · intro le
    have eq : (Finset.univ : Finset (Fin s.card)).map e.toEmbedding=s := by
      rw [Finset.map_eq_image]; exact s.image_orderEmbOfFin_univ rfl
    calc
      _ = ∏ i : Fin s.card, ((e i):ℚ)/(e i-1) := by
        conv_lhs => rw [←eq,Finset.prod_map]
        rfl
      _ ≤ ∏ i : Fin s.card, (L i.val:ℚ)/(L i.val-1) := by
        apply Finset.prod_le_prod
        · intro i _
          exact zero_le_one.trans (ratio_one ((hs _ (s.orderEmbOfFin_mem rfl i)).1.one_lt))
        · intro i _
          exact ratio_anti (rank _ (i.isLt.trans_le le)).1 (lr i (i.isLt.trans_le le))
      _ = ∏ i∈range s.card, (L i:ℚ)/(L i-1) := Fin.prod_univ_eq_prod_range (fun i : ℕ => (L i : ℚ) / (L i - 1)) s.card
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono le)
        (fun i hi => zero_le_one.trans (ratio_one (rank i ((Finset.mem_range.mp hi).trans_le le)).1))
        (fun i hi _ => ratio_one (rank _ (Finset.mem_range.mp hi)).1)
  · intro le
    let emb := (Fin.castLEEmb le).trans e.toEmbedding
    have sub : (Finset.univ : Finset (Fin n)).map emb ⊆ s := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
      exact s.orderEmbOfFin_mem rfl (Fin.castLE le i)
    calc
      _ = ∏ i : Fin n, L i.val := (Fin.prod_univ_eq_prod_range _ _).symm
      _ ≤ ∏ i : Fin n, emb i := Finset.prod_le_prod' fun i _ => lr (Fin.castLE le i) i.isLt
      _ = ∏ i∈(Finset.univ : Finset (Fin n)).map emb, i := by simp [Finset.prod_map]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' sub (fun p hp _ => (hs p hp).1.one_lt.le)

theorem certified_bounds (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    (s.card ≤ 7 → (∏ p∈s, (p:ℚ)/(p-1)) ≤ 2038/1000) ∧
    (s.card ≤ 9 → (∏ p∈s, (p:ℚ)/(p-1)) ≤ 2181/1000) ∧
    (s.card ≤ 14 → (∏ p∈s, (p:ℚ)/(p-1)) ≤ 2450/1000) ∧
    (s.card ≤ 11 → (∏ p∈s, (p:ℚ)/(p-1)) ≤ 2298/1000) ∧
    (s.card ≤ 15 → (∏ p∈s, (p:ℚ)/(p-1)) ≤ 2492/1000) ∧
    (s.card ≤ 22 → (∏ p∈s, (p:ℚ)/(p-1)) ≤ 2742/1000) ∧
    (8 ≤ s.card → 1078282205 ≤ ∏ p∈s, p) ∧
    (12 ≤ s.card → 2180460221945005 ≤ ∏ p∈s, p) := by
  let L (i : ℕ) := ([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]:List ℕ)[i]!
  have h : ∀ i < 22, 1 < L i ∧ ((range (L i)).filter (fun p : ℕ => p.Prime ∧ 5≤p)).card ≤ i := by
    intro i hi
    interval_cases i <;> decide
  have rank (n : ℕ) (hn : n≤22) := ranked_products s hs L n (fun i hi => h i (hi.trans_le hn))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hc
    apply ((rank 7 (by decide)).1 hc).trans
    norm_num [Finset.prod_range_succ,L]
  · intro hc
    apply ((rank 9 (by decide)).1 hc).trans
    norm_num [Finset.prod_range_succ,L]
  · intro hc
    apply ((rank 14 (by decide)).1 hc).trans
    norm_num [Finset.prod_range_succ,L]
  · intro hc
    apply ((rank 11 (by decide)).1 hc).trans
    norm_num [Finset.prod_range_succ,L]
  · intro hc
    apply ((rank 15 (by decide)).1 hc).trans
    norm_num [Finset.prod_range_succ,L]
  · intro hc
    apply ((rank 22 (by decide)).1 hc).trans
    norm_num [Finset.prod_range_succ,L]
  · intro hc
    apply le_trans _ ((rank 8 (by decide)).2 hc)
    norm_num [Finset.prod_range_succ,L]
  · intro hc
    apply le_trans _ ((rank 12 (by decide)).2 hc)
    norm_num [Finset.prod_range_succ,L]

theorem sigma_euler_bound {n : ℕ} (hn : n ≠ 0) :
    (sigma n : ℚ) ≤ (∏ p ∈ n.primeFactors, (p : ℚ) / (p-1)) * n := by
  have hs : sigma n = ∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p+1), p^j :=
    Nat.sum_divisors hn
  have hn' := Nat.prod_primeFactors_pow_factorization hn
  rw [hs, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((p : ℚ) / (p-1)) * ((p ^ n.factorization p : ℕ) : ℚ) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
      intro p hp
      have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
      have hep : p-1+1=p := by omega
      have he := geom_sum_mul_add (p-1) (n.factorization p+1)
      rw [hep, pow_succ] at he
      have hle : (∑ i ∈ range (n.factorization p+1), p^i) * (p-1) ≤ p^n.factorization p * p := by
        omega
      have hle' := (show ((∑ i ∈ range (n.factorization p+1), p^i : ℕ) : ℚ) *
          ((p-1:ℕ):ℚ) ≤ ((p^n.factorization p : ℕ):ℚ) * p by
        exact_mod_cast hle)
      rw [Nat.cast_sub hp1.le] at hle'
      norm_num only [Nat.cast_one] at hle'
      have hpos : 0 < (p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hp1)
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      simpa only [mul_comm] using hle'
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← hn']

theorem oddNeighbors {k n : ℕ} (hk : 6 ≤ k) (he : Even k) (hn : n=k-3 ∨ n=k+3) : ¬ 2 ∣ n := by
  rw [even_iff_two_dvd] at he
  obtain ⟨j,hj⟩ := he
  intro hn2
  obtain ⟨i,hi⟩ := hn2
  rcases hn with h|h <;> omega

theorem neighbor_prime_ge_three {k n : ℕ} (hk : 6 ≤ k) (he : Even k) (hn : n=k-3 ∨ n=k+3) (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h2 := hpp.two_le
  by_contra! h
  have he' : p=2 := by omega
  exact oddNeighbors hk he hn (he' ▸ Nat.dvd_of_mem_primeFactors hp)

theorem center_bound {k : ℕ} (hk : 78 ≤ k) (he : Even k) :
    7*k+14 ≤ 2*sigma (2*k) := by
  obtain ⟨j,hj⟩ := he
  have heq : k=2*j := by omega
  clear hj
  subst k
  have hs : ({1,2,4,j,2*j,4*j} : Finset ℕ) ⊆ (2*(2*j)).divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact ⟨2*j,rfl⟩
    · exact ⟨j,by omega⟩
    · exact ⟨4,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  have h := Finset.sum_le_sum_of_subset hs (f:=id)
  change (∑ d ∈ ({1,2,4,j,2*j,4*j}:Finset ℕ),d) ≤ sigma (2*(2*j)) at h
  simp [show 1 ≠ j by omega, show 1 ≠ 2*j by omega, show 1 ≠ 4*j by omega,
    show 2 ≠ j by omega, show 2 ≠ 2*j by omega, show 2 ≠ 4*j by omega,
    show 4 ≠ j by omega, show 4 ≠ 2*j by omega, show 4 ≠ 4*j by omega,
    show j ≠ 2*j by omega, show j ≠ 4*j by omega, show 2*j ≠ 4*j by omega] at h
  omega

theorem center_three_bound {k : ℕ} (hk : 78 ≤ k) (six : 6 ∣ k) :
    14*k+36 ≤ 3*sigma (2*k) := by
  obtain ⟨j,rfl⟩ := six
  have hs : ({12,j,2*j,3*j,4*j,6*j,12*j} : Finset ℕ) ⊆ (2*(6*j)).divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨j,by omega⟩
    · exact ⟨12,by omega⟩
    · exact ⟨6,by omega⟩
    · exact ⟨4,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  have h := Finset.sum_le_sum_of_subset hs (f:=id)
  change (∑ d∈({12,j,2*j,3*j,4*j,6*j,12*j}:Finset ℕ),d) ≤ sigma (2*(6*j)) at h
  simp [show 12 ≠ j by omega, show 12 ≠ 2*j by omega, show 12 ≠ 3*j by omega,
    show 12 ≠ 4*j by omega, show 12 ≠ 6*j by omega, show 12 ≠ 12*j by omega,
    show j ≠ 2*j by omega, show j ≠ 3*j by omega, show j ≠ 4*j by omega,
    show j ≠ 6*j by omega, show j ≠ 12*j by omega, show 2*j ≠ 3*j by omega,
    show 2*j ≠ 4*j by omega, show 2*j ≠ 6*j by omega, show 2*j ≠ 12*j by omega,
    show 3*j ≠ 4*j by omega, show 3*j ≠ 6*j by omega, show 3*j ≠ 12*j by omega,
    show 4*j ≠ 6*j by omega, show 4*j ≠ 12*j by omega, show 6*j ≠ 12*j by omega] at h
  omega

theorem support_prime {k n : ℕ} (hk : 78 ≤ k) (he : Even k)
    (hn : n=k-3 ∨ n=k+3) : ∀ p ∈ n.primeFactors.erase 3, p.Prime ∧ 5≤p := by
  intro p hp
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
  have prime := Nat.prime_of_mem_primeFactors mem
  have three := neighbor_prime_ge_three (by omega) he hn p mem
  refine ⟨prime,?_⟩
  by_contra! bad
  have : p=4 := by omega
  subst p
  norm_num at prime

theorem support_disjoint {k : ℕ} (hk : 78 ≤ k) (he : Even k) :
    Disjoint ((k-3).primeFactors.erase 3) ((k+3).primeFactors.erase 3) := by
  rw [Finset.disjoint_left]
  intro p hl hr
  have sp := support_prime hk he (Or.inl rfl) p hl
  have dl := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hl).2
  have dr := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  have d6 : p∣6 := by simpa [show k+3-(k-3)=6 by omega] using Nat.dvd_sub dr dl
  have pl := Nat.le_of_dvd (by decide : 0<6) d6
  rcases (by omega : p=5 ∨ p=6) with rfl|rfl <;> norm_num at *

theorem sigma_erased_bound {n : ℕ} (hn : 0<n) :
    (sigma n:ℚ) ≤ (if 3∣n then (3/2:ℚ) else 1) *
      (∏ p∈n.primeFactors.erase 3, (p:ℚ)/(p-1)) * n := by
  apply (sigma_euler_bound hn.ne').trans_eq
  by_cases h : 3∣n
  · rw [if_pos h]
    have mem : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h,hn.ne'⟩
    have e := Finset.mul_prod_erase n.primeFactors (fun p:ℕ => (p:ℚ)/(p-1)) mem
    have r : ((3:ℕ):ℚ) / (((3:ℕ):ℚ)-1) = 3/2 := by norm_num
    rw [r] at e
    rw [e]
  · rw [if_neg h,one_mul]
    rw [Finset.erase_eq_of_notMem (fun mem => h (Nat.dvd_of_mem_primeFactors mem))]

theorem small_term {k : ℕ} (hk:k<78) (he:Even k) : ¬ IsTerm k := by
  have check : ∀ i:Fin 39, ¬ IsTerm (2*i.val) := by
    unfold IsTerm sigma
    decide +kernel
  obtain ⟨n,h⟩ := he
  exact (show k=2*n by omega) ▸ check ⟨n,by omega⟩

theorem sigma_single_three {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) (h9 : ¬9 ∣ n) :
    (sigma n : ℚ) ≤ (4/3 : ℚ) * (∏ p ∈ n.primeFactors.erase 3, (p : ℚ)/(p-1)) * n := by
  obtain ⟨u,rfl⟩ := h3
  have hu : 0 < u := by omega
  have nu : ¬ 3 ∣ u := by omega
  have hp : Nat.Prime 3 := by decide
  have cop := hp.coprime_iff_not_dvd.mpr nu
  have sm : sigma (3*u) = sigma 3 * sigma u := by
    unfold sigma
    simpa only [ArithmeticFunction.sigma_one_apply] using
      (ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime cop
  have s3 : sigma 3 = 4 := by decide
  have fact : (3*u).primeFactors.erase 3 = u.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hu.ne', Finset.erase_union_distrib]
    have nn : 3 ∉ u.primeFactors := fun h => nu (Nat.dvd_of_mem_primeFactors h)
    simp [hp,nn]
  rw [sm,s3,fact,Nat.cast_mul,Nat.cast_mul]
  push_cast
  have e := sigma_euler_bound hu.ne'
  linarith only [e]

theorem pair_bounds {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hd : Disjoint S T) (three : Prop) [Decidable three]
    (hTests : ((if three then (29/9 : ℚ) else 7/2) <
        (∏ p ∈ S, (p : ℚ)/(p-1)) + ∏ p ∈ T, (p : ℚ)/(p-1)) ∧
      (three →
        let A := ∏ p ∈ S, (p : ℚ)/(p-1)
        let B := ∏ p ∈ T, (p : ℚ)/(p-1)
        28 < 8*(A+B)+A ∨ 28 < 8*(A+B)+B)) :
    (if three then 10 else 16) ≤ (S ∪ T).card ∧
    ((if three then 8 else 12) ≤ S.card ∨ (if three then 8 else 12) ≤ T.card) := by
  let A := ∏ p ∈ S, (p : ℚ)/(p-1)
  let B := ∏ p ∈ T, (p : ℚ)/(p-1)
  obtain ⟨hSum,weighted⟩ := hTests
  change three → 28 < 8*(A+B)+A ∨ 28 < 8*(A+B)+B at weighted
  change _ < A+B at hSum
  have oneA : 1 ≤ A := Finset.one_le_prod fun p hp => ratio_one (hS p hp).1.one_lt
  have oneB : 1 ≤ B := Finset.one_le_prod fun p hp => ratio_one (hT p hp).1.one_lt
  have joint := mul_nonneg (sub_nonneg.mpr oneA) (sub_nonneg.mpr oneB)
  have hU : ∀ p ∈ S ∪ T, p.Prime ∧ 5 ≤ p := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hS p) (hT p)
  obtain ⟨as7,_,_,as11,_⟩ := certified_bounds S hS
  obtain ⟨bs7,_,_,bs11,_⟩ := certified_bounds T hT
  obtain ⟨_,uq9,uq14,_,uq15,uq22,_⟩ := certified_bounds (S ∪ T) hU
  rw [Finset.prod_union hd] at uq9 uq14 uq15 uq22
  have cu := Finset.card_union_le S T
  by_cases ht : three
  · simp only [if_pos ht] at hSum ⊢
    constructor
    · by_contra! bad
      have pr : A*B ≤ 2181/1000 := uq9 (by omega)
      nlinarith only [hSum,joint,pr]
    · by_contra! bad
      obtain ⟨l,r⟩ := bad
      have au : A ≤ 2038/1000 := as7 (by omega)
      have bu : B ≤ 2038/1000 := bs7 (by omega)
      have pu : A*B ≤ 2450/1000 := uq14 (by omega)
      have rect := mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr bu)
      rcases weighted ht with w|w
      · linarith only [w,au,pu,rect]
      · linarith only [w,bu,pu,rect]
  · simp only [if_neg ht] at hSum ⊢
    constructor
    · by_contra! bad
      have pr : A*B ≤ 2492/1000 := uq15 (by omega)
      nlinarith only [hSum,joint,pr]
    · by_contra! bad
      obtain ⟨l,r⟩ := bad
      have au : A ≤ 2298/1000 := as11 (by omega)
      have bu : B ≤ 2298/1000 := bs11 (by omega)
      have pu : A*B ≤ 2742/1000 := uq22 (by omega)
      nlinarith only [hSum,pu,mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr bu)]

theorem candidate_sum {k : ℕ} (hk : 78 ≤ k) (he : Even k) (term : IsTerm k) :
    ((if 3 ∣ k then (29/9 : ℚ) else 7/2) <
    (∏ p ∈ (k-3).primeFactors.erase 3, (p : ℚ)/(p-1)) +
     ∏ p ∈ (k+3).primeFactors.erase 3, (p : ℚ)/(p-1)) ∧
    (3 ∣ k →
      let A := ∏ p ∈ (k-3).primeFactors.erase 3, (p : ℚ)/(p-1)
      let B := ∏ p ∈ (k+3).primeFactors.erase 3, (p : ℚ)/(p-1)
      28 < 8*(A+B)+A ∨ 28 < 8*(A+B)+B) := by
  let A := ∏ p ∈ (k-3).primeFactors.erase 3, (p : ℚ)/(p-1)
  let B := ∏ p ∈ (k+3).primeFactors.erase 3, (p : ℚ)/(p-1)
  change (_ < A+B) ∧ (3 ∣ k → 28 < 8*(A+B)+A ∨ 28 < 8*(A+B)+B)
  have oneA : 1 ≤ A := Finset.one_le_prod fun p hp =>
    ratio_one (support_prime hk he (Or.inl rfl) p hp).1.one_lt
  have hl := sigma_erased_bound (n:=k-3) (by omega)
  have hr := sigma_erased_bound (n:=k+3) (by omega)
  have lc : ((k-3:ℕ):ℚ) = (k:ℚ)-3 := by rw [Nat.cast_sub (by omega : 3 ≤ k)]; norm_num
  have ld : 3 ∣ k-3 ↔ 3 ∣ k := by omega
  have rd : 3 ∣ k+3 ↔ 3 ∣ k := by omega
  simp only [ld,lc] at hl
  simp only [rd,Nat.cast_add,Nat.cast_ofNat] at hr
  change _ ≤ _ * A * _ at hl
  change _ ≤ _ * B * _ at hr
  have ie : (sigma (k-3):ℚ)+(sigma (k+3):ℚ) = sigma (2*k) := by exact_mod_cast term.2
  have pos : (0:ℚ) ≤ (k:ℚ)+3 := by positivity
  by_cases h : 3 ∣ k
  · rw [if_pos h] at hl hr ⊢
    have six : 6 ∣ k := by
      have d := even_iff_two_dvd.mp he
      omega
    have cen : 14*(k:ℚ)+36 ≤ 3*(sigma (2*k):ℚ) := by exact_mod_cast center_three_bound hk six
    have oneB : 1 ≤ B := Finset.one_le_prod fun p hp =>
      ratio_one (support_prime hk he (Or.inr rfl) p hp).1.one_lt
    have weighted : 28 < 8*(A+B)+A ∨ 28 < 8*(A+B)+B := by
      by_cases left : 9 ∣ k-3
      · left
        have right : ¬9 ∣ k+3 := by omega
        have above := sigma_single_three (by omega : 0 < k+3) (rd.mpr h) right
        rw [Nat.cast_add,Nat.cast_ofNat] at above
        change _ ≤ _ * B * _ at above
        by_contra! bad
        have e := mul_le_mul_of_nonneg_right bad pos
        linarith only [hl,above,ie,cen,oneA,e]
      · right
        have below := sigma_single_three (by omega : 0 < k-3) (ld.mpr h) left
        rw [lc] at below
        change _ ≤ _ * A * _ at below
        by_contra! bad
        have e := mul_le_mul_of_nonneg_right bad pos
        linarith only [below,hr,ie,cen,oneA,e]
    refine ⟨?_,fun _ => weighted⟩
    rcases weighted with w|w <;> linarith only [w,oneA,oneB]
  · rw [if_neg h,one_mul] at hl hr
    rw [if_neg h]
    refine ⟨?_,fun h' => False.elim (h h')⟩
    have cen : 7*(k:ℚ)+14 ≤ 2*(sigma (2*k):ℚ) := by exact_mod_cast center_bound hk he
    by_contra! bad
    have e := mul_le_mul_of_nonneg_right bad pos
    linarith only [hl,hr,ie,cen,oneA,e]

theorem neighbor_minimum {n : ℕ} (hn : 0 < n) (hs : ∀ p ∈ n.primeFactors.erase 3, p.Prime ∧ 5 ≤ p)
    (three : Prop) [Decidable three] (hd : three → 3 ∣ n)
    (count : (if three then 8 else 12) ≤ (n.primeFactors.erase 3).card) :
    (if three then 3234846615 else 2180460221945005) ≤ n := by
  obtain ⟨_,_,_,_,_,_,c8,c12⟩ := certified_bounds _ hs
  have dp := Nat.prod_primeFactors_dvd n
  by_cases h : three
  · rw [if_pos h] at count ⊢
    have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hd h,hn.ne'⟩
    have prod := Finset.mul_prod_erase n.primeFactors id h3
    change 3 * (∏ p ∈ n.primeFactors.erase 3, p) = ∏ p ∈ n.primeFactors, p at prod
    have lo := c8 count
    have hi := Nat.le_of_dvd hn dp
    omega
  · rw [if_neg h] at count ⊢
    apply (c12 count).trans
    exact Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset 3 _)).trans dp)

/-- Both neighbors together, and one neighbor separately, must have large support. -/
theorem even_term_support {k : ℕ} (he : Even k) (term : IsTerm k) :
    let primes (n : ℕ) := n.primeFactors.erase 3
    let total := if 3 ∣ k then 10 else 16
    let count := if 3 ∣ k then 8 else 12
    let bound := if 3 ∣ k then 3234846615 else 2180460221945005
    total ≤ (primes (k-3) ∪ primes (k+3)).card ∧
      ((count ≤ (primes (k-3)).card ∧ bound ≤ k-3) ∨
       (count ≤ (primes (k+3)).card ∧ bound ≤ k+3)) := by
  have hk : 78 ≤ k := by
    by_contra! small
    exact small_term small he term
  have hl := support_prime hk he (Or.inl rfl)
  have hr := support_prime hk he (Or.inr rfl)
  obtain ⟨both,high⟩ := pair_bounds hl hr (support_disjoint hk he) (3 ∣ k) (candidate_sum hk he term)
  refine ⟨both,?_⟩
  rcases high with left|right
  · exact Or.inl ⟨left,neighbor_minimum (by omega) hl (3 ∣ k) (by omega) left⟩
  · exact Or.inr ⟨right,neighbor_minimum (by omega) hr (3 ∣ k) (by omega) right⟩

/-- The numerical lower bound on the center holds for every even term. -/
theorem even_term_minimum {k : ℕ} (he : Even k) (term : IsTerm k) :
    (if 3 ∣ k then 3234846612 else 2180460221945002) ≤ k := by
  obtain ⟨_,h⟩ := even_term_support he term
  dsimp only at h
  split_ifs at * <;> omega

/-- Residual even candidates with the large support in the lower neighbor. -/
def H1 : Prop := ∀ k : ℕ, Even k → (∀ m : ℕ, k ≠ m ^ 2 ∧ k ≠ 2 * m ^ 2) →
    (if 3 ∣ k then 10 else 16) ≤ ((k-3).primeFactors.erase 3 ∪ (k+3).primeFactors.erase 3).card →
    (if 3 ∣ k then 8 else 12) ≤ ((k-3).primeFactors.erase 3).card →
    (if 3 ∣ k then 3234846615 else 2180460221945005) ≤ k-3 → ¬ IsTerm k

/-- Residual even candidates with the large support in the upper neighbor. -/
def H2 : Prop := ∀ k : ℕ, Even k → (∀ m : ℕ, k ≠ m ^ 2 ∧ k ≠ 2 * m ^ 2) →
    (if 3 ∣ k then 10 else 16) ≤ ((k-3).primeFactors.erase 3 ∪ (k+3).primeFactors.erase 3).card →
    (if 3 ∣ k then 8 else 12) ≤ ((k+3).primeFactors.erase 3).card →
    (if 3 ∣ k then 3234846615 else 2180460221945005) ≤ k+3 → ¬ IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a067129_R1.H2 := by
  intro h1 h2 k he hs term
  obtain ⟨both,high⟩ := even_term_support he term
  rcases high with ⟨left,minimum⟩ | ⟨right,minimum⟩
  · exact h1 k he hs both left minimum term
  · exact h2 k he hs both right minimum term

end OMA.R_oeis_a067129_R1_H2_R2
