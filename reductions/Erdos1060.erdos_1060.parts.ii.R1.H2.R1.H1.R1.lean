import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1
import Mathlib

/-!
# Odd prime cubes and the 2-adic cost of shared primes

For the shared-prime core in @andrewleber's parent reduction, separate its
2-part from the odd primes whose cubes divide the target and the odd primes
whose cubes do not. The first odd projection admits an exponent-vector bound.
Each prime in the second odd projection occurs once in k, and p+1 divides
the corresponding Euler factor of sigma(k). The product of these factors
charges one power of 2 per prime. H1 is the pointwise version of this count.

The two remaining inputs concern targets with arbitrarily many odd prime
cubes or arbitrarily high 2-adic valuation, respectively. Their cutoffs and
exponents can be chosen independently. Both inputs are necessary.
-/

open scoped BigOperators ArithmeticFunction.sigma

namespace E1060Parts

private def core (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p

private def deep (n c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors with p ≠ 2 ∧ p ^ 3 ∣ n, p ^ c.factorization p

private def shallow (n c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors with p ≠ 2 ∧ ¬p ^ 3 ∣ n, p ^ c.factorization p

theorem core_pos (k : ℕ) : 0 < core k := by
  unfold core
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

theorem core_dvd (k : ℕ) : core k ∣ k := by
  by_cases hk : k = 0
  · simp [hk]
  calc
    core k ∣ ∏ p ∈ k.primeFactors, p ^ k.factorization p :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = k := (Nat.prod_primeFactors_pow_factorization hk).symm

theorem core_factorization (k : ℕ) :
    (core k).factorization = k.factorization.filter (fun p => p ∣ σ 1 k) := by
  have hproduct : core k =
      (k.factorization.filter (fun p => p ∣ σ 1 k)).prod (· ^ ·) := by
    rw [Finsupp.prod_filter_index, Finsupp.support_filter, Nat.support_factorization]
    rfl
  rw [hproduct]
  apply Nat.factorization_prod_pow_eq_self_of_le_factorization
  intro p
  change (k.factorization.filter (fun p => p ∣ σ 1 k)) p ≤ k.factorization p
  rw [Finsupp.filter_apply]
  split <;> simp

theorem core_primeFactors (k : ℕ) :
    (core k).primeFactors = k.primeFactors.filter (fun p => p ∣ σ 1 k) := by
  rw [← Nat.support_factorization (core k), core_factorization,
    Finsupp.support_filter, Nat.support_factorization]

theorem split (n c : ℕ) (hc : 0 < c) :
    c = 2 ^ c.factorization 2 * deep n c * shallow n c := by
  have hodd : deep n c * shallow n c =
      ∏ p ∈ c.primeFactors with p ≠ 2, p ^ c.factorization p := by
    unfold deep shallow
    rw [← Finset.filter_filter, ← Finset.filter_filter,
      Finset.prod_filter_mul_prod_filter_not]
  have htwo : (∏ p ∈ c.primeFactors with p = 2, p ^ c.factorization p) =
      2 ^ c.factorization 2 := by
    rw [Finset.filter_eq']
    split_ifs with h
    · simp
    · have hzero : c.factorization 2 = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using h)
      simp [hzero]
  calc
    c = ∏ p ∈ c.primeFactors, p ^ c.factorization p :=
      Nat.prod_primeFactors_pow_factorization hc.ne'
    _ = (∏ p ∈ c.primeFactors with p = 2, p ^ c.factorization p) *
        ∏ p ∈ c.primeFactors with p ≠ 2, p ^ c.factorization p :=
      (Finset.prod_filter_mul_prod_filter_not _ (fun p => p = 2) _).symm
    _ = 2 ^ c.factorization 2 * deep n c * shallow n c := by
      rw [htwo, ← hodd, mul_assoc]

theorem shallow_core_eq (n k : ℕ) :
    shallow n (core k) =
      ∏ p ∈ k.primeFactors with p ≠ 2 ∧ p ∣ σ 1 k ∧ ¬p ^ 3 ∣ n,
        p ^ k.factorization p := by
  unfold shallow
  rw [core_primeFactors, Finset.filter_filter]
  have hfilters :
      (k.primeFactors.filter (fun p => p ∣ σ 1 k ∧ (p ≠ 2 ∧ ¬p ^ 3 ∣ n))) =
        k.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ σ 1 k ∧ ¬p ^ 3 ∣ n) := by
    ext p
    simp only [Finset.mem_filter]
    tauto
  refine Finset.prod_congr hfilters fun p hp => ?_
  have hdvd : p ∣ σ 1 k := (Finset.mem_filter.mp hp).2.2.1
  simp only [core_factorization, Finsupp.filter_apply, if_pos hdvd]

end E1060Parts

open scoped BigOperators

namespace E1060Projection

private theorem factorization_le_log_two {c n p : ℕ} (hn : 0 < n) (hc : c ∣ n) :
    c.factorization p ≤ Nat.log 2 n := by
  have hc0 : c ≠ 0 := by
    intro h
    subst c
    exact hn.ne' (zero_dvd_iff.mp hc)
  by_cases hp : p.Prime
  · have hpow : p ^ c.factorization p ∣ c :=
      (hp.pow_dvd_iff_le_factorization hc0).mpr le_rfl
    exact Nat.le_log_of_pow_le Nat.one_lt_two
      ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hn (hpow.trans hc)))
  · simp [Nat.factorization_eq_zero_of_not_prime c hp]

theorem card_image_factorization_prod_le
    (n : ℕ) (hn : 0 < n) (C S : Finset ℕ) (hC : ∀ c ∈ C, c ∣ n) :
    (C.image (fun c => ∏ p ∈ S, p ^ c.factorization p)).card ≤
      (Nat.log 2 n + 1) ^ S.card := by
  classical
  let encode (c : {c // c ∈ C}) (p : {p // p ∈ S}) : Fin (Nat.log 2 n + 1) :=
    ⟨c.val.factorization p.val, Nat.lt_succ_of_le (factorization_le_log_two hn (hC c.val c.property))⟩
  let decode (e : {p // p ∈ S} → Fin (Nat.log 2 n + 1)) : ℕ :=
    ∏ p ∈ S.attach, p.val ^ (e p).val
  let U : Finset ({p // p ∈ S} → Fin (Nat.log 2 n + 1)) := Finset.univ
  have hsub : C.image (fun c => ∏ p ∈ S, p ^ c.factorization p) ⊆ U.image decode := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_image.mpr ⟨encode ⟨c, hc⟩, Finset.mem_univ _, ?_⟩
    exact Finset.prod_attach S (fun p => p ^ c.factorization p)
  calc
    _ ≤ (U.image decode).card := Finset.card_le_card hsub
    _ ≤ U.card := Finset.card_image_le
    _ = _ := by simp [U]

theorem prod_selected_factorization_eq
    {n c : ℕ} (hn : 0 < n) (hc : c ∣ n) :
    (∏ p ∈ c.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 3 ∣ n), p ^ c.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 3 ∣ n), p ^ c.factorization p := by
  apply Finset.prod_subset
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hselect⟩
    rcases Nat.mem_primeFactors.mp hp with ⟨hprime, hpc, _⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hpc.trans hc, hn.ne'⟩, hselect⟩
  · intro p hp hp'
    have hselect := (Finset.mem_filter.mp hp).2
    have hnot : p ∉ c.primeFactors := fun h => hp' (Finset.mem_filter.mpr ⟨h, hselect⟩)
    have hzero : c.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rwa [Nat.support_factorization]
    simp [hzero]

theorem card_image_selected_factorization_prod_le
    (n : ℕ) (hn : 0 < n) (C : Finset ℕ) (hC : ∀ c ∈ C, c ∣ n) :
    (C.image (fun c =>
      ∏ p ∈ c.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 3 ∣ n), p ^ c.factorization p)).card ≤
      (Nat.log 2 n + 1) ^ (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 3 ∣ n)).card := by
  rw [Finset.image_congr (g := fun c =>
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 3 ∣ n), p ^ c.factorization p)
    (fun c hc => prod_selected_factorization_eq hn (hC c hc))]
  exact card_image_factorization_prod_le n hn C _ hC

end E1060Projection

namespace E1060Assemble
open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma BigOperators

theorem components_bound (n : ℕ) (hn : 0 < n) (C : Finset ℕ) (D S : ℕ → ℕ)
    (divides : ∀ c ∈ C, c ∣ n)
    (parts : ∀ c ∈ C, c = 2 ^ c.factorization 2 * D c * S c) :
    C.card ≤ (n.factorization 2 + 1) * ((C.image D).card * (C.image S).card) := by
  classical
  let f : ℕ → ℕ × ℕ × ℕ := fun c => (c.factorization 2, D c, S c)
  let A := range (n.factorization 2 + 1)
  let P := A ×ˢ ((C.image D) ×ˢ (C.image S))
  have b : C.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn f
    · intro c hc
      have dv := divides c hc
      have hc0 : c ≠ 0 := fun he => hn.ne' (by simpa [he] using dv)
      have h := (Nat.factorization_le_iff_dvd hc0 hn.ne').2 dv 2
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h), mem_product.mpr
        ⟨mem_image_of_mem D hc, mem_image_of_mem S hc⟩⟩
    · intro a ha b hb eq
      have h1 : a.factorization 2 = b.factorization 2 := congrArg (fun z : ℕ × ℕ × ℕ => z.1) eq
      have h2 : D a = D b := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) eq
      have h3 : S a = S b := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) eq
      calc a = _ := parts a ha
           _ = _ := by rw [h1,h2,h3]
           _ = b := (parts b hb).symm
  simpa only [P,A,card_product,card_range] using b

private theorem valuation_le_log (n : ℕ) (hn : 0<n) : n.factorization 2 ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  exact Nat.le_of_dvd hn (Nat.ordProj_dvd n 2)

private theorem support_le_log (n : ℕ) (hn : 0<n) : n.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
       _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
       _ ≤ n := Nat.le_of_dvd hn n.prod_primeFactors_dvd

private theorem log_base (n : ℕ) (hn : 0<n) (hL : 3 ≤ Real.log n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ Real.log n ^ 2 := by
  have hN : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hr : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hN
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hh
  have htwo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (Nat.log 2 n) : (0:ℝ) ≤ _),
    sq_nonneg (Real.log n - 3)]

private theorem low_count {q b t n : ℕ} (hn : 0<n) (hL : 3 ≤ Real.log n)
    (bound : q ≤ (Nat.log 2 n + 1)^t) (ht : t ≤ b) : (q:ℝ) ≤ Real.log n^(2*b) := by
  have r : (q:ℝ) ≤ (((Nat.log 2 n + 1 : ℕ):ℝ))^t := by exact_mod_cast bound
  have hl := log_base n hn hL
  calc (q:ℝ) ≤ _ := r
       _ ≤ (Real.log n^2)^t := by gcongr
       _ = Real.log n ^ (2*t) := (pow_mul ..).symm
       _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

private abbrev fibers (n : ℕ) := n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n
private abbrev cores (n : ℕ) := (fibers n).image E1060Parts.core
private abbrev dCount (n : ℕ) := ((cores n).image (E1060Parts.deep n)).card
private abbrev sCount (n : ℕ) := ((cores n).image (E1060Parts.shallow n)).card
private abbrev dRank (n : ℕ) := (n.primeFactors.filter (fun p => p ≠ 2 ∧ p^3 ∣ n)).card

private theorem divides_target (n : ℕ) (c : ℕ) (hc : c ∈ cores n) : c ∣ n := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  exact (E1060Parts.core_dvd k).trans (Nat.mem_divisors.mp (mem_filter.mp hk).1).1

theorem core_count_bound (n : ℕ) (hn : 0 < n) :
    (cores n).card ≤ (n.factorization 2 + 1) * (dCount n * sCount n) := by
  apply components_bound n hn (cores n) (E1060Parts.deep n) (E1060Parts.shallow n) (divides_target n)
  intro c hc
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  exact E1060Parts.split _ _ (E1060Parts.core_pos _)

theorem deep_bound (n : ℕ) (hn : 0 < n) : dCount n ≤ (Nat.log 2 n + 1)^dRank n :=
  E1060Projection.card_image_selected_factorization_prod_le n hn _ (divides_target n)

end E1060Assemble

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R1
open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma BigOperators

/-- A shallow odd shared prime contributes a factor of two to the divisor sum. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  let C := ((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).image
    (fun k => ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p))
  (C.image (fun c => ∏ p ∈ c.primeFactors with p ≠ 2 ∧ ¬ p ^ 3 ∣ n,
    p ^ c.factorization p)).card ≤ (n.primeFactors.card + 1) ^ n.factorization 2

/-- Only targets with many odd prime cubes need a bound for this projection. -/
def H2 : Prop := ∃ a B : ℕ, ∀ᶠ n : ℕ in atTop,
  B < (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 3 ∣ n)).card →
  let C := ((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).image
    (fun k => ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p))
  (((C.image (fun c => ∏ p ∈ c.primeFactors with p ≠ 2 ∧ p ^ 3 ∣ n,
    p ^ c.factorization p)).card : ℕ) : ℝ) ≤ Real.log n ^ a

/-- Only targets with high 2-adic valuation need a bound for the other projection. -/
def H3 : Prop := ∃ b V : ℕ, ∀ᶠ n : ℕ in atTop, V < n.factorization 2 →
  let C := ((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).image
    (fun k => ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p))
  (((C.image (fun c => ∏ p ∈ c.primeFactors with p ≠ 2 ∧ ¬ p ^ 3 ∣ n,
    p ^ c.factorization p)).card : ℕ) : ℝ) ≤ Real.log n ^ b
end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R1
open Finset ArithmeticFunction Filter E1060Assemble
open scoped ArithmeticFunction.sigma BigOperators

/-- Pointwise bound, also useful when both ranks are small at an individual target. -/
theorem pointwise (s : H1) (n : ℕ) (hn : 0<n) : (cores n).card ≤
    (n.factorization 2 + 1) *
      ((Nat.log 2 n + 1)^dRank n * (n.primeFactors.card + 1)^n.factorization 2) := by
  exact (core_count_bound n hn).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (deep_bound n hn) (s n hn)))

/-- For a cube-free target every odd part comes from at most two primes. -/
theorem cubefree_bound (s : H1) (n : ℕ) (hn : 0<n) (cf : ∀ p : ℕ, p.Prime → ¬ p^3 ∣ n) :
    (cores n).card ≤ 3 * (n.primeFactors.card + 1)^2 := by
  have e : dRank n=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨pr, _, hd⟩ := mem_filter.mp hp
    exact cf p (Nat.prime_of_mem_primeFactors pr) hd
  have v : n.factorization 2 ≤ 2 := by
    have h := cf 2 Nat.prime_two
    by_contra! hgt
    exact h ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').2 hgt)
  have x := pointwise s n hn
  rw [e, pow_zero, one_mul] at x
  exact x.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) v))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1.H1 := by
  rintro small ⟨a,B,hd⟩ ⟨b,V,hs⟩
  refine ⟨2 + (max a (2*B) + max b (2*V)), ?_⟩
  have lim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hd,hs,lim.eventually_ge_atTop 3, Filter.eventually_ge_atTop 1]
    with n hD hS hL hn
  change 3 ≤ Real.log n at hL
  have hl : 1 ≤ Real.log n := by linarith
  change ((cores n).card : ℝ) ≤ _
  have hr : (dCount n : ℝ) ≤ Real.log n ^ max a (2*B) := by
    by_cases high : B < dRank n
    · exact (hD high).trans (pow_le_pow_right₀ hl (le_max_left ..))
    · exact (low_count hn hL (deep_bound n hn) (by omega : dRank n ≤ B)).trans
        (pow_le_pow_right₀ hl (le_max_right ..))
  have ht : (sCount n : ℝ) ≤ Real.log n ^ max b (2*V) := by
    by_cases high : V < n.factorization 2
    · exact (hS high).trans (pow_le_pow_right₀ hl (le_max_left ..))
    · have cb := (small n hn).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (support_le_log n hn)) _)
      exact (low_count hn hL cb (by omega : n.factorization 2 ≤ V)).trans
        (pow_le_pow_right₀ hl (le_max_right ..))
  have hval : ((n.factorization 2 + 1 : ℕ):ℝ) ≤ Real.log n ^ 2 := by
    apply le_trans _ (log_base n hn hL)
    exact_mod_cast Nat.succ_le_succ (valuation_le_log n hn)
  have cc : ((cores n).card : ℝ) ≤ ((n.factorization 2 + 1 : ℕ):ℝ) * ((dCount n:ℝ)*(sCount n:ℝ)) := by
    exact_mod_cast core_count_bound n hn
  rw [pow_add, pow_add (Real.log n) (max a (2*B))]
  exact cc.trans (mul_le_mul hval (mul_le_mul hr ht (by positivity) (by positivity))
    (by positivity) (by positivity))

/-- Neither projection hypothesis asks for a stronger bound than the parent. -/
theorem projections_necessary (h : OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1.H1) : H2 ∧ H3 := by
  obtain ⟨a,ha⟩ := h
  constructor
  · refine ⟨a,0,?_⟩
    filter_upwards [ha] with n h _
    exact (show (dCount n:ℝ) ≤ ((cores n).card:ℝ) by exact_mod_cast Finset.card_image_le).trans h
  · refine ⟨a,0,?_⟩
    filter_upwards [ha] with n h _
    exact (show (sCount n:ℝ) ≤ ((cores n).card:ℝ) by exact_mod_cast Finset.card_image_le).trans h

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R1
