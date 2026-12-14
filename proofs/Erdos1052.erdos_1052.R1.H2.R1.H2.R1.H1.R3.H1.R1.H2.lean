import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R1
import Mathlib

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3
-- Credit: @i-kacba
-- H1 := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →     3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →     (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →     S.card ≤ K

/-! Rational q18 and mixed-leaf bounds for the sparse `19`-core cardinality step. -/

open scoped BigOperators
open Finset
namespace SparseCard

theorem q1 {S : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ z ∈ S, 0 ≤ f z) :
    1 + ∑ z ∈ S, f z ≤ ∏ z ∈ S, (1 + f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    have h := ih (fun p hp => hf p (mem_insert_of_mem hp))
    have hz' := hf z (mem_insert_self z S)
    have hs : 0 ≤ ∑ p ∈ S, f p :=
      sum_nonneg (fun p hp => hf p (mem_insert_of_mem hp))
    rw [sum_insert hz, prod_insert hz]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + f z by linarith),
      mul_nonneg hz' hs]

theorem q2 {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ((S.card : ℚ)+3) * (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4/2097 := by
  let k : ℚ := S.card
  have h := q1 (S := S) (f := fun z => (k+3) * (1/(z:ℚ))) (by
    intro z hz; dsimp [k]; positivity)
  have hprod : ∏ z ∈ S, (1+(k+3)*(1/(z:ℚ))) ≤ 2101/2097 := by
    refine le_trans (prod_le_prod (fun z hz => ?_) (fun z hz => ?_)) hp
    · dsimp [k]; positivity
    · obtain ⟨h128,hk⟩ := hadm z hz
      have h1 : k+3 ≤ (z:ℚ) := by dsimp [k]; exact_mod_cast hk
      have h2 : (0:ℚ) < z := by exact_mod_cast (show 0 < z by omega)
      have hd : 0 < (z:ℚ)-2-k := by linarith
      change 1+(k+3)*(1/(z:ℚ)) ≤ ((z:ℚ)+1)/((z:ℚ)-2-k)
      field_simp
      nlinarith [sq_nonneg k, show 0 ≤ k by dsimp [k]; positivity]
  rw [← mul_sum] at h
  dsimp [k] at h hprod
  linarith

theorem q3 {S : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ z ∈ S, 0 ≤ f z ∧ f z ≤ 1) :
    1 - ∑ z ∈ S, f z ≤ ∏ z ∈ S, (1 - f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    have hfS := fun p (hp : p ∈ S) => hf p (mem_insert_of_mem hp)
    obtain ⟨hz0, hz1⟩ := hf z (mem_insert_self z S)
    have hsum : 0 ≤ ∑ p ∈ S, f p := sum_nonneg (fun p hp => (hfS p hp).1)
    have h := mul_le_mul_of_nonneg_left (ih hfS) (sub_nonneg.mpr hz1)
    rw [sum_insert hz, prod_insert hz]
    nlinarith [mul_nonneg hz0 hsum]

theorem q4 {S : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ z ∈ S, 0 ≤ f z) (hsum : ∑ z ∈ S, f z < 1) :
    (∏ z ∈ S, (1 + f z)) ≤ 1 / (1 - ∑ z ∈ S, f z) := by
  have hsmall (z) (hz : z ∈ S) : f z ≤ 1 :=
    (single_le_sum (f := f) hf hz).trans hsum.le
  have h := q3 (S := S) (f := f) (fun z hz => ⟨hf z hz, hsmall z hz⟩)
  have hprod : (∏ z ∈ S, (1 + f z)) * (∏ z ∈ S, (1 - f z)) ≤ 1 := by
    rw [← prod_mul_distrib]
    exact prod_le_one (fun z hz => mul_nonneg (by linarith [hf z hz])
      (sub_nonneg.mpr (hsmall z hz))) (fun z _ => by nlinarith [sq_nonneg (f z)])
  exact (le_div_iff₀ (by linarith)).mpr
    ((mul_le_mul_of_nonneg_left h (prod_nonneg (fun z hz => by linarith [hf z hz]))).trans hprod)

/-- The exact unitary q18 is in the search window once both corrections are small. -/
theorem q5 {S : Finset ℕ} {f : ℕ → ℚ} {k d P : ℚ}
    (hk : (2:ℚ)^44 < k) (hd : 0 < d) (hdk : d ≤ 1/k)
    (hf : ∀ z ∈ S, 0 ≤ f z) (hs : ∑ z ∈ S, f z ≤ 1/k)
    (hP : (1+d) * (∏ z ∈ S, (1+f z)) * P = 2) :
    2-1/(2:ℚ)^40 < P ∧ P < 2 := by
  have hk1 : 1 < k := by norm_num at hk; linarith
  have hki : 1/k < 1 := (div_lt_one (by linarith)).mpr hk1
  have hpos : 0 < ∏ z ∈ S, (1 + f z) := prod_pos (fun z hz => by linarith [hf z hz])
  have hge : 1 ≤ ∏ z ∈ S, (1 + f z) := one_le_prod (fun z hz => by linarith [hf z hz])
  have hPpos : 0 < P := pos_of_mul_pos_right (by rw [hP]; norm_num) (by positivity)
  have hprod := q4 hf (hs.trans_lt hki)
  have hprod' : (∏ z ∈ S, (1 + f z)) ≤ 1 / (1 - 1/k) :=
    hprod.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hmul := mul_le_mul (show 1+d ≤ 1 + 1/k by linarith) hprod' hpos.le (by positivity)
  have hbound := mul_le_mul_of_nonneg_right hmul hPpos.le
  rw [hP] at hbound
  constructor
  · have hR : 2 ≤ ((k+1)/(k-1))*P := by
      have he : (1+1/k) * (1/(1-1/k)) = (k+1)/(k-1) := by
        field_simp [show k ≠ 0 by linarith, show k-1 ≠ 0 by linarith]
      rwa [he] at hbound
    have hR' : 2*(k-1) ≤ (k+1)*P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hR
      exact hR
    by_contra! hc
    have := mul_le_mul_of_nonneg_left hc (show 0 ≤ k+1 by linarith)
    norm_num at hk this ⊢
    linarith
  · have h1 : 1 < (1+d) * (∏ z ∈ S, (1 + f z)) :=
      lt_of_lt_of_le (by linarith : 1 < (1+d)*1) (mul_le_mul_of_nonneg_left hge (by linarith))
    nlinarith [mul_lt_mul_of_pos_right h1 hPpos]

/-- For a finite set of S-smooth integers greater than one, take out its least
prime factor. The resulting pairs lie in S times the same bounded smooth set. -/
theorem q6 {S U : Finset ℕ}
    (hU : ∀ v ∈ U, 1 < v ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ S)
    (hσ : ∑ z ∈ S, 1/(z:ℚ) < 1) :
    ∑ v ∈ U, 1/(v:ℚ) ≤ (∑ z ∈ S, 1/(z:ℚ)) / (1 - ∑ z ∈ S, 1/(z:ℚ)) := by
  classical
  let B := (U.sup id) + 1
  let V := (Icc 1 B).filter (fun v => ∀ r : ℕ, r.Prime → r ∣ v → r ∈ S)
  have hV : ∀ v, v ∈ V ↔ (1 ≤ v ∧ v ≤ B) ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ S := by
    intro v; simp [V]
  have h1 : 1 ∈ V := (hV 1).mpr ⟨⟨by omega, by dsimp [B]; omega⟩,
    fun r hr h => False.elim (hr.not_dvd_one h)⟩
  let split := fun (v : ℕ) => (v.minFac, v / v.minFac)
  have hmul (v : ℕ) : (split v).1 * (split v).2 = v :=
    Nat.mul_div_cancel' (Nat.minFac_dvd v)
  have himg : (V.erase 1).image split ⊆ S ×ˢ V := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    obtain ⟨hne,hmem⟩ := mem_erase.mp hv
    obtain ⟨⟨hv1,hb⟩,hsm⟩ := (hV v).mp hmem
    refine mem_product.mpr ⟨hsm _ (Nat.minFac_prime hne) (Nat.minFac_dvd v), (hV _).mpr ?_⟩
    refine ⟨⟨?_, (Nat.div_le_self _ _).trans hb⟩, fun r hr hd => hsm r hr ?_⟩
    · change 1 ≤ v / v.minFac
      exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos v)
    · exact hd.trans ⟨(split v).1, (hmul v).symm.trans (Nat.mul_comm _ _)⟩
  let w := fun (t : ℕ × ℕ) => 1/(t.1:ℚ) * (1/(t.2:ℚ))
  have hrw (v : ℕ) : w (split v) = 1/(v:ℚ) := by
    dsimp [w]; rw [one_div_mul_one_div, ← Nat.cast_mul, hmul]
  have hmass : (∑ v ∈ V.erase 1, 1/(v:ℚ)) ≤ (∑ z ∈ S, 1/(z:ℚ)) * (∑ v ∈ V, 1/(v:ℚ)) := by
    calc
      _ = ∑ t ∈ (V.erase 1).image split, w t := by
        rw [sum_image (fun a _ b _ hab => by simpa only [hmul] using congrArg (fun t : ℕ × ℕ => t.1 * t.2) hab)]
        simp only [hrw]
      _ ≤ ∑ t ∈ S ×ˢ V, w t := sum_le_sum_of_subset_of_nonneg himg (fun t _ _ => by dsimp [w]; positivity)
      _ = _ := by simp only [sum_product, w, sum_mul, mul_sum]; exact sum_comm
  have hUsub : U ⊆ V.erase 1 := by
    intro v hv
    have hb : v ≤ U.sup id := le_sup (f := id) hv
    have hs := hU v hv
    exact mem_erase.mpr ⟨by omega, (hV v).mpr ⟨⟨by omega, by dsimp [B]; omega⟩, hs.2⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hUsub (fun v _ _ => by positivity)).trans ?_
  have he := sum_erase_add V (fun v => 1/(v:ℚ)) h1
  simp only [Nat.cast_one, div_one] at he
  apply (le_div_iff₀ (by linarith)).mpr
  rw [← he] at hmass
  linarith only [hmass]

/-- Total q18 of all mixed leaves. The grouping by odd part and the per-fiber
estimate are from `nleaf_bound` in the merged Graham reduction by Adam Carter. -/
theorem q7 {N L : Finset ℕ} {k : ℚ}
    (hk : (2:ℚ)^44 < k) (hσ : ∑ z ∈ N, 1/(z:ℚ) ≤ 1/k)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - 2 / (k-1)) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => mem_image_of_mem _ hx)]
  have h3 : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), 3 ≤ u ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    obtain ⟨q, hq, hqu⟩ := mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    refine ⟨by omega, h0, hne1, fun r hr hrd => ?_⟩
    exact hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
  refine (prod_le_prod (g := fun u : ℕ => (u : ℚ) / ((u : ℚ) - 2))
    (fun u _ => prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _⟩ := hL x (mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.fiber_bound (h3 u hu').1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨_, hk, by rw [← hqu]; exact he⟩)
  · let U := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    have hk3 : 3 < k := by norm_num at hk; linarith
    have hk0 : 0 < k := by linarith
    have hki : 1/k < 1 := (div_lt_one hk0).mpr (by linarith)
    let σ := ∑ z ∈ N, 1/(z:ℚ)
    have hss : σ < 1 := hσ.trans_lt hki
    have hs := q6 (S := N) (U := U) (fun v hv => ⟨by have := (h3 v hv).1; omega, (h3 v hv).2.2.2⟩) hss
    have hfrac : σ / (1 - σ) ≤ 1/(k-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hsk := (le_div_iff₀ hk0).mp hσ
      dsimp [σ]; linarith
    have htotal : (∑ v ∈ U, 2/(v:ℚ)) ≤ 2/(k-1) := by
      simp_rw [show ∀ x : ℚ, 2 / x = 2 * (1/x) by intro x; ring, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.trans hfrac) (by norm_num)
    have hden : 0 < 1-2/(k-1) := by
      have := (div_lt_one (show 0 < k-1 by linarith)).mpr (show 2 < k-1 by linarith); linarith
    have hlow := q3 (S := U) (f := fun v => 2/(v:ℚ)) (by
      intro v hv; have hv3 : (3:ℚ) ≤ v := by exact_mod_cast (h3 v hv).1
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩)
    have hrewrite : (∏ v ∈ U, ((v:ℚ)/((v:ℚ)-2))) = 1/(∏ v ∈ U, (1-2/(v:ℚ))) := by
      rw [one_div, ← prod_inv_distrib]
      apply prod_congr rfl
      intro v hv
      have hv3 : (3:ℚ) ≤ v := by exact_mod_cast (h3 v hv).1
      rw [← one_div]; field_simp [show (v:ℚ) ≠ 0 by linarith, show (v:ℚ)-2 ≠ 0 by linarith]
    rw [hrewrite]
    exact one_div_le_one_div_of_le hden (by linarith)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem q8 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + 1/(p:ℚ)^n.factorization p)) = 2 := by
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast h.2.ne'
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^n.factorization p)) = 2*n := by
    exact_mod_cast prod_eq_two_mul h
  have hden : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self h.2.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) / (p:ℚ)^n.factorization p := by
      refine prod_congr rfl ?_
      intro p hp
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp
      ring
    _ = 2 := by rw [prod_div_distrib, hnum, hden]; field_simp

theorem q9 {S : Finset ℕ}
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hk : 2 ^ 44 < S.card) : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(S.card:ℚ) := by
  have h := q2 hSz hprod
  have hσ : 0 ≤ ∑ z ∈ S, 1/(z:ℚ) := sum_nonneg (fun z _ => by positivity)
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < S.card by omega))).mpr
  linarith

theorem q10 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hk : 2^44 < S.card) :
    let P := (n.primeFactors.erase 2) \ S
    2 - 1/(2:ℚ)^40 < ∏ p ∈ P, (1+1/(p:ℚ)) ∧ (∏ p ∈ P, (1+1/(p:ℚ))) < 2 := by
  classical
  let P := (n.primeFactors.erase 2) \ S
  let f := fun p : ℕ => 1/(p:ℚ)^n.factorization p
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpr,h2,hd⟩ := (hS p).mp hp
    exact mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hpr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hd,h.2.ne'⟩⟩
  have hbudget := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h
  rw [filter_ne'] at hbudget
  have hfac := Nat.factorization_def n Nat.prime_two
  have hk2 : S.card ≤ 2^n.factorization 2 := by
    have := card_le_card hsub
    have := (n.factorization 2).lt_two_pow_self
    omega
  have hkq : 0 < (S.card:ℚ) := by exact_mod_cast (show 0 < S.card by omega)
  have h2pf : 2 ∈ n.primeFactors := by
    have := card_le_card hsub
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), h.2.ne'⟩
  have hfs : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hm,hnS⟩ := mem_sdiff.mp hp
    obtain ⟨hp2,hpf⟩ := mem_erase.mp hm
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpos := hpr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
    by_contra he
    exact hnS ((hS p).mpr ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  have hwt : (∏ p ∈ P, (1+f p)) = ∏ p ∈ P, (1+1/(p:ℚ)) :=
    prod_congr rfl (fun p hp => by simp [f,hfs p hp])
  have hid := q8 h
  change (∏ p ∈ n.primeFactors, (1+f p)) = 2 at hid
  rw [← mul_prod_erase _ _ h2pf, ← prod_sdiff hsub] at hid
  change (1+f 2) * ((∏ p ∈ P, (1+f p)) * ∏ z ∈ S, (1+f z)) = 2 at hid
  rw [hwt, mul_comm (∏ p ∈ P, _), ← mul_assoc] at hid
  apply q5 (S := S) (k := S.card) (d := f 2) (f := f) (by exact_mod_cast hk) _ _ _ _ hid
  · dsimp [f]; positivity
  · apply one_div_le_one_div_of_le hkq
    exact_mod_cast hk2
  · intro z hz; dsimp [f]; positivity
  · refine (sum_le_sum (g := fun z : ℕ => 1/(z:ℚ)) (fun z hz => ?_)).trans (q9 hSz hprod hk)
    obtain ⟨hzp, _, hd⟩ := (hS z).mp hz
    have hpow := (hzp.pow_dvd_iff_le_factorization h.2.ne').mp hd
    have hzq : (1:ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
    apply one_div_le_one_div_of_le (by linarith)
    simpa only [pow_one] using pow_le_pow_right₀ hzq (show 1 ≤ n.factorization z by omega)

end SparseCard

/- Weight bounds for the unseen primes in a partially determined simple support. -/

namespace SparseCard

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open scoped BigOperators

def q11 (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

theorem q12 {L : Finset ℕ}
    (hL : ∀ p ∈ L, 2^40 < p ∧ ∃ b : ℕ, p+1 = 2^b) :
    ∏ p ∈ L, q11 p ≤ (2:ℚ)^41 / (2^41-4) := by
  have h := tail_bound L.card L (2^41-1) rfl (by decide) (fun p hp => by
    obtain ⟨hh,b,hb⟩ := hL p hp
    have hb' : 41 ≤ b := by
      by_contra! hsmall
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ 40 by omega)
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb'
    omega) (fun p hp q hq hlt => by
    obtain ⟨_,i,hi⟩ := hL p hp
    obtain ⟨_,j,hj⟩ := hL q hq
    have hij : i < j := by
      by_contra! hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
    rw [pow_succ] at hh
    omega)
  simpa only [q11, show (((2^41-1 : ℕ):ℚ)+1) / (((2^41-1 : ℕ):ℚ)-3) = (2:ℚ)^41/(2^41-4) by norm_num] using h

theorem q13 {L S : Finset ℕ}
    (hk : 2^44 < S.card) (hσ : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(S.card:ℚ))
    (hL : ∀ p ∈ L, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S)
    (hsmall : ∀ p ∈ L, (∃ j : ℕ, p+1=2^j) → 2^40 < p) :
    ∏ p ∈ L, q11 p ≤ 1/(1-(4/((2:ℚ)^41-2) + 2*10^12/(10^12-1)^2)) := by
  let mixed := fun p : ℕ => (p+1)/2^(p+1).factorization 2 ≠ 1
  have hmix := q7 (N := S) (L := L.filter mixed) (by exact_mod_cast hk) hσ (fun p hp => by
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    exact ⟨(hL p hp).1,hm,(hL p hp).2⟩)
  have hm := q12 (L := L.filter (fun p => ¬ mixed p)) (fun p hp => by
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    have hodd : (p+1)/2^(p+1).factorization 2 = 1 := not_not.mp hm
    have he := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    rw [hodd, mul_one] at he
    exact ⟨hsmall p hp ⟨_,he.symm⟩,_,he.symm⟩)
  have hsmallmix : 2/((S.card:ℚ)-1) ≤ 2/(2^44:ℚ) := by
    have hh : (2:ℚ)^44+1 ≤ S.card := by exact_mod_cast hk
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  have hbudget := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1-2/(2^44:ℚ))
    (by linarith : 1-2/(2^44:ℚ) ≤ 1-2/((S.card:ℚ)-1))
  have hmpos : 0 ≤ ∏ p ∈ L.filter (fun p => ¬mixed p), q11 p := by
    apply prod_nonneg
    intro p hp
    have := (hL p (mem_filter.mp hp).1).1
    have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    exact div_nonneg (by positivity) (by linarith)
  rw [← prod_filter_mul_prod_filter_not L mixed]
  refine (mul_le_mul (hmix.trans hbudget) hm hmpos (by norm_num)).trans ?_
  norm_num

/-- A partial search configuration consists of known primes K, possible attachment points T,
and a lower bound Y on each unknown parent at an attachment point. -/
theorem q14 {P S K T : Finset ℕ} {Y : ℕ → ℕ} {C : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : K ⊆ P) (hY : ∀ t ∈ T, 2 ≤ Y t)
    (hchild : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → r ∈ P)
    (huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p=q)
    (hattach : ∀ p ∈ P \ K, ∀ c ∈ K, c ∣ p+1 → c ∈ T ∧ Y c ≤ p)
    (hbound : ∀ F ⊆ P \ K, (∀ p ∈ F, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S) →
      (∏ p ∈ F, q11 p) ≤ C) :
    (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (∏ p ∈ K, (1+1/(p:ℚ))) * (∏ t ∈ T, q11 (Y t)) * C := by
  classical
  let R := P \ K
  obtain ⟨g,hg⟩ := exists_child S
  have hRP {p} (hp : p ∈ R) : p ∈ P := (mem_sdiff.mp hp).1
  have hdouble {p} (hp : p ∈ R) (hgp : g p ∈ P) : 2 * g p ≤ p+1 :=
    two_mul_le (hP _ hgp).1 (hP _ hgp).2 (hP _ (hRP hp)).1 (hP _ (hRP hp)).2 (hg p).1
  have hinj {p q} (hp : p ∈ R) (hq : q ∈ R) (hgp : g p ∈ P) (he : g p = g q) : p=q :=
    huniq _ hgp _ (hRP hp) _ (hRP hq) (hg p).1 (he ▸ (hg q).1)
  let L := R.filter (fun p => g p ∉ R)
  have hpath : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, q11 p :=
    path_bound g q11 R.card R rfl (fun p hp => (hP _ (hRP hp)).1.pos)
      (fun p hp hgp => by have := hdouble hp (hRP hgp); have := (hP _ (hRP hgp)).1.two_le; omega)
      (fun _ hp _ hq hgp he => hinj hp hq (hRP hgp) he)
      (fun _ hp => one_add_le_B (hP _ (hRP hp)).1.two_le)
      (fun _ hp hgp => B_step (hP _ (hRP hgp)).1.two_le (hdouble hp (hRP hgp)))
  let A := L.filter (fun p => g p ∈ K)
  let F := L.filter (fun p => g p ∉ K)
  have hAL {p} (hp : p ∈ A) : p ∈ R ∧ g p ∈ K := by
    obtain ⟨hl,hc⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hl).1,hc⟩
  have hopen {p} (hp : p ∈ A) : g p ∈ T ∧ Y (g p) ≤ p :=
    hattach _ (hAL hp).1 _ (hAL hp).2 (hg p).1
  have hweight {p} (hp : 2 ≤ p) : 1 ≤ q11 p :=
    (show (1:ℚ) ≤ 1+1/(p:ℚ) by linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity]).trans (one_add_le_B hp)
  have ha : (∏ p ∈ A, q11 p) ≤ ∏ t ∈ T, q11 (Y t) := calc
    _ ≤ ∏ p ∈ A, q11 (Y (g p)) := prod_le_prod
      (fun p hp => (hweight (hP _ (hRP (hAL hp).1)).1.two_le).trans' zero_le_one)
      (fun p hp => B_anti (hY _ (hopen hp).1) (hopen hp).2)
    _ = ∏ t ∈ A.image g, q11 (Y t) := by
      rw [prod_image (fun p hp q hq he =>
        hinj (hAL hp).1 (hAL hq).1 (hK (hAL hp).2) he)]
    _ ≤ _ := by
      have ht : A.image g ⊆ T := fun t ht => by
        obtain ⟨p,hp,rfl⟩ := mem_image.mp ht; exact (hopen hp).1
      exact prod_le_prod_of_subset_of_one_le ht (fun t ht' => zero_le_one.trans (hweight (hY _ (ht ht'))))
        (fun t ht' _ => hweight (hY _ ht'))
  have hFR {p} (hp : p ∈ F) : p ∈ R ∧ g p = 1 := by
    obtain ⟨hl,hgK⟩ := mem_filter.mp hp
    obtain ⟨hr,hnr⟩ := mem_filter.mp hl
    refine ⟨hr, by_contra (fun h => ?_)⟩
    obtain ⟨hpr,h2,hs⟩ := (hg p).2.2.1 h
    exact hnr (mem_sdiff.mpr ⟨hchild _ (hRP hr) _ hpr h2 hs (hg p).1,hgK⟩)
  have hf := hbound F (fun p hp => (hFR hp).1) (fun p hp => by
    have hpm := hP _ (hRP (hFR hp).1)
    exact ⟨even_iff_two_dvd.mp ((hpm.1.odd_of_ne_two hpm.2).add_one), (hg p).2.1 (hFR hp).2⟩)
  have hf0 : 0 ≤ ∏ p ∈ F, q11 p := prod_nonneg (fun p hp =>
    zero_le_one.trans (hweight (hP _ (hRP (hFR hp).1)).1.two_le))
  have ht0 : 0 ≤ ∏ t ∈ T, q11 (Y t) := prod_nonneg (fun t ht => zero_le_one.trans (hweight (hY _ ht)))
  have hsplit : (∏ p ∈ A, q11 p) * (∏ p ∈ F, q11 p) = ∏ p ∈ L, q11 p :=
    prod_filter_mul_prod_filter_not L (fun p => g p ∈ K) q11
  rw [← hsplit] at hpath
  have h := hpath.trans (mul_le_mul ha hf hf0 ht0)
  have hK0 : 0 ≤ ∏ p ∈ K, (1+1/(p:ℚ)) := prod_nonneg (fun p hp => by positivity)
  have hfull := mul_le_mul_of_nonneg_right h hK0
  rw [prod_sdiff hK] at hfull
  calc
    _ ≤ ((∏ t ∈ T, q11 (Y t)) * C) *
        (∏ p ∈ K, (1+1/(p:ℚ))) := hfull
    _ = _ := by ring

theorem q15 {P S K T : Finset ℕ} {Y : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : K ⊆ P) (hY : ∀ t ∈ T, 2 ≤ Y t)
    (hchild : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → r ∈ P)
    (huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p=q)
    (hattach : ∀ p ∈ P \ K, ∀ c ∈ K, c ∣ p+1 → c ∈ T ∧ Y c ≤ p)
    (hmer : ∀ p ∈ P \ K, (∃ j : ℕ, p+1=2^j) → 2^40 < p)
    (hk : 2^44 < S.card) (hσ : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(S.card:ℚ)) :
    (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (∏ p ∈ K, (1+1/(p:ℚ))) *
      (∏ t ∈ T, q11 (Y t)) / (1-(4/((2:ℚ)^41-2) + 2*10^12/(10^12-1)^2)) := by
  rw [div_eq_mul_inv]
  apply q14 hP hK hY hchild huniq hattach
  intro F hFK hF
  simpa only [one_div] using q13 hk hσ hF (fun p hp => hmer p (hFK hp))

/-- A q17-dependent bound assuming every unseen leaf exceeds N. -/
theorem q16 {L S : Finset ℕ} {N : ℕ}
    (hN : 4 ≤ N) (hk : 2^44 < S.card) (hσ : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(S.card:ℚ))
    (hL : ∀ p ∈ L, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S)
    (hmin : ∀ p ∈ L, N < p) :
    ∏ p ∈ L, q11 p ≤ (((N:ℚ)+2)/((N:ℚ)-2)) / (1-2/(2^44:ℚ)) := by
  let mixed := fun p : ℕ => (p+1)/2^(p+1).factorization 2 ≠ 1
  have hmix := q7 (N := S) (L := L.filter mixed) (by exact_mod_cast hk) hσ (fun p hp => by
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    exact ⟨(hL p hp).1,hm,(hL p hp).2⟩)
  let M := L.filter (fun p => ¬ mixed p)
  have hpow (p) (hp : p ∈ M) : ∃ j : ℕ, p+1=2^j := by
    have eq : (p+1)/2^(p+1).factorization 2 = 1 := not_not.mp (mem_filter.mp hp).2
    exact ⟨_, by simpa only [eq,mul_one] using (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm⟩
  have hm := tail_bound M.card M (N+1) rfl (by omega) (fun p hp => hmin p (mem_filter.mp hp).1)
    (fun p hp q hq hpq => by
      obtain ⟨i,hi⟩ := hpow p hp
      obtain ⟨j,hj⟩ := hpow q hq
      have hij : i<j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
      rw [pow_succ] at hh; omega)
  have hh : (2:ℚ)^44+1 ≤ S.card := by exact_mod_cast hk
  have hsmallmix : 2/((S.card:ℚ)-1) ≤ 2/(2^44:ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hbudget := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1-2/(2^44:ℚ))
    (by linarith : 1-2/(2^44:ℚ) ≤ 1-2/((S.card:ℚ)-1))
  have hm0 : 0 ≤ ∏ p ∈ M, q11 p := prod_nonneg (fun p hp => by
    have hn := hmin p (mem_filter.mp hp).1
    have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    exact div_nonneg (by positivity) (by linarith))
  rw [← prod_filter_mul_prod_filter_not L mixed]
  have h := mul_le_mul (hmix.trans hbudget) hm hm0 (by norm_num)
  simp only [Nat.cast_add,Nat.cast_one,show ∀ x:ℚ, x+1+1=x+2 by intro;ring,
    show ∀ x:ℚ, x+1-3=x-2 by intro;ring] at h
  exact h.trans_eq (by ring)

end SparseCard

/- Reduce the original `19`-core cardinality step to a condition on finite sets below `2^40`. -/
namespace SparseCard
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3 (factorization_eq_one_of_notMem)

abbrev q17 : ℕ := 2^40
def q18 (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1+1/(p:ℚ))
def q19 (K : Finset ℕ) := K.filter (fun t => ∀ p ∈ K, ¬ t ∣ p+1)

/-- Only the values of `Y` on `q19 K` enter the finite certificate. -/
structure q20 (X : Finset ℕ) : Prop where
  bounded : ∀ p ∈ X, p ≤ q17
  oddPrime : ∀ p ∈ X, p.Prime ∧ p ≠ 2
  seed : 3 ∈ X ∧ 5 ∈ X ∧ 7 ∈ X ∧ 19 ∈ X
  residue : ∀ p ∈ X, p ≠ 3 → p ≠ 5 → p%3=1
  closed : ∀ p ∈ X, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ X ∧ ¬ r*r ∣ p+1
  uniqueParent : ∀ r ∈ X, ∀ p ∈ X, ∀ q ∈ X, r ∣ p+1 → r ∣ q+1 → p=q
  weight_lt : q18 X < 2
  extensions : ∀ K ⊆ X, (∀ p ∈ X, (∃ j : ℕ, p+1=2^j) → p ∈ K) →
    ∀ Y : ℕ → ℕ, (∀ t ∈ q19 K, 2 ≤ Y t ∧ Y t ≤ q17+1) →
    (∀ p ∈ X \ K, ∀ t ∈ q19 K, t ∣ p+1 → Y t ≤ p) →
    2-1/(2:ℚ)^40 < q18 K * (∏ t ∈ q19 K, q11 (Y t)) /
      (1-(4/((2:ℚ)^41-2) + 2*10^12/(10^12-1)^2))

  gap : ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N → N ≤ q17 → (∀ p ∈ X \ K, N < p) →
    2-1/(2:ℚ)^40 < q18 K * (((N:ℚ)+2)/N)^(q19 K).card *
      (((N:ℚ)+2)/((N:ℚ)-2)) * (2^44/(2^44-2))

/-- Every counterexample to the claimed cardinal bound supplies a finite candidate. -/
theorem q21 (q52 : ∀ X, ¬ q20 X) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H1 := by
  classical
  refine ⟨2^44, ?_⟩
  intro n h _ S hS hSz hprod ha _ h3 h5 h7 h19 _ hres
  by_contra! hk
  let P := (n.primeFactors.erase 2) \ S
  let X := P.filter (fun p => p ≤ q17)
  have hP {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p.Prime ∧ p ≠ 2 ∧ p ∉ S := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hp2,hpf⟩ := mem_erase.mp he
    exact ⟨hpf,Nat.prime_of_mem_primeFactors hpf,hp2,hn⟩
  have hXP : X ⊆ P := filter_subset _ _
  have hσ := q9 hSz hprod hk
  have hwind := q10 h hS hSz hprod hk
  change 2-1/(2:ℚ)^40 < q18 P ∧ q18 P < 2 at hwind
  have hlow {p : ℕ} (hp : p ≤ q17+1) : p ∉ S := by
    intro hm; have := (hSz p hm).2; norm_num [q17] at hp hk; omega
  have he : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro p hp hp2 hn
    exact factorization_eq_one_of_notMem h.2 hS (Nat.prime_of_mem_primeFactors hp) hp2
      (Nat.dvd_of_mem_primeFactors hp) hn
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by rw [Nat.factorization_def n Nat.prime_two]; omega)
  have hbal := kernel_balance h h2 he
  have hPS : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) = P := by ext p; simp [P]
  rw [hPS] at hbal
  have hcK : ∀ c : ℕ, c.Prime → c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z^n.factorization z → c ∈ S := by
    intro c hc hd
    obtain ⟨z,hz,hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨he,hzS⟩ := mem_filter.mp hz
    have hzp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase he)
    rwa [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
  obtain ⟨hc,_,hu,_,_,hsquare,_,_⟩ := facts (fun p (hp : p ∈ P) => ⟨(hP hp).2.1,(hP hp).2.2.1⟩) hcK hbal
  have huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p=q := fun t ht =>
    hu t (hP ht).2.1 (hP ht).2.2.1 (hP ht).2.2.2
  have hin {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hb : p ≤ q17) (hd : p ∣ n) : p ∈ X := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨hp2,Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,hlow (by omega)⟩,hb⟩
  apply q52 X
  refine ⟨(fun p hp => (mem_filter.mp hp).2),
    (fun p hp => ⟨(hP (hXP hp)).2.1,(hP (hXP hp)).2.2.1⟩),
    ⟨hin (by decide) (by decide) (by decide) h3,hin (by decide) (by decide) (by decide) h5,
    hin (by decide) (by decide) (by decide) h7,hin (by decide) (by decide) (by decide) h19⟩,
    (fun p hp h3 h5 => hres p (hP (hXP hp)).1 (hP (hXP hp)).2.2.1 h3 h5 (hP (hXP hp)).2.2.2), ?_,
    (fun t ht p hp q hq => huniq t (hXP ht) p (hXP hp) q (hXP hq)), ?_, ?_, ?_⟩
  · intro p hp r hr hr2 hd
    have hpP := hP (hXP hp)
    have h2r := two_mul_le hr hr2 hpP.2.1 hpP.2.2.1 hd
    have hpH : p ≤ q17 := (mem_filter.mp hp).2
    have hrH : r ≤ q17 := by omega
    have hrS := hlow (show r ≤ q17+1 by omega)
    exact ⟨mem_filter.mpr ⟨hc r hr hr2 hrS p (hXP hp) hd,hrH⟩,hsquare r hr hr2 hrS p (hXP hp)⟩
  · refine lt_of_le_of_lt (prod_le_prod_of_subset_of_one_le hXP (fun p _ => by positivity)
      (fun p _ _ => by linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity])) hwind.2
  · intro K hK hm Y hY hfloor
    have hKP := hK.trans hXP
    refine lt_of_lt_of_le hwind.1 (q15 (P := P) (T := q19 K)
      (fun p hp => ⟨(hP hp).2.1,(hP hp).2.2.1⟩) hKP (fun t ht => (hY t ht).1)
      (fun p hp r hr hr2 hrN hd => hc r hr hr2 hrN p hp hd) huniq ?_ ?_ hk hσ)
    · intro p hp t ht hd
      obtain ⟨hpP,hpK⟩ := mem_sdiff.mp hp
      have htT : t ∈ q19 K := mem_filter.mpr ⟨ht,fun q hq hd' =>
        hpK ((huniq t (hKP ht) p hpP q (hKP hq) hd hd').symm ▸ hq)⟩
      refine ⟨htT,?_⟩
      by_cases hb : p ≤ q17
      · exact hfloor p (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP,hb⟩,hpK⟩) t htT hd
      · exact (hY t htT).2.trans (by omega)
    · intro p hp hmer
      obtain ⟨hpP,hpK⟩ := mem_sdiff.mp hp
      by_contra! hb
      exact hpK (hm p (mem_filter.mpr ⟨hpP,hb⟩) hmer)

  · intro K hK N h4 hNH hgap
    have hKP := hK.trans hXP
    have hmiss (p) (hp : p ∈ P \ K) : N < p := by
      obtain ⟨hpP, hpK⟩ := mem_sdiff.mp hp
      by_cases hb : p ≤ q17
      · exact hgap p (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP,hb⟩,hpK⟩)
      · omega
    have hbound := q14 (S := S) (T := q19 K) (Y := fun _ => N+1)
      (C := (((N:ℚ)+2)/((N:ℚ)-2))/(1-2/(2^44:ℚ)))
      (fun p (hp : p ∈ P) => ⟨(hP hp).2.1,(hP hp).2.2.1⟩) hKP (fun _ _ => by omega)
      (fun p hp r hr hr2 hrN hd => hc r hr hr2 hrN p hp hd) huniq
      (fun p hp t ht hd => by
        obtain ⟨hpP,hpK⟩ := mem_sdiff.mp hp
        exact ⟨mem_filter.mpr ⟨ht,fun q hq hd' => hpK ((huniq t (hKP ht) p hpP q (hKP hq) hd hd').symm ▸ hq)⟩,hmiss p hp⟩)
      (fun F hF hleaf => q16 h4 hk hσ hleaf (fun p hp => hmiss p (hF hp)))
    have chain : q11 (N+1) = ((N:ℚ)+2)/N := by simp [q11]; ring
    rw [chain,prod_const] at hbound
    refine hwind.1.trans_le (hbound.trans_eq ?_)
    dsimp [q18]; norm_num; ring

theorem q20.least_shift {X K : Finset ℕ} (c : q20 X) (hK : K ⊆ X) {p : ℕ}
    (hp : p ∈ X \ K) (hmin : ∀ t ∈ X \ K, p ≤ t) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ U ⊆ q19 K, p+1 = 2^j * ∏ t ∈ U, t := by
  classical
  let n := p+1
  have hpx := (mem_sdiff.mp hp).1
  have hpo := c.oddPrime p hpx
  have hn0 : n ≠ 0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hpo.1.odd_of_ne_two hpo.2).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2d,hn0⟩
  let U := n.primeFactors.erase 2
  have ht {t} (hm : t ∈ U) : t ∈ q19 K ∧ n.factorization t = 1 := by
    obtain ⟨ht2,hpf⟩ := mem_erase.mp hm
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd : t ∣ n := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX,hsq⟩ := c.closed p hpx t hpr ht2 hd
    have hh := two_mul_le hpr ht2 hpo.1 hpo.2 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (mem_sdiff.mpr ⟨htX,hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨mem_filter.mpr ⟨htK,fun q hq hdq =>
      (mem_sdiff.mp hp).2 ((c.uniqueParent t htX p hpx q (hK hq) hd hdq).symm ▸ hq)⟩,?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn0 hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  refine ⟨n.factorization 2, Nat.prime_two.factorization_pos_of_dvd hn0 h2d, U, fun t h => (ht h).1, ?_⟩
  have hself := prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ h2mem] at hself
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    prod_congr rfl (fun t hm => by rw [(ht hm).2,pow_one])
  exact hself.symm.trans (congrArg (fun a => 2^n.factorization 2 * a) hprod)

end SparseCard

/-
# Kernel-evaluable least-unseen search (core Lean only)

The search uses integer arithmetic and a base-two Fermat filter.

A node is `(num, den, q19, H)`: the known set `K = X ∩ [1, H]` has q18 `num/den`, and
`q19` lists its primes whose parent is unseen. The least unseen prime `p > H` has
`p + 1 = 2^j * ∏ g` for a subset `g` of `q19`. Candidates are discarded only by
`p % 3 ≠ 1` or by a failed Fermat test to base 2 (sound for every odd prime). The envelope
for 'every unseen prime exceeds `N`' is

  `L * ((N+2)/N)^|q19| * ((N+2)/(N-2)) * 2^44/(2^44-2)`.

`closed` checks every successor; it has no ordering, cutoff or sorting.
-/

namespace LeastSimple

/-- `low = FN / FD = 2 - 2^-40`. -/
def FN : Nat := 2 ^ 41 - 1
def FD : Nat := 2 ^ 40

/-- `b^e % m` by square-and-multiply, structural on fuel. -/
def q22 : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | f+1, b, e, m, acc =>
    cond (Nat.beq e 0) acc
      (q22 f (b * b % m) (e / 2) m (cond (Nat.beq (e % 2) 1) (acc * b % m) acc))

def q23 (b e m : Nat) : Nat := q22 (e + 1) (b % m) e m (1 % m)

/-- q20 filter: `p % 3 = 1` and Fermat to base 2. -/
def q24 (p : Nat) : Bool := Nat.beq (p % 3) 1 && Nat.beq (q23 2 (p - 1) p) 1

/-- `upper(N) < low`, cross-multiplied; requires `2 < N`. -/
def q25 (num den T N : Nat) : Bool :=
  Nat.blt 2 N &&
    Nat.blt (num * (N + 2) ^ T * (N + 2) * 2 ^ 44 * FD) (FN * den * N ^ T * (N - 2) * (2 ^ 44 - 2))

/-- Candidates `p = w - 1`, `w = 2^i * v`, `D + 1 < w ≤ N + 1`, that pass `q24`. -/
def q26 (D N : Nat) (g : List Nat) : Nat → Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, _, acc => acc
  | f+1, w, acc =>
    cond (Nat.blt (N + 1) w) acc <|
    cond (Nat.ble w (D + 1)) (q26 D N g f (2 * w) acc) <|
    q26 D N g f (2 * w) (cond (q24 (w - 1)) ((w - 1, g) :: acc) acc)

/-- All q27 `g` of `ts` extending the product `v` (an element is skipped once
`2 * v * t > N + 1`, since it cannot yield a candidate). -/
def q27 (D N : Nat) : List Nat → Nat → List Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | [], _, _, acc => acc
  | t :: rest, v, g, acc =>
    q27 D N rest v g <|
      cond (Nat.blt (N + 1) (2 * (v * t))) acc
        (q27 D N rest (v * t) (t :: g) (q26 D N (t :: g) (N + 2) (2 * (v * t)) acc))

def q28 (q19 : List Nat) (D N : Nat) : List (Nat × List Nat) :=
  q27 D N q19 1 [] (q26 D N [] (N + 2) 2 [])

/-- `(q19 \ g) ++ [p]` (order is irrelevant). -/
def q29 (q19 g : List Nat) (p : Nat) : List Nat :=
  p :: q19.filter (fun t => !g.contains t)

/-- First of `N, 2N, 4N, …` (at most 64 doublings) with `q25`, and `N ≤ 2^40 - 8`. -/
def q30 (num den T : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f+1, N =>
    cond (q25 num den T N) (cond (Nat.ble N (2 ^ 40 - 8)) (some N) none)
      (q30 num den T f (2 * N))

def all (rec : Nat → Nat → List Nat → Nat → Bool) (num den : Nat) (q19 : List Nat) :
    List (Nat × List Nat) → Bool
  | [] => true
  | (p, g) :: rest => rec (num * (p + 1)) (den * p) (q29 q19 g p) p && all rec num den q19 rest

def closed : Nat → Nat → Nat → List Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | f+1, num, den, q19, H =>
    cond (Nat.ble (2 * den) num) true <|
    cond (Nat.ble (FN * den) (num * FD)) false <|
    let D := Nat.max H (num / (2 * den - num))
    match q30 num den q19.length 64 D with
    | none => false
    | some N => all (closed f) num den q19 (q28 q19 D N)

/-- The q31: `K = {3, 5, 7}`, q19 `5, 7`, every prime up to `7` known. -/
def q31 : Bool := closed 64 (4 * 6 * 8) (3 * 5 * 7) [5, 7] 7

end LeastSimple

/-
# Soundness of the least-unseen kernel certificate

`LeastSimple.q31 = true` is checked by `decide +kernel`. Together with
`q20.gap` (envelope when no unseen prime is `≤ N`) and `q20.least_shift`
(the least unseen prime is `2^j * ∏ U - 1` with `U ⊆ q19 K`), it refutes every candidate.
-/

namespace LeastSimple

/- ## Modular exponentiation and the Fermat filter -/

theorem q32 {m : ℕ} (hm : 0 < m) :
    ∀ f b e acc, e < f → acc < m → q22 f b e m acc = acc * b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e acc he _; omega
  | succ f ih =>
    intro b e acc he hacc
    rw [q22]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp [Nat.mod_eq_of_lt hacc]
    · have hb : Nat.beq e 0 = false := by
        cases h : Nat.beq e 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      rw [hb, cond_false]
      have hacc' : cond (Nat.beq (e % 2) 1) (acc * b % m) acc < m := by
        cases Nat.beq (e % 2) 1 <;> simp [Nat.mod_lt _ hm, hacc]
      rw [ih _ _ _ (by omega) hacc']
      have hsplit : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have h1 : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
        Nat.ModEq.pow _ (Nat.mod_modEq _ _)
      have h2 : cond (Nat.beq (e % 2) 1) (acc * b % m) acc ≡ acc * b ^ (e % 2) [MOD m] := by
        rcases Nat.mod_two_eq_zero_or_one e with h | h
        · rw [h]
          simp only [show Nat.beq 0 1 = false from rfl, cond_false, pow_zero, mul_one]
          exact Nat.ModEq.refl _
        · rw [h]
          simp only [show Nat.beq 1 1 = true from rfl, cond_true, pow_one]
          exact Nat.mod_modEq _ _
      have key := Nat.ModEq.mul h2 h1
      rw [mul_assoc, ← hsplit] at key
      exact key

theorem q33 {b e m : ℕ} (hm : 1 < m) : q23 b e m = b ^ e % m := by
  rw [q23, q32 (by omega) _ _ _ _ (by omega) (Nat.mod_lt _ (by omega)),
    Nat.mod_eq_of_lt hm, one_mul, ← Nat.pow_mod]

theorem q34 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 3 = 1) : q24 p = true := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
  have hf : 2 ^ (p - 1) % p = 1 % p := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at this
  unfold q24
  rw [h3, q33 hp.one_lt, hf, Nat.mod_eq_of_lt hp.one_lt]
  rfl

/- ## Boolean comparisons -/

theorem q35 {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem q36 {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem q37 {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (q35.mp hc) h
theorem q38 {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (q36.mp hc) h

/- ## Completeness of the candidate enumeration -/

theorem q39 {D N : ℕ} {g : List ℕ} {x : ℕ × List ℕ} :
    ∀ f w acc, x ∈ acc → x ∈ q26 D N g f w acc := by
  intro f
  induction f with
  | zero => intro w acc h; simpa [q26] using h
  | succ f ih =>
    intro w acc h
    rw [q26]
    cases Nat.blt (N + 1) w <;> cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false]
    · exact ih _ _ (by cases q24 (w - 1) <;> simp [h])
    · exact ih _ _ h
    · exact h
    · exact h

theorem q40 {D N : ℕ} {g : List ℕ} :
    ∀ f w acc, 1 ≤ w → N + 1 < f + w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      q24 (2 ^ i * w - 1) = true → (2 ^ i * w - 1, g) ∈ q26 D N g f w acc := by
  intro f
  induction f with
  | zero =>
    intro w acc hw hf i _ hle _
    have : w ≤ 2 ^ i * w := Nat.le_mul_of_pos_left w (by positivity)
    omega
  | succ f ih =>
    intro w acc hw hf i hlo hhi hk
    have hwle : w ≤ N + 1 := (Nat.le_mul_of_pos_left w (by positivity)).trans hhi
    rw [q26]
    have hb1 : Nat.blt (N + 1) w = false := q38 (by omega)
    rw [hb1, cond_false]
    rcases i with _ | i
    · simp only [pow_zero, one_mul] at hlo hhi hk ⊢
      have hb2 : Nat.ble w (D + 1) = false := q37 (by omega)
      rw [hb2, cond_false]
      exact q39 _ _ _ (by simp [hk])
    · have e : 2 ^ (i + 1) * w = 2 ^ i * (2 * w) := by ring
      rw [e] at hlo hhi hk ⊢
      cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false] <;>
        exact ih _ _ (by omega) (by omega) i hlo hhi hk

theorem q41 {D N : ℕ} {x : ℕ × List ℕ} :
    ∀ (ts : List ℕ) v g acc, x ∈ acc → x ∈ q27 D N ts v g acc := by
  intro ts
  induction ts with
  | nil => intro v g acc h; simpa [q27] using h
  | cons t rest ih =>
    intro v g acc h
    rw [q27]
    apply ih
    cases Nat.blt (N + 1) (2 * (v * t))
    · exact ih _ _ _ (q39 _ _ _ h)
    · exact h

theorem q42 {D N : ℕ} :
    ∀ (ts : List ℕ) v g acc, (∀ t ∈ ts, 1 ≤ t) → 1 ≤ v →
      ∀ s : List ℕ, s.Sublist ts → s ≠ [] → ∀ i, D + 1 < 2 ^ i * (2 * (v * s.prod)) →
      2 ^ i * (2 * (v * s.prod)) ≤ N + 1 → q24 (2 ^ i * (2 * (v * s.prod)) - 1) = true →
      (2 ^ i * (2 * (v * s.prod)) - 1, s.reverse ++ g) ∈ q27 D N ts v g acc := by
  intro ts
  induction ts with
  | nil => intro v g acc _ _ s hs hne; exact absurd (List.sublist_nil.mp hs) hne
  | cons t rest ih =>
    intro v g acc hpos hv s hs hne i hlo hhi hk
    have hpos' : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ht : 1 ≤ t := hpos t (List.mem_cons_self ..)
    rw [q27]
    cases hs with
    | cons _ hs' =>
      -- `s` avoids `t`
      exact ih _ _ _ hpos' hv s hs' hne i hlo hhi hk
    | cons_cons _ hs' =>
      -- `s = t :: s'`
      rename_i s'
      apply q41
      have hprod : 1 ≤ s'.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by
        intro h0; have := hpos' 0 (hs'.subset h0); omega))
      have hbig : 2 * (v * t) ≤ N + 1 := by
        have : 2 * (v * t) ≤ 2 ^ i * (2 * (v * (t :: s').prod)) := by
          rw [List.prod_cons]
          calc 2 * (v * t) ≤ 2 * (v * (t * s'.prod)) := by
                apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left
                exact Nat.le_mul_of_pos_right t hprod
            _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have hb : Nat.blt (N + 1) (2 * (v * t)) = false := q38 (by omega)
      rw [hb, cond_false]
      have hrev : (t :: s').reverse ++ g = s'.reverse ++ (t :: g) := by simp
      have hp : v * (t :: s').prod = v * t * s'.prod := by rw [List.prod_cons]; ring
      have hvt : 1 ≤ v * t := Nat.mul_pos (by omega) (by omega)
      rw [hrev, hp]
      rw [hp] at hlo hhi hk
      rcases s' with _ | ⟨a, s''⟩
      · simp only [List.prod_nil, mul_one, List.reverse_nil, List.nil_append] at hlo hhi hk ⊢
        exact q41 _ _ _ _ (q40 _ _ _ (by omega) (by omega) i hlo hhi hk)
      · exact ih (v * t) (t :: g) _ hpos' hvt (a :: s'') hs' (by simp) i hlo hhi hk

theorem q43 {ts : List ℕ} (hnd : ts.Nodup) (hpos : ∀ t ∈ ts, 1 ≤ t) {D N p j : ℕ}
    {U : Finset ℕ} (hU : U ⊆ ts.toFinset) (hj : 1 ≤ j) (hp : p + 1 = 2 ^ j * ∏ t ∈ U, t)
    (hlo : D < p) (hhi : p ≤ N) (hk : q24 p = true) :
    ∃ g : List ℕ, (p, g) ∈ q28 ts D N ∧ ∀ t, t ∈ g ↔ t ∈ U := by
  classical
  let s := ts.filter (· ∈ U)
  have hs : s.Sublist ts := List.filter_sublist
  have hsU : ∀ t, t ∈ s ↔ t ∈ U := by
    intro t
    simp only [s, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hU h), h⟩⟩
  have hsnd : s.Nodup := hnd.filter _
  have hUs : U = s.toFinset := by ext t; simp [hsU]
  have hprod : ∏ t ∈ U, t = s.prod := by rw [hUs, List.prod_toFinset _ hsnd]; simp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hw : p + 1 = 2 ^ i * (2 * (1 * s.prod)) := by rw [hp, hprod]; ring
  have hk' : q24 (2 ^ i * (2 * (1 * s.prod)) - 1) = true := by rw [← hw]; simpa using hk
  by_cases hne : s = []
  · refine ⟨[], ?_, ?_⟩
    · apply q41
      rw [hne, List.prod_nil, mul_one, mul_one] at hw hk'
      have := q40 (D := D) (N := N) (g := []) (N + 2) 2 [] (by norm_num) (by omega) i
        (by omega) (by omega) hk'
      rwa [← hw, Nat.add_sub_cancel] at this
    · intro t; rw [← hsU, hne]
  · refine ⟨s.reverse ++ [], ?_, ?_⟩
    · have := q42 (D := D) (N := N) ts 1 [] (q26 D N [] (N + 2) 2 []) hpos le_rfl s hs hne
        i (by rw [← hw]; omega) (by rw [← hw]; omega) hk'
      rw [← hw, Nat.add_sub_cancel] at this
      exact this
    · intro t; simp [hsU]

theorem q44 {rec : ℕ → ℕ → List ℕ → ℕ → Bool} {num den : ℕ} {ts : List ℕ} :
    ∀ L : List (ℕ × List ℕ), all rec num den ts L = true → ∀ p g, (p, g) ∈ L →
      rec (num * (p + 1)) (den * p) (q29 ts g p) p = true := by
  intro L
  induction L with
  | nil => intro _ p g h; simp at h
  | cons x rest ih =>
    intro h p g hm
    obtain ⟨q, g'⟩ := x
    simp only [all, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact ih h.2 p g hm

theorem q45 {num den T : ℕ} : ∀ f N0 N, q30 num den T f N0 = some N →
    q25 num den T N = true ∧ N ≤ 2 ^ 40 - 8 ∧ N0 ≤ N := by
  intro f
  induction f with
  | zero => intro N0 N h; simp [q30] at h
  | succ f ih =>
    intro N0 N h
    rw [q30] at h
    cases hu : q25 num den T N0 <;> rw [hu] at h <;> simp only [cond_true, cond_false] at h
    · obtain ⟨a, b, c⟩ := ih _ _ h; exact ⟨a, b, by omega⟩
    · cases hb : Nat.ble N0 (2 ^ 40 - 8) <;> rw [hb] at h <;> simp only [cond_true, cond_false] at h
      · simp at h
      · cases h; exact ⟨hu, q35.mp hb, le_rfl⟩

theorem q46 {num den T N : ℕ} (hden : 0 < den) (h : q25 num den T N = true) :
    2 < N ∧ (num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) *
      (2 ^ 44 / (2 ^ 44 - 2)) < 2 - 1 / (2 : ℚ) ^ 40 := by
  simp only [q25, Bool.and_eq_true] at h
  obtain ⟨h2, h⟩ := h
  have hN := q36.mp h2
  have h' := q36.mp h
  refine ⟨hN, ?_⟩
  simp only [FN, FD] at h'
  have hc : ((num * (N + 2) ^ T * (N + 2) * 2 ^ 44 * 2 ^ 40 : ℕ) : ℚ) <
      (((2 ^ 41 - 1) * den * N ^ T * (N - 2) * (2 ^ 44 - 2) : ℕ) : ℚ) := by exact_mod_cast h'
  have hN2 : ((N - 2 : ℕ) : ℚ) = (N : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  push_cast [hN2] at hc
  have hNq : (2 : ℚ) < N := by exact_mod_cast hN
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  have hY : (0 : ℚ) < den * (N : ℚ) ^ T * ((N : ℚ) - 2) * (2 ^ 44 - 2) := by
    have : (0 : ℚ) < (N : ℚ) - 2 := by linarith
    positivity
  have e : (num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) *
      (2 ^ 44 / (2 ^ 44 - 2)) =
      (num * ((N : ℚ) + 2) ^ T * ((N : ℚ) + 2) * 2 ^ 44) /
        (den * (N : ℚ) ^ T * ((N : ℚ) - 2) * (2 ^ 44 - 2)) := by
    have : (N : ℚ) - 2 ≠ 0 := by linarith
    have : (N : ℚ) ≠ 0 := by linarith
    rw [div_pow]
    field_simp
  rw [e, div_lt_iff₀ hY]
  nlinarith [hc]

end LeastSimple

namespace SparseCard
open LeastSimple

theorem q47 {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    q18 (insert p K) = (1 + 1 / (p : ℚ)) * q18 K := by
  unfold q18; rw [prod_insert hp]

theorem q48 {K X : Finset ℕ} (h : K ⊆ X) : q18 K ≤ q18 X := by
  unfold q18
  apply prod_le_prod_of_subset_of_one_le h
  · intro i _; positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
    linarith

theorem q49 {X K U : Finset ℕ} (c : q20 X) {H p j : ℕ}
    (hK : K = X.filter (· ≤ H)) (hpX : p ∈ X) (hHp : H < p) (hU : U ⊆ q19 K)
    (hshift : p + 1 = 2 ^ j * ∏ t ∈ U, t) :
    q19 (insert p K) = insert p ((q19 K).filter (· ∉ U)) := by
  have hKX : ∀ x ∈ K, x ∈ X ∧ x ≤ H := fun x hx => by rw [hK] at hx; exact mem_filter.mp hx
  ext t
  simp only [q19, mem_filter, mem_insert]
  constructor
  · rintro ⟨ht, hno⟩
    rcases ht with ht | htK
    · exact Or.inl ht
    · right
      refine ⟨⟨htK, fun q hq => hno q (Or.inr hq)⟩, fun htU => hno p (Or.inl rfl) ?_⟩
      rw [hshift]; exact Dvd.dvd.mul_left (dvd_prod_of_mem _ htU) _
  · rintro (ht | ⟨⟨htK, hno⟩, htU⟩)
    · subst ht
      refine ⟨Or.inl rfl, ?_⟩
      have hto := c.oddPrime t hpX
      rintro q (hq | hq) hdvd
      · subst hq
        have := (Nat.dvd_add_right (dvd_refl q)).mp hdvd
        exact hto.1.one_lt.ne' (Nat.dvd_one.mp this)
      · obtain ⟨hqX, hqH⟩ := hKX q hq
        have hqo := c.oddPrime q hqX
        obtain ⟨a, ha⟩ := hqo.1.odd_of_ne_two hqo.2
        obtain ⟨b, hb⟩ := hto.1.odd_of_ne_two hto.2
        obtain ⟨k, hk⟩ := hdvd
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
    · refine ⟨Or.inr htK, ?_⟩
      obtain ⟨htX, _⟩ := hKX t htK
      have hto := c.oddPrime t htX
      rintro q (hq | hq) hdvd
      · subst hq
        rw [hshift] at hdvd
        rcases (Nat.Prime.dvd_mul hto.1).mp hdvd with h2 | hU'
        · exact hto.2 ((Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_two).mp (hto.1.dvd_of_dvd_pow h2))
        · obtain ⟨u, hu, htu⟩ := (Prime.dvd_finsetProd_iff hto.1.prime _).mp hU'
          have huK := (mem_filter.mp (hU hu)).1
          have hup := (c.oddPrime u (hKX u huK).1).1
          have := (Nat.prime_dvd_prime_iff_eq hto.1 hup).mp htu
          exact htU (this ▸ hu)
      · exact hno q hq hdvd

theorem q50 {X : Finset ℕ} (c : q20 X) : ∀ f num den (ts : List ℕ) H,
    closed f num den ts H = true → 7 ≤ H → 0 < den →
    (num : ℚ) / den = q18 (X.filter (· ≤ H)) → ts.Nodup →
    (∀ t, t ∈ ts ↔ t ∈ q19 (X.filter (· ≤ H))) → False := by
  intro f
  induction f with
  | zero => intro num den ts H h; simp [closed] at h
  | succ f ih =>
    intro num den ts H hcl hH hden hw hnd hts
    classical
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    rw [closed] at hcl
    by_cases h1 : 2 * den ≤ num
    · have : (2 : ℚ) ≤ q18 K := by
        rw [← hw, le_div_iff₀ hdq]; exact_mod_cast (by omega : 2 * den ≤ num)
      linarith [c.weight_lt, q48 hKX]
    rw [q37 h1, cond_false] at hcl
    by_cases h2 : FN * den ≤ num * FD
    · rw [q35.mpr h2, cond_true] at hcl; exact absurd hcl (by simp)
    rw [q37 h2, cond_false] at hcl
    dsimp only at hcl
    generalize hD : Nat.max H (num / (2 * den - num)) = D at hcl
    cases hN : q30 num den ts.length 64 D with
    | none => rw [hN] at hcl; simp at hcl
    | some N =>
      rw [hN] at hcl
      obtain ⟨hup, hNle, hDN⟩ := q45 _ _ _ hN
      obtain ⟨_, hupq⟩ := q46 hden hup
      have hcard : (q19 K).card = ts.length := by
        rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext t; simp [hts]
      have hHD : H ≤ D := by rw [← hD]; exact Nat.le_max_left _ _
      by_cases hex : ∃ p ∈ X \ K, p ≤ N
      · have hne : (X \ K).Nonempty := let ⟨p, hp, _⟩ := hex; ⟨p, hp⟩
        set p := (X \ K).min' hne with hpdef
        have hpmem := min'_mem _ hne
        have hpmin : ∀ t ∈ X \ K, p ≤ t := fun t ht => min'_le _ _ ht
        have hpN : p ≤ N := let ⟨q, hq, hqN⟩ := hex; (hpmin q hq).trans hqN
        have hpX := (mem_sdiff.mp hpmem).1
        have hpK := (mem_sdiff.mp hpmem).2
        have hHp : H < p := by
          by_contra h; exact hpK (mem_filter.mpr ⟨hpX, by omega⟩)
        have hpD : D < p := by
          rw [← hD]
          refine Nat.max_lt.mpr ⟨hHp, ?_⟩
          by_contra hle
          push Not at hle
          have hmul : p * (2 * den - num) ≤ num := (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hins := q48 (insert_subset hpX hKX)
          rw [q47 hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hmq : (p : ℚ) * (2 * den - num) ≤ num := by
            have := hmul
            rw [show p * (2 * den - num) = p * (2 * den) - p * num by
              rw [Nat.mul_sub]] at this
            have hle2 : p * num ≤ p * (2 * den) := Nat.mul_le_mul_left _ (by omega)
            have : ((p * (2 * den) - p * num : ℕ) : ℚ) ≤ num := by exact_mod_cast this
            rw [Nat.cast_sub hle2] at this
            push_cast at this
            linarith
          have : (2 : ℚ) ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by
              field_simp]
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          linarith [c.weight_lt]
        obtain ⟨j, hj, U, hU, hshift⟩ := c.least_shift hKX hpmem hpmin
        have hp3 : p % 3 = 1 := c.residue p hpX (by omega) (by omega)
        have hkeep := q34 (c.oddPrime p hpX).1 (c.oddPrime p hpX).2 hp3
        have hUts : U ⊆ ts.toFinset := fun u hu => List.mem_toFinset.mpr ((hts u).mpr (hU hu))
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have := (mem_filter.mp ((hts t).mp ht)).1
          exact (c.oddPrime t (hKX this)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ := q43 hnd hpos hUts hj hshift hpD hpN hkeep
        have hchild := q44 _ hcl p g hg
        have hK' : X.filter (· ≤ p) = insert p K := by
          ext x
          simp only [mem_filter, mem_insert, hKdef]
          constructor
          · rintro ⟨hxX, hxp⟩
            by_cases hxH : x ≤ H
            · exact Or.inr ⟨hxX, hxH⟩
            · left
              have := hpmin x (mem_sdiff.mpr ⟨hxX, fun h => hxH (mem_filter.mp h).2⟩)
              omega
          · rintro (rfl | ⟨hxX, hxH⟩)
            · exact ⟨hpX, le_rfl⟩
            · exact ⟨hxX, by omega⟩
        refine ih _ _ _ _ hchild (by omega) (Nat.mul_pos hden (by omega)) ?_ ?_ ?_
        · rw [hK', q47 hpK, ← hw, ← hpdef]
          have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
          push_cast
          field_simp
        · simp only [q29]
          refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
          intro hm
          have := (mem_filter.mp ((hts p).mp (List.mem_of_mem_filter hm))).1
          exact hpK this
        · intro t
          rw [hK', q49 c hKdef hpX hHp hU hshift]
          simp [q29, hts, hgU]
          exact Iff.rfl
      · push Not at hex
        have hgap := c.gap K hKX N (by omega) (by simp only [q17]; omega) (fun p hp => hex p hp)
        rw [hcard, ← hw] at hgap
        linarith

theorem q51 : LeastSimple.q31 = true := by decide +kernel

theorem q52 (X : Finset ℕ) : ¬ q20 X := by
  intro c
  have hK : X.filter (· ≤ 7) = {3, 5, 7} := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, hx7⟩
      obtain ⟨hp, h2⟩ := c.oddPrime x hx
      interval_cases x <;> simp_all <;> norm_num at hp
    · rintro (rfl | rfl | rfl)
      · exact ⟨c.seed.1, by norm_num⟩
      · exact ⟨c.seed.2.1, by norm_num⟩
      · exact ⟨c.seed.2.2.1, by norm_num⟩
  have htops : q19 ({3, 5, 7} : Finset ℕ) = {5, 7} := by decide
  refine q50 c 64 (4 * 6 * 8) (3 * 5 * 7) [5, 7] 7 q51 le_rfl (by norm_num) ?_
    (by decide) ?_
  · rw [hK]; simp [q18]; norm_num
  · intro t; rw [hK, htops]; simp

end SparseCard

theorem parent_main : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H1 :=
  SparseCard.q21 SparseCard.q52

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R1.H2 := by
  obtain ⟨K, hK⟩ := parent_main
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R1.H2
  refine ⟨K, fun n hn => ?_⟩
  intros
  apply hK n hn <;> assumption
