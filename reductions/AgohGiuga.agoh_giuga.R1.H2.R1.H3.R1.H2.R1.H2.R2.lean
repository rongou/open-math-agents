import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Reciprocal index modulo sixty-four in the all-three-mod-four branch

Credit: @pRizz

The product of the negative inverses has a quadratic truncation modulo 64.
Its linear term cancels against the cofactor sum. If every prime is 7 mod 8,
even the quadratic correction vanishes.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2

open Finset
open scoped BigOperators

private theorem pairs_insert {α : Type*} [DecidableEq α] (u : α → ZMod 64)
    {S : Finset α} {a : α} (ha : a ∉ S) :
    (∑ T ∈ (insert a S).powersetCard 2, ∏ i ∈ T, u i) =
      (∑ T ∈ S.powersetCard 2, ∏ i ∈ T, u i) + u a * (∑ i ∈ S, u i) := by
  have hDis : Disjoint (S.powersetCard 2) ((S.powersetCard 1).image (insert a)) := by
    apply disjoint_left.mpr
    intro T ht hm
    obtain ⟨U,_,rfl⟩ := mem_image.mp hm
    exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (insert a) (↑(S.powersetCard 1) : Set (Finset α)) := by
    intro X hx Y hy he
    have hx' : a ∉ X := fun h => ha ((mem_powersetCard.mp hx).1 h)
    have hy' : a ∉ Y := fun h => ha ((mem_powersetCard.mp hy).1 h)
    have h := congrArg (fun T : Finset α => T.erase a) he
    simpa only [erase_insert hx', erase_insert hy'] using h
  rw [powersetCard_succ_insert ha 1, sum_union hDis, sum_image hinj, mul_sum]
  congr 1
  rw [powersetCard_one, sum_map]
  apply sum_congr rfl
  intro i hi
  have hne : a ≠ i := fun h => ha (h ▸ hi)
  simp [hne]

/-- Only constant, linear and pair terms survive in this product modulo 64. -/
theorem truncated_product {α : Type*} (u : α → ZMod 64) (S : Finset α) :
    (∏ p ∈ S, (1+4*u p)) =
      1 + 4*(∑ p ∈ S, u p) + 16*(∑ T ∈ S.powersetCard 2, ∏ p ∈ T, u p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hempty : (∅ : Finset α).powersetCard 2 = ∅ :=
      powersetCard_eq_empty.mpr (by simp)
    simp [hempty]
  | insert a S ha ih =>
    rw [prod_insert ha, ih, sum_insert ha, pairs_insert u ha]
    ring_nf
    simp [show (64 : ZMod 64) = 0 by decide]

/-- Each prime p contributes u=(p+1)/4 to the pair correction. -/
theorem index_congruence (n k : ℕ) (hSF : Squarefree n)
    (hOdd : Odd n.primeFactors.card) (hThree : ∀ p ∈ n.primeFactors, p % 4 = 3)
    (hIndex : ∑ p ∈ n.primeFactors, n/p = n*k+1) :
    (k : ZMod 64) + (n.primeFactors.card : ZMod 64) =
      1 + 16*(∑ T ∈ n.primeFactors.powersetCard 2,
        ∏ p ∈ T, (((p+1)/4 : ℕ) : ZMod 64)) := by
  classical
  let S := n.primeFactors
  let u (p : ℕ) : ZMod 64 := (((p+1)/4 : ℕ) : ZMod 64)
  let w (p : ℕ) : ZMod 64 := u p + 4*(u p)^2
  let g (p : ℕ) : ZMod 64 := 1 + 4*w p
  let G := ∏ p ∈ S, g p
  have hInv (p : ℕ) (hp : p ∈ S) : (-(p : ZMod 64))*g p = 1 := by
    have hmod := hThree p hp
    have hd : 4 ∣ p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hh := congrArg (Nat.cast : ℕ → ZMod 64) (Nat.div_mul_cancel hd)
    push_cast at hh
    change u p * 4 = (p : ZMod 64)+1 at hh
    have hNeg : -(p : ZMod 64) = 1-4*u p := by linear_combination hh
    rw [hNeg]
    dsimp [g,w]
    ring_nf
    simp [show (64 : ZMod 64) = 0 by decide]
  have hnProduct : (∏ p ∈ S, (p : ZMod 64)) = (n : ZMod 64) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hSF]
  have hnNeg : (∏ p ∈ S, -(p : ZMod 64)) = -(n : ZMod 64) := by
    calc
      _ = ∏ p ∈ S, ((-1 : ZMod 64)*(p : ZMod 64)) := by simp
      _ = _ := by rw [prod_mul_distrib,prod_const,hOdd.neg_one_pow,hnProduct,neg_one_mul]
  have hNG : (n : ZMod 64)*G = -1 := by
    have h : (∏ p ∈ S, (-(p : ZMod 64))*g p) = 1 := by
      rw [prod_congr rfl hInv]
      simp
    rw [prod_mul_distrib, hnNeg, neg_mul] at h
    linear_combination -h
  have hEach (p : ℕ) (hp : p ∈ S) :
      (n : ZMod 64)*g p = -((n/p : ℕ) : ZMod 64) := by
    have hmul : (p : ZMod 64)*((n/p : ℕ) : ZMod 64) = (n : ZMod 64) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod 64)
        (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp))
    linear_combination -(g p) * hmul - ((n/p : ℕ) : ZMod 64) * hInv p hp
  have hSum : (n : ZMod 64)*(∑ p ∈ S, g p) = -((n : ZMod 64)*k+1) := by
    have hh := congrArg (Nat.cast : ℕ → ZMod 64) hIndex
    push_cast at hh
    rw [mul_sum, sum_congr rfl hEach, sum_neg_distrib, hh]
  have hMul : (n : ZMod 64)*(G-(∑ p ∈ S, g p)-(k : ZMod 64)) = 0 := by
    linear_combination hNG - hSum
  have hK : G-(∑ p ∈ S, g p) = (k : ZMod 64) := by
    have h := congrArg (fun x : ZMod 64 => G*x) hMul
    change G*((n : ZMod 64)*(G-(∑ p ∈ S, g p)-(k : ZMod 64))) = G*0 at h
    rw [← mul_assoc, mul_comm G (n : ZMod 64), hNG, neg_one_mul, mul_zero, neg_eq_zero] at h
    exact sub_eq_zero.mp h
  have hExpand : G = 1+4*(∑ p ∈ S, w p)+16*(∑ T ∈ S.powersetCard 2, ∏ p ∈ T, w p) :=
    truncated_product w S
  have hLinear : (∑ p ∈ S, g p) = (S.card : ZMod 64)+4*(∑ p ∈ S, w p) := by
    simp only [g, sum_add_distrib, sum_const, nsmul_one, mul_sum]
  have hPairs : 16*(∑ T ∈ S.powersetCard 2, ∏ p ∈ T, w p) =
      16*(∑ T ∈ S.powersetCard 2, ∏ p ∈ T, u p) := by
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro T ht
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    simp only [prod_insert, mem_singleton, hab, not_false_eq_true, prod_singleton, w]
    ring_nf
    simp [show (64 : ZMod 64) = 0 by decide, show (256 : ZMod 64) = 0 by decide]
  rw [hPairs] at hExpand
  change (k : ZMod 64)+(S.card : ZMod 64) =
    1+16*(∑ T ∈ S.powersetCard 2, ∏ p ∈ T, u p)
  linear_combination hExpand - hLinear - hK

/-- The pair correction vanishes if every prime factor is seven modulo eight. -/
theorem all_seven_index (n k : ℕ) (hSF : Squarefree n)
    (hOdd : Odd n.primeFactors.card) (hSeven : ∀ p ∈ n.primeFactors, p % 8 = 7)
    (hIndex : ∑ p ∈ n.primeFactors, n/p = n*k+1) :
    (k : ZMod 64) + (n.primeFactors.card : ZMod 64) = 1 := by
  classical
  have hThree (p : ℕ) (hp : p ∈ n.primeFactors) : p%4=3 := by
    have h := hSeven p hp
    omega
  have he := index_congruence n k hSF hOdd hThree hIndex
  have hz : 16*(∑ T ∈ n.primeFactors.powersetCard 2,
      ∏ p ∈ T, (((p+1)/4 : ℕ) : ZMod 64)) = 0 := by
    rw [mul_sum]
    apply sum_eq_zero
    intro T ht
    obtain ⟨hsub,hCard⟩ := mem_powersetCard.mp ht
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hCard
    have ha := hSeven a (hsub (by simp))
    have hb := hSeven b (hsub (by simp))
    have hEa : 2 ∣ (a+1)/4 := Nat.dvd_of_mod_eq_zero (by omega)
    have hEb : 2 ∣ (b+1)/4 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨x,hx⟩ := hEa
    obtain ⟨y,hy⟩ := hEb
    simp only [prod_insert, mem_singleton, hab, not_false_eq_true, prod_singleton,
      hx,hy,Nat.cast_mul,Nat.cast_ofNat]
    ring_nf
    simp [show (64 : ZMod 64) = 0 by decide]
  simpa [hz] using he

/-- The all-seven branch has an additional factor of four in the
combined Giuga--Korselt cofactor divisibility. -/
theorem all_seven_cofactor (n : ℕ) (hSF : Squarefree n)
    (hOdd : Odd n.primeFactors.card) (hSeven : ∀ p ∈ n.primeFactors, p % 8 = 7)
    (hLocal : ∀ p ∈ n.primeFactors, p*(p-1) ∣ n/p-1) :
    ∀ p ∈ n.primeFactors, 4*(p*(p-1)) ∣ n/p-1 := by
  classical
  have hz (p : ℕ) (hp : p ∈ n.primeFactors) : (p : ZMod 8) = -1 := by
    rw [← ZMod.natCast_mod p 8, hSeven p hp]
    decide
  have hn : (n : ZMod 8) = -1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hSF, Nat.cast_prod,
      prod_congr rfl hz,prod_const,hOdd.neg_one_pow]
  intro p hp
  have hprod := congrArg (Nat.cast : ℕ → ZMod 8)
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp))
  push_cast at hprod
  rw [hz p hp, hn, neg_one_mul, neg_inj] at hprod
  have hmod := (ZMod.natCast_eq_natCast_iff (n/p) 1 8).mp (by simpa using hprod)
  change (n/p)%8 = 1%8 at hmod
  have hZero : (n/p-1)%8 = 0 := by omega
  have hp7 := hSeven p hp
  have hp6 : (p-1)%8 = 6 := by omega
  have hCoeff : (p*(p-1))%8 = 2 := by
    rw [Nat.mul_mod,hp7,hp6]
  obtain ⟨t,ht⟩ := hLocal p hp
  have hm := Nat.mul_mod (p*(p-1)) t 8
  rw [← ht,hZero,hCoeff] at hm
  have ht4 : 4 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u,hu⟩ := ht4
  exact ⟨u,by rw [ht,hu]; ring⟩

theorem reciprocal_gt_four {n k : ℕ} (hn : 0<n) (hk : 0<k) (h4 : 4 ∣ k)
    (hIndex : ∑ p ∈ n.primeFactors, n/p = n*k+1) :
    (4:ℚ) < ∑ p ∈ n.primeFactors, (1:ℚ)/p := by
  have hpos : (0:ℚ)<n := by exact_mod_cast hn
  have hk4 : (4:ℚ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk h4
  have heach (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n/p : ℕ) : ℚ)/(n:ℚ) = 1/(p:ℚ) := by
    have hp0 : (p:ℚ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    apply (div_eq_div_iff hpos.ne' hp0).mpr
    rw [mul_comm _ (p:ℚ),one_mul]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp))
  have h := congrArg (Nat.cast : ℕ → ℚ) hIndex
  push_cast at h
  calc
    _ ≤ (k:ℚ) := hk4
    _ < (k:ℚ)+1/(n:ℚ) := lt_add_of_pos_right _ (one_div_pos.mpr hpos)
    _ = ((n:ℚ)*k+1)/(n:ℚ) := by field_simp
    _ = _ := by rw [←h,sum_div]; exact sum_congr rfl heach

/-- Eliminate the subcase where every prime factor is seven modulo eight. -/
def H1 : Prop :=
  ∀ n k : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 4 * (p * (p - 1)) ∣ n / p - 1) →
    n % 4 = 3 → (∀ p ∈ n.primeFactors, p % 4 = 3) → n.primeFactors.card % 4 = 1 →
    0 < k → 4 ∣ k → ∑ p ∈ n.primeFactors, n / p = n * k + 1 →
    (∀ p ∈ n.primeFactors, p % 8 = 7) →
    (∃ p ∈ n.primeFactors, 10^42 < p) →
    (k : ZMod 64) + (n.primeFactors.card : ZMod 64) = 1 → False

/-- Eliminate the other subcase with the pair correction retained. -/
def H2 : Prop :=
  ∀ n k : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    n % 4 = 3 → (∀ p ∈ n.primeFactors, p % 4 = 3) → n.primeFactors.card % 4 = 1 →
    0 < k → 4 ∣ k → ∑ p ∈ n.primeFactors, n / p = n * k + 1 →
    (∃ p ∈ n.primeFactors, p % 8 = 3) →
    (k : ZMod 64) + (n.primeFactors.card : ZMod 64) =
      1 + 16*(∑ T ∈ n.primeFactors.powersetCard 2,
        ∏ p ∈ T, (((p+1)/4 : ℕ) : ZMod 64)) → False

/-- A bounded reciprocal sum suffices to exclude the small-prime portion
of the all-seven subcase. -/
def H3 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p % 8 = 7 ∧ p ≤ 10^42) →
    (∑ p ∈ s, (1:ℚ)/p) < 4

theorem main : H1 → H2 → H3 → OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hSeven hMixed hBound n k hn hSF hCount hLocal hn4 hThree hCount4 hk hK4 hIndex
  have hOdd : Odd n.primeFactors.card := Nat.odd_iff.mpr (by omega)
  by_cases hall : ∀ p ∈ n.primeFactors, p % 8 = 7
  · have hLarge : ∃ p ∈ n.primeFactors, 10^42 < p := by
      by_contra! hSmall
      have hUpper := hBound n.primeFactors (fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors hp,hall p hp,hSmall p hp⟩)
      exact (not_lt_of_ge hUpper.le) (reciprocal_gt_four hn.pos hk hK4 hIndex)
    exact hSeven n k hn hSF hCount (all_seven_cofactor n hSF hOdd hall hLocal)
      hn4 hThree hCount4 hk hK4 hIndex hall hLarge
      (all_seven_index n k hSF hOdd hall hIndex)
  · push Not at hall
    obtain ⟨p,hp,hp7⟩ := hall
    have hp4 := hThree p hp
    exact hMixed n k hn hSF hCount hLocal hn4 hThree hCount4 hk hK4 hIndex
      ⟨p,hp,by omega⟩ (index_congruence n k hSF hOdd hThree hIndex)

end OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2
