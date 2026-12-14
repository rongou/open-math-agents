import FormalConjectures.ErdosProblems.«141»
import Mathlib

/-!
# Consecutive three-term prime progressions from counts of short progressions

Author: Ethan

Count all triples with step at most H. If none of them is consecutive, insert
a fourth prime between two adjacent terms. The cost of summing a four-shift
sieve over all insertion positions and all steps is O(X H² / log⁴ X).
To keep the constant uniform, we average the factors at primes dividing
differences using a sixteenth moment, instead of maximizing them.

Consequently it suffices to exceed every constant multiple of this bound,
even on a sparse sequence of scales. The lower bound makes no demand on
individual shifts or on primes between the three terms.
-/

namespace OMA.R_Erdos141_erdos_141_variants_infinite_three_R3

/-- Unbounded normalized counts of three-prime progressions with variable step.
The lower cutoff permits discarding any fixed initial segment of the primes. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ X H : ℕ, N ≤ X ∧ 0 < H ∧
    C * (X : ℝ) * (H : ℝ)^2 <
      (Real.log X)^4 * ∑ d ∈ Finset.Icc 1 H,
        (((Finset.Icc N X).filter fun p =>
          p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime).card : ℝ)

/-- The uniform four-shift upper-bound sieve. Only prime divisors of
differences and of 24 occur in its arithmetic factor. -/
def H2 : Prop :=
  let R := fun m : ℕ => ∏ q ∈ m.primeFactors, (1 - (q : ℝ)⁻¹)⁻¹
  ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ S : Finset ℕ, S.card = 4 → ∀ Δ : ℕ, 0 < Δ →
      (∀ a ∈ S, ∀ b ∈ S, a < b → b-a ∣ Δ) →
      (Real.log X)^4 *
        (((Finset.Icc 1 X).filter fun p => ∀ a ∈ S, (p+a).Prime).card : ℝ) ≤
        K * X * R (24*Δ)^4

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos141.erdos_141.variants.infinite_three.R1.H1.lean#L11-L24 (via LTS Wiki)
lemma count_prime_eq_add_one {x y : ℕ} (hx : Nat.Prime x) (hxy : x < y)
    (hgap : ∀ m : ℕ, x < m → m < y → ¬ Nat.Prime m) :
    Nat.count Nat.Prime y = Nat.count Nat.Prime x + 1 := by
  have hstep : ∀ t : ℕ, x + 1 ≤ t → t ≤ y →
      Nat.count Nat.Prime t = Nat.count Nat.Prime (x + 1) := by
    intro t ht1 ht2
    induction t with
    | zero => omega
    | succ n ih =>
      by_cases hxn : n = x
      · subst hxn; rfl
      · rw [Nat.count_succ, if_neg (hgap n (by omega) (by omega)), add_zero]
        exact ih (by omega) (by omega)
  rw [hstep y (by omega) le_rfl, Nat.count_succ, if_pos hx]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos141.erdos_141.variants.infinite_three.R1.H1.lean#L28-L86 (via LTS Wiki)
/-- Finiteness would give a bound valid for all common differences. -/
lemma bounded_starts (hfin : (Erdos141.consecutivePrimeArithmeticProgressions 3).Finite) :
    ∃ M : ℕ, ∀ p d : ℕ, 0 < d → p.Prime → (p+d).Prime → (p+2*d).Prime →
      (∀ m, p < m → m < p+d → ¬ Nat.Prime m) →
      (∀ m, p+d < m → m < p+2*d → ¬ Nat.Prime m) → p ≤ M := by
  obtain ⟨M, hM⟩ := (hfin.image (sInf : Set ℕ → ℕ)).bddAbove
  refine ⟨M, ?_⟩
  intro p d hd hp0 hp1 hp2 hgap1 hgap2
  set a : ℕ := Nat.count Nat.Prime p with ha_def
  have hc1 : Nat.count Nat.Prime (p + d) = a + 1 :=
    count_prime_eq_add_one
      hp0 (by omega) hgap1
  have hc2 : Nat.count Nat.Prime (p + 2 * d) = a + 2 := by
    rw [count_prime_eq_add_one
      hp1 (by omega) hgap2, hc1]
  have hnth : ∀ i < 3, Nat.nth Nat.Prime (a + i) = p + i * d := by
    intro i hi
    interval_cases i
    · simpa [ha_def] using Nat.nth_count hp0
    · simpa [hc1] using Nat.nth_count hp1
    · simpa [hc2] using Nat.nth_count hp2
  let f : Fin 3 → ℕ := fun i => p + i.val * d
  have hfinj : Function.Injective f := by
    intro i j hij
    have hmul : i.val * d = j.val * d := by
      dsimp only [f] at hij
      omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
  let s : Set ℕ := {x | ∃ i : ℕ, i < 3 ∧ p + i * d = x}
  have hs_range : s = Set.range f := by
    ext x
    simp only [s, Set.mem_ofPred_eq, Set.mem_range, f]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  have hcard : ENat.card s = 3 := by
    rw [hs_range, ENat.card_congr (Equiv.ofInjective f hfinj).symm]
    simp
  have hs_mem : s ∈ Erdos141.consecutivePrimeArithmeticProgressions 3 := by
    refine ⟨⟨p, d, hcard, ?_⟩, ⟨a, hcard, ?_⟩⟩
    · ext x
      simp only [s, Set.mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, rfl⟩
    · ext x
      simp only [s, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, hnth i hi⟩
      · rintro ⟨i, hi, rfl⟩
        have hi' : i < 3 := by exact_mod_cast hi
        exact ⟨i, hi', (hnth i hi').symm⟩
  have hp_in_s : p ∈ s := ⟨0, by omega, by simp⟩
  have hsInf : sInf s = p := by
    refine le_antisymm (Nat.sInf_le hp_in_s) (le_csInf ⟨p, hp_in_s⟩ ?_)
    rintro x ⟨i, -, rfl⟩
    omega
  exact hsInf ▸ hM ⟨s, hs_mem, rfl⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L20-L28 (via LTS Wiki)
lemma one_le_inv_one_sub_inv {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    linarith
  rw [one_le_inv₀ hpos]
  have : 0 < (p : ℝ)⁻¹ := by positivity
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L29-L39 (via LTS Wiki)
lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L40-L49 (via LTS Wiki)
lemma prod_le_prod_of_subset_one_le {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs_nonneg : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => by linarith [hf i (hst hi)]
  have hdiff_ge : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_of_one_le (t \ s) f fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L64-L84 (via LTS Wiki)
lemma phiRatio_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    let phiRatio := fun n : ℕ => ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹
    phiRatio (a * b) ≤ phiRatio a * phiRatio b := by
  intro phiRatio
  unfold phiRatio
  rw [Nat.primeFactors_mul ha hb]
  rw [← Finset.union_sdiff_of_subset Finset.subset_union_left]
  have hdisj : Disjoint a.primeFactors ((a.primeFactors ∪ b.primeFactors) \ a.primeFactors) :=
    disjoint_sdiff_self_right
  rw [Finset.prod_union hdisj]
  have ha_nonneg : 0 ≤ ∏ p ∈ a.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
    Finset.prod_nonneg fun p hp => by
      linarith [one_le_inv_one_sub_inv (Nat.prime_of_mem_primeFactors hp)]
  have hdiff_sub : (a.primeFactors ∪ b.primeFactors) \ a.primeFactors ⊆ b.primeFactors := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_union] at hp
    tauto
  have hdiff_le :
      ∏ p ∈ (a.primeFactors ∪ b.primeFactors) \ a.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ ≤
        ∏ p ∈ b.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
    prod_le_prod_of_subset_one_le hdiff_sub _ fun p hp =>
      one_le_inv_one_sub_inv (Nat.prime_of_mem_primeFactors hp)
  exact mul_le_mul_of_nonneg_left hdiff_le ha_nonneg
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L458-L478 (via LTS Wiki)
lemma squarefree_prod_primes :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
  classical
  intro S hS
  induction S using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hdvd
      rcases hdvd with ⟨q, hq, hpq⟩
      have hq_prime : q.Prime := hs_prime q hq
      rcases hq_prime.eq_one_or_self_of_dvd p hpq with rfl | rfl
      · exact hp_prime.ne_one rfl
      · exact hp hq
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L479-L488 (via LTS Wiki)
lemma prime_dvd_prod_primes_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ (∏ q ∈ S, q) ↔ p ∈ S := by
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rcases (hS q hq).eq_one_or_self_of_dvd p hpq with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact hq
  · intro hpS
    exact ⟨p, hpS, dvd_rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L1594-L1610 (via LTS Wiki)
lemma one_add_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, (1 + x) ^ m ≤ 1 + ((2 : ℝ) ^ m - 1) * x
  | 0 => by norm_num
  | m + 1 => by
    have ih := one_add_pow_le hx0 hx1 m
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul : (1 + x) ^ (m + 1) ≤ (1 + ((2 : ℝ) ^ m - 1) * x) * (1 + x) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih h1x
    have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hx2 : x ^ 2 ≤ x := by nlinarith
    have hpoly : (1 + ((2 : ℝ) ^ m - 1) * x) * (1 + x) ≤ 1 + ((2 : ℝ) ^ (m + 1) - 1) * x := by
      have h1 : ((2 : ℝ) ^ m - 1) * x ^ 2 ≤ ((2 : ℝ) ^ m - 1) * x :=
        mul_le_mul_of_nonneg_left hx2 (by linarith)
      rw [pow_succ]
      nlinarith
    exact hmul.trans hpoly

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L1611-L1633 (via LTS Wiki)
lemma sum_inv_sq_Icc_two_le_sub :
    ∀ A : ℕ, ∑ n ∈ Finset.Icc 2 A, ((n : ℝ) ^ 2)⁻¹ ≤ if A ≤ 1 then 0 else 1 - (A : ℝ)⁻¹
  | 0 => by simp
  | 1 => by simp
  | 2 => by
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | A + 3 => by
    have ih := sum_inv_sq_Icc_two_le_sub (A + 2)
    have hnot1 : ¬ (A + 2 ≤ 1) := by omega
    have hnot2 : ¬ (A + 3 ≤ 1) := by omega
    rw [if_neg hnot1] at ih
    rw [if_neg hnot2, Finset.sum_Icc_succ_top (by omega)]
    have hA2 : (2 : ℝ) ≤ ((A + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ A + 2)
    have hA3 : ((A + 3 : ℕ) : ℝ) = ((A + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hstep : (((A + 3 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (((A + 2 : ℕ) : ℝ))⁻¹ - (((A + 3 : ℕ) : ℝ))⁻¹ := by
      rw [hA3]
      have hp1 : (0 : ℝ) < ((A + 2 : ℕ) : ℝ) := by linarith
      have hp2 : (0 : ℝ) < ((A + 2 : ℕ) : ℝ) + 1 := by linarith
      rw [inv_sub_inv hp1.ne' hp2.ne', inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L1634-L1641 (via LTS Wiki)
lemma sum_inv_sq_Icc_two_le_one (A : ℕ) :
    ∑ n ∈ Finset.Icc 2 A, ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by
  refine (sum_inv_sq_Icc_two_le_sub A).trans ?_
  split_ifs with h
  · norm_num
  · have hA : (0 : ℝ) ≤ (A : ℝ)⁻¹ := by positivity
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a303112.lean#L1642-L1856 (via LTS Wiki)
lemma sum_phiRatio_pow_le (m A : ℕ) :
    let phiRatio := fun n : ℕ => ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹
    ∑ n ∈ Finset.Icc 1 A, (phiRatio n) ^ m ≤ Real.exp ((2 : ℝ) ^ (m + 1)) * (A : ℝ) := by
  intro phiRatio
  classical
  let K : ℝ := (2 : ℝ) ^ (m + 1)
  have hK_pos : 0 < K := by positivity
  have hprime_pow : ∀ p : ℕ, p.Prime →
      ((1 - (p : ℝ)⁻¹)⁻¹) ^ m ≤ 1 + K / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have h1p : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 / (p : ℝ) := by
      have hsub_pos : 0 < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
        linarith
      rw [inv_eq_one_div, div_le_iff₀ hsub_pos]
      have hmul : (1 + 2 / (p : ℝ)) * (1 - (p : ℝ)⁻¹) = 1 + ((p : ℝ) - 2) / (p : ℝ) ^ 2 := by
        field_simp [hp_pos.ne']
        ring
      rw [hmul]
      have : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
      linarith
    have hinv_nonneg : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := zero_le_one.trans (one_le_inv_one_sub_inv hp)
    have h2p0 : 0 ≤ 2 / (p : ℝ) := by positivity
    have h2p1 : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp2
    have hpow := (pow_le_pow_left₀ hinv_nonneg h1p m).trans (one_add_pow_le h2p0 h2p1 m)
    have hrhs : 1 + ((2 : ℝ) ^ m - 1) * (2 / (p : ℝ)) ≤ 1 + K / (p : ℝ) := by
      have : ((2 : ℝ) ^ m - 1) * (2 / (p : ℝ)) ≤ K / (p : ℝ) := by
        dsimp [K]
        rw [pow_succ]
        have : ((2 : ℝ) ^ m - 1) * 2 ≤ (2 : ℝ) ^ m * 2 := by linarith
        rw [mul_div_assoc']
        gcongr
      linarith
    exact hpow.trans hrhs
  let D_sf := (Finset.Icc 1 A).filter Squarefree
  have hterm_n : ∀ n ∈ Finset.Icc 1 A,
      (phiRatio n) ^ m ≤
        ∑ d ∈ D_sf, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 := by
    intro n hn
    have hn_icc := Finset.mem_Icc.mp hn
    have hn_pos : 0 < n := hn_icc.1
    have hphi_le : (phiRatio n) ^ m ≤ ∏ p ∈ n.primeFactors, (1 + K / (p : ℝ)) := by
      unfold phiRatio
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod (fun p hp => by
        have := (one_le_inv_one_sub_inv (Nat.prime_of_mem_primeFactors hp))
        positivity) fun p hp => hprime_pow p (Nat.prime_of_mem_primeFactors hp)
    rw [Finset.prod_one_add] at hphi_le
    have hpow_eq :
        ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, (K / (p : ℝ)) =
          ∑ d ∈ D_sf, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
      · intro s hs
        have hs_sub := Finset.mem_powerset.mp hs
        have hs_primes : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs_sub hp)
        have hd_sf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes s hs_primes
        have hd_dvd : (∏ p ∈ s, p) ∣ n := by
          have h1 : (∏ p ∈ s, p) ∣ ∏ p ∈ n.primeFactors, p := by
            rw [← Finset.prod_sdiff hs_sub]; exact dvd_mul_left _ _
          exact h1.trans (Nat.prod_primeFactors_dvd n)
        have hd_pos : 0 < ∏ p ∈ s, p := Nat.pos_of_ne_zero hd_sf.ne_zero
        have hd_le : ∏ p ∈ s, p ≤ A := (Nat.le_of_dvd hn_pos hd_dvd).trans hn_icc.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_sf⟩, hd_dvd⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have hs1_primes : ∀ p ∈ s₁, p.Prime :=
          fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₁ hp)
        have hs2_primes : ∀ p ∈ s₂, p.Prime :=
          fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₂ hp)
        ext p
        by_cases hp : p.Prime
        · rw [← prime_dvd_prod_primes_iff hs1_primes hp, ← prime_dvd_prod_primes_iff hs2_primes hp, heq]
        · constructor <;> intro hmem
          · exact absurd (hs1_primes p hmem) hp
          · exact absurd (hs2_primes p hmem) hp
      · intro d hd
        have hd_mem := Finset.mem_filter.mp hd
        have hd_sf : Squarefree d := (Finset.mem_filter.mp hd_mem.1).2
        have hd_dvd : d ∣ n := hd_mem.2
        have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd_dvd hn_pos.ne'
        exact ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, Nat.prod_primeFactors_of_squarefree hd_sf⟩
      · intro s hs
        have hs_primes : ∀ p ∈ s, p.Prime :=
          fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
        have hd_sf : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes s hs_primes
        have hpf : (∏ p ∈ s, p).primeFactors = s := by
          ext p
          rw [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hp, hp_dvd, _⟩
            exact (prime_dvd_prod_primes_iff hs_primes hp).mp hp_dvd
          · intro hp_mem
            have hp_prime := hs_primes p hp_mem
            exact ⟨hp_prime, (prime_dvd_prod_primes_iff hs_primes hp_prime).mpr hp_mem, hd_sf.ne_zero⟩
        rw [hpf]
    exact hphi_le.trans_eq hpow_eq
  have hsum_swap :
      ∑ n ∈ Finset.Icc 1 A, (phiRatio n) ^ m ≤
        ∑ d ∈ D_sf,
          (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) := by
    calc ∑ n ∈ Finset.Icc 1 A, (phiRatio n) ^ m
        ≤ ∑ n ∈ Finset.Icc 1 A, ∑ d ∈ D_sf, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 :=
          Finset.sum_le_sum hterm_n
      _ = ∑ d ∈ D_sf, ∑ n ∈ Finset.Icc 1 A, if d ∣ n then ∏ p ∈ d.primeFactors, (K / (p : ℝ)) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ D_sf, (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) *
            ∏ p ∈ d.primeFactors, (K / (p : ℝ)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hterm_d : ∀ d ∈ D_sf,
      (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) ≤
        (A : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := by
    intro d hd
    have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd_pos : 0 < d := hd_icc.1
    have hd_sf : Squarefree d := (Finset.mem_filter.mp hd).2
    have hcard_le : ((Finset.Icc 1 A).filter (fun n => d ∣ n)).card ≤ A / d := by
      calc ((Finset.Icc 1 A).filter (fun n => d ∣ n)).card
          ≤ (Finset.Icc 1 (A / d)).card := by
            refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
            · intro n hn
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
              have hq_pos : 0 < n / d := by
                rcases hn.2 with ⟨q, rfl⟩
                rw [Nat.mul_div_cancel_left q hd_pos]
                rcases Nat.eq_zero_or_pos q with rfl | hqp
                · simp at hn
                · exact hqp
              exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq_pos, Nat.div_le_div_right hn.1.2⟩)
            · intro n₁ hn₁ n₂ hn₂ heq
              dsimp only at heq
              have h1 := (Finset.mem_filter.mp hn₁).2
              have h2 := (Finset.mem_filter.mp hn₂).2
              rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
        _ = A / d := by simp
    have hcard_R : (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) ≤ (A : ℝ) / d := by
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have h1 : (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) ≤ (A / d : ℕ) := by
        exact_mod_cast hcard_le
      have h2 : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := by
        rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self A d
      exact h1.trans h2
    have hprod_nonneg : 0 ≤ ∏ p ∈ d.primeFactors, (K / (p : ℝ)) :=
      Finset.prod_nonneg fun p _ => by positivity
    have hmul : (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) ≤
        ((A : ℝ) / d) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_R hprod_nonneg
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd_sf]
      push_cast
      rfl
    have heq_rhs : ((A : ℝ) / d) * ∏ p ∈ d.primeFactors, (K / (p : ℝ)) =
        (A : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := by
      rw [hd_prod, div_eq_mul_inv, mul_assoc]
      congr 1
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      field_simp [hp_pos.ne']
    exact hmul.trans_eq heq_rhs
  have hinj_pf : Set.InjOn (fun d : ℕ => d.primeFactors) (D_sf : Set ℕ) := by
    intro d₁ hd1 d₂ hd2 heq
    dsimp only at heq
    have hsf1 : Squarefree d₁ := (Finset.mem_filter.mp hd1).2
    have hsf2 : Squarefree d₂ := (Finset.mem_filter.mp hd2).2
    rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2, heq]
  have hsub_pf : D_sf.image (fun d => d.primeFactors) ⊆ (Nat.primesLE A).powerset := by
    intro s hs
    rw [Finset.mem_image] at hs
    rcases hs with ⟨d, hd, rfl⟩
    rw [Finset.mem_powerset]
    intro p hp
    have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ A := (Nat.le_of_dvd hd_icc.1 (Nat.dvd_of_mem_primeFactors hp)).trans hd_icc.2
    exact Nat.mem_primesLE.mpr ⟨hp_le, hp_prime⟩
  have hsum_pf_le :
      ∑ d ∈ D_sf, ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) ≤
        ∏ p ∈ Nat.primesLE A, (1 + K / (p : ℝ) ^ 2) := by
    let g_pf : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (K / (p : ℝ) ^ 2)
    have h1 : ∑ d ∈ D_sf, g_pf d.primeFactors = ∑ s ∈ D_sf.image (fun d => d.primeFactors), g_pf s :=
      (Finset.sum_image (fun a ha b hb => hinj_pf ha hb)).symm
    have h2 : ∑ s ∈ D_sf.image (fun d => d.primeFactors), g_pf s ≤
        ∑ s ∈ (Nat.primesLE A).powerset, g_pf s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_pf fun s _ _ =>
        Finset.prod_nonneg fun p _ => by positivity
    have h3 : ∑ s ∈ (Nat.primesLE A).powerset, g_pf s = ∏ p ∈ Nat.primesLE A, (1 + K / (p : ℝ) ^ 2) :=
      (Finset.prod_one_add _).symm
    exact h1.trans_le (h2.trans_eq h3)
  have hexp_le : ∏ p ∈ Nat.primesLE A, (1 + K / (p : ℝ) ^ 2) ≤ Real.exp K := by
    have h1 : ∏ p ∈ Nat.primesLE A, (1 + K / (p : ℝ) ^ 2) ≤
        Real.exp (∑ p ∈ Nat.primesLE A, K / (p : ℝ) ^ 2) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
      linarith [Real.add_one_le_exp (K / (p : ℝ) ^ 2)]
    have hsum_le : ∑ p ∈ Nat.primesLE A, K / (p : ℝ) ^ 2 ≤ K := by
      have hsub : Nat.primesLE A ⊆ Finset.Icc 2 A := by
        intro p hp
        have hmem := Nat.mem_primesLE.mp hp
        exact Finset.mem_Icc.mpr ⟨hmem.2.two_le, hmem.1⟩
      calc ∑ p ∈ Nat.primesLE A, K / (p : ℝ) ^ 2
          = K * ∑ p ∈ Nat.primesLE A, ((p : ℝ) ^ 2)⁻¹ := by
            simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        _ ≤ K * ∑ n ∈ Finset.Icc 2 A, ((n : ℝ) ^ 2)⁻¹ := by
            gcongr
        _ ≤ K * 1 := by gcongr; exact sum_inv_sq_Icc_two_le_one A
        _ = K := mul_one K
    exact h1.trans (Real.exp_le_exp.mpr hsum_le)
  calc ∑ n ∈ Finset.Icc 1 A, (phiRatio n) ^ m
      ≤ ∑ d ∈ D_sf, (((Finset.Icc 1 A).filter (fun n => d ∣ n)).card : ℝ) *
          ∏ p ∈ d.primeFactors, (K / (p : ℝ)) := hsum_swap
    _ ≤ ∑ d ∈ D_sf, (A : ℝ) * ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm_d
    _ = (A : ℝ) * ∑ d ∈ D_sf, ∏ p ∈ d.primeFactors, (K / (p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (A : ℝ) * Real.exp K := mul_le_mul_of_nonneg_left (hsum_pf_le.trans hexp_le) (Nat.cast_nonneg A)
    _ = Real.exp K * (A : ℝ) := mul_comm _ _

/-- Every extra prime in a triple lies in one of two reflected gaps.
We cover the given family T by a union of four-shift patterns. -/
lemma insertion_cover {X d : ℕ} (T : Finset ℕ)
    (hbad : ∀ p ∈ T, p ≤ X ∧ p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime ∧
      ∃ m : ℕ, p < m ∧ m < p+2*d ∧ m ≠ p+d ∧ m.Prime) :
    let B := fun u : ℕ => (Icc 1 X).filter fun p =>
      ∀ a ∈ ({0, d, 2*d, u} : Finset ℕ), (p+a).Prime
    (T.card : ℝ) ≤ ∑ j ∈ Ico 1 d, (((B j).card : ℝ) + (B (2*d-j)).card) := by
  intro B
  have hsub : T ⊆ (Ico 1 d).biUnion (fun j => B j ∪ B (2*d-j)) := by
    intro p hp
    obtain ⟨hpX,hp0,hp1,hp2,m,hlo,hhi,hne,hprime⟩ := hbad p hp
    have hB (u : ℕ) (hu : (p+u).Prime) : p ∈ B u := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0.pos, hpX⟩,?_⟩
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simpa using hp0
      · exact hp1
      · exact hp2
      · exact hu
    rcases lt_or_gt_of_ne hne with hm | hm
    · refine mem_biUnion.mpr ⟨m-p,mem_Ico.mpr ⟨by omega,by omega⟩,
        mem_union_left _ (hB _ ?_)⟩
      rwa [show p+(m-p) = m by omega]
    · refine mem_biUnion.mpr ⟨p+2*d-m,mem_Ico.mpr ⟨by omega,by omega⟩,
        mem_union_right _ (hB _ ?_)⟩
      rwa [show p+(2*d-(p+2*d-m)) = m by omega]
  have hcard : T.card ≤ ∑ j ∈ Ico 1 d, ((B j).card + (B (2*d-j)).card) :=
    (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum (fun j _ => card_union_le _ _)))
  exact_mod_cast hcard

/-- The same multiple of all pairwise differences works for both reflections. -/
lemma insertion_differences {d j u : ℕ} (hj : j ∈ Ico 1 d)
    (hu : u = j ∨ u = 2*d-j) :
    let S := ({0, d, 2*d, u} : Finset ℕ)
    let Δ := 2*d*j*(d-j)*(2*d-j)
    S.card = 4 ∧ 0 < Δ ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → b-a ∣ Δ := by
  intro S Δ
  obtain ⟨hj1,hjd⟩ := mem_Ico.mp hj
  have hd : 0 < d := by omega
  have hj' : 0 < d-j := by omega
  have hj'' : 0 < 2*d-j := by omega
  refine ⟨?_, by unfold Δ; positivity, ?_⟩
  · unfold S
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals simp only [mem_insert,mem_singleton]; omega
  intro a ha b hb hab
  simp only [S,mem_insert,mem_singleton] at ha hb
  have hcases : b-a = d ∨ b-a = 2*d ∨ b-a = j ∨ b-a = d-j ∨ b-a = 2*d-j := by omega
  unfold Δ
  rcases hcases with he | he | he | he | he <;> rw [he]
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _


/-- A sixteenth moment pays for four factors each raised to the fourth power. -/
lemma four_factors (a b c d : ℝ) :
    (a*b*c*d)^4 ≤ a^16 + b^16 + c^16 + d^16 := by
  linarith only [sq_nonneg (a^8-b^8),sq_nonneg (c^8-d^8),
    sq_nonneg ((a*b)^4-(c*d)^4),sq_nonneg ((a*b*c*d)^2)]

lemma average_rows {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {A : ℝ}
    (hm : ∀ n : ℕ, ∑ j ∈ Icc 1 n, f j ≤ A*n) (H : ℕ) :
    (∑ d ∈ Icc 1 H, ∑ j ∈ Ico 1 d,
      (f d + f j + f (d-j) + f (2*d-j))) ≤ 7*A*(H:ℝ)^2 := by
  have row (d : ℕ) (hd : d ∈ Icc 1 H) :
      (∑ j ∈ Ico 1 d, (f d + f j + f (d-j) + f (2*d-j))) ≤
      H * f d + 3*(A*(2*H)) := by
    obtain ⟨hd1,hdH⟩ := mem_Icc.mp hd
    have part (g : ℕ → ℕ) (hinj : Set.InjOn g ↑(Ico 1 d))
        (hsub : ∀ j ∈ Ico 1 d, g j ∈ Icc 1 (2*H)) :
        (∑ j ∈ Ico 1 d, f (g j)) ≤ A*(2*H) := by
      rw [← sum_image hinj]
      have hsub' : (Ico 1 d).image g ⊆ Icc 1 (2*H) := by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact hsub j hj
      have h := (sum_le_sum_of_subset_of_nonneg hsub' (fun i _ _ => hf i)).trans (hm (2*H))
      push_cast at h
      exact h
    have hs : (∑ _j ∈ Ico 1 d, f d) ≤ H * f d := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hf d)
      exact_mod_cast (show (Ico 1 d).card ≤ H by rw [Nat.card_Ico]; omega)
    have hi := part (fun j => j) (fun _ _ _ _ h => h) (by
      intro j hj; rw [mem_Ico] at hj; rw [mem_Icc]; omega)
    have hr := part (fun j => d-j) (by
      intro i hi j hj h
      change i ∈ Ico 1 d at hi
      change j ∈ Ico 1 d at hj
      rw [mem_Ico] at hi hj
      dsimp at h
      omega) (by intro j hj; rw [mem_Ico] at hj; rw [mem_Icc]; omega)
    have hr' := part (fun j => 2*d-j) (by
      intro i hi j hj h
      change i ∈ Ico 1 d at hi
      change j ∈ Ico 1 d at hj
      rw [mem_Ico] at hi hj
      dsimp at h
      omega) (by intro j hj; rw [mem_Ico] at hj; rw [mem_Icc]; omega)
    simp only [sum_add_distrib]
    linarith only [hs,hi,hr,hr']
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    show (Icc 1 H).card = H by rw [Nat.card_Icc]; omega]
  linarith only [mul_le_mul_of_nonneg_left (hm H) (Nat.cast_nonneg (α := ℝ) H)]


lemma insertion_weight {R : ℕ → ℝ} (hpos : ∀ n, 0 < R n)
    (hmul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → R (a*b) ≤ R a * R b)
    {d j : ℕ} (hj : j ∈ Ico 1 d) :
    R (24 * (2*d*j*(d-j)*(2*d-j))) ^ 4 ≤
      R 48 ^ 4 * (R d ^ 16 + R j ^ 16 + R (d-j) ^ 16 + R (2*d-j) ^ 16) := by
  obtain ⟨hj1,hjd⟩ := mem_Ico.mp hj
  have hd : 0 < d := by omega
  have hj0 : 0 < j := hj1
  have hj' : 0 < d-j := by omega
  have hj'' : 0 < 2*d-j := by omega
  have hstep (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      R (a*b*c) ≤ R a * R b * R c :=
    (hmul (by positivity) hc.ne').trans
      (mul_le_mul_of_nonneg_right (hmul ha.ne' hb.ne') (hpos _).le)
  have hprod : R (24*(2*d*j*(d-j)*(2*d-j))) ≤
      R 48 * (R d * R j * R (d-j) * R (2*d-j)) := by
    rw [show 24*(2*d*j*(d-j)*(2*d-j)) = 48*(d*j*(d-j)*(2*d-j)) by ring]
    refine (hmul (by decide) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (hpos _).le)
    exact (hmul (by positivity) hj''.ne').trans
      (mul_le_mul_of_nonneg_right (hstep _ _ _ hd hj0 hj') (hpos _).le)
  refine (pow_le_pow_left₀ (hpos _).le hprod 4).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (four_factors _ _ _ _) (by positivity)


/-- Bound the contribution for a single step, summing the costs of the two
possible positions for a fourth prime at each distance from an endpoint. -/
lemma bound_row {K : ℝ} (hK : 0 < K) {X d : ℕ}
    (T : Finset ℕ) (hbad : ∀ p ∈ T, p ≤ X ∧ p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime ∧
      ∃ m : ℕ, p < m ∧ m < p+2*d ∧ m ≠ p+d ∧ m.Prime)
    {R : ℕ → ℝ} (hpos : ∀ n, 0 < R n)
    (hmul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → R (a*b) ≤ R a * R b)
    (hsieve : ∀ S : Finset ℕ, S.card = 4 → ∀ Δ : ℕ, 0 < Δ →
      (∀ a ∈ S, ∀ b ∈ S, a < b → b-a ∣ Δ) →
      (Real.log X)^4 * (((Icc 1 X).filter fun p => ∀ a ∈ S, (p+a).Prime).card : ℝ) ≤
        K * X * R (24*Δ)^4) :
    (Real.log X)^4 * (T.card : ℝ) ≤
      2*K*X*R 48^4 * ∑ j ∈ Ico 1 d,
        (R d^16 + R j^16 + R (d-j)^16 + R (2*d-j)^16) := by
  let B := fun u : ℕ => (Icc 1 X).filter fun p =>
    ∀ a ∈ ({0,d,2*d,u} : Finset ℕ), (p+a).Prime
  have hcover := insertion_cover T hbad
  refine (mul_le_mul_of_nonneg_left hcover (by positivity : 0 ≤ (Real.log X)^4)).trans ?_
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  let W := R d^16 + R j^16 + R (d-j)^16 + R (2*d-j)^16
  have hone (u : ℕ) (hu : u = j ∨ u = 2*d-j) :
      (Real.log X)^4 * ((B u).card : ℝ) ≤ K*X*(R 48^4*W) := by
    obtain ⟨hc,hΔ,hdiv⟩ := insertion_differences hj hu
    exact (hsieve _ hc _ hΔ hdiv).trans
      (mul_le_mul_of_nonneg_left (insertion_weight hpos hmul hj) (by positivity))
  change (Real.log X)^4 * (((B j).card : ℝ) + (B (2*d-j)).card) ≤ 2*K*X*R 48^4*W
  rw [mul_add]
  exact (add_le_add (hone j (.inl rfl)) (hone _ (.inr rfl))).trans_eq (by ring)


/-- Uniform estimate for all obstructed triples. The family T d may consist
of any starts whose triple contains at least one extra prime. -/
theorem count_obstructed (h2 : H2) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X →
      ∀ T : ℕ → Finset ℕ, (∀ d ∈ Icc 1 H, ∀ p ∈ T d,
        p ≤ X ∧ p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime ∧
        ∃ m : ℕ, p < m ∧ m < p+2*d ∧ m ≠ p+d ∧ m.Prime) →
        (Real.log X)^4 * (∑ d ∈ Icc 1 H, ((T d).card : ℝ)) ≤
          C * X * (H : ℝ)^2 := by
  obtain ⟨K,hK,X₀,hsieve⟩ := h2
  let R := fun n : ℕ => ∏ q ∈ n.primeFactors, (1 - (q : ℝ)⁻¹)⁻¹
  let A := Real.exp ((2 : ℝ) ^ (16+1 : ℕ))
  have hpos (n : ℕ) : 0 < R n := by
    refine lt_of_lt_of_le zero_lt_one (one_le_prod_of_one_le _ _ ?_)
    intro p hp
    exact one_le_inv_one_sub_inv (Nat.prime_of_mem_primeFactors hp)
  have hmul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : R (a*b) ≤ R a * R b :=
    phiRatio_mul_le ha hb
  have hR := hpos 48
  have hA : 0 < A := Real.exp_pos _
  refine ⟨14*K*R 48^4*A,by positivity,X₀,?_⟩
  intro X H hX₀ T hbad
  have hmean (n : ℕ) : ∑ j ∈ Icc 1 n, R j^16 ≤ A*n := sum_phiRatio_pow_le 16 n
  have hsum := average_rows (f := fun n => R n^16)
    (fun n => pow_nonneg (hpos n).le _) hmean H
  rw [mul_sum]
  refine (sum_le_sum (fun d hd => bound_row hK (T d) (hbad d hd)
    hpos hmul (hsieve X hX₀))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ 2*K*X*R 48^4)).trans_eq (by ring)



/-- One possible route to H1. Only a lower bound of the expected order for
ordinary three-prime progressions is needed on a sequence with H / log X
tending to zero. The starting prime may be anywhere from 1 through X. -/
theorem lower_of_short_average
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 < B →
      ∃ X H : ℕ, 1 < X ∧ 0 < H ∧ B*H < Real.log X ∧
        c * X * H ≤ (Real.log X)^3 * ∑ d ∈ Icc 1 H,
          (((Icc 1 X).filter fun p =>
            p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime).card : ℝ)) : H1 := by
  obtain ⟨c,hc,h⟩ := hlower
  intro C hC N
  let K := C + 256*N
  let B := K/c + N + 1
  have hK : 0 < K := by unfold K; positivity
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨X,H,hX,hH,hs,hlo⟩ := h B hB
  let L := Real.log X
  let T := fun n d : ℕ => (Icc n X).filter fun p =>
    p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime
  let W := fun n : ℕ => ∑ d ∈ Icc 1 H, ((T n d).card : ℝ)
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hL : 0 < L := Real.log_pos hx
  change B*H < L at hs
  change c*X*H ≤ L^3 * W 1 at hlo
  have hNL : (N:ℝ) < L := by
    have hn : (N:ℝ) ≤ B := by unfold B; linarith [div_pos hK hc]
    exact lt_of_le_of_lt (hn.trans (le_mul_of_one_le_right hB.le hh)) hs
  have hNX : N ≤ X := by
    have hl : L ≤ (X:ℝ)-1 := Real.log_le_sub_one_of_pos (by positivity)
    exact_mod_cast (show (N:ℝ) ≤ X by linarith only [hl,hNL])
  refine ⟨X,H,hNX,hH,?_⟩
  have hmain : K*X*(H:ℝ)^2 < L^4 * W 1 := by
    have hterm : K*H < L*c := by
      have hkb : K/c ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) N]
      have hlt := (mul_le_mul_of_nonneg_right hkb (Nat.cast_nonneg H)).trans_lt hs
      rw [div_mul_eq_mul_div] at hlt
      exact (div_lt_iff₀ hc).mp hlt
    linarith only [mul_lt_mul_of_pos_right hterm (by positivity : 0 < (X:ℝ)*H),
      mul_le_mul_of_nonneg_left hlo hL.le]
  have hprefix : W 1 ≤ H*(N:ℝ) + W N := by
    calc
      W 1 ≤ ∑ d ∈ Icc 1 H, ((N:ℝ) + (T N d).card) := by
        refine sum_le_sum (fun d _ => ?_)
        have hsub : T 1 d ⊆ range N ∪ T N d := by
          intro p hp
          obtain ⟨hpx,hprime⟩ := mem_filter.mp hp
          rcases lt_or_ge p N with hlt | hge
          · exact mem_union_left _ (mem_range.mpr hlt)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hge,(mem_Icc.mp hpx).2⟩,hprime⟩)
        have hu := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_range] at hu
        exact_mod_cast hu
      _ = _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,show (Icc 1 H).card = H by rw [Nat.card_Icc]; omega]
  have hlog4 : L^4 ≤ 256*(X:ℝ) := by
    have hlog := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) X)
      (by norm_num : 0 < ((4:ℕ):ℝ)⁻¹)
    refine (pow_le_pow_left₀ hL.le hlog 4).trans_eq ?_
    rw [div_pow,Real.rpow_inv_natCast_pow (Nat.cast_nonneg X) (by decide)]
    norm_num
    ring
  have hcost : L^4 * (H*N : ℝ) ≤ 256*(N:ℝ)*X*(H:ℝ)^2 := by
    have hsq : (H:ℝ) ≤ (H:ℝ)^2 := by nlinarith only [hh]
    linarith only [mul_le_mul_of_nonneg_right hlog4 (by positivity : 0 ≤ (H:ℝ)*N),
      mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 256*(N:ℝ)*X)]
  change C*X*(H:ℝ)^2 < L^4 * W N
  unfold K at hmain
  linarith only [hmain, hcost, mul_le_mul_of_nonneg_left hprefix (pow_nonneg hL.le 4)]

theorem main : H1 → H2 → type_of% @Erdos141.erdos_141.variants.infinite_three := by
  intro h1 h2 hfin
  obtain ⟨M,hbound⟩ := bounded_starts hfin
  obtain ⟨C,hC,X₀,hupper⟩ := count_obstructed h2
  let N := M + X₀ + 1
  obtain ⟨X,H,hX,_,hlower⟩ := h1 C hC N
  have hX₀ : X₀ ≤ X := by unfold N at hX; omega
  let T := fun d : ℕ => (Icc N X).filter fun p =>
    p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime
  refine (not_lt_of_ge (hupper X H hX₀ T ?_)) hlower
  intro d hd p hp
  obtain ⟨hpNX,hp0,hp1,hp2⟩ := mem_filter.mp hp
  obtain ⟨hNp,hpX⟩ := mem_Icc.mp hpNX
  refine ⟨hpX,hp0,hp1,hp2,?_⟩
  by_contra hnone
  have hM : p ≤ M := by
    apply hbound p d (mem_Icc.mp hd).1 hp0 hp1 hp2
    · intro m hlo hhi hprime
      exact hnone ⟨m,hlo,by omega,hhi.ne,hprime⟩
    · intro m hlo hhi hprime
      exact hnone ⟨m,by omega,hhi,hlo.ne',hprime⟩
  unfold N at hNp
  omega

end OMA.R_Erdos141_erdos_141_variants_infinite_three_R3
