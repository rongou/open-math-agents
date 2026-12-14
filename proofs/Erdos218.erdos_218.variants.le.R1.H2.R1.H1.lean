import OMAReductions.R_Erdos218_erdos_218_variants_le_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cccb3f62da3b3637c46d42bf4bfba32bb75502ad/proofs/Erdos218.erdos_218.variants.le.R1.H2.lean (author @MBimrose)
-- The merged parent proof below is copied verbatim; its `OMA.solution` is renamed `OMA.rootSolution_Erdos218_le_R1_H2`.

/-! A quantitative sieve estimate for nearly equal adjacent prime gaps.
The Selberg sieve infrastructure is adapted from PrimeNumberTheoremAnd main,
commit 471f10c8164d59ed782680c5cd5d884e632e43c9.
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve
Copyright 2023 Arend Mellendijk; released under Apache-2.0.
The arithmetic and prime-gap estimates below are developed for this proof. -/

noncomputable section

section H2Part0

namespace PrimeGapSieve

def UniformTripleBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (a : ℝ) ≤ Real.log (X : ℝ) ^ 2 →
      (b : ℝ) ≤ Real.log (X : ℝ) ^ 2 →
      (((Finset.range X).filter fun m =>
        m.Prime ∧ (m + a).Prime ∧ (m + a + b).Prime).card : ℝ) ≤
        C * X * (1 + Real.log (Real.log (X : ℝ))) ^ 3 / Real.log (X : ℝ) ^ 3

end PrimeGapSieve

end H2Part0

section H2Part1

open Finset

namespace PrimeTripleResidues

def value (a b n : ℕ) : ℕ := n * (n + a) * (n + a + b)

def Roots (d a b : ℕ) :=
  {x : ZMod d // x * (x + (a : ZMod d)) * (x + a + b) = 0}

noncomputable def rho (a b : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun d => if d = 0 then 0 else Nat.card (Roots d a b), by simp⟩

noncomputable def rootsEquivMul (a b m n : ℕ) (h : m.Coprime n) :
    Roots (m * n) a b ≃ Roots m a b × Roots n a b := by
  let e := ZMod.chineseRemainder h
  apply Equiv.trans (e.toEquiv.subtypeEquiv ?_) Equiv.subtypeProdEquivProd
  intro x
  change x * (x + (a : ZMod (m * n))) * (x + a + b) = 0 ↔ _
  rw [← e.map_eq_zero_iff]
  simp [map_mul, map_add, map_natCast, Prod.ext_iff]

theorem rho_mul (a b m n : ℕ) (h : m.Coprime n) :
    rho a b (m * n) = rho a b m * rho a b n := by
  by_cases hm : m = 0
  · subst m
    simp [rho]
  by_cases hn : n = 0
  · subst n
    simp [rho]
  simp only [rho, ArithmeticFunction.coe_mk, if_neg hm, if_neg hn,
    if_neg (mul_ne_zero hm hn)]
  rw [Nat.card_congr (rootsEquivMul a b m n h), Nat.card_prod]

theorem rho_one (a b : ℕ) : rho a b 1 = 1 := by
  change Nat.card (Roots 1 a b) = 1
  let e : Roots 1 a b ≃ ZMod 1 := Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _
  rw [Nat.card_congr e, Nat.card_zmod]

theorem rho_isMultiplicative (a b : ℕ) : (rho a b).IsMultiplicative :=
  ⟨rho_one a b, fun h => rho_mul a b _ _ h⟩

theorem rho_prime (a b p : ℕ) (hp : p.Prime)
    (ha : ¬p ∣ a) (hb : ¬p ∣ b) (hab : ¬p ∣ a + b) :
    rho a b p = 3 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have haZ : (a : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using ha
  have hbZ : (b : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hb
  have habZ : (a : ZMod p) + b ≠ 0 := by
    simpa [← Nat.cast_add, ZMod.natCast_eq_zero_iff] using hab
  have heq : (univ.filter fun x : ZMod p => x * (x + a) * (x + a + b) = 0) =
      {0, -(a : ZMod p), -((a : ZMod p) + b)} := by
    ext x
    simp [mul_eq_zero, add_assoc, add_eq_zero_iff_eq_neg, or_assoc]
  simp only [rho, ArithmeticFunction.coe_mk, if_neg hp.ne_zero, Roots,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [heq]
  have hn : -(a : ZMod p) ≠ -((a : ZMod p) + b) := by
    intro h
    have : (a : ZMod p) = a + b := neg_injective h
    exact hbZ (by linear_combination -this)
  have h12 : -(a : ZMod p) ∉ ({-((a : ZMod p) + b)} : Finset (ZMod p)) := by
    simpa only [mem_singleton] using hn
  have h01 : (0 : ZMod p) ∉ ({-(a : ZMod p), -((a : ZMod p) + b)} : Finset (ZMod p)) := by
    simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h
      exact haZ (neg_eq_zero.mp h.symm)
    · intro h
      exact habZ (neg_eq_zero.mp h.symm)
  rw [card_insert_of_notMem h01, card_insert_of_notMem h12, card_singleton]

theorem rho_squarefree (a b d : ℕ) (hd : Squarefree d)
    (hcop : d.Coprime (a * b * (a + b))) :
    rho a b d = 3 ^ ArithmeticFunction.cardFactors d := by
  rw [← (rho_isMultiplicative a b).prod_primeFactors hd]
  have hpval : ∀ p ∈ d.primeFactors, rho a b p = 3 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hn : ¬ p ∣ a * b * (a + b) :=
      hprime.coprime_iff_not_dvd.mp (hcop.of_dvd_left hpd)
    apply rho_prime a b p hprime
    · intro ha
      exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) (a + b))
    · intro hb
      exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb a) (a + b))
    · intro hab
      exact hn (dvd_mul_of_dvd_right hab (a * b))
  rw [prod_congr rfl hpval, prod_const]
  congr 1
  rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
    ((Nat.squarefree_iff_nodup_primeFactorsList hd.ne_zero).mp hd)]
  rfl

noncomputable def rootResidues (a b d : ℕ) : Finset ℕ :=
  (range d).filter fun r => d ∣ value a b r

theorem rho_eq_card (a b d : ℕ) : rho a b d = (rootResidues a b d).card := by
  classical
  by_cases hd : d = 0
  · subst d
    simp [rho, rootResidues]
  letI : NeZero d := ⟨hd⟩
  simp only [rho, ArithmeticFunction.coe_mk, if_neg hd, Roots,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  apply Finset.card_bij (fun (r : ℕ) _ => (r : ZMod d))
  · intro r hr
    simp only [rootResidues, mem_filter, mem_range] at hr
    simp only [mem_filter, mem_univ, true_and]
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
    exact hr.2
  · intro r hr t ht hrt
    have hrlt := (mem_range.mp (mem_filter.mp hr).1)
    have htlt := (mem_range.mp (mem_filter.mp ht).1)
    have hm : r % d = t % d := (ZMod.natCast_eq_natCast_iff r t d).mp hrt
    simpa only [Nat.mod_eq_of_lt hrlt, Nat.mod_eq_of_lt htlt] using hm
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [rootResidues, mem_filter, mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff (value a b x.val) d]
    simpa only [value, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
      using (mem_filter.mp hx).2

noncomputable def multipleCount (a b d X : ℕ) : ℕ :=
  ((range X).filter fun n => d ∣ value a b n).card

theorem mod_mem_rootResidues (a b d n : ℕ) (hd : 0 < d) :
    n % d ∈ rootResidues a b d ↔ d ∣ value a b n := by
  simp only [rootResidues, mem_filter, mem_range, Nat.mod_lt n hd, true_and,
    Nat.dvd_iff_mod_eq_zero]
  simp [value, Nat.mul_mod, Nat.add_mod]

theorem multipleCount_eq_sum (a b d X : ℕ) (hd : 0 < d) :
    multipleCount a b d X =
      ∑ r ∈ rootResidues a b d, ((range X).filter fun n => n % d = r).card := by
  rw [sum_card_fiberwise_eq_card_filter]
  unfold multipleCount
  congr 1
  ext n
  simp only [mem_filter, mod_mem_rootResidues a b d n hd]

theorem multipleCount_div_bounds (a b d X : ℕ) (hd : 0 < d) :
    rho a b d * (X / d) ≤ multipleCount a b d X ∧
    multipleCount a b d X ≤ rho a b d * (X / d + 1) := by
  rw [rho_eq_card, multipleCount_eq_sum a b d X hd]
  have hfib (r : ℕ) (hr : r ∈ rootResidues a b d) :
      ((range X).filter fun n => n % d = r).card =
        X / d + if r < X % d then 1 else 0 := by
    have hrlt : r < d := mem_range.mp (mem_filter.mp hr).1
    simpa only [Nat.count_eq_card_filter_range, Nat.ModEq, Nat.mod_eq_of_lt hrlt]
      using (Nat.count_modEq_card (b := X) hd r)
  constructor
  · calc
      (rootResidues a b d).card * (X / d) =
          ∑ _r ∈ rootResidues a b d, X / d := by simp
      _ ≤ _ := sum_le_sum fun r hr => by rw [hfib r hr]; omega
  · calc
      _ ≤ ∑ _r ∈ rootResidues a b d, (X / d + 1) :=
        sum_le_sum fun r hr => by rw [hfib r hr]; split <;> omega
      _ = _ := by simp

theorem multipleCount_remainder (a b d X : ℕ) (hd : 0 < d) :
    |(multipleCount a b d X : ℝ) - (X : ℝ) * rho a b d / d| ≤ rho a b d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrho : (0 : ℝ) ≤ rho a b d := Nat.cast_nonneg _
  have hlo : (rho a b d : ℝ) * (X / d : ℕ) ≤ multipleCount a b d X := by
    exact_mod_cast (multipleCount_div_bounds a b d X hd).1
  have hhi : (multipleCount a b d X : ℝ) ≤ (rho a b d : ℝ) * ((X / d : ℕ) + 1) := by
    exact_mod_cast (multipleCount_div_bounds a b d X hd).2
  have heq : (X : ℝ) = (d : ℝ) * (X / d : ℕ) + (X % d : ℕ) := by
    exact_mod_cast (Nat.div_add_mod X d).symm
  have hrem : ((X % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt X hd
  have hrem0 : (0 : ℝ) ≤ (X % d : ℕ) := Nat.cast_nonneg _
  have hqlo : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d :=
    (le_div_iff₀ hdR).mpr (by nlinarith)
  have hqhi : (X : ℝ) / d ≤ ((X / d : ℕ) : ℝ) + 1 :=
    (div_le_iff₀ hdR).mpr (by nlinarith)
  have hlmul := mul_le_mul_of_nonneg_left hqlo hrho
  have humul := mul_le_mul_of_nonneg_left hqhi hrho
  have hswap : (X : ℝ) * rho a b d / d = rho a b d * ((X : ℝ) / d) := by ring
  rw [hswap, abs_le]
  constructor <;> nlinarith

theorem rho_le (a b d : ℕ) : rho a b d ≤ d := by
  rw [rho_eq_card]
  exact (card_filter_le _ _).trans_eq (card_range d)

theorem multipleCount_remainder_le_modulus (a b d X : ℕ) (hd : 0 < d) :
    |(multipleCount a b d X : ℝ) - (X : ℝ) * rho a b d / d| ≤ d := by
  exact (multipleCount_remainder a b d X hd).trans (by exact_mod_cast rho_le a b d)

theorem value_strictMono (a b : ℕ) : StrictMono (value a b) := by
  intro n m hnm
  dsimp only [value]
  have hm : 0 < m := Nat.zero_le n |>.trans_lt hnm
  have hma : 0 < m + a := by omega
  have h01 : n * (n + a) < m * (m + a) := by
    calc
      n * (n + a) ≤ n * (m + a) := Nat.mul_le_mul_left _ (by omega)
      _ < m * (m + a) := Nat.mul_lt_mul_of_pos_right hnm hma
  calc
    n * (n + a) * (n + a + b) ≤ n * (n + a) * (m + a + b) :=
      Nat.mul_le_mul_left _ (by omega)
    _ < m * (m + a) * (m + a + b) := Nat.mul_lt_mul_of_pos_right h01 (by omega)

end PrimeTripleResidues

end H2Part1

section H2Part2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Omega

namespace PrimeGapSieve

noncomputable def tripleWeight : ArithmeticFunction ℝ :=
  ⟨fun n => (3 : ℝ) ^ Ω n / n, by simp⟩

theorem tripleWeight_apply (n : ℕ) :
    tripleWeight n = (3 : ℝ) ^ Ω n / n := rfl

theorem tripleWeight_one : tripleWeight 1 = 1 := by
  simp [tripleWeight_apply]

theorem tripleWeight_nonneg (n : ℕ) : 0 ≤ tripleWeight n := by
  rw [tripleWeight_apply]
  positivity

theorem tripleWeight_mul (m n : ℕ) :
    tripleWeight (m * n) = tripleWeight m * tripleWeight n := by
  by_cases hm : m = 0
  · subst m; simp
  by_cases hn : n = 0
  · subst n; simp
  simp only [tripleWeight_apply, cardFactors_mul hm hn, pow_add, Nat.cast_mul]
  ring

theorem tripleWeight_mult : tripleWeight.IsMultiplicative :=
  ⟨tripleWeight_one, fun _ => tripleWeight_mul _ _⟩

theorem tripleWeight_prime {p : ℕ} (hp : p.Prime) : tripleWeight p = 3 / p := by
  simp [tripleWeight_apply, cardFactors_apply_prime hp]

def tripleDivisor : ArithmeticFunction ℕ := ζ ^ 3

theorem tripleDivisor_mult : tripleDivisor.IsMultiplicative := by
  exact isMultiplicative_zeta.pow

theorem tripleDivisor_prime_pow {p k : ℕ} (hp : p.Prime) :
    tripleDivisor (p ^ k) = ∑ i ∈ range (k + 1), (i + 1) := by
  unfold tripleDivisor
  rw [pow_succ, pow_two, mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro i hi
  rw [show (ζ * ζ : ArithmeticFunction ℕ) = sigma 0 by
    simpa only [pow_zero_eq_zeta] using (zeta_mul_pow_eq_sigma (k := 0))]
  exact sigma_zero_apply_prime_pow hp

theorem add_two_le_two_mul_pow_three (k : ℕ) : k + 2 ≤ 2 * 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k hk =>
    rw [pow_succ]
    have hpos : 0 < 3 ^ k := by positivity
    omega

theorem triangular_le_pow_three (k : ℕ) :
    (∑ i ∈ range (k + 1), (i + 1)) ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [sum_range_succ, pow_succ]
    have h := add_two_le_two_mul_pow_three k
    omega

theorem tripleDivisor_le (n : ℕ) : tripleDivisor n ≤ 3 ^ Ω n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simpa [tripleDivisor_mult.map_one] using Nat.le_refl 1
  | prime_pow p k hp hk =>
    rw [tripleDivisor_prime_pow hp, cardFactors_apply_prime_pow hp]
    exact triangular_le_pow_three k
  | coprime a b ha hb hab ih_a ih_b =>
    rw [tripleDivisor_mult.map_mul_of_coprime hab,
      cardFactors_mul (by omega) (by omega), pow_add]
    exact Nat.mul_le_mul ih_a ih_b

theorem triplePower_le_sq (n : ℕ) (hn : n ≠ 0) :
    3 ^ Ω n ≤ n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact False.elim (hn rfl)
  | one => norm_num
  | prime_pow p k hp hk =>
    rw [cardFactors_apply_prime_pow hp]
    calc
      3 ^ k ≤ (p ^ 2) ^ k := Nat.pow_le_pow_left (by nlinarith [hp.two_le]) _
      _ = (p ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  | coprime a b ha hb hab ih_a ih_b =>
    rw [cardFactors_mul (by omega) (by omega), pow_add, mul_pow]
    exact Nat.mul_le_mul (ih_a (by omega)) (ih_b (by omega))

end PrimeGapSieve

end H2Part2

section H2Part3

noncomputable section

section FlatAuxResults

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace ArithmeticFunction.IsMultiplicative

variable {R : Type*}

end ArithmeticFunction.IsMultiplicative

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

theorem conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

theorem div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, Nat.div_mul_cancel hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact Nat.div_mul_cancel hdl

end Aux

end FlatAuxResults

section FlatBasic

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

def selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - s.nu p))

theorem selbergTerms_apply (d : ℕ) :
    (selbergTerms s) d = s.nu d * ∏ p ∈ d.primeFactors, 1/(1 - s.nu p) := by
  unfold selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply h]

section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

def IsLowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

structure LowerBoundSieve where mk ::
  μMinus : ℕ → ℝ
  hμMinus : IsLowerMoebius μMinus

instance lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end UpperBoundSieve

section SieveLemmas

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 < (selbergTerms s) l := by
  rw [selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ s.prodPrimes := (Nat.dvd_of_mem_primeFactors hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (selbergTerms s) := by
  unfold selbergTerms
  arith_mult

theorem one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : s.nu l ≠ 0) : 1 / (selbergTerms s) l = ∑ d ∈ l.divisors, (μ <| l / d) * (s.nu d)⁻¹ :=
  by
  rw [selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl]
  rw [mul_sum]
  apply symm
  rw [← Nat.sum_divisorsAntidiagonal' fun d e : ℕ => ↑(μ d) * (s.nu e)⁻¹]
  rw [Nat.sum_divisorsAntidiagonal fun d e : ℕ => ↑(μ d) * (s.nu e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←div_mult_of_dvd_squarefree s.nu s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  revert hnu_nonzero; contrapose
  exact multiplicative_zero_of_zero_dvd s.nu s.nu_mult hl hd_dvd

theorem nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    (s.nu d)⁻¹ = ∑ l ∈ divisors s.prodPrimes, if l ∣ d then 1 / (selbergTerms s) l else 0 := by
  apply symm
  rw [←sum_filter, Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on {n | n ∣ s.prodPrimes} (fun _ _ => Nat.dvd_trans)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * (s.nu y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (_root_.ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)

theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (selbergTerms s) l else 0) = (selbergTerms s) d * (s.nu d)⁻¹ := by
  calc
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (selbergTerms s) l else 0) =
        ∑ l ∈ divisors s.prodPrimes, if l ∣ d then (selbergTerms s) (d / l) else 0 := by
      rw [← sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← Nat.sum_divisorsAntidiagonal fun x _ => (selbergTerms s) x,
        Nat.sum_divisorsAntidiagonal' fun x _ => (selbergTerms s) x, sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = (selbergTerms s) d * ∑ l ∈ divisors s.prodPrimes, if l ∣ d then 1 / (selbergTerms s) l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← div_mult_of_dvd_squarefree (selbergTerms s) (selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply _root_.ne_of_gt; rw [mem_divisors] at hl; apply selbergTerms_pos; exact hl.left
    _ = (selbergTerms s) d * (s.nu d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]

theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

def lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| lambdaSquared weights := by
  dsimp [IsUpperMoebius, lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, Nat.lcm_dvd_iff]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

theorem lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
        s.nu d1 * w d1 * s.nu d2 * w d2 * (s.nu (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, lambdaSquared]
  trans (∑ d ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * s.nu d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
          if d = d1.lcm d2 then w d1 * w d2 * s.nu d else 0)
  · apply conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ s.prodPrimes :=
    Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors s.prodPrimes) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine _root_.ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact Nat.gcd_dvd_left d1 d2
  · exact dvd_of_mem_divisors hd1

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (selbergTerms s) l * (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2 :=
  by
  rw [lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes, (∑ l ∈ divisors s.prodPrimes,
          if l ∣ d1.gcd d2 then 1 / (selbergTerms s) l * (s.nu d1 * w d1) * (s.nu d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ s.prodPrimes := Trans.trans (Nat.gcd_dvd_left d1 d2) (dvd_of_mem_divisors hd1)
    rw [nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
        if l ∣ Nat.gcd d1 d2 then 1 / selbergTerms s l * (s.nu d1 * w d1) * (s.nu d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring

end LambdaSquared

end SelbergSieve

end FlatBasic

section FlatSelberg

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then (selbergTerms s.toBoundingSieve) l else 0

theorem selbergBoundingSum_pos :
    0 < s.selbergBoundingSum := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : s.selbergBoundingSum ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ s.selbergBoundingSum := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * (selbergTerms s.toBoundingSieve) d * μ d * s.selbergBoundingSum⁻¹ *
      ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (selbergTerms s.toBoundingSieve) m else 0
  else 0

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    s.selbergWeights d = 0 := by
  rw [selbergWeights, if_neg hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ s.level) :
    s.selbergWeights d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ s.selbergWeights d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * (selbergTerms s.toBoundingSieve) d * s.selbergBoundingSum⁻¹ * ∑ m ∈ divisors s.prodPrimes,
          if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then (selbergTerms s.toBoundingSieve) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

theorem sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * s.selbergWeights d =
      s.selbergBoundingSum⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then (selbergTerms s.toBoundingSieve) l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]
  
  apply symm
  rw [sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans ((s.nu d)⁻¹ * (s.nu d) * (selbergTerms s.toBoundingSieve) d * μ d / s.selbergBoundingSum * (selbergTerms s.toBoundingSieve) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) =
      if l ^ 2 ≤ s.level then (selbergTerms s.toBoundingSieve) l * μ l * s.selbergBoundingSum⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then (selbergTerms s.toBoundingSieve) k * s.selbergBoundingSum⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (selbergTerms s.toBoundingSieve) k * s.selbergBoundingSum⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ s.level then (selbergTerms s.toBoundingSieve) l * μ l * s.selbergBoundingSum⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then (selbergTerms s.toBoundingSieve) l * μ l * s.selbergBoundingSum⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared s.selbergWeights

theorem weight_one_of_selberg : s.selbergWeights 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ s.level) : s.selbergMuPlus d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ s.level _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨s.selbergMuPlus, upperMoebius_of_lambda_sq s.selbergWeights (s.weight_one_of_selberg)⟩

theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) s.selbergMuPlus =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (selbergTerms s.toBoundingSieve) l *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) s.selbergMuPlus = s.selbergBoundingSum⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then (selbergTerms s.toBoundingSieve) l * (s.selbergBoundingSum⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(selbergTerms s.toBoundingSieve) l * (selbergTerms s.toBoundingSieve) l * (selbergTerms s.toBoundingSieve) l * (μ l:ℝ)^2  * (s.selbergBoundingSum⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

theorem eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private theorem _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
    (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    s.selbergBoundingSum ≥ s.selbergWeights d * ↑(μ d) * s.selbergBoundingSum := by
  calc
  _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then (selbergTerms s.toBoundingSieve) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            (selbergTerms s.toBoundingSieve) k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then (selbergTerms s.toBoundingSieve) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
          then (selbergTerms s.toBoundingSieve) k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (selbergTerms s.toBoundingSieve) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans (s.selbergBoundingSum * s.selbergBoundingSum⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * (selbergTerms s.toBoundingSieve) d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
      Coprime m d then (selbergTerms s.toBoundingSieve) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |s.selbergWeights d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*s.selbergBoundingSum ≥ s.selbergWeights d * ↑(μ d) * s.selbergBoundingSum := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : s.selbergWeights d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]

theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |s.selbergMuPlus n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      exact (mul_le_of_le_one_left (abs_nonneg <| s.selbergWeights d2) (s.selberg_bound_weights d1)).trans
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) s.selbergMuPlus ≤
      ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |s.toBoundingSieve.rem d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| s.toBoundingSieve.rem d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      s.totalMass / s.selbergBoundingSum +
        ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |s.toBoundingSieve.rem d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve

end FlatSelberg

section FlatSelbergBounds

open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

namespace Sieve

theorem prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

def CompletelyMultiplicative (f : ArithmeticFunction ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b

namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta : CompletelyMultiplicative ζ := by
  unfold CompletelyMultiplicative
  simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
    mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
    true_and, ← ite_or, or_comm, implies_true]

theorem pmul (f g : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pmul f g) := by
  constructor
  · rw [pmul_apply, hf.1, hg.1, mul_one]
  intro a b
  simp_rw [pmul_apply, hf.2, hg.2]; ring

theorem isMultiplicative {f : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f) :
    ArithmeticFunction.IsMultiplicative f :=
  ⟨hf.1, fun _ => hf.2 _ _⟩

theorem apply_pow (f : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f) (a n : ℕ) :
    f (a^n) = f a ^ n := by
  induction n with
  | zero => simp_rw [pow_zero, hf.1]
  | succ n' ih => simp_rw [pow_succ, hf.2, ih]

end CompletelyMultiplicative

theorem prod_factors_one_div_compMult_ge (M : ℕ) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (hf_nonneg : ∀ n, 0 ≤ f n) (d : ℕ) (hd : Squarefree d)
    (hf_size : ∀ n, n.Prime → n ∣ d → f n < 1) :
    f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
  calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
        conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
        rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
          ←Finset.prod_mul_distrib]
        simp_rw[one_div, div_eq_mul_inv]
  _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
    gcongr with p hp
    · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
    rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
      ← mul_div_mul_left (c := (-1 : ℝ)) (f p ^ (M + 1) - f p ^ 1)]
    · gcongr
      · apply hf_nonneg
      · linarith [hf_size p hp.1 hp.2]
      · rw [pow_one]
        have : 0 ≤ f p ^ (M + 1) := by
          apply pow_nonneg
          apply hf_nonneg
        linarith only [this]
      · linarith only
    · norm_num
    · apply ne_of_lt <| hf_size p hp.1 hp.2
    · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)

  _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
     simp_rw [hf.apply_pow]

theorem prod_factors_sum_pow_compMult (M : ℕ) (hM : M ≠ 0) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
    = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
  rw [Finset.prod_sum]
  let i : (a:_) → (ha : a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
    fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
  have hfact_i : ∀ a ha,
      ∀ p , Nat.factorization (i a ha) p = if hp : p ∈ d.primeFactors then a p hp else 0 := by
    intro a ha p
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp, Nat.factorization_prod, Finset.sum_apply',
        Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
      · ring
      · intro q _ hq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
        · push Not
          exact fun _ => hq
        · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
        · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
      · intro h
        exfalso
        exact h (Finset.mem_attach _ _)
      · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
          (List.mem_toFinset.mp q.2)))
    · rw [dif_neg hp]
      by_cases hpp : p.Prime
      swap
      · apply Nat.factorization_eq_zero_of_not_prime _ hpp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hp_dvd
      obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
      apply hp
      rw [Nat.mem_primeFactors]
      constructor
      · exact hpp
      refine ⟨?_, hd.ne_zero⟩
      trans q
      · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
      · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq

  have hi_ne_zero : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ≠ 0 := by
    intro a ha
    erw [Finset.prod_ne_zero_iff]
    exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
      (List.mem_toFinset.mp p.property)))
  have hi : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
    intro a ha
    rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
      (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finsupp.le_iff]; intro p _
      rw [hfact_i a ha]
      by_cases hp : p ∈ d.primeFactors
      · rw [dif_pos hp]
        rw [Nat.factorization_pow, Finsupp.smul_apply]
        simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
        trans (M • 1)
        · norm_num
          exact (ha p hp).2
        · gcongr
          rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
          rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
          exact hp.2
      · rw [dif_neg hp]; norm_num
    · apply pow_ne_zero _ hd.ne_zero
    · rw [Finsupp.le_iff]; intro p hp
      rw [Nat.support_factorization] at hp
      rw [hfact_i a ha]
      rw [dif_pos hp]
      trans 1
      · exact hd.natFactorization_le_one p
      simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
      exact (ha p hp).1

  have h : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
    intro a ha
    apply symm
    apply hf.isMultiplicative.map_prod
    intro x _ y _ hxy
    simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
    apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
    apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
    have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
    rw [Nat.Prime.coprime_iff_not_dvd hxp]
    rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
      (List.mem_toFinset.mp y.2)]
    exact fun hc => hxy (Subtype.ext hc)

  have i_inj : ∀ a ha b hb, i a ha = i b hb → a = b := by
    intro a ha b hb hiab
    apply_fun Nat.factorization at hiab
    ext p hp
    obtain hiabp := DFunLike.ext_iff.mp hiab p
    rw [hfact_i a ha, hfact_i b hb, dif_pos hp, dif_pos hp] at hiabp
    exact hiabp

  have i_surj : ∀ (b : ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
    intro b hb
    have h : (fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
      rw [Finset.mem_pi]; intro p hp
      rw [Finset.mem_Icc]
      rw [Finset.mem_filter] at hb
      have hb_ne_zero : b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
        · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
      · rw [Nat.mem_divisors] at hb
        trans Nat.factorization (d^M) p
        · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : d.factorization p ≤ 1 := by
          apply hd.natFactorization_le_one
        exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
    use (fun p _ => Nat.factorization b p)
    use h
    apply Nat.eq_of_factorization_eq
    · apply hi_ne_zero _ h
    · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
    intro p
    rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
    rw [Finset.mem_filter, Nat.mem_divisors] at hb
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp]
    · rw [dif_neg hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
      rw [Nat.mem_primeFactors] at hp
      left
      push Not at hp
      by_cases hpp : p.Prime
      · right; intro h
        apply absurd (hp hpp)
        push Not
        exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
      · left; exact hpp

  exact Finset.sum_bij i hi i_inj i_surj h

theorem prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply Finset.prod_primes_dvd _ h' h

theorem sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  refine Iff.mpr Real.sqrt_le_iff ?_
  constructor
  · linarith
  refine le_self_pow₀ hx ?right.h
  norm_num

theorem Nat.squarefree_dvd_pow (a b N : ℕ) (ha : Squarefree a) (hab : a ∣ b ^ N) : a ∣ b := by
  by_cases hN : N=0
  · rw [hN, pow_zero, Nat.dvd_one] at hab
    rw [hab]; simp
  rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
  exact hab

open ArithmeticFunction

end Sieve

end FlatSelbergBounds

end

end H2Part3

section H2Part4

open Finset BoundingSieve SelbergSieve ArithmeticFunction PrimeTripleResidues
open scoped BigOperators ArithmeticFunction.omega

namespace PrimeGapSieve

noncomputable def sievePrimes (a b : ℕ) (y : ℝ) : Finset ℕ :=
  (range (⌊y⌋₊ + 1)).filter fun p => p.Prime ∧ 3 < p ∧ ¬p ∣ a * b * (a + b)

noncomputable def sieveProduct (a b : ℕ) (y : ℝ) : ℕ :=
  ∏ p ∈ sievePrimes a b y, p

theorem prime_dvd_sieveProduct {a b p : ℕ} {y : ℝ} (hp : p.Prime) :
    p ∣ sieveProduct a b y ↔ p ∈ sievePrimes a b y := by
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h
    have hqprime : q.Prime := (mem_filter.mp hq).2.1
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
    simpa only [heq] using hq
  · intro h
    exact dvd_prod_of_mem _ h

theorem sieveProduct_squarefree (a b : ℕ) (y : ℝ) : Squarefree (sieveProduct a b y) := by
  apply Sieve.prodDistinctPrimes_squarefree
  intro p hp
  exact (mem_filter.mp hp).2.1

theorem prime_of_dvd_sieveProduct {a b p : ℕ} {y : ℝ} (hy : 0 ≤ y) (hp : p.Prime)
    (hpd : p ∣ sieveProduct a b y) :
    3 < p ∧ (p : ℝ) ≤ y ∧ ¬p ∣ a * b * (a + b) := by
  have hm := (prime_dvd_sieveProduct hp).mp hpd
  have hf := mem_filter.mp hm
  refine ⟨hf.2.2.1, ?_, hf.2.2.2⟩
  have hpfl : p ≤ ⌊y⌋₊ := Nat.le_of_lt_succ (mem_range.mp hf.1)
  exact (Nat.cast_le.mpr hpfl).trans (Nat.floor_le hy)

noncomputable def tripleSieve (a b X : ℕ) (y : ℝ) (hy : 1 ≤ y) : SelbergSieve where
  support := (range X).image (value a b)
  prodPrimes := sieveProduct a b y
  prodPrimes_squarefree := sieveProduct_squarefree a b y
  weights := fun _ => 1
  weights_nonneg := fun _ => by norm_num
  totalMass := X
  nu := tripleWeight
  nu_mult := tripleWeight_mult
  nu_pos_of_prime := by
    intro p hp _
    rw [tripleWeight_prime hp]
    exact div_pos (by norm_num) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hpd
    rw [tripleWeight_prime hp]
    have ht := (prime_of_dvd_sieveProduct (by linarith) hp hpd).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact (div_lt_one hp0).mpr (by exact_mod_cast ht)
  level := y
  one_le_level := hy

theorem tripleSieve_multSum (a b X d : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    BoundingSieve.multSum (s := (tripleSieve a b X y hy).toBoundingSieve) d =
      multipleCount a b d X := by
  classical
  change (∑ n ∈ (range X).image (value a b), if d ∣ n then (1 : ℝ) else 0) = _
  rw [sum_image]
  · rw [← sum_filter]
    simp [multipleCount]
  · exact fun _ _ _ _ h => (value_strictMono a b).injective h

theorem tripleSieve_siftedSum (a b X : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    BoundingSieve.siftedSum (s := (tripleSieve a b X y hy).toBoundingSieve) =
      (((range X).filter fun n => (sieveProduct a b y).Coprime (value a b n)).card : ℝ) := by
  classical
  change (∑ n ∈ (range X).image (value a b),
    if (sieveProduct a b y).Coprime n then (1 : ℝ) else 0) = _
  rw [sum_image]
  · rw [← sum_filter]
    simp
  · exact fun _ _ _ _ h => (value_strictMono a b).injective h

theorem tripleSieve_coprime (a b X d : ℕ) (y : ℝ) (hy : 1 ≤ y)
    (hd : d ∣ (tripleSieve a b X y hy).prodPrimes) : d.Coprime (a * b * (a + b)) := by
  apply Nat.coprime_of_dvd
  intro p hp hpd
  exact (prime_of_dvd_sieveProduct (by linarith) hp (hpd.trans hd)).2.2

theorem tripleSieve_rho (a b X d : ℕ) (y : ℝ) (hy : 1 ≤ y)
    (hd : d ∣ (tripleSieve a b X y hy).prodPrimes) :
    (rho a b d : ℝ) / d = tripleWeight d := by
  have hsq : Squarefree d :=
    Squarefree.squarefree_of_dvd hd (tripleSieve a b X y hy).prodPrimes_squarefree
  rw [rho_squarefree a b d hsq (tripleSieve_coprime a b X d y hy hd), tripleWeight_apply]
  norm_cast

theorem tripleSieve_rem (a b X d : ℕ) (y : ℝ) (hy : 1 ≤ y)
    (hd : d ∈ (tripleSieve a b X y hy).prodPrimes.divisors) :
    |BoundingSieve.rem (s := (tripleSieve a b X y hy).toBoundingSieve) d| ≤ d := by
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hrem := multipleCount_remainder_le_modulus a b d X hdpos
  rw [BoundingSieve.rem, tripleSieve_multSum]
  change |(multipleCount a b d X : ℝ) - tripleWeight d * X| ≤ d
  rw [← tripleSieve_rho a b X d y hy (Nat.dvd_of_mem_divisors hd)]
  convert hrem using 1 <;> congr 1 <;> ring

theorem primeTriple_coprime (a b m : ℕ) (y : ℝ) (hy : 1 ≤ y)
    (hm : m.Prime) (hma : (m + a).Prime) (hmab : (m + a + b).Prime)
    (hmy : y < m) :
    (sieveProduct a b y).Coprime (value a b m) := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpf
  have hpy : (p : ℝ) ≤ y :=
    (prime_of_dvd_sieveProduct (by linarith) hp hpd).2.1
  have hpm : p < m := by exact_mod_cast lt_of_le_of_lt hpy hmy
  have hdis : p ∣ m ∨ p ∣ m + a ∨ p ∣ m + a + b := by
    simpa only [value, hp.dvd_mul, or_assoc] using hpf
  rcases hdis with h | h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hp hm).mp h
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hp hma).mp h
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hp hmab).mp h
    omega

theorem primeTriples_le_sifted (a b X : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    (((range X).filter fun m => m.Prime ∧ (m + a).Prime ∧ (m + a + b).Prime).card : ℝ) ≤
      BoundingSieve.siftedSum (s := (tripleSieve a b X y hy).toBoundingSieve) + y + 1 := by
  classical
  rw [tripleSieve_siftedSum]
  let T := (range X).filter fun m => m.Prime ∧ (m + a).Prime ∧ (m + a + b).Prime
  let S := (range X).filter fun m => (sieveProduct a b y).Coprime (value a b m)
  have hsub : T ⊆ (range (⌊y⌋₊ + 1)) ∪ S := by
    intro m hm
    have hf := mem_filter.mp hm
    by_cases hmy : (m : ℝ) ≤ y
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hmy)))
    · apply mem_union_right
      exact mem_filter.mpr ⟨hf.1,
        primeTriple_coprime a b m y hy hf.2.1 hf.2.2.1 hf.2.2.2 (lt_of_not_ge hmy)⟩
  have hc : T.card ≤ ⌊y⌋₊ + 1 + S.card :=
    (card_le_card hsub).trans (by simpa only [card_range] using card_union_le (range (⌊y⌋₊ + 1)) S)
  have hcR : (T.card : ℝ) ≤ (⌊y⌋₊ : ℝ) + 1 + S.card := by exact_mod_cast hc
  have hfloor : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  change (T.card : ℝ) ≤ S.card + y + 1
  linarith

theorem primeTriples_le_selberg (a b X : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    let s := tripleSieve a b X y hy
    (((range X).filter fun m => m.Prime ∧ (m + a).Prime ∧ (m + a + b).Prime).card : ℝ) ≤
      (X : ℝ) / s.selbergBoundingSum +
        (∑ d ∈ s.prodPrimes.divisors,
          if (d : ℝ) ≤ y then
            (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
              |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0) + y + 1 := by
  let s := tripleSieve a b X y hy
  calc
    _ ≤ BoundingSieve.siftedSum (s := s.toBoundingSieve) + y + 1 :=
      primeTriples_le_sifted a b X y hy
    _ ≤ _ := by
      gcongr
      exact s.selberg_bound_simple

end PrimeGapSieve

end H2Part4

section H2Part5

open Finset BoundingSieve SelbergSieve ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace PrimeGapSieve

theorem crudeSieveError (s : SelbergSieve)
    (hr : ∀ d ∈ s.prodPrimes.divisors, |BoundingSieve.rem (s := s.toBoundingSieve) d| ≤ d) :
    (∑ d ∈ s.prodPrimes.divisors,
      if (d : ℝ) ≤ s.level then
        (3 : ℝ) ^ ω d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0) ≤
      (s.level + 1) ^ 4 := by
  classical
  rw [← sum_filter]
  let F : Finset ℕ := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ s.level)
  have hy : 0 ≤ s.level := le_trans (by norm_num) s.one_le_level
  have hF : F ⊆ range (⌊s.level⌋₊ + 1) := by
    intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hd).2))
  have hcard : (F.card : ℝ) ≤ s.level + 1 := by
    have hc : F.card ≤ ⌊s.level⌋₊ + 1 :=
      (card_le_card hF).trans_eq (card_range _)
    have hcR : (F.card : ℝ) ≤ (⌊s.level⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    exact hcR.trans (by gcongr; exact Nat.floor_le hy)
  calc
    _ ≤ ∑ _d ∈ F, s.level ^ 3 := by
      apply sum_le_sum
      intro d hd
      have hdF := mem_filter.mp hd
      have hdpos : d ≠ 0 := (Nat.pos_of_mem_divisors hdF.1).ne'
      have hdsq : Squarefree d :=
        Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hdF.1) s.prodPrimes_squarefree
      have hpowN : 3 ^ ω d ≤ d ^ 2 := by
        rw [(cardDistinctFactors_eq_cardFactors_iff_squarefree hdpos).mpr hdsq]
        exact triplePower_le_sq d hdpos
      have hpow : (3 : ℝ) ^ ω d ≤ (d : ℝ) ^ 2 := by exact_mod_cast hpowN
      calc
        _ ≤ (d : ℝ) ^ 2 * (d : ℝ) :=
          mul_le_mul hpow (hr d hdF.1) (abs_nonneg _) (sq_nonneg _)
        _ = (d : ℝ) ^ 3 := by ring
        _ ≤ s.level ^ 3 := by gcongr; exact hdF.2
    _ = (F.card : ℝ) * s.level ^ 3 := by simp
    _ ≤ (s.level + 1) * s.level ^ 3 :=
      mul_le_mul_of_nonneg_right hcard (pow_nonneg hy _)
    _ ≤ (s.level + 1) ^ 4 := by nlinarith [sq_nonneg s.level, pow_nonneg hy 3]

end PrimeGapSieve

end H2Part5

section H2Part6

open Finset
open scoped BigOperators

namespace PrimeGapSieve

noncomputable def coprimeHarmonic (D N : ℕ) : ℝ :=
  ∑ n ∈ range N, if D.Coprime n then (n : ℝ)⁻¹ else 0

theorem coprimeHarmonic_mono (D : ℕ) : Monotone (coprimeHarmonic D) := by
  intro N M hNM
  apply sum_le_sum_of_subset_of_nonneg (range_mono hNM)
  intro n hn hnN
  split <;> positivity

theorem coprime_block_lower (D k : ℕ) (hD : 2 ≤ D) :
    (D.totient : ℝ) / D * ((k + 1 : ℕ) : ℝ)⁻¹ ≤
      ∑ r ∈ range D, if D.Coprime (k * D + r) then ((k * D + r : ℕ) : ℝ)⁻¹ else 0 := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have heq (r : ℕ) : D.Coprime (k * D + r) ↔ D.Coprime r := by
    simpa only [Nat.add_comm] using Nat.coprime_add_mul_right_right D r k
  simp only [heq]
  have hcard : (D.totient : ℝ) / D * ((k + 1 : ℕ) : ℝ)⁻¹ =
      ∑ r ∈ range D, if D.Coprime r then (((k + 1) * D : ℕ) : ℝ)⁻¹ else 0 := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime]
    rw [Nat.cast_mul, mul_inv]
    ring
  rw [hcard]
  apply sum_le_sum
  intro r hr
  by_cases hc : D.Coprime r
  · simp only [if_pos hc]
    have hr0 : 0 < r := by
      by_contra h
      have hrz : r = 0 := by omega
      have := hc
      simp [hrz] at this
      omega
    have hn0 : (0 : ℝ) < ((k * D + r : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < k * D + r by omega)
    apply inv_anti₀ hn0
    exact_mod_cast (show k * D + r ≤ (k + 1) * D by
      simp only [Nat.add_mul, Nat.one_mul]
      have := mem_range.mp hr
      omega)
  · simp only [if_neg hc, le_refl]

theorem coprimeHarmonic_mul_lower (D K : ℕ) (hD : 2 ≤ D) :
    (D.totient : ℝ) / D * (harmonic K : ℝ) ≤ coprimeHarmonic D (K * D) := by
  induction K with
  | zero => simp [coprimeHarmonic]
  | succ K ih =>
      have hb := coprime_block_lower D K hD
      rw [harmonic_succ]
      push_cast
      rw [mul_add]
      have hsum : coprimeHarmonic D ((K + 1) * D) =
          coprimeHarmonic D (K * D) +
          ∑ r ∈ range D, if D.Coprime (K * D + r) then
            ((K * D + r : ℕ) : ℝ)⁻¹ else 0 := by
        rw [coprimeHarmonic, Nat.add_mul, one_mul, sum_range_add]
        rfl
      rw [hsum]
      exact add_le_add ih (by simpa using hb)

theorem coprimeHarmonic_log_lower (D N : ℕ) (hD : 2 ≤ D) :
    (D.totient : ℝ) / D * Real.log ((N / D + 1 : ℕ) : ℝ) ≤
      coprimeHarmonic D N := by
  have hlog := log_add_one_le_harmonic (N / D)
  have hmul := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (D.totient : ℝ) / D by positivity)
  exact hmul.trans ((coprimeHarmonic_mul_lower D (N / D) hD).trans
    (coprimeHarmonic_mono D (Nat.div_mul_le_self N D)))

end PrimeGapSieve

end H2Part6

section H2Part7

open Finset
open scoped BigOperators

namespace PrimeGapSieve

theorem prod_ratio_le_card_add_one (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, (p : ℝ) / (p - 1)) ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
      have ha : 2 ≤ a := hs a (mem_insert_self _ _)
      have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (mem_insert_of_mem hp)
      have ha' : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
      have hnot : a ∉ s := by
        intro h
        exact (lt_irrefl a) (hmax a h)
      have hc : s.card + 2 ≤ a := by
        have hsub : s ⊆ Ico 2 a := fun p hp => mem_Ico.mpr ⟨hs' p hp, hmax p hp⟩
        have h := card_le_card hsub
        simp only [Nat.card_Ico] at h
        omega
      rw [prod_insert hnot, card_insert_of_notMem hnot]
      push_cast
      calc
        (a : ℝ) / (a - 1) * (∏ p ∈ s, (p : ℝ) / (p - 1))
            ≤ (a : ℝ) / (a - 1) * ((s.card : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (ih hs') (div_nonneg (by positivity) (by linarith))
        _ ≤ (s.card : ℝ) + 1 + 1 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < a - 1)]
          have hc' : (s.card : ℝ) + 2 ≤ a := by exact_mod_cast hc
          nlinarith

theorem div_totient_le_card_primeFactors (D : ℕ) (hD : 0 < D) :
    (D : ℝ) / D.totient ≤ (D.primeFactors.card : ℝ) + 1 := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hp0 (p : ℕ) (hp : p ∈ D.primeFactors) : (0 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hp1 (p : ℕ) (hp : p ∈ D.primeFactors) : (1 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have heuler : (D.totient : ℝ) =
      D * ∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors D)
    push_cast at h
    exact h
  have hprod : (∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹)) ≠ 0 := by
    apply ne_of_gt
    apply prod_pos
    intro p hp
    have := inv_lt_one_of_one_lt₀ (hp1 p hp)
    linarith
  have hratio : (D : ℝ) / D.totient =
      ∏ p ∈ D.primeFactors, (p : ℝ) / (p - 1) := by
    rw [heuler]
    calc
      (D : ℝ) / (D * ∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹))
          = (∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ := by
            field_simp
      _ = ∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by rw [prod_inv_distrib]
      _ = ∏ p ∈ D.primeFactors, (p : ℝ) / (p - 1) := by
        apply prod_congr rfl
        intro p hp
        have hpz := (hp0 p hp).ne'
        have hpz' : (p : ℝ) - 1 ≠ 0 := by linarith [hp1 p hp]
        field_simp
  rw [hratio]
  exact prod_ratio_le_card_add_one _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le

theorem card_primeFactors_le_log (D : ℕ) (hD : 0 < D) :
    (D.primeFactors.card : ℝ) ≤ Real.log D / Real.log 2 := by
  have hpow : 2 ^ D.primeFactors.card ≤ D := by
    calc
      2 ^ D.primeFactors.card ≤ ∏ p ∈ D.primeFactors, p :=
        pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ D := Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
  have hpow' : (2 : ℝ) ^ D.primeFactors.card ≤ D := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ D.primeFactors.card) hpow'
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

theorem div_totient_le_log (D : ℕ) (hD : 0 < D) :
    (D : ℝ) / D.totient ≤ Real.log D / Real.log 2 + 1 := by
  have h₁ := div_totient_le_card_primeFactors D hD
  have h₂ := card_primeFactors_le_log D hD
  linarith

end PrimeGapSieve

end H2Part7

section H2Part8

open Finset ArithmeticFunction
open scoped BigOperators

namespace PrimeGapSieve

noncomputable def coprimeWeighted (D : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if D.Coprime n then f n / (n : ℝ) else 0, by simp⟩

theorem coprimeWeighted_apply (D n : ℕ) (f : ArithmeticFunction ℝ) :
    coprimeWeighted D f n = if D.Coprime n then f n / (n : ℝ) else 0 := rfl

theorem coprimeWeighted_mul (D : ℕ) (f g : ArithmeticFunction ℝ) :
    coprimeWeighted D (f * g) = coprimeWeighted D f * coprimeWeighted D g := by
  ext n
  rw [coprimeWeighted_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  by_cases hc : D.Coprime n
  · rw [if_pos hc, sum_div]
    apply sum_congr rfl
    intro x hx
    obtain ⟨hxmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hcx : D.Coprime x.1 ∧ D.Coprime x.2 :=
      Nat.coprime_mul_iff_right.mp (by simpa only [hxmul] using hc)
    rw [coprimeWeighted_apply, coprimeWeighted_apply, if_pos hcx.1, if_pos hcx.2]
    rw [← hxmul, Nat.cast_mul, div_mul_div_comm]
  · rw [if_neg hc]
    symm
    apply sum_eq_zero
    intro x hx
    obtain ⟨hxmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    rw [coprimeWeighted_apply, coprimeWeighted_apply]
    by_cases h₁ : D.Coprime x.1 <;> by_cases h₂ : D.Coprime x.2
    · exfalso
      exact hc (by simpa only [hxmul] using Nat.coprime_mul_iff_right.mpr ⟨h₁, h₂⟩)
    all_goals simp [h₁, h₂]

theorem coprimeWeighted_zeta_apply (D n : ℕ) :
    coprimeWeighted D (zeta : ArithmeticFunction ℝ) n =
      if D.Coprime n then (n : ℝ)⁻¹ else 0 := by
  by_cases hn : n = 0
  · simp [hn, coprimeWeighted_apply]
  · simp [coprimeWeighted_apply, ArithmeticFunction.zeta_apply, hn]

theorem arithmetic_nonneg_mul (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) : ∀ n, 0 ≤ (f * g) n := by
  intro n
  rw [ArithmeticFunction.mul_apply]
  exact sum_nonneg fun x hx => mul_nonneg (hf x.1) (hg x.2)

theorem partialSum_mul_le_convolution (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (∑ n ∈ Ioc 0 A, f n) * (∑ n ∈ Ioc 0 B, g n) ≤
      ∑ n ∈ Ioc 0 (A * B), (f * g) n := by
  rw [sum_Ioc_mul_eq_sum_prod_filter]
  have heq : (∑ n ∈ Ioc 0 A, f n) * (∑ n ∈ Ioc 0 B, g n) =
      ∑ x ∈ Ioc 0 A ×ˢ Ioc 0 B, f x.1 * g x.2 := by
    simp only [sum_product, sum_mul, mul_sum]
    exact sum_comm
  rw [heq]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨ha, hb⟩ := mem_product.mp hx
    obtain ⟨ha0, haA⟩ := mem_Ioc.mp ha
    obtain ⟨hb0, hbB⟩ := mem_Ioc.mp hb
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨ha0, ?_⟩, mem_Ioc.mpr ⟨hb0, ?_⟩⟩,
      Nat.mul_le_mul haA hbB⟩ <;> nlinarith
  · intro x hx hx'
    exact mul_nonneg (hf x.1) (hg x.2)

theorem partialSum_cube_le_convolution (f : ArithmeticFunction ℝ)
    (hf : ∀ n, 0 ≤ f n) (K : ℕ) (hK : 1 ≤ K) :
    (∑ n ∈ Ioc 0 K, f n) ^ 3 ≤ ∑ n ∈ Ioc 0 (K ^ 3), (f ^ 3) n := by
  have h₁ := partialSum_mul_le_convolution f f hf hf K K hK hK
  have h₂ := partialSum_mul_le_convolution (f * f) f (arithmetic_nonneg_mul f f hf hf)
    hf (K * K) K (by nlinarith) hK
  have hs : 0 ≤ ∑ n ∈ Ioc 0 K, f n := sum_nonneg fun n hn => hf n
  have h := (mul_le_mul_of_nonneg_right h₁ hs).trans h₂
  simpa only [pow_succ, pow_zero, one_mul] using h

theorem coprimeWeighted_cube (D : ℕ) (f : ArithmeticFunction ℝ) :
    coprimeWeighted D (f ^ 3) = (coprimeWeighted D f) ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul]
  rw [coprimeWeighted_mul, coprimeWeighted_mul]

theorem coprime_reciprocal_cube_le (D K : ℕ) (hK : 1 ≤ K) :
    (∑ n ∈ Ioc 0 K, if D.Coprime n then (n : ℝ)⁻¹ else 0) ^ 3 ≤
      ∑ n ∈ Ioc 0 (K ^ 3),
        if D.Coprime n then ((zeta : ArithmeticFunction ℝ) ^ 3) n / (n : ℝ) else 0 := by
  have hf : ∀ n, 0 ≤ coprimeWeighted D (zeta : ArithmeticFunction ℝ) n := by
    intro n
    rw [coprimeWeighted_zeta_apply]
    split <;> positivity
  have h := partialSum_cube_le_convolution (coprimeWeighted D (zeta : ArithmeticFunction ℝ)) hf K hK
  simp only [coprimeWeighted_zeta_apply] at h
  rw [← coprimeWeighted_cube] at h
  simpa only [coprimeWeighted_apply] using h

end PrimeGapSieve

end H2Part8

section H2Part9

open Finset
open scoped BigOperators

namespace PrimeGapSieve

theorem coprimeHarmonic_eq_Ioc (D K : ℕ) :
    coprimeHarmonic D (K + 1) =
      ∑ n ∈ Ioc 0 K, if D.Coprime n then (n : ℝ)⁻¹ else 0 := by
  have hs : range (K + 1) = insert 0 (Ioc 0 K) := by
    ext n
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [coprimeHarmonic, hs, sum_insert (by simp)]
  simp

theorem coprime_reciprocal_log_lower (D K : ℕ) (hD : 2 ≤ D) (hDK : D ≤ K) :
    Real.log ((K : ℝ) / D) / (Real.log D / Real.log 2 + 1) ≤
      ∑ n ∈ Ioc 0 K, if D.Coprime n then (n : ℝ)⁻¹ else 0 := by
  have hDpos : 0 < D := by omega
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hKpos : 0 < K := by omega
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hphi : (0 : ℝ) < D.totient := by exact_mod_cast (Nat.totient_pos.mpr hDpos)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log D / Real.log 2 + 1 := by positivity
  have hratio := div_totient_le_log D hDpos
  have hinv : 1 / (Real.log D / Real.log 2 + 1) ≤ (D.totient : ℝ) / D := by
    apply (div_le_div_iff₀ hL hDreal).mpr
    have hratio' := (div_le_iff₀ hphi).mp hratio
    nlinarith
  have hdiv1 : 1 ≤ (K : ℝ) / D := (le_div_iff₀ hDreal).mpr (by
    simpa using (show (D : ℝ) ≤ K by exact_mod_cast hDK))
  have hlogK : 0 ≤ Real.log ((K : ℝ) / D) := Real.log_nonneg hdiv1
  have hdivnat : K < (K / D + 1) * D :=
    (Nat.div_lt_iff_lt_mul hDpos).mp (Nat.lt_succ_self (K / D))
  have hdivreal : (K : ℝ) / D ≤ ((K / D + 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ hDreal).mpr
    exact_mod_cast hdivnat.le
  have hlog := Real.log_le_log (div_pos hKreal hDreal) hdivreal
  have hbase := coprimeHarmonic_log_lower D K hD
  have hmono := coprimeHarmonic_mono D (Nat.le_succ K)
  rw [coprimeHarmonic_eq_Ioc] at hmono
  calc
    Real.log ((K : ℝ) / D) / (Real.log D / Real.log 2 + 1)
        = (1 / (Real.log D / Real.log 2 + 1)) * Real.log ((K : ℝ) / D) := by ring
    _ ≤ ((D.totient : ℝ) / D) * Real.log ((K : ℝ) / D) :=
      mul_le_mul_of_nonneg_right hinv hlogK
    _ ≤ ((D.totient : ℝ) / D) * Real.log ((K / D + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ coprimeHarmonic D K := hbase
    _ ≤ _ := hmono

end PrimeGapSieve

end H2Part9

section H2Part10

open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

namespace Sieve

theorem selbergBoundingSum_ge_sum_supported (s : SelbergSieve)
  (hnu : CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n) (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1):
    s.selbergBoundingSum ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    obtain ⟨hm, hmP⟩ := Finset.mem_filter.mp hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · exact hmP p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi

end Sieve

end H2Part10

section H2Part11

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Omega

namespace PrimeGapSieve

theorem tripleDivisor_real (n : ℕ) :
    ((zeta : ArithmeticFunction ℝ) ^ 3) n = (tripleDivisor n : ℝ) := by
  unfold tripleDivisor
  have h : (((zeta ^ 3 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) =
      (zeta : ArithmeticFunction ℝ) ^ 3 := by
    simp only [pow_succ, pow_zero, ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_one]
  exact (congrArg (fun f : ArithmeticFunction ℝ => f n) h).symm

theorem tripleDivisor_real_div_le (n : ℕ) :
    ((zeta : ArithmeticFunction ℝ) ^ 3) n / (n : ℝ) ≤ tripleWeight n := by
  rw [tripleDivisor_real, tripleWeight_apply]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast tripleDivisor_le n

theorem coprime_reciprocal_cube_le_weight (D K : ℕ) (hK : 1 ≤ K) :
    (∑ n ∈ Ioc 0 K, if D.Coprime n then (n : ℝ)⁻¹ else 0) ^ 3 ≤
      ∑ n ∈ (Ioc 0 (K ^ 3)).filter (D.Coprime ·), tripleWeight n := by
  have h := coprime_reciprocal_cube_le D K hK
  apply h.trans
  rw [sum_filter]
  apply sum_le_sum
  intro n hn
  by_cases hc : D.Coprime n
  · simp only [if_pos hc]
    exact tripleDivisor_real_div_le n
  · simp only [if_neg hc, le_refl]

theorem selberg_denominator_cube_lower (s : SelbergSieve) (D K : ℕ)
    (hD : 2 ≤ D) (hDK : D ≤ K)
    (hlevel : K ^ 3 ≤ Nat.floor (Real.sqrt s.level))
    (hnu : s.nu = tripleWeight)
    (hP : ∀ p : ℕ, p.Prime → p ≤ K ^ 3 → ¬ p ∣ D → p ∣ s.prodPrimes) :
    (Real.log ((K : ℝ) / D) / (Real.log D / Real.log 2 + 1)) ^ 3 ≤
      s.selbergBoundingSum := by
  classical
  have hK : 1 ≤ K := by omega
  have hlower := coprime_reciprocal_log_lower D K hD hDK
  have hlog : 0 ≤ Real.log ((K : ℝ) / D) / (Real.log D / Real.log 2 + 1) := by
    have hDreal : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hd : 1 ≤ (K : ℝ) / D := (le_div_iff₀ hDreal).mpr (by
      simpa using (show (D : ℝ) ≤ K by exact_mod_cast hDK))
    have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply div_nonneg (Real.log_nonneg hd)
    positivity
  have hcube := pow_le_pow_left₀ hlog hlower 3
  have hsum := coprime_reciprocal_cube_le_weight D K hK
  have hsup := Sieve.selbergBoundingSum_ge_sum_supported s
    (by rw [hnu]; exact ⟨tripleWeight_one, tripleWeight_mul⟩)
    (by rw [hnu]; exact tripleWeight_nonneg)
    (fun p hp hpd => s.nu_lt_one_of_prime p hp hpd)
  rw [hnu] at hsup
  apply (hcube.trans hsum).trans
  apply le_trans _ hsup
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hn, hc⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnK⟩ := mem_Ioc.mp hn
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨hn0, hnK.trans hlevel⟩, ?_⟩
    intro p hp hpn
    apply hP p hp ((Nat.le_of_dvd hn0 hpn).trans hnK)
    exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hpn).symm
  · intro n hn hn'
    exact tripleWeight_nonneg n

end PrimeGapSieve

end H2Part11

section H2Part12

namespace PrimeGapSieve

noncomputable def sieveK (X : ℝ) : ℕ := Nat.floor (X ^ (1 / 60 : ℝ))

theorem sieveK_pow_le (X : ℝ) (hX : 0 ≤ X) (m : ℕ) :
    (sieveK X : ℝ) ^ m ≤ X ^ ((m : ℝ) / 60) := by
  have hroot : 0 ≤ X ^ (1 / 60 : ℝ) := Real.rpow_nonneg hX _
  calc
    (sieveK X : ℝ) ^ m ≤ (X ^ (1 / 60 : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) (Nat.floor_le hroot) m
    _ = X ^ ((m : ℝ) / 60) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
      congr 1
      ring

theorem cube_le_floor_sqrt_sixth (K : ℕ) :
    K ^ 3 ≤ Nat.floor (Real.sqrt ((K : ℝ) ^ 6)) := by
  apply Nat.le_floor
  rw [show (K : ℝ) ^ 6 = ((K : ℝ) ^ 3) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  norm_cast

theorem sieveK_log_lower (X : ℝ) (D : ℕ)
    (hX : 0 < X) (hlarge : 240 * Real.log 2 ≤ Real.log X)
    (hD : 2 ≤ D) (hDX : (D : ℝ) ≤ X ^ (1 / 120 : ℝ)) :
    D ≤ sieveK X ∧ Real.log X / 240 ≤ Real.log ((sieveK X : ℝ) / D) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrootpos : 0 < X ^ (1 / 60 : ℝ) := Real.rpow_pos_of_pos hX _
  have hroot2 : 2 ≤ X ^ (1 / 60 : ℝ) := by
    apply (Real.log_le_log_iff (by norm_num) hrootpos).mp
    rw [Real.log_rpow hX]
    linarith
  have hkhalf : X ^ (1 / 60 : ℝ) / 2 ≤ (sieveK X : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (X ^ (1 / 60 : ℝ))
    change X ^ (1 / 60 : ℝ) < (sieveK X : ℝ) + 1 at hfloor
    linarith
  have hkpos : (0 : ℝ) < sieveK X := lt_of_lt_of_le (by positivity) hkhalf
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hlogK := Real.log_le_log (by positivity : 0 < X ^ (1 / 60 : ℝ) / 2) hkhalf
  rw [Real.log_div hrootpos.ne' (by norm_num), Real.log_rpow hX] at hlogK
  have hlogD := Real.log_le_log hDpos hDX
  rw [Real.log_rpow hX] at hlogD
  have hdifference : Real.log X / 240 ≤ Real.log (sieveK X : ℝ) - Real.log D := by
    linarith
  constructor
  · have hlogDK : Real.log D ≤ Real.log (sieveK X : ℝ) := by linarith
    exact_mod_cast (Real.log_le_log_iff hDpos hkpos).mp hlogDK
  · rwa [Real.log_div hkpos.ne' hDpos.ne']

theorem sieveK_twenty_fourth_le (X : ℝ) (hX : 0 ≤ X) :
    (sieveK X : ℝ) ^ 24 ≤ X ^ (2 / 5 : ℝ) := by
  convert sieveK_pow_le X hX 24 using 1 <;> norm_num

end PrimeGapSieve

end H2Part12

section H2Part13

namespace PrimeGapSieve

theorem selberg_denominator_X_lower (s : SelbergSieve) (X : ℝ) (D : ℕ)
    (hX : 0 < X) (hlarge : 240 * Real.log 2 ≤ Real.log X)
    (hD : 2 ≤ D) (hDX : (D : ℝ) ≤ X ^ (1 / 120 : ℝ))
    (hlevel : s.level = (sieveK X : ℝ) ^ 6)
    (hnu : s.nu = tripleWeight)
    (hP : ∀ p : ℕ, p.Prime → p ≤ (sieveK X) ^ 3 → ¬ p ∣ D → p ∣ s.prodPrimes) :
    (Real.log X / (240 * (Real.log D / Real.log 2 + 1))) ^ 3 ≤
      s.selbergBoundingSum := by
  have hK := sieveK_log_lower X D hX hlarge hD hDX
  have hG := selberg_denominator_cube_lower s D (sieveK X) hD hK.1
    (by rw [hlevel]; exact cube_le_floor_sqrt_sixth _) hnu hP
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log D / Real.log 2 + 1 := by positivity
  have hlogX : 0 ≤ Real.log X := by linarith
  have hdiv := div_le_div_of_nonneg_right hK.2 hL.le
  rw [div_div] at hdiv
  exact (pow_le_pow_left₀ (by positivity) hdiv 3).trans hG

theorem selberg_main_X_upper (s : SelbergSieve) (X : ℝ) (D : ℕ)
    (hX : 0 < X) (hlarge : 240 * Real.log 2 ≤ Real.log X)
    (hD : 2 ≤ D) (hDX : (D : ℝ) ≤ X ^ (1 / 120 : ℝ))
    (hlevel : s.level = (sieveK X : ℝ) ^ 6)
    (hnu : s.nu = tripleWeight)
    (hP : ∀ p : ℕ, p.Prime → p ≤ (sieveK X) ^ 3 → ¬ p ∣ D → p ∣ s.prodPrimes) :
    X / s.selbergBoundingSum ≤
      240 ^ 3 * X * (Real.log D / Real.log 2 + 1) ^ 3 / (Real.log X) ^ 3 := by
  have hG := selberg_denominator_X_lower s X D hX hlarge hD hDX hlevel hnu hP
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log D / Real.log 2 + 1 := by positivity
  have hlogX : 0 < Real.log X := by linarith
  have hA : 0 < (Real.log X / (240 * (Real.log D / Real.log 2 + 1))) ^ 3 := by positivity
  calc
    X / s.selbergBoundingSum ≤
        X / (Real.log X / (240 * (Real.log D / Real.log 2 + 1))) ^ 3 := by
      exact div_le_div_of_nonneg_left hX.le hA hG
    _ = 240 ^ 3 * X * (Real.log D / Real.log 2 + 1) ^ 3 / (Real.log X) ^ 3 := by
      field_simp

end PrimeGapSieve

end H2Part13

section H2Part14

open Finset BoundingSieve SelbergSieve PrimeTripleResidues

namespace PrimeGapSieve

theorem primeTriples_le_selberg_crude (a b X : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    (((range X).filter fun m => m.Prime ∧ (m + a).Prime ∧ (m + a + b).Prime).card : ℝ) ≤
      (X : ℝ) / (tripleSieve a b X y hy).selbergBoundingSum + (y + 1) ^ 4 + y + 1 := by
  have hbase := primeTriples_le_selberg a b X y hy
  have herr := crudeSieveError (tripleSieve a b X y hy)
    (fun d hd => tripleSieve_rem a b X d y hy hd)
  exact hbase.trans (by gcongr; exact herr)

theorem tripleSieve_covers (a b X K : ℕ) (hK : 1 ≤ K)
    (hy : 1 ≤ (K : ℝ) ^ 6) (p : ℕ) (hp : p.Prime)
    (hpK : p ≤ K ^ 3) (hpD : ¬p ∣ 6 * a * b * (a + b)) :
    p ∣ (tripleSieve a b X ((K : ℝ) ^ 6) hy).prodPrimes := by
  apply (prime_dvd_sieveProduct hp).mpr
  have hp6 : ¬ p ∣ 6 := by
    intro h
    exact hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h a) b) (a + b))
  have hp3 : 3 < p := by
    by_contra h
    have hle : p ≤ 3 := by omega
    have hcases : p = 2 ∨ p = 3 := by
      have htwo := hp.two_le
      omega
    rcases hcases with rfl | rfl <;> norm_num at hp6
  have hpbad : ¬p ∣ a * b * (a + b) := by
    intro h
    apply hpD
    simpa only [Nat.mul_assoc] using dvd_mul_of_dvd_right h 6
  have hpow : K ^ 3 ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpr : (p : ℝ) ≤ (K : ℝ) ^ 6 := by exact_mod_cast hpK.trans hpow
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpr)), hp, hp3, hpbad⟩

theorem primeTriples_finite_bound (a b X : ℕ)
    (hX : 0 < X) (hlarge : 240 * Real.log 2 ≤ Real.log (X : ℝ))
    (hD : 2 ≤ 6 * a * b * (a + b))
    (hDX : ((6 * a * b * (a + b) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 120 : ℝ)) :
    (((range X).filter fun m => m.Prime ∧ (m + a).Prime ∧ (m + a + b).Prime).card : ℝ) ≤
      240 ^ 3 * X * (Real.log (6 * a * b * (a + b) : ℕ) / Real.log 2 + 1) ^ 3 /
        (Real.log (X : ℝ)) ^ 3 +
      ((sieveK (X : ℝ) : ℝ) ^ 6 + 1) ^ 4 + (sieveK (X : ℝ) : ℝ) ^ 6 + 1 := by
  let D : ℕ := 6 * a * b * (a + b)
  let K : ℕ := sieveK (X : ℝ)
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hDK : D ≤ K := (sieveK_log_lower X D hXR hlarge hD hDX).1
  have hK : 1 ≤ K := by omega
  have hy : 1 ≤ (K : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hK)
  let s := tripleSieve a b X ((K : ℝ) ^ 6) hy
  have hP : ∀ p : ℕ, p.Prime → p ≤ K ^ 3 → ¬p ∣ D → p ∣ s.prodPrimes := by
    intro p hp hpK hpD
    exact tripleSieve_covers a b X K hK hy p hp hpK hpD
  have hmain := selberg_main_X_upper s X D hXR hlarge hD hDX rfl rfl hP
  have hbase := primeTriples_le_selberg_crude a b X ((K : ℝ) ^ 6) hy
  exact hbase.trans (by gcongr)

theorem primeTriples_log_bound (X a b : ℕ)
    (hX : (0 : ℝ) < X) (hlarge : 240 * Real.log 2 ≤ Real.log (X : ℝ))
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hDX : ((6 * a * b * (a + b) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 120 : ℝ)) :
    (((range X).filter fun m => m.Prime ∧ (m + a).Prime ∧ (m + a + b).Prime).card : ℝ) ≤
      240 ^ 3 * X * (Real.log (6 * a * b * (a + b) : ℕ) / Real.log 2 + 1) ^ 3 /
        (Real.log (X : ℝ)) ^ 3 +
      ((sieveK (X : ℝ) : ℝ) ^ 6 + 1) ^ 4 + (sieveK (X : ℝ) : ℝ) ^ 6 + 1 := by
  have hprod : 1 ≤ a * b * (a + b) := by
    have hab : 1 ≤ a * b := by nlinarith
    have hsum : 1 ≤ a + b := by omega
    nlinarith
  have hD : 2 ≤ 6 * a * b * (a + b) := by
    have hlargeProd : 2 ≤ 6 * (a * b * (a + b)) := by omega
    simpa only [Nat.mul_assoc] using hlargeProd
  exact primeTriples_finite_bound a b X (by exact_mod_cast hX) hlarge hD hDX

end PrimeGapSieve

end H2Part14

section H2Part15

open Filter Asymptotics
open scoped Topology

namespace PrimeGapSieve

theorem discriminant_le (x : ℝ) (a b : ℕ)
    (ha : (a : ℝ) ≤ Real.log x ^ 2) (hb : (b : ℝ) ≤ Real.log x ^ 2) :
    (6 * a * b * (a + b) : ℕ) ≤ (12 : ℝ) * Real.log x ^ 6 := by
  push_cast
  calc
    (6 : ℝ) * a * b * (a + b) ≤
      6 * (Real.log x ^ 2) * (Real.log x ^ 2) * (Real.log x ^ 2 + Real.log x ^ 2) := by
        gcongr
    _ = _ := by ring

theorem discriminant_log_denominator (x : ℝ) (a b : ℕ)
    (ha0 : 1 ≤ a) (hb0 : 1 ≤ b) (hx : 1 ≤ Real.log x)
    (ha : (a : ℝ) ≤ Real.log x ^ 2) (hb : (b : ℝ) ≤ Real.log x ^ 2) :
    Real.log (6 * a * b * (a + b) : ℕ) / Real.log 2 + 1 ≤
      24 * (1 + Real.log (Real.log x)) := by
  let D := 6 * a * b * (a + b)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hL : 0 < Real.log x := by linarith
  have hL2 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hx
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have h2pos : 0 < Real.log 2 := by linarith
  have h12 : Real.log 12 ≤ 11 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
    norm_num at h ⊢
    exact h
  have hlog := Real.log_le_log hD0 (discriminant_le x a b ha hb)
  rw [Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) (pow_ne_zero 6 hL.ne'),
    Real.log_pow] at hlog
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hratio : Real.log D / Real.log 2 ≤ 2 * Real.log D := by
    apply (div_le_iff₀ h2pos).mpr
    nlinarith
  change Real.log D / Real.log 2 + 1 ≤ _
  change Real.log D ≤ _ at hlog
  norm_num at hlog
  nlinarith

theorem eventually_discriminant_cutoff :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ,
      (a : ℝ) ≤ Real.log (X : ℝ) ^ 2 →
      (b : ℝ) ≤ Real.log (X : ℝ) ^ 2 →
      ((6 * a * b * (a + b) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 120 : ℝ) := by
  have hsmall : (fun x : ℝ => Real.log x ^ 6) =o[atTop]
      (fun x : ℝ => x ^ (1 / 120 : ℝ)) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 120))
  have hb := hsmall.bound (by norm_num : (0 : ℝ) < 1 / 12)
  have hreal : ∀ᶠ x : ℝ in atTop,
      12 * Real.log x ^ 6 ≤ x ^ (1 / 120 : ℝ) := by
    filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
    linarith
  have hnat := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hreal
  filter_upwards [hnat] with X hX
  intro a b ha hb
  exact (discriminant_le X a b ha hb).trans hX

end PrimeGapSieve

end H2Part15

section H2Part16

open Filter Asymptotics
open scoped Topology

namespace PrimeGapSieve

theorem sieve_error_le_rpow (X : ℝ) (hX : 1 ≤ X) :
    (((sieveK X : ℝ) ^ 6 + 1) ^ 4 + (sieveK X : ℝ) ^ 6 + 1) ≤
      18 * X ^ (2 / 5 : ℝ) := by
  have hk : (1 : ℝ) ≤ sieveK X := by
    exact_mod_cast (show 1 ≤ sieveK X from
      Nat.le_floor (by simpa only [Nat.cast_one] using
        Real.one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 1 / 60)))
  have hu : 1 ≤ (sieveK X : ℝ) ^ 6 := one_le_pow₀ hk
  have hle : (sieveK X : ℝ) ^ 6 + 1 ≤ 2 * (sieveK X : ℝ) ^ 6 := by linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (sieveK X : ℝ) ^ 6 + 1) hle 4
  have hpow2 : (sieveK X : ℝ) ^ 6 ≤ ((sieveK X : ℝ) ^ 6) ^ 4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hu (by norm_num : 1 ≤ 4))
  calc
    _ ≤ 18 * (sieveK X : ℝ) ^ 24 := by nlinarith [sq_nonneg ((sieveK X : ℝ) ^ 6)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sieveK_twenty_fourth_le X (by linarith)) (by norm_num)

theorem eventually_rpow_le_div_log_cube :
    ∀ᶠ x : ℝ in atTop, x ^ (2 / 5 : ℝ) ≤ x / Real.log x ^ 3 := by
  have hsmall : (fun x : ℝ => Real.log x ^ 3) =o[atTop]
      (fun x : ℝ => x ^ (3 / 5 : ℝ)) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 3 / 5))
  have hb := hsmall.bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hx
  apply (le_div_iff₀ (pow_pos hlog _)).mpr
  calc
    x ^ (2 / 5 : ℝ) * Real.log x ^ 3 ≤
        x ^ (2 / 5 : ℝ) * x ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

theorem eventually_sieve_error :
    ∀ᶠ X : ℕ in atTop,
      (((sieveK (X : ℝ) : ℝ) ^ 6 + 1) ^ 4 + (sieveK (X : ℝ) : ℝ) ^ 6 + 1) ≤
        18 * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  have hnat := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
    eventually_rpow_le_div_log_cube
  filter_upwards [hnat, eventually_ge_atTop (1 : ℕ)] with X hX hX1
  have h := sieve_error_le_rpow (X : ℝ) (by exact_mod_cast hX1)
  apply h.trans
  have hmul := mul_le_mul_of_nonneg_left hX (by norm_num : (0 : ℝ) ≤ 18)
  simpa only [mul_div_assoc] using hmul

end PrimeGapSieve

end H2Part16

section H2Part17

open Filter Finset
open scoped Topology

namespace PrimeGapSieve

theorem uniformTripleBound : UniformTripleBound := by
  refine ⟨240 ^ 3 * 24 ^ 3 + 18, by positivity, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (a : ℝ) ≤ Real.log (X : ℝ) ^ 2 → (b : ℝ) ≤ Real.log (X : ℝ) ^ 2 →
      (((range X).filter fun m => m.Prime ∧ (m + a).Prime ∧ (m + a + b).Prime).card : ℝ) ≤
        (240 ^ 3 * 24 ^ 3 + 18) * X * (1 + Real.log (Real.log (X : ℝ))) ^ 3 /
          Real.log (X : ℝ) ^ 3 := by
    filter_upwards [eventually_discriminant_cutoff, eventually_sieve_error,
      hlog.eventually_ge_atTop (max 1 (240 * Real.log 2)),
      eventually_ge_atTop (1 : ℕ)] with X hcut herr hlogX hX1
    intro a b ha0 hb0 ha hb
    have hX : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hL1 : 1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogX
    have hlarge : 240 * Real.log 2 ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlogX
    have hfin := primeTriples_log_bound X a b hX hlarge ha0 hb0 (hcut a b ha hb)
    have hdisc := discriminant_log_denominator (X : ℝ) a b ha0 hb0 hL1 ha hb
    have hD1 : (1 : ℝ) ≤ (6 * a * b * (a + b) : ℕ) := by
      have hpos : 0 < 6 * a * b * (a + b) := by positivity
      exact_mod_cast (show 1 ≤ 6 * a * b * (a + b) by omega)
    have hDlog : 0 ≤ Real.log (6 * a * b * (a + b) : ℕ) := Real.log_nonneg hD1
    have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hDden : 0 ≤ Real.log (6 * a * b * (a + b) : ℕ) / Real.log 2 + 1 := by positivity
    have hloglog : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hL1
    have hLogPos : 0 < Real.log (X : ℝ) := by linarith only [hL1]
    have hmain :
        240 ^ 3 * (X : ℝ) * (Real.log (6 * a * b * (a + b) : ℕ) / Real.log 2 + 1) ^ 3 /
          Real.log (X : ℝ) ^ 3 ≤
        240 ^ 3 * (X : ℝ) * (24 * (1 + Real.log (Real.log (X : ℝ)))) ^ 3 /
          Real.log (X : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (le_of_lt (pow_pos hLogPos _))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ hDden hdisc 3
    have hfactor : 1 ≤ (1 + Real.log (Real.log (X : ℝ))) ^ 3 := one_le_pow₀ (by linarith only [hloglog])
    have herror : 18 * (X : ℝ) / Real.log (X : ℝ) ^ 3 ≤
        18 * (X : ℝ) * (1 + Real.log (Real.log (X : ℝ))) ^ 3 / Real.log (X : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (le_of_lt (pow_pos hLogPos _))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfactor
        (by positivity : (0 : ℝ) ≤ 18 * X)
    calc
      _ ≤ 240 ^ 3 * (X : ℝ) * (Real.log (6 * a * b * (a + b) : ℕ) / Real.log 2 + 1) ^ 3 /
          Real.log (X : ℝ) ^ 3 + 18 * X / Real.log (X : ℝ) ^ 3 := by linarith only [hfin, herr]
      _ ≤ 240 ^ 3 * (X : ℝ) * (24 * (1 + Real.log (Real.log (X : ℝ)))) ^ 3 /
          Real.log (X : ℝ) ^ 3 +
          18 * (X : ℝ) * (1 + Real.log (Real.log (X : ℝ))) ^ 3 / Real.log (X : ℝ) ^ 3 :=
        add_le_add hmain herror
      _ = _ := by ring
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hevent
  exact ⟨X0, hX0⟩

end PrimeGapSieve

end H2Part17

section H2Part18

open Finset

namespace NearGapAudit

def gap (p : ℕ → ℕ) (n : ℕ) : ℕ := p (n + 1) - p n

theorem gap_add (p : ℕ → ℕ) (hp : StrictMono p) (n : ℕ) :
    p n + gap p n = p (n + 1) := by
  exact Nat.add_sub_of_le (hp.monotone (by omega))

theorem gap_pos (p : ℕ → ℕ) (hp : StrictMono p) (n : ℕ) : 0 < gap p n := by
  exact Nat.sub_pos_iff_lt.mpr (hp (by omega))

theorem sum_gaps (p : ℕ → ℕ) (hp : StrictMono p) (N : ℕ) :
    (∑ n ∈ range N, gap p n) + p 0 = p N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have := gap_add p hp N
    omega

theorem large_gap_count (p : ℕ → ℕ) (hp : StrictMono p) (N T : ℕ) :
    ((range N).filter (fun n => T < gap p n)).card ≤ p N / (T + 1) := by
  let L := (range N).filter (fun n => T < gap p n)
  have hm : L.card * (T + 1) ≤ ∑ n ∈ L, gap p n := by
    calc
      L.card * (T + 1) = ∑ _n ∈ L, (T + 1) := by simp
      _ ≤ ∑ n ∈ L, gap p n := by
        apply sum_le_sum
        intro n hn
        have ht : T < gap p n := (mem_filter.mp hn).2
        omega
  have hs : (∑ n ∈ L, gap p n) ≤ ∑ n ∈ range N, gap p n := by
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have ht := sum_gaps p hp N
  have hmul : L.card * (T + 1) ≤ p N := by omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul

def pairs (T W : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 T).biUnion fun a => (Icc (max 1 (a - W)) (a + W)).image fun b => (a, b)

theorem mem_pairs {T W a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haT : a ≤ T)
    (hab : a ≤ b + W) (hba : b ≤ a + W) : (a, b) ∈ pairs T W := by
  apply mem_biUnion.mpr
  refine ⟨a, mem_Icc.mpr ⟨ha, haT⟩, ?_⟩
  apply mem_image.mpr
  refine ⟨b, mem_Icc.mpr ⟨?_, hba⟩, rfl⟩
  omega

theorem pairs_card (T W : ℕ) : (pairs T W).card ≤ T * (2 * W + 1) := by
  calc
    (pairs T W).card ≤ ∑ a ∈ Icc 1 T,
        ((Icc (max 1 (a - W)) (a + W)).image fun b => (a, b)).card := card_biUnion_le
    _ ≤ ∑ _a ∈ Icc 1 T, (2 * W + 1) := by
      apply sum_le_sum
      intro a ha
      calc
        ((Icc (max 1 (a - W)) (a + W)).image fun b => (a, b)).card
            ≤ (Icc (max 1 (a - W)) (a + W)).card := card_image_le
        _ ≤ 2 * W + 1 := by
          rw [Nat.card_Icc]
          omega
    _ = T * (2 * W + 1) := by simp

def triples (P : ℕ → Prop) [DecidablePred P] (X a b : ℕ) : Finset ℕ :=
  (range X).filter fun m => P m ∧ P (m + a) ∧ P (m + a + b)

theorem large_gap_count_real (p : ℕ → ℕ) (hp : StrictMono p) (N T : ℕ) :
    (((range N).filter (fun n => T < gap p n)).card : ℝ) ≤
      (p N : ℝ) / (T + 1) := by
  have h := (Nat.le_div_iff_mul_le (show 0 < T + 1 by omega)).mp
    (large_gap_count p hp N T)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < T + 1)).mpr
  exact_mod_cast h

theorem short_gap_count_real (p : ℕ → ℕ) (hp : StrictMono p)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P (p n)) (N T W : ℕ) (B : ℝ)
    (hB0 : 0 ≤ B)
    (hB : ∀ a b, (a, b) ∈ pairs T W →
      ((triples P (p N) a b).card : ℝ) ≤ B) :
    (((range N).filter fun n => gap p n ≤ T ∧
      gap p n ≤ gap p (n + 1) + W ∧ gap p (n + 1) ≤ gap p n + W).card : ℝ)
        ≤ T * (2 * W + 1) * B := by
  let S := (range N).filter fun n => gap p n ≤ T ∧
    gap p n ≤ gap p (n + 1) + W ∧ gap p (n + 1) ≤ gap p n + W
  let f := fun n => (gap p n, gap p (n + 1))
  have hf : ∀ n ∈ S, f n ∈ pairs T W := by
    intro n hn
    rcases mem_filter.mp hn with ⟨_, hnT, hab, hba⟩
    exact mem_pairs (gap_pos p hp n) (gap_pos p hp (n + 1)) hnT hab hba
  have hsum : S.card = ∑ ab ∈ pairs T W, (S.filter fun n => f n = ab).card :=
    card_eq_sum_card_fiberwise hf
  have hfiber : ∀ ab ∈ pairs T W,
      ((S.filter fun n => f n = ab).card : ℝ) ≤ B := by
    rintro ⟨a, b⟩ hab
    apply le_trans _ (hB a b hab)
    have hc : (S.filter fun n => f n = (a, b)).card ≤ (triples P (p N) a b).card := by
      apply card_le_card_of_injOn p
      · intro n hn
        rcases mem_filter.mp hn with ⟨hnS, hfab⟩
        have hnN : n < N := mem_range.mp (mem_filter.mp hnS).1
        have ha : gap p n = a := congrArg Prod.fst hfab
        have hb : gap p (n + 1) = b := congrArg Prod.snd hfab
        have hpn : p n + a = p (n + 1) := by simpa [ha] using gap_add p hp n
        have hpn2 : p n + a + b = p (n + 2) := by
          rw [hpn]
          simpa [hb, Nat.add_assoc] using gap_add p hp (n + 1)
        exact mem_filter.mpr ⟨mem_range.mpr (hp hnN), hP n,
          by simpa [hpn] using hP (n + 1), by simpa [hpn2] using hP (n + 2)⟩
      · exact fun _ _ _ _ h => hp.injective h
    exact_mod_cast hc
  calc
    (S.card : ℝ) = ∑ ab ∈ pairs T W, ((S.filter fun n => f n = ab).card : ℝ) := by
      exact_mod_cast hsum
    _ ≤ ∑ _ab ∈ pairs T W, B := sum_le_sum hfiber
    _ = ((pairs T W).card : ℝ) * B := by simp
    _ ≤ (T * (2 * W + 1)) * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast pairs_card T W

theorem near_gap_count_real (p : ℕ → ℕ) (hp : StrictMono p)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P (p n)) (N T W : ℕ) (B : ℝ)
    (hB0 : 0 ≤ B)
    (hB : ∀ a b, (a, b) ∈ pairs T W →
      ((triples P (p N) a b).card : ℝ) ≤ B) :
    (((range N).filter fun n => gap p n ≤ gap p (n + 1) + W ∧
      gap p (n + 1) ≤ gap p n + W).card : ℝ)
        ≤ (p N : ℝ) / (T + 1) + T * (2 * W + 1) * B := by
  let L := (range N).filter fun n => T < gap p n
  let S := (range N).filter fun n => gap p n ≤ T ∧
    gap p n ≤ gap p (n + 1) + W ∧ gap p (n + 1) ≤ gap p n + W
  have hsub : ((range N).filter fun n => gap p n ≤ gap p (n + 1) + W ∧
      gap p (n + 1) ≤ gap p n + W) ⊆ L ∪ S := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnN, hab, hba⟩
    by_cases h : gap p n ≤ T
    · exact mem_union_right _ (mem_filter.mpr ⟨hnN, h, hab, hba⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnN, by omega⟩)
  have hc : (((range N).filter fun n => gap p n ≤ gap p (n + 1) + W ∧
      gap p (n + 1) ≤ gap p n + W).card : ℝ) ≤ (L.card : ℝ) + S.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  exact hc.trans (add_le_add (large_gap_count_real p hp N T)
    (short_gap_count_real p hp P hP N T W B hB0 hB))

end NearGapAudit

end H2Part18

section H2Part19

open Filter Finset
open scoped Topology BigOperators

namespace PrimeGapSieve

noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime n

theorem primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem primeAt_tendsto : Tendsto primeAt atTop atTop :=
  primeAt_strictMono.tendsto_atTop

theorem primeAt_real_tendsto : Tendsto (fun N => (primeAt N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp primeAt_tendsto

theorem primeCounting_primeAt (N : ℕ) : Nat.primeCounting (primeAt N) = N + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  simp only [primeAt, Nat.prime_nth_prime, if_pos]
  rw [← Nat.primeCounting', Nat.primeCounting'_nth_eq]

theorem primeAt_scale_bound : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ N : ℕ in atTop, (primeAt N : ℝ) ≤ K * N * Real.log (primeAt N : ℝ) := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  have ht : Tendsto (fun x : ℝ => Real.log (x + 1) / x) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    simpa [Function.comp_def, add_assoc] using h
  have he : ∀ᶠ x : ℝ in atTop, Real.log (x + 1) / x ≤ c / 2 :=
    (ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))).mono fun _ h => h.le
  refine ⟨4 / c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), primeAt_real_tendsto.eventually he] with N hN hs
  have hp2 : 2 ≤ primeAt N := (Nat.add_two_le_nth_prime N).trans' (by omega)
  have hp0 : (0 : ℝ) < primeAt N := by exact_mod_cast (show 0 < primeAt N by omega)
  have hl : 0 < Real.log (primeAt N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < primeAt N by omega))
  have hs' : Real.log ((primeAt N : ℝ) + 1) ≤ c / 2 * primeAt N :=
    (div_le_iff₀ hp0).mp hs
  have hp := Chebyshev.pi_ge (primeAt N)
  rw [primeCounting_primeAt] at hp
  push_cast at hp
  have hb := (div_le_iff₀ hl).mp hp
  change (primeAt N : ℝ) * c - Real.log ((primeAt N : ℝ) + 1) ≤
    ((N : ℝ) + 1) * Real.log (primeAt N : ℝ) at hb
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmul : (primeAt N : ℝ) * c ≤ 4 * N * Real.log (primeAt N : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hNr) hl.le]
  calc
    (primeAt N : ℝ) ≤ (4 * N * Real.log (primeAt N : ℝ)) / c :=
      (le_div_iff₀ hc).mpr hmul
    _ = 4 / c * N * Real.log (primeAt N : ℝ) := by ring

theorem log_polynomial_over_self :
    Tendsto (fun r : ℝ => (1 + 4 * Real.log r) ^ 3 / r) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h3 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have h := (((h0.add (h1.const_mul 12)).add (h2.const_mul 48)).add (h3.const_mul 64))
  convert h using 1
  · ext r
    simp only [one_mul, add_zero, pow_zero, pow_one]
    ring
  · norm_num

theorem cutoff_size (r : ℝ) (hr : 2 ≤ r) :
    (⌊r ^ 5⌋₊ : ℝ) ≤ r ^ 5 ∧
    r ^ 5 ≤ (⌊r ^ 5⌋₊ : ℝ) + 1 ∧
    (⌈r ^ 2⌉₊ : ℝ) ≤ r ^ 2 + 1 ∧
    2 * (⌈r ^ 2⌉₊ : ℝ) + 1 ≤ 5 * r ^ 2 ∧
    (⌊r ^ 5⌋₊ : ℝ) + (⌈r ^ 2⌉₊ : ℝ) ≤ r ^ 8 := by
  have hr0 : 0 ≤ r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hT := Nat.floor_le (show 0 ≤ r ^ 5 by positivity)
  have hT' := (Nat.lt_floor_add_one (r ^ 5)).le
  have hW := (Nat.ceil_lt_add_one (show 0 ≤ r ^ 2 by positivity)).le
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr1
  have hr3 : 2 ≤ r ^ 3 := hr.trans (le_self_pow₀ hr1 (by norm_num))
  have h25 : 2 * r ^ 2 ≤ r ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hr3 (show 0 ≤ r ^ 2 by positivity)
    nlinarith
  have h58 : 2 * r ^ 5 ≤ r ^ 8 := by
    have h := mul_le_mul_of_nonneg_right hr3 (show 0 ≤ r ^ 5 by positivity)
    nlinarith
  refine ⟨hT, hT', hW, ?_, ?_⟩
  · nlinarith
  · nlinarith

theorem pairs_bounds {T W a b : ℕ} (h : (a, b) ∈ NearGapAudit.pairs T W) :
    1 ≤ a ∧ a ≤ T ∧ 1 ≤ b ∧ b ≤ a + W := by
  rcases mem_biUnion.mp h with ⟨a', ha', hp⟩
  rcases mem_image.mp hp with ⟨b', hb', heq⟩
  rcases Prod.mk.inj heq with ⟨haeq, hbeq⟩
  subst a'
  subst b'
  have ha := mem_Icc.mp ha'
  have hb := mem_Icc.mp hb'
  exact ⟨ha.1, ha.2, (le_max_left _ _).trans hb.1, hb.2⟩

theorem normalize_count_bound (A X N K C Q r : ℝ) (T W : ℕ)
    (hr : 2 ≤ r) (hX0 : 0 ≤ X) (hN : 0 < N) (_hK : 0 ≤ K)
    (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hX : X ≤ K * N * r ^ 4)
    (hT : (T : ℝ) ≤ r ^ 5) (hT' : r ^ 5 ≤ (T : ℝ) + 1)
    (hW : 2 * (W : ℝ) + 1 ≤ 5 * r ^ 2)
    (hA : A ≤ X / (T + 1) + T * (2 * W + 1) * (C * X * Q / (r ^ 4) ^ 3)) :
    A / N ≤ K / r + 5 * K * C * Q / r := by
  have hr0 : 0 < r := by linarith
  have hpow : 0 < r ^ 5 := by positivity
  have hB : 0 ≤ C * X * Q / (r ^ 4) ^ 3 := by positivity
  have hdiv : X / (T + 1) ≤ X / r ^ 5 :=
    div_le_div_of_nonneg_left hX0 hpow hT'
  have hm : (T : ℝ) * (2 * W + 1) ≤ r ^ 5 * (5 * r ^ 2) := by
    exact mul_le_mul hT hW (by positivity) (by positivity)
  have hA' : A ≤ X / r ^ 5 + r ^ 5 * (5 * r ^ 2) * (C * X * Q / (r ^ 4) ^ 3) :=
    hA.trans (add_le_add hdiv (mul_le_mul_of_nonneg_right hm hB))
  have hX' : X / r ^ 5 + r ^ 5 * (5 * r ^ 2) * (C * X * Q / (r ^ 4) ^ 3) ≤
      (K * N * r ^ 4) / r ^ 5 +
        r ^ 5 * (5 * r ^ 2) * (C * (K * N * r ^ 4) * Q / (r ^ 4) ^ 3) := by
    gcongr
  have halgebra : (K * N * r ^ 4) / r ^ 5 +
        r ^ 5 * (5 * r ^ 2) * (C * (K * N * r ^ 4) * Q / (r ^ 4) ^ 3) =
      (K / r + 5 * K * C * Q / r) * N := by
    field_simp [hr0.ne']
  have htotal := hA'.trans hX'
  rw [halgebra] at htotal
  exact (div_le_iff₀ hN).mpr htotal

noncomputable def nearDensity (N : ℕ) : ℝ := by
  classical
  exact (((range N).filter fun n =>
    |(NearGapAudit.gap primeAt (n + 1) : ℝ) - NearGapAudit.gap primeAt n| ≤
      Real.sqrt (Real.log (N : ℝ))).card : ℝ) / N

theorem near_limit_of_tripleBound (htrip : UniformTripleBound) :
    Tendsto nearDensity atTop (𝓝 0) := by
  classical
  rcases htrip with ⟨C, hC, X0, htrip⟩
  rcases primeAt_scale_bound with ⟨K, hK, hscale⟩
  let r := fun N => Real.sqrt (Real.sqrt (Real.log (primeAt N : ℝ)))
  have hrTop : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp primeAt_real_tendsto))
  have hlogpos (N : ℕ) : 0 < Real.log (primeAt N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < primeAt N from lt_of_lt_of_le (by omega)
      (Nat.add_two_le_nth_prime N))
  have hr2 (N : ℕ) : r N ^ 2 = Real.sqrt (Real.log (primeAt N : ℝ)) := by
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 (N : ℕ) : r N ^ 4 = Real.log (primeAt N : ℝ) := by
    calc
      r N ^ 4 = (r N ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.log (primeAt N : ℝ))) ^ 2 := by rw [hr2]
      _ = Real.log (primeAt N : ℝ) := Real.sq_sqrt (hlogpos N).le
  have hRate : Tendsto (fun N => K * (r N)⁻¹ +
      (5 * K * C) * ((1 + 4 * Real.log (r N)) ^ 3 / r N)) atTop (𝓝 0) := by
    simpa using (hrTop.inv_tendsto_atTop.const_mul K).add
      ((log_polynomial_over_self.comp hrTop).const_mul (5 * K * C))
  have hupper : ∀ᶠ N : ℕ in atTop, nearDensity N ≤ K * (r N)⁻¹ +
      (5 * K * C) * ((1 + 4 * Real.log (r N)) ^ 3 / r N) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      primeAt_tendsto.eventually_ge_atTop X0, hrTop.eventually_ge_atTop 2, hscale]
      with N hN hX0 hr hs
    let T := ⌊r N ^ 5⌋₊
    let W := ⌈r N ^ 2⌉₊
    let Q := (1 + Real.log (Real.log (primeAt N : ℝ))) ^ 3
    let B := C * primeAt N * Q / (r N ^ 4) ^ 3
    have hcut := cutoff_size (r N) hr
    have hr1 : 1 ≤ r N := by linarith
    have hL1 : 1 ≤ Real.log (primeAt N : ℝ) := by
      rw [← hr4]
      exact one_le_pow₀ hr1
    have hQ : 0 ≤ Q := by
      have := Real.log_nonneg hL1
      dsimp [Q]
      positivity
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    have hB : ∀ a b, (a, b) ∈ NearGapAudit.pairs T W →
        ((NearGapAudit.triples Nat.Prime (primeAt N) a b).card : ℝ) ≤ B := by
      intro a b hab
      rcases pairs_bounds hab with ⟨ha1, haT, hb1, hba⟩
      have haT' : (a : ℝ) ≤ T := by exact_mod_cast haT
      have hba' : (b : ℝ) ≤ (a : ℝ) + W := by exact_mod_cast hba
      have hTw : (T : ℝ) + W ≤ r N ^ 8 := hcut.2.2.2.2
      have ha8 : (a : ℝ) ≤ r N ^ 8 := by
        have : (0 : ℝ) ≤ W := by positivity
        linarith
      have hb8 : (b : ℝ) ≤ r N ^ 8 := by linarith
      have heq : r N ^ 8 = Real.log (primeAt N : ℝ) ^ 2 := by
        rw [← hr4]
        ring
      rw [heq] at ha8 hb8
      have h := htrip (primeAt N) hX0 a b ha1 hb1 ha8 hb8
      simpa only [NearGapAudit.triples, B, Q, hr4] using h
    have hcount := NearGapAudit.near_gap_count_real primeAt primeAt_strictMono Nat.Prime
      (fun n => Nat.prime_nth_prime n) N T W B hB0 hB
    have hlogNX : Real.log (N : ℝ) ≤ Real.log (primeAt N : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast (show 0 < N by omega)
      · have hn : N + 2 ≤ primeAt N := Nat.add_two_le_nth_prime N
        exact_mod_cast (show N ≤ primeAt N by omega)
    have hwidth : Real.sqrt (Real.log (N : ℝ)) ≤ (W : ℝ) := by
      calc
        Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (primeAt N : ℝ)) :=
          Real.sqrt_le_sqrt hlogNX
        _ = r N ^ 2 := (hr2 N).symm
        _ ≤ W := Nat.le_ceil _
    have hsub : ((range N).filter fun n =>
        |(NearGapAudit.gap primeAt (n + 1) : ℝ) - NearGapAudit.gap primeAt n| ≤
          Real.sqrt (Real.log (N : ℝ))) ⊆
        ((range N).filter fun n => NearGapAudit.gap primeAt n ≤
          NearGapAudit.gap primeAt (n + 1) + W ∧ NearGapAudit.gap primeAt (n + 1) ≤
          NearGapAudit.gap primeAt n + W) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hn, habs⟩
      have h := abs_le.mp (habs.trans hwidth)
      refine mem_filter.mpr ⟨hn, ?_, ?_⟩
      · have : (NearGapAudit.gap primeAt n : ℝ) ≤
            (NearGapAudit.gap primeAt (n + 1) : ℝ) + W := by linarith [h.1]
        exact_mod_cast this
      · have : (NearGapAudit.gap primeAt (n + 1) : ℝ) ≤
            (NearGapAudit.gap primeAt n : ℝ) + W := by linarith [h.2]
        exact_mod_cast this
    have hc : (((range N).filter fun n =>
        |(NearGapAudit.gap primeAt (n + 1) : ℝ) - NearGapAudit.gap primeAt n| ≤
          Real.sqrt (Real.log (N : ℝ))).card : ℝ) ≤
        (primeAt N : ℝ) / (T + 1) + T * (2 * W + 1) * B := by
      have hc' : (((range N).filter fun n =>
          |(NearGapAudit.gap primeAt (n + 1) : ℝ) - NearGapAudit.gap primeAt n| ≤
            Real.sqrt (Real.log (N : ℝ))).card : ℝ) ≤
          (((range N).filter fun n => NearGapAudit.gap primeAt n ≤
            NearGapAudit.gap primeAt (n + 1) + W ∧ NearGapAudit.gap primeAt (n + 1) ≤
            NearGapAudit.gap primeAt n + W).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      exact hc'.trans hcount
    have hs' : (primeAt N : ℝ) ≤ K * N * r N ^ 4 := by simpa [hr4] using hs
    have hnorm := normalize_count_bound _ (primeAt N) N K C Q (r N) T W hr
      (by positivity) (by exact_mod_cast (show 0 < N by omega)) hK.le hC.le hQ hs'
      hcut.1 hcut.2.1 hcut.2.2.2.1 hc
    have hQeq : Q = (1 + 4 * Real.log (r N)) ^ 3 := by
      dsimp [Q]
      rw [← hr4 N, Real.log_pow]
      norm_num
    rw [hQeq] at hnorm
    change nearDensity N ≤ _ at hnorm
    convert hnorm using 1 <;> ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hRate _ hupper
  exact Filter.Eventually.of_forall fun N => by
    unfold nearDensity
    positivity

end PrimeGapSieve

end H2Part19

end

theorem OMA.rootSolution_Erdos218_le_R1_H2 : OMA.R_Erdos218_erdos_218_variants_le_R1.H2 := by
  classical
  unfold OMA.R_Erdos218_erdos_218_variants_le_R1.H2
  refine Filter.Tendsto.congr (fun N => ?_)
    (PrimeGapSieve.near_limit_of_tripleBound PrimeGapSieve.uniformTripleBound)
  rfl

/-- The step: near-ties with both gaps below the split height form a subset of all near-ties,
whose density tends to zero by the parent theorem. -/
theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1.H1 := by
  classical
  intro ε hε
  have hT := OMA.rootSolution_Erdos218_le_R1_H2
  unfold OMA.R_Erdos218_erdos_218_variants_le_R1.H2 at hT
  filter_upwards [hT.eventually (gt_mem_nhds hε), Filter.eventually_gt_atTop 0] with b hb hb0
  have hpos : (0 : ℝ) < b := by exact_mod_cast hb0
  rw [div_lt_iff₀ hpos] at hb
  refine le_trans ?_ hb.le
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1⟩
