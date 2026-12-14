import OMAStatements.S_mo_462681
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From scalar exponential sums to simultaneous avoidance at splitting primes

Credit: @Ethant35

Let K be a splitting field in characteristic zero. Each map from its ring
of integers to a prime field reduces all roots at once, with multiplicity.
H1 asks only for arbitrarily large residue characteristics. H2 is the
remaining analytic input. For each single non-rational algebraic integer,
its first cosine moment over degree-one primes has nonnegative lower limit.
This is a sufficient condition. No converse or equidistribution is asserted.

For a finite set A of algebraic integers, take a product of even powers
of cosines of half the residue angles. The shifted expansion has nonnegative
binomial weights. Each additional factor preserves at least 1/(2n) of the
central coefficient. Outside the desired neighborhood the product decays
exponentially in n, whereas its average has a polynomial lower bound.
Integer relations among the roots cause no obstruction. The corresponding
modes have eventually nonnegative cosine by an elementary limit.
-/

open Finset Filter Polynomial
open NumberField

namespace OMA.R_mo_462681_R2

/-- Degree-one prime ideals have unbounded residue characteristic. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (B : ℕ),
    ∃ p : ℕ, B < p ∧ p.Prime ∧ Nonempty (𝓞 K →+* ZMod p)

/-- One-sided scalar Weyl bound over all degree-one primes of a number field.
The average is over all residue maps, so conjugates need no chosen ordering.
The lower cutoff is fixed before sending the upper cutoff to infinity. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : 𝓞 K), (∀ m : ℤ, a ≠ m) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    ∀ S : Finset (Σ p : ℕ, 𝓞 K →+* ZMod p),
      (∀ u, u ∈ S ↔ u.1.Prime ∧ B < u.1 ∧ u.1 ≤ X) →
      0 ≤ ∑ u ∈ S, (Real.cos (2 * Real.pi * ((u.2 a).val : ℝ) / u.1) + δ)

variable {K : Type} [Field K] [NumberField K]

lemma integral_splitting {f : Polynomial ℤ} (hf : f.Monic) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      (f.map (Int.castRingHom (𝓞 L))).Splits := by
  let g := f.map (Int.castRingHom ℚ)
  let L := g.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  refine ⟨L, inferInstance, inferInstance, ?_⟩
  have hi : Function.Injective (algebraMap (𝓞 L) L) := fun _ _ he =>
    NumberField.RingOfIntegers.ext he
  apply Splits.of_splits_map_of_injective hi
  · rw [Polynomial.map_map, RingHom.ext_int ((algebraMap (𝓞 L) L).comp (Int.castRingHom (𝓞 L))) ((algebraMap ℚ L).comp (Int.castRingHom ℚ)),
        ← Polynomial.map_map]
    exact SplittingField.splits g
  · rw [Polynomial.map_map, RingHom.ext_int ((algebraMap (𝓞 L) L).comp (Int.castRingHom (𝓞 L))) (algebraMap ℤ L)]
    intro x hx
    have he := (Polynomial.mem_roots (hf.map (algebraMap ℤ L)).ne_zero).mp hx
    rw [IsRoot.def, eval_map] at he
    have hxint : IsIntegral ℤ x := ⟨f, hf, he⟩
    exact ⟨⟨x, hxint⟩, rfl⟩

lemma finite_maps (p : ℕ) [NeZero p] : Finite (𝓞 K →+* ZMod p) := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  apply Finite.of_injective (fun (φ : 𝓞 K →+* ZMod p) i => φ (b i))
  intro φ ψ he
  ext x
  have hl : φ.toAddMonoidHom.toIntLinearMap = ψ.toAddMonoidHom.toIntLinearMap :=
    b.ext (fun i => congrFun he i)
  exact DFunLike.congr_fun hl x

lemma segment (h : H1) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset (Σ p : ℕ, 𝓞 K →+* ZMod p), S.Nonempty ∧
      ∀ u, u ∈ S ↔ u.1.Prime ∧ B < u.1 ∧ u.1 ≤ X := by
  classical
  obtain ⟨p, hp, hpr, ⟨φ⟩⟩ := h K B
  filter_upwards [eventually_ge_atTop p] with X hX
  let A := {q : ℕ | q.Prime ∧ B < q ∧ q ≤ X}
  have ha : A.Finite := (Set.finite_Iic X).subset (fun _ hq => hq.2.2)
  have hs : {u : Σ q : ℕ, 𝓞 K →+* ZMod q | u.1 ∈ A}.Finite := by
    refine (ha.biUnion (fun q hq => ?_) :
      (⋃ q ∈ A, Set.range (@Sigma.mk ℕ (fun t => 𝓞 K →+* ZMod t) q)).Finite).subset ?_
    · have : NeZero q := ⟨hq.1.ne_zero⟩
      have := finite_maps (K := K) q
      exact Set.finite_range _
    · rintro ⟨q, ψ⟩ hq
      exact Set.mem_biUnion hq ⟨ψ, rfl⟩
  exact ⟨hs.toFinset, ⟨⟨p, φ⟩, hs.mem_toFinset.mpr ⟨hpr, hp, hX⟩⟩,
    fun _ => hs.mem_toFinset⟩

lemma cos_residue {p : ℕ} (hp : p.Prime) (z : ℤ) (x : ZMod p) (h : (z : ZMod p) = x) :
    Real.cos (2 * Real.pi * (z : ℝ) / p) = Real.cos (2 * Real.pi * (x.val : ℝ) / p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have he : ((x.val : ℤ) : ZMod p) = z := by simpa using h.symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hz : (z : ℝ) - (x.val : ℝ) = p * (k : ℝ) := by exact_mod_cast hk
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show 2 * Real.pi * (z : ℝ) / p =
    2 * Real.pi * (x.val : ℝ) / p + (k : ℝ) * (2 * Real.pi) by
      rw [show (z : ℝ) = (x.val : ℝ) + p * k by linarith]
      field_simp, Real.cos_add_int_mul_two_pi]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-328069.lean#L6-L25 (via LTS Wiki)
lemma cos_pow_expand (x : ℝ) (a : ℕ) :
    ((Real.cos x ^ a : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (a + 1), (((a.choose j : ℝ) / 2 ^ a : ℝ) : ℂ) *
        Complex.exp ((((2 * (j : ℝ) - a) * x : ℝ) : ℂ) * Complex.I) := by
  have h1 : ((Real.cos x : ℝ) : ℂ) =
      (Complex.exp (x * Complex.I) + Complex.exp (-(x * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [neg_mul]
  rw [Complex.ofReal_pow, h1, div_pow, add_pow, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : Complex.exp (x * Complex.I) ^ j * Complex.exp (-(x * Complex.I)) ^ (a - j) =
      Complex.exp ((((2 * (j : ℝ) - a) * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_sub hj']
    ring
  rw [hexp]
  push_cast
  ring

lemma shifted_kernel (n : ℕ) (x y : ℝ) :
    Real.cos y * Real.cos x ^ (2*n) =
    ∑ j ∈ range (2*n+1), (((2*n).choose j : ℝ) / 2^(2*n)) *
      Real.cos (y + (2 * (j : ℝ) - (2*n : ℕ)) * x) := by
  have h := congrArg (fun z : ℂ => (Complex.exp (y * Complex.I) * z).re)
    (cos_pow_expand x (2*n))
  rw [mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm,
    Finset.mul_sum, Complex.re_sum] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma shifted_residue {L : Type} [Field L] {p : ℕ} (hp : p.Prime) (φ : 𝓞 L →+* ZMod p)
    (a b : 𝓞 L) (n j : ℕ) :
    Real.cos (2 * Real.pi * ((φ b).val : ℝ) / p +
      (2 * (j : ℝ) - (2*n : ℕ)) * (Real.pi * ((φ a).val : ℝ) / p)) =
    Real.cos (2 * Real.pi * ((φ (b + ((j : 𝓞 L) - n) * a)).val : ℝ) / p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let z : ℤ := (φ b).val + ((j : ℤ) - n) * (φ a).val
  have he : (z : ZMod p) = φ (b + ((j : 𝓞 L) - n) * a) := by simp [z]
  rw [← cos_residue hp z _ he]
  congr 1
  dsimp [z]
  push_cast
  ring

lemma weights_sum (n : ℕ) :
    ∑ j ∈ range (2*n+1), (((2*n).choose j : ℝ) / 2^(2*n)) = 1 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
    Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity : (2 : ℝ)^(2*n) ≠ 0)]

lemma center_bound {n : ℕ} (hn : 0 < n) :
    (2 * (n : ℝ))⁻¹ ≤ (((2*n).choose n : ℝ) / 2^(2*n)) := by
  have hc := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  rw [Nat.centralBinom_eq_two_mul_choose] at hc
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (↑((2*n).choose n) : ℝ) _,
    pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
  exact_mod_cast hc

lemma weighted_bound {n : ℕ} (hn : 0 < n) (M C : ℝ) (hC : 0 ≤ C)
    (F : ℕ → ℝ) (hf : ∀ j ∈ range (2*n+1), -M ≤ F j)
    (hc : C - M ≤ F n) :
    (2 * (n : ℝ))⁻¹ * C - M ≤
      ∑ j ∈ range (2*n+1), (((2*n).choose j : ℝ) / 2^(2*n)) * F j := by
  let w := fun j => (((2*n).choose j : ℝ) / 2^(2*n))
  have hw : ∀ j, 0 ≤ w j := fun j => by dsimp [w]; positivity
  have ht : ∑ j ∈ range (2*n+1), w j = 1 := weights_sum n
  have h := single_le_sum (f := fun j => w j * (F j + M))
    (fun j hj => mul_nonneg (hw j) (by linarith [hf j hj]))
    (show n ∈ range (2*n+1) by simp; omega)
  simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, ht, one_mul] at h
  have hs : (2 * (n : ℝ))⁻¹ * C ≤ w n * (F n + M) :=
    mul_le_mul (center_bound hn) (by linarith) hC (hw _)
  change _ ≤ ∑ j ∈ range (2*n+1), w j * F j
  linarith

lemma integer_mode (m : ℤ) :
    ∀ᶠ p : ℕ in atTop, 0 ≤ Real.cos (2 * Real.pi * (m : ℝ) / p) := by
  have h := tendsto_const_nhds (x := 2 * Real.pi * (m : ℝ)) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc := (Real.continuous_cos.tendsto 0).comp h
  rw [Real.cos_zero] at hc
  exact (hc.eventually_const_lt (by norm_num : (0 : ℝ) < 1)).mono (fun _ h' => h'.le)

open Classical

lemma base_moment (h2 : H2) (δ : ℝ) (hδ : 0 < δ) (b : 𝓞 K) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ S : Finset (Σ p : ℕ, 𝓞 K →+* ZMod p),
    (∀ u, u ∈ S ↔ u.1.Prime ∧ B < u.1 ∧ u.1 ≤ X) →
    ((if b = 0 then 1 else 0 : ℝ) - δ) * S.card ≤
      ∑ u ∈ S, Real.cos (2 * Real.pi * ((u.2 b).val : ℝ) / u.1) := by
  by_cases hb : b = 0
  · subst b
    filter_upwards with B
    filter_upwards with X
    intro S _
    simp only [if_true, map_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
      Real.cos_zero, sum_const, nsmul_eq_mul, mul_one]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  rw [if_neg hb, zero_sub]
  by_cases hi : ∀ m : ℤ, b ≠ m
  · filter_upwards [h2 K b hi δ hδ] with B hB
    filter_upwards [hB] with X hX
    intro S hs
    have h := hX S hs
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
    linarith
  push Not at hi
  obtain ⟨m, rfl⟩ := hi
  obtain ⟨N, hN⟩ := eventually_atTop.1 (integer_mode m)
  filter_upwards [eventually_ge_atTop N] with B hB
  filter_upwards with X
  intro S hs
  apply le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg _))
  apply sum_nonneg
  intro u hu
  have hp := (hs u).mp hu
  rw [← cos_residue hp.1 m _ (map_intCast u.2 m).symm]
  exact hN _ (hB.trans hp.2.1.le)

/-- Localizing at one additional element convolves the scalar modes with the
binomial probabilities. Keeping only the central coefficient gives the bound
even when some other integer linear combinations vanish as well. -/
lemma joint_moment (h2 : H2) {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ)
    (A : Finset (𝓞 K)) (b : 𝓞 K) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ S : Finset (Σ p : ℕ, 𝓞 K →+* ZMod p),
    (∀ u, u ∈ S ↔ u.1.Prime ∧ B < u.1 ∧ u.1 ≤ X) →
    ((2 * (n : ℝ))⁻¹ ^ A.card * (if b = 0 then 1 else 0) - δ) * S.card ≤
      ∑ u ∈ S, Real.cos (2 * Real.pi * ((u.2 b).val : ℝ) / u.1) *
        ∏ a ∈ A, Real.cos (Real.pi * ((u.2 a).val : ℝ) / u.1) ^ (2*n) := by
  induction A using Finset.induction_on generalizing b with
  | empty => simpa using base_moment h2 δ hδ b
  | @insert a A ha ih =>
    let v := fun j : ℕ => b + ((j : 𝓞 K) - n) * a
    have hind := (eventually_all_finset (range (2*n+1))).mpr
      (fun j _ => ih (v j))
    filter_upwards [hind] with B hB
    filter_upwards [(eventually_all_finset (range (2*n+1))).mpr hB] with X hX
    intro S hs
    let G := fun u : Σ p : ℕ, 𝓞 K →+* ZMod p =>
      ∏ x ∈ A, Real.cos (Real.pi * ((u.2 x).val : ℝ) / u.1) ^ (2*n)
    let F := fun j => ∑ u ∈ S, Real.cos (2 * Real.pi * ((u.2 (v j)).val : ℝ) / u.1) * G u
    let C := (2 * (n : ℝ))⁻¹ ^ A.card * (if b = 0 then 1 else 0) * S.card
    have hC : 0 ≤ C := by unfold C; split <;> positivity
    have hf : ∀ j ∈ range (2*n+1), -(δ * S.card) ≤ F j := by
      intro j hj
      apply le_trans _ (hX j hj S hs)
      rw [sub_mul]
      exact neg_le_sub_iff_le_add.mpr (by
        have hz : 0 ≤ (2 * (n : ℝ))⁻¹ ^ A.card *
            (if v j = 0 then 1 else 0) * S.card := by split <;> positivity
        linarith)
    have hc : C - δ * S.card ≤ F n := by
      have ht := hX n (mem_range.mpr (by omega)) S hs
      rw [sub_mul] at ht
      simpa only [C, F, G, v, sub_self, zero_mul, add_zero] using ht
    rw [card_insert_of_notMem ha, pow_succ', sub_mul, mul_assoc _ _ (if b = 0 then (1 : ℝ) else 0), mul_assoc]
    apply le_trans (weighted_bound hn _ _ hC F hf hc)
    apply le_of_eq
    unfold F
    simp only [Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [prod_insert ha, ← mul_assoc, shifted_kernel, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [shifted_residue ((hs u).mp hu).1, ← mul_assoc]

lemma interval_gap {α β : ℝ} (hα : 0 < α) (hab : α < β) (hβ : β < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x ∈ Set.Icc α β, |Real.cos (Real.pi * x)| ≤ ρ := by
  have h1 : 0 < Real.pi * α := mul_pos Real.pi_pos hα
  have h2 : Real.pi * β < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hβ
  have h3 := mul_lt_mul_of_pos_left hab Real.pi_pos
  have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (h3.trans h2).le h1
  have h5 := Real.cos_lt_cos_of_nonneg_of_le_pi (h1.trans h3).le le_rfl h2
  rw [Real.cos_zero] at h4
  rw [Real.cos_pi] at h5
  refine ⟨max 0 (max (Real.cos (Real.pi * α)) (-Real.cos (Real.pi * β))),
    le_max_left _ _, max_lt zero_lt_one (max_lt h4 (by linarith)), ?_⟩
  intro x hx
  have h6 := mul_le_mul_of_nonneg_left hx.1 Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le
  have h8 := Real.cos_le_cos_of_nonneg_of_le_pi h1.le (h7.trans h2.le) h6
  have h9 := Real.cos_le_cos_of_nonneg_of_le_pi (h1.le.trans h6) h2.le h7
  exact abs_le.mpr ⟨neg_le.mpr ((neg_le_neg h9).trans
    ((le_max_right _ _).trans (le_max_right _ _))),
    h8.trans ((le_max_left _ _).trans (le_max_right _ _))⟩

lemma kernel_exponent (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∃ n : ℕ, 0 < n ∧ ρ ^ (2*n) < (2 * (n : ℝ))⁻¹ ^ d := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one d (sq_nonneg ρ)
    (pow_lt_one₀ hρ hρ' (by decide : (2 : ℕ) ≠ 0))
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually_lt_const (by positivity : (0 : ℝ) < 1 / 2^d))).exists
  refine ⟨n, hn, ?_⟩
  rw [pow_mul, inv_pow, ← one_div, lt_div_iff₀ (by positivity), mul_pow]
  rw [lt_div_iff₀ (by positivity)] at h
  convert h using 1
  ring

lemma kernel_bound {ι : Type} (T : Finset ι) {a : ι} (ha : a ∈ T)
    (v : ι → ℝ) (n : ℕ) {ρ : ℝ} (hv : |Real.cos (v a)| ≤ ρ) :
    ∏ i ∈ T, Real.cos (v i) ^ (2*n) ≤ ρ^(2*n) := by
  classical
  have he (x : ℝ) : Real.cos x ^ (2*n) = |Real.cos x| ^ (2*n) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [← prod_erase_mul _ _ ha]
  refine le_trans (mul_le_of_le_one_left ?_ ?_) ?_
  · rw [he]; positivity
  · apply prod_le_one
    · intro i _; rw [he]; positivity
    · intro i _; rw [he]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [he]
    exact pow_le_pow_left₀ (abs_nonneg _) hv _

/-- The scalar bounds force a common place avoiding the closed interval
for any prescribed finite set of algebraic integers. -/
lemma avoid_all (h1 : H1) (h2 : H2) (A : Finset (𝓞 K)) (N : ℕ)
    {α β : ℝ} (hα : 0 < α) (hab : α < β) (hβ : β < 1) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∃ φ : 𝓞 K →+* ZMod p,
      ∀ a ∈ A, ((φ a).val : ℝ) ∉ Set.Icc (α * p) (β * p) := by
  obtain ⟨ρ, hr, hlt, hgap⟩ := interval_gap hα hab hβ
  obtain ⟨n, hn, hexp⟩ := kernel_exponent A.card hr hlt
  let δ := ((2 * (n : ℝ))⁻¹ ^ A.card - ρ ^ (2*n)) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hexp)
  obtain ⟨B, hB, hb⟩ := ((eventually_ge_atTop N).and
    (joint_moment h2 hn δ hd A 0)).exists
  obtain ⟨X, hx, S, hne, hs⟩ := (hb.and (segment (K := K) h1 B)).exists
  have ht := hx S hs
  simp only [if_true, mul_one, map_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
    Real.cos_zero, one_mul] at ht
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hlt' : ρ ^ (2*n) * S.card < ((2 * (n : ℝ))⁻¹ ^ A.card - δ) * S.card :=
    mul_lt_mul_of_pos_right (by dsimp [δ]; linarith) hc
  by_contra hno
  apply (not_le_of_gt (hlt'.trans_le ht))
  rw [mul_comm (ρ ^ (2*n)) _, ← nsmul_eq_mul, ← sum_const]
  apply Finset.sum_le_sum
  intro u hu
  obtain ⟨hp, hup, _⟩ := (hs u).mp hu
  have hh : ¬ ∀ a ∈ A, ((u.2 a).val : ℝ) ∉ Set.Icc (α * u.1) (β * u.1) :=
    fun h => hno ⟨u.1, hB.trans_lt hup, hp, u.2, h⟩
  push Not at hh
  obtain ⟨a, ha, hav⟩ := hh
  have hp' : (0 : ℝ) < u.1 := by exact_mod_cast hp.pos
  apply kernel_bound A ha (fun a => Real.pi * ((u.2 a).val : ℝ) / u.1)
  rw [mul_div_assoc]
  exact hgap _ ⟨(le_div_iff₀ hp').mpr hav.1, (div_le_iff₀ hp').mpr hav.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_462681.main := by
  intro h1 h2 f hm _ _ α β hα hab hβ
  obtain ⟨L, hL, hK, hsplit⟩ := integral_splitting hm
  let g := f.map (Int.castRingHom (𝓞 L))
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hNp, hp, φ, hφ⟩ := avoid_all h1 h2 g.roots.toFinset N hα hab hβ
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ⟨hp, ?_⟩, hNp⟩
  have he : g.map φ = f.map (Int.castRingHom (ZMod p)) := by
    unfold g
    rw [Polynomial.map_map, RingHom.ext_int (φ.comp (Int.castRingHom (𝓞 L)))
      (Int.castRingHom (ZMod p))]
  change (f.map _).Splits ∧ ∀ r : ZMod p, (f.map _).IsRoot r → _
  rw [← he]
  refine ⟨hsplit.map φ, ?_⟩
  intro r hr
  have hn : g.map φ ≠ 0 := ((hm.map _).map φ).ne_zero
  have hmem := (mem_roots hn).mpr hr
  rw [hsplit.roots_map_of_ne_zero hn] at hmem
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hmem
  exact hφ a (Multiset.mem_toFinset.mpr ha)

end OMA.R_mo_462681_R2
