import OMAStatements.S_mo_264127
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Detecting pointwise order by rational moments

Put x = exp(-t) and multiply an infection probability by x to obtain a
continuous function at x = 0. Its kth moment is a Laplace sample at k+2.
The first-step equations on infected sets are triangular over the rationals.
The remaining extremal question asks for positivity of the moment difference
on polynomial squares. A rational polynomial concentrated at any chosen
rational point detects a strict violation on the time axis.
-/

namespace OMA.R_mo_264127_R3

open OMA.S_mo_264127 MeasureTheory Set Filter Polynomial
open scoped Topology

/-- The resolvent of a single finite contact process, including its identification
with the moments of the original contact-word definition. -/
def H1 : Prop := by
  classical
  exact ∀ (A : Type) [Fintype A] (R : A → A → Prop) (i j : A),
    let rate (R : A → A → Prop) (U : Finset A) (v : A) : ℚ :=
      ((U.filter fun u => R u v).card : ℚ)
    let table (R : A → A → Prop) (j : A) (L : ℕ → Finset A → ℚ) : Prop :=
      ∀ k U, if j ∈ U then L k U = 1 / ((k : ℚ) + 2) else
        (((k : ℚ) + 2) + ∑ v ∈ Finset.univ \ U, rate R U v) * L k U =
          ∑ v ∈ Finset.univ \ U, rate R U v * L k (insert v U)
    ∃ (L : ℕ → Finset A → ℚ) (f : ℝ → ℝ), table R j L ∧
      ContinuousOn f (Icc 0 1) ∧
      (∀ t : ℝ, 0 ≤ t → f (Real.exp (-t)) = Real.exp (-t) * prob R i j t) ∧
      ∀ k : ℕ, ∫ x in Icc (0 : ℝ) 1, x ^ k * f x = (L k {i} : ℝ)

/-- Positivity on rational polynomial squares for two finite rational tables.
The source attains the maximum degree. The graph can be disconnected. -/
def H2 : Prop := by
  classical
  exact ∀ (A : Type) [Fintype A] (K : SimpleGraph A) [K.LocallyFinite] (i j : A),
    K.Adj i j → (∀ a, K.degree a ≤ K.degree i) →
    let rate (R : A → A → Prop) (U : Finset A) (v : A) : ℚ :=
      ((U.filter fun u => R u v).card : ℚ)
    let table (R : A → A → Prop) (j : A) (L : ℕ → Finset A → ℚ) : Prop :=
      ∀ k U, if j ∈ U then L k U = 1 / ((k : ℚ) + 2) else
        (((k : ℚ) + 2) + ∑ v ∈ Finset.univ \ U, rate R U v) * L k U =
          ∑ v ∈ Finset.univ \ U, rate R U v * L k (insert v U)
    ∀ (L M : ℕ → Finset A → ℚ), table K.Adj j L → table (clique K.Adj i) j M →
    ∀ p : Polynomial ℚ,
      0 ≤ ∑ k ∈ Finset.range ((p ^ 2).natDegree + 1),
        (p ^ 2).coeff k * (M k {i} - L k {i})

lemma integral_polynomial (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (m : ℕ → ℚ) (hm : ∀ k : ℕ, ∫ x in Icc (0 : ℝ) 1, x ^ k * f x = (m k : ℝ))
    (p : Polynomial ℚ) :
    (∫ x in Icc (0 : ℝ) 1, (Polynomial.aeval x p) * f x) =
      ((∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * m k : ℚ) : ℝ) := by
  have he (x : ℝ) : Polynomial.aeval x p * f x =
      ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℝ) * (x ^ k * f x) := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp [Algebra.smul_def, mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum]
  · push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, hm]
  · intro k _
    exact ((continuous_const.continuousOn.mul ((continuous_id.pow k).continuousOn.mul hf))).integrableOn_compact isCompact_Icc

lemma square_test (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ p : Polynomial ℚ, 0 ≤ ∫ x in Icc (0 : ℝ) 1, (Polynomial.aeval x (p ^ 2)) * f x) :
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := by
  have rat (r : ℚ) (hr : (r : ℝ) ∈ Icc 0 1) : 0 ≤ f r := by
    let c (x : ℝ) := (1 - (x - (r : ℝ)) ^ 2) ^ 2
    have nonneg (x : ℝ) : 0 ≤ c x := sq_nonneg _
    have hmax (y : ℝ) (hy : y ∈ Icc 0 1) (hne : y ≠ (r : ℝ)) : c y < c r := by
      have hlow : -1 ≤ y - (r : ℝ) := by linarith [hy.1, hr.2]
      have hupp : y - (r : ℝ) ≤ 1 := by linarith [hy.2, hr.1]
      have hs : (y - (r : ℝ)) ^ 2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + (y - (r : ℝ))) (by linarith : 0 ≤ 1 - (y - (r : ℝ)))]
      have hp : 0 < (y - (r : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      simp only [c, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow]
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hs)]
    have conv := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
      (μ := volume) isCompact_Icc (c := c) (by fun_prop) hmax (fun x _ => nonneg x)
      (by simp [c]) (by rwa [closure_interior_Icc (by norm_num : (0 : ℝ) ≠ 1)]) hf
    apply ge_of_tendsto conv
    apply Filter.Eventually.of_forall
    intro n
    apply mul_nonneg (inv_nonneg.mpr (setIntegral_nonneg measurableSet_Icc (fun x _ => pow_nonneg (nonneg x) n)))
    let p : Polynomial ℚ := (1 - (X - C r) ^ 2) ^ n
    have hc (x : ℝ) : Polynomial.aeval x (p ^ 2) = c x ^ n := by
      simp [p, c, ← pow_mul, Nat.mul_comm]
    simpa only [hc, smul_eq_mul] using h p
  let clamp (x : ℝ) := max 0 (min x 1)
  have mem (x : ℝ) : clamp x ∈ Icc 0 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have cont : Continuous (fun x => f (clamp x)) :=
    hf.comp_continuous (by dsimp only [clamp]; fun_prop) mem
  have allx (x : ℝ) : 0 ≤ f (clamp x) := by
    refine Rat.denseRange_cast.induction_on (p := fun u : ℝ => 0 ≤ f (clamp u)) x (isClosed_le continuous_const cont) ?_
    intro a
    have eq : ((max 0 (min a 1) : ℚ) : ℝ) = clamp a := by simp [clamp]
    rw [← eq]
    exact rat _ (eq.symm ▸ mem a)
  intro x hx
  simpa only [clamp, min_eq_left hx.2, max_eq_right hx.1] using allx x

theorem main : H1 → H2 → type_of% @OMA.S_mo_264127.main := by
  classical
  intro moments algebra V G inst d hreg S i j hij hfull t ht
  let K : SimpleGraph S := G.induce (S : Set V)
  let : K.LocallyFinite := fun _ => Fintype.ofFinite _
  have deg_le (a : S) : K.degree a ≤ d := by
    have hn : Fintype.card (K.neighborSet a) ≤ Fintype.card (G.neighborSet a.val) :=
      Fintype.card_le_of_injective
        (fun z : K.neighborSet a => (⟨z.val.val,z.property⟩ : G.neighborSet a.val))
        (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet a.val => z.val) he)))
    simpa only [SimpleGraph.card_neighborSet_eq_degree, hreg a.val] using hn
  have deg_i : K.degree i = d := by
    let e : K.neighborSet i → G.neighborSet i.val := fun z => ⟨z.val.val,z.property⟩
    have he : Function.Bijective e := by
      constructor
      · exact fun _ _ h => Subtype.ext (Subtype.ext
          (congrArg (fun z : G.neighborSet i.val => z.val) h))
      · rintro ⟨v,hv⟩
        exact ⟨⟨⟨v,hfull v hv⟩,hv⟩,rfl⟩
    simpa only [SimpleGraph.card_neighborSet_eq_degree, hreg i.val] using
      Fintype.card_congr (Equiv.ofBijective e he)
  obtain ⟨L,f,hL,hf,ft,fm⟩ := moments S K.Adj i j
  obtain ⟨M,g,hM,hg,gt,gm⟩ := moments S (clique K.Adj i) i j
  have bound := algebra S K i j hij (fun a => deg_i ▸ deg_le a) L M hL hM
  let diff (x : ℝ) := g x - f x
  have hd : ContinuousOn diff (Icc 0 1) := hg.sub hf
  have md (k : ℕ) : ∫ x in Icc (0 : ℝ) 1, x ^ k * diff x = ((M k {i} - L k {i} : ℚ) : ℝ) := by
    simp only [diff, mul_sub]
    rw [integral_sub, gm, fm, Rat.cast_sub]
    · exact ((continuous_id.pow k).continuousOn.mul hg).integrableOn_compact isCompact_Icc
    · exact ((continuous_id.pow k).continuousOn.mul hf).integrableOn_compact isCompact_Icc
  have pos (p : Polynomial ℚ) : 0 ≤ ∫ x in Icc (0 : ℝ) 1, Polynomial.aeval x (p ^ 2) * diff x := by
    rw [integral_polynomial diff hd (fun k => M k {i} - L k {i}) md]
    exact_mod_cast bound p
  have H := square_test diff hd pos (Real.exp (-t))
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  change 0 ≤ g _ - f _ at H
  rw [ft _ ht, gt _ ht] at H
  exact le_of_mul_le_mul_left (sub_nonneg.mp H) (Real.exp_pos (-t))

end OMA.R_mo_264127_R3
