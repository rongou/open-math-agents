import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1
import Mathlib

/-! # Class-number valuation from successive divisibility tests

At valuation k ≥ 1 the predicted fraction among fields of valuation at most
k is p^(-k). These bounded ratios and a separate upper-tail estimate recover
the exact order law. The proof evaluates the normalizing product directly.
The order weights come from Cohen and Lenstra and Hall's fixed-order mass.
Syxtek (@Atlascassiel), with Codex. -/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R1

open CohenLenstraHeuristics Filter
open scoped Classical NumberField BigOperators Topology

/-- Compare fields of valuation k+1 with all fields whose valuation is at
most k+1. The normalization counts all discriminants in the original family. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  let P (r X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (fun (d : ℤ) =>
    ∃ (hs : Squarefree d) (hn : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hs⟩
      letI : Fact (d ≠ 1) := ⟨hn⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  ∀ k : ℕ, Tendsto (fun X => P (k+1) X -
    ((p:ℝ)⁻¹)^(k+1) * ∑ r ∈ Finset.range (k+2), P r X) atTop (𝓝 0)

/-- For each prime, the fraction of fields of large class-number valuation
can be made arbitrarily small uniformly at sufficiently large cutoffs. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  let P (r X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (fun (d : ℤ) =>
    ∃ (hs : Squarefree d) (hn : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hs⟩
      letI : Fact (d ≠ 1) := ⟨hn⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ᶠ X in atTop,
    |(∑ r ∈ Finset.range (k+1), P r X)-1| < ε

/-- The error at the first cumulative frequency is a finite weighted sum
of the errors at the successive divisibility thresholds. -/
theorem valuation_prefix_error (a F : ℕ → ℝ) (k : ℕ) :
    (∏ i ∈ Finset.range k, a i)*F k-F 0 =
      ∑ j ∈ Finset.range k, (∏ i ∈ Finset.range j, a i)*(a j*F (j+1)-F j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,Finset.sum_range_succ,← ih]
    ring

theorem main : H1 → H2 →
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1.H1 := by
  intro balances tails p inst hp
  let q : ℝ := (p:ℝ)⁻¹
  let P (r X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (fun (d : ℤ) =>
    ∃ (hs : Squarefree d) (hn : d ≠ 1),
      letI : Fact (Squarefree d) := ⟨hs⟩
      letI : Fact (d ≠ 1) := ⟨hn⟩
      (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))).factorization p = r)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  let F (k X : ℕ) := ∑ r ∈ Finset.range (k+1), P r X
  let eta (k : ℕ) := ∏ i ∈ Finset.range k, (1-q^(i+1))
  let scale (k : ℕ) := ∏ i ∈ Finset.range k, ((p:ℝ)-q^i)
  let W := cohenLenstraWeight p 0 Unit
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0:ℝ) < p := lt_trans zero_lt_one hp1
  have hq : 0 < q := inv_pos.mpr hp0
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hp1
  have pq : (p:ℝ)*q = 1 := mul_inv_cancel₀ hp0.ne'
  have lower (k : ℕ) : 0 < 1-q^(k+1) := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))
  have pos (k : ℕ) : 0 < eta k := Finset.prod_pos fun i _ => lower i
  have upper (k : ℕ) : eta k ≤ 1 :=
    Finset.prod_le_one (fun i _ => (lower i).le) (fun i _ => by linarith [pow_nonneg hq.le (i+1)])
  have escale (k : ℕ) : eta k = scale k * q^k := by
    induction k with
    | zero => simp [eta,scale]
    | succ k ih =>
      have fac : 1 - q^(k+1) = ((p:ℝ)-q^k)*q := by rw [sub_mul,pq,pow_succ]
      rw [show eta (k+1) = eta k * (1-q^(k+1)) from Finset.prod_range_succ _ _,
        show scale (k+1) = scale k * ((p:ℝ)-q^k) from Finset.prod_range_succ _ _]
      rw [ih,fac,pow_succ]
      ring
  have gsum := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le hq1)
  have multi : Multipliable (fun j : ℕ => 1-q^(j+1)) := by
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable gsum.neg
  have wt : W = ∏' j : ℕ, (1-q^(j+1)) := by
    simp only [W,cohenLenstraWeight,Nat.add_zero,pow_zero,one_mul,zpow_neg,zpow_natCast,q,inv_pow]
    simp
  have prodLim : Tendsto eta atTop (𝓝 W) := by
    rw [wt]
    exact multi.hasProd.tendsto_prod_nat
  have nextF (r X : ℕ) : F (r+1) X = F r X + P (r+1) X := Finset.sum_range_succ _ _
  have balance (r : ℕ) : Tendsto (fun X => (1-q^(r+1))*F (r+1) X-F r X) atTop (𝓝 0) := by
    have b := balances p hp r
    change Tendsto (fun X => P (r+1) X-q^(r+1)*F (r+1) X) atTop (𝓝 0) at b
    apply b.congr
    intro X
    rw [nextF]
    ring
  have link (r : ℕ) : Tendsto (fun X => eta r * F r X - P 0 X) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range r) (fun j _ => (balance j).const_mul (eta j))
    simp only [mul_zero,Finset.sum_const_zero] at h
    apply h.congr
    intro X
    change (∑ j ∈ Finset.range r, eta j*((1-q^(j+1))*F (j+1) X-F j X)) =
      eta r * F r X-P 0 X
    rw [← show F 0 X = P 0 X by simp [F]]
    exact (valuation_prefix_error (fun j => 1-q^(j+1)) (fun j => F j X) r).symm
  have anchor : Tendsto (P 0) atTop (𝓝 W) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    have small : 0 < ε/3 := by positivity
    obtain ⟨k₀,ht⟩ := tails p hp (ε/3) small
    obtain ⟨k₁,hpLim⟩ := Metric.tendsto_atTop.mp prodLim (ε/3) small
    let k := max k₀ k₁
    have ep : |eta k-W| < ε/3 := by
      simpa [Real.dist_eq] using hpLim k (le_max_right _ _)
    obtain ⟨x₀,hf⟩ := eventually_atTop.mp (ht k (le_max_left _ _))
    obtain ⟨x₁,hl⟩ := Metric.tendsto_atTop.mp (link k) (ε/3) small
    refine ⟨max x₀ x₁,fun X hX => ?_⟩
    have ef : |F k X-1| < ε/3 := hf X ((le_max_left _ _).trans hX)
    have el := hl X ((le_max_right _ _).trans hX)
    rw [Real.dist_eq,sub_zero] at el
    have ec : |eta k * F k X-eta k| < ε/3 := calc
      |eta k * F k X-eta k| = |eta k| * |F k X-1| := by rw [←abs_mul]; congr 1; ring
      _ ≤ |F k X-1| := mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_pos (pos k)]; exact upper k)
      _ < ε/3 := ef
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(abs_lt.mp el).1,(abs_lt.mp el).2,(abs_lt.mp ec).1,
      (abs_lt.mp ec).2,(abs_lt.mp ep).1,(abs_lt.mp ep).2]
  have cum (k : ℕ) : Tendsto (F k) atTop (𝓝 (W/eta k)) := by
    have h := ((link k).add anchor).div_const (eta k)
    rw [zero_add] at h
    apply h.congr
    intro X
    rw [sub_add_cancel]
    field_simp [(pos k).ne']
  intro r
  change Tendsto (P r) atTop (𝓝 (W/scale r))
  cases r with
  | zero => simpa [scale] using anchor
  | succ k =>
    have b := balances p hp k
    change Tendsto (fun X => P (k+1) X-q^(k+1)*F (k+1) X) atTop (𝓝 0) at b
    have h := b.add ((cum (k+1)).const_mul (q^(k+1)))
    have val : q^(k+1)*(W/eta (k+1)) = W/scale (k+1) := by
      rw [escale]
      have hk : q^(k+1) ≠ 0 := pow_ne_zero _ hq.ne'
      field_simp [hk]
    simpa only [zero_add,val,sub_add_cancel] using h

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1_H1_R1
