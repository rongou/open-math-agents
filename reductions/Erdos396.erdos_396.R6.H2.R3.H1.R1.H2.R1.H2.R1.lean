import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1

open Finset Filter
open scoped Classical Topology

/-- Adjacent endpoint offsets have vanishing normalized discrepancy. -/
def H1 : Prop := ∀ q m u : ℕ, 0 < q → 0 < u →
  let P := fun (a T : ℕ) =>
    (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ q*(t+1)-1-a-i → p^u ≤ T).card : ℝ) / T
  ∀ a : ℕ, Tendsto (fun T => P (a+1) T - P a T) atTop (𝓝 0)

/-- Pooling all offsets counts runs across a dilated interval at the original cutoff. -/
def H2 : Prop := ∀ q m u : ℕ, 0 < q → 0 < u →
  let P := fun (a T : ℕ) =>
    (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ q*(t+1)-1-a-i → p^u ≤ T).card : ℝ) / T
  Tendsto (fun T => (∑ b ∈ range q, P b T) / q -
    (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ t+1+i → p^u ≤ T).card : ℝ) / T) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1.H2 := by
  classical
  intro adjacent pooled q a m u hq hu
  let P := fun (a T : ℕ) =>
    (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ q*(t+1)-1-a-i → p^u ≤ T).card : ℝ) / T
  let D := fun (T : ℕ) =>
    (((range T).filter fun t => ∀ i < m, ∀ p : ℕ, p.Prime →
      p ∣ t+1+i → p^u ≤ T).card : ℝ) / T
  have step (b : ℕ) : Tendsto (fun T => P (b+1) T - P b T) atTop (𝓝 0) :=
    adjacent q m u hq hu b
  have base (b : ℕ) : Tendsto (fun T => P b T - P 0 T) atTop (𝓝 0) := by
    induction b with
    | zero => simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
    | succ b ih => simpa using (step b).add ih
  have diff (b : ℕ) : Tendsto (fun T => P a T - P b T) atTop (𝓝 0) := by
    simpa using (base a).sub (base b)
  have total : Tendsto (fun T => ∑ b ∈ range q, (P a T - P b T)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (range q) (fun b _ => diff b))
  have mean : Tendsto (fun T => (∑ b ∈ range q, P b T) / q - D T) atTop (𝓝 0) :=
    pooled q m u hq hu
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := (total.div_const (q : ℝ)).add mean
  change Tendsto (fun T => P a T - D T) atTop (𝓝 0)
  convert h using 1
  · funext T
    simp [sum_sub_distrib, nsmul_eq_mul]
    field_simp
    <;> ring
  · simp

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H2_R1_H2_R1
