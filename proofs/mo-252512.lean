import OMAStatements.S_mo_252512

open Finset
open scoped BigOperators

namespace BinaryMartingaleStabilityHelpers

open BinaryMartingaleStability

private lemma probability_bounds {a b x : ℝ} (ab : a < b) (hx : a ≤ x ∧ x ≤ b) :
    0 ≤ probability a b x ∧ probability a b x ≤ 1 := by
  have hd : 0 < b - a := sub_pos.mpr ab
  unfold probability
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right hx.2 a)⟩

private lemma monotone_nonneg {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hq : 0 ≤ q ∧ q ≤ 1) (u v : Bool) : 0 ≤ monotonePlan p q u v := by
  cases u <;> cases v <;> simp [monotonePlan]
  · exact ⟨hp.2, hq.2⟩
  · exact ⟨hp.1, hq.1⟩

private lemma monotone_row (p q : ℝ) (u : Bool) :
    (∑ v, monotonePlan p q u v) = mass p u := by
  rcases le_total p q with h | h <;> cases u
  all_goals
    have hn := sub_nonneg.mpr h
    have hp := sub_nonpos.mpr h
    simp [monotonePlan, mass, *]

private lemma monotone_column (p q : ℝ) (v : Bool) :
    (∑ u, monotonePlan p q u v) = mass q v := by
  rcases le_total p q with h | h <;> cases v
  all_goals
    have hn := sub_nonneg.mpr h
    have hp := sub_nonpos.mpr h
    simp [monotonePlan, mass, *]

private lemma endpoint_gaps {a b : ℝ} (ab : a ≤ b) :
    |a - b| = b - a ∧ |b - a| = b - a := by
  have h := abs_of_nonneg (sub_nonneg.mpr ab)
  exact ⟨(abs_sub_comm a b).trans h, h⟩

private lemma local_cost {a b : ℝ} (ab : a ≤ b) (p q d : ℝ) :
    (∑ u, ∑ v, monotonePlan p q u v * (d + |endpoint a b u - endpoint a b v|)) =
      d + (b - a) * |p - q| := by
  obtain ⟨hab, hba⟩ := endpoint_gaps ab
  rcases le_total p q with h | h
  all_goals
    have hn := sub_nonneg.mpr h
    have hp := sub_nonpos.mpr h
    first | rw [abs_of_nonpos hp] | rw [abs_of_nonneg hn]
    simp [monotonePlan, endpoint, *]
    ring

private lemma inward_distance {ε : ℝ} (lo : 0 ≤ ε) (hi : ε ≤ 1 / 2)
    (old row : Bool) :
    |endpoint 0 1 old - inwardEndpoint ε row| = if old = row then ε else 1 - ε := by
  have hn : 0 ≤ 1 - ε := by linarith
  have hd : 1 - (1 - ε) = ε := by ring
  have he : |ε - 1| = 1 - ε := (abs_sub_comm ε 1).trans (abs_of_nonneg hn)
  cases old <;> cases row <;>
    simp [endpoint, inwardEndpoint, hd, he, abs_of_nonneg lo, abs_of_nonneg hn]

private lemma inward_weighted_distance {ε : ℝ} (lo : 0 ≤ ε) (hi : ε ≤ 1 / 2) :
    (∑ row, ∑ term, inwardMass ε row term *
      |endpoint 0 1 term - inwardEndpoint ε row|) = 2 * ε * (1 - ε) := by
  simp only [inward_distance lo hi, Fintype.sum_bool]
  simp [inwardMass, inwardEndpoint, mass]
  ring

end BinaryMartingaleStabilityHelpers

open BinaryMartingaleStability BinaryMartingaleStabilityHelpers

theorem OMA.solution : type_of% @OMA.S_mo_252512.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b x p ab
    simp [mass, endpoint, probability, eq_div_iff (sub_ne_zero.mpr ab.ne')]
    constructor <;> intro h <;> nlinarith
  · intro a b p q ab plan nonneg left right
    have hp : p = plan true true + plan true false := by
      simpa [mass] using (left true).symm
    have hq : q = plan true true + plan false true := by
      simpa [mass] using (right true).symm
    obtain ⟨hab, hba⟩ := endpoint_gaps ab
    have hcost : twoPointCost a b plan = (b - a) * (plan true false + plan false true) := by
      simp [twoPointCost, endpoint, hab, hba]
      ring
    have hdiff : p - q = plan true false - plan false true := by
      rw [hp, hq]
      ring
    rw [hcost, hdiff]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ab)
    exact abs_le.mpr ⟨by linarith [nonneg true false], by linarith [nonneg false true]⟩
  · intro I J a b ab x y hx hy source hs i j u v
    exact mul_nonneg (hs i j)
      (monotone_nonneg (probability_bounds ab (hx i)) (probability_bounds ab (hy j)) u v)
  · intro I J _ _ a b x y source
    constructor
    · intro i u
      simp only [liftPlan, ← Finset.mul_sum, monotone_row, ← Finset.sum_mul]
    · intro j v
      simp only [liftPlan, ← Finset.mul_sum, monotone_column, ← Finset.sum_mul]
  · intro I J _ _ a b ab x y source
    simp only [pairCost, sourceCost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hd : 0 < b - a := sub_pos.mpr ab
    have hdiff : (x i - a) - (y j - a) = x i - y j := by ring
    have habs : (b - a) * |probability a b (x i) - probability a b (y j)| =
        |x i - y j| := by
      rw [mul_comm, probability, probability, div_sub_div_same, hdiff, abs_div,
        abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
    simp only [liftPlan, mul_assoc, ← Finset.mul_sum]
    rw [local_cost ab.le, habs]
    ring
  · intro ε lo hi
    constructor
    · intro old row
      rw [inward_distance lo hi]
      split <;> linarith
    · intro old
      simp [inward_distance lo hi]
  · intro ε lo hi repair nonnegative columns
    have hpoint (old row term : Bool) :
        |endpoint 0 1 term - inwardEndpoint ε row| ≤
          |endpoint 0 1 old - inwardEndpoint ε row| +
            |endpoint 0 1 old - endpoint 0 1 term| := by
      rw [abs_sub_comm (endpoint 0 1 old) (endpoint 0 1 term), add_comm]
      exact abs_sub_le _ _ _
    calc
      2 * ε * (1 - ε) =
          ∑ row, ∑ term, inwardMass ε row term * |endpoint 0 1 term - inwardEndpoint ε row| :=
        (inward_weighted_distance lo hi).symm
      _ = ∑ old, ∑ row, ∑ term, repair old row term *
            |endpoint 0 1 term - inwardEndpoint ε row| := by
        simp only [← columns, Fintype.sum_bool]
        ring
      _ ≤ repairCost ε repair := by
        unfold repairCost
        exact Finset.sum_le_sum fun old _ => Finset.sum_le_sum fun row _ =>
          Finset.sum_le_sum fun term _ =>
            mul_le_mul_of_nonneg_left (hpoint old row term) (nonnegative old row term)
  · intro ε lo hi
    refine ⟨?_, ?_, ?_⟩
    · intro old row term
      cases old <;> cases row <;> cases term <;>
        simp [diagonalRepair, inwardMass, inwardEndpoint, mass] <;> linarith
    · intro row term
      cases term <;> simp [diagonalRepair]
    · intro old
      cases old <;> simp [diagonalRepair, inwardMass, inwardEndpoint, mass] <;> ring
  · intro ε lo hi
    simp only [repairCost, inward_distance lo hi, Fintype.sum_bool]
    simp [diagonalRepair, endpoint, inwardMass, inwardEndpoint, mass]
    ring
