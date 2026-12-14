import OMAStatements.S_mo_275129
import Mathlib

namespace OMA.S_mo_275129

private lemma weights (s : Finset ℝ) (f : ℝ → ℝ) : ∃ w : ℝ → ℝ, ∀ t ∈ s,
    (∑ x ∈ s, if x ≤ t then w x else 0) = f t := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨w,hw⟩ := ih
    let v (x : ℝ) := if x = a then f a - ∑ z ∈ s, w z else w x
    refine ⟨v, fun t ht => ?_⟩
    rw [Finset.sum_insert (fun h => lt_irrefl a (ha a h)),
      Finset.sum_congr rfl (fun x hx => show (if x ≤ t then v x else 0) =
        (if x ≤ t then w x else 0) by simp only [v, if_neg (ha x hx).ne])]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have hs : (∑ x ∈ s, if x ≤ t then w x else 0) = ∑ x ∈ s, w x :=
        Finset.sum_congr rfl fun x hx => if_pos (ha x hx).le
      simp [v, hs]
    · simpa [not_le.mpr (ha t ht)] using hw t ht

private lemma intervalWeights (s : Finset ℝ) (f : ℝ →ₗ[ℚ] ℝ) : ∃ w : ℝ → ℝ,
    ∀ l ∈ s, ∀ r ∈ s, l ≤ r → f (r-l) = ∑ x ∈ s, if l < x ∧ x ≤ r then w x else 0 := by
  obtain ⟨w,h⟩ := weights s f
  refine ⟨w, fun l hl r hr hle => ?_⟩
  rw [map_sub, ← h r hr, ← h l hl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all <;> linarith

private lemma grid (D : Finset Rect) (X Y : Finset ℝ) (w v : ℝ → ℝ) :
    (∑ c ∈ D, (∑ x ∈ X, if c.l < x ∧ x ≤ c.r then w x else 0) *
      (∑ y ∈ Y, if c.b < y ∧ y ≤ c.t then v y else 0)) =
    ∑ x ∈ X, ∑ y ∈ Y, (cover D x y : ℝ) * (w x * v y) := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc
    _ = ∑ c ∈ D, if c.contains x y then w x * v y else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold Rect.contains; split_ifs <;> simp_all
    _ = _ := by rw [← Finset.sum_filter]; simp [cover]

private lemma invariant (R S : Finset Rect) (h : ∀ x y, cover R x y = cover S x y)
    (f g : ℝ →ₗ[ℚ] ℝ) :
    (∑ c ∈ R, f (c.r-c.l) * g (c.t-c.b)) = ∑ c ∈ S, f (c.r-c.l) * g (c.t-c.b) := by
  classical
  let D := R ∪ S
  let X := D.image Rect.l ∪ D.image Rect.r
  let Y := D.image Rect.b ∪ D.image Rect.t
  obtain ⟨w,hw⟩ := intervalWeights X f
  obtain ⟨v,hv⟩ := intervalWeights Y g
  have key (T : Finset Rect) (ht : T ⊆ D) :
      (∑ c ∈ T, f (c.r-c.l) * g (c.t-c.b)) = ∑ x ∈ X, ∑ y ∈ Y, (cover T x y : ℝ) * (w x * v y) := by
    rw [← grid]
    apply Finset.sum_congr rfl
    intro c hc
    rw [hw c.l ?_ c.r ?_ c.lr.le, hv c.b ?_ c.t ?_ c.bt.le]
    all_goals
      first
      | exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ht hc))
      | exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ht hc))

  rw [key R Finset.subset_union_left, key S Finset.subset_union_right]
  simp_rw [h]

end OMA.S_mo_275129

open OMA.S_mo_275129 in
theorem OMA.solution : type_of% @OMA.S_mo_275129.main := by
  intro R S h hs a b
  rw [Finset.sum_sub_distrib, invariant R S h a b, invariant R S h b a, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro c hc
  rw [hs c hc]
  ring
