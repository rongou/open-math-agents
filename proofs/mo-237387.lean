import OMAStatements.S_mo_237387
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186w4A

open OMA.S_mo_237387

theorem scs_of {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsStrictlyConvexBall X) : StrictConvexSpace ℝ X :=
  StrictConvexSpace.of_norm_add_ne_two (fun x y hx hy hxy => (h x y hx hy hxy).ne)

theorem extreme_of {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsStrictlyConvexBall X) (z : X) (hz : ‖z‖ = 1) :
    z ∈ Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) := by
  have := scs_of h
  refine ⟨by simp [hz], ?_⟩
  intro x hx y hy hzs
  by_cases hxy : x = y
  · subst hxy
    rw [openSegment_same] at hzs
    exact hzs.symm
  · exfalso
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzs
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    have hy' : ‖y‖ ≤ 1 := by simpa using hy
    have := norm_combo_lt_of_ne hx' hy' hxy ha hb hab
    linarith

theorem uniq_of {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsStrictlyConvexBall X) (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (x y : X)
    (hx : x ∈ Metric.closedBall (0 : X) 1) (hy : y ∈ Metric.closedBall (0 : X) 1)
    (hfx : f x = 1) (hfy : f y = 1) : x = y := by
  have := scs_of h
  by_contra hxy
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  have hlt := norm_combo_lt_of_ne hx' hy' hxy (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hval : f ((1/2 : ℝ) • x + (1/2 : ℝ) • y) = 1 := by
    simp [map_add, map_smul, hfx, hfy]; norm_num
  have h1 := f.le_opNorm ((1/2 : ℝ) • x + (1/2 : ℝ) • y)
  rw [hval] at h1
  have h2 : ‖f‖ * ‖(1/2 : ℝ) • x + (1/2 : ℝ) • y‖ < 1 := by
    calc ‖f‖ * ‖(1/2 : ℝ) • x + (1/2 : ℝ) • y‖ ≤ 1 * ‖(1/2 : ℝ) • x + (1/2 : ℝ) • y‖ :=
          mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      _ < 1 := by linarith
  have : (1:ℝ) ≤ |1| := le_abs_self 1
  simp at h1
  linarith

theorem part2 (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : IsStrictlyConvexBall X) (hs : IsSmoothUnitSphere X)
    (F : Set (X →L[ℝ] ℝ))
    (hF : F ⊆ Set.extremePoints ℝ (Metric.closedBall (0 : X →L[ℝ] ℝ) 1))
    (hatt : ∀ f ∈ F, ∃ x ∈ Metric.closedBall (0 : X) 1, f x = 1) :
    (∃ φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1), Function.Injective φ) ∧
    (¬ Countable F → ¬ Countable (Set.extremePoints ℝ (Metric.closedBall (0 : X) 1))) := by
  have hnf : ∀ f ∈ F, ‖f‖ ≤ 1 := fun f hf => by
    have := (hF hf).1
    simpa using this
  have hnorm : ∀ f ∈ F, ∀ x ∈ Metric.closedBall (0 : X) 1, f x = 1 → ‖x‖ = 1 := by
    intro f hf x hx hfx
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    have h1 := f.le_opNorm x
    rw [hfx] at h1
    simp at h1
    have : ‖f‖ * ‖x‖ ≤ ‖x‖ := by
      calc ‖f‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hnf f hf) (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    linarith
  choose g hg1 hg2 using hatt
  let φ : F → Set.extremePoints ℝ (Metric.closedBall (0 : X) 1) := fun f =>
    ⟨g f.1 f.2, extreme_of h _ (hnorm f.1 f.2 _ (hg1 f.1 f.2) (hg2 f.1 f.2))⟩
  have hinj : Function.Injective φ := by
    intro f1 f2 he
    have he' : g f1.1 f1.2 = g f2.1 f2.2 := congrArg Subtype.val he
    apply Subtype.ext
    apply hs (g f1.1 f1.2) (hnorm f1.1 f1.2 _ (hg1 f1.1 f1.2) (hg2 f1.1 f1.2)) f1.1 f2.1
      (hnf _ f1.2) (hnf _ f2.2) (hg2 f1.1 f1.2)
    rw [he']; exact hg2 f2.1 f2.2
  refine ⟨⟨φ, hinj⟩, fun hc hc2 => hc ?_⟩
  exact hinj.countable

theorem part3 (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsStrictlyConvexBall H ∧
      (∀ y : H, ‖y‖ = 1 →
        y ∈ Set.extremePoints ℝ (Metric.closedBall (0 : H) 1) ∧
        ∀ x ∈ Metric.closedBall (0 : H) 1, inner ℝ y x = 1 ↔ x = y) := by
  have hsc : IsStrictlyConvexBall H := by
    intro x y hx hy hxy
    have := norm_combo_lt_of_ne hx.le hy.le hxy (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    have e : (1/2 : ℝ) • x + (1/2 : ℝ) • y = (1/2 : ℝ) • (x + y) := by
      rw [smul_add]
    rw [e, norm_smul] at this
    norm_num at this
    linarith
  refine ⟨hsc, fun y hy => ⟨extreme_of hsc y hy, fun x hx => ?_⟩⟩
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  constructor
  · intro hin
    have e := norm_sub_sq_real x y
    rw [real_inner_comm, hin, hy] at e
    have h0 : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  · rintro rfl
    rw [real_inner_self_eq_norm_sq, hy]; norm_num

theorem part4 :
    ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 ∧
      ((1 : ℝ), (0 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧
      ContinuousLinearMap.fst ℝ ℝ ℝ ((1 : ℝ), (0 : ℝ)) = 1 ∧
      ((1 : ℝ), (0 : ℝ)) ∉ Set.extremePoints ℝ (Metric.closedBall (0 : ℝ × ℝ) 1) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    simpa using norm_fst_le x
  · simp [Prod.norm_def]
  · intro hext
    have hm1 : ((1 : ℝ), (1 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
      simp [Prod.norm_def]
    have hm2 : ((1 : ℝ), (-1 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
      simp [Prod.norm_def]
    have hseg : ((1 : ℝ), (0 : ℝ)) ∈ openSegment ℝ ((1 : ℝ), (1 : ℝ)) ((1 : ℝ), (-1 : ℝ)) :=
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
    have := hext.2 hm1 hm2 hseg
    have := congrArg Prod.snd this
    norm_num at this

end OMA.X186w4A

theorem OMA.solution : type_of% @OMA.S_mo_237387.main :=
  ⟨fun _ _ _ h => ⟨OMA.X186w4A.extreme_of h, OMA.X186w4A.uniq_of h⟩,
   fun X _ _ h hs F hF hatt => OMA.X186w4A.part2 X h hs F hF hatt,
   fun H _ _ => OMA.X186w4A.part3 H,
   OMA.X186w4A.part4⟩
