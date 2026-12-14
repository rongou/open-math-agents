import OMAStatements.S_arxiv_2112_11795
import Mathlib.Analysis.Convex.StrictCombination

namespace OMA.S_arxiv_2112_11795.Proof

open OMA.S_arxiv_2112_11795

-- Simplifies the proof originally merged in Left to Solve PR #117032.
/-- In a strictly convex space, if a convex combination of vectors of norm at most `‖y‖`
equals `y`, then every vector with positive weight equals `y`. -/
lemma strict_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {ι : Type*} (t : Finset ι) (w : ι → ℝ) (v : ι → X) (y : X)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1) (hv : ∀ i ∈ t, ‖v i‖ ≤ ‖y‖)
    (hy : ∑ i ∈ t, w i • v i = y) : ∀ i ∈ t, 0 < w i → v i = y := by
  classical
  intro i hi hwi
  have hs : ∀ j ∈ t, w j ≠ 0 → v j = v i := by
    intro j hj hwj
    by_contra h
    have hn := norm_sum_lt_of_strictConvexSpace hw hsum hj hi h hwj hwi.ne' hv
    rw [hy] at hn
    exact lt_irrefl _ hn
  have e : (∑ j ∈ t, w j • v j) = ∑ j ∈ t, w j • v i := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : w j = 0
    · simp [h]
    · rw [hs j hj h]
  rw [← Finset.sum_smul, hsum, one_smul, hy] at e
  exact e.symm
lemma convex_fix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    Convex ℝ {T : X →L[ℝ] X | T x = x} := by
  intro T₁ h₁ T₂ h₂ a b _ _ hab
  have h₁' : T₁ x = x := h₁
  have h₂' : T₂ x = x := h₂
  show (a • T₁ + b • T₂) x = x
  calc (a • T₁ + b • T₂) x = a • T₁ x + b • T₂ x := rfl
    _ = x := by rw [h₁', h₂', ← add_smul, hab, one_smul]

end OMA.S_arxiv_2112_11795.Proof

open OMA.S_arxiv_2112_11795 OMA.S_arxiv_2112_11795.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11795.main := by
  intro X _ _ _ S Y hS
  have key : stabilizer (convexHull ℝ S) Y = convexHull ℝ (stabilizer S Y) := by
    apply Set.Subset.antisymm
    · rintro T ⟨hT, hfix⟩
      rw [convexHull_eq] at hT
      obtain ⟨ι, t, w, z, hw, hsum, hz, rfl⟩ := hT
      classical
      rw [← Finset.centerMass_filter_ne_zero]
      have hsum' : ∑ i ∈ t.filter (fun i => w i ≠ 0), w i = 1 := by
        rw [Finset.sum_filter_ne_zero]; exact hsum
      apply Finset.centerMass_mem_convexHull
      · intro i hi; exact hw i (Finset.mem_filter.1 hi).1
      · rw [hsum']; exact one_pos
      · intro i hi
        obtain ⟨hit, hne⟩ := Finset.mem_filter.1 hi
        refine ⟨hz i hit, fun y hy => ?_⟩
        have hpos : 0 < w i := lt_of_le_of_ne (hw i hit) (Ne.symm hne)
        refine strict_aux t w (fun j => z j y) y hw hsum (fun j hj => hS _ (hz j hj) y) ?_ i hit hpos
        have := hfix y hy
        rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at this
        have e : (∑ i ∈ t, w i • z i) y = ∑ i ∈ t, w i • z i y := by simp
        rw [← e]; exact this
    · have h1 : convexHull ℝ (stabilizer S Y) ⊆ convexHull ℝ S :=
        convexHull_mono (fun T hT => hT.1)
      intro T hT
      refine ⟨h1 hT, fun y hy => ?_⟩
      have : convexHull ℝ (stabilizer S Y) ⊆ {T : X →L[ℝ] X | T y = y} :=
        convexHull_min (fun T hT => hT.2 y hy) (convex_fix y)
      exact this hT
  refine ⟨key, ?_⟩
  ext x
  show (∀ T ∈ stabilizer S Y, T x = x) ↔ (∀ T ∈ stabilizer (convexHull ℝ S) Y, T x = x)
  rw [key]
  constructor
  · intro h T hT
    have : convexHull ℝ (stabilizer S Y) ⊆ {T : X →L[ℝ] X | T x = x} :=
      convexHull_min (fun T hT => h T hT) (convex_fix x)
    exact this hT
  · intro h T hT
    exact h T (subset_convexHull ℝ _ hT)

