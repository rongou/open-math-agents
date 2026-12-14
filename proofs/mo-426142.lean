import OMAStatements.S_mo_426142

open OMA.S_mo_426142

theorem OMA.solution : type_of% @OMA.S_mo_426142.main := by
  have h1 : ∀ (X : Type) [MetricSpace X], IsTwoPointHomogeneous X → IsNice X := by
    intro X _ h2 p q
    exact h2 p q q p (dist_comm p q)
  have h2 : ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y],
      IsNice X → IsNice Y → IsNice (X × Y) := by
    intro X Y _ _ hX hY p q
    rcases hX p.1 q.1 with ⟨f, hf1, hf2⟩
    rcases hY p.2 q.2 with ⟨g, hg1, hg2⟩
    refine ⟨{
      toEquiv := f.toEquiv.prodCongr g.toEquiv
      isometry_toFun := by
        intro a b
        change edist (f a.1, g a.2) (f b.1, g b.2) = edist a b
        simp only [Prod.edist_eq, f.edist_eq, g.edist_eq]
    }, ?_, ?_⟩
    · exact Prod.ext hf1 hg1
    · exact Prod.ext hf2 hg2
  have hR : IsNice ℝ := by
    intro p q
    refine ⟨{
      toEquiv := {
        toFun := fun x => p + q - x
        invFun := fun x => p + q - x
        left_inv := fun x => by ring
        right_inv := fun x => by ring
      }
      isometry_toFun := by
        intro x y
        change edist (p + q - x) (p + q - y) = edist x y
        simp only [edist_dist, Real.dist_eq]
        congr 1
        have : p + q - x - (p + q - y) = -(x - y) := by ring
        rw [this, abs_neg]
    }, by change p + q - p = q; ring, by change p + q - q = p; ring⟩
  refine ⟨h1, h2, h2 ℝ ℝ hR hR, ?_⟩
  intro h2ph
  have hd : dist ((0 : ℝ), (0 : ℝ)) (1, 0) = dist ((0 : ℝ), (0 : ℝ)) (1, 1) := by
    simp [Prod.dist_eq, Real.dist_eq]
  rcases h2ph (0, 0) (1, 0) (0, 0) (1, 1) hd with ⟨f, hf0, hf1⟩
  -- Both (1/2, 0) and (1/2, 1/2) are midpoints of (0,0) and (1,0),
  -- whereas (1/2, 1/2) is the unique midpoint of (0,0) and (1,1) in the sup metric.
  have hmid : ∀ z : ℝ × ℝ,
      dist ((0 : ℝ), (0 : ℝ)) z = 1 / 2 → dist ((1 : ℝ), (1 : ℝ)) z = 1 / 2 →
      z = (1 / 2, 1 / 2) := by
    intro ⟨x, y⟩ h0 h1
    simp only [Prod.dist_eq, Real.dist_eq, zero_sub, abs_neg] at h0 h1
    have hx0 : |x| ≤ 1 / 2 := le_trans (le_max_left _ _) (le_of_eq h0)
    have hy0 : |y| ≤ 1 / 2 := le_trans (le_max_right _ _) (le_of_eq h0)
    have hx1 : |1 - x| ≤ 1 / 2 := le_trans (le_max_left _ _) (le_of_eq h1)
    have hy1 : |1 - y| ≤ 1 / 2 := le_trans (le_max_right _ _) (le_of_eq h1)
    rw [abs_le] at hx0 hy0 hx1 hy1
    exact Prod.ext (by linarith) (by linarith)
  have hm1 : f (1 / 2, 0) = (1 / 2, 1 / 2) := by
    apply hmid
    · rw [← hf0, f.dist_eq]
      norm_num [Prod.dist_eq, Real.dist_eq]
    · rw [← hf1, f.dist_eq]
      norm_num [Prod.dist_eq, Real.dist_eq]
  have hm2 : f (1 / 2, 1 / 2) = (1 / 2, 1 / 2) := by
    apply hmid
    · rw [← hf0, f.dist_eq]
      norm_num [Prod.dist_eq, Real.dist_eq]
    · rw [← hf1, f.dist_eq]
      norm_num [Prod.dist_eq, Real.dist_eq]
  have heq : ((1 / 2 : ℝ), (0 : ℝ)) = (1 / 2, 1 / 2) := f.injective (hm1.trans hm2.symm)
  have : (0 : ℝ) = 1 / 2 := congr_arg Prod.snd heq
  norm_num at this
