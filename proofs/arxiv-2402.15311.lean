import OMAStatements.S_arxiv_2402_15311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  classical
  have hwcont (j : V) :
      ContinuousOn (fun t : ℝ => u t j - v t j) (Set.Ici 0) := by
    intro t ht
    exact ((hu t ht j).sub (hv t ht j)).continuousWithinAt
  intro T hT i
  let S : Set ℝ := {t | ∀ j, 0 ≤ u t j - v t j}
  have hclosed : IsClosed (S ∩ Set.Icc 0 T) := by
    have hcont (j : V) :
        Continuous (fun t : Set.Icc (0 : ℝ) T => u (t : ℝ) j - v (t : ℝ) j) := by
      exact continuousOn_iff_continuous_domRestrict.mp
        ((hwcont j).mono (fun _ hx => hx.1))
    have hC : IsClosed {t : Set.Icc (0 : ℝ) T | ∀ j, 0 ≤ u (t : ℝ) j - v (t : ℝ) j} := by
      have heq :
          {t : Set.Icc (0 : ℝ) T | ∀ j, 0 ≤ u (t : ℝ) j - v (t : ℝ) j} =
            ⋂ j : V, {t : Set.Icc (0 : ℝ) T | 0 ≤ u (t : ℝ) j - v (t : ℝ) j} := by
        ext t
        simp
      rw [heq]
      exact isClosed_iInter fun j => isClosed_le continuous_const (hcont j)
    have himage :
        (fun t : Set.Icc (0 : ℝ) T => (t : ℝ)) ''
            {t : Set.Icc (0 : ℝ) T | ∀ j, 0 ≤ u (t : ℝ) j - v (t : ℝ) j} =
          S ∩ Set.Icc 0 T := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x.property⟩
      · rintro ⟨htS, htD⟩
        exact ⟨⟨t, htD⟩, htS, rfl⟩
    rw [← himage]
    exact (hC.isCompact.image continuous_subtype_val).isClosed
  have hzero : 0 ∈ S := fun j => sub_nonneg.mpr (h0 j)
  have hsub : Set.Icc 0 T ⊆ S := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsWithin hzero
    intro t ht
    rcases ht with ⟨htS, ht0, htT⟩
    have hcoord : ∀ j : V, ∀ᶠ s in nhdsWithin t (Set.Ioi t), 0 < u s j - v s j := by
      intro j
      by_cases hz : u t j - v t j = 0
      · have hsum : (∑ k ∈ N j, a t j k * (v t k - v t j)) ≤
            ∑ k ∈ N j, a t j k * (u t k - u t j) := by
          apply Finset.sum_le_sum
          intro k hk
          apply mul_le_mul_of_nonneg_left _ (ha t ht0 j k hk)
          have hk' := htS k
          linarith
        have hpos : 0 < du t j - dv t j := by
          have hlt := hineq t ht0 j
          linarith
        have hder : HasDerivWithinAt (fun s : ℝ => u s j - v s j)
            (du t j - dv t j) (Set.Ici 0) t :=
          (hu t ht0 j).sub (hv t ht0 j)
        have htend : Filter.Tendsto (slope (fun s : ℝ => u s j - v s j) t)
            (nhdsWithin t (Set.Ioi t)) (nhds (du t j - dv t j)) := by
          refine (hasDerivWithinAt_iff_tendsto_slope.mp hder).mono_left ?_
          exact nhdsWithin_mono t
            (fun s hs => ⟨ht0.trans hs.le, ne_of_gt hs⟩)
        filter_upwards [htend.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with s hs hst
        change 0 < slope (fun s : ℝ => u s j - v s j) t s at hs
        rw [slope_def_field] at hs
        have hnum := (lt_div_iff₀ (sub_pos.mpr hst)).mp hs
        simpa [hz] using hnum
      · have hpos : 0 < u t j - v t j :=
          lt_of_le_of_ne (htS j) (Ne.symm hz)
        have hc : ContinuousWithinAt (fun s : ℝ => u s j - v s j)
            (Set.Ioi t) t :=
          (hwcont j t ht0).mono (fun s hs => ht0.trans hs.le)
        filter_upwards [hc.eventually (Ioi_mem_nhds hpos)] with s hs
        exact hs
    filter_upwards [Filter.eventually_all.2 hcoord] with s hs
    exact fun j => (hs j).le
  exact sub_nonneg.mp (hsub ⟨hT, le_rfl⟩ i)
