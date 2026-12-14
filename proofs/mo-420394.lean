import OMAStatements.S_mo_420394

open Set
open scoped Pointwise BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_420394.main := by
  classical
  intro n hn C D hC hD cC cD hd
  let E := Fin n → ℝ
  have hones : (fun _ : Fin n => (1 : ℝ)) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    norm_num at this
  rcases C.eq_empty_or_nonempty with rfl | hCn
  · exact ⟨_, hones, by simp⟩
  rcases D.eq_empty_or_nonempty with rfl | hDn
  · exact ⟨_, hones, by simp⟩
  let S : Set E := D - C
  have hs : Convex ℝ S := cD.sub cC
  have h0 : (0 : E) ∉ S := hd.symm.zero_notMem_sub_set
  obtain ⟨c, hc⟩ := hCn
  obtain ⟨d, hd'⟩ := hDn
  have hx : d - c ∈ S := sub_mem_sub hd' hc
  have hsep : ∃ f : E →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ x ∈ S, f x ≤ 0 := by
    by_cases hi : (interior S).Nonempty
    · obtain ⟨f, hf, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point
        hs (fun h => h0 (interior_subset h)) hi
      refine ⟨f.toLinearMap, ?_, fun x hx' => ?_⟩
      · intro h
        apply hf
        ext x
        exact congrArg (fun g : E →ₗ[ℝ] ℝ => g x) h
      · simpa using hle x hx'
    · let A := affineSpan ℝ S
      have hA : A ≠ ⊤ := fun h => hi (hs.interior_nonempty_iff_affineSpan_eq_top.mpr h)
      have hxA : d - c ∈ A := subset_affineSpan ℝ S hx
      have hdir : A.direction ≠ ⊤ := fun h =>
        hA ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_, hxA⟩).mp h)
      obtain ⟨f, hf, hk⟩ := A.direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hdir)
      have hconst : ∀ x ∈ S, f x = f (d - c) := by
        intro x hx'
        have hm := hk (A.vsub_mem_direction (subset_affineSpan ℝ S hx') hxA)
        change f (x - (d - c)) = 0 at hm
        rw [map_sub] at hm
        exact sub_eq_zero.mp hm
      by_cases hz : f (d - c) ≤ 0
      · exact ⟨f, hf, fun x hx' => (hconst x hx').trans_le hz⟩
      · refine ⟨-f, neg_ne_zero.mpr hf, fun x hx' => ?_⟩
        have := hconst x hx'
        change -f x ≤ 0
        linarith
  obtain ⟨f, hf, hle⟩ := hsep
  let a : E := fun i => f (Pi.single i 1)
  have ha : ∀ x : E, dotProduct a x = f x := by
    intro x
    have hx' : (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) = x := by
      ext j
      simp [Pi.single_apply, Finset.sum_ite_eq', Pi.smul_apply]
    calc
      dotProduct a x = ∑ i : Fin n, f (x i • Pi.single i (1 : ℝ)) := by
        unfold dotProduct a
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        exact mul_comm _ _
      _ = f (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) := by rw [map_sum]
      _ = f x := congrArg f hx'
  refine ⟨a, ?_, fun x hx' y hy => ?_⟩
  · intro h
    apply hf
    apply LinearMap.ext
    intro x
    change f x = 0
    rw [← ha, h]
    simp
  · rw [ha, ha]
    have hh := hle (y - x) (sub_mem_sub hy hx')
    rw [map_sub] at hh
    exact sub_nonpos.mp hh
