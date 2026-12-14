import OMAReductions.R_Erdos910_erdos_910_parts_ii_R1

/-! Adjoin any subset of the boundary line to the open upper half-plane.
Every resulting set is connected, and an open ball contains an injective continuous
image of the entire plane. -/

open Set Cardinal
open scoped Cardinal

private def halfPlaneWith (s : Set ℝ) : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Ioi 0 ∪ s ×ˢ {0}

private theorem halfPlane_connected (s : Set ℝ) : IsConnected (halfPlaneWith s) := by
  apply (isConnected_univ.prod (isConnected_Ioi (a := (0 : ℝ)))).subset_closure
    subset_union_left
  rw [closure_prod_eq, closure_univ, closure_Ioi]
  exact union_subset (prod_mono_right Ioi_subset_Ici_self)
    (Set.prod_mono (subset_univ _) (singleton_subset_iff.mpr (by simp)))

private theorem halfPlane_injective : Function.Injective halfPlaneWith := by
  intro s t h
  ext x
  simpa [halfPlaneWith] using Set.ext_iff.mp h (x, 0)

theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_ii_R1.H1 := by
  intro n X _ hn hi
  obtain ⟨x, hx⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let plane (p : ℝ × ℝ) := p.1 • EuclideanSpace.single i (1 : ℝ) +
    p.2 • EuclideanSpace.single j (1 : ℝ)
  have hplane : Function.Injective plane := by
    intro p q h
    apply Prod.ext
    · simpa [plane, hij] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
    · simpa [plane, hij.symm] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) h
  let ball := OpenPartialHomeomorph.univBall x r
  let f := ball ∘ plane
  have hf : Continuous f := (OpenPartialHomeomorph.continuous_univBall x r).comp (by fun_prop)
  have hinj : Function.Injective f :=
    (injOn_univ.mp (by simpa [ball] using ball.injOn)).comp hplane
  have hX (p) : f p ∈ X := hball (by
    rw [← OpenPartialHomeomorph.univBall_target x hr]
    exact ball.map_source (by simp [ball]))
  let F (s : Set ℝ) : {Y : Set (EuclideanSpace ℝ (Fin n)) |
      Y ⊆ X ∧ IsConnected Y ∧ Y.Nontrivial} :=
    ⟨f '' halfPlaneWith s, image_subset_iff.mpr (fun p _ => hX p),
      (halfPlane_connected s).image _ hf.continuousOn,
      Set.Nontrivial.image (show (halfPlaneWith s).Nontrivial from
        ⟨(0, 1), by simp [halfPlaneWith], (1, 1), by simp [halfPlaneWith], by norm_num⟩) hinj⟩
  have hF : Function.Injective F := fun _ _ h =>
    halfPlane_injective (Set.image_injective.mpr hinj (congrArg Subtype.val h))
  calc 𝔠 < 2 ^ 𝔠 := cantor _
       _ = #(Set ℝ) := by rw [mk_set, mk_real]
       _ ≤ _ := mk_le_of_injective hF
