import OMAStatements.S_mo_121899

open Geometry

namespace OMA

abbrev SegmentAmbient := Fin 1 → ℝ

def puncturedPointComplex (A : Set SegmentAmbient) : SimplicialComplex ℝ SegmentAmbient :=
  SimplicialComplex.ofErase
    {s | (s : Set SegmentAmbient).Subsingleton ∧ (s : Set SegmentAmbient) ⊆ A}
    (by
      intro s hs
      let : Subsingleton (↑s : Type) := ⟨fun x y => Subtype.ext (hs.1 x.2 y.2)⟩
      exact affineIndependent_of_subsingleton ℝ _)
    (by
      intro s t hts hs
      have h : (t : Set SegmentAmbient) ⊆ s := Finset.coe_subset.mpr hts
      exact ⟨hs.1.anti h, h.trans hs.2⟩)
    (by
      intro s hs t ht
      rw [hs.1.convex.convexHull_eq, ht.1.convex.convexHull_eq]
      exact subset_convexHull ℝ _)

lemma puncturedPointComplex_faces (A : Set SegmentAmbient) :
    (puncturedPointComplex A).faces =
      {s : Finset SegmentAmbient | (s : Set SegmentAmbient).Subsingleton ∧
        (s : Set SegmentAmbient) ⊆ A} \ {∅} := rfl

lemma puncturedPointComplex_vertices (A : Set SegmentAmbient) :
    (puncturedPointComplex A).vertices = A := by
  classical
  ext x
  rw [SimplicialComplex.mem_vertices, puncturedPointComplex_faces]
  simp [Set.mem_sdiff]

lemma puncturedPointComplex_space (A : Set SegmentAmbient) :
    (puncturedPointComplex A).space ⊆ A := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp hx
  rw [puncturedPointComplex_faces] at hs
  rw [hs.1.1.convex.convexHull_eq] at hx
  exact hs.1.2 hx

lemma segment_finset_missing : ∃ (S : Finset SegmentAmbient) (p : SegmentAmbient),
    AffineIndependent ℝ ((↑) : S → SegmentAmbient) ∧
    p ∈ convexHull ℝ (S : Set SegmentAmbient) ∧ p ∉ S := by
  classical
  let a : SegmentAmbient := 0
  let b : SegmentAmbient := fun _ => 1
  have hab : a ≠ b := by
    intro h
    have h' := congrArg (fun v : SegmentAmbient => v (0 : Fin 1)) h
    norm_num [a, b] at h'
  let S : Finset SegmentAmbient := {a, b}
  have hS : AffineIndependent ℝ ((↑) : S → SegmentAmbient) := by
    let v : Fin 2 → SegmentAmbient := ![a, b]
    have he : (S : Set SegmentAmbient) = Set.range v := by
      ext x
      change x ∈ S ↔ ∃ i, v i = x
      constructor
      · intro hx
        rcases Finset.mem_insert.mp hx with hxa | hxb
        · exact ⟨0, hxa.symm⟩
        · exact ⟨1, (Finset.mem_singleton.mp hxb).symm⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [v, S]
    change AffineIndependent ℝ (Subtype.val : ↑(S : Set SegmentAmbient) → SegmentAmbient)
    rw [he]
    exact (affineIndependent_of_ne ℝ hab).range
  let f : ℝ →ᵃ[ℝ] SegmentAmbient := AffineMap.lineMap a b
  refine ⟨S, f (1 / 2), hS, ?_, ?_⟩
  · exact (convex_convexHull ℝ _).lineMap_mem
      (subset_convexHull ℝ _ (show a ∈ (S : Set SegmentAmbient) by simp [S]))
      (subset_convexHull ℝ _ (show b ∈ (S : Set SegmentAmbient) by simp [S]))
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, by norm_num⟩)
  · intro hp
    have hinj : Function.Injective f := AffineMap.lineMap_injective ℝ hab
    rcases Finset.mem_insert.mp hp with ha | hb
    · have h : f 0 = f (1 / 2) := (AffineMap.lineMap_apply_zero a b).trans ha.symm
      have := hinj h
      norm_num at this
    · have hb' := Finset.mem_singleton.mp hb
      have h : f 1 = f (1 / 2) := (AffineMap.lineMap_apply_one a b).trans hb'.symm
      have := hinj h
      norm_num at this

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121899.main) := by
  classical
  intro h
  obtain ⟨S, p, hS, hp, hpS⟩ := OMA.segment_finset_missing
  let C := convexHull ℝ (S : Set OMA.SegmentAmbient)
  let Y := OMA.puncturedPointComplex (C \ {p})
  obtain ⟨X, hYX, hX, hv⟩ := h 1 Y S hS ((OMA.puncturedPointComplex_space _).trans Set.sdiff_subset)
  have hY : Y.vertices = C \ {p} := OMA.puncturedPointComplex_vertices _
  have hnp : p ∉ X.vertices := by
    intro hpx
    rcases hv hpx with hy | hps
    · rw [hY] at hy
      exact hy.2 rfl
    · exact hpS hps
  have hpX : p ∈ X.space := hX.symm ▸ hp
  obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.mp hpX
  obtain ⟨a, ha⟩ := SimplicialComplex.nonempty_of_mem_faces hs
  have hav : a ∈ X.vertices := SimplicialComplex.mem_vertices.mpr
    (SimplicialComplex.down_closed hs (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a))
  have hpa : p ≠ a := fun e => hnp (e.symm ▸ hav)
  have hsub : convexHull ℝ (s : Set OMA.SegmentAmbient) ⊆ insert p (s : Set OMA.SegmentAmbient) := by
    intro x hx
    by_cases hxp : x = p
    · exact Set.mem_insert_iff.mpr (Or.inl hxp)
    · have hxC : x ∈ C := by
        change x ∈ convexHull ℝ (S : Set OMA.SegmentAmbient)
        rw [← hX]
        exact SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hx⟩
      have hxY : x ∈ Y.vertices := by
        rw [hY]
        exact ⟨hxC, hxp⟩
      have hxX : x ∈ X.vertices := SimplicialComplex.mem_vertices.mpr
        (hYX (SimplicialComplex.mem_vertices.mp hxY))
      exact Set.mem_insert_iff.mpr (Or.inr ((X.vertex_mem_convexHull_iff hxX hs).mp hx))
  have hseg := ((convex_convexHull ℝ (s : Set OMA.SegmentAmbient)).segment_subset
    hps (subset_convexHull ℝ _ ha)).trans hsub
  rw [segment_eq_image_lineMap] at hseg
  exact (Set.Icc_infinite (show (0 : ℝ) < 1 from zero_lt_one)).image
    (AffineMap.lineMap_injective ℝ hpa).injOn ((s.finite_toSet.insert p).subset hseg)
