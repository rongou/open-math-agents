import OMAStatements.S_mo_480802

-- Credit: @bigdegenenergy
namespace OMA.R_mo_480802_R1

open OMA.S_mo_480802 Manifold
open scoped ContDiff Manifold

/-- Round locus, with a prescribed filling map, not just an unspecified filling.
Use the closed unit disk in the parametrizing four-plane. Its smooth boundary
is the unit sphere. The two choices of orientation on this connected sphere
are obtained using opposite constant ambient four-forms on the disk. -/
def H1 : Prop :=
  ∀ (M : TopCat) [T2Space M] [CompactSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    (f : M → Ambient) (formsM : M → AmbientForm 3)
    (c : Ambient) (r : ℝ) (ι : Space 4 →ₗᵢ[ℝ] Ambient),
    0 < r → IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f →
    Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM →
    Set.range f = (fun u : Space 4 => c + r • ι u) '' Metric.sphere 0 1 →
    let D := Metric.closedBall (0 : Space 4) 1
    let g : D → Ambient := fun u => c + r • ι u.val
    ∃ charts : ChartedSpace (EuclideanHalfSpace 4) D,
      letI := charts
      IsManifold (𝓡∂ 4) ∞ D ∧
        (𝓡∂ 4).boundary D = {u : D | u.val ∈ Metric.sphere 0 1} ∧
        IsSmoothEmbedding (𝓡∂ 4) (𝓡 6) ∞ g ∧
        ∃ vol : AmbientForm 4,
          Orients (fun w => mfderiv (𝓡∂ 4) (𝓡 6) g w) (fun _ => vol) ∧
          AgreesOnBoundary f g formsM (fun _ => vol)

/-- The remaining embedded images, excluding precisely single round spheres.
No connectedness, unknottedness or normal-framing assumption is imposed. -/
def H2 : Prop :=
  ∀ (M : TopCat) [T2Space M] [CompactSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    (f : M → Ambient) (formsM : M → AmbientForm 3),
    IsSmoothEmbedding (𝓡 3) (𝓡 6) ∞ f →
    Orients (fun x => mfderiv (𝓡 3) (𝓡 6) f x) formsM →
    (∀ (c : Ambient) (r : ℝ) (ι : Space 4 →ₗᵢ[ℝ] Ambient), 0 < r →
      Set.range f ≠ (fun u : Space 4 => c + r • ι u) '' Metric.sphere 0 1) →
    ∃ (W : TopCat) (charts : ChartedSpace (EuclideanHalfSpace 4) W),
      letI := charts
      T2Space W ∧ CompactSpace W ∧ IsManifold (𝓡∂ 4) ∞ W ∧
        ∃ (g : W → Ambient) (formsW : W → AmbientForm 4),
          IsSmoothEmbedding (𝓡∂ 4) (𝓡 6) ∞ g ∧
          Orients (fun w => mfderiv (𝓡∂ 4) (𝓡 6) g w) formsW ∧
          g '' (𝓡∂ 4).boundary W = Set.range f ∧
          AgreesOnBoundary f g formsM formsW

theorem main : H1 → H2 → type_of% @OMA.S_mo_480802.main := by
  intro disk other M _ _ _ _ f formsM hf ho
  by_cases h : ∃ (c : Ambient) (r : ℝ) (ι : Space 4 →ₗᵢ[ℝ] Ambient),
      0 < r ∧ Set.range f = (fun u : Space 4 => c + r • ι u) '' Metric.sphere 0 1
  · obtain ⟨c, r, ι, hr, himg⟩ := h
    let D := Metric.closedBall (0 : Space 4) 1
    let g : D → Ambient := fun u => c + r • ι u.val
    obtain ⟨charts, hman, hb, hg, vol, hvol, hmatch⟩ :=
      disk M f formsM c r ι hr hf ho himg
    let _ : ChartedSpace (EuclideanHalfSpace 4) D := charts
    refine ⟨TopCat.of D, charts, ?_, ?_, hman, g, fun _ => vol, hg, hvol, ?_, hmatch⟩
    · change T2Space D
      infer_instance
    · exact isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space 4) 1)
    · change g '' (𝓡∂ 4).boundary D = Set.range f
      rw [hb, himg]
      apply Set.Subset.antisymm
      · rintro y ⟨u, hu, rfl⟩
        exact ⟨u.val, hu, rfl⟩
      · rintro y ⟨u, hu, rfl⟩
        exact ⟨⟨u, Metric.sphere_subset_closedBall hu⟩, hu, rfl⟩
  · apply other M f formsM hf ho
    intro c r ι hr heq
    exact h ⟨c, r, ι, hr, heq⟩

end OMA.R_mo_480802_R1
