import OMAStatements.S_mo_257710
import Mathlib
open MeasureTheory OMA.S_mo_257710 in
theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by
  intro X Y m f hf q
  letI : MeasurableSpace Y := m
  letI : MeasurableSpace X := m.comap f
  letI : MeasurableSpace (Quotient (fiberRelation f)) := (m.comap f).map q
  have hfm : Measurable f := fun s hs => ⟨s, hs, rfl⟩
  have hinj : Function.Injective (fiberMap f) := by
    intro a b hab
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound hab
  have hsurj : Function.Surjective (fiberMap f) := fun y =>
    let ⟨x, hx⟩ := hf y
    ⟨q x, hx⟩
  let e := Equiv.ofBijective (fiberMap f) ⟨hinj, hsurj⟩
  have he : ∀ x, e (q x) = f x := fun x => rfl
  have hfg : f ∘ Function.surjInv hf = id := funext (Function.rightInverse_surjInv hf)
  have hg : Measurable (Function.surjInv hf) := by
    intro A hA
    obtain ⟨s, hs, rfl⟩ := hA
    show MeasurableSet (Function.surjInv hf ⁻¹' (f ⁻¹' s))
    rw [← Set.preimage_comp, hfg, Set.preimage_id]
    exact hs
  refine ⟨⟨{ toEquiv := e, measurable_toFun := ?_, measurable_invFun := ?_ }, rfl⟩, ?_, ?_⟩
  · intro s hs
    exact ⟨s, hs, rfl⟩
  · intro A hA
    obtain ⟨s, hs, hsA⟩ := hA
    show MeasurableSet (e.symm ⁻¹' A)
    have h2 : e.symm ⁻¹' A = s := by
      ext y
      obtain ⟨x, rfl⟩ := hf y
      have h1 : e.symm (f x) = q x := e.symm_apply_eq.mpr (he x).symm
      simp only [Set.mem_preimage, h1]
      constructor
      · intro h
        have h3 : x ∈ q ⁻¹' A := h
        rw [← hsA] at h3
        exact h3
      · intro h
        have h3 : x ∈ f ⁻¹' s := h
        rw [hsA] at h3
        exact h3
    rw [h2]
    exact hs
  · intro μ ν
    constructor
    · rintro rfl s hs
      rw [Measure.map_apply hfm hs]
    · intro h
      ext s hs
      rw [Measure.map_apply hfm hs, h s hs]
  · intro ν
    refine ⟨Measure.map (Function.surjInv hf) ν, ?_, ?_⟩
    · show Measure.map f (Measure.map (Function.surjInv hf) ν) = ν
      rw [Measure.map_map hfm hg, hfg, Measure.map_id]
    · intro μ hμ
      have hμ : Measure.map f μ = ν := hμ
      ext A hA
      obtain ⟨s, hs, rfl⟩ := hA
      have h1 : μ (f ⁻¹' s) = ν s := by rw [← Measure.map_apply hfm hs, hμ]
      have h2 : (Measure.map (Function.surjInv hf) ν) (f ⁻¹' s) = ν s := by
        rw [Measure.map_apply hg ⟨s, hs, rfl⟩, ← Set.preimage_comp, hfg, Set.preimage_id]
      rw [h1, h2]
