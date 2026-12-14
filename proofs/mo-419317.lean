import OMAStatements.S_mo_419317
import Mathlib

open CategoryTheory HomologicalComplex in
theorem OMA.solution : type_of% @OMA.S_mo_419317.main := by
  intro C _ _ ι c K L hK hL e
  let p : ∀ i, K.X i ⟶ K.homology i := fun i =>
    Injective.factorThru (K.homologyπ i) (K.iCycles i)
  have hp : ∀ i, K.iCycles i ≫ p i = K.homologyπ i := fun i => Injective.comp_factorThru _ _
  let s : ∀ i, L.homology i ⟶ L.cycles i := fun i =>
    Projective.factorThru (𝟙 _) (L.homologyπ i)
  have hs : ∀ i, s i ≫ L.homologyπ i = 𝟙 _ := fun i => Projective.factorThru_comp _ _
  let f : K ⟶ L :=
    { f := fun i => p i ≫ (e i).hom ≫ s i ≫ L.iCycles i
      comm' := by
        intro i j _
        have h1 : K.d i j ≫ p j = 0 := by
          rw [← K.toCycles_i i j, Category.assoc, hp, K.toCycles_comp_homologyπ]
        rw [reassoc_of% h1]
        simp }
  have hf : ∀ i, homologyMap f i = (e i).hom := by
    intro i
    rw [← cancel_epi (K.homologyπ i), homologyπ_naturality]
    have hc : cyclesMap f i = K.iCycles i ≫ p i ≫ (e i).hom ≫ s i := by
      rw [← cancel_mono (L.iCycles i), cyclesMap_i]
      simp [f]
    rw [hc]
    simp only [Category.assoc, hs, Category.comp_id]
    rw [reassoc_of% (hp i)]
  refine ⟨f, ?_, hf⟩
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, hf]
  infer_instance
