import OMAStatements.S_mo_311727

open OMA.S_mo_311727

open Set Filter MeasureTheory Topology

namespace OMA.P_mo_311727

noncomputable abbrev cd : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm

lemma grid_eq (r : ℕ) : decimalGrid cd r = {x : ℝ | ∃ a : ℤ, x = (a : ℝ) / (10 : ℝ) ^ r} := by
  ext x
  simp only [decimalGrid, mem_setOf_eq]
  constructor
  · intro h
    exact h 0
  · intro h i
    exact h

lemma grid_fin (r : ℕ) : (decimalGrid cd r ∩ Icc (0 : ℝ) 1).Finite := by
  rw [grid_eq]
  apply ((Set.finite_Icc (0 : ℤ) (10 ^ r)).image (fun a : ℤ => (a : ℝ) / (10 : ℝ) ^ r)).subset
  rintro x ⟨⟨a, rfl⟩, h0, h1⟩
  have hp : (0 : ℝ) < (10 : ℝ) ^ r := by positivity
  refine ⟨a, ⟨?_, ?_⟩, rfl⟩
  · have : (0 : ℝ) ≤ a := by
      have := mul_nonneg h0 hp.le
      rwa [div_mul_cancel₀ _ hp.ne'] at this
    exact_mod_cast this
  · have : (a : ℝ) ≤ (10 : ℝ) ^ r := by
      have := mul_le_mul_of_nonneg_right h1 hp.le
      rwa [div_mul_cancel₀ _ hp.ne', one_mul] at this
    exact_mod_cast this

lemma grid_ne (r : ℕ) : (decimalGrid cd r ∩ Icc (0 : ℝ) 1).Nonempty := by
  refine ⟨0, ?_, ?_⟩
  · rw [grid_eq]
    exact ⟨0, by simp⟩
  · simp

end OMA.P_mo_311727

open OMA.P_mo_311727 in
theorem OMA.solution : type_of% @OMA.S_mo_311727.main := by
  classical
  let f : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  have hf : ∀ x, f.toLinearIsometry.toAffineIsometry x = f x := fun x => rfl
  have hB : convexHull ℝ (({0, 1} : Finset ℝ) : Set ℝ) = Icc 0 1 := by
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc zero_le_one]
  let E : Set ℝ := Icc 0 1 ∩ ⋃ r, decimalGrid cd r
  have hEc : E.Countable := by
    refine (Set.countable_iUnion (fun r => (grid_fin r).countable)).mono ?_
    rintro x ⟨hx, hx2⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 hx2
    exact mem_iUnion.2 ⟨r, hr, hx⟩
  refine ⟨1, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, cd, 1,
    f.toLinearIsometry.toAffineIsometry, {0, 1}, E, 1, ?_⟩
  intro P B
  have hBB : B = Icc 0 1 := hB
  have hP : P = univ := by
    apply eq_univ_of_forall
    intro x
    exact ⟨f.symm x, by rw [hf]; simp⟩
  have hgE : ∀ r, decimalGrid cd r ∩ E = decimalGrid cd r ∩ B := by
    intro r
    rw [hBB]
    ext x
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, mem_iUnion.2 ⟨r, h1⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [hP]
    refine ⟨0, ⟨trivial, ?_⟩, 1, ⟨trivial, ?_⟩, zero_ne_one⟩
    · rw [grid_eq]; exact ⟨0, by simp⟩
    · rw [grid_eq]; exact ⟨10 ^ r, by push_cast; field_simp⟩
  · rw [hP]; exact subset_univ _
  · rw [hBB]
    have hcont : Continuous (f.toLinearIsometry.toAffineIsometry) :=
      (f.toLinearIsometry.toAffineIsometry).continuous
    have hopen : IsOpen ((f.toLinearIsometry.toAffineIsometry) ⁻¹' Ioo (0 : ℝ) 1) :=
      isOpen_Ioo.preimage hcont
    refine ⟨f.symm (1 / 2), ?_⟩
    apply interior_mono (preimage_mono Ioo_subset_Icc_self)
    rw [hopen.interior_eq]
    show f.toLinearIsometry.toAffineIsometry (f.symm (1 / 2)) ∈ Ioo (0 : ℝ) 1
    rw [hf, LinearIsometryEquiv.apply_symm_apply]
    constructor <;> norm_num
  · intro r
    rw [hBB]
    exact ⟨grid_fin r, grid_ne r⟩
  · rw [hBB]; exact inter_subset_left
  · exact hEc.measurableSet
  · apply tendsto_const_nhds.congr
    intro r
    unfold gridMass
    rw [hgE r]
    have hpos : 0 < (decimalGrid cd r ∩ B).ncard := by
      rw [hBB]
      exact (Set.ncard_pos (grid_fin r)).2 (grid_ne r)
    have : ((decimalGrid cd r ∩ B).ncard : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [div_self this]
  · have hpre : (⇑(f.toLinearIsometry.toAffineIsometry) ⁻¹' E).Countable :=
      hEc.preimage (f.toLinearIsometry.toAffineIsometry).injective
    rw [hpre.measure_zero, ENNReal.zero_div, ENNReal.toReal_zero]
    exact one_ne_zero
