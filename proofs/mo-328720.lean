import OMAStatements.S_mo_328720

open Set Filter Topology Manifold
namespace OMA.S_mo_328720

private theorem vanish (A B : E →ₗ[ℂ] E) (h : Module.finrank ℂ A.range ≤ 1)
    (u v : E) (i j : Fin 3) : minor (B.comp A) u v i j = 0 := by
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp h
  obtain ⟨a, ha⟩ := hw (A.rangeRestrict u)
  obtain ⟨b, hb⟩ := hw (A.rangeRestrict v)
  have hu : a • (w : E) = A u := congrArg Subtype.val ha
  have hv : b • (w : E) = A v := congrArg Subtype.val hb
  simp only [minor, LinearMap.comp_apply, ← hu, ← hv, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem criterion (A : E →ₗ[ℂ] E) :
    Module.finrank ℂ A.range ≤ 1 ↔ ∀ u v i j, minor A u v i j = 0 := by
  constructor
  · exact fun h => vanish A LinearMap.id h
  intro h
  apply finrank_le_one_iff.mpr
  by_cases hp : ∃ u i, A u i ≠ 0
  · obtain ⟨u, i, hi⟩ := hp
    refine ⟨A.rangeRestrict u, ?_⟩
    rintro ⟨_, v, rfl⟩
    refine ⟨A v i / A u i, Subtype.ext ?_⟩
    change (A v i / A u i) • A u = A v
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
    exact (mul_comm _ _).trans ((sub_eq_zero.mp (h u v i j)).symm.trans (mul_comm _ _))
  · push Not at hp
    refine ⟨0, ?_⟩
    rintro ⟨_, v, rfl⟩
    refine ⟨0, Subtype.ext ?_⟩
    rw [zero_smul]
    exact (funext (hp v)).symm

private theorem dimZero (S : Type*) [TopologicalSpace S] [T1Space S] [Finite S] :
    topologicalKrullDim S ≤ 0 ∧ (Nonempty S → topologicalKrullDim S = 0) := by
  have h := topologicalKrullDim_zero_of_discreteTopology S
  refine ⟨h, fun hn => le_antisymm h ?_⟩
  obtain ⟨x⟩ := hn
  have : Nonempty (TopologicalSpace.IrreducibleCloseds S) :=
    ⟨⟨{x}, isIrreducible_singleton, isClosed_singleton⟩⟩
  exact Order.krullDim_nonneg

end OMA.S_mo_328720

open OMA.S_mo_328720

theorem OMA.solution : type_of% @OMA.S_mo_328720.main := by
  intro M N _ _ _ _ _ f _hf hc ht
  have hd : IsDiscrete (locus f) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨u, v, i, j, L, hL⟩ := ht x hx
    let e := chartAt E x
    let g : M → E := fun y k =>
      minor (inCharts f x y) (u k) (v k) (i k) (j k)
    have hg : ∀ y ∈ locus f, g y = 0 := by
      intro y hy
      funext k
      let P : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (e y)).toLinearMap
      let Q : E →ₗ[ℂ] E :=
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E (f x)) (f y)).toLinearMap
      exact vanish (D f y) Q hy (P (u k)) (P (v k)) (i k) (j k)
    have he : x ∈ e.source := mem_chart_source E x
    change HasStrictFDerivAt (g ∘ e.symm) (L : E →L[ℂ] E) (e x) at hL
    have hinv := hL.eventually_left_inverse
    have hs : ∀ᶠ y in 𝓝 x, y ∈ locus f → y = x := by
      filter_upwards [e.open_source.mem_nhds he, (e.continuousAt he).tendsto.eventually hinv]
        with y hy hiy hmem
      have hix := hinv.self_of_nhds
      simp only [Function.comp_apply, e.left_inv hy, e.left_inv he, hg y hmem, hg x hx] at hiy hix
      exact e.injOn hy he (hiy.symm.trans hix)
    obtain ⟨U, hu, ho, hxu⟩ := mem_nhds_iff.mp hs
    exact ⟨U, ho, Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hxu, hx⟩, fun y hy => hu hy.1 hy.2⟩⟩
  have hfin := hc.isCompact.finite hd
  refine ⟨fun x => criterion (D f x), hfin, ?_⟩
  intro t ht1
  have h := @dimZero ↥(locus f) t ht1 hfin.to_subtype
  exact ⟨h.1, fun ⟨x, hx⟩ => h.2 ⟨⟨x, hx⟩⟩⟩
