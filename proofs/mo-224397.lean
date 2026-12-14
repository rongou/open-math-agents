import OMAStatements.S_mo_224397

open MeasureTheory ProbabilityTheory OMA.S_mo_224397
open Function Set

universe u v

/-- The common law of the two observations is the measure of the root. -/
private theorem root_of_flip {G : Type v} [Group G] {X : Type u} [MeasurableSpace X]
    [MulAction G X] {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : PreservesMeasure (G := G) ν) (h : HasIndependentFlip (G := G) ν) :
    HasCartesianRoot (G := G) ν := by
  obtain ⟨W, mW, aW, ρ, i, ⟨hi, hip, hie⟩, s, _, hsp, hse, r, hr, mQ, hq, hg, hind, hemb⟩ := h
  let _ := mW
  let _ := aW
  let _ := mQ
  let _ : IsProbabilityMeasure ρ := by
    have _ : IsProbabilityMeasure (ρ.map i) := hip.map_eq.symm ▸ ‹IsProbabilityMeasure ν›
    exact Measure.isProbabilityMeasure_of_map i
  let aQ : MulAction G (Quotient r) :=
    { smul := quotientTranslate r hr
      one_smul := fun z => Quotient.inductionOn z fun x =>
        congrArg (Quotient.mk r) (one_smul G x)
      mul_smul := fun g k z => Quotient.inductionOn z fun x =>
        congrArg (Quotient.mk r) (mul_smul g k x) }
  let _ := aQ
  let q : W → Quotient r := Quotient.mk r
  let μ := ρ.map q
  let _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hq.aemeasurable
  have hρ : PreservesMeasure (G := G) ρ := by
    intro g
    have heq : i ∘ (fun w : W => g • w) = (fun x : X => g • x) ∘ i := funext (hie g)
    have hm : Measurable (fun w : W => g • w) :=
      hi.measurable_comp_iff.mp (heq ▸ (hν g).measurable.comp hi.measurable)
    refine ⟨hm, hi.map_injective ?_⟩
    rw [Measure.map_map hi.measurable hm, heq, ← Measure.map_map (hν g).measurable hi.measurable,
      hip.map_eq, (hν g).map_eq]
  have hμ : PreservesMeasure (G := G) μ := fun g =>
    (hq.measurePreserving ρ).of_semiconj (hρ g) (fun _ => rfl) (hg g)
  refine ⟨Quotient r, mQ, aQ, μ, inferInstance, hμ, W, mW, aW, ρ, i,
    fun w => (q w, q (s w)), ⟨hi, hip, hie⟩, hemb, ⟨hemb.measurable, ?_⟩, ?_⟩
  · have hmap : Measure.map (q ∘ s) ρ = μ := by
      rw [← Measure.map_map hq hsp.measurable, hsp.map_eq]
    have hprod : Measure.map (fun w => (q w, (q ∘ s) w)) ρ =
        (ρ.map q).prod (ρ.map (q ∘ s)) :=
      hind.map_prod_eq_prod_map_map hq.aemeasurable (hq.comp hsp.measurable).aemeasurable
    rw [hmap] at hprod
    exact hprod
  · intro g w
    exact Prod.ext rfl (congrArg q (hse g w))

private theorem flip_of_root {G : Type v} [Group G] {X : Type u} [MeasurableSpace X]
    [MulAction G X] {ν : Measure X} (h : HasCartesianRoot (G := G) ν) :
    HasIndependentFlip (G := G) ν := by
  obtain ⟨Y, mY, aY, μ, hprob, hμ, W, mW, aW, ρ, i, f, ⟨hi, hip, hie⟩, ⟨hf, hfp, hfe⟩⟩ := h
  let _ := mY
  let _ := aY
  let _ := hprob
  let _ := mW
  let _ := aW
  -- Keep exactly the points whose swapped coordinates still belong to the chart.
  let C : SubMulAction G W :=
    { carrier := {w | (f w).swap ∈ range f}
      smul_mem' := by
        rintro g w ⟨z, hz⟩
        exact ⟨g • z, by rw [hfe, hz, hfe]; rfl⟩ }
  have hC : MeasurableSet (C : Set W) :=
    (measurable_swap.comp hf.measurable) hf.measurableSet_range
  let j : C → W := Subtype.val
  let ρC : Measure C := ρ.comap j
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hC
  have hjp : MeasurePreserving j ρC ρ := by
    have ha : ∀ᵐ z ∂μ.prod μ, z ∈ range f := hfp.map_eq ▸
      ae_map_mem_range f hf.measurableSet_range ρ
    have hp : MeasurePreserving (Prod.swap ∘ f) ρ (μ.prod μ) :=
      Measure.measurePreserving_swap.comp hfp
    have hae : ∀ᵐ w ∂ρ, w ∈ (C : Set W) :=
      ae_of_ae_map hp.aemeasurable (hp.map_eq.symm ▸ ha)
    have hp' : MeasurePreserving j ρC (ρ.restrict (C : Set W)) :=
      measurePreserving_subtype_coe hC
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at hp'
  let F : C → Y × Y := f ∘ j
  have hF : MeasurableEmbedding F := hf.comp hj
  have hFp : MeasurePreserving F ρC (μ.prod μ) := hfp.comp hjp
  have hFe (g : G) (w : C) : F (g • w) = g • F w := hfe g (j w)
  let e := hf.equivRange
  let t : C → W := fun w => e.symm ⟨(F w).swap, w.property⟩
  have ht : Measurable t :=
    e.symm.measurable.comp ((measurable_swap.comp hF.measurable).subtype_mk)
  have htf (w : C) : f (t w) = (F w).swap := by
    have he : e (t w) = ⟨(F w).swap, w.property⟩ := e.apply_symm_apply _
    change hf.equivRange (t w) = _ at he
    rw [hf.equivRange_apply] at he
    exact congrArg Subtype.val he
  let s : C → C := fun w => ⟨t w, by
    change (f (t w)).swap ∈ range f
    rw [htf]
    exact mem_range_self (j w)⟩
  have hs : Measurable s := ht.subtype_mk
  have hFs (w : C) : F (s w) = (F w).swap := htf w
  have hsinv : Involutive s := fun w => hF.injective (by rw [hFs, hFs, Prod.swap_swap])
  have hsp : MeasurePreserving s ρC ρC := by
    refine ⟨hs, hF.map_injective ?_⟩
    rw [Measure.map_map hF.measurable hs, show F ∘ s = Prod.swap ∘ F from funext hFs,
      (Measure.measurePreserving_swap.comp hFp).map_eq, hFp.map_eq]
  have hse (g : G) (w : C) : s (g • w) = g • s w := by
    apply hF.injective
    rw [hFs, hFe, hFe, hFs]
    rfl
  refine ⟨C, inferInstance, inferInstance, ρC, i ∘ j,
    ⟨hi.comp hj, hip.comp hjp, fun g w => hie g (j w)⟩, s, hsinv, hsp, hse, ?_⟩
  let p : C → Y := Prod.fst ∘ F
  let r : Setoid C := Setoid.ker p
  have hr (g : G) {x y : C} (hxy : r x y) : r (g • x) (g • y) := by
    change p x = p y at hxy
    change (F (g • x)).1 = (F (g • y)).1
    rw [hFe, hFe]
    exact congrArg (fun z : Y => g • z) hxy
  let q : C → Quotient r := Quotient.mk r
  let k : Quotient r → Y := Setoid.kerLift p
  -- Give the quotient the sigma-algebra induced by its injection into the first coordinate.
  let mQ : MeasurableSpace (Quotient r) := mY.comap k
  let _ := mQ
  have hq : Measurable q := measurable_comap_iff.mpr (measurable_fst.comp hF.measurable)
  have hk : Measurable k := comap_measurable k
  have hkq : k ∘ q = p := rfl
  have hkqs : k ∘ (q ∘ s) = Prod.snd ∘ F := by
    funext w
    change (F (s w)).1 = (F w).2
    rw [hFs]
    rfl
  refine ⟨r, @hr, mQ, hq, ?_, ?_, ?_⟩
  · intro g
    apply measurable_comap_iff.mpr
    have hkg : k ∘ quotientTranslate r hr g = (fun y : Y => g • y) ∘ k := by
      funext z
      refine Quotient.inductionOn z fun w => ?_
      change (F (g • w)).1 = g • (F w).1
      rw [hFe]
      rfl
    rw [hkg]
    exact (hμ g).measurable.comp hk
  · have _ : IsProbabilityMeasure ρC := by
      have _ : IsProbabilityMeasure (ρC.map F) :=
        hFp.map_eq.symm ▸ (inferInstance : IsProbabilityMeasure (μ.prod μ))
      exact Measure.isProbabilityMeasure_of_map F
    have hp : MeasurePreserving p ρC μ := measurePreserving_fst.comp hFp
    have hp' : MeasurePreserving (Prod.snd ∘ F) ρC μ := measurePreserving_snd.comp hFp
    -- adapted from `noise_law` in proofs/mo-232822.lean
    have hind : IndepFun p (Prod.snd ∘ F) ρC :=
      (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hp'.aemeasurable).mpr
        (by rw [hp.map_eq, hp'.map_eq]; exact hFp.map_eq)
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    rw [← preimage_comp, ← preimage_comp, hkq, hkqs]
    exact hind.measure_inter_preimage_eq_mul A B hA hB
  · let P : C → Quotient r × Quotient r := fun w => (q w, q (s w))
    let K : Quotient r × Quotient r → Y × Y := Prod.map k k
    have hK : Injective K := (Setoid.kerLift_injective p).prodMap (Setoid.kerLift_injective p)
    have hKP : K ∘ P = F := by
      funext w
      exact Prod.ext (congrFun hkq w) (congrFun hkqs w)
    change MeasurableEmbedding P
    refine ⟨?_, hq.prodMk (hq.comp hs), ?_⟩
    · intro a b hab
      exact hF.injective (by rw [← hKP]; exact congrArg K hab)
    · intro A hA
      have hKm : Measurable K := (hk.comp measurable_fst).prodMk (hk.comp measurable_snd)
      have himage : K ⁻¹' (F '' A) = P '' A := by
        rw [← hKP, image_comp, hK.preimage_image]
      rw [← himage]
      exact hKm (hF.measurableSet_image' hA)

theorem OMA.solution : type_of% @OMA.S_mo_224397.main := by
  intro G _ _ X _ _ ν _ hν
  exact ⟨flip_of_root, root_of_flip hν⟩
