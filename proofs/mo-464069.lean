-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_464069

namespace OMA_mo_464069_Proof

open MeasureTheory Filter Set OMA.S_mo_464069

/-! ### Section 1: Basic properties of `fairCoin` and `cantorMeasure` -/

lemma isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

lemma isProbabilityMeasure_cantorMeasure : IsProbabilityMeasure cantorMeasure := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  unfold cantorMeasure
  infer_instance

lemma fairCoin_singleton (b : Bool) : fairCoin {b} = (2 : ENNReal)⁻¹ := by
  rw [fairCoin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformOfFintype_apply]
  simp

lemma measurableSet_cylinder_any (I : Finset ℕ) (S : Set (I → Bool)) :
    MeasurableSet (cylinder I S : Set (ℕ → Bool)) := by
  have hS : MeasurableSet S := S.toFinite.measurableSet
  exact hS.preimage (Finset.measurable_restrict I)

lemma cantorMeasure_cylinder_singleton (I : Finset ℕ) (s : I → Bool) :
    cantorMeasure (cylinder I ({s} : Set (I → Bool))) = (2 : ENNReal)⁻¹ ^ I.card := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have hpi : ({s} : Set (I → Bool)) = Set.univ.pi (fun i => {s i}) := by
    ext t
    simp [funext_iff]
  rw [cantorMeasure, Measure.infinitePi_cylinder _ (measurableSet_singleton s), hpi, Measure.pi_pi]
  simp [fairCoin_singleton]

lemma cantorMeasure_cylinder_finset (I : Finset ℕ) (J : Finset (I → Bool)) :
    cantorMeasure (cylinder I (J : Set (I → Bool))) = (J.card : ENNReal) * (2 : ENNReal)⁻¹ ^ I.card := by
  have hU : (cylinder I (J : Set (I → Bool)) : Set (ℕ → Bool)) =
      ⋃ s ∈ J, (cylinder I ({s} : Set (I → Bool)) : Set (ℕ → Bool)) := by
    ext x
    simp [cylinder]
  rw [hU, measure_biUnion_finset]
  · simp [cantorMeasure_cylinder_singleton]
  · intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [cylinder, mem_preimage, mem_singleton_iff] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  · intro s _
    exact measurableSet_cylinder_any I {s}

lemma cantorMeasure_cylinder_set (I : Finset ℕ) (S : Set (I → Bool)) :
    cantorMeasure (cylinder I S) = (S.toFinite.toFinset.card : ENNReal) * (2 : ENNReal)⁻¹ ^ I.card := by
  have hEq : S = (S.toFinite.toFinset : Set (I → Bool)) := by
    ext t
    simp
  conv_lhs => rw [hEq]
  exact cantorMeasure_cylinder_finset I S.toFinite.toFinset

/-! ### Section 2: XOR measure preservation and Kolmogorov zero-one law -/

def xorMap (g : ℕ → Bool) (x : ℕ → Bool) : ℕ → Bool :=
  fun k => xor (x k) (g k)

lemma measurable_xorMap (g : ℕ → Bool) : Measurable (xorMap g) := by
  apply measurable_pi_lambda
  intro k
  exact (measurable_of_countable (fun b : Bool => xor b (g k))).comp (measurable_pi_apply k)

lemma measurePreserving_xorMap (g : ℕ → Bool) :
    MeasurePreserving (xorMap g) cantorMeasure cantorMeasure := by
  have : IsProbabilityMeasure cantorMeasure := isProbabilityMeasure_cantorMeasure
  refine ⟨measurable_xorMap g, ?_⟩
  apply Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : ℕ => Bool))
    (fun _ : ℕ => (Set.univ : Set (ℕ → Bool)))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · exact Set.iUnion_const Set.univ
  · intro _
    rw [mem_measurableCylinders]
    exact ⟨∅, Set.univ, MeasurableSet.univ, by ext x; simp [cylinder]⟩
  · intro _
    rw [Measure.map_apply (measurable_xorMap g) MeasurableSet.univ, Set.preimage_univ]
    exact measure_ne_top cantorMeasure Set.univ
  · intro C hC
    rw [mem_measurableCylinders] at hC
    rcases hC with ⟨I, S, _, rfl⟩
    rw [Measure.map_apply (measurable_xorMap g) (measurableSet_cylinder_any I S)]
    let e : (I → Bool) ≃ (I → Bool) :=
      { toFun := fun t i => xor (t i) (g i.1)
        invFun := fun t i => xor (t i) (g i.1)
        left_inv := fun t => by ext i; dsimp; cases t i <;> cases g i.1 <;> rfl
        right_inv := fun t => by ext i; dsimp; cases t i <;> cases g i.1 <;> rfl }
    have hpre : xorMap g ⁻¹' cylinder I S = cylinder I (e ⁻¹' S) := by
      ext x
      rfl
    rw [hpre, cantorMeasure_cylinder_set, cantorMeasure_cylinder_set]
    congr 2
    refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
    · intro t ht
      simp only [Set.Finite.mem_toFinset, mem_preimage] at ht ⊢
      exact ht
    · intro t₁ _ t₂ _ h
      exact e.injective h
    · intro t ht
      refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
      simp only [Set.Finite.mem_toFinset, mem_preimage] at ht ⊢
      simpa using ht

lemma filterSet_disjoint_not (F : Filter ℕ) (hF : F.NeBot) :
    Disjoint (filterSet F) (xorMap (fun _ => true) ⁻¹' filterSet F) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : {k : ℕ | x k = true} ∈ F := hx₁
  have h2 : {k : ℕ | xor (x k) true = true} ∈ F := hx₂
  have hinter : {k : ℕ | x k = true} ∩ {k : ℕ | xor (x k) true = true} ∈ F :=
    Filter.inter_mem h1 h2
  have hempty : ({k : ℕ | x k = true} ∩ {k : ℕ | xor (x k) true = true}) = ∅ := by
    ext k
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hk
    rw [hk]
    decide
  rw [hempty] at hinter
  exact hF.ne (Filter.empty_mem_iff_bot.mp hinter)

lemma cantorMeasure_filterSet_le_half (F : Filter ℕ) (hF : F.NeBot)
    (hM : NullMeasurableSet (filterSet F) cantorMeasure) :
    cantorMeasure (filterSet F) ≤ (2 : ENNReal)⁻¹ := by
  have : IsProbabilityMeasure cantorMeasure := isProbabilityMeasure_cantorMeasure
  let g : ℕ → Bool := fun _ => true
  have hmp := measurePreserving_xorMap g
  have hpre : cantorMeasure (xorMap g ⁻¹' filterSet F) = cantorMeasure (filterSet F) :=
    hmp.measure_preimage hM
  have hM2 : NullMeasurableSet (xorMap g ⁻¹' filterSet F) cantorMeasure :=
    hM.preimage hmp.quasiMeasurePreserving
  have hunion := measure_union₀ hM2 (filterSet_disjoint_not F hF).aedisjoint
  have hle : cantorMeasure (filterSet F) + cantorMeasure (filterSet F) ≤ 1 := by
    calc cantorMeasure (filterSet F) + cantorMeasure (filterSet F)
        = cantorMeasure (filterSet F) + cantorMeasure (xorMap g ⁻¹' filterSet F) := by rw [hpre]
      _ = cantorMeasure (filterSet F ∪ xorMap g ⁻¹' filterSet F) := hunion.symm
      _ ≤ cantorMeasure Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have h2 : (2 : ENNReal) * cantorMeasure (filterSet F) ≤ 1 := by
    rwa [two_mul]
  calc cantorMeasure (filterSet F)
      = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * cantorMeasure (filterSet F)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (2 : ENNReal)⁻¹ * 1 := mul_le_mul' le_rfl h2
    _ = (2 : ENNReal)⁻¹ := mul_one _

lemma filterSet_preimage_xorFin (F : Filter ℕ) (hCof : F ≤ Filter.cofinite)
    (I : Finset ℕ) (t : I → Bool) :
    xorMap (fun k => if hk : k ∈ I then t ⟨k, hk⟩ else false) ⁻¹' filterSet F = filterSet F := by
  let g : ℕ → Bool := fun k => if hk : k ∈ I then t ⟨k, hk⟩ else false
  have hcof : (I : Set ℕ)ᶜ ∈ F := hCof (by simp [Filter.mem_cofinite])
  ext x
  change {k : ℕ | xor (x k) (g k) = true} ∈ F ↔ {k : ℕ | x k = true} ∈ F
  have hEq : {k : ℕ | xor (x k) (g k) = true} ∩ (I : Set ℕ)ᶜ =
      {k : ℕ | x k = true} ∩ (I : Set ℕ)ᶜ := by
    ext k
    simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, Finset.mem_coe]
    constructor <;> rintro ⟨hk1, hk2⟩ <;> refine ⟨?_, hk2⟩
    · simp only [g, dif_neg hk2, Bool.xor_false] at hk1
      exact hk1
    · simp only [g, dif_neg hk2, Bool.xor_false]
      exact hk1
  constructor
  · intro h
    have hi := Filter.inter_mem h hcof
    rw [hEq] at hi
    exact Filter.mem_of_superset hi Set.inter_subset_left
  · intro h
    have hi := Filter.inter_mem h hcof
    rw [← hEq] at hi
    exact Filter.mem_of_superset hi Set.inter_subset_left

lemma cantorMeasure_filterSet_eq_zero (F : Filter ℕ) (hF : F.NeBot)
    (hCof : F ≤ Filter.cofinite) (hM : NullMeasurableSet (filterSet F) cantorMeasure) :
    cantorMeasure (filterSet F) = 0 := by
  have : IsProbabilityMeasure cantorMeasure := isProbabilityMeasure_cantorMeasure
  rcases hM.exists_measurable_subset_ae_eq with ⟨Y, _, hYm, hYae⟩
  have hYeq : cantorMeasure Y = cantorMeasure (filterSet F) := measure_congr hYae
  have hInterEq : ∀ (I : Finset ℕ) (a b : I → Bool),
      cantorMeasure (Y ∩ cylinder I ({a} : Set (I → Bool))) =
      cantorMeasure (Y ∩ cylinder I ({b} : Set (I → Bool))) := by
    intro I a b
    let t : I → Bool := fun i => xor (a i) (b i)
    let g : ℕ → Bool := fun k => if hk : k ∈ I then t ⟨k, hk⟩ else false
    have hmp := measurePreserving_xorMap g
    have hpre_cyl : xorMap g ⁻¹' cylinder I ({a} : Set (I → Bool)) =
        cylinder I ({b} : Set (I → Bool)) := by
      ext x
      simp only [mem_preimage, cylinder, mem_singleton_iff, funext_iff, Finset.restrict_def]
      constructor
      · intro hx i
        have hi := hx i
        simp only [xorMap, g, dif_pos i.2, t] at hi
        cases hxi : x i.1 <;> cases hai : a i <;> cases hbi : b i <;>
          simp [hxi, hai, hbi] at hi ⊢
      · intro hx i
        have hi := hx i
        simp only [xorMap, g, dif_pos i.2, t, hi]
        cases hai : a i <;> cases hbi : b i <;> rfl
    have hpre_F := filterSet_preimage_xorFin F hCof I t
    have h1 : cantorMeasure (Y ∩ cylinder I ({a} : Set (I → Bool))) =
        cantorMeasure (filterSet F ∩ cylinder I ({a} : Set (I → Bool))) :=
      measure_congr (hYae.inter EventuallyEq.rfl)
    have h2 : cantorMeasure (Y ∩ cylinder I ({b} : Set (I → Bool))) =
        cantorMeasure (filterSet F ∩ cylinder I ({b} : Set (I → Bool))) :=
      measure_congr (hYae.inter EventuallyEq.rfl)
    rw [h1, h2]
    have hM_inter : NullMeasurableSet (filterSet F ∩ cylinder I ({a} : Set (I → Bool))) cantorMeasure :=
      hM.inter (measurableSet_cylinder_any I {a}).nullMeasurableSet
    have hmp_eq := hmp.measure_preimage hM_inter
    rw [Set.preimage_inter, hpre_F, hpre_cyl] at hmp_eq
    exact hmp_eq.symm
  have hSingle : ∀ (I : Finset ℕ) (a : I → Bool),
      cantorMeasure (Y ∩ cylinder I ({a} : Set (I → Bool))) =
      cantorMeasure Y * (2 : ENNReal)⁻¹ ^ I.card := by
    intro I a
    have hpart : Y = ⋃ b ∈ (Finset.univ : Finset (I → Bool)),
        (Y ∩ cylinder I ({b} : Set (I → Bool))) := by
      ext x
      simp [cylinder]
    have hsum : cantorMeasure Y =
        ∑ b ∈ (Finset.univ : Finset (I → Bool)),
          cantorMeasure (Y ∩ cylinder I ({b} : Set (I → Bool))) := by
      conv_lhs => rw [hpart]
      rw [measure_biUnion_finset]
      · intro b₁ _ b₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x hx₁ hx₂
        simp only [mem_inter_iff, cylinder, mem_preimage, mem_singleton_iff] at hx₁ hx₂
        exact hne (hx₁.2.symm.trans hx₂.2)
      · intro b _
        exact hYm.inter (measurableSet_cylinder_any I {b})
    have hconst : ∑ b ∈ (Finset.univ : Finset (I → Bool)),
        cantorMeasure (Y ∩ cylinder I ({b} : Set (I → Bool))) =
        (2 : ENNReal) ^ I.card * cantorMeasure (Y ∩ cylinder I ({a} : Set (I → Bool))) := by
      calc ∑ b ∈ (Finset.univ : Finset (I → Bool)),
            cantorMeasure (Y ∩ cylinder I ({b} : Set (I → Bool)))
          = ∑ _b ∈ (Finset.univ : Finset (I → Bool)),
              cantorMeasure (Y ∩ cylinder I ({a} : Set (I → Bool))) := by
            refine Finset.sum_congr rfl ?_
            intro b _
            exact (hInterEq I a b).symm
        _ = (Fintype.card (I → Bool) : ENNReal) *
              cantorMeasure (Y ∩ cylinder I ({a} : Set (I → Bool))) := by
            simp
        _ = (2 : ENNReal) ^ I.card *
              cantorMeasure (Y ∩ cylinder I ({a} : Set (I → Bool))) := by
            simp
    rw [hconst] at hsum
    calc cantorMeasure (Y ∩ cylinder I ({a} : Set (I → Bool)))
        = (2 : ENNReal)⁻¹ ^ I.card *
            ((2 : ENNReal) ^ I.card * cantorMeasure (Y ∩ cylinder I ({a} : Set (I → Bool)))) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
            one_pow, one_mul]
      _ = (2 : ENNReal)⁻¹ ^ I.card * cantorMeasure Y := by rw [← hsum]
      _ = cantorMeasure Y * (2 : ENNReal)⁻¹ ^ I.card := mul_comm _ _
  have hCyl : ∀ (I : Finset ℕ) (S : Set (I → Bool)),
      cantorMeasure (Y ∩ cylinder I S) = cantorMeasure Y * cantorMeasure (cylinder I S) := by
    intro I S
    let J := S.toFinite.toFinset
    have hJ : (J : Set (I → Bool)) = S := by
      ext t
      simp [J]
    have hU : Y ∩ cylinder I S = ⋃ a ∈ J, (Y ∩ cylinder I ({a} : Set (I → Bool))) := by
      ext x
      simp only [mem_inter_iff, cylinder, mem_preimage, mem_iUnion, mem_singleton_iff, exists_prop]
      rw [← hJ]
      simp [and_comm]
    rw [hU, measure_biUnion_finset]
    · simp only [hSingle, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        cantorMeasure_cylinder_set, J]
      ring
    · intro a₁ _ a₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_inter_iff, cylinder, mem_preimage, mem_singleton_iff] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
    · intro a _
      exact hYm.inter (measurableSet_cylinder_any I {a})
  have hMeasEq : cantorMeasure.restrict Y = cantorMeasure Y • cantorMeasure := by
    apply Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : ℕ => Bool))
      (fun _ : ℕ => (Set.univ : Set (ℕ → Bool)))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · exact Set.iUnion_const Set.univ
    · intro _
      rw [mem_measurableCylinders]
      exact ⟨∅, Set.univ, MeasurableSet.univ, by ext x; simp [cylinder]⟩
    · intro _
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ne_top cantorMeasure Y
    · intro C hC
      rw [mem_measurableCylinders] at hC
      rcases hC with ⟨I, S, _, rfl⟩
      rw [Measure.restrict_apply (measurableSet_cylinder_any I S), Set.inter_comm,
        hCyl I S, Measure.smul_apply, smul_eq_mul]
  have hYsq : cantorMeasure Y = cantorMeasure Y * cantorMeasure Y := by
    have h1 := congr_arg (fun μ : Measure (ℕ → Bool) => μ Y) hMeasEq
    simp only [Measure.restrict_apply hYm, Set.inter_self, Measure.smul_apply, smul_eq_mul] at h1
    exact h1
  have hYle : cantorMeasure Y ≤ (2 : ENNReal)⁻¹ := by
    rw [hYeq]
    exact cantorMeasure_filterSet_le_half F hF hM
  have hYneTop : cantorMeasure Y ≠ ⊤ := measure_ne_top cantorMeasure Y
  by_contra hne
  have hYne0 : cantorMeasure Y ≠ 0 := by rwa [hYeq]
  have h1 : cantorMeasure Y * 1 = cantorMeasure Y * cantorMeasure Y := by
    simpa [mul_one] using hYsq
  have hYone : (1 : ENNReal) = cantorMeasure Y :=
    (ENNReal.mul_right_inj hYne0 hYneTop).mp h1
  rw [← hYone] at hYle
  have hlt : (2 : ENNReal)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  exact not_lt_of_ge hYle hlt

/-! ### Section 3: Open cover and disjoint minimal basic cylinders -/

lemma exists_cylinder_subset_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U) {x : ℕ → Bool}
    (hx : x ∈ U) :
    ∃ n : ℕ, (cylinder (Finset.range n) ({fun k : Finset.range n => x k.1} : Set _) : Set (ℕ → Bool)) ⊆ U := by
  rcases (isOpen_pi_iff.mp hU) x hx with ⟨I, u, hu, hsub⟩
  refine ⟨I.sup id + 1, ?_⟩
  intro y hy
  apply hsub
  intro i hi
  have hilt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hyi : y i = x i := by
    have := congr_fun hy ⟨i, Finset.mem_range.mpr hilt⟩
    exact this
  rw [hyi]
  exact (hu i hi).2

def IsMinCyl (U : Set (ℕ → Bool)) (n : ℕ) (t : Finset.range n → Bool) : Prop :=
  (cylinder (Finset.range n) ({t} : Set _) : Set (ℕ → Bool)) ⊆ U ∧
  ∀ m (hm : m < n),
    ¬ ((cylinder (Finset.range m)
      ({fun k : Finset.range m =>
          t ⟨k.1, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp k.2) hm)⟩} : Set _) : Set (ℕ → Bool)) ⊆ U)

lemma isMinCyl_disjoint {U : Set (ℕ → Bool)}
    {p q : Σ n : ℕ, (Finset.range n → Bool)}
    (hp : IsMinCyl U p.1 p.2) (hq : IsMinCyl U q.1 q.2) (hne : p ≠ q) :
    Disjoint (cylinder (Finset.range p.1) ({p.2} : Set _) : Set (ℕ → Bool))
      (cylinder (Finset.range q.1) ({q.2} : Set _) : Set (ℕ → Bool)) := by
  rw [Set.disjoint_left]
  intro x hxp hxq
  have hxpe : ∀ k : Finset.range p.1, x k.1 = p.2 k := fun k => congr_fun hxp k
  have hxqe : ∀ k : Finset.range q.1, x k.1 = q.2 k := fun k => congr_fun hxq k
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · apply hq.2 p.1 hlt
    have hteq : (fun k : Finset.range p.1 =>
        q.2 ⟨k.1, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp k.2) hlt)⟩) = p.2 := by
      ext k
      rw [← hxqe ⟨k.1, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp k.2) hlt)⟩, hxpe k]
    rw [hteq]
    exact hp.1
  · rcases p with ⟨n₁, t₁⟩
    rcases q with ⟨n₂, t₂⟩
    dsimp at heq
    subst heq
    apply hne
    congr 1
    ext k
    exact (hxpe k).symm.trans (hxqe k)
  · apply hp.2 q.1 hgt
    have hteq : (fun k : Finset.range q.1 =>
        p.2 ⟨k.1, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp k.2) hgt)⟩) = q.2 := by
      ext k
      rw [← hxpe ⟨k.1, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp k.2) hgt)⟩, hxqe k]
    rw [hteq]
    exact hq.1

lemma exists_isMinCyl_of_mem {U : Set (ℕ → Bool)} (hU : IsOpen U) {x : ℕ → Bool} (hx : x ∈ U) :
    ∃ (n : ℕ) (t : Finset.range n → Bool),
      IsMinCyl U n t ∧ (fun k : Finset.range n => x k.1) = t := by
  classical
  have hex := exists_cylinder_subset_isOpen hU hx
  let n := Nat.find hex
  have hn : (cylinder (Finset.range n) ({fun k : Finset.range n => x k.1} : Set _) : Set (ℕ → Bool)) ⊆ U :=
    Nat.find_spec hex
  refine ⟨n, fun k => x k.1, ⟨hn, ?_⟩, rfl⟩
  intro m hm
  exact Nat.find_min hex hm

open Classical in
lemma tsum_isMinCyl_le {U : Set (ℕ → Bool)} :
    (∑' p : (Σ n : ℕ, (Finset.range n → Bool)),
      if IsMinCyl U p.1 p.2 then (2 : ENNReal)⁻¹ ^ p.1 else 0) ≤ cantorMeasure U := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le ?_
  intro s
  let s' := s.filter (fun p => IsMinCyl U p.1 p.2)
  have hsum : ∑ p ∈ s, (if IsMinCyl U p.1 p.2 then (2 : ENNReal)⁻¹ ^ p.1 else 0) =
      ∑ p ∈ s', cantorMeasure (cylinder (Finset.range p.1) ({p.2} : Set _)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [cantorMeasure_cylinder_singleton, Finset.card_range]
  rw [hsum, ← measure_biUnion_finset]
  · apply measure_mono
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    rcases hx with ⟨p, hp, hxp⟩
    exact (Finset.mem_filter.mp hp).2.1 hxp
  · intro p₁ hp₁ p₂ hp₂ hne
    exact isMinCyl_disjoint (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 hne
  · intro p _
    exact measurableSet_cylinder_any (Finset.range p.1) {p.2}

lemma exists_countable_cylinder_cover (X : Set (ℕ → Bool)) (hX : cantorMeasure X = 0) :
    ∃ (ℓ : ℕ → ℕ) (S : (i : ℕ) → Finset (Finset.range (ℓ i) → Bool)),
      (∑' i, cantorMeasure (cylinder (Finset.range (ℓ i)) (S i : Set _))) ≠ ⊤ ∧
      (∀ x ∈ X, ∀ M : ℕ, ∃ i ≥ M, (fun k : Finset.range (ℓ i) => x k.1) ∈ S i) := by
  classical
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have : IsProbabilityMeasure cantorMeasure := isProbabilityMeasure_cantorMeasure
  have : cantorMeasure.OuterRegular := by
    unfold cantorMeasure
    infer_instance
  have hOpen : ∀ m : ℕ, ∃ U ⊇ X, IsOpen U ∧ cantorMeasure U < (2 : ENNReal)⁻¹ ^ (m + 1) := by
    intro m
    apply Set.exists_isOpen_lt_of_lt X ((2 : ENNReal)⁻¹ ^ (m + 1))
    rw [hX]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _
  choose U hXU hUopen hUmeas using hOpen
  let α := Σ (_m : ℕ) (n : ℕ), (Finset.range n → Bool)
  have : Infinite α :=
    Infinite.of_injective
      (fun m : ℕ =>
        (⟨m, 0, fun k => False.elim (Nat.not_lt_zero k.1 (Finset.mem_range.mp k.2))⟩ : α))
      (fun m₁ m₂ h => by injection h)
  let d : Denumerable α := Classical.choice (nonempty_denumerable α)
  let e : ℕ ≃ α := (@Denumerable.eqv α d).symm
  let ℓ : ℕ → ℕ := fun i => (e i).2.1
  let S : (i : ℕ) → Finset (Finset.range (ℓ i) → Bool) := fun i =>
    if IsMinCyl (U (e i).1) (e i).2.1 (e i).2.2 then {(e i).2.2} else ∅
  refine ⟨ℓ, S, ?_, ?_⟩
  · have hterm : ∀ i : ℕ, cantorMeasure (cylinder (Finset.range (ℓ i)) (S i : Set _)) =
        if IsMinCyl (U (e i).1) (e i).2.1 (e i).2.2 then (2 : ENNReal)⁻¹ ^ (e i).2.1 else 0 := by
      intro i
      dsimp only [S, ℓ]
      split_ifs
      · rw [Finset.coe_singleton, cantorMeasure_cylinder_singleton, Finset.card_range]
      · simp [cylinder]
    simp_rw [hterm]
    rw [Equiv.tsum_eq e (fun p : α =>
      if IsMinCyl (U p.1) p.2.1 p.2.2 then (2 : ENNReal)⁻¹ ^ p.2.1 else 0)]
    dsimp only [α]
    rw [ENNReal.tsum_sigma (f := fun (m : ℕ) (q : Σ n : ℕ, (Finset.range n → Bool)) =>
      if IsMinCyl (U m) q.1 q.2 then (2 : ENNReal)⁻¹ ^ q.1 else 0)]
    have hle1 : (∑' m : ℕ, ∑' q : (Σ n : ℕ, (Finset.range n → Bool)),
        if IsMinCyl (U m) q.1 q.2 then (2 : ENNReal)⁻¹ ^ q.1 else 0) ≤
        ∑' m : ℕ, (2 : ENNReal)⁻¹ ^ (m + 1) := by
      refine ENNReal.tsum_le_tsum ?_
      intro m
      exact le_trans tsum_isMinCyl_le (le_of_lt (hUmeas m))
    have hgeom : (∑' m : ℕ, (2 : ENNReal)⁻¹ ^ (m + 1)) ≠ ⊤ := by
      have hle2 : (∑' m : ℕ, (2 : ENNReal)⁻¹ ^ (m + 1)) ≤ ∑' m : ℕ, (2 : ENNReal)⁻¹ ^ m := by
        refine ENNReal.tsum_le_tsum ?_
        intro m
        rw [pow_succ]
        exact mul_le_of_le_one_right zero_le (ENNReal.inv_le_one.mpr (by norm_num))
      rw [ENNReal.tsum_geometric] at hle2
      have hne : (1 - (2 : ENNReal)⁻¹)⁻¹ ≠ ⊤ := by
        rw [ENNReal.inv_ne_top]
        have hlt : (2 : ENNReal)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
        exact (tsub_pos_of_lt hlt).ne'
      exact ne_top_of_le_ne_top hne hle2
    exact ne_top_of_le_ne_top hgeom hle1
  · intro x hx M
    let m := (Finset.range M).sup (fun j => (e j).1) + 1
    rcases exists_isMinCyl_of_mem (hUopen m) (hXU m hx) with ⟨n, t, hmin, hxt⟩
    let i := e.symm ⟨m, n, t⟩
    have hiM : M ≤ i := by
      by_contra hlt
      push Not at hlt
      have hle : (e i).1 ≤ (Finset.range M).sup (fun j => (e j).1) :=
        Finset.le_sup (f := fun j => (e j).1) (Finset.mem_range.mpr hlt)
      have heq : (e i).1 = m := by simp [i]
      omega
    refine ⟨i, hiM, ?_⟩
    have hei : e i = ⟨m, n, t⟩ := e.apply_symm_apply _
    have hgoal : ∀ (p q : α), q = p →
        IsMinCyl (U p.1) p.2.1 p.2.2 →
        (fun k : Finset.range p.2.1 => x k.1) = p.2.2 →
        (fun k : Finset.range q.2.1 => x k.1) ∈
          (if IsMinCyl (U q.1) q.2.1 q.2.2 then
            ({q.2.2} : Finset (Finset.range q.2.1 → Bool)) else ∅) := by
      rintro p _ rfl hmp hxp
      simp [hmp, hxp]
    exact hgoal ⟨m, n, t⟩ (e i) hei hmin hxt

/-! ### Section 4: Tail bounds and overlapping two-block intervals -/

lemma sum_add_tsum_tail (a : ℕ → ENNReal) (M : ℕ) :
    (∑ i ∈ Finset.range M, a i) + (∑' j, a (M + j)) = ∑' i, a i := by
  have hsplit : ∀ k : ℕ, ∑ i ∈ Finset.range (M + k), a i =
      (∑ i ∈ Finset.range M, a i) + ∑ j ∈ Finset.range k, a (M + j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le (fun k => ?_)
    rw [← hsplit k]
    exact le_iSup (fun n => ∑ i ∈ Finset.range n, a i) (M + k)
  · refine iSup_le (fun n => ?_)
    have hle : ∑ i ∈ Finset.range n, a i ≤ ∑ i ∈ Finset.range (M + n), a i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left n M))
    rw [hsplit n] at hle
    exact le_trans hle
      (le_iSup (fun k => (∑ i ∈ Finset.range M, a i) + ∑ j ∈ Finset.range k, a (M + j)) n)

lemma exists_tail_lt {a : ℕ → ENNReal} (ha : (∑' i, a i) ≠ ⊤) {c : ENNReal} (hc : 0 < c)
    (M₀ : ℕ) : ∃ M > M₀, (∑' j, a (M + j)) < c := by
  by_cases hle : c ≤ ∑' i, a i
  · have hcTop : c ≠ ⊤ := ne_top_of_le_ne_top ha hle
    have h0 : ∑' i, a i ≠ 0 := (lt_of_lt_of_le hc hle).ne'
    have hlt : (∑' i, a i) - c < ∑' i, a i := ENNReal.sub_lt_self ha h0 hc.ne'
    have hlt' : (∑' i, a i) - c < ⨆ n, ∑ i ∈ Finset.range n, a i := by
      rwa [← ENNReal.tsum_eq_iSup_nat]
    rcases lt_iSup_iff.mp hlt' with ⟨M₁, hM₁⟩
    let M := max M₁ (M₀ + 1)
    refine ⟨M, lt_of_lt_of_le (Nat.lt_succ_self M₀) (le_max_right _ _), ?_⟩
    have hleM : (∑ i ∈ Finset.range M₁, a i) ≤ ∑ i ∈ Finset.range M, a i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
    have hltM : (∑' i, a i) - c < ∑ i ∈ Finset.range M, a i := lt_of_lt_of_le hM₁ hleM
    have hadd : (∑' i, a i) - c + c < (∑ i ∈ Finset.range M, a i) + c :=
      (ENNReal.add_lt_add_iff_right hcTop).mpr hltM
    rw [tsub_add_cancel_of_le hle, ← sum_add_tsum_tail a M] at hadd
    have hfin : (∑ i ∈ Finset.range M, a i) ≠ ⊤ := by
      have h1 : (∑ i ∈ Finset.range M, a i) ≤ ∑' i, a i := by
        rw [← sum_add_tsum_tail a M]
        exact le_self_add
      exact ne_top_of_le_ne_top ha h1
    exact (ENNReal.add_lt_add_iff_left hfin).mp hadd
  · push Not at hle
    refine ⟨M₀ + 1, Nat.lt_succ_self M₀, ?_⟩
    have hle1 : (∑' j, a (M₀ + 1 + j)) ≤ ∑' i, a i := by
      rw [← sum_add_tsum_tail a (M₀ + 1)]
      exact le_add_self
    exact lt_of_le_of_lt hle1 hle

lemma inv_two_pow_sub_le (k ℓ : ℕ) :
    (2 : ENNReal)⁻¹ ^ (ℓ - k) ≤ (2 : ENNReal) ^ k * (2 : ENNReal)⁻¹ ^ ℓ := by
  by_cases h : ℓ ≤ k
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    have hsplit : k = (k - ℓ) + ℓ := (Nat.sub_add_cancel h).symm
    conv_rhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]
    exact one_le_pow₀ (by norm_num : (1 : ENNReal) ≤ 2)
  · push Not at h
    have hsplit : ℓ = k + (ℓ - k) := (Nat.add_sub_cancel' (le_of_lt h)).symm
    conv_rhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

lemma cantorMeasure_Ico_singleton_le (k ℓ : ℕ) (s : Finset.range ℓ → Bool) :
    cantorMeasure {x : ℕ → Bool | ∀ j : Finset.range ℓ, k ≤ j.1 → x j.1 = s j} ≤
      (2 : ENNReal) ^ k * (2 : ENNReal)⁻¹ ^ ℓ := by
  let I := Finset.Ico k ℓ
  let t : I → Bool := fun j => s ⟨j.1, Finset.mem_range.mpr (Finset.mem_Ico.mp j.2).2⟩
  have hEq : {x : ℕ → Bool | ∀ j : Finset.range ℓ, k ≤ j.1 → x j.1 = s j} =
      cylinder I ({t} : Set (I → Bool)) := by
    ext x
    simp only [mem_ofPred_eq, cylinder, mem_preimage, mem_singleton_iff, funext_iff,
      Finset.restrict_def]
    constructor
    · intro hx j
      exact hx ⟨j.1, Finset.mem_range.mpr (Finset.mem_Ico.mp j.2).2⟩ (Finset.mem_Ico.mp j.2).1
    · intro hx j hj
      exact hx ⟨j.1, Finset.mem_Ico.mpr ⟨hj, Finset.mem_range.mp j.2⟩⟩
  rw [hEq, cantorMeasure_cylinder_singleton, Nat.card_Ico]
  exact inv_two_pow_sub_le k ℓ

lemma exists_kn_seq (ℓ : ℕ → ℕ) (a : ℕ → ENNReal) (ha : (∑' i, a i) ≠ ⊤)
    (δ : ℕ → ENNReal) (hδpos : ∀ r, 0 < δ r) :
    ∃ (k Nseq : ℕ → ℕ),
      StrictMono k ∧
      StrictMono Nseq ∧
      (∀ r i, i < Nseq (r + 1) → ℓ i ≤ k (r + 2)) ∧
      (∀ r, (2 : ENNReal) ^ (k r) * (∑' j, a (Nseq r + j)) < δ r) := by
  have hstep : ∀ (r k₀ M₀ : ℕ), ∃ M > M₀, (2 : ENNReal) ^ k₀ * (∑' j, a (M + j)) < δ r := by
    intro r k₀ M₀
    have hc : 0 < δ r / (2 : ENNReal) ^ k₀ :=
      ENNReal.div_pos (hδpos r).ne' (ENNReal.pow_ne_top (by norm_num))
    rcases exists_tail_lt ha hc M₀ with ⟨M, hMgt, hMlt⟩
    refine ⟨M, hMgt, ?_⟩
    have h2pos : (2 : ENNReal) ^ k₀ ≠ 0 := pow_ne_zero k₀ (by norm_num)
    have h2top : (2 : ENNReal) ^ k₀ ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have hmul := ENNReal.mul_lt_mul_right h2pos h2top hMlt
    rwa [ENNReal.mul_div_cancel h2pos h2top] at hmul
  let kn : ℕ → ℕ × ℕ :=
    Nat.rec (0, Classical.choose (hstep 0 0 0))
      (fun r prev =>
        let k' := max (prev.1 + 1) ((Finset.range prev.2).sup ℓ + 1)
        (k', Classical.choose (hstep (r + 1) k' prev.2)))
  let k : ℕ → ℕ := fun r => (kn r).1
  let Nseq : ℕ → ℕ := fun r => (kn r).2
  refine ⟨k, Nseq, ?_, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro r
    exact lt_of_lt_of_le (Nat.lt_succ_self (k r)) (le_max_left _ _)
  · apply strictMono_nat_of_lt_succ
    intro r
    exact (Classical.choose_spec (hstep (r + 1) _ (Nseq r))).1
  · intro r i hi
    have h1 : ℓ i ≤ (Finset.range (Nseq (r + 1))).sup ℓ :=
      Finset.le_sup (f := ℓ) (Finset.mem_range.mpr hi)
    have h2 : (Finset.range (Nseq (r + 1))).sup ℓ + 1 ≤ k (r + 2) := le_max_right _ _
    omega
  · intro r
    cases r with
    | zero => exact (Classical.choose_spec (hstep 0 0 0)).2
    | succ r => exact (Classical.choose_spec (hstep (r + 1) (k (r + 1)) (Nseq r))).2

lemma exists_two_block_cover (X : Set (ℕ → Bool)) (hX : cantorMeasure X = 0)
    (δ : ℕ → ENNReal) (hδpos : ∀ r, 0 < δ r) :
    ∃ (A : ℕ → Finset ℕ) (B : (r : ℕ) → Finset ((A r ∪ A (r + 1) : Finset ℕ) → Bool)),
      Pairwise (fun r₁ r₂ => Disjoint (A r₁) (A r₂)) ∧
      (∀ r, cantorMeasure (cylinder (A r ∪ A (r + 1)) (B r : Set _)) < δ r) ∧
      (∀ x ∈ X, ∀ M : ℕ, ∃ r ≥ M, (fun j : (A r ∪ A (r + 1) : Finset ℕ) => x j.1) ∈ B r) := by
  classical
  rcases exists_countable_cylinder_cover X hX with ⟨ℓ, S, hSumNeTop, hCov⟩
  let a : ℕ → ENNReal := fun i => cantorMeasure (cylinder (Finset.range (ℓ i)) (S i : Set _))
  rcases exists_kn_seq ℓ a hSumNeTop δ hδpos with ⟨k, Nseq, hk_strict, hN_strict, hℓ_le, htail⟩
  let A : ℕ → Finset ℕ := fun r => Finset.Ico (k r) (k (r + 1))
  have hA_disj : Pairwise (fun r₁ r₂ => Disjoint (A r₁) (A r₂)) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Ico] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : k (r₁ + 1) ≤ k r₂ := hk_strict.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have hle : k (r₂ + 1) ≤ k r₁ := hk_strict.monotone (Nat.succ_le_of_lt hgt)
      omega
  have hUnionEq : ∀ r, A r ∪ A (r + 1) = Finset.Ico (k r) (k (r + 2)) := by
    intro r
    ext x
    simp only [A, Finset.mem_union, Finset.mem_Ico]
    have h1 : k r ≤ k (r + 1) := hk_strict.monotone (Nat.le_succ r)
    have h2 : k (r + 1) ≤ k (r + 2) := hk_strict.monotone (Nat.le_succ (r + 1))
    have h3 : r + 1 + 1 = r + 2 := rfl
    rw [h3]
    omega
  let P : (r : ℕ) → ℕ → Finset ((A r ∪ A (r + 1) : Finset ℕ) → Bool) := fun r i =>
    Finset.univ.filter (fun t : (A r ∪ A (r + 1) : Finset ℕ) → Bool =>
      ∃ s ∈ S i, ∀ j : Finset.range (ℓ i), k r ≤ j.1 →
        ∀ hj : j.1 ∈ A r ∪ A (r + 1), t ⟨j.1, hj⟩ = s j)
  let B : (r : ℕ) → Finset ((A r ∪ A (r + 1) : Finset ℕ) → Bool) := fun r =>
    (Finset.Ico (Nseq r) (Nseq (r + 1))).biUnion (P r)
  refine ⟨A, B, hA_disj, ?_, ?_⟩
  · intro r
    have hBiUnion : (cylinder (A r ∪ A (r + 1)) (B r : Set _) : Set (ℕ → Bool)) =
        ⋃ i ∈ Finset.Ico (Nseq r) (Nseq (r + 1)),
          (cylinder (A r ∪ A (r + 1)) (P r i : Set _) : Set (ℕ → Bool)) := by
      ext x
      simp [B, cylinder]
    have hle_sum : cantorMeasure (cylinder (A r ∪ A (r + 1)) (B r : Set _)) ≤
        ∑ i ∈ Finset.Ico (Nseq r) (Nseq (r + 1)), (2 : ENNReal) ^ (k r) * a i := by
      rw [hBiUnion]
      refine le_trans (measure_biUnion_finset_le _ _) ?_
      refine Finset.sum_le_sum ?_
      intro i hi
      have hi_lt : i < Nseq (r + 1) := (Finset.mem_Ico.mp hi).2
      have hℓi : ℓ i ≤ k (r + 2) := hℓ_le r i hi_lt
      have hsub : (cylinder (A r ∪ A (r + 1)) (P r i : Set _) : Set (ℕ → Bool)) ⊆
          ⋃ s ∈ S i, {x : ℕ → Bool | ∀ j : Finset.range (ℓ i), k r ≤ j.1 → x j.1 = s j} := by
        intro x hx
        simp only [P, cylinder, mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.restrict_def] at hx
        rcases hx with ⟨s, hs, hxs⟩
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
        refine ⟨s, hs, ?_⟩
        intro j hj
        have hmem : j.1 ∈ A r ∪ A (r + 1) := by
          rw [hUnionEq r, Finset.mem_Ico]
          exact ⟨hj, lt_of_lt_of_le (Finset.mem_range.mp j.2) hℓi⟩
        exact hxs j hj hmem
      refine le_trans (measure_mono hsub) ?_
      refine le_trans (measure_biUnion_finset_le _ _) ?_
      have hsum_s : ∑ s ∈ S i,
          cantorMeasure {x : ℕ → Bool | ∀ j : Finset.range (ℓ i), k r ≤ j.1 → x j.1 = s j} ≤
          ∑ _s ∈ S i, (2 : ENNReal) ^ (k r) * (2 : ENNReal)⁻¹ ^ (ℓ i) :=
        Finset.sum_le_sum (fun s _ => cantorMeasure_Ico_singleton_le (k r) (ℓ i) s)
      refine le_trans hsum_s ?_
      simp only [Finset.sum_const, nsmul_eq_mul, a, cantorMeasure_cylinder_finset,
        Finset.card_range]
      ring_nf
      exact le_rfl
    have hsum_le_tail : ∑ i ∈ Finset.Ico (Nseq r) (Nseq (r + 1)), a i ≤ ∑' j, a (Nseq r + j) := by
      have hbij : ∑ i ∈ Finset.Ico (Nseq r) (Nseq (r + 1)), a i =
          ∑ j ∈ Finset.range (Nseq (r + 1) - Nseq r), a (Nseq r + j) := by
        refine Finset.sum_bij (fun i _ => i - Nseq r) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi
          rw [Finset.mem_range]
          omega
        · intro i₁ hi₁ i₂ hi₂ h
          rw [Finset.mem_Ico] at hi₁ hi₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          have hlt := hN_strict (Nat.lt_succ_self r)
          refine ⟨Nseq r + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
        · intro i hi
          rw [Finset.mem_Ico] at hi
          congr 1
          omega
      rw [hbij, ← sum_add_tsum_tail (fun j => a (Nseq r + j)) (Nseq (r + 1) - Nseq r)]
      exact le_self_add
    calc cantorMeasure (cylinder (A r ∪ A (r + 1)) (B r : Set _))
        ≤ ∑ i ∈ Finset.Ico (Nseq r) (Nseq (r + 1)), (2 : ENNReal) ^ (k r) * a i := hle_sum
      _ = (2 : ENNReal) ^ (k r) * ∑ i ∈ Finset.Ico (Nseq r) (Nseq (r + 1)), a i := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ENNReal) ^ (k r) * ∑' j, a (Nseq r + j) := mul_le_mul' le_rfl hsum_le_tail
      _ < δ r := htail r
  · intro x hx M
    rcases hCov x hx (Nseq M) with ⟨i, hiN, hiS⟩
    have hex : ∃ r, i < Nseq (r + 1) :=
      ⟨i, lt_of_le_of_lt (hN_strict.id_le i) (hN_strict (Nat.lt_succ_self i))⟩
    let r := Nat.find hex
    have hr_lt : i < Nseq (r + 1) := Nat.find_spec hex
    have hr_ge : Nseq r ≤ i := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [hr0]
        exact le_trans (hN_strict.monotone (Nat.zero_le M)) hiN
      · have hlt : r - 1 < Nat.find hex := Nat.sub_lt hrpos Nat.zero_lt_one
        have hnot := Nat.find_min hex hlt
        have hsucc : r - 1 + 1 = r := Nat.sub_add_cancel hrpos
        rw [hsucc] at hnot
        omega
    have hrM : M ≤ r := by
      by_contra hlt
      push Not at hlt
      have hle : Nseq (r + 1) ≤ Nseq M := hN_strict.monotone (Nat.succ_le_of_lt hlt)
      omega
    refine ⟨r, hrM, ?_⟩
    simp only [B, P, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, ⟨hr_ge, hr_lt⟩, fun j => x j.1, hiS, fun _ _ _ => rfl⟩

/-! ### Section 5: Finite Markov lemma on disjoint finsets -/

def combineFinset {U V : Finset ℕ} (a : U → Bool) (b : V → Bool) :
    ((U ∪ V : Finset ℕ) → Bool) :=
  fun j => if hj : j.1 ∈ U then a ⟨j.1, hj⟩
           else b ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hj⟩

def combineEquiv {U V : Finset ℕ} (hUV : Disjoint U V) :
    (U → Bool) × (V → Bool) ≃ ((U ∪ V : Finset ℕ) → Bool) where
  toFun p := combineFinset p.1 p.2
  invFun f :=
    (fun i => f ⟨i.1, Finset.mem_union_left V i.2⟩,
     fun j => f ⟨j.1, Finset.mem_union_right U j.2⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · simp [combineFinset, i.2]
    · have hnot : i.1 ∉ U := Finset.disjoint_right.mp hUV i.2
      simp [combineFinset, hnot]
  right_inv f := by
    ext j
    by_cases hj : j.1 ∈ U <;> simp [combineFinset, hj]

lemma finset_markov_right {U V : Finset ℕ} (hUV : Disjoint U V)
    (B : Finset ((U ∪ V : Finset ℕ) → Bool)) (η : ENNReal) :
    cantorMeasure (cylinder V ((Finset.univ.filter (fun b : V → Bool =>
      η ≤ cantorMeasure (cylinder U ((Finset.univ.filter (fun a : U → Bool =>
        combineFinset a b ∈ B)) : Set (U → Bool))))) : Set (V → Bool))) * η ≤
      cantorMeasure (cylinder (U ∪ V) (B : Set _)) := by
  classical
  let slice : (V → Bool) → Finset (U → Bool) := fun b =>
    Finset.univ.filter (fun a => combineFinset a b ∈ B)
  let bad : Finset (V → Bool) :=
    Finset.univ.filter (fun b => η ≤ cantorMeasure (cylinder U (slice b : Set _)))
  change cantorMeasure (cylinder V (bad : Set _)) * η ≤ cantorMeasure (cylinder (U ∪ V) (B : Set _))
  rw [cantorMeasure_cylinder_finset, cantorMeasure_cylinder_finset,
    Finset.card_union_of_disjoint hUV, pow_add]
  have h1 : (bad.card : ENNReal) * (2 : ENNReal)⁻¹ ^ V.card * η =
      (∑ _b ∈ bad, η) * (2 : ENNReal)⁻¹ ^ V.card := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1]
  have h2 : (∑ _b ∈ bad, η) ≤ ∑ b ∈ bad, cantorMeasure (cylinder U (slice b : Set _)) := by
    refine Finset.sum_le_sum ?_
    intro b hb
    exact (Finset.mem_filter.mp hb).2
  have h3 : ∑ b ∈ bad, cantorMeasure (cylinder U (slice b : Set _)) ≤
      ∑ b : V → Bool, ((slice b).card : ENNReal) * (2 : ENNReal)⁻¹ ^ U.card := by
    calc ∑ b ∈ bad, cantorMeasure (cylinder U (slice b : Set _))
        = ∑ b ∈ bad, ((slice b).card : ENNReal) * (2 : ENNReal)⁻¹ ^ U.card := by
          refine Finset.sum_congr rfl ?_
          intro b _
          exact cantorMeasure_cylinder_finset U (slice b)
      _ ≤ ∑ b ∈ (Finset.univ : Finset (V → Bool)),
            ((slice b).card : ENNReal) * (2 : ENNReal)⁻¹ ^ U.card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
  have h4 : ∑ b : V → Bool, (slice b).card = B.card := by
    have hcard : B.card = ∑ f : ((U ∪ V : Finset ℕ) → Bool), if f ∈ B then 1 else 0 := by
      simp
    rw [hcard, ← Equiv.sum_comp (combineEquiv hUV) (fun f => if f ∈ B then (1 : ℕ) else 0),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [Finset.card_filter]
    rfl
  calc (∑ _b ∈ bad, η) * (2 : ENNReal)⁻¹ ^ V.card
      ≤ (∑ b : V → Bool, ((slice b).card : ENNReal) * (2 : ENNReal)⁻¹ ^ U.card) *
          (2 : ENNReal)⁻¹ ^ V.card :=
        mul_le_mul' (le_trans h2 h3) le_rfl
    _ = (∑ b : V → Bool, ((slice b).card : ENNReal)) *
          ((2 : ENNReal)⁻¹ ^ U.card * (2 : ENNReal)⁻¹ ^ V.card) := by
        rw [← Finset.sum_mul, mul_assoc]
    _ = (B.card : ENNReal) * ((2 : ENNReal)⁻¹ ^ U.card * (2 : ENNReal)⁻¹ ^ V.card) := by
        rw [← Nat.cast_sum, h4]

lemma finset_markov_left {U V : Finset ℕ} (hUV : Disjoint U V)
    (B : Finset ((U ∪ V : Finset ℕ) → Bool)) (η : ENNReal) :
    cantorMeasure (cylinder U ((Finset.univ.filter (fun a : U → Bool =>
      η ≤ cantorMeasure (cylinder V ((Finset.univ.filter (fun b : V → Bool =>
        combineFinset a b ∈ B)) : Set (V → Bool))))) : Set (U → Bool))) * η ≤
      cantorMeasure (cylinder (U ∪ V) (B : Set _)) := by
  classical
  let slice : (U → Bool) → Finset (V → Bool) := fun a =>
    Finset.univ.filter (fun b => combineFinset a b ∈ B)
  let bad : Finset (U → Bool) :=
    Finset.univ.filter (fun a => η ≤ cantorMeasure (cylinder V (slice a : Set _)))
  change cantorMeasure (cylinder U (bad : Set _)) * η ≤ cantorMeasure (cylinder (U ∪ V) (B : Set _))
  rw [cantorMeasure_cylinder_finset, cantorMeasure_cylinder_finset,
    Finset.card_union_of_disjoint hUV, pow_add]
  have h1 : (bad.card : ENNReal) * (2 : ENNReal)⁻¹ ^ U.card * η =
      (∑ _a ∈ bad, η) * (2 : ENNReal)⁻¹ ^ U.card := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1]
  have h2 : (∑ _a ∈ bad, η) ≤ ∑ a ∈ bad, cantorMeasure (cylinder V (slice a : Set _)) := by
    refine Finset.sum_le_sum ?_
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  have h3 : ∑ a ∈ bad, cantorMeasure (cylinder V (slice a : Set _)) ≤
      ∑ a : U → Bool, ((slice a).card : ENNReal) * (2 : ENNReal)⁻¹ ^ V.card := by
    calc ∑ a ∈ bad, cantorMeasure (cylinder V (slice a : Set _))
        = ∑ a ∈ bad, ((slice a).card : ENNReal) * (2 : ENNReal)⁻¹ ^ V.card := by
          refine Finset.sum_congr rfl ?_
          intro a _
          exact cantorMeasure_cylinder_finset V (slice a)
      _ ≤ ∑ a ∈ (Finset.univ : Finset (U → Bool)),
            ((slice a).card : ENNReal) * (2 : ENNReal)⁻¹ ^ V.card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
  have h4 : ∑ a : U → Bool, (slice a).card = B.card := by
    have hcard : B.card = ∑ f : ((U ∪ V : Finset ℕ) → Bool), if f ∈ B then 1 else 0 := by
      simp
    rw [hcard, ← Equiv.sum_comp (combineEquiv hUV) (fun f => if f ∈ B then (1 : ℕ) else 0),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.card_filter]
    rfl
  calc (∑ _a ∈ bad, η) * (2 : ENNReal)⁻¹ ^ U.card
      ≤ (∑ a : U → Bool, ((slice a).card : ENNReal) * (2 : ENNReal)⁻¹ ^ V.card) *
          (2 : ENNReal)⁻¹ ^ U.card :=
        mul_le_mul' (le_trans h2 h3) le_rfl
    _ = (∑ a : U → Bool, ((slice a).card : ENNReal)) *
          ((2 : ENNReal)⁻¹ ^ U.card * (2 : ENNReal)⁻¹ ^ V.card) := by
        rw [← Finset.sum_mul, mul_assoc, mul_comm ((2 : ENNReal)⁻¹ ^ V.card)]
    _ = (B.card : ENNReal) * ((2 : ENNReal)⁻¹ ^ U.card * (2 : ENNReal)⁻¹ ^ V.card) := by
        rw [← Nat.cast_sum, h4]

/-! ### Section 6: Clause 2 (Bartoszyński–Talagrand smallness characterization) -/

noncomputable def epsDec (ε : ℕ → ℝ) : ℕ → ENNReal
  | 0 => min (ENNReal.ofReal (ε 0)) (2 : ENNReal)⁻¹
  | n + 1 => min (epsDec ε n) (ENNReal.ofReal (ε (n + 1)))

lemma epsDec_pos {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) : ∀ n, 0 < epsDec ε n
  | 0 => lt_min (ENNReal.ofReal_pos.mpr (hε 0)) (ENNReal.inv_pos.mpr (by norm_num))
  | n + 1 => lt_min (epsDec_pos hε n) (ENNReal.ofReal_pos.mpr (hε (n + 1)))

lemma epsDec_le_half (ε : ℕ → ℝ) : ∀ n, epsDec ε n ≤ (2 : ENNReal)⁻¹
  | 0 => min_le_right _ _
  | n + 1 => le_trans (min_le_left _ _) (epsDec_le_half ε n)

lemma epsDec_le_ofReal (ε : ℕ → ℝ) : ∀ n, epsDec ε n ≤ ENNReal.ofReal (ε n)
  | 0 => min_le_left _ _
  | _ + 1 => min_le_right _ _

lemma epsDec_antitone (ε : ℕ → ℝ) : Antitone (epsDec ε) :=
  antitone_nat_of_succ_le (fun _ => min_le_left _ _)

lemma epsDec_ne_top (ε : ℕ → ℝ) (n : ℕ) : epsDec ε n ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)) (epsDec_le_half ε n)

lemma clause2 :
    ∀ (F : Filter ℕ), F.NeBot → F ≤ Filter.cofinite →
      NullMeasurableSet (filterSet F) cantorMeasure →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
        ∃ (I : ℕ → Finset ℕ) (J : (n : ℕ) → Finset (I n → Bool)),
          Pairwise (fun m n => Disjoint (I m) (I n)) ∧
          (∀ n, cantorMeasure (cylinder (I n) (J n : Set (I n → Bool))) < ENNReal.ofReal (ε n)) ∧
          (∀ x ∈ filterSet F, ∀ N : ℕ, ∃ n ≥ N, (fun k : I n => x k) ∈ J n) := by
  classical
  intro F hF hCof hM ε hε
  have hZero : cantorMeasure (filterSet F) = 0 :=
    cantorMeasure_filterSet_eq_zero F hF hCof hM
  let δ : ℕ → ENNReal := fun r => (epsDec ε (r + 1) * (2 : ENNReal)⁻¹) ^ 2
  have hδpos : ∀ r, 0 < δ r := fun r =>
    ENNReal.pow_pos (ENNReal.mul_pos (epsDec_pos hε (r + 1)).ne'
      (ENNReal.inv_pos.mpr (by norm_num)).ne') 2
  rcases exists_two_block_cover (filterSet F) hZero δ hδpos with ⟨A, B, hA_disj, hB_meas, hB_cov⟩
  let sliceE : (m : ℕ) → (A (2 * m + 1) → Bool) → Finset (A (2 * m) → Bool) := fun m b =>
    Finset.univ.filter (fun t => combineFinset t b ∈ B (2 * m))
  let sliceO : (m : ℕ) → (A (2 * m + 1) → Bool) → Finset (A (2 * m + 2) → Bool) := fun m b =>
    Finset.univ.filter (fun t => combineFinset b t ∈ B (2 * m + 1))
  let Bad1 : (m : ℕ) → Finset (A (2 * m + 1) → Bool) := fun m =>
    Finset.univ.filter (fun b =>
      epsDec ε m * (2 : ENNReal)⁻¹ ≤ cantorMeasure (cylinder (A (2 * m)) (sliceE m b : Set _)))
  let Bad2 : (m : ℕ) → Finset (A (2 * m + 1) → Bool) := fun m =>
    Finset.univ.filter (fun b =>
      epsDec ε (m + 1) * (2 : ENNReal)⁻¹ ≤
        cantorMeasure (cylinder (A (2 * m + 2)) (sliceO m b : Set _)))
  let Bad : (m : ℕ) → Finset (A (2 * m + 1) → Bool) := fun m => Bad1 m ∪ Bad2 m
  have hBad_meas : ∀ m, cantorMeasure (cylinder (A (2 * m + 1)) (Bad m : Set _)) < epsDec ε m := by
    intro m
    have hdisjE : Disjoint (A (2 * m)) (A (2 * m + 1)) :=
      hA_disj (show 2 * m ≠ 2 * m + 1 by omega)
    have hdisjO : Disjoint (A (2 * m + 1)) (A (2 * m + 2)) :=
      hA_disj (show 2 * m + 1 ≠ 2 * m + 2 by omega)
    have hB1 : cantorMeasure (cylinder (A (2 * m + 1)) (Bad1 m : Set _)) <
        epsDec ε m * (2 : ENNReal)⁻¹ := by
      have hm := finset_markov_right hdisjE (B (2 * m)) (epsDec ε m * (2 : ENNReal)⁻¹)
      have hlt : cantorMeasure (cylinder (A (2 * m + 1)) (Bad1 m : Set _)) *
          (epsDec ε m * (2 : ENNReal)⁻¹) <
          (epsDec ε m * (2 : ENNReal)⁻¹) * (epsDec ε m * (2 : ENNReal)⁻¹) := by
        calc cantorMeasure (cylinder (A (2 * m + 1)) (Bad1 m : Set _)) *
              (epsDec ε m * (2 : ENNReal)⁻¹)
            ≤ cantorMeasure (cylinder (A (2 * m) ∪ A (2 * m + 1)) (B (2 * m) : Set _)) := hm
          _ < δ (2 * m) := hB_meas (2 * m)
          _ = (epsDec ε (2 * m + 1) * (2 : ENNReal)⁻¹) *
                (epsDec ε (2 * m + 1) * (2 : ENNReal)⁻¹) := by simp [δ, sq]
          _ ≤ (epsDec ε m * (2 : ENNReal)⁻¹) * (epsDec ε m * (2 : ENNReal)⁻¹) := by
              have hle : epsDec ε (2 * m + 1) * (2 : ENNReal)⁻¹ ≤ epsDec ε m * (2 : ENNReal)⁻¹ :=
                mul_le_mul' (epsDec_antitone ε (by omega)) le_rfl
              exact mul_le_mul' hle hle
      have hpos : epsDec ε m * (2 : ENNReal)⁻¹ ≠ 0 :=
        mul_ne_zero (epsDec_pos hε m).ne' (ENNReal.inv_pos.mpr (by norm_num)).ne'
      have htop : epsDec ε m * (2 : ENNReal)⁻¹ ≠ ⊤ :=
        ENNReal.mul_ne_top (epsDec_ne_top ε m) (ENNReal.inv_ne_top.mpr (by norm_num))
      exact (ENNReal.mul_lt_mul_iff_left hpos htop).mp hlt
    have hB2 : cantorMeasure (cylinder (A (2 * m + 1)) (Bad2 m : Set _)) <
        epsDec ε m * (2 : ENNReal)⁻¹ := by
      have hm := finset_markov_left hdisjO (B (2 * m + 1)) (epsDec ε (m + 1) * (2 : ENNReal)⁻¹)
      have hlt : cantorMeasure (cylinder (A (2 * m + 1)) (Bad2 m : Set _)) *
          (epsDec ε (m + 1) * (2 : ENNReal)⁻¹) <
          (epsDec ε m * (2 : ENNReal)⁻¹) * (epsDec ε (m + 1) * (2 : ENNReal)⁻¹) := by
        calc cantorMeasure (cylinder (A (2 * m + 1)) (Bad2 m : Set _)) *
              (epsDec ε (m + 1) * (2 : ENNReal)⁻¹)
            ≤ cantorMeasure (cylinder (A (2 * m + 1) ∪ A (2 * m + 2)) (B (2 * m + 1) : Set _)) := hm
          _ < δ (2 * m + 1) := hB_meas (2 * m + 1)
          _ = (epsDec ε (2 * m + 2) * (2 : ENNReal)⁻¹) *
                (epsDec ε (2 * m + 2) * (2 : ENNReal)⁻¹) := by simp [δ, sq]
          _ ≤ (epsDec ε m * (2 : ENNReal)⁻¹) * (epsDec ε (m + 1) * (2 : ENNReal)⁻¹) := by
              have hle1 : epsDec ε (2 * m + 2) * (2 : ENNReal)⁻¹ ≤ epsDec ε m * (2 : ENNReal)⁻¹ :=
                mul_le_mul' (epsDec_antitone ε (by omega)) le_rfl
              have hle2 : epsDec ε (2 * m + 2) * (2 : ENNReal)⁻¹ ≤
                  epsDec ε (m + 1) * (2 : ENNReal)⁻¹ :=
                mul_le_mul' (epsDec_antitone ε (by omega)) le_rfl
              exact mul_le_mul' hle1 hle2
      have hpos : epsDec ε (m + 1) * (2 : ENNReal)⁻¹ ≠ 0 :=
        mul_ne_zero (epsDec_pos hε (m + 1)).ne' (ENNReal.inv_pos.mpr (by norm_num)).ne'
      have htop : epsDec ε (m + 1) * (2 : ENNReal)⁻¹ ≠ ⊤ :=
        ENNReal.mul_ne_top (epsDec_ne_top ε (m + 1)) (ENNReal.inv_ne_top.mpr (by norm_num))
      exact (ENNReal.mul_lt_mul_iff_left hpos htop).mp hlt
    have hU : (cylinder (A (2 * m + 1)) (Bad m : Set _) : Set (ℕ → Bool)) =
        cylinder (A (2 * m + 1)) (Bad1 m : Set _) ∪ cylinder (A (2 * m + 1)) (Bad2 m : Set _) := by
      ext x
      simp [Bad, cylinder]
    calc cantorMeasure (cylinder (A (2 * m + 1)) (Bad m : Set _))
        ≤ cantorMeasure (cylinder (A (2 * m + 1)) (Bad1 m : Set _)) +
            cantorMeasure (cylinder (A (2 * m + 1)) (Bad2 m : Set _)) := by
          rw [hU]
          exact measure_union_le _ _
      _ < epsDec ε m * (2 : ENNReal)⁻¹ + epsDec ε m * (2 : ENNReal)⁻¹ :=
          ENNReal.add_lt_add hB1 hB2
      _ = epsDec ε m := by
          rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  by_cases hCase : ∀ r ∈ filterSet F, ∀ N : ℕ, ∃ m ≥ N, (fun j : A (2 * m + 1) => r j.1) ∈ Bad m
  · refine ⟨fun m => A (2 * m + 1), Bad, ?_, ?_, hCase⟩
    · intro m₁ m₂ hne
      exact hA_disj (show 2 * m₁ + 1 ≠ 2 * m₂ + 1 by omega)
    · intro m
      exact lt_of_lt_of_le (hBad_meas m) (epsDec_le_ofReal ε m)
  · push Not at hCase
    rcases hCase with ⟨r, hrF, M₀, hM₀⟩
    let I : ℕ → Finset ℕ := fun n => A (2 * (n + M₀ + 1))
    let J : (n : ℕ) → Finset (I n → Bool) := fun n =>
      sliceE (n + M₀ + 1) (fun j => r j.1) ∪ sliceO (n + M₀) (fun j => r j.1)
    refine ⟨I, J, ?_, ?_, ?_⟩
    · intro n₁ n₂ hne
      exact hA_disj (show 2 * (n₁ + M₀ + 1) ≠ 2 * (n₂ + M₀ + 1) by omega)
    · intro n
      have hnot1 : (fun j : A (2 * (n + M₀ + 1) + 1) => r j.1) ∉ Bad (n + M₀ + 1) :=
        hM₀ (n + M₀ + 1) (by omega)
      have hnot2 : (fun j : A (2 * (n + M₀) + 1) => r j.1) ∉ Bad (n + M₀) :=
        hM₀ (n + M₀) (by omega)
      have hlt1 : cantorMeasure (cylinder (I n) (sliceE (n + M₀ + 1) (fun j => r j.1) : Set _)) <
          epsDec ε (n + M₀ + 1) * (2 : ENNReal)⁻¹ := by
        have hnb : (fun j : A (2 * (n + M₀ + 1) + 1) => r j.1) ∉ Bad1 (n + M₀ + 1) :=
          fun h => hnot1 (Finset.mem_union_left _ h)
        simp only [Bad1, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnb
        exact hnb
      have hlt2 : cantorMeasure (cylinder (I n) (sliceO (n + M₀) (fun j => r j.1) : Set _)) <
          epsDec ε (n + M₀ + 1) * (2 : ENNReal)⁻¹ := by
        have hnb : (fun j : A (2 * (n + M₀) + 1) => r j.1) ∉ Bad2 (n + M₀) :=
          fun h => hnot2 (Finset.mem_union_right _ h)
        simp only [Bad2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnb
        exact hnb
      have hU : (cylinder (I n) (J n : Set _) : Set (ℕ → Bool)) =
          cylinder (I n) (sliceE (n + M₀ + 1) (fun j => r j.1) : Set _) ∪
          cylinder (I n) (sliceO (n + M₀) (fun j => r j.1) : Set _) := by
        ext x
        simp [J, cylinder]
      calc cantorMeasure (cylinder (I n) (J n : Set _))
          ≤ cantorMeasure (cylinder (I n) (sliceE (n + M₀ + 1) (fun j => r j.1) : Set _)) +
            cantorMeasure (cylinder (I n) (sliceO (n + M₀) (fun j => r j.1) : Set _)) := by
            rw [hU]
            exact measure_union_le _ _
        _ < epsDec ε (n + M₀ + 1) * (2 : ENNReal)⁻¹ + epsDec ε (n + M₀ + 1) * (2 : ENNReal)⁻¹ :=
            ENNReal.add_lt_add hlt1 hlt2
        _ = epsDec ε (n + M₀ + 1) := by
            rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
        _ ≤ epsDec ε n := epsDec_antitone ε (by omega)
        _ ≤ ENNReal.ofReal (ε n) := epsDec_le_ofReal ε n
    · intro x hxF N
      let x' : ℕ → Bool := fun i => if (∃ m : ℕ, i ∈ A (2 * m)) then x i else r i
      have hx'F : x' ∈ filterSet F := by
        have hinter : {i : ℕ | x i = true} ∩ {i : ℕ | r i = true} ∈ F :=
          Filter.inter_mem hxF hrF
        refine Filter.mem_of_superset hinter ?_
        intro i hi
        simp only [mem_inter_iff, mem_ofPred_eq] at hi ⊢
        dsimp only [x']
        split_ifs <;> [exact hi.1; exact hi.2]
      rcases hB_cov x' hx'F (2 * (N + M₀ + 1)) with ⟨q, hqge, hqB⟩
      rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hq2 : m + m = 2 * m := by omega
        rw [hq2] at hqge hqB
        have hmge : N + M₀ + 1 ≤ m := by omega
        let n := m - (M₀ + 1)
        have hnN : N ≤ n := by omega
        have hm_eq : m = n + M₀ + 1 := by omega
        refine ⟨n, hnN, ?_⟩
        dsimp only [J]
        refine Finset.mem_union_left _ ?_
        have hqB' :
            (fun j : (A (2 * (n + M₀ + 1)) ∪ A (2 * (n + M₀ + 1) + 1) : Finset ℕ) => x' j.1) ∈
              B (2 * (n + M₀ + 1)) := by
          have htrans : ∀ a b : ℕ, a = b →
              (fun j : (A (2 * a) ∪ A (2 * a + 1) : Finset ℕ) => x' j.1) ∈ B (2 * a) →
              (fun j : (A (2 * b) ∪ A (2 * b + 1) : Finset ℕ) => x' j.1) ∈ B (2 * b) := by
            rintro a _ rfl h
            exact h
          exact htrans m (n + M₀ + 1) hm_eq hqB
        simp only [sliceE, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcomb : combineFinset (fun j : A (2 * (n + M₀ + 1)) => x j.1)
            (fun j : A (2 * (n + M₀ + 1) + 1) => r j.1) =
            (fun j : (A (2 * (n + M₀ + 1)) ∪ A (2 * (n + M₀ + 1) + 1) : Finset ℕ) => x' j.1) := by
          ext j
          dsimp only [combineFinset, x']
          by_cases hj : j.1 ∈ A (2 * (n + M₀ + 1))
          · rw [dif_pos hj, if_pos ⟨n + M₀ + 1, hj⟩]
          · rw [dif_neg hj]
            have hj2 : j.1 ∈ A (2 * (n + M₀ + 1) + 1) := (Finset.mem_union.mp j.2).resolve_left hj
            have hno : ¬ ∃ m' : ℕ, j.1 ∈ A (2 * m') := by
              rintro ⟨m', hm'⟩
              exact Finset.disjoint_left.mp
                (hA_disj (show 2 * (n + M₀ + 1) + 1 ≠ 2 * m' by omega)) hj2 hm'
            rw [if_neg hno]
        change combineFinset (fun j : A (2 * (n + M₀ + 1)) => x j.1)
            (fun j : A (2 * (n + M₀ + 1) + 1) => r j.1) ∈ B (2 * (n + M₀ + 1))
        rw [hcomb]
        exact hqB'
      · have hmge : N + M₀ + 1 ≤ m := by omega
        let n := m - M₀
        have hnN : N ≤ n := by omega
        have hm_eq : m = n + M₀ := by omega
        refine ⟨n, hnN, ?_⟩
        dsimp only [J]
        refine Finset.mem_union_right _ ?_
        have hqB' :
            (fun j : (A (2 * (n + M₀) + 1) ∪ A (2 * (n + M₀) + 2) : Finset ℕ) => x' j.1) ∈
              B (2 * (n + M₀) + 1) := by
          have htrans : ∀ a b : ℕ, a = b →
              (fun j : (A (2 * a + 1) ∪ A (2 * a + 2) : Finset ℕ) => x' j.1) ∈ B (2 * a + 1) →
              (fun j : (A (2 * b + 1) ∪ A (2 * b + 2) : Finset ℕ) => x' j.1) ∈ B (2 * b + 1) := by
            rintro a _ rfl h
            exact h
          exact htrans m (n + M₀) hm_eq hqB
        simp only [sliceO, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcomb : combineFinset (fun j : A (2 * (n + M₀) + 1) => r j.1)
            (fun j : A (2 * (n + M₀) + 2) => x j.1) =
            (fun j : (A (2 * (n + M₀) + 1) ∪ A (2 * (n + M₀) + 2) : Finset ℕ) => x' j.1) := by
          ext j
          dsimp only [combineFinset, x']
          by_cases hj : j.1 ∈ A (2 * (n + M₀) + 1)
          · rw [dif_pos hj]
            have hno : ¬ ∃ m' : ℕ, j.1 ∈ A (2 * m') := by
              rintro ⟨m', hm'⟩
              exact Finset.disjoint_left.mp
                (hA_disj (show 2 * (n + M₀) + 1 ≠ 2 * m' by omega)) hj hm'
            rw [if_neg hno]
          · rw [dif_neg hj]
            have hj2 : j.1 ∈ A (2 * (n + M₀) + 2) := (Finset.mem_union.mp j.2).resolve_left hj
            rw [if_pos ⟨n + M₀ + 1, hj2⟩]
        change combineFinset (fun j : A (2 * (n + M₀) + 1) => r j.1)
            (fun j : A (2 * (n + M₀) + 2) => x j.1) ∈ B (2 * (n + M₀) + 1)
        rw [hcomb]
        exact hqB'

/-! ### Section 7: Clause 3 (upward-closed core and minimum-weight lower bound) -/

lemma clause3 :
    ∀ (F : Filter ℕ) (I : ℕ → Finset ℕ) (J : (n : ℕ) → Finset (I n → Bool)),
      F.NeBot →
      Pairwise (fun m n => Disjoint (I m) (I n)) →
      (∀ n, cantorMeasure (cylinder (I n) (J n : Set (I n → Bool))) < (2 : ENNReal)⁻¹ ^ (n + 1)) →
      (∀ x ∈ filterSet F, ∀ N : ℕ, ∃ n ≥ N, (fun k : I n => x k) ∈ J n) →
      (∀ n s, s ∈ upwardCore (J n) → ∀ t, (∀ k : I n, s k = true → t k = true) →
        t ∈ upwardCore (J n)) ∧
      (∀ x ∈ filterSet F, ∀ N : ℕ, ∃ n ≥ N, (fun k : I n => x k) ∈ upwardCore (J n)) ∧
      (∀ n s, s ∈ upwardCore (J n) →
        n + 1 ≤ (Finset.univ.filter (fun k : I n => s k = true)).card) := by
  classical
  intro F I J _hF hDisj hMeas hCov
  refine ⟨?_, ?_, ?_⟩
  · intro n s hs t hst
    simp only [upwardCore, Finset.mem_filter] at hs ⊢
    refine ⟨hs.2 t hst, ?_⟩
    intro u htu
    exact hs.2 u (fun k hk => htu k (hst k hk))
  · intro x hx N
    by_contra hnone
    push Not at hnone
    have hex : ∀ n ≥ N, ∃ t : I n → Bool,
        (∀ k : I n, x k.1 = true → t k = true) ∧ t ∉ J n := by
      intro n hn
      have hnot := hnone n hn
      simp only [upwardCore, Finset.mem_filter, not_and, not_forall] at hnot
      by_cases hmem : (fun k : I n => x k.1) ∈ J n
      · rcases hnot hmem with ⟨t, hxt, htJ⟩
        exact ⟨t, hxt, htJ⟩
      · exact ⟨fun k => x k.1, fun _ h => h, hmem⟩
    let tChoice : (m : ℕ) → m ≥ N → (I m → Bool) := fun m hm => Classical.choose (hex m hm)
    let y : ℕ → Bool := fun k =>
      if h : ∃ n ≥ N, k ∈ I n then
        tChoice (Classical.choose h) (Classical.choose_spec h).1 ⟨k, (Classical.choose_spec h).2⟩
      else x k
    have hxy : ∀ k, x k = true → y k = true := by
      intro k hk
      dsimp only [y]
      split_ifs with h
      · exact (Classical.choose_spec (hex (Classical.choose h) (Classical.choose_spec h).1)).1
          ⟨k, (Classical.choose_spec h).2⟩ hk
      · exact hk
    have hyF : y ∈ filterSet F := Filter.mem_of_superset hx (fun k hk => hxy k hk)
    rcases hCov y hyF N with ⟨n, hn, hyn⟩
    have hy_eq : (fun k : I n => y k.1) = tChoice n hn := by
      ext k
      have hexk : ∃ m ≥ N, k.1 ∈ I m := ⟨n, hn, k.2⟩
      have huniq : Classical.choose hexk = n := by
        by_contra hne
        exact Finset.disjoint_left.mp (hDisj hne) (Classical.choose_spec hexk).2 k.2
      dsimp only [y]
      rw [dif_pos hexk]
      have hsub : ∀ (m : ℕ) (hm : m ≥ N) (hk : k.1 ∈ I m), m = n →
          tChoice m hm ⟨k.1, hk⟩ = tChoice n hn k := by
        rintro m hm hk rfl
        rfl
      exact hsub (Classical.choose hexk) (Classical.choose_spec hexk).1 (Classical.choose_spec hexk).2
        huniq
    rw [hy_eq] at hyn
    exact (Classical.choose_spec (hex n hn)).2 hyn
  · intro n s hs
    simp only [upwardCore, Finset.mem_filter] at hs
    let S : Finset (I n) := Finset.univ.filter (fun k : I n => s k = true)
    let A : Finset ℕ := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : A.card = S.card := Finset.card_map _
    have hsub : (cylinder A ({fun _ : A => true} : Set (A → Bool)) : Set (ℕ → Bool)) ⊆
        cylinder (I n) (J n : Set (I n → Bool)) := by
      intro x hx
      simp only [cylinder, mem_preimage, mem_singleton_iff, funext_iff, Finset.restrict_def] at hx
      simp only [cylinder, mem_preimage, Finset.mem_coe, Finset.restrict_def]
      apply hs.2
      intro k hk
      have hkA : k.1 ∈ A := by
        simp only [A, Finset.mem_map, Function.Embedding.coeFn_mk, S, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨k, hk, rfl⟩
      exact hx ⟨k.1, hkA⟩
    have hlt : (2 : ENNReal)⁻¹ ^ S.card < (2 : ENNReal)⁻¹ ^ (n + 1) := by
      calc (2 : ENNReal)⁻¹ ^ S.card
          = (2 : ENNReal)⁻¹ ^ A.card := by rw [hcard]
        _ = cantorMeasure (cylinder A ({fun _ : A => true} : Set (A → Bool))) :=
            (cantorMeasure_cylinder_singleton A _).symm
        _ ≤ cantorMeasure (cylinder (I n) (J n : Set (I n → Bool))) := measure_mono hsub
        _ < (2 : ENNReal)⁻¹ ^ (n + 1) := hMeas n
    by_contra hle
    push Not at hle
    have hge : (2 : ENNReal)⁻¹ ^ (n + 1) ≤ (2 : ENNReal)⁻¹ ^ S.card :=
      pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.mpr (by norm_num)) (le_of_lt hle)
    exact not_lt_of_ge hge hlt

/-! ### Section 8: Clause 1 (Mokobodzki's Theorem) -/

lemma clause1 :
    ∀ (F : Filter ℕ), F.NeBot → F ≤ Filter.cofinite → IsRapid F →
      ¬ NullMeasurableSet (filterSet F) cantorMeasure := by
  classical
  intro F hF hCof hRapid hM
  let ε : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hε : ∀ n, 0 < ε n := fun n => pow_pos (by norm_num) (n + 1)
  rcases clause2 F hF hCof hM ε hε with ⟨I, J, hDisj, hMeasReal, hCov⟩
  have hMeas : ∀ n, cantorMeasure (cylinder (I n) (J n : Set (I n → Bool))) <
      (2 : ENNReal)⁻¹ ^ (n + 1) := by
    intro n
    have hEq : ENNReal.ofReal (ε n) = (2 : ENNReal)⁻¹ ^ (n + 1) := by
      rw [show ε n = (1 / 2 : ℝ) ^ (n + 1) from rfl, ENNReal.ofReal_pow (by norm_num)]
      congr 1
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    simpa [hEq] using hMeasReal n
  rcases clause3 F I J hF hDisj hMeas hCov with ⟨_, hCoreCov, hCoreCard⟩
  let M : ℕ → ℕ := fun n => (I n).sup id + 1
  let f : ℕ → ℕ := Nat.rec (M 0) (fun n prev => max (prev + 1) (M (n + 1)))
  have hf_strict : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact lt_of_lt_of_le (Nat.lt_succ_self (f n)) (le_max_left _ _)
  have hf_ge : ∀ n, M n ≤ f n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  rcases hRapid f hf_strict with ⟨b, hbF, hbCard⟩
  rcases hCoreCov b hbF 0 with ⟨n, _, hnCore⟩
  have hlb : n + 1 ≤ (Finset.univ.filter (fun k : I n => b k.1 = true)).card :=
    hCoreCard n (fun k : I n => b k.1) hnCore
  have hub : (Finset.univ.filter (fun k : I n => b k.1 = true)).card ≤
      ((Finset.range (f n)).filter (fun k => b k = true)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hk ⊢
      refine ⟨?_, hk⟩
      have hk1 : k.1 < M n := Nat.lt_succ_of_le (Finset.le_sup (f := id) k.2)
      exact lt_of_lt_of_le hk1 (hf_ge n)
    · intro k₁ _ k₂ _ h
      exact Subtype.ext h
  have hle : n + 1 ≤ n := le_trans (le_trans hlb hub) (hbCard n)
  omega

end OMA_mo_464069_Proof

theorem OMA.solution : type_of% @OMA.S_mo_464069.main :=
  ⟨OMA_mo_464069_Proof.clause1, OMA_mo_464069_Proof.clause2, OMA_mo_464069_Proof.clause3⟩
