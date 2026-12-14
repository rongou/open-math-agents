import OMAStatements.S_mo_327876

noncomputable section
open Polynomial PrimeSpectrum OMA.S_mo_327876
open scoped nonZeroDivisors
variable {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K]
  [IsFractionRing D K]

/-- Clear a common denominator and recover the fixed-divisor condition in D. -/
private theorem cover (x : iv D K) : ∃ s, x ∈ stage D K s := by
  let f := IsLocalization.integerNormalization D⁰ x.val
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec D⁰ x.val
  have hn : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hm : f.map (algebraMap D K) = C (algebraMap D K d) * x.val := by
    rw [show f.map (algebraMap D K) = d • x.val from he, Algebra.smul_def]
    rfl
  have hdv (a : D) : d ∣ f.eval a := by
    obtain ⟨b,hb⟩ := x.property a
    refine ⟨b, IsFractionRing.injective D K ?_⟩
    rw [← eval_map_apply, hm, eval_mul, eval_C, hb, map_mul]
  let t : Test D := ⟨f,d,hn,hdv⟩
  refine ⟨{t}, Algebra.subset_adjoin ⟨t, Finset.mem_singleton_self t, ?_⟩⟩
  apply Subtype.ext
  change C (algebraMap D K d)⁻¹ * f.map (algebraMap D K) = x.val
  rw [hm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ((map_ne_zero_iff _
    (IsFractionRing.injective D K)).mpr hn), map_one, one_mul]

/- Gluing on a directed union of subalgebras, including the Zariski topology. -/
set_option maxHeartbeats 800000 in
private theorem glueSpec {R A I : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (B : Finset I → Subalgebra R A) (mono : Monotone B)
    (exhaust : ∀ x : A, ∃ s, x ∈ B s) :
    ∃ e : PrimeSpectrum A ≃ₜ Families B mono,
      ∀ P s, (e P).val s = comap (B s).val.toRingHom P := by
  classical
  let res : PrimeSpectrum (A) → Families B mono := fun P =>
    ⟨fun s => comap (B s).val.toRingHom P, fun _ _ _ => rfl⟩
  let belongs (P : Families B mono) (x : A) : Prop :=
    ∃ s, ∃ h : x ∈ B s, (⟨x,h⟩ : B s) ∈ (P.val s).asIdeal
  have localize (P : Families B mono) (s) (x : B s) :
      belongs P x.val ↔ x ∈ (P.val s).asIdeal := by
    refine ⟨?_, fun h => ⟨s,x.property,h⟩⟩
    rintro ⟨t,ht,h⟩
    rw [← P.property s (s ∪ t) Finset.subset_union_left]
    rw [← P.property t (s ∪ t) Finset.subset_union_right] at h
    exact h
  have both (x y : A) : ∃ s, x ∈ B s ∧ y ∈ B s := by
    obtain ⟨s,h⟩ := exhaust x
    obtain ⟨t,k⟩ := exhaust y
    exact ⟨s ∪ t, mono Finset.subset_union_left h, mono Finset.subset_union_right k⟩
  let glue (P : Families B mono) : Ideal (A) :=
    { carrier := belongs P
      zero_mem' := (localize P ∅ 0).mpr (Ideal.zero_mem _)
      add_mem' := by
        intro x y hx hy
        obtain ⟨s,h,k⟩ := both x y
        let a : B s := ⟨x,h⟩
        let b : B s := ⟨y,k⟩
        exact (localize P s (a+b)).mpr (add_mem ((localize P s a).mp hx)
          ((localize P s b).mp hy))
      smul_mem' := by
        intro x y hy
        obtain ⟨s,h,k⟩ := both x y
        let a : B s := ⟨x,h⟩
        let b : B s := ⟨y,k⟩
        exact (localize P s (a*b)).mpr ((P.val s).asIdeal.mul_mem_left a
          ((localize P s b).mp hy)) }
  have prime (P : Families B mono) : (glue P).IsPrime := by
    refine Ideal.isPrime_iff.mpr ⟨(Ideal.ne_top_iff_one _).mpr ?_, ?_⟩
    · intro h
      exact (Ideal.ne_top_iff_one _).mp (P.val ∅).isPrime.ne_top ((localize P ∅ 1).mp h)
    · intro x y hxy
      obtain ⟨s,h,k⟩ := both x y
      let a : B s := ⟨x,h⟩
      let b : B s := ⟨y,k⟩
      exact ((P.val s).isPrime.mem_or_mem ((localize P s (a*b)).mp hxy)).imp
        (localize P s a).mpr (localize P s b).mpr
  let back : Families B mono → PrimeSpectrum (A) := fun P => ⟨glue P,prime P⟩
  have left : Function.LeftInverse back res := by
    intro P
    apply PrimeSpectrum.ext
    ext x
    obtain ⟨s,h⟩ := exhaust x
    exact localize (res P) s ⟨x,h⟩
  have right : Function.RightInverse back res := by
    intro P
    apply Subtype.ext
    funext s
    apply PrimeSpectrum.ext
    ext x
    exact localize P s x
  refine ⟨⟨⟨res,back,left,right⟩, ?_, ?_⟩, fun _ _ => rfl⟩
  · change Continuous res
    exact (continuous_pi fun s => continuous_comap (B s).val.toRingHom).subtype_mk _
  · change Continuous back
    apply isTopologicalBasis_basic_opens.continuous_iff.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨s,h⟩ := exhaust x
    let a : B s := ⟨x,h⟩
    let proj : Families B mono → PrimeSpectrum (B s) := fun P => P.val s
    have hc : Continuous proj := (continuous_apply s).comp continuous_subtype_val
    have he : back ⁻¹' (basicOpen x : Set _) = proj ⁻¹' (basicOpen a : Set _) := by
      ext P
      exact not_congr (localize P s a)
    rw [he]
    exact (basicOpen a).isOpen.preimage hc

theorem OMA.solution : type_of% @OMA.S_mo_327876.main := by
  intro D K _ _ _ _ _
  exact glueSpec (stage D K) (fun _ _ h => Algebra.adjoin_mono (Set.image_mono h)) cover

