import OMAStatements.S_mo_439781

/- Crux (firstJetEq).
∀ {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (𝓡 d) ∞ X] [T2Space X] [SecondCountableTopology X]
    {k m n : ℕ} (form : PlotForm d X k) (p : Plot d X m) (q : Plot d X n)
    (x : p.domain) (y : q.domain) (a : Fin k → Coord m) (b : Fin k → Coord n),
  p.loop x = q.loop y →
  (∀ (i : Fin k) (t : Circle), partialVelocity p x t (a i) = partialVelocity q y t (b i)) →
  form.along p x a = form.along q y b
-/

open scoped Manifold ContDiff Bundle Topology
open Set Filter TopologicalSpace
open OMA.S_mo_439781

namespace OMA

private def compactFiberDomain {A : Type*} [TopologicalSpace A]
    (S : Set (A × Circle)) (hS : IsOpen S) : Opens A :=
  ⟨(Prod.fst '' Sᶜ)ᶜ, (isClosedMap_fst_of_compactSpace _ hS.isClosed_compl).isOpen_compl⟩

private theorem mem_compactFiberDomain {A : Type*} [TopologicalSpace A]
    {S : Set (A × Circle)} {hS : IsOpen S} {a : A} :
    a ∈ compactFiberDomain S hS ↔ ∀ t, (a, t) ∈ S := by
  change a ∉ Prod.fst '' Sᶜ ↔ _
  classical
  constructor
  · intro ha t
    by_contra ht
    exact ha ⟨(a, t), ht, rfl⟩
  · rintro ha ⟨⟨b, t⟩, ht, rfl⟩
    exact ht (ha t)

section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]

private def plotOn {n : ℕ} (S : Set (Coord n × Circle)) (hS : IsOpen S)
    (F : Coord n × Circle → X) (hF : ContMDiffOn ((𝓡 n).prod (𝓡 1)) (𝓡 d) ∞ F S) :
    Plot d X n := by
  let U := compactFiberDomain S hS
  have h : ContMDiff ((𝓡 n).prod (𝓡 1)) (𝓡 d) ∞
      (fun z : U × Circle => F (z.1, z.2)) :=
    hF.comp_contMDiff ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd)
      (fun z => mem_compactFiberDomain.mp z.1.property z.2)
  exact ⟨U, fun u => ⟨fun t => F (u, t), h.comp (contMDiff_const.prodMk contMDiff_id)⟩, h⟩

end

section

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem openValDerivative (U : Opens A) (x : U) :
    mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A) (Subtype.val : U → A) x = ContinuousLinearMap.id ℝ A := by
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have he := U.chartAt_subtype_val_symm_eventuallyEq (H := A) (x := x)
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm] at he
  change HasFDerivWithinAt _ _ _ _
  change HasFDerivWithinAt (Subtype.val ∘ (chartAt A x).symm) _
    (range (𝓘(ℝ, A))) (chartAt A x x)
  have hx : chartAt A x x = (x : A) := by
    change chartAt A (x : A) x = (x : A)
    rw [chartAt_self_eq]
    rfl
  rw [hx]
  exact ((hasFDerivAt_id (x : A)).congr_of_eventuallyEq he.symm).hasFDerivWithinAt

private theorem smoothOpenLift {M : Type*} [TopologicalSpace M] [ChartedSpace A M]
    {V : Opens B} (f : M → V) (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ (fun x => (f x : B))) :
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨tendsto_subtype_rng.mpr (hf x).continuousAt, ?_⟩
  have h := (contMDiffAt_iff.mp (hf x)).2
  change ContDiffWithinAt ℝ ∞ _ _ _ at h
  exact h

end

section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]
  [IsManifold (𝓡 d) ∞ X] [T2Space X] [SecondCountableTopology X]

private theorem chartCover (γ : Loop d X) :
    ∃ (m : ℕ) (center : Fin m → X)
      (b : ∀ i, SmoothBumpFunction (𝓡 d) (center i)) (η : Fin m → Circle → ℝ),
      (∀ i, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (η i)) ∧
      (∀ i t, t ∈ tsupport (η i) → b i =ᶠ[𝓝 (γ t)] fun _ => 1) ∧
      (∀ t, ∃ i, η i =ᶠ[𝓝 t] fun _ => 1) := by
  classical
  have h (t : Circle) :
      ∃ (b : SmoothBumpFunction (𝓡 d) (γ t)) (η : SmoothBumpFunction (𝓡 1) t),
        ∀ s ∈ tsupport η, (b : X → ℝ) =ᶠ[𝓝 (γ s)] fun _ => 1 := by
    obtain ⟨b, _, _⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 d) (γ t)).mem_iff.mp
        (show (Set.univ : Set X) ∈ 𝓝 (γ t) from Filter.univ_mem)
    let U : Set X := {x | (b : X → ℝ) =ᶠ[𝓝 x] fun _ => 1}
    have hU : U ∈ 𝓝 (γ t) := by
      apply eventually_eventually_nhds.mpr
      exact b.eventuallyEq_one
    obtain ⟨η, _, hη⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 1) t).mem_iff.mp
        (γ.contMDiff.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨b, η, fun s hs => hη hs⟩
  choose b η hη using h
  let V (t : Circle) : Set Circle := interior {s | η t s = 1}
  have hV (t : Circle) : t ∈ V t := mem_interior_iff_mem_nhds.mpr (η t).eventuallyEq_one
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V (fun _ => isOpen_interior)
    (fun t _ => mem_iUnion.mpr ⟨t, hV t⟩)
  let e := (Fintype.equivFin (↥S)).symm
  refine ⟨_, fun i => γ (e i), fun i => b (e i), fun i => η (e i),
    fun i => (η (e i)).contMDiff, fun i => hη (e i), ?_⟩
  intro t
  have ht := hS (mem_univ t)
  simp only [mem_iUnion] at ht
  obtain ⟨i, hi, hti⟩ := ht
  refine ⟨e.symm ⟨i, hi⟩, ?_⟩
  change (fun s => η (↑(e (e.symm ⟨i, hi⟩))) s) =ᶠ[𝓝 t] fun _ => 1
  rw [e.apply_symm_apply]
  exact mem_interior_iff_mem_nhds.mp hti

private noncomputable abbrev decoderModel (ι : Type) [Fintype ι] (d : ℕ) :=
  (𝓘(ℝ, ι → Coord d)).prod (𝓡 1)

private theorem decoderStep {ι : Type} [Fintype ι] (γ : Loop d X)
    (E : X → (ι → Coord d)) (hE : Continuous E) (i : ι) (x : X)
    (b : SmoothBumpFunction (𝓡 d) x)
    (η : Circle → ℝ) (hη : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ η)
    (hb : ∀ t, t ∈ tsupport η → (b : X → ℝ) =ᶠ[𝓝 (γ t)] fun _ => 1)
    (hcoord : ∀ y, E y i = b y • extChartAt (𝓡 d) x y)
    (D : (ι → Coord d) × Circle → X)
    (hD : ∀ t, D (E (γ t), t) = γ t)
    (hDs : ∀ t, ∃ U : Set ((ι → Coord d) × Circle), IsOpen U ∧ (E (γ t), t) ∈ U ∧
      ContMDiffOn (decoderModel ι d) (𝓡 d) ∞ D U) :
    ∃ D' : (ι → Coord d) × Circle → X,
      (∀ t, D' (E (γ t), t) = γ t) ∧
      (∀ t, ∃ U : Set ((ι → Coord d) × Circle), IsOpen U ∧ (E (γ t), t) ∈ U ∧
        ContMDiffOn (decoderModel ι d) (𝓡 d) ∞ D' U) ∧
      (∀ t, ((η =ᶠ[𝓝 t] fun _ => 1) ∨
          ((fun z : X × Circle => D (E z.1, z.2)) =ᶠ[𝓝 (γ t, t)] Prod.fst)) →
        (fun z : X × Circle => D' (E z.1, z.2)) =ᶠ[𝓝 (γ t, t)] Prod.fst) := by
  classical
  let φ := extChartAt (𝓡 d) x
  have hφ : φ.source = (chartAt (Coord d) x).source := extChartAt_source (𝓡 d) x
  let H := fun z : (ι → Coord d) × Circle =>
    (1 - η z.2) • φ (D z) + η z.2 • z.1 i
  let D' := fun z : (ι → Coord d) × Circle =>
    if η z.2 = 0 then D z else φ.symm (H z)
  have hSource : ∀ t ∈ tsupport η, γ t ∈ φ.source := by
    intro t ht
    rw [hφ]
    apply b.support_subset_source
    change b (γ t) ≠ 0
    rw [(hb t ht).eq_of_nhds]
    exact one_ne_zero
  have hCoordAt : ∀ t ∈ tsupport η, E (γ t) i = φ (γ t) := by
    intro t ht
    rw [hcoord, (hb t ht).eq_of_nhds, one_smul]
  have hblend (r : ℝ) (a : Coord d) : (1 - r) • a + r • a = a := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hH : ∀ t ∈ tsupport η, H (E (γ t), t) = φ (γ t) := by
    intro t ht
    simpa only [H, hD t, hCoordAt t ht] using hblend (η t) (φ (γ t))
  refine ⟨D', ?_, ?_, ?_⟩
  · intro t
    by_cases ht : η t = 0
    · simpa only [D', ht, if_pos] using hD t
    · have ht' : t ∈ tsupport η := subset_tsupport _ ht
      simp only [D', ht, if_false, hH t ht']
      exact φ.left_inv (hSource t ht')
  · intro t
    obtain ⟨U, hU, htU, hs⟩ := hDs t
    by_cases ht : t ∈ tsupport η
    · let U₁ := U ∩ D ⁻¹' φ.source
      have hU₁ : IsOpen U₁ :=
        hs.continuousOn.isOpen_inter_preimage hU (hφ ▸ (chartAt (Coord d) x).open_source)
      have ht₁ : (E (γ t), t) ∈ U₁ := ⟨htU, by simpa only [mem_preimage, hD] using hSource t ht⟩
      have hsD : ContMDiffOn (decoderModel ι d) (𝓡 d) ∞ D U₁ := hs.mono inter_subset_left
      have hsφ : ContMDiffOn (decoderModel ι d) (𝓡 d) ∞ (φ ∘ D) U₁ :=
        (contMDiffOn_extChartAt (I := 𝓡 d) (x := x)).comp hsD fun _ hz => hφ ▸ hz.2
      have hη' : ContMDiff (decoderModel ι d) 𝓘(ℝ) ∞
          (fun z : (ι → Coord d) × Circle => η z.2) :=
        hη.comp (contMDiff_snd (M := ι → Coord d))
      have hproj : ContMDiff (decoderModel ι d) (𝓡 d) ∞
          (fun z : (ι → Coord d) × Circle => z.1 i) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Coord d) i).contDiff.contMDiff.comp
          contMDiff_fst
      have hsH : ContMDiffOn (decoderModel ι d) (𝓡 d) ∞ H U₁ :=
        ((contMDiff_const.sub hη').contMDiffOn.smul hsφ).add
          (hη'.contMDiffOn.smul hproj.contMDiffOn)
      let U₂ := U₁ ∩ H ⁻¹' φ.target
      have hU₂ : IsOpen U₂ :=
        hsH.continuousOn.isOpen_inter_preimage hU₁ (isOpen_extChartAt_target (I := 𝓡 d) x)
      have ht₂ : H (E (γ t), t) ∈ φ.target := by
        rw [hH t ht]
        exact φ.map_source (hSource t ht)
      refine ⟨U₂, hU₂, ⟨ht₁, ht₂⟩, ?_⟩
      refine ((contMDiffOn_extChartAt_symm (I := 𝓡 d) x).comp
        (hsH.mono inter_subset_left) (fun _ hz => hz.2)).congr ?_
      intro z hz
      by_cases hzη : η z.2 = 0
      · simp only [D', hzη, if_pos, Function.comp_apply, H, sub_zero, one_smul, zero_smul, add_zero]
        exact (φ.left_inv hz.1.2).symm
      · simp only [D', hzη, if_false, Function.comp_apply]
        rfl
    · let U₁ := U ∩ Prod.snd ⁻¹' (tsupport η)ᶜ
      refine ⟨U₁, hU.inter ((isClosed_tsupport η).isOpen_compl.preimage continuous_snd),
        ⟨htU, ht⟩, (hs.mono inter_subset_left).congr ?_⟩
      intro z hz
      have hzero : η z.2 = 0 := by
        by_contra hn
        exact hz.2 (subset_tsupport _ hn)
      simp only [D', hzero, if_pos]
  · intro t hinv
    by_cases ht : t ∈ tsupport η
    · have hchart : ∀ᶠ z : X × Circle in 𝓝 (γ t, t), z.1 ∈ φ.source :=
        continuous_fst.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds' (hSource t ht))
      have hb' : ∀ᶠ z : X × Circle in 𝓝 (γ t, t), b z.1 = 1 :=
        (hb t ht).comp_tendsto continuous_fst.continuousAt
      rcases hinv with hηone | hprev
      · have hηone' : ∀ᶠ z : X × Circle in 𝓝 (γ t, t), η z.2 = 1 :=
          hηone.comp_tendsto continuous_snd.continuousAt
        filter_upwards [hchart, hb', hηone'] with z hz hzb hzo
        simp only [D', H, hzo, one_ne_zero, if_false, sub_self, zero_smul, one_smul, zero_add,
          hcoord, hzb]
        exact φ.left_inv hz
      · filter_upwards [hchart, hb', hprev] with z hz hzb hzp
        by_cases hzo : η z.2 = 0
        · simpa only [D', hzo, if_pos] using hzp
        · simp only [D', H, hzo, if_false, hzp, hcoord, hzb, one_smul]
          change φ.symm ((1 - η z.2) • φ z.1 + η z.2 • φ z.1) = z.1
          rw [hblend]
          exact φ.left_inv hz
    · have hzero : η =ᶠ[𝓝 t] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp ht
      have hzero' : ∀ᶠ z : X × Circle in 𝓝 (γ t, t), η z.2 = 0 :=
        hzero.comp_tendsto continuous_snd.continuousAt
      rcases hinv with hηone | hprev
      · exact (one_ne_zero (hηone.eq_of_nhds.symm.trans hzero.eq_of_nhds)).elim
      · filter_upwards [hzero', hprev] with z hzo hzp
        simpa only [D', hzo, if_pos] using hzp

private theorem loopRetraction (γ : Loop d X) :
    ∃ (m : ℕ) (E : X → Fin m → Coord d) (D : (Fin m → Coord d) × Circle → X)
      (U : Set ((Fin m → Coord d) × Circle)) (W : Set (X × Circle)),
      IsOpen U ∧ IsOpen W ∧ ContMDiff (𝓡 d) 𝓘(ℝ, Fin m → Coord d) ∞ E ∧
      ContMDiffOn (decoderModel (Fin m) d) (𝓡 d) ∞ D U ∧
      (∀ t, (γ t, t) ∈ W) ∧
      (∀ z ∈ W, (E z.1, z.2) ∈ U ∧ D (E z.1, z.2) = z.1) := by
  classical
  obtain ⟨m, x, b, η, hη, hb, hcover⟩ := chartCover γ
  let E := fun y i => b i y • extChartAt (𝓡 d) (x i) y
  have hE : ContMDiff (𝓡 d) 𝓘(ℝ, Fin m → Coord d) ∞ E :=
    contMDiff_pi_space.mpr fun i => (b i).contMDiff_smul contMDiffOn_extChartAt
  have hList (l : List (Fin m)) : ∃ D : (Fin m → Coord d) × Circle → X,
      (∀ t, D (E (γ t), t) = γ t) ∧
      (∀ t, ∃ U : Set ((Fin m → Coord d) × Circle), IsOpen U ∧ (E (γ t), t) ∈ U ∧
        ContMDiffOn (decoderModel (Fin m) d) (𝓡 d) ∞ D U) ∧
      (∀ t, (∃ i ∈ l, η i =ᶠ[𝓝 t] fun _ => 1) →
        (fun z : X × Circle => D (E z.1, z.2)) =ᶠ[𝓝 (γ t, t)] Prod.fst) := by
    induction l with
    | nil =>
      exact ⟨γ ∘ Prod.snd, fun _ => rfl,
        fun _ => ⟨univ, isOpen_univ, mem_univ _, (γ.contMDiff.comp contMDiff_snd).contMDiffOn⟩,
        fun _ ⟨_, hi, _⟩ => (List.not_mem_nil hi).elim⟩
    | cons i l ih =>
      obtain ⟨D, hD, hDs, hDi⟩ := ih
      obtain ⟨D', hD', hDs', hDi'⟩ := decoderStep γ E hE.continuous i (x i) (b i)
        (η i) (hη i) (hb i) (fun _ => rfl) D hD hDs
      refine ⟨D', hD', hDs', ?_⟩
      intro t ⟨j, hj, hjt⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hDi' t (.inl hjt)
      · exact hDi' t (.inr (hDi t ⟨j, hj, hjt⟩))
  obtain ⟨D, _, hDs, hDi⟩ := hList ((Finset.univ : Finset (Fin m)).toList)
  choose V hV hTV hDV using hDs
  let U := ⋃ t, V t
  let EqSet := {z : X × Circle | D (E z.1, z.2) = z.1}
  let A : X × Circle → (Fin m → Coord d) × Circle := fun z => (E z.1, z.2)
  let W := interior EqSet ∩ A ⁻¹' U
  have hU : IsOpen U := isOpen_iUnion hV
  have hA : Continuous A := (hE.continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨m, E, D, U, W, hU, isOpen_interior.inter (hU.preimage hA), hE, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht⟩ := mem_iUnion.mp hz
    exact ((hDV t z ht).contMDiffAt (hV t |>.mem_nhds ht)).contMDiffWithinAt
  · intro t
    obtain ⟨i, hi⟩ := hcover t
    exact ⟨mem_interior_iff_mem_nhds.mpr
      (hDi t ⟨i, by simp, hi⟩), mem_iUnion.mpr ⟨t, hTV t⟩⟩
  · intro z hz
    exact ⟨hz.2, show z ∈ EqSet from interior_subset hz.1⟩

end

open MeasureTheory

universe u

private theorem contDiff_compactIntegral {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [LocallyCompactSpace A] (n : ℕ) {K : Set ℝ} (hK : IsCompact K)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : A × ℝ → E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => ∫ t in K, f (x, t)) := by
  induction n generalizing E with
  | zero =>
    exact contDiff_zero.mpr (continuous_parametric_integral_of_continuous
      (μ := volume) (f := fun x t => f (x, t)) hf.continuous hK)
  | succ n ih =>
    let I := ContinuousLinearMap.inl ℝ A ℝ
    let F (z : A × ℝ) : A →L[ℝ] E := (fderiv ℝ f z).comp I
    have hF : ContDiff ℝ n F := by
      exact ((ContinuousLinearMap.compL ℝ A (A × ℝ) E).flip I).contDiff.comp
        (hf.fderiv_right (by exact_mod_cast le_rfl))
    have hfd : ∀ x : A, HasFDerivAt (fun z => ∫ t in K, f (z, t))
        (∫ t in K, F (x, t)) x := by
      intro x
      obtain ⟨C, hC, hx⟩ := exists_compact_mem_nhds x
      obtain ⟨M, hM⟩ := (hC.prod hK).exists_bound_of_continuousOn hF.continuous.continuousOn
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => M) hx
      · exact Filter.Eventually.of_forall fun y =>
          (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
      · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (μ := volume) hK.isClosed.measurableSet] with t ht y hy
        exact hM (y, t) ⟨hy, ht⟩
      · exact integrableOn_const hK.measure_ne_top
      · apply Eventually.of_forall
        intro t y _
        have hd : HasFDerivAt (fun z : A => (z, t)) I y :=
          I.hasFDerivAt.add_const (0, t) |>.congr_of_eventuallyEq
            (Eventually.of_forall fun z => by simp [I])
        exact ((hf.differentiable (by exact_mod_cast Nat.succ_ne_zero n)).differentiableAt
          (x := (y, t))).hasFDerivAt.comp y hd
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hfd x).differentiableAt, by simp, ?_⟩
    convert ih F hF using 1
    exact funext fun x => (hfd x).fderiv

private theorem smoothCompactIntegral {A H M E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ A H} [I.Boundaryless] [IsManifold I ∞ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set ℝ} (hK : IsCompact K)
    (f : M × ℝ → E) (hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ f) :
    ContMDiff I 𝓘(ℝ, E) ∞ (fun x => ∫ t in K, f (x, t)) := by
  intro x
  let φ := extChartAt I x
  have hx : φ x ∈ φ.target := φ.map_source (mem_extChartAt_source x)
  have htarget : IsOpen φ.target := isOpen_extChartAt_target x
  obtain ⟨b, _, hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, A)) (φ x)).mem_iff.mp
      (htarget.mem_nhds hx)
  let G (z : A × ℝ) := b z.1 • f (φ.symm z.1, z.2)
  let S : Set (A × ℝ) := Prod.fst ⁻¹' φ.target
  have hS : IsOpen S := htarget.preimage continuous_fst
  have hGs : ContMDiffOn (𝓘(ℝ, A).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ G S := by
    have hφ : ContMDiffOn (𝓘(ℝ, A).prod 𝓘(ℝ)) I ∞ (fun z : A × ℝ => φ.symm z.1) S :=
      (contMDiffOn_extChartAt_symm x).comp contMDiff_fst.contMDiffOn (fun _ hz => hz)
    exact (b.contMDiff.comp contMDiff_fst).contMDiffOn.smul
      (hf.comp_contMDiffOn (hφ.prodMk contMDiff_snd.contMDiffOn))
  have hGM : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ G := by
    apply contMDiff_of_tsupport
    intro z hz
    have hbz : z.1 ∈ tsupport b := by
      by_contra hn
      have hzero : (b : A → ℝ) =ᶠ[𝓝 z.1] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hn
      have hzeroG : G =ᶠ[𝓝 z] 0 := by
        filter_upwards [hzero.comp_tendsto continuous_fst.continuousAt] with u hu
        change b u.1 = 0 at hu
        simp [G, hu]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hzeroG) hz
    exact (hGs z (hb hbz)).contMDiffAt (hS.mem_nhds (hb hbz))
  have hGC : ContDiff ℝ ∞ G := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hGM
    exact hGM.contDiff
  let g (u : A) := ∫ t in K, G (u, t)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_infty.mpr fun n => contDiff_compactIntegral n hK G
      (hGC.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
  have hChart : ContMDiffAt I 𝓘(ℝ, A) ∞ φ x :=
    contMDiffAt_extChartAt (I := I)
  have he : (fun u => ∫ t in K, f (u, t)) =ᶠ[𝓝 x] g ∘ φ := by
    filter_upwards [(b.eventuallyEq_one).comp_tendsto hChart.continuousAt,
      extChartAt_source_mem_nhds (I := I) x] with y hy hys
    change b (φ y) = 1 at hy
    simp [g, G, hy, φ.left_inv hys]
  exact (hg.contMDiff.contMDiffAt.comp x hChart).congr_of_eventuallyEq he

private noncomputable def horizontal {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Coord k × Circle → E) (z : Coord k × Circle) : Coord k →L[ℝ] E :=
  fderiv ℝ (fun u => F (u, z.2)) z.1

private theorem smoothHorizontal {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Coord k × Circle → E)
    (hF : ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F) :
    ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, Coord k →L[ℝ] E) ∞ (horizontal F) := by
  let A (z : (Coord k × Circle) × Coord k) := F (z.2, z.1.2)
  have hA : ContMDiff (((𝓡 k).prod (𝓡 1)).prod (𝓡 k)) 𝓘(ℝ, E) ∞ A :=
    hF.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))
  intro z
  have h := hA.contMDiffAt.mfderiv (fun z : Coord k × Circle => fun u : Coord k => F (u, z.2))
    Prod.fst (x₀ := z) contMDiffAt_fst (m := ∞) (by simp)
  have he := inTangentCoordinates_model_space (I := 𝓡 k) (I' := 𝓘(ℝ, E))
    (Prod.fst : Coord k × Circle → Coord k) F
    (fun z => mfderiv (𝓡 k) 𝓘(ℝ, E) (fun u : Coord k => F (u, z.2)) z.1) z
  rw [he] at h
  simp only [mfderiv_eq_fderiv] at h
  unfold horizontal
  exact h

private theorem firstDivision {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Coord k × Circle → E)
    (hF : ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F) :
    ∃ H : Fin k → Coord k × Circle → E,
      (∀ i, ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, E) ∞ (H i)) ∧
      (∀ u t, F (u, t) - F (0, t) = ∑ i, u i • H i (u, t)) ∧
      (∀ i t, H i (0, t) = horizontal F (0, t) (EuclideanSpace.basisFun (Fin k) ℝ i)) := by
  classical
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  -- Integrating the horizontal derivative along the radial segment gives smooth coefficients.
  let H (i : Fin k) (z : Coord k × Circle) :=
    ∫ s in (0 : ℝ)..1, horizontal F (s • z.1, z.2) (b i)
  have hD := smoothHorizontal F hF
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i
    have harg : ContMDiff (((𝓡 k).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 k).prod (𝓡 1)) ∞
        (fun z : (Coord k × Circle) × ℝ => (z.2 • z.1.1, z.1.2)) :=
      (contMDiff_snd.smul (contMDiff_fst.comp contMDiff_fst)).prodMk
        (contMDiff_snd.comp contMDiff_fst)
    have hderiv := (hD.comp harg).clm_apply (contMDiff_const (c := b i))
    simp only [H, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact smoothCompactIntegral isCompact_Icc _ hderiv
  · intro u t
    let g (s : ℝ) := F (s • u, t)
    let D (s : ℝ) := horizontal F (s • u, t) u
    have hs : ContDiff ℝ ∞ (fun y : Coord k => F (y, t)) :=
      (hF.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    have hderiv (s : ℝ) : HasDerivAt g (D s) s := by
      have hl : HasDerivAt (fun v : ℝ => v • u) u s := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const u
      have hd := (hs.differentiable (by simp)).differentiableAt.hasFDerivAt
        (x := s • u)
      exact hd.comp_hasDerivAt s hl
    have hcontinuous (i : Fin k) : Continuous (fun s : ℝ =>
        u i • horizontal F (s • u, t) (b i)) := by
      have harg : Continuous (fun s : ℝ => (s • u, t)) := by fun_prop
      exact continuous_const.smul ((hD.clm_apply contMDiff_const).continuous.comp harg)
    have heq (s : ℝ) : D s = ∑ i, u i • horizontal F (s • u, t) (b i) := by
      have hb : ∑ i, u i • b i = u := by
        simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr u
      rw [show D s = horizontal F (s • u, t) u from rfl]
      nth_rw 2 [← hb]
      simp only [map_sum, map_smul]
    have hint : IntervalIntegrable D volume 0 1 := by
      have harg : Continuous (fun s : ℝ => (s • u, t)) := by fun_prop
      exact ((hD.clm_apply contMDiff_const).continuous.comp harg).intervalIntegrable _ _
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) hint
    change (∫ s in (0 : ℝ)..1, D s) = g 1 - g 0 at hFTC
    simp only [g, one_smul, zero_smul] at hFTC
    rw [← hFTC]
    simp_rw [heq, intervalIntegral.integral_finsetSum
      (fun i _ => (hcontinuous i).intervalIntegrable _ _), intervalIntegral.integral_smul, H]
  · intro i t
    simp [H, b]

private theorem quadraticDivision {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Coord k × Circle → E)
    (hF : ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, E) ∞ F)
    (hzero : ∀ t, F (0, t) = 0) (hjet : ∀ t, horizontal F (0, t) = 0) :
    ∃ H : (Fin k × Fin k) → Coord k × Circle → E,
      (∀ ij, ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, E) ∞ (H ij)) ∧
      ∀ u t, F (u, t) = ∑ ij : Fin k × Fin k, (u ij.1 * u ij.2) • H ij (u, t) := by
  obtain ⟨G, hG, hsum, hbase⟩ := firstDivision F hF
  choose J hJ hJsum hJbase using fun i => firstDivision (G i) (hG i)
  refine ⟨fun ij => J ij.1 ij.2, fun ij => hJ _ _, ?_⟩
  intro u t
  have hGzero (i : Fin k) : G i (0, t) = 0 := by simp [hbase, hjet]
  rw [Finset.univ_product_univ.symm, Finset.sum_product]
  simp_rw [mul_smul, ← Finset.smul_sum, ← hJsum, hGzero, sub_zero]
  simpa only [hzero, sub_zero] using hsum u t


section

open Module

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]

private noncomputable def standardBasis (k : ℕ) : Basis (Fin k) ℝ (Coord k) :=
  (EuclideanSpace.basisFun (Fin k) ℝ).toBasis

private theorem affineProbe {k n : ℕ} (p : Plot d X n) (x : p.domain)
    (a : Fin k → Coord n) :
    ∃ f : Coord k → p.domain, ContMDiff (𝓡 k) (𝓡 n) ∞ f ∧
      f 0 = x ∧ ∀ i, mfderiv (𝓡 k) (𝓡 n) f 0 (standardBasis k i) = a i := by
  classical
  let L := ((standardBasis k).constr ℝ a).toContinuousLinearMap
  let g : Coord k → Coord n := fun u => (x : Coord n) + L u
  have hg : ContDiff ℝ ∞ g := contDiff_const.add L.contDiff
  have h0 : g 0 ∈ p.domain := by simpa [g] using x.property
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hg.continuous.continuousAt.preimage_mem_nhds (p.domain.isOpen.mem_nhds h0))
  obtain ⟨b, _, hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 k) (0 : Coord k)).mem_iff.mp
      (Metric.ball_mem_nhds _ hε)
  let G (u : Coord k) := g (b u • u)
  have hG : ContMDiff (𝓡 k) (𝓡 n) ∞ G :=
    hg.contMDiff.comp (b.contMDiff.smul contMDiff_id)
  have hGU (u : Coord k) : G u ∈ p.domain := by
    by_cases hu : b u = 0
    · simpa [G, hu] using h0
    apply hball
    have hbu : u ∈ Metric.ball 0 ε := hb (subset_tsupport _ hu)
    rw [Metric.mem_ball, dist_zero_right] at hbu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hbu
  let f (u : Coord k) : p.domain := ⟨G u, hGU u⟩
  have hf := smoothOpenLift f hG
  refine ⟨f, hf, Subtype.ext (by simp [f, G, g]), ?_⟩
  intro i
  have he : G =ᶠ[𝓝 (0 : Coord k)] g := by
    filter_upwards [b.eventuallyEq_one] with u hu
    change b u = 1 at hu
    simp [G, hu]
  have hgD : HasMFDerivAt (𝓡 k) (𝓡 n) g 0 L :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (L.hasFDerivAt.const_add (x : Coord n))
  have hchain := mfderiv_comp_apply (0 : Coord k)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) (standardBasis k i)
  change mfderiv (𝓡 k) (𝓡 n) G 0 (standardBasis k i) =
    mfderiv (𝓡 n) (𝓡 n) (Subtype.val : p.domain → Coord n) (f 0)
      (mfderiv (𝓡 k) (𝓡 n) f 0 (standardBasis k i)) at hchain
  rw [he.mfderiv_eq, hgD.mfderiv, openValDerivative] at hchain
  have hL : (L (standardBasis k i) : Coord n) = a i :=
    Basis.constr_basis (standardBasis k) ℝ a i
  exact hchain.symm.trans hL

end

section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]
  [IsManifold (𝓡 d) ∞ X] [T2Space X] [SecondCountableTopology X]

private def pullbackPlot {n k : ℕ} (p : Plot d X n) (U : Opens (Coord k))
    (f : U → p.domain) (hf : ContMDiff (𝓡 k) (𝓡 n) ∞ f) : Plot d X k :=
  ⟨U, p.loop ∘ f, p.smooth.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd)⟩

private theorem openLiftDerivative {m n : ℕ} {U : Opens (Coord m)} {V : Opens (Coord n)}
    (f : U → V) (u : U) (F : Coord m → Coord n)
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hF : ContMDiff (𝓡 m) (𝓡 n) ∞ F)
    (he : ∀ u : U, (f u : Coord n) = F u) :
    mfderiv (𝓡 m) (𝓡 n) f u = mfderiv (𝓡 m) (𝓡 n) F (u : Coord m) := by
  ext v
  have hd₁ := mfderiv_comp_apply u
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) v
  have hd₂ := mfderiv_comp_apply u (hF.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
  change mfderiv (𝓡 m) (𝓡 n) ((Subtype.val : V → Coord n) ∘ f) u v = _ at hd₁
  change mfderiv (𝓡 m) (𝓡 n) (F ∘ (Subtype.val : U → Coord m)) u v = _ at hd₂
  have he' : (Subtype.val : V → Coord n) ∘ f = F ∘ (Subtype.val : U → Coord m) :=
    funext he
  rw [he', openValDerivative] at hd₁
  rw [openValDerivative] at hd₂
  exact hd₁.symm.trans hd₂

private theorem firstJetEq {k m n : ℕ} (form : PlotForm d X k)
    (p : Plot d X m) (q : Plot d X n) (x : p.domain) (y : q.domain)
    (a : Fin k → Coord m) (b : Fin k → Coord n)
    (hbase : p.loop x = q.loop y)
    (hvel : ∀ i t, partialVelocity p x t (a i) = partialVelocity q y t (b i)) :
    form.along p x a = form.along q y b := by
  classical
  obtain ⟨f, hf, hf0, hdf⟩ := affineProbe p x a
  obtain ⟨g, hg, hg0, hdg⟩ := affineProbe q y b
  obtain ⟨l, E, D, V, W, hV, hW, hE, hD, hWbase, hInv⟩ := loopRetraction (p.loop x)
  let P (z : Coord k × Circle) := p.loop (f z.1) z.2
  let Q (z : Coord k × Circle) := q.loop (g z.1) z.2
  have hP : ContMDiff ((𝓡 k).prod (𝓡 1)) (𝓡 d) ∞ P :=
    p.smooth.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd)
  have hQ : ContMDiff ((𝓡 k).prod (𝓡 1)) (𝓡 d) ∞ Q :=
    q.smooth.comp ((hg.comp contMDiff_fst).prodMk contMDiff_snd)
  have hPQ0 (t : Circle) : P (0, t) = Q (0, t) := by
    simpa only [P, Q, hf0, hg0] using congrArg (fun γ : Loop d X => γ t) hbase
  let F (z : Coord k × Circle) := E (Q z) - E (P z)
  have hF : ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, Fin l → Coord d) ∞ F :=
    (hE.comp hQ).sub (hE.comp hP)
  have hF0 (t : Circle) : F (0, t) = 0 := by simp only [F, hPQ0, sub_self]
  have hFP (t : Circle) : horizontal F (0, t) = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (standardBasis k).ext
    intro i
    have hpSlice : ContMDiff (𝓡 m) (𝓡 d) ∞ (fun u : p.domain => p.loop u t) :=
      p.smooth.comp (contMDiff_id.prodMk contMDiff_const)
    have hqSlice : ContMDiff (𝓡 n) (𝓡 d) ∞ (fun u : q.domain => q.loop u t) :=
      q.smooth.comp (contMDiff_id.prodMk contMDiff_const)
    have hdp := mfderiv_comp_apply (0 : Coord k) (hpSlice.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) (standardBasis k i)
    have hdq := mfderiv_comp_apply (0 : Coord k) (hqSlice.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) (standardBasis k i)
    rw [hdf, hf0] at hdp
    rw [hdg, hg0] at hdq
    have hEP := mfderiv_comp_apply (0 : Coord k) (hE.mdifferentiableAt (by simp))
      ((hpSlice.comp hf).mdifferentiableAt (by simp)) (standardBasis k i)
    have hEQ := mfderiv_comp_apply (0 : Coord k) (hE.mdifferentiableAt (by simp))
      ((hqSlice.comp hg).mdifferentiableAt (by simp)) (standardBasis k i)
    rw [hdp] at hEP
    rw [hdq] at hEQ
    have he : fderiv ℝ (fun u : Coord k => E (Q (u, t))) 0 (standardBasis k i) =
        fderiv ℝ (fun u : Coord k => E (P (u, t))) 0 (standardBasis k i) := by
      rw [mfderiv_eq_fderiv] at hEP hEQ
      refine hEQ.trans ?_
      refine Eq.trans ?_ hEP.symm
      change (mfderiv (𝓡 d) 𝓘(ℝ, Fin l → Coord d) E (Q (0, t)))
        (partialVelocity q y t (b i)) =
        (mfderiv (𝓡 d) 𝓘(ℝ, Fin l → Coord d) E (P (0, t)))
        (partialVelocity p x t (a i))
      rw [hPQ0, hvel]
    have hcp : Differentiable ℝ (fun u : Coord k => E (P (u, t))) :=
      (hE.comp (hpSlice.comp hf)).contDiff.differentiable (by simp)
    have hcq : Differentiable ℝ (fun u : Coord k => E (Q (u, t))) :=
      (hE.comp (hqSlice.comp hg)).contDiff.differentiable (by simp)
    change fderiv ℝ (fun u : Coord k => E (Q (u, t)) - E (P (u, t))) 0
      (standardBasis k i) = 0
    calc
      _ = fderiv ℝ (fun u : Coord k => E (Q (u, t))) 0 (standardBasis k i) -
          fderiv ℝ (fun u : Coord k => E (P (u, t))) 0 (standardBasis k i) :=
        congrArg (fun A : Coord k →L[ℝ] (Fin l → Coord d) => A (standardBasis k i))
          (fderiv_sub (hcq 0) (hcp 0))
      _ = 0 := sub_eq_zero.mpr he
  obtain ⟨H, hH, hsum⟩ := quadraticDivision F hF hF0 hFP
  -- Independent parameters for the quadratic terms give a common plot.
  let L : Coord (k + k * k) ≃L[ℝ] Coord k × ((Fin k × Fin k) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      simp [Module.finrank_pi])
  let B (z : Coord (k + k * k) × Circle) :=
    (E (P ((L z.1).1, z.2)) + ∑ ij, (L z.1).2 ij • H ij ((L z.1).1, z.2), z.2)
  let j₀ (u : Coord k) := L.symm (u, 0)
  let j₁ (u : Coord k) := L.symm (u, fun ij => u ij.1 * u ij.2)
  have hB₀ (u : Coord k) (t : Circle) : B (j₀ u, t) = (E (P (u, t)), t) := by
    simp [B, j₀]
  have hB₁ (u : Coord k) (t : Circle) : B (j₁ u, t) = (E (Q (u, t)), t) := by
    simp only [B, j₁, L.apply_symm_apply, ← hsum, F]
    congr 1
    abel
  have hL : ContMDiff (𝓡 (k + k * k)) 𝓘(ℝ, Coord k × ((Fin k × Fin k) → ℝ)) ∞ L :=
    L.toContinuousLinearMap.contDiff.contMDiff
  have hparam : ContMDiff ((𝓡 (k + k * k)).prod (𝓡 1)) ((𝓡 k).prod (𝓡 1)) ∞
      (fun z : Coord (k + k * k) × Circle => ((L z.1).1, z.2)) :=
    (((ContinuousLinearMap.fst ℝ (Coord k) ((Fin k × Fin k) → ℝ)).contDiff.contMDiff.comp hL).comp
      contMDiff_fst).prodMk contMDiff_snd
  have hcoeff (ij : Fin k × Fin k) :
      ContMDiff ((𝓡 (k + k * k)).prod (𝓡 1)) 𝓘(ℝ) ∞
        (fun z : Coord (k + k * k) × Circle => (L z.1).2 ij) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k × Fin k => ℝ) ij).contDiff.contMDiff.comp
      ((ContinuousLinearMap.snd ℝ (Coord k) ((Fin k × Fin k) → ℝ)).contDiff.contMDiff.comp hL)).comp
        contMDiff_fst
  have hB : ContMDiff ((𝓡 (k + k * k)).prod (𝓡 1)) (decoderModel (Fin l) d) ∞ B :=
    (((hE.comp hP).comp hparam).add (contMDiff_finsetSum fun ij _ =>
      (hcoeff ij).smul ((hH ij).comp hparam))).prodMk contMDiff_snd
  let S := B ⁻¹' V
  have hS : IsOpen S := hV.preimage hB.continuous
  let R := plotOn S hS (D ∘ B) (hD.comp hB.contMDiffOn (fun _ hz => hz))
  let C := ((fun z : Coord k × Circle => (P z, z.2)) ⁻¹' W) ∩
    ((fun z : Coord k × Circle => (Q z, z.2)) ⁻¹' W)
  have hC : IsOpen C := (hW.preimage (hP.continuous.prodMk continuous_snd)).inter
    (hW.preimage (hQ.continuous.prodMk continuous_snd))
  let U := compactFiberDomain C hC
  have hu0 : (0 : Coord k) ∈ U := mem_compactFiberDomain.mpr fun t => by
    change (P (0, t), t) ∈ W ∧ (Q (0, t), t) ∈ W
    rw [← hPQ0]
    simpa only [P, hf0] using And.intro (hWbase t) (hWbase t)
  let u₀ : U := ⟨0, hu0⟩
  have hU₀ (u : U) (t : Circle) : (P (u, t), t) ∈ W :=
    (mem_compactFiberDomain.mp u.property t).1
  have hU₁ (u : U) (t : Circle) : (Q (u, t), t) ∈ W :=
    (mem_compactFiberDomain.mp u.property t).2
  let e₀ (u : U) : R.domain :=
    ⟨j₀ u, (mem_compactFiberDomain (S := S) (hS := hS)).mpr fun t => by
      change B (j₀ u, t) ∈ V
      rw [hB₀]
      exact (hInv _ (hU₀ u t)).1⟩
  let e₁ (u : U) : R.domain :=
    ⟨j₁ u, (mem_compactFiberDomain (S := S) (hS := hS)).mpr fun t => by
      change B (j₁ u, t) ∈ V
      rw [hB₁]
      exact (hInv _ (hU₁ u t)).1⟩
  let square (u : Coord k) (ij : Fin k × Fin k) := u ij.1 * u ij.2
  let coord (i : Fin k) : Coord k →L[ℝ] ℝ := EuclideanSpace.proj i
  have hsquare : ContDiff ℝ ∞ square :=
    contDiff_pi.mpr fun ij => (coord ij.1).contDiff.mul (coord ij.2).contDiff
  have hquad : HasFDerivAt (𝕜 := ℝ) square 0 0 := by
    apply hasFDerivAt_pi''
    intro ij
    change HasFDerivAt (𝕜 := ℝ) ((coord ij.1 : Coord k → ℝ) * (coord ij.2 : Coord k → ℝ)) _ 0
    simpa [coord] using ((coord ij.1).hasFDerivAt (x := (0 : Coord k))).mul
      ((coord ij.2).hasFDerivAt (x := (0 : Coord k)))
  have hj₀ : ContMDiff (𝓡 k) (𝓡 (k + k * k)) ∞ j₀ :=
    (L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hj₁ : ContMDiff (𝓡 k) (𝓡 (k + k * k)) ∞ j₁ :=
    (L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.prodMk hsquare)).contMDiff
  have he₀ := smoothOpenLift e₀ (hj₀.comp contMDiff_subtype_val)
  have he₁ := smoothOpenLift e₁ (hj₁.comp contMDiff_subtype_val)
  have hder : mfderiv (𝓡 k) (𝓡 (k + k * k)) e₀ u₀ =
      mfderiv (𝓡 k) (𝓡 (k + k * k)) e₁ u₀ := by
    rw [openLiftDerivative e₀ u₀ j₀ he₀ hj₀ (fun _ => rfl),
      openLiftDerivative e₁ u₀ j₁ he₁ hj₁ (fun _ => rfl)]
    change mfderiv (𝓡 k) (𝓡 (k + k * k)) j₀ 0 = mfderiv (𝓡 k) (𝓡 (k + k * k)) j₁ 0
    have hconst := hasFDerivAt_const (𝕜 := ℝ) (0 : (Fin k × Fin k) → ℝ) (0 : Coord k)
    have hj₀D := L.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Coord k)
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Coord k)).prodMk hconst)
    have hj₁D := L.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Coord k)
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Coord k)).prodMk hquad)
    exact (hasMFDerivAt_iff_hasFDerivAt.mpr hj₀D).mfderiv.trans
      (hasMFDerivAt_iff_hasFDerivAt.mpr hj₁D).mfderiv.symm
  have heq : e₀ u₀ = e₁ u₀ := by
    apply Subtype.ext
    change L.symm (0, 0) = L.symm (0, _)
    apply congrArg L.symm
    apply Prod.ext
    · rfl
    · funext ij
      simp [u₀, PiLp.zero_apply]
  let fU : U → p.domain := fun u => f u
  let gU : U → q.domain := fun u => g u
  have hfU := hf.comp (contMDiff_subtype_val (U := U))
  have hgU := hg.comp (contMDiff_subtype_val (U := U))
  let pU := pullbackPlot p U fU hfU
  let qU := pullbackPlot q U gU hgU
  have hpU (u : U) : R.loop (e₀ u) = pU.loop u := by
    ext t
    change D (B (j₀ u, t)) = P (u, t)
    rw [hB₀]
    exact (hInv _ (hU₀ u t)).2
  have hqU (u : U) : R.loop (e₁ u) = qU.loop u := by
    ext t
    change D (B (j₁ u, t)) = Q (u, t)
    rw [hB₁]
    exact (hInv _ (hU₁ u t)).2
  have hpf := form.natural pU p fU hfU (fun _ => rfl) u₀ (standardBasis k)
  have hqg := form.natural qU q gU hgU (fun _ => rfl) u₀ (standardBasis k)
  have hfp (i : Fin k) : mfderiv (𝓡 k) (𝓡 m) fU u₀ (standardBasis k i) = a i := by
    have h := mfderiv_comp_apply u₀ (hf.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) (standardBasis k i)
    rw [openValDerivative] at h
    exact h.trans (hdf i)
  have hgq (i : Fin k) : mfderiv (𝓡 k) (𝓡 n) gU u₀ (standardBasis k i) = b i := by
    have h := mfderiv_comp_apply u₀ (hg.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) (standardBasis k i)
    rw [openValDerivative] at h
    exact h.trans (hdg i)
  have hpa : form.along pU u₀ (standardBasis k) = form.along p x a :=
    hpf.trans (congrArg₂ (fun z v => form.along p z v)
      (show fU u₀ = x from hf0) (funext hfp))
  have hqb : form.along qU u₀ (standardBasis k) = form.along q y b :=
    hqg.trans (congrArg₂ (fun z v => form.along q z v)
      (show gU u₀ = y from hg0) (funext hgq))
  have hpR := form.natural pU R e₀ he₀ hpU u₀ (standardBasis k)
  have hqR := form.natural qU R e₁ he₁ hqU u₀ (standardBasis k)
  have hcommon := congrArg₂
    (fun (z : R.domain) (T : Coord k →L[ℝ] Coord (k + k * k)) =>
      form.along R z (fun i => T (standardBasis k i))) heq hder
  exact hpa.symm.trans (hpR.trans (hcommon.trans (hqR.symm.trans hqb)))

end

section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]
  [IsManifold (𝓡 d) ∞ X] [T2Space X] [SecondCountableTopology X]

private theorem sectionSmoothIff (γ : Loop d X)
    (w : ∀ t : Circle, TangentSpace (𝓡 d) (γ t)) :
    ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 d)) ∞
      (fun t => (⟨t, w t⟩ : Bundle.TotalSpace (Coord d)
        (Bundle.Pullback (⇑γ) (TangentSpace (𝓡 d))))) ↔
    ContMDiff (𝓡 1) ((𝓡 d).prod (𝓡 d)) ∞
      (fun t => (⟨γ t, w t⟩ : TangentBundle (𝓡 d) X)) := by
  constructor
  · intro h t
    exact Bundle.contMDiffAt_totalSpace.mpr
      ⟨γ.contMDiff t, (Bundle.contMDiffAt_section t).mp (h t)⟩
  · intro h t
    exact (Bundle.contMDiffAt_section t).mpr (Bundle.contMDiffAt_totalSpace.mp (h t)).2

private theorem movingRealization {k : ℕ} (c : ℝ → Loop d X)
    (w : ∀ r : ℝ, Fin k → LoopTangent (c r))
    (hc : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 d) ∞ (fun z : ℝ × Circle => c z.1 z.2))
    (hw : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 1)) ((𝓡 d).prod (𝓡 d)) ∞
      (fun z : ℝ × Circle => (⟨c z.1 z.2, w z.1 i z.2⟩ : TangentBundle (𝓡 d) X)))
    (r : ℝ) :
    ∃ (p : Plot d X (k + 1)) (U : Opens ℝ), r ∈ U ∧
      ∃ (f : U → p.domain) (a : Fin k → Coord (k + 1)),
        ContMDiff 𝓘(ℝ) (𝓡 (k + 1)) ∞ f ∧
        ∀ s : U, p.loop (f s) = c s ∧
          ∀ i t, partialVelocity p (f s) t (a i) = w s i t := by
  classical
  obtain ⟨m, E, D, V, W, hV, hW, hE, hD, hr, hInv⟩ := loopRetraction (c r)
  let L : Coord (k + 1) ≃L[ℝ] ℝ × Coord k :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      simp [Nat.add_comm])
  let T (z : ℝ × Circle) (i : Fin k) : Fin m → Coord d :=
    mfderiv (𝓡 d) 𝓘(ℝ, Fin m → Coord d) E (c z.1 z.2) (w z.1 i z.2)
  have hT (i : Fin k) : ContMDiff (𝓘(ℝ).prod (𝓡 1))
      𝓘(ℝ, Fin m → Coord d) ∞ (fun z => T z i) :=
    (contMDiff_snd_tangentBundle_modelSpace (Fin m → Coord d) 𝓘(ℝ, Fin m → Coord d)).comp
      ((hE.contMDiff_tangentMap (by simp)).comp (hw i))
  let a (i : Fin k) := L.symm (0, EuclideanSpace.basisFun (Fin k) ℝ i)
  let axis (s : ℝ) := L.symm (s, 0)
  have hL : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ × Coord k) ∞ L :=
    L.toContinuousLinearMap.contDiff.contMDiff
  have haxis : ContMDiff 𝓘(ℝ) (𝓡 (k + 1)) ∞ axis :=
    L.symm.toContinuousLinearMap.contDiff.contMDiff.comp
      ((ContinuousLinearMap.inl ℝ ℝ (Coord k)).contDiff.contMDiff)
  let B (z : Coord (k + 1) × Circle) :=
    (E (c (L z.1).1 z.2) + ∑ i, (L z.1).2 i • T ((L z.1).1, z.2) i, z.2)
  have hparam : ContMDiff ((𝓡 (k + 1)).prod (𝓡 1)) (𝓘(ℝ).prod (𝓡 1)) ∞
      (fun z : Coord (k + 1) × Circle => ((L z.1).1, z.2)) :=
    (((ContinuousLinearMap.fst ℝ ℝ (Coord k)).contDiff.contMDiff.comp hL).comp
      contMDiff_fst).prodMk contMDiff_snd
  have hcoeff (i : Fin k) : ContMDiff ((𝓡 (k + 1)).prod (𝓡 1)) 𝓘(ℝ) ∞
      (fun z : Coord (k + 1) × Circle => (L z.1).2 i) :=
    ((EuclideanSpace.proj i).contDiff.contMDiff.comp
      ((ContinuousLinearMap.snd ℝ ℝ (Coord k)).contDiff.contMDiff.comp hL)).comp contMDiff_fst
  have hB : ContMDiff ((𝓡 (k + 1)).prod (𝓡 1)) (decoderModel (Fin m) d) ∞ B :=
    (((hE.comp hc).comp hparam).add
      (contMDiff_finsetSum fun i _ => (hcoeff i).smul ((hT i).comp hparam))).prodMk contMDiff_snd
  let S := B ⁻¹' V
  have hS : IsOpen S := hV.preimage hB.continuous
  let p := plotOn S hS (D ∘ B) (hD.comp hB.contMDiffOn (fun _ hz => hz))
  let A (z : ℝ × Circle) := (c z.1 z.2, z.2)
  have hA : Continuous A := (hc.prodMk contMDiff_snd).continuous
  let R := A ⁻¹' W
  have hR : IsOpen R := hW.preimage hA
  let U := compactFiberDomain R hR
  have hrr : r ∈ U := mem_compactFiberDomain.mpr hr
  have hBaxis (s : ℝ) (t : Circle) : B (axis s, t) = (E (c s t), t) := by
    simp [B, axis]
  let f (s : U) : p.domain :=
    ⟨axis s, (mem_compactFiberDomain (S := S) (hS := hS)).mpr fun t => by
      change B (axis s, t) ∈ V
      rw [hBaxis]
      exact (hInv _ (mem_compactFiberDomain.mp s.property t)).1⟩
  refine ⟨p, U, hrr, f, a, smoothOpenLift f (haxis.comp contMDiff_subtype_val), ?_⟩
  intro s
  have hst (t : Circle) : (c s t, t) ∈ W := mem_compactFiberDomain.mp s.property t
  constructor
  · ext t
    change D (B (axis s, t)) = c s t
    rw [hBaxis]
    exact (hInv _ (hst t)).2
  · intro i t
    let J (u : Coord (k + 1)) := (B (u, t)).1
    have hJ : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, Fin m → Coord d) ∞ J :=
      contMDiff_fst.comp (hB.comp (contMDiff_id.prodMk contMDiff_const))
    let line (v : ℝ) := axis s + v • a i
    have hline0 : line 0 = axis s := by simp [line]
    let lineDeriv := (ContinuousLinearMap.id ℝ ℝ).smulRight (a i)
    have hline : HasMFDerivAt 𝓘(ℝ) (𝓡 (k + 1)) line 0 lineDeriv :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (lineDeriv.hasFDerivAt.const_add (axis s))
    have hJline : J ∘ line = fun v : ℝ => E (c s t) + v • T (s, t) i := by
      funext v
      simp [J, B, line, a, axis, EuclideanSpace.basisFun_apply, PiLp.single_apply,
        ite_smul, Finset.sum_ite_eq', eq_comm]
    let Jderiv := (ContinuousLinearMap.id ℝ ℝ).smulRight (T (s, t) i)
    have hJlineD : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin m → Coord d) (J ∘ line) 0 Jderiv := by
      rw [hJline]
      exact hasMFDerivAt_iff_hasFDerivAt.mpr (Jderiv.hasFDerivAt.const_add (E (c s t)))
    have hdir : mfderiv (𝓡 (k + 1)) 𝓘(ℝ, Fin m → Coord d) J (axis s) (a i) =
        T (s, t) i := by
      have h := mfderiv_comp_apply (0 : ℝ) (hJ.mdifferentiableAt (by simp))
        hline.mdifferentiableAt (1 : ℝ)
      rw [hJlineD.mfderiv, hline.mfderiv, hline0] at h
      change (1 : ℝ) • T (s, t) i =
        mfderiv (𝓡 (k + 1)) 𝓘(ℝ, Fin m → Coord d) J (axis s) ((1 : ℝ) • a i) at h
      change (mfderiv (𝓡 (k + 1)) 𝓘(ℝ, Fin m → Coord d) J (axis s) (a i) :
        Fin m → Coord d) = T (s, t) i
      rw [one_smul, one_smul] at h
      exact h.symm
    let K (u : Coord (k + 1)) := (J u, t)
    let G (y : X) := (E y, t)
    have hK : ContMDiff (𝓡 (k + 1)) (decoderModel (Fin m) d) ∞ K :=
      hJ.prodMk contMDiff_const
    have hG : ContMDiff (𝓡 d) (decoderModel (Fin m) d) ∞ G :=
      hE.prodMk contMDiff_const
    have hKG : K (axis s) = G (c s t) := hBaxis s t
    have hDV : MDifferentiableAt (decoderModel (Fin m) d) (𝓡 d) D (G (c s t)) :=
      ((hD _ (hInv _ (hst t)).1).contMDiffAt
        (hV.mem_nhds (hInv _ (hst t)).1)).mdifferentiableAt (by simp)
    have hLeft : D ∘ G =ᶠ[𝓝 (c s t)] id := by
      have h : Continuous (fun y : X => (y, t)) := continuous_id.prodMk continuous_const
      filter_upwards [h.continuousAt.preimage_mem_nhds (hW.mem_nhds (hst t))] with y hy
      exact (hInv _ hy).2
    have hInvD := mfderiv_comp_apply (c s t) hDV (hG.mdifferentiableAt (by simp)) (w s i t)
    rw [hLeft.mfderiv_eq, mfderiv_id] at hInvD
    have hGD :
        mfderiv (𝓡 d) (decoderModel (Fin m) d) G (c s t) (w s i t) =
          (T (s, t) i, 0) := by
      dsimp only [G, T]
      rw [mfderiv_prodMk (hE.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
      rfl
    have hKD :
        mfderiv (𝓡 (k + 1)) (decoderModel (Fin m) d) K (axis s) (a i) =
          (T (s, t) i, 0) := by
      dsimp only [K]
      rw [mfderiv_prodMk (hJ.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
      exact Prod.ext hdir rfl
    rw [hGD] at hInvD
    change mfderiv (𝓡 (k + 1)) (𝓡 d)
      (D ∘ (K ∘ (Subtype.val : p.domain → Coord (k + 1)))) (f s) (a i) = w s i t
    have hv : MDifferentiableAt (𝓡 (k + 1)) (𝓡 (k + 1))
        (Subtype.val : p.domain → Coord (k + 1)) (f s) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have hK' : MDifferentiableAt (𝓡 (k + 1)) (decoderModel (Fin m) d) K (axis s) :=
      hK.mdifferentiableAt (by simp)
    have hDV' : MDifferentiableAt (decoderModel (Fin m) d) (𝓡 d) D (K (axis s)) :=
      hKG.symm ▸ hDV
    have hKsub : MDifferentiableAt (𝓡 (k + 1)) (decoderModel (Fin m) d)
        (K ∘ (Subtype.val : p.domain → Coord (k + 1))) (f s) := hK'.comp (f s) hv
    have hDcomp := mfderiv_comp_apply (f s) hDV' hKsub (a i)
    have hKcomp := mfderiv_comp_apply (f s) hK' hv (a i)
    rw [openValDerivative] at hKcomp
    change mfderiv (𝓡 (k + 1)) (decoderModel (Fin m) d)
      (K ∘ (Subtype.val : p.domain → Coord (k + 1))) (f s) (a i) =
        mfderiv (𝓡 (k + 1)) (decoderModel (Fin m) d) K (axis s) (a i) at hKcomp
    refine hDcomp.trans ?_
    rw [hKcomp, hKD]
    change mfderiv (decoderModel (Fin m) d) (𝓡 d) D (K (axis s))
      (T (s, t) i, 0) = w s i t
    rw [hKG]
    exact hInvD.symm

private theorem staticRealization {ι : Type*} [Fintype ι] (γ : Loop d X)
    (w : ι → LoopTangent γ) :
    ∃ (n : ℕ) (p : Plot d X n) (x : p.domain) (a : ι → Coord n),
      p.loop x = γ ∧ ∀ i t, partialVelocity p x t (a i) = w i t := by
  let e := Fintype.equivFin ι
  let c : ℝ → Loop d X := fun _ => γ
  let v : ∀ r, Fin (Fintype.card ι) → LoopTangent (c r) := fun _ i => w (e.symm i)
  have hc : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 d) ∞
      (fun z : ℝ × Circle => c z.1 z.2) := γ.contMDiff.comp contMDiff_snd
  have hv (i : Fin (Fintype.card ι)) :
      ContMDiff (𝓘(ℝ).prod (𝓡 1)) ((𝓡 d).prod (𝓡 d)) ∞
        (fun z : ℝ × Circle => (⟨c z.1 z.2, v z.1 i z.2⟩ : TangentBundle (𝓡 d) X)) :=
    ((sectionSmoothIff γ (w (e.symm i))).mp (w (e.symm i)).contMDiff_toFun).comp contMDiff_snd
  obtain ⟨p, U, hU, f, a, _, h⟩ := movingRealization c v hc hv 0
  exact ⟨_, p, f ⟨0, hU⟩, a ∘ e, (h ⟨0, hU⟩).1, fun i t => by
    simpa only [Function.comp_apply, v, Equiv.symm_apply_apply] using (h ⟨0, hU⟩).2 (e i) t⟩

private theorem velocitySection {n : ℕ} (p : Plot d X n) (x : p.domain) (a : Coord n) :
    ∃ w : LoopTangent (p.loop x), ∀ t, w t = partialVelocity p x t a := by
  let F : p.domain × Circle → X := fun z => p.loop z.1 z.2
  let A : Circle → TangentBundle ((𝓡 n).prod (𝓡 1)) (p.domain × Circle) :=
    fun t => ⟨(x, t), (a, 0)⟩
  have hA : ContMDiff (𝓡 1) ((𝓡 n).prod (𝓡 1)).tangent ∞ A := by
    have h0 : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞
        (Bundle.zeroSection (Coord 1) (TangentSpace (𝓡 1) : Circle → Type)) :=
      Bundle.contMDiff_zeroSection ℝ _
    have hConst : ContMDiff (𝓡 1) (𝓡 n).tangent ∞
        (fun _ : Circle => (⟨x, a⟩ : TangentBundle (𝓡 n) p.domain)) := contMDiff_const
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 n) (I' := 𝓡 1)
      (M := p.domain) (M' := Circle)).comp (hConst.prodMk h0)
  have hD : ContMDiff (𝓡 1) ((𝓡 d).prod (𝓡 d)) ∞
      (fun t => tangentMap ((𝓡 n).prod (𝓡 1)) (𝓡 d) F (A t)) :=
    (p.smooth.contMDiff_tangentMap (by simp)).comp hA
  have hvel (t : Circle) :
      (⟨p.loop x t, partialVelocity p x t a⟩ : TangentBundle (𝓡 d) X) =
        tangentMap ((𝓡 n).prod (𝓡 1)) (𝓡 d) F (A t) := by
    have hi : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 1)) ∞
        (fun y : p.domain => (y, t)) := contMDiff_id.prodMk contMDiff_const
    have hchain := mfderiv_comp_apply x (p.smooth.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp)) a
    rw [mfderiv_prod_left] at hchain
    exact congrArg (fun b => (⟨p.loop x t, b⟩ : TangentBundle (𝓡 d) X)) hchain
  have hs := (sectionSmoothIff (p.loop x) (fun t => partialVelocity p x t a)).mpr
    (by rwa [show (fun t => (⟨p.loop x t, partialVelocity p x t a⟩ : TangentBundle (𝓡 d) X)) =
      (fun t => tangentMap ((𝓡 n).prod (𝓡 1)) (𝓡 d) F (A t)) from funext hvel])
  exact ⟨⟨_, hs⟩, fun _ => rfl⟩

private noncomputable def evaluate {k : ℕ} (form : PlotForm d X k)
    (γ : Loop d X) (w : Fin k → LoopTangent γ) : ℝ :=
  let h := staticRealization γ w
  let p := h.choose_spec.choose
  let x := h.choose_spec.choose_spec.choose
  let a := h.choose_spec.choose_spec.choose_spec.choose
  form.along p x a

private theorem evaluate_plot {k n : ℕ} (form : PlotForm d X k)
    (γ : Loop d X) (w : Fin k → LoopTangent γ)
    (p : Plot d X n) (x : p.domain) (a : Fin k → Coord n)
    (hbase : p.loop x = γ)
    (hvel : ∀ i t, partialVelocity p x t (a i) = w i t) :
    evaluate form γ w = form.along p x a := by
  unfold evaluate
  let h := staticRealization γ w
  let cond := h.choose_spec.choose_spec.choose_spec.choose_spec
  exact firstJetEq form _ p _ x _ a (cond.1.trans hbase.symm)
    (fun i t => (cond.2 i t).trans (hvel i t).symm)

private noncomputable def alternatingEvaluation {k : ℕ} (form : PlotForm d X k)
    (γ : Loop d X) : LoopTangent γ [⋀^Fin k]→ₗ[ℝ] ℝ := by
  classical
  refine
    { toFun := evaluate form γ
      map_update_add' := ?_
      map_update_smul' := ?_
      map_eq_zero_of_eq' := ?_ }
  · intro _ w i u v
    let family : Option (Option (Fin k)) → LoopTangent γ
      | none => u
      | some none => v
      | some (some j) => w j
    obtain ⟨n, p, x, a, hp, ha⟩ := staticRealization γ family
    let base : Fin k → Coord n := fun j => a (some (some j))
    have hu : ∀ t, partialVelocity p x t (a none) = u t := ha none
    have hv : ∀ t, partialVelocity p x t (a (some none)) = v t := ha (some none)
    have hb : ∀ j t, partialVelocity p x t (base j) = w j t := fun j => ha (some (some j))
    have updateEval (z : LoopTangent γ) (b : Coord n)
        (hz : ∀ t, partialVelocity p x t b = z t) :
        evaluate form γ (Function.update w i z) =
          form.along p x (Function.update base i b) := by
      apply evaluate_plot form γ _ p x _ hp
      intro j t
      by_cases h : j = i
      · subst j
        simpa only [Function.update_self] using hz t
      · simpa only [Function.update_of_ne h] using hb j t
    rw [updateEval u _ hu, updateEval v _ hv, updateEval (u + v) (a none + a (some none))]
    · exact (form.along p x).toAlternatingMap.map_update_add base i _ _
    · intro t
      exact ((map_add (mfderiv (𝓡 n) (𝓡 d) (fun y : p.domain => p.loop y t) x) _ _).trans
        (congrArg₂ (· + ·) (hu t) (hv t)))
  · intro _ w i c u
    let family : Option (Fin k) → LoopTangent γ
      | none => u
      | some j => w j
    obtain ⟨n, p, x, a, hp, ha⟩ := staticRealization γ family
    let base : Fin k → Coord n := fun j => a (some j)
    have hu : ∀ t, partialVelocity p x t (a none) = u t := ha none
    have hb : ∀ j t, partialVelocity p x t (base j) = w j t := fun j => ha (some j)
    have updateEval (z : LoopTangent γ) (b : Coord n)
        (hz : ∀ t, partialVelocity p x t b = z t) :
        evaluate form γ (Function.update w i z) =
          form.along p x (Function.update base i b) := by
      apply evaluate_plot form γ _ p x _ hp
      intro j t
      by_cases h : j = i
      · subst j
        simpa only [Function.update_self] using hz t
      · simpa only [Function.update_of_ne h] using hb j t
    rw [updateEval u _ hu, updateEval (c • u) (c • a none)]
    · exact (form.along p x).toAlternatingMap.map_update_smul base i c _
    · intro t
      exact ((map_smul (mfderiv (𝓡 n) (𝓡 d) (fun y : p.domain => p.loop y t) x) c _).trans
        (congrArg (c • ·) (hu t)))
  · intro w i j hij hne
    obtain ⟨n, p, x, a, hp, ha⟩ := staticRealization γ w
    let b := Function.update a j (a i)
    have hvel : ∀ l t, partialVelocity p x t (b l) = w l t := by
      intro l t
      by_cases hl : l = j
      · subst l
        simpa only [b, Function.update_self, hij] using ha i t
      · simpa only [b, Function.update_of_ne hl] using ha l t
    rw [evaluate_plot form γ w p x b hp hvel]
    apply (form.along p x).toAlternatingMap.map_eq_zero_of_eq b _ hne
    simp [b, Function.update_of_ne hne]

private theorem smoothEvaluation {k : ℕ} (form : PlotForm d X k)
    (c : ℝ → Loop d X) (w : ∀ r : ℝ, Fin k → LoopTangent (c r))
    (hc : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 d) ∞ (fun z : ℝ × Circle => c z.1 z.2))
    (hw : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 1)) ((𝓡 d).prod (𝓡 d)) ∞
      (fun z : ℝ × Circle => (⟨c z.1 z.2, w z.1 i z.2⟩ : TangentBundle (𝓡 d) X))) :
    ContDiff ℝ ∞ (fun r => evaluate form (c r) (w r)) := by
  rw [← contMDiff_iff_contDiff]
  intro r
  obtain ⟨p, U, hr, f, a, hf, ha⟩ := movingRealization c w hc hw r
  rw [← contMDiffAt_subtype_iff (U := U) (x := ⟨r, hr⟩)]
  have hEq : (fun s : U => evaluate form (c s) (w s)) =
      (fun s : U => form.along p (f s) a) :=
    funext fun s => evaluate_plot form (c s) (w s) p (f s) a (ha s).1 (ha s).2
  rw [hEq]
  have hApply : ContDiff ℝ ∞ (fun A : PlotValue (k + 1) k => A a) := by
    exact (ContinuousAlternatingMap.apply ℝ (Coord (k + 1)) ℝ a).contDiff
  exact (hApply.contMDiff.comp ((form.smooth p).comp hf)).contMDiffAt

end

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_439781.main := by
  intro d X _ _ _ _ _ k form
  refine ⟨⟨alternatingEvaluation form, smoothEvaluation form⟩, ?_⟩
  intro n p x v
  choose w hw using fun i => velocitySection p x (v i)
  exact ⟨w, hw, (evaluate_plot form _ w p x v rfl (fun i t => (hw i t).symm)).symm⟩
