import OMAStatements.S_mo_453128

open OMA.S_mo_453128
open Set Filter Topology
open scoped Pointwise UniformConvergence

namespace OMA.P_mo_453128

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

lemma singleton_test (φ : WeakDual 𝕜 E) : {φ} ∈ testSets 𝕜 E := by
  intro ε hε
  have hc : Continuous (fun x : E => φ x) := φ.toStrongDual.continuous
  have h := hc.continuousAt (x := (0 : E)) (Metric.ball_mem_nhds (φ 0) hε)
  refine ⟨_, h, ?_⟩
  intro x hx ψ hψ
  have : ψ = φ := Set.mem_singleton_iff.mp hψ
  subst ψ
  change dist (φ x) (φ 0) < ε at hx
  simpa [map_zero, dist_zero_right] using hx

lemma covering : ⋃₀ testSets 𝕜 E = univ := by
  apply eq_univ_of_forall
  intro φ
  exact ⟨{φ}, singleton_test φ, mem_singleton φ⟩

lemma directed_tests : DirectedOn (· ⊆ ·) (testSets 𝕜 E) := by
  intro S hS T hT
  refine ⟨S ∪ T, ?_, subset_union_left, subset_union_right⟩
  intro ε hε
  obtain ⟨U, hU, hu⟩ := hS ε hε
  obtain ⟨V, hV, hv⟩ := hT ε hε
  exact ⟨U ∩ V, inter_mem hU hV, fun x hx φ hφ =>
    hφ.elim (hu x hx.1 φ) (hv x hx.2 φ)⟩

lemma basis (f : Ambient 𝕜 E) :
    (𝓝 f).HasBasis (fun i : Set (WeakDual 𝕜 E) × ℝ => i.1 ∈ testSets 𝕜 E ∧ 0 < i.2)
      (fun i => {g : Ambient 𝕜 E | ∀ φ ∈ i.1, dist (values 𝕜 E g φ) (values 𝕜 E f φ) < i.2}) := by
  exact UniformOnFun.hasBasis_nhds_of_basis _ _ _ f
    ⟨{0}, singleton_test 0⟩ directed_tests Metric.uniformity_basis_dist

lemma approx_iff (A : Set (Ambient 𝕜 E)) (f : Ambient 𝕜 E) :
    Approximates 𝕜 E A f ↔ f ∈ closure A := by
  rw [mem_closure_iff_nhds_basis' (basis f)]
  constructor
  · intro h i hi
    obtain ⟨g, hg, hgf⟩ := h i.1 hi.1 i.2 hi.2
    exact ⟨g, hgf, hg⟩
  · intro h S hS ε hε
    obtain ⟨g, hg, hgA⟩ := h (S, ε) ⟨hS, hε⟩
    exact ⟨g, hgA, hg⟩

lemma bounded_iff (M : Submodule 𝕜 (Ambient 𝕜 E)) (B : Set M) :
    Bornology.IsVonNBounded 𝕜 B ↔ HasBounds 𝕜 E ((↑) '' B : Set (Ambient 𝕜 E)) := by
  have hb : (𝓝 (0 : M)).HasBasis
      (fun i : Set (WeakDual 𝕜 E) × ℝ => i.1 ∈ testSets 𝕜 E ∧ 0 < i.2)
      (fun i => {g : M | ∀ φ ∈ i.1, ‖values 𝕜 E (g : Ambient 𝕜 E) φ‖ < i.2}) := by
    rw [show 𝓝 (0 : M) = comap ((↑) : M → Ambient 𝕜 E) (𝓝 (0 : Ambient 𝕜 E)) from
      nhds_subtype_eq_comap]
    have hz (φ : WeakDual 𝕜 E) : values 𝕜 E 0 φ = 0 := rfl
    simpa only [hz, dist_zero_right, Set.preimage_setOf_eq] using
      (basis (0 : Ambient 𝕜 E)).comap ((↑) : M → Ambient 𝕜 E)
  rw [hb.isVonNBounded_iff]
  constructor
  · intro h S hS
    obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (h (S, 1) ⟨hS, zero_lt_one⟩)
    obtain ⟨a, ha⟩ := NormedField.exists_lt_norm 𝕜 r
    refine ⟨‖a‖, ?_⟩
    rintro _ ⟨g, hg, rfl⟩ φ hφ
    obtain ⟨v, hv, he⟩ := hr a ha.le hg
    have hnorm : ‖values 𝕜 E (v : Ambient 𝕜 E) φ‖ < 1 := hv φ hφ
    rw [← he]
    change ‖a * values 𝕜 E (v : Ambient 𝕜 E) φ‖ ≤ ‖a‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hnorm.le
  · intro h i hi
    obtain ⟨C, hC⟩ := h i.1 hi.1
    apply Absorbs.of_norm
    refine ⟨max 1 (max C 0 / i.2 + 1), ?_⟩
    intro a ha g hg
    have hp : 0 < ‖a‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ha)
    have ha0 : a ≠ 0 := norm_pos_iff.mp hp
    refine ⟨a⁻¹ • g, ?_, smul_inv_smul₀ ha0 g⟩
    intro φ hφ
    change ‖a⁻¹ * values 𝕜 E (g : Ambient 𝕜 E) φ‖ < i.2
    rw [norm_mul, norm_inv, inv_mul_lt_iff₀ hp]
    have hc := hC (g : Ambient 𝕜 E) ⟨g, hg, rfl⟩ φ hφ
    have hh : max C 0 / i.2 + 1 ≤ ‖a‖ := (le_max_right _ _).trans ha
    have hd : max C 0 / i.2 < ‖a‖ := by linarith
    exact hc.trans_lt ((le_max_left C 0).trans_lt ((div_lt_iff₀ hi.2).mp hd))

lemma closed_completion : IsClosed {f : Ambient 𝕜 E | InCompletion 𝕜 E f} := by
  have cv (φ : WeakDual 𝕜 E) : Continuous (fun f : Ambient 𝕜 E => values 𝕜 E f φ) :=
    (UniformOnFun.uniformContinuous_eval covering φ).continuous
  have h1 : IsClosed {f : Ambient 𝕜 E | ∀ φ ψ,
      values 𝕜 E f (φ + ψ) = values 𝕜 E f φ + values 𝕜 E f ψ} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun φ => isClosed_iInter fun ψ =>
      isClosed_eq (cv _) ((cv _).add (cv _))
  have h2 : IsClosed {f : Ambient 𝕜 E | ∀ (c : 𝕜) φ,
      values 𝕜 E f (c • φ) = c * values 𝕜 E f φ} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun φ =>
      isClosed_eq (cv _) (continuous_const.mul (cv _))
  have h3 : IsClosed {f : Ambient 𝕜 E | ∀ S ∈ testSets 𝕜 E,
      Continuous (fun φ : S => values 𝕜 E f φ)} := by
    simp only [setOf_forall]
    refine isClosed_iInter fun S => isClosed_iInter fun hs => ?_
    exact (UniformFun.isClosed_setOfPred_continuous S (β := 𝕜)).preimage
      (UniformOnFun.uniformContinuous_restrict _ _ _ hs).continuous
  exact h1.inter (h2.inter h3)

lemma generated_completion {f : Ambient 𝕜 E} (h : Generated 𝕜 E f) :
    InCompletion 𝕜 E f := by
  induction h with
  | eval x =>
    exact ⟨fun φ ψ => rfl, fun c φ => rfl,
      fun S _ => (WeakDual.eval_continuous x).comp continuous_subtype_val⟩
  | @add f g hf hg ihf ihg =>
    refine ⟨fun φ ψ => ?_, fun c φ => ?_, fun S hS => (ihf.2.2 S hS).add (ihg.2.2 S hS)⟩
    · change values 𝕜 E f (φ + ψ) + values 𝕜 E g (φ + ψ) =
        (values 𝕜 E f φ + values 𝕜 E g φ) + (values 𝕜 E f ψ + values 𝕜 E g ψ)
      rw [ihf.1, ihg.1]
      abel
    · change values 𝕜 E f (c • φ) + values 𝕜 E g (c • φ) = c * (values 𝕜 E f φ + values 𝕜 E g φ)
      rw [ihf.2.1, ihg.2.1, mul_add]
  | @smul c f hf ih =>
    refine ⟨fun φ ψ => ?_, fun d φ => ?_, fun S hS => continuous_const.mul (ih.2.2 S hS)⟩
    · change c * values 𝕜 E f (φ + ψ) = c * values 𝕜 E f φ + c * values 𝕜 E f ψ
      rw [ih.1, mul_add]
    · change c * values 𝕜 E f (d • φ) = d * (c * values 𝕜 E f φ)
      rw [ih.2.1]
      ring
  | approx A hg hb ha ih =>
    exact (closure_minimal ih closed_completion) ((approx_iff _ _).mp ha)

end OMA.P_mo_453128

open OMA.P_mo_453128

theorem OMA.solution : type_of% @OMA.S_mo_453128.main := by
  intro 𝕜 E _ _ _ _ _ _ f
  letI : T2Space (Ambient 𝕜 E) := UniformOnFun.t2Space_of_covering covering
  constructor
  · intro hg M hM hQ he
    induction hg with
    | eval x => exact he x
    | add _ _ hf hg => exact M.add_mem hf hg
    | smul c _ hf => exact M.smul_mem c hf
    | approx A hgen hb ha ih =>
      let B : Set M := ((↑) : M → Ambient 𝕜 E) ⁻¹' A
      have hB : ((↑) '' B : Set (Ambient 𝕜 E)) = A :=
        image_preimage_eq_of_subset (fun x hx => ⟨⟨x, ih x hx⟩, rfl⟩)
      have hb' : HasBounds 𝕜 E ((↑) '' closure B : Set (Ambient 𝕜 E)) := by
        intro S hS
        obtain ⟨C, hC⟩ := hb S hS
        refine ⟨C, ?_⟩
        rintro _ ⟨g, hg, rfl⟩ φ hφ
        have cv : Continuous (fun x : M => ‖values 𝕜 E (x : Ambient 𝕜 E) φ‖) :=
          ((UniformOnFun.uniformContinuous_eval covering φ).continuous.comp continuous_subtype_val).norm
        exact (closure_minimal (fun x hx => hC _ (by rw [← hB]; exact ⟨x, hx, rfl⟩) φ hφ)
          (isClosed_le cv continuous_const)) hg
      have hc := hQ.quasiComplete ((bounded_iff M (closure B)).mpr hb') isClosed_closure
      have hclosed := (Subtype.isComplete_iff.mp hc).isClosed
      have hf := (approx_iff A _).mp ha
      have hsub : A ⊆ ((↑) '' closure B : Set (Ambient 𝕜 E)) := by
        rw [← hB]
        exact image_mono subset_closure
      obtain ⟨g, _, rfl⟩ := closure_minimal hsub hclosed hf
      exact g.property
  · intro h
    let M : Submodule 𝕜 (Ambient 𝕜 E) :=
      { carrier := {g | Generated 𝕜 E g}
        zero_mem' := by
          have he : evaluation 𝕜 E (0 : E) = 0 := by
            funext φ
            exact map_zero φ
          exact he ▸ Generated.eval (𝕜 := 𝕜) (E := E) 0
        add_mem' := fun hf hg => Generated.add hf hg
        smul_mem' := fun c _ hf => Generated.smul c hf }
    have hQ : QuasiCompleteSpace 𝕜 M := by
      constructor
      intro B hb hc
      apply Subtype.isComplete_iff.mpr
      apply IsClosed.isComplete
      apply isClosed_of_closure_subset
      intro g hg
      have hgen : Generated 𝕜 E g := Generated.approx _
        (fun x hx => by obtain ⟨y, _, rfl⟩ := hx; exact y.property)
        ((bounded_iff M B).mp hb) ((approx_iff _ _).mpr hg)
      let x : M := ⟨g, hgen⟩
      have hx : x ∈ closure B := closure_subtype.mpr hg
      rw [hc.closure_eq] at hx
      exact ⟨x, hx, rfl⟩
    exact h M (fun g hg => generated_completion hg) hQ (fun x => Generated.eval x)
