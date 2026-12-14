import OMAStatements.S_mo_108830

-- Credit: @bigdegenenergy

open scoped ContDiff Manifold
open Set

namespace OMA.R_mo_108830_R1

/-- Globally trivial projections: one base coordinate and one fiber coordinate per arrow.
The base may be any smooth manifold, and the trivialization need only be topological,
since the conclusion asks for existence of a smooth structure. -/
def H1 : Prop :=
  ∀ {E F B A : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
    [TopologicalSpace A] (s : A → B) (e : A ≃ₜ B × F),
    (∀ a, (e a).1 = s a) →
    ∀ k : ℕ,
      ∃ (_ : ChartedSpace (E × (Fin (k + 1) → F))
          {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)}),
        IsManifold 𝓘(ℝ, E × (Fin (k + 1) → F)) ∞
          {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)}

/-- The remaining common-source tuple spaces: submersions without a global
trivialization over the base with fiber the given complement. -/
def H2 : Prop :=
  ∀ {E D F B A : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
    [TopologicalSpace A] [ChartedSpace D A] [IsManifold 𝓘(ℝ, D) ∞ A]
    (s : A → B),
    Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ s →
    (¬ ∃ e : A ≃ₜ B × F, ∀ a, (e a).1 = s a) →
    ∀ k : ℕ,
      ∃ (_ : ChartedSpace (E × (Fin (k + 1) → F))
          {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)}),
        IsManifold 𝓘(ℝ, E × (Fin (k + 1) → F)) ∞
          {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)}

/-- Pulling a submersive anchor back along the diagonal gives a loop space whose
map to the base is again a submersion with the same complement. -/
def H3 : Prop :=
  ∀ {E D F B A : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
    [TopologicalSpace A] [ChartedSpace D A] [IsManifold 𝓘(ℝ, D) ∞ A]
    (s t : A → B),
    Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun a => (s a, t a)) →
    ∃ (_ : ChartedSpace (E × F) {a : A | s a = t a}),
      IsManifold 𝓘(ℝ, E × F) ∞ {a : A | s a = t a} ∧
      Manifold.IsSubmersionOfComplement F 𝓘(ℝ, E × F) 𝓘(ℝ, E) ∞
        (fun a : {a : A | s a = t a} => s a.1)

/-- Local obstruction at an identity arrow over a pole of the rotating sphere. -/
def H4 : Prop :=
  let X := {p : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    (p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
    (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1}
  ∃ x : X, x.1.1 = 1 ∧ x.1.2.1 0 = 0 ∧ x.1.2.1 1 = 0 ∧
    ∀ (d : ℕ) (U : Set X) (V : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U → x ∈ U → IsOpen V → ¬ Nonempty (U ≃ₜ V)

/-- Pull back an atlas by a homeomorphism. Its chart transitions are unchanged. -/
theorem smooth_of_homeomorph {E M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] (e : M ≃ₜ N) :
    ∃ (_ : ChartedSpace E M), IsManifold 𝓘(ℝ, E) ∞ M := by
  let p := e.toOpenPartialHomeomorph
  let c : ChartedSpace E M :=
    { atlas := (fun a => p.trans a) '' atlas E N
      chartAt := fun x => p.trans (chartAt E (e x))
      mem_chart_source := by
        intro x
        simp [p, mem_chart_source E (e x)]
      chart_mem_atlas := fun x => ⟨chartAt E (e x), chart_mem_atlas E (e x), rfl⟩ }
  refine ⟨c, @IsManifold.mk' ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ M _ c ⟨?_⟩⟩
  intro a b ha hb
  change a ∈ (fun j => p.trans j) '' atlas E N at ha
  change b ∈ (fun j => p.trans j) '' atlas E N at hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  have cancel : p.symm.trans p = OpenPartialHomeomorph.refl N := by
    change e.symm.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph = _
    rw [← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self]
    rfl
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc p.symm p b',
    cancel, OpenPartialHomeomorph.refl_trans]
  exact HasGroupoid.compatible ha' hb'

/-- The closed-up tuple is determined by its common base and its independent
fiber coordinates. Both maps are continuous in the subtype topologies. -/
theorem globally_trivial : H1 := by
  intro E F B A _ _ _ _ _ _ _ _ s e he k
  let X := {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)}
  have hbase (b : B × F) : s (e.symm b) = b.1 := by
    rw [← he (e.symm b), e.apply_symm_apply]
  let forward : X → B × (Fin (k + 1) → F) :=
    fun g => ((e (g.1 0)).1, fun i => (e (g.1 i)).2)
  let backward : B × (Fin (k + 1) → F) → X := fun q =>
    ⟨fun i => e.symm (q.1, q.2 i),
      fun i => (hbase (q.1, q.2 i)).trans (hbase (q.1, q.2 0)).symm⟩
  have hc (i : Fin (k + 1)) : Continuous (fun g : X => e (g.1 i)) :=
    e.continuous.comp ((continuous_apply i).comp continuous_subtype_val)
  let equiv : X ≃ₜ B × (Fin (k + 1) → F) :=
    { toFun := forward
      invFun := backward
      left_inv := by
        intro g
        apply Subtype.ext
        funext i
        change e.symm ((e (g.1 0)).1, (e (g.1 i)).2) = g.1 i
        rw [show (e (g.1 0)).1 = (e (g.1 i)).1 by rw [he, he, g.2 i]]
        exact e.symm_apply_apply _
      right_inv := by
        intro q
        apply Prod.ext
        · change (e (e.symm (q.1, q.2 0))).1 = q.1
          rw [e.apply_symm_apply]
        · funext i
          change (e (e.symm (q.1, q.2 i))).2 = q.2 i
          rw [e.apply_symm_apply]
      continuous_toFun := (hc 0).fst.prodMk (continuous_pi fun i => (hc i).snd)
      continuous_invFun := (continuous_pi fun i => e.symm.continuous.comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))).subtype_mk _ }
  letI : ChartedSpace (E × (Fin (k + 1) → F)) (B × (Fin (k + 1) → F)) :=
    prodChartedSpace E B (Fin (k + 1) → F) (Fin (k + 1) → F)
  haveI : IsManifold 𝓘(ℝ, E × (Fin (k + 1) → F)) ∞ (B × (Fin (k + 1) → F)) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, Fin (k + 1) → F)) B _
  exact smooth_of_homeomorph equiv

private theorem source_tuples (h₁ : H1) (h₂ : H2)
    {E D F B A : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
    [TopologicalSpace A] [ChartedSpace D A] [IsManifold 𝓘(ℝ, D) ∞ A]
    (s : A → B) (hs : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ s)
    (k : ℕ) :
    ∃ (_ : ChartedSpace (E × (Fin (k + 1) → F))
        {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)}),
      IsManifold 𝓘(ℝ, E × (Fin (k + 1) → F)) ∞
        {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)} := by
  classical
  by_cases h : ∃ e : A ≃ₜ B × F, ∀ a, (e a).1 = s a
  · obtain ⟨e, he⟩ := h
    exact h₁ s e he k
  · exact h₂ s hs h k

/-- A sector tuple is a common-source tuple of loops, with the same topology.
This identification does not require any smoothness hypotheses. -/
private theorem transfer_from_loops {E A B : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
    (s t : A → B) (k : ℕ)
    (h : ∃ (_ : ChartedSpace E
        {g : Fin (k + 1) → {a : A | s a = t a} | ∀ i, s (g i).1 = s (g 0).1}),
      IsManifold 𝓘(ℝ, E) ∞
        {g : Fin (k + 1) → {a : A | s a = t a} | ∀ i, s (g i).1 = s (g 0).1}) :
    ∃ (_ : ChartedSpace E
        {g : Fin (k + 1) → A | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)}),
      IsManifold 𝓘(ℝ, E) ∞
        {g : Fin (k + 1) → A | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)} := by
  let X := {g : Fin (k + 1) → A | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)}
  let Y := {g : Fin (k + 1) → {a : A | s a = t a} | ∀ i, s (g i).1 = s (g 0).1}
  rcases h with ⟨c, hc⟩
  letI : ChartedSpace E Y := c
  letI : IsManifold 𝓘(ℝ, E) ∞ Y := hc
  let e : X ≃ₜ Y :=
    { toFun := fun g => ⟨fun i => ⟨g.1 i, (g.2 i).1⟩, fun i => (g.2 i).2⟩
      invFun := fun g => ⟨fun i => (g.1 i).1, fun i => ⟨(g.1 i).2, g.2 i⟩⟩
      left_inv := fun g => Subtype.ext (funext fun _ => rfl)
      right_inv := fun g => Subtype.ext (funext fun _ => Subtype.ext rfl)
      continuous_toFun := (continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_pi fun i => continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _ }
  exact smooth_of_homeomorph e

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_108830.main := by
  intro h₁ h₂ h₃ h₄
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, _, _, _, hx⟩ := h₄
    intro d
    refine ⟨fun c => ?_⟩
    letI := c
    let e := chartAt (EuclideanSpace ℝ (Fin d)) x
    exact hx d e.source e.target e.open_source (mem_chart_source _ x) e.open_target
      ⟨e.toHomeomorphSourceTarget⟩
  · intro E D F B A _ _ _ _ _ _ _ _ _ _ _ _ s t hst k
    obtain ⟨c, hc, hs⟩ := h₃ s t hst
    letI : ChartedSpace (E × F) {a : A | s a = t a} := c
    letI : IsManifold 𝓘(ℝ, E × F) ∞ {a : A | s a = t a} := hc
    exact transfer_from_loops s t k (source_tuples h₁ h₂ _ hs k)
  · intro E D F B A _ _ _ _ _ _ _ _ _ _ _ _ s t hst hs k
    subst t
    have hloop : ∃ (_ : ChartedSpace (E × (Fin (k + 1) → F))
        {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)}),
        IsManifold 𝓘(ℝ, E × (Fin (k + 1) → F)) ∞
          {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)} := source_tuples h₁ h₂ s hs k
    rcases hloop with ⟨c, hc⟩
    letI := c
    letI := hc
    have hsets :
        {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g i) ∧ s (g i) = s (g 0)} =
          {g : Fin (k + 1) → A | ∀ i, s (g i) = s (g 0)} := by
      ext g
      simp
    exact smooth_of_homeomorph (Homeomorph.setCongr hsets)

end OMA.R_mo_108830_R1
