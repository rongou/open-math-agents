import OMAStatements.S_arxiv_2509_05707

/-! Credit: @bigdegenenergy

Consider the group of pairs of biholomorphisms `(a,b)` with `π ∘ a = b ∘ π`.
Rather than choosing an acting group, we specify its orbits by the existence
of a single such pair. In particular any transitive lifted action suffices.
The first step transports a witness inside an orbit; the second step asks
only for propagation between distinct orbits.
-/

namespace OMA.R_arxiv_2509_05707_R1

open OMA.S_arxiv_2509_05707 Set
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ (n : ℕ) (X Y H : Type)
    [TopologicalSpace X] [ChartedSpace (Cn (n + 1)) X]
    [IsManifold 𝓘(ℂ, Cn (n + 1)) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [TopologicalSpace H] [ChartedSpace (Cn n) H]
    (π : X → Y) (s : Y)
    (a : X ≃ₘ^ω⟮𝓘(ℂ, Cn (n + 1)), 𝓘(ℂ, Cn (n + 1))⟯ X)
    (b : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y),
    (∀ x, π (a x) = b (π x)) →
    s ∈ fiberLocus (n := n) π H → b s ∈ fiberLocus (n := n) π H

def H2 : Prop :=
  ∀ (n : ℕ) (X Y H : Type)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Cn (n + 1)) X] [IsManifold 𝓘(ℂ, Cn (n + 1)) ω X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace H] [T2Space H] [CompactSpace H] [ConnectedSpace H]
    [ChartedSpace (Cn n) H] [IsManifold 𝓘(ℂ, Cn n) ω H]
    (π : X → Y), IsProperMap π → Function.Surjective π →
    MDifferentiable 𝓘(ℂ, Cn (n + 1)) 𝓘(ℂ) π →
    (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, Cn (n + 1)) 𝓘(ℂ) π x)) →
    genusZeroOrOne Y → hyperbolic (n := n) H → ∀ s t : Y,
    (¬ ∃ (a : X ≃ₘ^ω⟮𝓘(ℂ, Cn (n + 1)), 𝓘(ℂ, Cn (n + 1))⟯ X)
         (b : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y),
         (∀ x, π (a x) = b (π x)) ∧ b s = t) →
    s ∈ fiberLocus (n := n) π H → t ∈ fiberLocus (n := n) π H

lemma transport : H1 := by
  intro n X Y H _ _ _ _ _ _ _ π s a b hab hs
  obtain ⟨f, hf, hfi, hdf, hr⟩ := hs
  have ha := a.mdifferentiable (by simp)
  refine ⟨a ∘ f, ha.comp hf, a.injective.comp hfi, ?_, ?_⟩
  · intro h
    rw [mfderiv_comp h (ha (f h)) (hf h)]
    exact (a.mfderivToContinuousLinearEquiv (by simp) (f h)).injective.comp (hdf h)
  · ext x
    constructor
    · rintro ⟨h, rfl⟩
      have hs' : f h ∈ π ⁻¹' {s} := hr ▸ mem_range_self h
      exact (hab (f h)).trans (congrArg b hs')
    · intro hx
      obtain ⟨u, rfl⟩ := a.surjective x
      have hu : π u = s := b.injective ((hab u).symm.trans hx)
      have hur : u ∈ range f := hr.symm ▸ hu
      obtain ⟨h, rfl⟩ := hur
      exact ⟨h, rfl⟩

lemma combine : H1 → H2 →
    ∀ (n : ℕ) (X Y H : Type)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Cn (n + 1)) X] [IsManifold 𝓘(ℂ, Cn (n + 1)) ω X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace H] [T2Space H] [CompactSpace H] [ConnectedSpace H]
    [ChartedSpace (Cn n) H] [IsManifold 𝓘(ℂ, Cn n) ω H]
    (π : X → Y), IsProperMap π → Function.Surjective π →
    MDifferentiable 𝓘(ℂ, Cn (n + 1)) 𝓘(ℂ) π →
    (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, Cn (n + 1)) 𝓘(ℂ) π x)) →
    genusZeroOrOne Y → hyperbolic (n := n) H →
    fiberLocus (n := n) π H = ∅ ∨ fiberLocus (n := n) π H = univ := by
  intro h₁ h₂ n X Y H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hp ho hd hsub hY hH
  rcases (fiberLocus (n := n) π H).eq_empty_or_nonempty with he | ⟨s, hs⟩
  · exact Or.inl he
  · right
    apply eq_univ_of_forall
    intro t
    by_cases h : ∃ (a : X ≃ₘ^ω⟮𝓘(ℂ, Cn (n + 1)), 𝓘(ℂ, Cn (n + 1))⟯ X)
        (b : Y ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y), (∀ x, π (a x) = b (π x)) ∧ b s = t
    · obtain ⟨a, b, hab, rfl⟩ := h
      exact h₁ n X Y H π s a b hab hs
    · exact h₂ n X Y H π hp ho hd hsub hY hH s t h hs

/-- A countable atlas gives a small presentation. This lets both steps use ordinary
`Type` without imposing a universe restriction on the manifolds in the conclusion. -/
lemma smallModel (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ω M]
    [SigmaCompactSpace M] [Nonempty M] :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace E N),
      IsManifold 𝓘(ℂ,E) ω N ∧ Nonempty (M ≃ₘ^ω⟮𝓘(ℂ,E), 𝓘(ℂ,E)⟯ N) := by
  classical
  obtain ⟨s, hc, hs⟩ := countable_cover_nhds_of_sigmaCompact (fun x : M => chart_source_mem_nhds E x)
  haveI : Countable s := hc.to_subtype
  let p : s × E → M := fun z => (chartAt E z.1.val).symm z.2
  have hsur : Function.Surjective p := by
    intro x
    have hx : x ∈ ⋃ i ∈ s, (chartAt E i).source := hs ▸ mem_univ x
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    exact ⟨(⟨i, hi⟩, chartAt E i x), (chartAt E i).left_inv hx⟩
  haveI : Small.{0} M := small_of_surjective hsur
  let N := Shrink.{0} M
  let i : M ≃ N := equivShrink M
  letI : TopologicalSpace N := TopologicalSpace.induced i.symm inferInstance
  let e : M ≃ₜ N := (i.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  let lift := fun c : OpenPartialHomeomorph M E => c.lift_openEmbedding e.isOpenEmbedding
  letI : ChartedSpace E N := {
    atlas := lift '' atlas E M
    chartAt := fun z => lift (chartAt E (e.symm z))
    mem_chart_source := by
      intro z
      exact ⟨e.symm z, mem_chart_source E _, e.apply_symm_apply _⟩
    chart_mem_atlas := fun z => mem_image_of_mem lift (chart_mem_atlas E (e.symm z)) }
  haveI : IsManifold 𝓘(ℂ,E) ω N := {
    compatible := by
      rintro _ _ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
      rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact (contDiffGroupoid ω 𝓘(ℂ,E)).compatible hc hd }
  have ch (x : M) : chartAt E (e x) = lift (chartAt E x) := by
    change lift (chartAt E (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have hid (x : M) : ContDiffWithinAt ℂ ω ((chartAt E x) ∘ (chartAt E x).symm)
      (range (id : E → E)) (chartAt E x x) :=
    (contMDiffAt_iff.mp (contMDiff_id (I := 𝓘(ℂ,E)) (n := ω) x)).2
  refine ⟨N, inferInstance, inferInstance, inferInstance, ⟨⟨e.toEquiv, ?_, ?_⟩⟩⟩
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨e.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℂ ω ((chartAt E (e x)) ∘ e ∘ (chartAt E x).symm) _ _
    simpa [ch, lift, Function.comp_def, OpenPartialHomeomorph.lift_openEmbedding_apply,
      e.injective.extend_apply] using hid x
  · intro z
    obtain ⟨x,rfl⟩ := e.surjective z
    apply contMDiffAt_iff.mpr
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℂ ω ((chartAt E (e.symm (e x))) ∘ e.symm ∘ (chartAt E (e x)).symm)
      (range (id : E → E)) (chartAt E (e x) (e x))
    simpa [ch, lift, Function.comp_def, OpenPartialHomeomorph.lift_openEmbedding_apply,
      OpenPartialHomeomorph.lift_openEmbedding_symm] using hid x

/-- Relabel the total space, base and test manifold by biholomorphisms.
Equivariance identifies ranges with the corresponding fibres, while the two
changes of tangent coordinates have invertible derivatives. -/
lemma relabel {n : ℕ} {X X' Y Y' H H' : Type*}
    [TopologicalSpace X] [ChartedSpace (Cn (n+1)) X]
    [TopologicalSpace X'] [ChartedSpace (Cn (n+1)) X']
    [TopologicalSpace H] [ChartedSpace (Cn n) H]
    [TopologicalSpace H'] [ChartedSpace (Cn n) H']
    [TopologicalSpace Y] [TopologicalSpace Y']
    (a : X ≃ₘ^ω⟮𝓘(ℂ,Cn (n+1)), 𝓘(ℂ,Cn (n+1))⟯ X')
    (b : Y ≃ Y') (c : H' ≃ₘ^ω⟮𝓘(ℂ,Cn n), 𝓘(ℂ,Cn n)⟯ H)
    (π : X → Y) (ρ : X' → Y') (hπ : ∀ x, ρ (a x) = b (π x)) (s : Y)
    (hs : s ∈ fiberLocus (n := n) π H) : b s ∈ fiberLocus (n := n) ρ H' := by
  obtain ⟨f,hf,hfi,hdf,hr⟩ := hs
  have ha := a.mdifferentiable (by simp)
  have hc := c.mdifferentiable (by simp)
  refine ⟨a ∘ (f ∘ c), ha.comp (hf.comp hc), a.injective.comp (hfi.comp c.injective), ?_, ?_⟩
  · intro h
    rw [mfderiv_comp h (ha _) ((hf.comp hc) h), mfderiv_comp h (hf _) (hc h)]
    exact (a.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      ((hdf _).comp (c.mfderivToContinuousLinearEquiv (by simp) _).injective)
  · ext x
    constructor
    · rintro ⟨h,rfl⟩
      have hs' : f (c h) ∈ π ⁻¹' {s} := hr ▸ mem_range_self _
      exact (hπ _).trans (congrArg b hs')
    · intro hx
      obtain ⟨u,rfl⟩ := a.surjective x
      have hu : π u = s := b.injective ((hπ _).symm.trans hx)
      obtain ⟨v,rfl⟩ : u ∈ range f := hr.symm ▸ hu
      obtain ⟨h,rfl⟩ := c.surjective v
      exact ⟨h,rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_05707.main := by
  intro h₁ h₂ n X Y H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hp ho hd hsub hY hH
  haveI : CompactSpace X := ⟨by simpa using hp.isCompact_preimage (isCompact_univ : IsCompact (univ : Set Y))⟩
  haveI : Nonempty X := ho.nonempty
  obtain ⟨X',tx,cx,mx,⟨a⟩⟩ := smallModel (Cn (n+1)) X
  obtain ⟨Y',ty,cy,my,⟨b⟩⟩ := smallModel ℂ Y
  obtain ⟨H',th,ch,mh,⟨c⟩⟩ := smallModel (Cn n) H
  let ρ := b ∘ (π ∘ a.symm)
  have ha := a.symm.mdifferentiable (by simp)
  have hb := b.mdifferentiable (by simp)
  have hρ := hb.comp (hd.comp ha)
  have hρsub (x : X') : Function.Surjective (mfderiv 𝓘(ℂ,Cn (n+1)) 𝓘(ℂ) ρ x) := by
    dsimp only [ρ]
    rw [mfderiv_comp x (hb _) ((hd.comp ha) x), mfderiv_comp x (hd _) (ha x)]
    exact (b.mfderivToContinuousLinearEquiv (by simp) _).surjective.comp
      ((hsub _).comp (a.symm.mfderivToContinuousLinearEquiv (by simp) _).surjective)
  have hY' : genusZeroOrOne Y' := by
    rcases hY with h | h
    · exact Or.inl (h.map fun d => b.symm.toHomeomorph.trans d)
    · exact Or.inr (h.map fun d => b.symm.toHomeomorph.trans d)
  have hH' : hyperbolic (n := n) H' := by
    intro f hf z
    exact c.symm.injective (hH (c.symm ∘ f) ((c.symm.mdifferentiable (by simp)).comp hf) z)
  have : T2Space X' := a.symm.toHomeomorph.isEmbedding.t2Space
  have : SecondCountableTopology X' := a.symm.toHomeomorph.secondCountableTopology
  have : T2Space Y' := b.symm.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace Y' := b.toHomeomorph.compactSpace
  have : ConnectedSpace Y' := b.toHomeomorph.surjective.connectedSpace b.continuous
  have : T2Space H' := c.symm.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace H' := c.toHomeomorph.compactSpace
  have : ConnectedSpace H' := c.toHomeomorph.surjective.connectedSpace c.continuous
  have hsmall := combine h₁ h₂ n X' Y' H' ρ
    (b.toHomeomorph.isProperMap.comp (hp.comp a.symm.toHomeomorph.isProperMap))
    (b.surjective.comp (ho.comp a.symm.surjective)) hρ hρsub hY' hH'
  have eqv (s : Y) : s ∈ fiberLocus (n := n) π H ↔ b s ∈ fiberLocus (n := n) ρ H' := by
    constructor
    · exact relabel a b.toEquiv c.symm π ρ (fun x => by simp [ρ]) s
    · intro hs
      have := relabel a.symm b.symm.toEquiv c ρ π (fun x => by simp [ρ]) (b s) hs
      simpa using this
  rcases hsmall with he | hu
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    have h := (eqv s).mp hs
    rw [he] at h
    exact h
  · right
    exact eq_univ_of_forall fun s => (eqv s).mpr (hu ▸ mem_univ _)


end OMA.R_arxiv_2509_05707_R1
