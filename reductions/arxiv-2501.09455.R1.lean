import OMAStatements.S_arxiv_2501_09455

/-!
# Reduction of arXiv:2501.09455 (Conjecture 4.2 of Agostini, Medini, and Zdomskyy)

Credit: @bigdegenenergy

Conjecture 4.2 of Agostini, Medini, and Zdomskyy asks whether every separable metrizable Baire
countable dense homogeneous (CDH) topological group with no isolated points contains a topological
copy of the Cantor space `ℕ → Bool`.

We reduce this universe-polymorphic conjecture to two concrete (`Type 0`) hypotheses by first
using Urysohn's embedding into `ℕ →ᵇ ℝ` to show that every separable metrizable topological group
is essentially `Type 0`-small (`Small.{0}`), and then splitting by topological completeness and
the identity path-component:

* `H1` (classical / special case, provable in ZFC without `BaireSpace` or CDH):
  Every separable metrizable topological group `G : Type` with no isolated points that is either
  completely metrizable (hence Polish) or has a nontrivial identity path-component
  `(pathComponent (1 : G)).Nontrivial` (which includes all path-connected groups as well as any
  product or extension containing a nonconstant continuous path) embeds `ℕ → Bool`.
* `H2` (complementary open case):
  Every separable metrizable Baire CDH topological group `G : Type` with no isolated points that
  is not completely metrizable and is totally path-disconnected (`∀ x y : G, Joined x y → x = y`,
  deduced from `¬ (pathComponent (1 : G)).Nontrivial` via left-translation of paths in `G`)
  embeds `ℕ → Bool`.
-/

namespace OMA.R_arxiv_2501_09455_R1

open TopologicalSpace

/-- Special case: every separable metrizable topological group in `Type` with no isolated points
that is either completely metrizable (Polish) or has a nontrivial identity path-component contains
a topological copy of the Cantor space `ℕ → Bool`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] [SeparableSpace G],
    (∀ x : G, ¬ IsOpen ({x} : Set G)) →
    (IsCompletelyMetrizableSpace G ∨ (pathComponent (1 : G)).Nontrivial) →
    ∃ f : (ℕ → Bool) → G, Topology.IsEmbedding f

/-- Complementary open case: every non-Polish, totally path-disconnected, separable metrizable
Baire countable dense homogeneous topological group in `Type` with no isolated points contains a
topological copy of the Cantor space `ℕ → Bool`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] [SeparableSpace G] [BaireSpace G],
    (∀ x : G, ¬ IsOpen ({x} : Set G)) →
    (∀ D E : Set G, D.Countable → E.Countable → Dense D → Dense E →
      ∃ h : G ≃ₜ G, h '' D = E) →
    ¬ IsCompletelyMetrizableSpace G →
    (∀ x y : G, Joined x y → x = y) →
    ∃ f : (ℕ → Bool) → G, Topology.IsEmbedding f

/-- Every separable metrizable space embeds into `ℕ →ᵇ ℝ` by Urysohn's metrization theorem and is
therefore `Type 0`-small. -/
lemma small_of_separable_metrizable (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] :
    Small.{0} X := by
  let : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have : (uniformity X).IsCountablyGenerated :=
    pseudoMetrizableSpaceUniformity_countably_generated X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨ι, hι⟩ := exists_embedding_l_infty (X := X)
  exact small_of_injective hι.injective

/-- In a topological group whose identity path-component is not nontrivial, left-translation of
paths forces every pair of path-joined points to coincide. -/
lemma eq_of_joined_of_not_nontrivial_pathComponent_one {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (hTriv : ¬ (pathComponent (1 : G)).Nontrivial) {x y : G} (hxy : Joined x y) :
    x = y := by
  rcases hxy with ⟨γ⟩
  have hJoined1 : Joined (1 : G) (x⁻¹ * y) := by
    refine ⟨{
      toFun := fun t => x⁻¹ * γ t
      continuous_toFun := continuous_const.mul γ.continuous
      source' := by simp
      target' := by simp
    }⟩
  have hmem : x⁻¹ * y ∈ pathComponent (1 : G) := mem_pathComponent_iff.mpr hJoined1
  have hone : (1 : G) ∈ pathComponent (1 : G) := mem_pathComponent_iff.mpr (Joined.refl 1)
  by_contra hne
  apply hTriv
  refine ⟨x⁻¹ * y, hmem, 1, hone, ?_⟩
  intro hEq
  exact hne (inv_mul_eq_one.mp hEq)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_09455.main := by
  intro h1 h2 G _ _ _ _ _ _ hNoIso hCDH
  have : Small.{0} G := small_of_separable_metrizable G
  let e : G ≃ₜ Shrink.{0} G := Shrink.homeomorph G
  let me : Shrink.{0} G ≃ₜ* G :=
    { Shrink.mulEquiv with
      continuous_toFun := e.symm.continuous
      continuous_invFun := e.continuous }
  have : IsTopologicalGroup (Shrink.{0} G) := me.isTopologicalGroup
  have : MetrizableSpace (Shrink.{0} G) := e.symm.isEmbedding.metrizableSpace
  have : SeparableSpace (Shrink.{0} G) := e.symm.isOpenEmbedding.separableSpace
  have : BaireSpace (Shrink.{0} G) := e.baireSpace
  have hNoIso₀ : ∀ y : Shrink.{0} G, ¬ IsOpen ({y} : Set (Shrink.{0} G)) := by
    intro y hy
    apply hNoIso (e.symm y)
    have hpre : e ⁻¹' ({y} : Set (Shrink.{0} G)) = {e.symm y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact e.toEquiv.apply_eq_iff_eq_symm_apply
    rw [← hpre]
    exact hy.preimage e.continuous
  by_cases hSpecial :
      IsCompletelyMetrizableSpace (Shrink.{0} G) ∨
        (pathComponent (1 : Shrink.{0} G)).Nontrivial
  · obtain ⟨f, hf⟩ := h1 (Shrink.{0} G) hNoIso₀ hSpecial
    exact ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf⟩
  · rcases not_or.mp hSpecial with ⟨hNotComp, hNotNontriv⟩
    have hCDH₀ : ∀ D E : Set (Shrink.{0} G), D.Countable → E.Countable → Dense D → Dense E →
        ∃ h : Shrink.{0} G ≃ₜ Shrink.{0} G, h '' D = E := by
      intro D E hDc hEc hDd hEd
      have hDc' : (e.symm '' D).Countable := hDc.image e.symm
      have hEc' : (e.symm '' E).Countable := hEc.image e.symm
      have hDd' : Dense (e.symm '' D) :=
        e.symm.surjective.denseRange.dense_image e.symm.continuous hDd
      have hEd' : Dense (e.symm '' E) :=
        e.symm.surjective.denseRange.dense_image e.symm.continuous hEd
      obtain ⟨φ, hφ⟩ := hCDH (e.symm '' D) (e.symm '' E) hDc' hEc' hDd' hEd'
      refine ⟨(e.symm.trans φ).trans e, ?_⟩
      ext y
      simp only [Homeomorph.trans_apply, Set.mem_image]
      constructor
      · rintro ⟨x, hxD, rfl⟩
        have hx' : φ (e.symm x) ∈ e.symm '' E := by
          rw [← hφ]
          exact ⟨e.symm x, ⟨x, hxD, rfl⟩, rfl⟩
        rcases hx' with ⟨z, hzE, hzEq⟩
        have hzy : z = e (φ (e.symm x)) := by
          simpa using congrArg e hzEq
        exact hzy ▸ hzE
      · intro hyE
        have hy' : e.symm y ∈ φ '' (e.symm '' D) := by
          rw [hφ]
          exact ⟨y, hyE, rfl⟩
        rcases hy' with ⟨_, ⟨x, hxD, rfl⟩, hxEq⟩
        refine ⟨x, hxD, ?_⟩
        simpa using congrArg e hxEq
    have hTrivPaths : ∀ x y : Shrink.{0} G, Joined x y → x = y :=
      fun _ _ hxy => eq_of_joined_of_not_nontrivial_pathComponent_one hNotNontriv hxy
    obtain ⟨f, hf⟩ := h2 (Shrink.{0} G) hNoIso₀ hCDH₀ hNotComp hTrivPaths
    exact ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf⟩

end OMA.R_arxiv_2501_09455_R1
