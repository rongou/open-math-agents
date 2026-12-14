import OMAStatements.S_mo_280295
import Mathlib
-- Credit: @pankajarm

open scoped Manifold ContDiff
open Topology Function

namespace OMA.X280295

theorem graphPart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (M B : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [TopologicalSpace B] [ChartedSpace G B]
    (k : ℕ) (e : M → EuclideanSpace ℝ (Fin k))
    (he : ContMDiff I (𝓡 k) ∞ e) (hemb : IsEmbedding e)
    (hinj : ∀ x, Injective (mfderiv I (𝓡 k) e x))
    (p : M → B) (hp : ContMDiff I J ∞ p) :
    ∃ L : M → B × EuclideanSpace ℝ (Fin k),
      Prod.fst ∘ L = p ∧ Prod.snd ∘ L = e ∧
      ContMDiff I (J.prod (𝓡 k)) ∞ L ∧ IsEmbedding L ∧
      ∀ x, Injective (mfderiv I (J.prod (𝓡 k)) L x) := by
  refine ⟨fun x => (p x, e x), rfl, rfl, hp.prodMk he, ?_, ?_⟩
  · exact IsEmbedding.of_comp (hp.continuous.prodMk he.continuous) continuous_snd hemb
  · intro x
    rw [mfderiv_prodMk (hp.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))]
    intro v w hvw
    apply hinj x
    have := congrArg Prod.snd hvw
    exact this


theorem padMap (N0 k : ℕ) (hk : N0 + 1 ≤ k) :
    ∃ Φ : (EuclideanSpace ℝ (Fin N0) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k), Injective Φ := by
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin N0) × ℝ) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    simp [Module.finrank_prod]
    omega
  obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap).1 hr
  exact ⟨LinearMap.toContinuousLinearMap f, hf⟩

theorem cylEmb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (N0 : ℕ) (e0 : M → EuclideanSpace ℝ (Fin N0))
    (he : ContMDiff I (𝓡 N0) ∞ e0) (hemb : IsEmbedding e0)
    (hinj : ∀ x, Injective (mfderiv I (𝓡 N0) e0 x)) (k : ℕ) (hk : N0 + 1 ≤ k) :
    ∃ e : M × ℝ → EuclideanSpace ℝ (Fin k),
        ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 k) ∞ e ∧ IsEmbedding e ∧
        (∀ x, Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (𝓡 k) e x)) := by
  obtain ⟨Φ, hΦ⟩ := padMap N0 k hk
  set Φ1 := Φ.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N0)) ℝ)
  set Φ2 := Φ.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin N0)) ℝ)
  have hsplit : ∀ u t, Φ (u, t) = Φ1 u + Φ2 t := by
    intro u t
    simp only [Φ1, Φ2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hfun : (fun x : M × ℝ => Φ (e0 x.1, x.2)) =
        ⇑Φ1 ∘ e0 ∘ Prod.fst + ⇑Φ2 ∘ Prod.snd := by
    funext x; simp [hsplit]
  refine ⟨fun x => Φ (e0 x.1, x.2), ?_, ?_, ?_⟩
  · rw [hfun]
    exact (Φ1.contMDiff.comp (he.comp contMDiff_fst)).add (Φ2.contMDiff.comp contMDiff_snd)
  · have h1 : IsClosedEmbedding Φ := by
      exact LinearMap.isClosedEmbedding_of_injective (f := Φ.toLinearMap)
        (LinearMap.ker_eq_bot.2 hΦ)
    exact h1.isEmbedding.comp (hemb.prodMap IsEmbedding.id)
  · intro x
    have hA : HasMFDerivAt I (𝓡 N0) e0 x.1 (mfderiv I (𝓡 N0) e0 x.1) :=
      (he.mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 := (Φ1.hasMFDerivAt (x := e0 x.1)).comp x (hA.comp x (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) x))
    have h2 := (Φ2.hasMFDerivAt (x := x.2)).comp x (hasMFDerivAt_snd (I := I)
      (I' := 𝓘(ℝ, ℝ)) x)
    have h := h1.add h2
    rw [hfun]
    rw [h.mfderiv]
    intro v w hvw
    have hvw' : Φ (mfderiv I (𝓡 N0) e0 x.1 v.1, v.2) =
        Φ (mfderiv I (𝓡 N0) e0 x.1 w.1, w.2) := by
      refine (hsplit _ _).trans (Eq.trans ?_ (hsplit _ _).symm)
      exact hvw
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hΦ hvw')
    exact Prod.ext (hinj _ e1) e2

end OMA.X280295

theorem OMA.solution : type_of% @OMA.S_mo_280295.main := by
  intro E F _ _ _ _ _ H G _ _ I J M B _ _ _ _ _ _
  refine ⟨fun k e he hemb hinj p hp => OMA.X280295.graphPart I J M B k e he hemb hinj p hp, ?_⟩
  intro hc d
  obtain ⟨N0, e0, he0, hemb0, hinj0⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  refine ⟨N0 + 1, fun n hn => ?_⟩
  intro k K
  have hk : N0 + 1 ≤ k := by
    show N0 + 1 ≤ d - 1 + n
    omega
  obtain ⟨e, he, hemb, hinj⟩ := OMA.X280295.cylEmb I M N0 e0 he0 hemb0.isEmbedding hinj0 k hk
  exact ⟨e, he, hemb, hinj, fun p hp =>
    OMA.X280295.graphPart K J (M × ℝ) B k e he hemb hinj p hp⟩
