import OMAStatements.S_mo_448318

/-!
Credit: @bigdegenenergy

The smoothly parallelizable case needs no information about the source manifold.
A smooth global tangent framing identifies the tangent bundle with a product.
In the product, split the fiber into two copies of ℝⁿ and rotate by
(u, v) ↦ (-v, u). Conjugation by the framing gives the desired structure.
The remaining transfer problem concerns only targets with no such framing.
-/

namespace OMA.R_mo_448318_R1

open scoped Manifold ContDiff
open OMA.S_mo_448318 (AdmitsAlmostComplexStructure)

/-- A smooth global tangent framing suffices, even without compactness. -/
def H1 : Prop :=
  ∀ (n : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) N] [IsManifold (𝓡 (2 * n)) ∞ N],
    (∃ e : (x : N) → TangentSpace (𝓡 (2 * n)) x ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)),
      ContMDiff (𝓡 (2 * n)).tangent ((𝓡 (2 * n)).prod (𝓡 (2 * n))) ∞
        (fun p : TangentBundle (𝓡 (2 * n)) N => (p.1, e p.1 p.2)) ∧
      ContMDiff ((𝓡 (2 * n)).prod (𝓡 (2 * n))) (𝓡 (2 * n)).tangent ∞
        (fun p : N × EuclideanSpace ℝ (Fin (2 * n)) =>
          (⟨p.1, (e p.1).symm p.2⟩ : TangentBundle (𝓡 (2 * n)) N))) →
    AdmitsAlmostComplexStructure (2 * n) N

/-- The complementary transfer assertion, restricted to targets without a smooth framing. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M N : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) M] [IsManifold (𝓡 (2 * n)) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) N] [IsManifold (𝓡 (2 * n)) ∞ N],
    (¬ ∃ e : (x : N) → TangentSpace (𝓡 (2 * n)) x ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)),
      ContMDiff (𝓡 (2 * n)).tangent ((𝓡 (2 * n)).prod (𝓡 (2 * n))) ∞
        (fun p : TangentBundle (𝓡 (2 * n)) N => (p.1, e p.1 p.2)) ∧
      ContMDiff ((𝓡 (2 * n)).prod (𝓡 (2 * n))) (𝓡 (2 * n)).tangent ∞
        (fun p : N × EuclideanSpace ℝ (Fin (2 * n)) =>
          (⟨p.1, (e p.1).symm p.2⟩ : TangentBundle (𝓡 (2 * n)) N))) →
    Nonempty (M ≃ₜ N) → AdmitsAlmostComplexStructure (2 * n) M →
    AdmitsAlmostComplexStructure (2 * n) N

lemma modelRotation (n : ℕ) :
    ∃ A : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)),
      ∀ v, A (A v) = -v := by
  rw [two_mul]
  let E := EuclideanSpace ℝ (Fin n)
  let s : EuclideanSpace ℝ (Fin (n + n)) ≃L[ℝ] E × E := EuclideanSpace.finAddEquivProd
  let R : E × E →L[ℝ] E × E :=
    (-ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)
  have hR (p : E × E) : R (R p) = -p := by
    rcases p with ⟨u, v⟩
    change (-u, -v) = -(u, v)
    rfl
  refine ⟨s.symm.toContinuousLinearMap.comp (R.comp s.toContinuousLinearMap), ?_⟩
  intro v
  change s.symm (R (s (s.symm (R (s v))))) = -v
  rw [s.apply_symm_apply, hR, map_neg, s.symm_apply_apply]

/-- The framed case, by conjugating the constant model rotation. -/
theorem framedCase : H1 := by
  intro n N _ _ _ h
  rcases h with ⟨e, he, heinv⟩
  rcases modelRotation n with ⟨A, hA⟩
  refine ⟨fun x => (e x).symm.toContinuousLinearMap.comp
    (A.comp (e x).toContinuousLinearMap), ?_, ?_⟩
  · have hprod : ContMDiff ((𝓡 (2 * n)).prod (𝓡 (2 * n)))
        ((𝓡 (2 * n)).prod (𝓡 (2 * n))) ∞
        (fun p : N × EuclideanSpace ℝ (Fin (2 * n)) => (p.1, A p.2)) :=
      contMDiff_fst.prodMk (A.contMDiff.comp contMDiff_snd)
    exact heinv.comp (hprod.comp he)
  · intro x v
    change (e x).symm (A (e x ((e x).symm (A (e x v))))) = -v
    rw [(e x).apply_symm_apply, hA, map_neg, (e x).symm_apply_apply]

theorem main : H1 → H2 → type_of% @OMA.S_mo_448318.main := by
  intro h1 h2 n M N _ _ _ _ _ _ _ _ _ _ _ _ hhome hM
  classical
  by_cases h : ∃ e : (x : N) → TangentSpace (𝓡 (2 * n)) x ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)),
    ContMDiff (𝓡 (2 * n)).tangent ((𝓡 (2 * n)).prod (𝓡 (2 * n))) ∞
      (fun p : TangentBundle (𝓡 (2 * n)) N => (p.1, e p.1 p.2)) ∧
    ContMDiff ((𝓡 (2 * n)).prod (𝓡 (2 * n))) (𝓡 (2 * n)).tangent ∞
      (fun p : N × EuclideanSpace ℝ (Fin (2 * n)) =>
        (⟨p.1, (e p.1).symm p.2⟩ : TangentBundle (𝓡 (2 * n)) N))
  · exact h1 n N h
  · exact h2 n M N h hhome hM

end OMA.R_mo_448318_R1
