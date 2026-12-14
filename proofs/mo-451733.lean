import OMAStatements.S_mo_451733
import Mathlib

namespace OMA.W2690

open Polynomial IntermediateField

theorem cnt_eq {K L : Type} [Field K] [Field L] [Algebra K L] (f : K[X]) (hf : f ≠ 0)
    (E : IntermediateField K L) [DecidableEq L] [DecidablePred (· ∈ E)] :
    ((f.map (algebraMap K L)).roots.toFinset.filter (· ∈ E)).card =
      Nat.card {y : E // aeval y f = 0} := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨⟨x.1, (Finset.mem_filter.1 x.2).2⟩, ?_⟩
      invFun := fun y => ⟨y.1.1, ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · have h := (Finset.mem_filter.1 x.2).1
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hf), IsRoot.def,
      eval_map_algebraMap] at h
    apply (algebraMap E L).injective
    rw [map_zero, ← aeval_algebraMap_apply]
    exact h
  · rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hf),
      IsRoot.def, eval_map_algebraMap]
    refine ⟨?_, y.1.2⟩
    have := congrArg (algebraMap E L) y.2
    rw [← aeval_algebraMap_apply] at this
    simpa using this

theorem card_iso {K L : Type} [Field K] [Field L] [Algebra K L] (f : K[X])
    (E E' : IntermediateField K L) (e : E ≃ₐ[K] E') :
    Nat.card {y : E // aeval y f = 0} = Nat.card {y : E' // aeval y f = 0} := by
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv ?_
  intro y
  change _ ↔ aeval (e y) f = 0
  rw [aeval_algEquiv, AlgHom.comp_apply]
  simp

theorem card_aut {K L : Type} [Field K] [Field L] [Algebra K L] (f : K[X]) (hirr : Irreducible f)
    (α : L) (hα : aeval α f = 0) :
    Nat.card {y : K⟮α⟯ // aeval y f = 0} = Nat.card (K⟮α⟯ ≃ₐ[K] K⟮α⟯) := by
  have hint : IsIntegral K α := IsAlgebraic.isIntegral (show IsAlgebraic K α from ⟨f, hirr.ne_zero, hα⟩)
  have hmin := minpoly.eq_of_irreducible hirr hα
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hirr.ne_zero
  have := adjoin.finiteDimensional hint
  let pb := adjoin.powerBasis hint
  apply Nat.card_congr
  refine Equiv.trans ?_ (Algebra.IsAlgebraic.algEquivEquivAlgHom K K⟮α⟯).toEquiv.symm
  refine Equiv.trans ?_ pb.liftEquiv'.symm
  refine Equiv.subtypeEquivRight ?_
  intro y
  rw [mem_aroots, adjoin.powerBasis_gen, minpoly_gen, ← hmin, aeval_mul, aeval_C]
  constructor
  · intro h
    refine ⟨?_, by rw [h, zero_mul]⟩
    exact mul_ne_zero hirr.ne_zero (by simpa using hlc)
  · rintro ⟨-, h⟩
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · simp [hlc] at h

theorem card_aut_dvd {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] :
    Nat.card (E ≃ₐ[K] E) ∣ Module.finrank K E := by
  let F := IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))
  have h1 := IntermediateField.finrank_fixedField_eq_card (⊤ : Subgroup (E ≃ₐ[K] E))
  rw [← Module.finrank_mul_finrank K F E, h1, Subgroup.card_top]
  exact Dvd.intro_left _ rfl

end OMA.W2690

theorem OMA.solution : type_of% @OMA.S_mo_451733.main := by
  intro K L _ _ _ f hirr _ _
  have hf : f ≠ 0 := hirr.ne_zero
  have hroot : ∀ α : L, α ∈ (f.map (algebraMap K L)).roots → Polynomial.aeval α f = 0 := by
    intro α h
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hf), Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap] at h
    exact h
  have key : ∀ α : L, α ∈ (f.map (algebraMap K L)).roots →
      OMA.S_mo_451733.rootQuantum K L f α =
        Nat.card (IntermediateField.adjoin K ({α} : Set L) ≃ₐ[K]
          IntermediateField.adjoin K ({α} : Set L)) := by
    intro α h
    unfold OMA.S_mo_451733.rootQuantum
    rw [OMA.W2690.cnt_eq f hf, OMA.W2690.card_aut f hirr α (hroot α h)]
  have hint : ∀ α : L, α ∈ (f.map (algebraMap K L)).roots → IsIntegral K α := fun α h =>
    IsAlgebraic.isIntegral (show IsAlgebraic K α from ⟨f, hf, hroot α h⟩)
  refine ⟨fun α β hα hβ => ?_, fun α hα => ?_⟩
  · rw [key α hα, key β hβ]
    have hm : minpoly K α = minpoly K β := by
      rw [← minpoly.eq_of_irreducible hirr (hroot α hα),
        ← minpoly.eq_of_irreducible hirr (hroot β hβ)]
    let e := (IntermediateField.adjoin.powerBasis (hint α hα)).equivOfMinpoly
      (IntermediateField.adjoin.powerBasis (hint β hβ)) (by
        simp only [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hm])
    exact Nat.card_congr (AlgEquiv.autCongr e).toEquiv
  · rw [key α hα]
    have := IntermediateField.adjoin.finiteDimensional (hint α hα)
    have h1 := OMA.W2690.card_aut_dvd (K := K) (E := IntermediateField.adjoin K ({α} : Set L))
    rw [IntermediateField.adjoin.finrank (hint α hα),
      ← minpoly.eq_of_irreducible hirr (hroot α hα),
      Polynomial.natDegree_mul_C (by simpa using hirr.ne_zero)] at h1
    exact h1
