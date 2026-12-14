import OMAStatements.S_mo_403116
import Mathlib

/-! Relate vanishing of cohomology to surjectivity onto cocycles. -/

-- Source: statements/mo-403116.lean
namespace OMA.R_mo_403116_R2

open groupCohomology CategoryTheory

private def Fills (G : Type) [Group G] (n : ℕ) : Prop :=
  Function.Surjective (toCocycles (Rep.trivial (ZMod 2) G (ZMod 2)) (n-1) n)

private lemma vanishes (G : Type) [Group G] (n : ℕ) (h : Fills G n) :
    Subsingleton (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) n) := by
  let A := Rep.trivial (ZMod 2) G (ZMod 2)
  have zero (z : groupCohomology A n) : z = 0 := by
    refine groupCohomology_induction_on (C := fun t => t = 0) z ?_
    intro x
    obtain ⟨y, rfl⟩ := h x
    have eq : toCocycles A (n-1) n ≫ groupCohomology.π A n = 0 :=
      HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) (n-1) n
    exact ConcreteCategory.congr_hom eq y
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

/-- Search for a group by the surjectivity of its cochain maps into cycles. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G),
    ¬ Fills G 2 ∧ Fills G 4 ∧ Fills G 5 ∧ Fills G 6

/-- Exactness at degree-two cocycles, independent of the group search. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    let A := Rep.trivial (ZMod 2) G (ZMod 2)
    ∀ x : cocycles A 2, groupCohomology.π A 2 x = 0 →
      ∃ y, toCocycles A 1 2 y = x

theorem main : H1 → H2 → type_of% @OMA.S_mo_403116.main := by
  rintro ⟨G, inst, fin, miss, h4, h5, h6⟩ lift
  refine ⟨G, inst, fin, ?_, vanishes G 4 h4, vanishes G 5 h5, vanishes G 6 h6⟩
  let A := Rep.trivial (ZMod 2) G (ZMod 2)
  rcases subsingleton_or_nontrivial (groupCohomology A 2) with sub | nontriv
  · exact False.elim (miss fun x => lift G x (sub.elim _ _))
  · exact nontriv

end OMA.R_mo_403116_R2
