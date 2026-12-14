import Mathlib

/-! # Atlas of finite groups, Character table of automorphism group of sporadic group
Source: https://mathoverflow.net/questions/265818

For an ATLAS extension `E = G.2` the extra block gives the classes in the outer coset, not all the columns for `E`. The other columns are obtained from classes in `G` (with fusion). In particular a class of order three such as 3A is necessarily among the latter: it is a class for the extension without being a column in the extra block. This distinction applies regardless of which even-order outer classes (e.g. 2C and 12A) are under consideration.
-/
namespace OMA.S_mo_265818

/-- The extra columns, indexed by extension classes represented outside the subgroup. -/
def outerColumns {E : Type*} [Group E] (G : Subgroup E) : Set (ConjClasses E) :=
  ConjClasses.mk '' (G : Set E)ᶜ

theorem main : ∀ (E : Type*) [Group E] [Finite E] (G : Subgroup E), G.index = 2 →
    outerColumns G = (Set.range (ConjClasses.map G.subtype))ᶜ ∧
    ∀ x : E, Odd (orderOf x) →
      ConjClasses.mk x ∈ Set.range (ConjClasses.map G.subtype) ∧
      ConjClasses.mk x ∉ outerColumns G := by
  sorry

end OMA.S_mo_265818
