import OMAStatements.S_mo_502111
import Mathlib

/-!
Part 1: if `L` is faithful, every unit component `X ⟶ R (L X)` is mono. Conversely a mono
`f : X ⟶ R Y` factors as the unit followed by `R` of its adjunct, so the unit is mono, and then
`L` is faithful. Part 2: the indiscrete-topology functor is right adjoint to the forgetful functor
with identity counit, hence fully faithful; the forgetful functor is not full, since the identity of
`Bool` is not continuous from the indiscrete to the discrete topology.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_502111.main := by
  refine ⟨?_, ?_⟩
  · intro C D _ _ L R adj _ _
    constructor
    · intro _ X
      exact ⟨L.obj X, adj.unit.app X, adj.unit_mono_of_L_faithful X⟩
    · intro hX
      have hmono : ∀ X : C, Mono (adj.unit.app X) := by
        intro X
        obtain ⟨Y, f, hf⟩ := hX X
        have h1 : adj.homEquiv X Y ((adj.homEquiv X Y).symm f) =
            adj.unit.app X ≫ R.map ((adj.homEquiv X Y).symm f) := by
          rw [Adjunction.homEquiv_unit]
        rw [Equiv.apply_symm_apply] at h1
        have hfac : adj.unit.app X ≫ R.map ((adj.homEquiv X Y).symm f) = f := h1.symm
        exact mono_of_mono_fac hfac
      exact adj.faithful_L_of_mono_unit_app
  · have hfull : TopCat.trivial.{0}.Full := by
      constructor
      intro X Y φ
      exact ⟨TypeCat.ofHom (fun x => φ x), TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)⟩
    have hfaith : TopCat.trivial.{0}.Faithful := by
      constructor
      intro X Y f g h
      ext x
      exact ConcreteCategory.congr_hom h x
    refine ⟨TopCat.trivial, ⟨TopCat.adj₂⟩, inferInstance, hfull, hfaith, ?_⟩
    intro _
    let idf : (forget TopCat.{0}).obj (TopCat.trivial.obj Bool) ⟶
        (forget TopCat.{0}).obj (TopCat.discrete.obj Bool) := TypeCat.ofHom (fun b : Bool => b)
    obtain ⟨φ, hφ⟩ := (forget TopCat.{0}).map_surjective idf
    have hx : ∀ x : Bool, φ.hom x = x := fun x => ConcreteCategory.congr_hom hφ x
    have h := φ.hom.continuous.isOpen_preimage ({true} : Set Bool) (isOpen_discrete _)
    rcases (TopologicalSpace.isOpen_top_iff _).mp h with h0 | h0
    · have ht : φ.hom true ∈ ({true} : Set Bool) := by
        rw [hx]
        exact Set.mem_singleton true
      exact Set.eq_empty_iff_forall_notMem.mp h0 true ht
    · have hf : φ.hom false ∈ ({true} : Set Bool) := Set.eq_univ_iff_forall.mp h0 false
      rw [hx] at hf
      exact Bool.false_ne_true hf
