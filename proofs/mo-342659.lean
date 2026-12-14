import OMAStatements.S_mo_342659
import Mathlib
open CategoryTheory Opposite OMA.S_mo_342659
private def pull (K : Type) [Field K] : FintypeCatᵒᵖ ⥤ Powers K where
  obj X := X.unop
  map f := InducedCategory.homMk (AlgCat.ofHom (AlgHom.pi (fun j => Pi.evalAlgHom K _ (f.unop j))))
private theorem eval_exists {K X : Type} [Field K] [Fintype X] (h : (X → K) →ₐ[K] K) : ∃ x, ∀ a, h a = a x := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, h (Pi.single i 1) ≠ 0 := by
    by_contra! hz
    simpa [hz] using congrArg h (Finset.univ_sum_single (1 : X → K))
  exact ⟨i, fun a => by simpa [hi] using congrArg h (show a * Pi.single i 1 =
    algebraMap K _ (a i) * Pi.single i 1 by ext j; by_cases hj : j = i <;> simp [hj])⟩

private noncomputable def equivP (K : Type) [Field K] : FintypeCatᵒᵖ ≌ Powers K := by
  classical
  let F := pull K
  haveI : F.Full := ⟨by
    intro X Y h
    let g := h.hom.hom
    letI : Fintype (F.obj X).obj := FintypeCat.fintype
    have hh (j : (F.obj Y).obj) := eval_exists ((Pi.evalAlgHom K _ j).comp g)
    refine ⟨(FintypeCat.homMk (fun j => (hh j).choose)).op, ?_⟩
    apply InducedCategory.hom_ext
    ext a j
    exact ((hh j).choose_spec a).symm⟩
  haveI : F.Faithful := ⟨by
    intro X Y f g e
    apply Quiver.Hom.unop_inj
    ext j
    have he := congrArg (fun t => t.hom.hom (fun i => if i = f.unop j then (1 : K) else 0) j) e
    change (if f.unop j = f.unop j then (1 : K) else 0) = (if g.unop j = f.unop j then 1 else 0) at he
    by_contra hn
    simp [Ne.symm hn] at he⟩
  haveI : F.EssSurj := ⟨fun X => ⟨op X, ⟨Iso.refl _⟩⟩⟩
  letI : F.IsEquivalence := Functor.IsEquivalence.mk
  exact F.asEquivalence
theorem OMA.solution : type_of% @OMA.S_mo_342659.main := by
  exact ⟨(equivP ℚ).symm.trans (equivP (ZMod 3))⟩
