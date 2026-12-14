import OMAStatements.S_mo_390611
import Mathlib
open CategoryTheory OMA.S_mo_390611
universe u
theorem OMA.solution : type_of% @OMA.S_mo_390611.main := by
  intro F I S s h
  let ev (α : F ⟶ forget CommRingCat) := fun i => α.app (S i) (s i)
  apply small_of_injective (f := ev)
  intro α β he
  ext R x
  by_contra hn
  obtain ⟨T, f, hf, i, g, hg⟩ := h R x _ _ hn
  apply hf
  have nat (γ : F ⟶ forget CommRingCat) {A B : CommRingCat} (k : A ⟶ B) (z : F.obj A) :
      γ.app B (F.map k z) = k (γ.app A z) := ConcreteCategory.congr_hom (γ.naturality k) z
  have eqi : α.app (S i) (s i) = β.app (S i) (s i) := congrFun he i
  calc
    _ = α.app T (F.map f x) := (nat α f x).symm
    _ = α.app T (F.map g (s i)) := congrArg _ hg
    _ = g (α.app (S i) (s i)) := nat α g (s i)
    _ = g (β.app (S i) (s i)) := congrArg _ eqi
    _ = β.app T (F.map g (s i)) := (nat β g (s i)).symm
    _ = β.app T (F.map f x) := congrArg _ hg.symm
    _ = _ := nat β f x
