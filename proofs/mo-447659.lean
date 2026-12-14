import OMAStatements.S_mo_447659
import Mathlib

open OMA.S_mo_447659

namespace OMA.P_mo_447659

theorem cocone_eq {I : SmallCat} {M : ModelCat} {D : Diag I M}
    {Z : M.C.Obj} (a b : Cocone I M D Z) (h : a.leg = b.leg) : a = b := by
  cases a
  cases b
  cases h
  rfl

abbrev one : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := rfl

abbrev two : SmallCat where
  Obj := Bool
  Hom x y := PLift (x = false ∨ y = true)
  id x := ⟨by cases x <;> simp⟩
  comp g f := ⟨by
    obtain ⟨hg⟩ := g
    obtain ⟨hf⟩ := f
    rcases hf with hf | hf
    · exact Or.inl hf
    · rcases hg with hg | hg
      · simp_all
      · exact Or.inr hg⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := rfl

instance (x y : two.Obj) : Subsingleton (two.Hom x y) :=
  inferInstanceAs (Subsingleton (PLift (x = false ∨ y = true)))

def L : CatFunctor two one where
  obj _ := ()
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

def F : CatFunctor one two where
  obj _ := true
  map _ := two.id true
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

def adj : CatAdjunction L F where
  unit _ := ⟨Or.inr rfl⟩
  counit _ := ()
  unit_nat _ := Subsingleton.elim _ _
  counit_nat _ := Subsingleton.elim _ _
  triangle_right _ := Subsingleton.elim _ _
  triangle_left _ := rfl

abbrev M : ModelCat where
  C := two
  W {X Y} _ := X = Y
  Cof _ := True
  Fib _ := True
  W_id _ := rfl
  W_comp _ _ hg hf := hf.trans hg
  Fib_id _ := trivial

abbrev left (A : Diag one M) : Diag two M where
  obj x := if x = true then A.obj () else false
  map {x y} f := by
    change PLift ((if x = true then A.obj () else false) = false ∨
      (if y = true then A.obj () else false) = true)
    cases x <;> cases y
    · exact ⟨Or.inl rfl⟩
    · exact ⟨Or.inl rfl⟩
    · exact False.elim (by simpa using f.down)
    · cases A.obj () <;> exact ⟨by simp⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem nat_eq {I : SmallCat} (A B : Diag I M) (a b : DiagNat A B) : a = b := by
  have h : a.app = b.app := funext fun i => Subsingleton.elim _ _
  cases a
  cases b
  cases h
  rfl

def homEquiv (A : Diag one M) (D : Diag two M) :
    DiagNat (left A) D ≃ DiagNat A (pullback F D) where
  toFun a :=
    { app := fun i => by cases i; exact a.app true
      naturality := fun _ => Subsingleton.elim _ _ }
  invFun b :=
    { app := fun i => by
        cases i
        · exact ⟨Or.inl rfl⟩
        · exact b.app ()
      naturality := fun _ => Subsingleton.elim _ _ }
  left_inv _ := nat_eq _ _ _ _
  right_inv _ := nat_eq _ _ _ _

def D : Diag two M where
  obj _ := true
  map _ := two.id true
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

end OMA.P_mo_447659

open OMA.P_mo_447659

theorem OMA.solution : type_of% @OMA.S_mo_447659.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I J M F D₁ D₂ α
    exact ⟨fun h i => h (F.obj i), fun h =>
      ⟨fun i => h.1 (F.obj i), fun i => h.2 (F.obj i)⟩⟩
  · intro I J M L F adj
    refine ⟨?_, ?_, ?_⟩
    · intro D Z
      constructor
      · intro c
        apply cocone_eq
        funext j
        exact c.comm (adj.unit j)
      · intro d
        apply cocone_eq
        funext i
        change M.C.comp (d.leg (L.obj (F.obj i))) (D.map (adj.unit (F.obj i))) = d.leg i
        have h := d.comm (adj.counit i)
        change M.C.comp (d.leg i) (D.map (F.map (adj.counit i))) = d.leg (L.obj (F.obj i)) at h
        erw [← h, M.C.comp_assoc, ← D.map_comp, adj.triangle_right, D.map_id, M.C.comp_id]
    · exact fun D h j => h (adj.unit j)
    · exact fun E h i => h (adj.counit i)
  · refine ⟨one, two, L, F, adj, M, left, homEquiv, D, ?_, ?_, ?_⟩
    · intro i j u
      rfl
    · intro j
      rfl
    · intro h
      have h0 := h false
      change false = true at h0
      cases h0
