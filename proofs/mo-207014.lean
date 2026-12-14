import OMAStatements.S_mo_207014
import Mathlib
open CategoryTheory OMA.S_mo_207014
noncomputable section
private abbrev shift (α : Type) [Preorder α] (s : α →o α) : E := ⟨α, s.monotone.functor⟩
private abbrev N := shift ℕ ⟨Nat.succ, fun _ _ h => Nat.succ_le_succ h⟩
private abbrev Z := shift ℤ ⟨fun x => x+1, fun _ _ h => add_le_add_left h _⟩
private def inc : Map N Z := ⟨(⟨Int.ofNat, fun _ _ h => Int.ofNat_le.mpr h⟩ : ℕ →o ℤ).monotone.functor, CategoryTheory.Functor.ext (fun _ => rfl) (by intros; apply Subsingleton.elim)⟩
private theorem zg (b) : Good b Z := by
  let p := (⟨fun x => x-1, fun _ _ h => sub_le_sub_right h _⟩ : ℤ →o ℤ)
  refine ⟨p.monotone.functor,p.monotone.functor,⟨?_⟩,⟨?_⟩,fun _ => rfl⟩
  · exact GaloisConnection.adjunction (show GaloisConnection p (fun x : ℤ => x+1) from fun x y => by change x-1 ≤ y ↔ x ≤ y+1; omega)
  · exact GaloisConnection.adjunction (show GaloisConnection (fun x : ℤ => x+1) p from fun x y => by change x+1 ≤ y ↔ x ≤ y-1; omega)
-- An indiscrete test category records whether two object maps agree.
private structure Tag where
  val : ℤ
private instance : Preorder Tag where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
private def t (a : Tag) : Tag := ⟨min (a.val+1) 0⟩
private abbrev T := shift Tag ⟨t, fun _ _ _ => trivial⟩
private theorem tg (b) : Good b T := by
  refine ⟨T.S,T.S,⟨?_⟩,⟨?_⟩,fun _ => rfl⟩ <;> exact GaloisConnection.adjunction (show GaloisConnection t t from fun _ _ => Iff.rfl)
private def q (k : Bool) : Map Z T := by
  let f : ℤ →o Tag := ⟨fun x => ⟨if k then min x 0 else 0⟩, fun _ _ _ => trivial⟩
  refine ⟨f.monotone.functor, CategoryTheory.Functor.ext (fun x => ?_) (by intros; apply Subsingleton.elim)⟩
  change Tag.mk _ = Tag.mk _
  congr 1
  change (if k then min (x+1) 0 else 0) = min ((if k then min x 0 else 0)+1) 0
  cases k <;> simp <;> omega
private def compM {A B C : E} (f : Map A B) (g : Map B C) : Map A C := ⟨f.f ⋙ g.f, by rw [← Functor.assoc, f.comm, Functor.assoc, g.comm]; rfl⟩
private theorem obstruction (b) : ¬ Reflects b := by
  intro h
  obtain ⟨R,hr,i,u⟩ := h N
  obtain ⟨g,hg,_⟩ := u Z (zg b) inc
  have eqn : inc.f ⋙ (q true).f = inc.f ⋙ (q false).f := by
    refine CategoryTheory.Functor.ext ?_ (by intros; apply Subsingleton.elim)
    intro x
    change Tag.mk (min (x : ℤ) 0) = Tag.mk 0
    congr 1 <;> omega
  obtain ⟨w,_,hw⟩ := u T (tg b) (compM inc (q false))
  have e (k) : compM g (q k) = w := by
    apply hw
    change (i.f ⋙ g.f) ⋙ (q k).f = inc.f ⋙ (q false).f
    rw [hg]; cases k <;> first | rfl | exact eqn
  have nonneg (x : R.C) : 0 ≤ (g.f.obj x : ℤ) := by
    have a := congrArg (fun m : Map R T => (m.f.obj x : Tag).val) ((e true).trans (e false).symm)
    change min (g.f.obj x : ℤ) 0 = 0 at a
    exact (min_eq_right_iff.mp a)
  obtain ⟨_,G,_,⟨adj⟩,_⟩ := hr
  let x := i.f.obj (0 : ℕ)
  have v := leOfHom (g.f.map (adj.counit.app x))
  have c := Functor.congr_obj g.comm (G.obj x)
  have d := Functor.congr_obj hg (0 : ℕ)
  change g.f.obj (R.S.obj (G.obj x)) = (g.f.obj (G.obj x) : ℤ)+1 at c
  change g.f.obj x = (0 : ℤ) at d
  change (g.f.obj (R.S.obj (G.obj x)) : ℤ) ≤ g.f.obj x at v
  rw [c, d] at v
  exact (not_lt_of_ge v) (Int.add_pos_of_nonneg_of_pos (nonneg (G.obj x)) (by decide))
theorem OMA.solution : type_of% @OMA.S_mo_207014.main := ⟨obstruction _, obstruction _⟩
