import OMAStatements.S_mo_505911
import Mathlib
open CategoryTheory
private def P : ObjectProperty AddCommGrpCat.{0} := fun X => ∀ x : X, x + x = 0 → x = 0
private def N (X : AddCommGrpCat.{0}) : AddSubgroup X where
 carrier := {x | ∃ n : ℕ, 2^n • x = 0}
 zero_mem' := ⟨0, by simp⟩
 add_mem' := by
  rintro x y ⟨m,hm⟩ ⟨n,hn⟩
  exact ⟨m+n, by rw [nsmul_add, pow_add, Nat.mul_comm, mul_smul, hm, smul_zero, Nat.mul_comm, mul_smul, hn, smul_zero, add_zero]⟩
 neg_mem' := by rintro x ⟨n,hn⟩; exact ⟨n, by simp [hn]⟩
private def R (X : AddCommGrpCat.{0}) : P.FullSubcategory := ⟨AddCommGrpCat.of (X ⧸ N X), by
 intro x
 induction x using QuotientAddGroup.induction_on with
 | _ a =>
   intro h
   have h' : a+a ∈ N X := (QuotientAddGroup.eq_zero_iff _).mp h
   obtain ⟨n,hn⟩ := h'
   apply (QuotientAddGroup.eq_zero_iff _).mpr
   exact ⟨n+1, by simpa [pow_succ, mul_smul, two_nsmul] using hn⟩⟩
private def q (X : AddCommGrpCat.{0}) : X ⟶ (R X).obj := AddCommGrpCat.ofHom (QuotientAddGroup.mk' _)
private theorem universal (X : AddCommGrpCat.{0}) (Z : P.FullSubcategory) : Function.Bijective (fun f : (R X).obj ⟶ Z.obj => q X ≫ f) := by
 constructor
 · intro a b h
   ext x
   obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (N X) x
   exact ConcreteCategory.congr_hom h x
 · intro f
   refine ⟨AddCommGrpCat.ofHom (QuotientAddGroup.lift _ f.hom ?_), ?_⟩
   · rintro x ⟨n,hn⟩
     change f x = 0
     have h : 2^n • f x = 0 := by rw [← map_nsmul f.hom, hn, map_zero]
     clear hn
     induction n with
     | zero => simpa using h
     | succ n ih => exact ih (Z.property _ (by simpa [pow_succ',mul_smul,two_nsmul] using h))
   · ext; rfl
private def S : MorphismProperty AddCommGrpCat.{0} := fun _ _ f => ∀ Z : P.FullSubcategory, Function.Bijective (fun g : _ ⟶ Z.obj => f ≫ g)
private instance : S.IsMultiplicative where
 id_mem X Z := by simp only [Category.id_comp]; exact Function.bijective_id
 comp_mem f g hf hg Z := by simpa [Function.comp_def] using (hf Z).comp (hg Z)
private theorem calcS : S.HasLeftCalculusOfFractions where
 exists_leftFraction := by
  intro X Y φ
  obtain ⟨g,h⟩ := (φ.hs (R Y)).2 (φ.f ≫ q Y)
  exact ⟨{ f := g, s := q Y, hs := universal Y }, h.symm⟩
 ext := by
  intro X' X Y a b s hs h
  refine ⟨_,q Y,universal Y,(hs (R Y)).1 ?_⟩
  simpa [← Category.assoc] using congrArg (fun f => f ≫ q Y) h
private theorem iz : ∀ x : ℤ, x+x=0 → x=0 := by omega
private abbrev I : P.FullSubcategory := ⟨AddCommGrpCat.of ℤ,iz⟩
private def d : I ⟶ I := ObjectProperty.homMk (AddCommGrpCat.ofHom ((AddMonoidHom.id ℤ) + AddMonoidHom.id ℤ))
private theorem injD (a b : ℤ) (h : a+a=b+b) : a=b := by omega
private theorem oddD (a : ℤ) : a+a ≠ 1 := by omega
private theorem bad : Mono d ∧ Epi d ∧ ¬ IsIso d := by
 refine ⟨⟨?_⟩,⟨?_⟩,?_⟩
 · intro Z a b h
   apply ObjectProperty.hom_ext
   ext x
   exact injD _ _ (ConcreteCategory.congr_hom (congrArg (fun k => k.hom) h) x)
 · intro Z a b h
   apply ObjectProperty.hom_ext
   ext
   let x : ℤ := 1
   have e := ConcreteCategory.congr_hom (congrArg (fun k => k.hom) h) x
   change a.hom (x+x) = b.hom (x+x) at e
   rw [map_add,map_add] at e
   apply sub_eq_zero.mp
   apply Z.property
   calc
    _ = (a.hom x + a.hom x) - (b.hom x + b.hom x) := by dsimp [x]; abel
    _ = 0 := sub_eq_zero.mpr e
 · intro hi
   exact oddD _ (ConcreteCategory.congr_hom (congrArg (fun k : I ⟶ I => k.hom) (IsIso.inv_hom_id d)) (1:ℤ))

theorem OMA.solution : type_of% @OMA.S_mo_505911.main := by
 exact ⟨P,S,fun X => ⟨R X,q X,universal X⟩,fun f => Iff.rfl,calcS,I,I,d,bad⟩
