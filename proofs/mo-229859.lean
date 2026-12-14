import OMAStatements.S_mo_229859
import Mathlib.Tactic

open OMA.S_mo_229859

namespace OMA.P_mo_229859

def mkSol (C : SmallCat) (f g : Arrow C) (d : C.Hom f.cod g.dom) :
    SolFiber (repPrederivator C) f g :=
  ⟨⟨f,g,d⟩,rfl,rfl⟩

def mkProb (C : SmallCat) (f g : Arrow C) (a : C.Hom f.dom g.dom)
    (b : C.Hom f.cod g.cod) (h : C.comp f.mor b = C.comp a g.mor) :
    ProbFiber (repPrederivator C) f g :=
  ⟨⟨f,g,a,b,h⟩,rfl,rfl⟩

theorem sol_exists (C : SmallCat) (f g : Arrow C)
    (X : SolFiber (repPrederivator C) f g) : ∃ d, X = mkSol C f g d := by
  rcases X with ⟨⟨l,r,d⟩,hl,hr⟩
  change l = f at hl
  change r = g at hr
  subst l
  subst r
  exact ⟨d,rfl⟩

theorem prob_exists (C : SmallCat) (f g : Arrow C)
    (Y : ProbFiber (repPrederivator C) f g) : ∃ a b h, Y = mkProb C f g a b h := by
  rcases Y with ⟨⟨l,r,a,b,h⟩,hl,hr⟩
  change l = f at hl
  change r = g at hr
  subst l
  subst r
  exact ⟨a,b,h,rfl⟩

theorem sol_eq (C : SmallCat) (f g : Arrow C) (d e : C.Hom f.cod g.dom)
    (h : mkSol C f g d = mkSol C f g e) : d = e := by
  have h' := congrArg Subtype.val h
  change (⟨f,g,d⟩ : LiftingSolution C) = ⟨f,g,e⟩ at h'
  cases h'
  rfl

theorem sq_eq (C : SmallCat) (f g : Arrow C) (d : C.Hom f.cod g.dom)
    (a : C.Hom f.dom g.dom) (b : C.Hom f.cod g.cod)
    (h : C.comp f.mor b = C.comp a g.mor) :
    uStarFiber (repPrederivator C) f g (mkSol C f g d) =
      mkProb C f g a b h ↔ C.comp f.mor d = a ∧ C.comp d g.mor = b := by
  constructor
  · intro e
    have e' := congrArg Subtype.val e
    change (⟨f,g,C.comp f.mor d,C.comp d g.mor,_⟩ : LiftingSquare C) =
      ⟨f,g,a,b,h⟩ at e'
    cases e'
    exact ⟨rfl,rfl⟩
  · rintro ⟨ha,hb⟩
    subst a
    subst b
    rfl

theorem eqv (C : SmallCat) (f g : Arrow C) :
    DerivOrth (repPrederivator C) f g ↔ ClassicalOrth C f g := by
  have eb : DerivOrth (repPrederivator C) f g ↔ Function.Bijective
      (uStarFiber (repPrederivator C) f g) :=
    Function.bijective_iff_has_inverse.symm
  rw [eb]
  constructor
  · rintro ⟨hi,hs⟩
    have hex : ∀ a b (h : C.comp f.mor b = C.comp a g.mor),
        ∃ d, C.comp f.mor d = a ∧ C.comp d g.mor = b := by
      intro a b h
      obtain ⟨X,e⟩ := hs (mkProb C f g a b h)
      obtain ⟨d,rfl⟩ := sol_exists C f g X
      exact ⟨d,(sq_eq C f g d a b h).mp e⟩
    let lift := fun a b h => Classical.choose (hex a b h)
    have hl : ∀ a b h, C.comp f.mor (lift a b h) = a ∧ C.comp (lift a b h) g.mor = b :=
      fun a b h => Classical.choose_spec (hex a b h)
    refine ⟨lift,hl,?_⟩
    intro a b h d hd he
    apply sol_eq C f g
    apply hi
    exact ((sq_eq C f g d a b h).mpr ⟨hd,he⟩).trans
      ((sq_eq C f g (lift a b h) a b h).mpr (hl a b h)).symm
  · rintro ⟨lift,hl,hu⟩
    constructor
    · intro X Y e
      obtain ⟨d,rfl⟩ := sol_exists C f g X
      obtain ⟨k,rfl⟩ := sol_exists C f g Y
      let h := (C.comp_assoc f.mor k g.mor).symm
      have ek : uStarFiber (repPrederivator C) f g (mkSol C f g k) =
          mkProb C f g (C.comp f.mor k) (C.comp k g.mor) h := rfl
      obtain ⟨ha,hb⟩ := (sq_eq C f g d _ _ h).mp (e.trans ek)
      exact congrArg (mkSol C f g) ((hu _ _ h d ha hb).trans
        (hu _ _ h k rfl rfl).symm)
    · intro Y
      obtain ⟨a,b,h,rfl⟩ := prob_exists C f g Y
      exact ⟨mkSol C f g (lift a b h), (sq_eq C f g _ _ _ _).mpr (hl a b h)⟩

theorem ids (C : SmallCat) (A : C.Obj) (f g : Arrow C) :
    ClassicalOrth C (idArrow C A) g ∧ ClassicalOrth C f (idArrow C A) := by
  unfold idArrow
  constructor
  · refine ⟨fun a b h => a, ?_, ?_⟩
    · intro a b h
      change C.comp (C.id A) b = C.comp a g.mor at h
      exact ⟨C.id_comp _, h.symm.trans (C.id_comp _)⟩
    · intro a b hab d hd he
      change C.comp (C.id A) d = a at hd
      exact (C.id_comp d).symm.trans hd
  · refine ⟨fun a b h => b, ?_, ?_⟩
    · intro a b h
      change C.comp f.mor b = C.comp a (C.id A) at h
      exact ⟨h.trans (C.comp_id _),C.comp_id _⟩
    · intro a b hab d hd he
      change C.comp d (C.id A) = b at he
      exact (C.comp_id d).symm.trans he

theorem leftComp (C : SmallCat) {A B D : C.Obj} (f₁ : C.Hom A B)
    (f₂ : C.Hom B D) (g : Arrow C) :
    ClassicalOrth C ⟨A,B,f₁⟩ g → ClassicalOrth C ⟨B,D,f₂⟩ g →
      ClassicalOrth C (compArrow C f₁ f₂) g := by
  rintro ⟨l₁,h₁,u₁⟩ ⟨l₂,h₂,u₂⟩
  let p := fun a b (h : C.comp (C.comp f₁ f₂) b = C.comp a g.mor) =>
    l₁ a (C.comp f₂ b) ((C.comp_assoc _ _ _).symm.trans h)
  have hp : ∀ a b h, C.comp f₁ (p a b h) = a ∧ C.comp (p a b h) g.mor = C.comp f₂ b :=
    fun a b h => h₁ _ _ _
  let q := fun a b h => l₂ (p a b h) b (hp a b h).2.symm
  have hq : ∀ a b h, C.comp f₂ (q a b h) = p a b h ∧ C.comp (q a b h) g.mor = b :=
    fun a b h => h₂ _ _ _
  refine ⟨q, ?_, ?_⟩
  · intro a b h
    exact ⟨(C.comp_assoc f₁ f₂ (q a b h)).trans
      ((congrArg (fun x : C.Hom B g.dom => C.comp f₁ x) (hq a b h).1).trans (hp a b h).1),
      (hq a b h).2⟩
  · intro a b h d hd he
    change C.comp (C.comp f₁ f₂) d = a at hd
    have ep : C.comp f₂ d = p a b h := by
      apply u₁
      · exact (C.comp_assoc f₁ f₂ d).symm.trans hd
      · exact (C.comp_assoc f₂ d g.mor).trans
          (congrArg (fun x : C.Hom D g.cod => C.comp f₂ x) he)
    exact u₂ _ _ _ d ep he

theorem rightComp (C : SmallCat) {A B D : C.Obj} (f : Arrow C)
    (g₁ : C.Hom A B) (g₂ : C.Hom B D) :
    ClassicalOrth C f ⟨A,B,g₁⟩ → ClassicalOrth C f ⟨B,D,g₂⟩ →
      ClassicalOrth C f (compArrow C g₁ g₂) := by
  rintro ⟨l₁,h₁,u₁⟩ ⟨l₂,h₂,u₂⟩
  let p := fun a b (h : C.comp f.mor b = C.comp a (C.comp g₁ g₂)) =>
    l₂ (C.comp a g₁) b (h.trans (C.comp_assoc _ _ _).symm)
  have hp : ∀ a b h, C.comp f.mor (p a b h) = C.comp a g₁ ∧ C.comp (p a b h) g₂ = b :=
    fun a b h => h₂ _ _ _
  let q := fun a b h => l₁ a (p a b h) (hp a b h).1
  have hq : ∀ a b h, C.comp f.mor (q a b h) = a ∧ C.comp (q a b h) g₁ = p a b h :=
    fun a b h => h₁ _ _ _
  refine ⟨q, ?_, ?_⟩
  · intro a b h
    exact ⟨(hq a b h).1, (C.comp_assoc (q a b h) g₁ g₂).symm.trans
      ((congrArg (fun x : C.Hom f.cod B => C.comp x g₂) (hq a b h).2).trans (hp a b h).2)⟩
  · intro a b h d hd he
    change C.comp d (C.comp g₁ g₂) = b at he
    have ep : C.comp d g₁ = p a b h := by
      apply u₂
      · exact (C.comp_assoc f.mor d g₁).symm.trans
          (congrArg (fun x : C.Hom f.dom A => C.comp x g₁) hd)
      · exact (C.comp_assoc d g₁ g₂).trans he
    exact u₁ _ _ _ d hd ep

theorem selfIso (C : SmallCat) (f : Arrow C) : ClassicalOrth C f f → IsIso C f := by
  rintro ⟨l,h,u⟩
  exact ⟨_,h (C.id f.dom) (C.id f.cod) ((C.comp_id _).trans (C.id_comp _).symm)⟩

theorem pos : ClassicalOrth FinTypeCat epiArr monoArr := by
  refine ⟨fun a b h _ => (), ?_, ?_⟩
  · intro a b h
    constructor
    · funext x
      exact @Subsingleton.elim Unit inferInstance _ _
    · funext x
      cases x
      exact (congrFun h false).symm
  · intro a b h d hd he
    funext x
    exact @Subsingleton.elim Unit inferInstance _ _

theorem notEpiIso : ¬ IsIso FinTypeCat epiArr := by
  rintro ⟨d,h,_⟩
  have h0 := congrFun h false
  have h1 := congrFun h true
  change d () = false at h0
  change d () = true at h1
  rw [h0] at h1
  contradiction

theorem notMonoIso : ¬ IsIso FinTypeCat monoArr := by
  rintro ⟨d,_,h⟩
  have h1 := congrFun h true
  change false = true at h1
  contradiction

theorem neg : ¬ ClassicalOrth FinTypeCat monoArr epiArr := by
  rintro ⟨l,h,u⟩
  let a : FinTypeCat.Hom monoArr.dom epiArr.dom := fun _ => false
  let b : FinTypeCat.Hom monoArr.cod epiArr.cod := fun _ => ()
  have hc : FinTypeCat.comp monoArr.mor b = FinTypeCat.comp a epiArr.mor := rfl
  have h0 := u a b hc (fun _ => false) rfl rfl
  have h1 := u a b hc (fun x => x) rfl rfl
  have he := congrFun (h0.trans h1.symm) true
  change false = true at he
  contradiction

end OMA.P_mo_229859

open OMA.P_mo_229859

theorem OMA.solution : type_of% @OMA.S_mo_229859.main := by
  exact ⟨eqv, ids, leftComp, rightComp, selfIso, (eqv _ _ _).2 pos,
    notEpiIso, notMonoIso, fun h => neg ((eqv _ _ _).1 h)⟩
