import OMAStatements.S_mo_196354

open OMA.S_mo_196354
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_196354

abbrev G := C₂
abbrev H := G × G
abbrev S (M : Type) [Group M] := Grpd.of (SingleObj M)
abbrev A := S G
abbrev B := S PUnit
abbrev D := S H
abbrev E := Grpd.of (Discrete PEmpty)
def F {M N : Type} [Group M] [Group N] (h : M →* N) : S M ⟶ S N := h.toFunctor
def diag : A ⟶ D := F ((MonoidHom.id G).prod (MonoidHom.id G))
def sum : D ⟶ A := F ((MonoidHom.id G).coprod (MonoidHom.id G))
def sec : A ⟶ D := F (MonoidHom.inl G G)
def zero : A ⟶ B := F 1
def j : B ⟶ A := F 1
def swap : D ⟶ D := F (MulEquiv.prodComm : H ≃* H).toMonoidHom
abbrev X : Equivariant where
  V := D
  ρ := {
    toFun := fun g => if g = 1 then 𝟙 D else swap
    map_one' := by simp
    map_mul' := by
      intro g h
      fin_cases g <;> fin_cases h <;> rfl }
abbrev P : Equivariant := Action.trivial G A
def a : freeOrbit A ⟶ X where
  hom := CategoryTheory.Prod.snd _ _ ⋙ diag
  comm := by
    intro g
    fin_cases g <;> rfl
def b : freeOrbit B ⟶ P where
  hom := CategoryTheory.Prod.snd _ _ ⋙ j
  comm := by
    intro g
    rfl
def c : X ⟶ P where
  hom := sum
  comm := by
    intro g
    change (if g = 1 then 𝟭 _ else swap) ⋙ sum = sum ⋙ 𝟭 _
    by_cases hg : g = 1
    · rw [if_pos hg]
      rfl
    · rw [if_neg hg]
      refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
      intro x y k
      apply heq_of_eq
      change (show G from k.2) * (show G from k.1) = (show G from k.1) * (show G from k.2)
      exact mul_comm _ _
lemma mulself (g : G) : g * g = 1 := by fin_cases g <;> decide
lemma ss : sec ≫ sum = 𝟙 A := by
  change sec ⋙ sum = 𝟭 _
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y k
  apply heq_of_eq
  change (show G from k) * 1 = (show G from k)
  exact mul_one _
lemma cancel {T : Groupoids} {u v : A ⟶ T} (h : sum ≫ u = sum ≫ v) : u = v := by
  simpa only [← Category.assoc, ss, Category.id_comp] using congrArg (fun z => sec ≫ z) h
lemma cancelF {T : Equivariant} {u v : freeOrbit B ⟶ T}
    (h : freeOrbitMap zero ≫ u = freeOrbitMap zero ≫ v) : u = v := by
  have r : freeOrbitMap j ≫ freeOrbitMap zero = 𝟙 (freeOrbit B) := by
    apply Action.hom_ext
    change (freeOrbitMap j).hom ⋙ (freeOrbitMap zero).hom = 𝟭 _
    refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
    intro x y k
    apply heq_of_eq
    apply Prod.ext rfl
    change (1 : PUnit) = (show PUnit from k.2)
    exact Subsingleton.elim _ _
  simpa only [← Category.assoc, r, Category.id_comp] using congrArg (fun z => freeOrbitMap j ≫ z) h
lemma sq : freeOrbitMap zero ≫ b = a ≫ c := by
  apply Action.hom_ext
  change (freeOrbitMap zero).hom ⋙ b.hom = a.hom ⋙ c.hom
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y k
  apply heq_of_eq
  change (1 : G) = (show G from k.2) * (show G from k.2)
  exact (mulself k.2).symm
lemma conjugate_id {C : Type} [Category C] {x y : C} (p : x = y) (f : y ⟶ y)
    (h : 𝟙 x = eqToHom p ≫ f ≫ eqToHom p.symm) : f = 𝟙 y := by
  subst y
  simpa using h.symm
lemma killed (s : PushoutCocone (freeOrbitMap zero) a) (g : G) :
    s.inr.hom.map (g,g) = 𝟙 (s.inr.hom.obj ()) := by
  have h := congrArg Action.Hom.hom s.condition
  let x : (freeOrbit A).V := (Discrete.mk 1, ())
  have hh := Functor.congr_hom h (X := x) (Y := x) (𝟙 (Discrete.mk (1 : G)), g)
  have hh' : (𝟙 (s.inl.hom.obj (Discrete.mk 1, ()))) =
      eqToHom (Functor.congr_obj h x) ≫ s.inr.hom.map (g,g) ≫
        eqToHom (Functor.congr_obj h x).symm := by
    let y : (freeOrbit B).V := (Discrete.mk 1, ())
    change s.inl.hom.map (𝟙 y) = eqToHom (Functor.congr_obj h x) ≫
      s.inr.hom.map (g,g) ≫ eqToHom (Functor.congr_obj h x).symm at hh
    exact (s.inl.hom.map_id y).symm.trans hh
  exact conjugate_id _ _ hh'
lemma factor (s : PushoutCocone (freeOrbitMap zero) a) :
    sum ≫ sec ≫ s.inr.hom = s.inr.hom := by
  change sum ⋙ (sec ⋙ s.inr.hom) = s.inr.hom
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y k
  apply heq_of_eq
  rcases x with ⟨⟩
  rcases y with ⟨⟩
  rcases k with ⟨g,h⟩
  change s.inr.hom.map (g*h,1) = s.inr.hom.map (g,h)
  let z : D := ()
  let m : z ⟶ z := (g*h,1)
  let n : z ⟶ z := (h,h)
  have hh : (show z ⟶ z from (g,h)) = m ≫ n := by
    change (g,h) = (h*(g*h),h*1)
    simp [mul_left_comm h g h, mulself]
  have hm := s.inr.hom.map_comp m n
  have hk : s.inr.hom.map n = 𝟙 (s.inr.hom.obj z) := killed s h
  calc
    _ = s.inr.hom.map m ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = s.inr.hom.map m ≫ s.inr.hom.map n :=
      congrArg (fun a => s.inr.hom.map m ≫ a) hk.symm
    _ = s.inr.hom.map (m ≫ n) := hm.symm
    _ = _ := congrArg (fun t : z ⟶ z => s.inr.hom.map t) hh.symm
def desc (s : PushoutCocone (freeOrbitMap zero) a) : P ⟶ s.pt where
  hom := sec ≫ s.inr.hom
  comm := by
    intro g
    apply cancel
    change sum ≫ (𝟙 A ≫ (sec ≫ s.inr.hom)) = sum ≫ ((sec ≫ s.inr.hom) ≫ s.pt.ρ g)
    let t : D ⟶ D := X.ρ g
    let u : s.pt.V ⟶ s.pt.V := s.pt.ρ g
    have ht : t ≫ sum = sum := c.comm g
    have hu : t ≫ s.inr.hom = s.inr.hom ≫ u := s.inr.comm g
    calc
      _ = s.inr.hom := by rw [Category.id_comp, factor]
      _ = sum ≫ sec ≫ s.inr.hom := (factor s).symm
      _ = t ≫ (sum ≫ sec ≫ s.inr.hom) :=
        (congrArg (fun z : D ⟶ A => z ≫ sec ≫ s.inr.hom) ht).symm
      _ = t ≫ s.inr.hom := congrArg (fun z => t ≫ z) (factor s)
      _ = s.inr.hom ≫ u := hu
      _ = _ := by rw [← Category.assoc, factor]
lemma fac (s : PushoutCocone (freeOrbitMap zero) a) : c ≫ desc s = s.inr :=
  Action.hom_ext _ _ (factor s)
lemma po : IsPushout (freeOrbitMap zero) a b c := by
  refine ⟨⟨sq⟩, ⟨PushoutCocone.IsColimit.mk sq desc ?_ fac ?_⟩⟩
  · intro s
    apply cancelF
    rw [← Category.assoc, sq, Category.assoc, fac, s.condition]
  · intro s m _ hm
    apply Action.hom_ext
    apply cancel
    exact (congrArg Action.Hom.hom hm).trans (factor s).symm
def emp (T : Groupoids) : E ⟶ T := Functor.empty _
lemma emp_unique (T : Groupoids) (u v : E ⟶ T) : u = v :=
  CategoryTheory.Functor.ext (fun x => x.as.elim) (fun x => x.as.elim)
lemma freeFixed (T : Groupoids) : IsFixedGroupoid (freeOrbit T) (emp _) := by
  refine ⟨fun _ => emp_unique _ _ _, ?_⟩
  intro U q h
  have no (x : U) : False := by
    have hh := congrArg (fun z => (z.obj x).1.as) (h (Multiplicative.ofAdd 1))
    change Multiplicative.ofAdd (1 : ZMod 2) * (q.obj x).1.as = (q.obj x).1.as at hh
    have he : Multiplicative.ofAdd (1 : ZMod 2) = 1 := mul_right_cancel (hh.trans (one_mul _).symm)
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) he
  let l : U ⟶ E :=
    { obj := fun x => (no x).elim
      map := fun {x} => (no x).elim
      map_id := fun x => (no x).elim
      map_comp := fun {x} => (no x).elim }
  exact ⟨l, CategoryTheory.Functor.ext (fun x => (no x).elim) (fun x => (no x).elim),
    fun m _ => CategoryTheory.Functor.ext (fun x => (no x).elim) (fun x => (no x).elim)⟩
lemma fixedX : IsFixedGroupoid X diag := by
  refine ⟨?_, ?_⟩
  · intro g
    change diag ⋙ (if g = 1 then 𝟭 _ else swap) = diag
    by_cases hg : g = 1
    · rw [if_pos hg]; rfl
    · rw [if_neg hg]; rfl
  · intro T q h
    have hh := h (Multiplicative.ofAdd 1)
    have eq (x y : T) (k : x ⟶ y) : (q.map k).1 = (q.map k).2 := by
      change q ⋙ swap = q at hh
      have e := Functor.congr_hom hh k
      have he : (q ⋙ swap).map k ≍ q.map k :=
        (conj_eqToHom_iff_heq _ _ (Functor.congr_obj hh x) (Functor.congr_obj hh y)).mp e
      have he' : (q ⋙ swap).map k = q.map k := eq_of_heq he
      exact congrArg Prod.snd he' 
    refine ⟨q ≫ F (MonoidHom.fst G G), ?_, ?_⟩
    · change (q ⋙ F (MonoidHom.fst G G)) ⋙ diag = q
      refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
      intro x y k
      apply heq_of_eq
      change ((q.map k).1, (q.map k).1) = q.map k
      exact Prod.ext rfl (eq x y k)
    · intro l hl
      have e : diag ≫ F (MonoidHom.fst G G) = 𝟙 A := by rfl
      change l ≫ diag = q at hl
      rw [← hl, Category.assoc, e, Category.comp_id]
lemma fixedP : IsFixedGroupoid P (𝟙 A) := by
  refine ⟨fun g => by rfl, fun T q _ => ⟨q, rfl, ?_⟩⟩
  intro l h
  exact h
lemma notpo : ¬ IsPushout (emp E) (emp A) (emp A) (diag ≫ sum) := by
  intro h
  let z : A ⟶ A := F 1
  have he : 𝟙 A = z := h.hom_ext (emp_unique _ _ _) (by
    change (diag ⋙ sum) ⋙ 𝟭 _ = (diag ⋙ sum) ⋙ z
    refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
    intro x y k
    apply heq_of_eq
    change (show G from k) * (show G from k) = (1 : G)
    exact mulself k)
  have e := Functor.congr_hom he (X := ()) (Y := ()) (Multiplicative.ofAdd (1 : ZMod 2))
  have ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : G) := by decide
  exact ne (by exact e)

end OMA.P_mo_196354

open OMA.P_mo_196354

theorem OMA.solution : type_of% @OMA.S_mo_196354.main := by
  refine ⟨A, B, zero, X, P, a, b, c, (by intro x y _; cases x; cases y; rfl), po,
    E, E, A, A, emp _, emp _, diag, 𝟙 A, emp _, emp _, emp _, diag ≫ sum,
    freeFixed _, freeFixed _, fixedX, fixedP, emp_unique _ _ _, emp_unique _ _ _,
    emp_unique _ _ _, Category.comp_id _, notpo⟩
