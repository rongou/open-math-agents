import OMAStatements.S_mo_345485
import Mathlib

open OMA.S_mo_345485

namespace OMA.P_mo_345485

lemma epi_of_coeq (C : SmallCat) {K E X : C.Obj} {a b : C.Hom K E} {p : C.Hom E X}
    (h : IsCoequalizer C a b p) : IsEpi C p := by
  intro Z u v huv
  have hc : C.comp (C.comp u p) a = C.comp (C.comp u p) b := by
    rw [C.comp_assoc, C.comp_assoc, h.1]
  obtain ⟨w, _, hw⟩ := h.2 Z (C.comp u p) hc
  exact (hw u rfl).trans (hw v huv.symm).symm

lemma pre_coeq (C : SmallCat) {F K E X : C.Obj} (a b : C.Hom K E) (p : C.Hom E X)
    (q : C.Hom F K) (h : IsCoequalizer C a b p) (hq : IsEpi C q) :
    IsCoequalizer C (C.comp a q) (C.comp b q) p := by
  refine ⟨?_, ?_⟩
  · rw [← C.comp_assoc, ← C.comp_assoc, h.1]
  · intro Z f hf
    apply h.2
    apply hq
    simpa only [C.comp_assoc] using hf

def discreteCat (I : Type) : SmallCat where
  Obj := I
  Hom i j := PLift (i = j)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _

lemma coprod_closure (C : SmallCat) (G : C.Obj → Prop) {E : C.Obj}
    (h : IsCoprodOf C G E) : ColimClosure C G E := by
  obtain ⟨I,F,hG,inj,hu⟩ := h
  let D : Diagram (discreteCat I) C :=
    { obj := F
      map := fun f => f.down ▸ C.id _
      map_id := fun _ => rfl
      map_comp := by
        intro i j k g f
        obtain ⟨rfl⟩ := f
        obtain ⟨rfl⟩ := g
        exact (C.id_comp _).symm }
  let c : Cocone D E :=
    ⟨inj, by
      intro i j f
      obtain ⟨rfl⟩ := f
      exact C.comp_id _⟩
  refine ColimClosure.colim D (fun i => .base (hG i)) ⟨c, ?_⟩
  intro Z d
  change ∃! u, ∀ i : I, C.comp u (inj i) = d.leg i
  exact hu Z d.leg

inductive ParHom : Bool → Bool → Type
  | ida : ParHom false false
  | idb : ParHom true true
  | a : ParHom false true
  | b : ParHom false true

def parCat : SmallCat where
  Obj := Bool
  Hom := ParHom
  id i := match i with | false => .ida | true => .idb
  comp g f := match f, g with
    | .ida, g => g
    | .idb, g => g
    | .a, .idb => .a
    | .b, .idb => .b
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  comp_assoc h g f := by cases f <;> cases g <;> cases h <;> rfl

lemma coeq_closure (C : SmallCat) (G : C.Obj → Prop) {K E X : C.Obj}
    (a b : C.Hom K E) (p : C.Hom E X) (hK : ColimClosure C G K)
    (hE : ColimClosure C G E) (hp : IsCoequalizer C a b p) :
    ColimClosure C G X := by
  let D : Diagram parCat C :=
    { obj := fun i => match i with | false => K | true => E
      map := fun f => match f with
        | .ida => C.id K
        | .idb => C.id E
        | .a => a
        | .b => b
      map_id := by intro i; cases i <;> rfl
      map_comp := by intro i j k g f; cases f <;> cases g <;> first | exact (C.id_comp _).symm | exact (C.comp_id _).symm }
  let c : Cocone D X :=
    { leg := fun i => match i with | false => C.comp p a | true => p
      comm := by
        intro i j f
        cases f
        · exact C.comp_id _
        · exact C.comp_id _
        · rfl
        · exact hp.1.symm }
  refine ColimClosure.colim D (fun i => by cases i <;> assumption) ⟨c, ?_⟩
  intro Z d
  have hda := d.comm ParHom.a
  have hdb := d.comm ParHom.b
  obtain ⟨u, hu, hu'⟩ := hp.2 Z (d.leg true) (hda.trans hdb.symm)
  refine ⟨u, ?_, fun v hv => hu' v (hv true)⟩
  intro i
  cases i
  · change C.comp u (C.comp p a) = d.leg false
    rw [← C.comp_assoc, hu]
    exact hda
  · exact hu

lemma gen1 (C : SmallCat) (G : C.Obj → Prop) (h : HasEffectiveEpiGen C G) :
    IsTwoStepColimGen C G ∧ IsColimGenerator C G := by
  have H : IsTwoStepColimGen C G := by
    intro X
    obtain ⟨E,p,hE,K,a,b,_,hp⟩ := h X
    obtain ⟨F,q,hF,hq⟩ := h K
    obtain ⟨L,c,d,_,hq⟩ := hq
    exact ⟨F,E,C.comp a q,C.comp b q,p,hF,hE,pre_coeq C a b p q hp (epi_of_coeq C hq)⟩
  refine ⟨H, fun X => ?_⟩
  obtain ⟨F,E,a,b,p,hF,hE,hp⟩ := H X
  exact coeq_closure C G a b p (coprod_closure C G hF) (coprod_closure C G hE) hp

lemma cast_heq {A : Type} {R : A → A → Type} {f g f' g' : A}
    (hf : f = f') (hg : g = g') (x : R f g) :
    HEq (hom2Cast hf hg x) x := by cases hf; cases hg; rfl

lemma comp_whisker_heq (B : Strict2Cat) {W X Y Z : B.Obj}
    {u v : B.Hom1 Y Z} (γ : B.Hom2 u v) (p : B.Hom1 X Y) (a : B.Hom1 W X) :
    HEq (B.rwhisker (B.rwhisker γ p) a) (B.rwhisker γ (B.comp1 p a)) := by
  rw [← B.rwhisker_comp1]
  exact cast_heq _ _ _

lemma compat (B : Strict2Cat) {K E X Z : B.Obj} {a b : B.Hom1 K E} {p : B.Hom1 E X}
    (hp : B.comp1 p a = B.comp1 p b) {u v : B.Hom1 X Z} (γ : B.Hom2 u v) :
    hom2Cast (B.comp1_assoc u p a) (B.comp1_assoc v p a) (B.rwhisker (B.rwhisker γ p) a) =
    hom2Cast ((B.comp1_assoc u p b).trans (congrArg (B.comp1 u) hp.symm))
      ((B.comp1_assoc v p b).trans (congrArg (B.comp1 v) hp.symm))
      (B.rwhisker (B.rwhisker γ p) b) := by
  apply eq_of_heq
  refine (cast_heq _ _ _).trans ((comp_whisker_heq B γ p a).trans ?_)
  refine HEq.trans ?_ ((comp_whisker_heq B γ p b).symm.trans (cast_heq _ _ _).symm)
  generalize B.comp1 p a = m at hp ⊢
  cases hp
  rfl

lemma epi2_of_coeq (B : Strict2Cat) {K E X : B.Obj} {a b : B.Hom1 K E} {p : B.Hom1 E X}
    (h : Is2Coequalizer B a b p) : Is2Epi B p := by
  obtain ⟨hp,h1,h2⟩ := h
  constructor
  · intro Z u v huv
    have hc : B.comp1 (B.comp1 u p) a = B.comp1 (B.comp1 u p) b := by
      rw [B.comp1_assoc, B.comp1_assoc, hp]
    obtain ⟨w, _, hw⟩ := h1 Z (B.comp1 u p) hc
    exact (hw u rfl).trans (hw v huv.symm).symm
  · intro Z u v α β hab
    obtain ⟨γ, _, hγ⟩ := h2 Z u v (B.rwhisker α p) (compat B hp α)
    exact (hγ α rfl).trans (hγ β hab.symm).symm

lemma whisker_cast (B : Strict2Cat) {F K E : B.Obj} {u v u' v' : B.Hom1 K E}
    (hu : u = u') (hv : v = v') (α : B.Hom2 u v) (q : B.Hom1 F K) :
    HEq (B.rwhisker (hom2Cast hu hv α) q) (B.rwhisker α q) := by
  cases hu; cases hv; rfl

lemma pre2_coeq (B : Strict2Cat) {F K E X : B.Obj} (a b : B.Hom1 K E) (p : B.Hom1 E X)
    (q : B.Hom1 F K) (h : Is2Coequalizer B a b p) (hq : Is2Epi B q) :
    Is2Coequalizer B (B.comp1 a q) (B.comp1 b q) p := by
  obtain ⟨hp,h1,h2⟩ := h
  have hp' : B.comp1 p (B.comp1 a q) = B.comp1 p (B.comp1 b q) := by
    rw [← B.comp1_assoc, ← B.comp1_assoc, hp]
  refine ⟨hp', ?_, ?_⟩
  · intro Z f hf
    apply h1
    apply hq.1
    simpa only [B.comp1_assoc] using hf
  · intro Z u v α ha
    apply h2
    let β := B.rwhisker α a
    let γ := B.rwhisker α b
    have e (w : B.Hom1 X Z) : B.comp1 (B.comp1 w p) b = B.comp1 (B.comp1 w p) a := by
      rw [B.comp1_assoc, B.comp1_assoc, hp]
    have H : HEq (B.rwhisker β q) (B.rwhisker γ q) :=
      (comp_whisker_heq B α a q).trans
        ((cast_heq _ _ _).symm.trans ((heq_of_eq ha).trans
          ((cast_heq _ _ _).trans (comp_whisker_heq B α b q).symm)))
    have he : β = hom2Cast (e u) (e v) γ :=
      hq.2 _ _ (eq_of_heq (H.trans (whisker_cast B (e u) (e v) γ q).symm))
    apply eq_of_heq
    exact (cast_heq _ _ _).trans ((heq_of_eq he).trans
      ((cast_heq _ _ _).trans (cast_heq _ _ _).symm))

lemma gen2 (B : Strict2Cat) (G : B.Obj → Prop) (h : HasEffective2EpiGen B G) :
    IsTwoStep2ColimGen B G ∧ Is2ColimGenerator B G := by
  have H : IsTwoStep2ColimGen B G := by
    intro X
    obtain ⟨E,p,hE,K,a,b,_,hp⟩ := h X
    obtain ⟨F,q,hF,L,c,d,_,hq⟩ := h K
    exact ⟨F,E,B.comp1 a q,B.comp1 b q,p,hF,hE,pre2_coeq B a b p q hp (epi2_of_coeq B hq)⟩
  refine ⟨H, fun X => ?_⟩
  obtain ⟨F,E,a,b,p,⟨I,f,hf,hF⟩,⟨J,g,hg,hE⟩,hp⟩ := H X
  exact .coeq2 a b p (.coprod2 f (fun i => .base (hf i)) hF)
    (.coprod2 g (fun j => .base (hg j)) hE) hp

lemma fin_coprod (n : Nat) : IsCoprodOf finSetCat (fun (n : Nat) => n = 1) n := by
  refine ⟨Fin n, fun _ => (1 : Nat), fun _ => rfl, fun i _ => i, ?_⟩
  intro Z f
  refine ⟨fun i => f i 0, ?_, ?_⟩
  · intro i
    funext j
    have : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  · intro u hu
    funext i
    exact congrFun (hu i) 0

lemma fin_eff : HasEffectiveEpiGen finSetCat (fun (n : Nat) => n = 1) := by
  intro n
  refine ⟨n,id,fin_coprod n,n,id,id,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  · intro T a b hab
    change a = b at hab
    subst b
    exact ⟨a,⟨rfl,rfl⟩,fun h hh => hh.1⟩
  · intro Z f _
    exact ⟨f,rfl,fun u hu => hu⟩

lemma fin2_coprod (n : Nat) : Is2CoprodOf finSetBool2Cat (fun (n : Nat) => n = 1) n := by
  refine ⟨Fin n, fun _ => (1 : Nat), fun _ => rfl, fun i _ => i, ?_, ?_⟩
  · intro Z f
    refine ⟨fun i => f i 0, ?_, ?_⟩
    · intro i
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    · intro u hu
      funext i
      exact congrFun (hu i) 0
  · intro Z u v α
    have huv : u = v := by
      funext i
      exact congrFun (α i).1.down 0
    refine ⟨⟨⟨huv⟩, fun i => (α i).2 0⟩, ?_, ?_⟩
    · intro i
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · funext j
        have : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
    · intro γ hγ
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · funext i
        exact congrFun (congrArg Prod.snd (hγ i)) 0

lemma fin2_eff : HasEffective2EpiGen finSetBool2Cat (fun (n : Nat) => n = 1) := by
  intro n
  refine ⟨n,id,fin2_coprod n,n,id,id,⟨rfl,?_⟩,rfl,?_,?_⟩
  · intro T a b hab
    change a = b at hab
    subst b
    exact ⟨a,⟨rfl,rfl⟩,fun h hh => hh.1⟩
  · intro Z f _
    exact ⟨f,rfl,fun u hu => hu⟩
  · intro Z u v α _
    exact ⟨α,rfl,fun γ hγ => hγ⟩

instance walk_sub (a b : walkingArrowCat.Obj) : Subsingleton (walkingArrowCat.Hom a b) := by
  change Subsingleton (PLift (a = true → b = true))
  infer_instance

lemma walk_eq {a b : walkingArrowCat.Obj} (f g : walkingArrowCat.Hom a b) : f = g :=
  @Subsingleton.elim _ (walk_sub a b) f g

lemma walk_epi : HasEpiGen walkingArrowCat (fun b => b = false) := by
  intro X
  refine ⟨false, ⟨fun h => Bool.noConfusion h⟩, ⟨Unit, fun _ => false, fun _ => rfl, fun _ => ⟨fun h => Bool.noConfusion h⟩, ?_⟩, ?_⟩
  · intro Z f
    exact ⟨f (),fun _ => walk_eq _ _,fun _ _ => walk_eq _ _⟩
  · intro Z u v _
    exact Subsingleton.elim _ _

lemma walk_close {b : walkingArrowCat.Obj}
    (h : ColimClosure walkingArrowCat (fun b => b = false) b) : b = false := by
  induction h with
  | base hb => exact hb
  | @colim I D X h hc ih =>
    obtain ⟨c,hc⟩ := hc
    let d : Cocone D false :=
      ⟨fun i => ⟨fun hi => by have := ih i; simp_all⟩, fun _ => walk_eq _ _⟩
    obtain ⟨u,_,_⟩ := hc false d
    cases X with
    | false => rfl
    | true => exact (u.down rfl).symm

end OMA.P_mo_345485

open OMA.P_mo_345485

theorem OMA.solution : type_of% @OMA.S_mo_345485.main := by
  have hn : ¬ IsColimGenerator walkingArrowCat (fun b => b = false) :=
    fun h => Bool.noConfusion (walk_close (h true))
  refine ⟨?_, pre_coeq, gen1, ?_, pre2_coeq, gen2,
    ⟨fin_eff,(gen1 _ _ fin_eff).2⟩, ⟨?_,fin2_eff,(gen2 _ _ fin2_eff).2⟩,
    ⟨walk_epi,fun h => hn (gen1 _ _ h).2,hn⟩⟩
  · intro C E X p h
    obtain ⟨K,a,b,_,hp⟩ := h
    exact epi_of_coeq C hp
  · intro B E X p h
    obtain ⟨K,a,b,_,hp⟩ := h
    exact epi2_of_coeq B hp
  · refine ⟨(1 : Nat),id,⟨⟨rfl⟩,fun _ => true⟩,⟨⟨rfl⟩,fun _ => false⟩,?_⟩
    intro h
    exact Bool.noConfusion (congrFun (congrArg Prod.snd h) 0)
