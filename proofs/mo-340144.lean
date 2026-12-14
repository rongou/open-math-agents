import OMAStatements.S_mo_340144
import Mathlib.Tactic

open OMA.S_mo_340144
namespace OMA.P_mo_340144

lemma restrict_all {I C : SmallCat} {D : Diagram I C} {X : C.Obj}
    (V : C.Obj → Prop) (h : ∀ i, V (D.obj i)) (hc : IsColimit D X) :
    IsColimit (restrictDiagram D V) X := by
  rcases hc with ⟨c, hc⟩
  refine ⟨⟨fun i => c.leg i.1, fun f => c.comm f⟩, ?_⟩
  intro Y d
  let d' : Cocone D Y := ⟨fun i => d.leg ⟨i, h i⟩, fun {i j} f => d.comm (i := ⟨i,h i⟩) (j := ⟨j,h j⟩) f⟩
  obtain ⟨u, hu, huniq⟩ := hc Y d'
  exact ⟨u, fun i => hu i.1, fun v hv => huniq v (fun i => hv ⟨i,h i⟩)⟩

lemma open_inter (C : SmallCat) (U V : C.Obj → Prop)
    (hu : IsColimOpen C U) (hv : IsColimOpen C V) :
    IsColimOpen C (fun x => U x ∧ V x) := by
  intro I D X hc hx
  obtain ⟨c, hc'⟩ := hv _ (restrictDiagram D U) X (hu I D X hc hx.1) hx.2
  refine ⟨⟨fun i => c.leg ⟨⟨i.1, i.2.1⟩, i.2.2⟩, fun {i j} f => c.comm (i := ⟨⟨i.1,i.2.1⟩,i.2.2⟩) (j := ⟨⟨j.1,j.2.1⟩,j.2.2⟩) f⟩, ?_⟩
  intro Y d
  let d' : Cocone (restrictDiagram (restrictDiagram D U) V) Y :=
    ⟨fun i => d.leg ⟨i.1.1, i.1.2, i.2⟩, fun {i j} f => d.comm (i := ⟨i.1.1,i.1.2,i.2⟩) (j := ⟨j.1.1,j.1.2,j.2⟩) f⟩
  obtain ⟨u, hp, huniq⟩ := hc' Y d'
  exact ⟨u, fun i => hp ⟨⟨i.1,i.2.1⟩,i.2.2⟩,
    fun v h => huniq v (fun i => h ⟨i.1.1,i.1.2,i.2⟩)⟩

lemma closure_mono {C : SmallCat} {U V : C.Obj → Prop}
    (h : ∀ x, U x → ColimClosure C V x) {x} (hx : ColimClosure C U x) :
    ColimClosure C V x := by
  induction hx with
  | base hx => exact h _ hx
  | colim D _ hc ih => exact .colim D ih hc

lemma dense_inter (C : SmallCat) (U V : C.Obj → Prop)
    (hu : IsDense C U) (hv : IsDense C V) (ho : IsColimOpen C V) :
    IsDense C (fun x => U x ∧ V x) := by
  have h (x : C.Obj) (hx : ColimClosure C U x) : V x → ColimClosure C (fun x => U x ∧ V x) x := by
    induction hx with
    | base hx => exact fun h => .base ⟨hx,h⟩
    | colim D _ hc ih =>
      intro h
      exact .colim (restrictDiagram D V) (fun i => ih i.1 i.2) (ho _ D _ hc h)
  intro x
  exact closure_mono (fun y hy => h y (hu y) hy) (hv x)

lemma down_open (P : SmallPoset) (V : P.Elem → Prop)
    (h : IsDownwardClosed P V) : IsColimOpen (posetCat P) V := by
  intro I D X hc hx
  obtain ⟨c, hc⟩ := hc
  exact restrict_all (D := D) V (fun i => h X (D.obj i) (c.leg i).down hx) ⟨c,hc⟩

def lowerDiagram (P : SmallPoset) (V : P.Elem → Prop) (x : P.Elem) :
    Diagram (fullSubcat (posetCat P) (fun y => V y ∧ P.le y x)) (posetCat P) where
  obj i := i.1
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

lemma poset_dense (P : SmallPoset) (V : P.Elem → Prop)
    (h : ∀ x y, (∀ z, V z → P.le z x → P.le z y) → P.le x y) :
    IsDense (posetCat P) V := by
  intro x
  refine .colim (lowerDiagram P V x) (fun i => .base i.2.1) ?_
  refine ⟨⟨fun i => ⟨i.2.2⟩, fun _ => rfl⟩, ?_⟩
  intro y d
  refine ⟨⟨h x y (fun z hz hzx => (d.leg ⟨z,hz,hzx⟩).down)⟩, fun _ => rfl, ?_⟩
  intro u _
  exact Subsingleton.elim (α := PLift (P.le x y)) _ _

lemma cube_downU : IsDownwardClosed bool3Poset bool3OpenU := by
  intro x y h hx hy
  exact hx ⟨h.1 hy.1,h.2.1 hy.2⟩

lemma cube_downV : IsDownwardClosed bool3Poset bool3OpenV := by
  intro x y h hx hy
  exact hx ⟨h.2.1 hy.1,h.2.2 hy.2⟩

lemma cube_dense (V : bool3Cat.Obj → Prop)
    (h1 : V (true,false,false)) (h2 : V (false,true,false))
    (h3 : V (false,false,true)) : IsDense bool3Cat V := by
  apply poset_dense bool3Poset V
  intro x y h
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    exact (h (true,false,false) h1 (by exact ⟨fun _ => hx, by simp, by simp⟩)).1 rfl
  · intro hx
    exact (h (false,true,false) h2 (by exact ⟨by simp, fun _ => hx, by simp⟩)).2.1 rfl
  · intro hx
    exact (h (false,false,true) h3 (by exact ⟨by simp, by simp, fun _ => hx⟩)).2.2 rfl

def finIndex (n k : Nat) : SmallCat where
  Obj := Fin n
  Hom i j := PLift (i = j) × (Fin k → Fin k)
  id i := (⟨rfl⟩, id)
  comp g f := (⟨f.1.down.trans g.1.down⟩, g.2 ∘ f.2)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def finDiagram (n k : Nat) : Diagram (finIndex n k) finSetCat where
  obj _ := k
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl

lemma fin_dense (k : Nat) (z : Fin k) : IsDense finSetCat (fun n => n = k) := by
  intro n
  refine .colim (finDiagram n k) (fun _ => .base rfl) ?_
  refine ⟨⟨fun i _ => i, ?_⟩, ?_⟩
  · intro i j f
    funext t
    exact f.1.down.symm
  · intro y d
    refine ⟨fun i => d.leg i z, ?_, ?_⟩
    · intro i
      funext t
      exact congrFun (d.comm (i := i) (j := i) (⟨rfl⟩, fun _ => z)) t
    · intro u h
      funext i
      exact congrFun (h i) z

lemma no_fin_dense : ¬ IsDense finSetCat (fun (n : Nat) => n = 5 ∧ n = 6) := by
  intro h
  have hz {n : finSetCat.Obj} (hn : ColimClosure finSetCat (fun (n : Nat) => n = 5 ∧ n = 6) n) : n = (0 : Nat) := by
    induction hn with
    | base hn => exact False.elim (by omega)
    | colim D _ hc ih =>
      obtain ⟨c,hc⟩ := hc
      let d : Cocone D (0 : Nat) := ⟨fun i t => Fin.cast (ih i) t, fun _ => by
        funext t
        exact Subsingleton.elim (α := Fin 0) _ _⟩
      obtain ⟨u, _⟩ := hc (0 : Nat) d
      by_contra hne
      exact (u ⟨0, Nat.pos_of_ne_zero hne⟩).elim0
  exact Nat.one_ne_zero (hz (h (1 : Nat)))

end OMA.P_mo_340144
open OMA.P_mo_340144

theorem OMA.solution : type_of% @OMA.S_mo_340144.main := by
  have hU := cube_dense bool3OpenU (by simp [bool3OpenU]) (by simp [bool3OpenU]) (by simp [bool3OpenU])
  have hV := cube_dense bool3OpenV (by simp [bool3OpenV]) (by simp [bool3OpenV]) (by simp [bool3OpenV])
  have oU := down_open bool3Poset bool3OpenU cube_downU
  have oV := down_open bool3Poset bool3OpenV cube_downV
  have h5 := fin_dense 5 ⟨0, by decide⟩
  have h6 := fin_dense 6 ⟨0, by decide⟩
  refine ⟨fun C => ⟨fun I D X hc _ => restrict_all _ (fun _ => trivial) hc,
    fun _ _ _ _ h => h.elim⟩, open_inter, dense_inter, down_open,
    ⟨?_, ⟨(true,true,false), by simp [bool3OpenU]⟩, ⟨(false,true,true), by simp [bool3OpenV]⟩,
      hU, oU, hV, oV, dense_inter _ _ _ hU hV oV, open_inter _ _ _ oU oV⟩,
    ⟨h5,h6,no_fin_dense,?_,?_⟩⟩
  · intro h
    have he : bool3OpenU (true,true,false) = bool3OpenV (true,true,false) := congrFun h _
    simp [bool3OpenU,bool3OpenV] at he
  · intro ho
    apply no_fin_dense
    intro x
    exact closure_mono (U := fun (n : Nat) => n = 6 ∧ n = 5) (fun y hy => .base ⟨hy.2,hy.1⟩) (dense_inter _ _ _ h6 h5 ho x)
  · intro ho
    exact no_fin_dense (dense_inter _ _ _ h5 h6 ho)
