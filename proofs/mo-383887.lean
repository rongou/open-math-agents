-- Upstream: statements/mo-383887.lean (declaration OMA.S_mo_383887.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_383887
import Mathlib.Order.Lattice
import Mathlib.Tactic

namespace OMA.S_mo_383887

def toLat (T : BDL) : DistribLattice T.Carrier :=
  letI : Max T.Carrier := ⟨T.sup⟩
  letI : Min T.Carrier := ⟨T.inf⟩
  letI l : Lattice T.Carrier := Lattice.mk' T.sup_comm T.sup_assoc T.inf_comm T.inf_assoc
    T.sup_inf_self T.inf_sup_self
  DistribLattice.ofInfSupLe (fun a b c => le_of_eq (T.inf_sup_left a b c))

theorem le_def (T : BDL) (a b : T.Carrier) :
    (letI := toLat T; a ≤ b) ↔ T.inf a b = a := by
  letI := toLat T
  exact inf_eq_left.symm

theorem supAC (T : BDL) (a b c d : T.Carrier) :
    T.sup (T.sup a b) (T.sup c d) = T.sup (T.sup a c) (T.sup b d) := by
  rw [T.sup_assoc, ← T.sup_assoc b, T.sup_comm b c, T.sup_assoc c, ← T.sup_assoc a]

theorem keyInf (T : BDL) (a b c e : T.Carrier)
    (h1 : (letI := toLat T; T.inf a e ≤ T.inf a b))
    (h2 : (letI := toLat T; T.inf c b ≤ T.inf a b)) :
    T.inf (T.sup a c) (T.sup b e) = T.sup (T.inf a b) (T.inf c e) := by
  letI := toLat T
  change (a ⊔ c) ⊓ (b ⊔ e) = (a ⊓ b) ⊔ (c ⊓ e)
  change a ⊓ e ≤ a ⊓ b at h1
  change c ⊓ b ≤ a ⊓ b at h2
  apply le_antisymm
  · rw [inf_sup_right, inf_sup_left, inf_sup_left]
    exact sup_le (sup_le le_sup_left (h1.trans le_sup_left))
      (sup_le (h2.trans le_sup_left) le_sup_right)
  · exact sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)

section
variable {L_Y L_X : BDL} (f : BDLHom L_Y L_X)

theorem botMem (x : L_X.Carrier) : bdlLe L_X (f.toFun L_Y.bot) x := by
  dsimp only [bdlLe]
  rw [f.map_bot, L_X.inf_comm, L_X.inf_bot]

def gmk (x : L_X.Carrier) (y : L_Y.Carrier) (h : bdlLe L_X (f.toFun y) x) :
    (gluedFrame f).Carrier := ⟨(x, y), h⟩

def gval (p : (gluedFrame f).Carrier) : L_X.Carrier × L_Y.Carrier :=
  (show { q : L_X.Carrier × L_Y.Carrier // bdlLe L_X (f.toFun q.2) q.1 } from p).val

theorem gprop (p : (gluedFrame f).Carrier) : bdlLe L_X (f.toFun (gval f p).2) (gval f p).1 :=
  (show { q : L_X.Carrier × L_Y.Carrier // bdlLe L_X (f.toFun q.2) q.1 } from p).property

theorem gext (p q : (gluedFrame f).Carrier) (h1 : (gval f p).1 = (gval f q).1)
    (h2 : (gval f p).2 = (gval f q).2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

theorem gmk_eta (p : (gluedFrame f).Carrier) : gmk f (gval f p).1 (gval f p).2 (gprop f p) = p :=
  rfl

def fwd {T : BDL} (h : BDLHom (gluedFrame f) T) : GluedPointData f T where
  openSub := h.toFun (gluedOpenElem f)
  yPoint :=
    { toFun := fun y => h.toFun (gmk f (f.toFun y) y (L_X.inf_idem _))
      map_bot := by
        rw [← h.map_bot]; congr 1; exact gext f _ _ f.map_bot rfl
      map_top := by
        rw [← h.map_top]; congr 1; exact gext f _ _ f.map_top rfl
      map_inf := fun a b => by
        rw [← h.map_inf]; congr 1; exact gext f _ _ (f.map_inf a b) rfl
      map_sup := fun a b => by
        rw [← h.map_sup]; congr 1; exact gext f _ _ (f.map_sup a b) rfl }
  xRel := fun x => h.toFun (gmk f x L_Y.bot (botMem f x))
  xRel_bot := by rw [← h.map_bot]; rfl
  xRel_top := rfl
  xRel_inf := fun a b => by
    rw [← h.map_inf]; congr 1; exact gext f _ _ rfl (L_Y.inf_bot _).symm
  xRel_sup := fun a b => by
    rw [← h.map_sup]; congr 1; exact gext f _ _ rfl (L_Y.sup_bot _).symm
  compat := fun y => by
    rw [← h.map_inf]; congr 1; exact gext f _ _ (L_X.inf_top _) (L_Y.inf_bot _)

theorem rle {T : BDL} (d : GluedPointData f T) (x : L_X.Carrier) :
    T.inf (d.xRel x) d.openSub = d.xRel x := by
  rw [← d.xRel_top, ← d.xRel_inf, L_X.inf_top]

theorem sideLe {T : BDL} (d : GluedPointData f T) (x x' : L_X.Carrier) (y : L_Y.Carrier)
    (hy : bdlLe L_X (f.toFun y) x') :
    (letI := toLat T; T.inf (d.xRel x) (d.yPoint.toFun y) ≤ T.inf (d.xRel x) (d.xRel x')) := by
  letI := toLat T
  have hru : d.xRel x ≤ d.openSub := (le_def T _ _).2 (rle f d x)
  have hc : d.yPoint.toFun y ⊓ d.openSub = d.xRel (f.toFun y) := d.compat y
  have hfx : d.xRel (f.toFun y) ≤ d.xRel x' := by
    apply (le_def T _ _).2
    rw [← d.xRel_inf]
    exact congrArg d.xRel hy
  change d.xRel x ⊓ d.yPoint.toFun y ≤ d.xRel x ⊓ d.xRel x'
  refine le_inf inf_le_left ?_
  calc d.xRel x ⊓ d.yPoint.toFun y ≤ d.yPoint.toFun y ⊓ d.openSub :=
        le_inf inf_le_right (inf_le_left.trans hru)
    _ = d.xRel (f.toFun y) := hc
    _ ≤ d.xRel x' := hfx

def bwd {T : BDL} (d : GluedPointData f T) : BDLHom (gluedFrame f) T where
  toFun p := T.sup (d.xRel (gval f p).1) (d.yPoint.toFun (gval f p).2)
  map_bot := by
    show T.sup (d.xRel L_X.bot) (d.yPoint.toFun L_Y.bot) = T.bot
    rw [d.xRel_bot, d.yPoint.map_bot, T.sup_bot]
  map_top := by
    show T.sup (d.xRel L_X.top) (d.yPoint.toFun L_Y.top) = T.top
    rw [d.yPoint.map_top, T.sup_top]
  map_inf := fun a b => by
    show T.sup (d.xRel (L_X.inf (gval f a).1 (gval f b).1)) (d.yPoint.toFun (L_Y.inf (gval f a).2 (gval f b).2)) =
      T.inf (T.sup (d.xRel (gval f a).1) (d.yPoint.toFun (gval f a).2))
        (T.sup (d.xRel (gval f b).1) (d.yPoint.toFun (gval f b).2))
    rw [d.xRel_inf, d.yPoint.map_inf]
    symm
    apply keyInf
    · exact sideLe f d _ _ _ (gprop f b)
    · have := sideLe f d (gval f b).1 (gval f a).1 (gval f a).2 (gprop f a)
      rw [T.inf_comm (d.xRel (gval f b).1), T.inf_comm (d.xRel (gval f b).1)] at this
      exact this
  map_sup := fun a b => by
    show T.sup (d.xRel (L_X.sup (gval f a).1 (gval f b).1)) (d.yPoint.toFun (L_Y.sup (gval f a).2 (gval f b).2)) =
      T.sup (T.sup (d.xRel (gval f a).1) (d.yPoint.toFun (gval f a).2))
        (T.sup (d.xRel (gval f b).1) (d.yPoint.toFun (gval f b).2))
    rw [d.xRel_sup, d.yPoint.map_sup, supAC]

theorem hom_ext' {A B : BDL} (g h : BDLHom A B) (e : ∀ x, g.toFun x = h.toFun x) : g = h := by
  cases g; cases h
  congr
  funext x
  exact e x

theorem gpd_ext {T : BDL} (d d' : GluedPointData f T) (e1 : d.openSub = d'.openSub)
    (e2 : ∀ y, d.yPoint.toFun y = d'.yPoint.toFun y) (e3 : ∀ x, d.xRel x = d'.xRel x) :
    d = d' := by
  have e2' := hom_ext' _ _ e2
  have e3' : d.xRel = d'.xRel := funext e3
  cases d; cases d'
  simp only at e1 e2' e3'
  subst e1 e2' e3'
  rfl

def equivG (T : BDL) : BDLHom (gluedFrame f) T ≃ GluedPointData f T where
  toFun := fwd f
  invFun := bwd f
  left_inv := fun h => by
    apply hom_ext'
    intro p
    show T.sup (h.toFun (gmk f (gval f p).1 L_Y.bot (botMem f _)))
      (h.toFun (gmk f (f.toFun (gval f p).2) (gval f p).2 (L_X.inf_idem _))) = h.toFun p
    rw [← h.map_sup]
    congr 1
    apply gext
    · show L_X.sup (gval f p).1 (f.toFun (gval f p).2) = (gval f p).1
      have hp : L_X.inf (f.toFun (gval f p).2) (gval f p).1 = f.toFun (gval f p).2 := gprop f p
      rw [← hp, L_X.inf_comm, L_X.sup_inf_self]
    · show L_Y.sup L_Y.bot (gval f p).2 = (gval f p).2
      rw [L_Y.sup_comm, L_Y.sup_bot]
  right_inv := fun d => by
    apply gpd_ext
    · show T.sup (d.xRel L_X.top) (d.yPoint.toFun L_Y.bot) = d.openSub
      rw [d.yPoint.map_bot, T.sup_bot, d.xRel_top]
    · intro y
      show T.sup (d.xRel (f.toFun y)) (d.yPoint.toFun y) = d.yPoint.toFun y
      rw [← d.compat, T.sup_comm, T.sup_inf_self]
    · intro x
      show T.sup (d.xRel x) (d.yPoint.toFun L_Y.bot) = d.xRel x
      rw [d.yPoint.map_bot, T.sup_bot]

instance decBool : DecidableEq boolBDL.Carrier := inferInstanceAs (DecidableEq Bool)

def toSum (d : GluedPointData f boolBDL) : BDLHom L_X boolBDL ⊕ BDLHom L_Y boolBDL :=
  if hu : d.openSub = boolBDL.top then
    Sum.inl
      { toFun := d.xRel
        map_bot := d.xRel_bot
        map_top := d.xRel_top.trans hu
        map_inf := d.xRel_inf
        map_sup := d.xRel_sup }
  else Sum.inr d.yPoint

def ofL (r : BDLHom L_X boolBDL) : GluedPointData f boolBDL where
  openSub := boolBDL.top
  yPoint := bdlComp r f
  xRel := r.toFun
  xRel_bot := r.map_bot
  xRel_top := r.map_top
  xRel_inf := r.map_inf
  xRel_sup := r.map_sup
  compat := fun _ => boolBDL.inf_top _

def ofR (q : BDLHom L_Y boolBDL) : GluedPointData f boolBDL where
  openSub := boolBDL.bot
  yPoint := q
  xRel := fun _ => boolBDL.bot
  xRel_bot := rfl
  xRel_top := rfl
  xRel_inf := fun _ _ => rfl
  xRel_sup := fun _ _ => rfl
  compat := fun _ => boolBDL.inf_bot _

def ofSum : BDLHom L_X boolBDL ⊕ BDLHom L_Y boolBDL → GluedPointData f boolBDL
  | Sum.inl r => ofL f r
  | Sum.inr q => ofR f q

theorem bool_cases (b : boolBDL.Carrier) : b = boolBDL.top ∨ b = boolBDL.bot := by
  change b = true ∨ b = false
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

def equivS : GluedPointData f boolBDL ≃ (BDLHom L_X boolBDL ⊕ BDLHom L_Y boolBDL) where
  toFun := toSum f
  invFun := ofSum f
  left_inv := fun d => by
    rcases bool_cases d.openSub with hu | hu
    · have e : toSum f d = Sum.inl
          { toFun := d.xRel
            map_bot := d.xRel_bot
            map_top := d.xRel_top.trans hu
            map_inf := d.xRel_inf
            map_sup := d.xRel_sup } := by
        unfold toSum; exact dif_pos hu
      rw [e]
      apply gpd_ext
      · exact hu.symm
      · intro y
        show d.xRel (f.toFun y) = d.yPoint.toFun y
        rw [← d.compat, hu, boolBDL.inf_top]
      · intro x; rfl
    · have hne : ¬ d.openSub = boolBDL.top := by
        rw [hu]; exact Bool.false_ne_true
      have e : toSum f d = Sum.inr d.yPoint := by
        unfold toSum; exact dif_neg hne
      rw [e]
      apply gpd_ext
      · exact hu.symm
      · intro y; rfl
      · intro x
        show boolBDL.bot = d.xRel x
        rw [← rle f d x, hu, boolBDL.inf_bot]
  right_inv := fun t => by
    cases t with
    | inl r =>
      have e : toSum f (ofL f r) = Sum.inl
          { toFun := r.toFun
            map_bot := r.map_bot
            map_top := r.map_top
            map_inf := r.map_inf
            map_sup := r.map_sup } := by
        unfold toSum; exact dif_pos rfl
      exact e
    | inr q =>
      have e : toSum f (ofR f q) = Sum.inr q := by
        unfold toSum; exact dif_neg Bool.false_ne_true
      exact e

end

end OMA.S_mo_383887

open OMA.S_mo_383887 in
theorem OMA.solution : type_of% @OMA.S_mo_383887.main := by
  have hbU : sierpBDL.bot ≠ gluedOpenElem (bdlId boolBDL) := by
    intro h
    have := congrArg (fun p => (gval (bdlId boolBDL) p).1) h
    exact Bool.false_ne_true this
  have hUt : gluedOpenElem (bdlId boolBDL) ≠ sierpBDL.top := by
    intro h
    have := congrArg (fun p => (gval (bdlId boolBDL) p).2) h
    exact Bool.false_ne_true this
  have hbt : sierpBDL.bot ≠ sierpBDL.top := by
    intro h
    have := congrArg (fun p => (gval (bdlId boolBDL) p).1) h
    exact Bool.false_ne_true this
  let p1 : BDLHom sierpBDL boolBDL :=
    { toFun := fun x => (gval (bdlId boolBDL) x).1
      map_bot := rfl
      map_top := rfl
      map_inf := fun _ _ => rfl
      map_sup := fun _ _ => rfl }
  let p2 : BDLHom sierpBDL boolBDL :=
    { toFun := fun x => (gval (bdlId boolBDL) x).2
      map_bot := rfl
      map_top := rfl
      map_inf := fun _ _ => rfl
      map_sup := fun _ _ => rfl }
  have hp : p1 ≠ p2 := by
    intro h
    have := congrArg (fun g => g.toFun (gluedOpenElem (bdlId boolBDL))) h
    exact Bool.false_ne_true this.symm
  refine ⟨fun f T => ⟨equivG f T⟩, fun f => ⟨(equivG f boolBDL).trans (equivS f)⟩,
    ⟨hbU, hUt, hbt⟩, ⟨p1, p2, hp⟩, ⟨fwd (bdlId boolBDL) (bdlId sierpBDL), ?_, ?_⟩⟩
  · exact fun h => hbU h.symm
  · exact hUt
