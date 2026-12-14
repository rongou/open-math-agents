import OMAStatements.S_mo_390881

open OMA.S_mo_390881

namespace OMA.P_mo_390881

/-!
# Proof of MO 390881: Hierarchy of bicategorical sameness notions

Purely constructive proof (zero `Classical.choice`) of all 6 collapses, the complete
implication preorder, and all 6 strict separations and incomparabilities.
-/

/-! ## Section 1: 2-cell invertibility and equivalence-1-cell reflection -/

private def q0 {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    (α : B.TwoCell f g) : Prop :=
  ∃ β : B.TwoCell g f, B.vcomp β α = B.id2 f

private def q1 {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    (α : B.TwoCell f g) : Prop :=
  ∃ β : B.TwoCell g f, B.vcomp α β = B.id2 g

private lemma q2 {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    {α : B.TwoCell f g} (hl : q0 α) (hr : q1 α) : TwoCell.IsIso α := by
  rcases hl with ⟨βL, hL⟩
  rcases hr with ⟨βR, hR⟩
  have hEq : βL = βR := by
    calc
      βL = B.vcomp βL (B.id2 g) := (B.vcomp_id_right βL).symm
      _ = B.vcomp βL (B.vcomp α βR) := by rw [hR]
      _ = B.vcomp (B.vcomp βL α) βR := (B.vcomp_assoc βL α βR).symm
      _ = B.vcomp (B.id2 f) βR := by rw [hL]
      _ = βR := B.vcomp_id_left βR
  exact ⟨βL, hL, hEq ▸ hR⟩

private lemma q3 {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.id2 f) :=
  ⟨B.id2 f, B.vcomp_id_left _, B.vcomp_id_left _⟩

private lemma q4 {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    (h : f = g) : TwoCell.IsIso (eqToTwoCell h) := by
  subst h
  exact q3 f

private lemma q5 {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    (h1 : f = g) (h2 : g = h) :
    B.vcomp (eqToTwoCell h2) (eqToTwoCell h1) = eqToTwoCell (h1.trans h2) := by
  subst h1
  subst h2
  exact B.vcomp_id_left _

private lemma q6 {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (hβ : TwoCell.IsIso β) (hα : TwoCell.IsIso α) : TwoCell.IsIso (B.vcomp β α) := by
  rcases hβ with ⟨β', hβL, hβR⟩
  rcases hα with ⟨α', hαL, hαR⟩
  refine ⟨B.vcomp α' β', ?_, ?_⟩
  · rw [B.vcomp_assoc, ← B.vcomp_assoc β', hβL, B.vcomp_id_left, hαL]
  · rw [B.vcomp_assoc, ← B.vcomp_assoc α, hαR, B.vcomp_id_left, hβR]

private lemma q7 {B : Bicategory} {X Y Z : B.Obj}
    {g g' : B.Hom Y Z} {f f' : B.Hom X Y}
    {β : B.TwoCell g g'} {α : B.TwoCell f f'}
    (hβ : TwoCell.IsIso β) (hα : TwoCell.IsIso α) : TwoCell.IsIso (B.hcomp β α) := by
  rcases hβ with ⟨β', hβL, hβR⟩
  rcases hα with ⟨α', hαL, hαR⟩
  refine ⟨B.hcomp β' α', ?_, ?_⟩
  · rw [B.interchange, hβL, hαL, B.hcomp_id]
  · rw [B.interchange, hβR, hαR, B.hcomp_id]

private lemma q8 {B C : Bicategory} (F : LaxFunctor B C)
    {X Y : B.Obj} {f g : B.Hom X Y} {α : B.TwoCell f g}
    (hα : TwoCell.IsIso α) : TwoCell.IsIso (F.map2 α) := by
  rcases hα with ⟨β, hL, hR⟩
  refine ⟨F.map2 β, ?_, ?_⟩
  · rw [← F.map2_vcomp, hL, F.map2_id]
  · rw [← F.map2_vcomp, hR, F.map2_id]

private lemma q9 {B : Bicategory} {W X Y Z : B.Obj}
    (h : B.Hom Y Z) (g : B.Hom X Y) (f : B.Hom W X) :
    TwoCell.IsIso (B.assoc h g f) :=
  ⟨B.assocInv h g f, B.assoc_inv_left h g f, B.assoc_inv_right h g f⟩

private lemma q10 {B : Bicategory} {W X Y Z : B.Obj}
    (h : B.Hom Y Z) (g : B.Hom X Y) (f : B.Hom W X) :
    TwoCell.IsIso (B.assocInv h g f) :=
  ⟨B.assoc h g f, B.assoc_inv_right h g f, B.assoc_inv_left h g f⟩

private lemma q11 {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.leftUnitor f) :=
  ⟨B.leftUnitorInv f, B.leftUnitor_inv_left f, B.leftUnitor_inv_right f⟩

private lemma q12 {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.leftUnitorInv f) :=
  ⟨B.leftUnitor f, B.leftUnitor_inv_right f, B.leftUnitor_inv_left f⟩

private lemma q13 {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.rightUnitor f) :=
  ⟨B.rightUnitorInv f, B.rightUnitor_inv_left f, B.rightUnitor_inv_right f⟩

private lemma q14 {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.rightUnitorInv f) :=
  ⟨B.rightUnitor f, B.rightUnitor_inv_right f, B.rightUnitor_inv_left f⟩

private lemma q15 {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    {α : B.TwoCell f g} {β : B.TwoCell g f}
    (hL : B.vcomp β α = B.id2 f) (hR : B.vcomp α β = B.id2 g) : TwoCell.IsIso β :=
  ⟨α, hR, hL⟩

private lemma q16 {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g} (hIso : TwoCell.IsIso (B.vcomp β α)) :
    q0 α := by
  rcases hIso with ⟨γ, hL, _⟩
  exact ⟨B.vcomp γ β, by rw [B.vcomp_assoc, hL]⟩

private lemma q17 {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g} (hIso : TwoCell.IsIso (B.vcomp β α)) :
    q1 β := by
  rcases hIso with ⟨γ, _, hR⟩
  exact ⟨B.vcomp α γ, by rw [← B.vcomp_assoc, hR]⟩

private lemma q18 {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (hβ : TwoCell.IsIso β) (hβα : TwoCell.IsIso (B.vcomp β α)) : TwoCell.IsIso α := by
  rcases hβ with ⟨β', hβL, hβR⟩
  have h1 : α = B.vcomp β' (B.vcomp β α) := by
    rw [← B.vcomp_assoc, hβL, B.vcomp_id_left]
  rw [h1]
  exact q6 (q15 hβL hβR) hβα

private lemma q19 {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (hα : TwoCell.IsIso α) (hβα : TwoCell.IsIso (B.vcomp β α)) : TwoCell.IsIso β := by
  rcases hα with ⟨α', hαL, hαR⟩
  have h1 : β = B.vcomp (B.vcomp β α) α' := by
    rw [B.vcomp_assoc, hαR, B.vcomp_id_right]
  rw [h1]
  exact q6 hβα (q15 hαL hαR)

private lemma q20 {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (hα : TwoCell.IsIso α) (h : q0 (B.vcomp β α)) : q0 β := by
  rcases h with ⟨γ, hγ⟩
  rcases hα with ⟨α', _, hαR⟩
  refine ⟨B.vcomp α γ, ?_⟩
  calc
    B.vcomp (B.vcomp α γ) β
      = B.vcomp (B.vcomp α γ) (B.vcomp β (B.vcomp α α')) := by rw [hαR, B.vcomp_id_right]
    _ = B.vcomp α (B.vcomp (B.vcomp γ (B.vcomp β α)) α') := by
        simp only [B.vcomp_assoc]
    _ = B.vcomp α (B.vcomp (B.id2 f) α') := by rw [hγ]
    _ = B.id2 g := by rw [B.vcomp_id_left, hαR]

private lemma q21 {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (h : q1 (B.vcomp β α)) : q1 β := by
  rcases h with ⟨γ, hγ⟩
  exact ⟨B.vcomp α γ, by rw [← B.vcomp_assoc, hγ]⟩

/-- Left-whiskering by a 1-cell `e` with a left quasi-inverse `e'` is conjugate to `α`. -/
private lemma q22 {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom Y Z) (e' : B.Hom Z Y) (m : B.TwoCell (B.comp1 e' e) (B.id1 Y))
    (hm : TwoCell.IsIso m) {f g : B.Hom X Y} (α : B.TwoCell f g) :
    ∃ (u : B.TwoCell (B.comp1 e' (B.comp1 e f)) f)
      (v : B.TwoCell (B.comp1 e' (B.comp1 e g)) g),
      TwoCell.IsIso u ∧ TwoCell.IsIso v ∧
      B.vcomp v (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) = B.vcomp α u := by
  refine ⟨B.vcomp (B.leftUnitor f) (B.vcomp (B.hcomp m (B.id2 f)) (B.assocInv e' e f)),
          B.vcomp (B.leftUnitor g) (B.vcomp (B.hcomp m (B.id2 g)) (B.assocInv e' e g)),
          q6 (q11 f)
            (q6 (q7 hm (q3 f)) (q10 e' e f)),
          q6 (q11 g)
            (q6 (q7 hm (q3 g)) (q10 e' e g)), ?_⟩
  have ha : B.vcomp (B.assocInv e' e g) (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) =
      B.vcomp (B.hcomp (B.id2 (B.comp1 e' e)) α) (B.assocInv e' e f) := by
    have h := B.assoc_nat (B.id2 e') (B.id2 e) α
    rw [B.hcomp_id] at h
    calc
      B.vcomp (B.assocInv e' e g) (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α))
        = B.vcomp (B.assocInv e' e g)
            (B.vcomp (B.vcomp (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) (B.assoc e' e f))
              (B.assocInv e' e f)) := by
          rw [B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
      _ = B.vcomp (B.assocInv e' e g)
            (B.vcomp (B.vcomp (B.assoc e' e g) (B.hcomp (B.id2 (B.comp1 e' e)) α))
              (B.assocInv e' e f)) := by
          rw [← h]
      _ = B.vcomp (B.hcomp (B.id2 (B.comp1 e' e)) α) (B.assocInv e' e f) := by
          rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_left]
  have hmid : B.vcomp (B.hcomp m (B.id2 g)) (B.hcomp (B.id2 (B.comp1 e' e)) α) =
      B.vcomp (B.hcomp (B.id2 (B.id1 Y)) α) (B.hcomp m (B.id2 f)) := by
    rw [B.interchange, B.interchange, B.vcomp_id_right, B.vcomp_id_left,
      B.vcomp_id_left, B.vcomp_id_right]
  calc
    B.vcomp (B.vcomp (B.leftUnitor g) (B.vcomp (B.hcomp m (B.id2 g)) (B.assocInv e' e g)))
        (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α))
      = B.vcomp (B.leftUnitor g)
          (B.vcomp (B.hcomp m (B.id2 g))
            (B.vcomp (B.assocInv e' e g) (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)))) := by
        rw [B.vcomp_assoc, B.vcomp_assoc]
    _ = B.vcomp (B.leftUnitor g)
          (B.vcomp (B.vcomp (B.hcomp m (B.id2 g)) (B.hcomp (B.id2 (B.comp1 e' e)) α))
            (B.assocInv e' e f)) := by
        rw [ha, ← B.vcomp_assoc (B.hcomp m (B.id2 g))]
    _ = B.vcomp (B.vcomp (B.leftUnitor g) (B.hcomp (B.id2 (B.id1 Y)) α))
          (B.vcomp (B.hcomp m (B.id2 f)) (B.assocInv e' e f)) := by
        rw [hmid, B.vcomp_assoc, ← B.vcomp_assoc (B.leftUnitor g)]
    _ = B.vcomp α (B.vcomp (B.leftUnitor f) (B.vcomp (B.hcomp m (B.id2 f)) (B.assocInv e' e f))) := by
        rw [B.leftUnitor_nat, B.vcomp_assoc]

/-- Right-whiskering by a 1-cell `e` with a right quasi-inverse `e'` is conjugate to `α`. -/
private lemma q23 {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom X Y) (e' : B.Hom Y X) (n : B.TwoCell (B.comp1 e e') (B.id1 Y))
    (hn : TwoCell.IsIso n) {f g : B.Hom Y Z} (α : B.TwoCell f g) :
    ∃ (u : B.TwoCell (B.comp1 (B.comp1 f e) e') f)
      (v : B.TwoCell (B.comp1 (B.comp1 g e) e') g),
      TwoCell.IsIso u ∧ TwoCell.IsIso v ∧
      B.vcomp v (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e')) = B.vcomp α u := by
  refine ⟨B.vcomp (B.rightUnitor f) (B.vcomp (B.hcomp (B.id2 f) n) (B.assoc f e e')),
          B.vcomp (B.rightUnitor g) (B.vcomp (B.hcomp (B.id2 g) n) (B.assoc g e e')),
          q6 (q13 f)
            (q6 (q7 (q3 f) hn) (q9 f e e')),
          q6 (q13 g)
            (q6 (q7 (q3 g) hn) (q9 g e e')), ?_⟩
  have ha := B.assoc_nat α (B.id2 e) (B.id2 e')
  rw [B.hcomp_id] at ha
  have hmid : B.vcomp (B.hcomp (B.id2 g) n) (B.hcomp α (B.id2 (B.comp1 e e'))) =
      B.vcomp (B.hcomp α (B.id2 (B.id1 Y))) (B.hcomp (B.id2 f) n) := by
    rw [B.interchange, B.interchange, B.vcomp_id_left, B.vcomp_id_right,
      B.vcomp_id_right, B.vcomp_id_left]
  calc
    B.vcomp (B.vcomp (B.rightUnitor g) (B.vcomp (B.hcomp (B.id2 g) n) (B.assoc g e e')))
        (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e'))
      = B.vcomp (B.rightUnitor g)
          (B.vcomp (B.hcomp (B.id2 g) n)
            (B.vcomp (B.assoc g e e') (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e')))) := by
        rw [B.vcomp_assoc, B.vcomp_assoc]
    _ = B.vcomp (B.rightUnitor g)
          (B.vcomp (B.vcomp (B.hcomp (B.id2 g) n) (B.hcomp α (B.id2 (B.comp1 e e'))))
            (B.assoc f e e')) := by
        rw [ha, ← B.vcomp_assoc (B.hcomp (B.id2 g) n)]
    _ = B.vcomp (B.vcomp (B.rightUnitor g) (B.hcomp α (B.id2 (B.id1 Y))))
          (B.vcomp (B.hcomp (B.id2 f) n) (B.assoc f e e')) := by
        rw [hmid, B.vcomp_assoc, ← B.vcomp_assoc (B.rightUnitor g)]
    _ = B.vcomp α (B.vcomp (B.rightUnitor f) (B.vcomp (B.hcomp (B.id2 f) n) (B.assoc f e e'))) := by
        rw [B.rightUnitor_nat, B.vcomp_assoc]

private lemma q24 {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom Y Z) (e' : B.Hom Z Y) (m : B.TwoCell (B.comp1 e' e) (B.id1 Y))
    (hm : TwoCell.IsIso m) {f g : B.Hom X Y} {α : B.TwoCell f g}
    (h : q1 (B.hcomp (B.id2 e) α)) : q1 α := by
  rcases h with ⟨β, hβ⟩
  have h1 : q1 (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) :=
    ⟨B.hcomp (B.id2 e') β, by rw [B.interchange, B.vcomp_id_left, hβ, B.hcomp_id]⟩
  rcases q22 e e' m hm α with ⟨u, v, _, hv, hEq⟩
  have h2 : q1 (B.vcomp v (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α))) := by
    rcases hv with ⟨v', _, hvR⟩
    rcases h1 with ⟨γ, hγ⟩
    exact ⟨B.vcomp γ v', by rw [B.vcomp_assoc, ← B.vcomp_assoc _ γ, hγ, B.vcomp_id_left, hvR]⟩
  rw [hEq] at h2
  exact q21 h2

private lemma q25 {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom Y Z) (e' : B.Hom Z Y) (m : B.TwoCell (B.comp1 e' e) (B.id1 Y))
    (hm : TwoCell.IsIso m) {f g : B.Hom X Y} {α : B.TwoCell f g}
    (h : TwoCell.IsIso (B.hcomp (B.id2 e) α)) : TwoCell.IsIso α := by
  have h1 : TwoCell.IsIso (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) :=
    q7 (q3 e') h
  rcases q22 e e' m hm α with ⟨u, v, hu, hv, hEq⟩
  have h2 : TwoCell.IsIso (B.vcomp α u) := hEq ▸ q6 hv h1
  exact q19 hu h2

private lemma q26 {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom X Y) (e' : B.Hom Y X) (n : B.TwoCell (B.comp1 e e') (B.id1 Y))
    (hn : TwoCell.IsIso n) {f g : B.Hom Y Z} {α : B.TwoCell f g}
    (h : q0 (B.hcomp α (B.id2 e))) : q0 α := by
  rcases h with ⟨β, hβ⟩
  have h1 : q0 (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e')) :=
    ⟨B.hcomp β (B.id2 e'), by rw [B.interchange, B.vcomp_id_left, hβ, B.hcomp_id]⟩
  rcases q23 e e' n hn α with ⟨u, v, hu, hv, hEq⟩
  have h2 : q0 (B.vcomp v (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e'))) := by
    rcases hv with ⟨v', hvL, _⟩
    rcases h1 with ⟨γ, hγ⟩
    exact ⟨B.vcomp γ v', by rw [B.vcomp_assoc, ← B.vcomp_assoc v', hvL, B.vcomp_id_left, hγ]⟩
  rw [hEq] at h2
  exact q20 hu h2

private lemma q27 {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom X Y) (e' : B.Hom Y X) (n : B.TwoCell (B.comp1 e e') (B.id1 Y))
    (hn : TwoCell.IsIso n) {f g : B.Hom Y Z} {α : B.TwoCell f g}
    (h : TwoCell.IsIso (B.hcomp α (B.id2 e))) : TwoCell.IsIso α := by
  have h1 : TwoCell.IsIso (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e')) :=
    q7 h (q3 e')
  rcases q23 e e' n hn α with ⟨u, v, hu, hv, hEq⟩
  have h2 : TwoCell.IsIso (B.vcomp α u) := hEq ▸ q6 hv h1
  exact q19 hu h2

/-! ## Section 2: Part 1 — The 6 Collapses -/

private lemma q28 (B : Bicategory) : (idLax B).IsStrict :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

private lemma q29 (B : Bicategory) : (idLax B).IsPseudo :=
  ⟨fun g f => q3 (B.comp1 g f), fun X => q3 (B.id1 X)⟩

private lemma q30 {B C : Bicategory} {F : LaxFunctor B C}
    (h : F.IsStrict) : F.IsPseudo :=
  ⟨fun g f => by rcases h.1 g f with ⟨heq, hcomp⟩; rw [hcomp]; exact q4 heq,
   fun X => by rcases h.2 X with ⟨heq, hid⟩; rw [hid]; exact q4 heq⟩

private lemma q31 {B C : Bicategory} {F G : LaxFunctor B C}
    {α : LaxTrans F G} (h : α.IsStrict) : α.IsPseudo :=
  fun f => by rcases h f with ⟨heq, hnat⟩; rw [hnat]; exact q4 heq

private lemma q32 {B C : Bicategory}
    {F : LaxFunctor B C} {G : LaxFunctor C B} (hGF : compLax G F = idLax B)
    {X Y : B.Obj} {u v : B.Hom X Y} {α : B.TwoCell u v}
    (h : q1 (F.map2 α)) : q1 α := by
  have h1 : q1 ((compLax G F).map2 α) := by
    rcases h with ⟨β, hβ⟩
    refine ⟨G.map2 β, ?_⟩
    change B.vcomp (G.map2 (F.map2 α)) (G.map2 β) = B.id2 (G.map1 (F.map1 v))
    rw [← G.map2_vcomp, hβ, G.map2_id]
  have hGen : ∀ (H : LaxFunctor B B), H = idLax B → q1 (H.map2 α) → q1 α := by
    intro H hH hR
    subst hH
    exact hR
  exact hGen (compLax G F) hGF h1

private lemma q33 {B C : Bicategory}
    {F : LaxFunctor B C} {G : LaxFunctor C B} (hGF : compLax G F = idLax B)
    {X Y : B.Obj} {u v : B.Hom X Y} {α : B.TwoCell u v}
    (h : TwoCell.IsIso (F.map2 α)) : TwoCell.IsIso α := by
  have h1 : TwoCell.IsIso ((compLax G F).map2 α) := by
    rcases h with ⟨β, hL, hR⟩
    refine ⟨G.map2 β, ?_, ?_⟩
    · change B.vcomp (G.map2 β) (G.map2 (F.map2 α)) = B.id2 (G.map1 (F.map1 u))
      rw [← G.map2_vcomp, hL, G.map2_id]
    · change B.vcomp (G.map2 (F.map2 α)) (G.map2 β) = B.id2 (G.map1 (F.map1 v))
      rw [← G.map2_vcomp, hR, G.map2_id]
  have hGen : ∀ (H : LaxFunctor B B), H = idLax B → TwoCell.IsIso (H.map2 α) → TwoCell.IsIso α := by
    intro H hH hI
    subst hH
    exact hI
  exact hGen (compLax G F) hGF h1

private lemma q34 {B C : Bicategory}
    (F : LaxFunctor B C) (G : LaxFunctor C B)
    (hGF : compLax G F = idLax B) (hFG : compLax F G = idLax C) : F.IsPseudo := by
  have hGF_ps : (compLax G F).IsPseudo := hGF ▸ q29 B
  have hFG_ps : (compLax F G).IsPseudo := hFG ▸ q29 C
  refine ⟨fun {X Y Z} g f => ?_, fun X => ?_⟩
  · have h1 : TwoCell.IsIso (B.vcomp (G.map2 (F.comp g f)) (G.comp (F.map1 g) (F.map1 f))) :=
      hGF_ps.1 g f
    have h2 : TwoCell.IsIso
        (C.vcomp (F.map2 (G.comp (F.map1 g) (F.map1 f)))
          (F.comp (G.map1 (F.map1 g)) (G.map1 (F.map1 f)))) :=
      hFG_ps.1 (F.map1 g) (F.map1 f)
    have hL : q0 (G.comp (F.map1 g) (F.map1 f)) := q16 h1
    have hR : q1 (G.comp (F.map1 g) (F.map1 f)) :=
      q32 hGF (q17 h2)
    have hGcomp : TwoCell.IsIso (G.comp (F.map1 g) (F.map1 f)) :=
      q2 hL hR
    have hGFcomp : TwoCell.IsIso (G.map2 (F.comp g f)) :=
      q19 hGcomp h1
    exact q33 hFG hGFcomp
  · have h1 : TwoCell.IsIso (B.vcomp (G.map2 (F.id X)) (G.id (F.obj X))) := hGF_ps.2 X
    have h2 : TwoCell.IsIso (C.vcomp (F.map2 (G.id (F.obj X))) (F.id (G.obj (F.obj X)))) :=
      hFG_ps.2 (F.obj X)
    have hL : q0 (G.id (F.obj X)) := q16 h1
    have hR : q1 (G.id (F.obj X)) :=
      q32 hGF (q17 h2)
    have hGid : TwoCell.IsIso (G.id (F.obj X)) := q2 hL hR
    have hGFid : TwoCell.IsIso (G.map2 (F.id X)) := q19 hGid h1
    exact q33 hFG hGFid

private lemma q35 (B C : Bicategory) :
    IsoRel .lax B C ↔ IsoRel .pseudo B C := by
  constructor
  · rintro ⟨F, G, _, _, hGF, hFG⟩
    exact ⟨F, G, q34 F G hGF hFG, q34 G F hFG hGF, hGF, hFG⟩
  · rintro ⟨F, G, _, _, hGF, hFG⟩
    exact ⟨F, G, trivial, trivial, hGF, hFG⟩

/-- Any lax natural transformation that is an equivalence (via `CompIdMod`) is pseudonatural. -/
private lemma q36 {B C : Bicategory} {F G : LaxFunctor B C}
    (α : LaxTrans F G) (β : LaxTrans G F)
    (m : CompIdMod β α) (n : CompIdMod α β) : α.IsPseudo := by
  intro X Y f
  have hRHS_m : TwoCell.IsIso
      (C.vcomp (C.hcomp (m.app Y) (C.id2 (F.map1 f)))
        (C.vcomp (C.assocInv (β.app Y) (α.app Y) (F.map1 f))
          (C.vcomp (C.hcomp (C.id2 (β.app Y)) (α.nat f))
            (C.vcomp (C.assoc (β.app Y) (G.map1 f) (α.app X))
              (C.vcomp (C.hcomp (β.nat f) (C.id2 (α.app X)))
                (C.assocInv (F.map1 f) (β.app X) (α.app X))))))) := by
    rw [← m.nat f]
    exact q6
      (q6 (q12 (F.map1 f)) (q13 (F.map1 f)))
      (q7 (q3 (F.map1 f)) (m.isIso X))
  have hm1 := q18 (q7 (m.isIso Y) (q3 (F.map1 f))) hRHS_m
  have hm2 := q18 (q10 (β.app Y) (α.app Y) (F.map1 f)) hm1
  have hR_wh : q1 (C.hcomp (C.id2 (β.app Y)) (α.nat f)) :=
    q17 hm2
  have hR : q1 (α.nat f) :=
    q24 (β.app Y) (α.app Y) (n.app Y) (n.isIso Y) hR_wh
  have hRHS_n : TwoCell.IsIso
      (C.vcomp (C.hcomp (n.app Y) (C.id2 (G.map1 f)))
        (C.vcomp (C.assocInv (α.app Y) (β.app Y) (G.map1 f))
          (C.vcomp (C.hcomp (C.id2 (α.app Y)) (β.nat f))
            (C.vcomp (C.assoc (α.app Y) (F.map1 f) (β.app X))
              (C.vcomp (C.hcomp (α.nat f) (C.id2 (β.app X)))
                (C.assocInv (G.map1 f) (α.app X) (β.app X))))))) := by
    rw [← n.nat f]
    exact q6
      (q6 (q12 (G.map1 f)) (q13 (G.map1 f)))
      (q7 (q3 (G.map1 f)) (n.isIso X))
  have hn1 : q0 (C.vcomp (C.hcomp (α.nat f) (C.id2 (β.app X)))
      (C.assocInv (G.map1 f) (α.app X) (β.app X))) := by
    have hA : TwoCell.IsIso
        (C.vcomp
          (C.vcomp (C.hcomp (n.app Y) (C.id2 (G.map1 f)))
            (C.vcomp (C.assocInv (α.app Y) (β.app Y) (G.map1 f))
              (C.vcomp (C.hcomp (C.id2 (α.app Y)) (β.nat f))
                (C.assoc (α.app Y) (F.map1 f) (β.app X)))))
          (C.vcomp (C.hcomp (α.nat f) (C.id2 (β.app X)))
            (C.assocInv (G.map1 f) (α.app X) (β.app X)))) := by
      simpa [C.vcomp_assoc] using hRHS_n
    exact q16 hA
  have hL_wh : q0 (C.hcomp (α.nat f) (C.id2 (β.app X))) :=
    q20 (q10 (G.map1 f) (α.app X) (β.app X)) hn1
  have hL : q0 (α.nat f) :=
    q26 (β.app X) (α.app X) (m.app X) (m.isIso X) hL_wh
  exact q2 hL hR

private lemma q37 (fFl : Flavor) (B C : Bicategory) :
    EquivRel fFl .lax B C ↔ EquivRel fFl .pseudo B C := by
  constructor
  · rintro ⟨e, ⟨hL, hR, _, _⟩, _, _⟩
    exact ⟨e, ⟨hL, hR,
      q36 e.unit e.unitInv e.unitLeft e.unitRight,
      q36 e.counit e.counitInv e.counitLeft e.counitRight⟩,
      q36 e.unitInv e.unit e.unitRight e.unitLeft,
      q36 e.counitInv e.counit e.counitRight e.counitLeft⟩
  · rintro ⟨e, ⟨hL, hR, _, _⟩, _, _⟩
    exact ⟨e, ⟨hL, hR, trivial, trivial⟩, trivial, trivial⟩

/-- A lax endofunctor equivalent to `idLax B` is automatically a pseudofunctor
    and reflects `q1` and `TwoCell.IsIso` on 2-cells. -/
private lemma q38 {B : Bicategory} (T : LaxFunctor B B)
    (α : LaxTrans (idLax B) T) (β : LaxTrans T (idLax B))
    (m : CompIdMod β α) (n : CompIdMod α β) :
    T.IsPseudo ∧
    (∀ {X Y : B.Obj} {u v : B.Hom X Y} (μ : B.TwoCell u v),
      q1 (T.map2 μ) → q1 μ) ∧
    (∀ {X Y : B.Obj} {u v : B.Hom X Y} (μ : B.TwoCell u v),
      TwoCell.IsIso (T.map2 μ) → TwoCell.IsIso μ) := by
  have hα : α.IsPseudo := q36 α β m n
  refine ⟨⟨fun {X Y Z} g f => ?_, fun X => ?_⟩, fun {X Y u v} μ hR => ?_,
    fun {X Y u v} μ hI => ?_⟩
  · have hEq := α.nat_comp g f
    have hRHS : TwoCell.IsIso
        (B.vcomp (B.hcomp (B.id2 (α.app Z)) ((idLax B).comp g f))
          (B.vcomp (B.assoc (α.app Z) ((idLax B).map1 g) ((idLax B).map1 f))
            (B.vcomp (B.hcomp (α.nat g) (B.id2 ((idLax B).map1 f)))
              (B.vcomp (B.assocInv (T.map1 g) (α.app Y) ((idLax B).map1 f))
                (B.vcomp (B.hcomp (B.id2 (T.map1 g)) (α.nat f))
                  (B.assoc (T.map1 g) (T.map1 f) (α.app X))))))) :=
      q6 (q7 (q3 _) (q3 _))
        (q6 (q9 _ _ _)
          (q6 (q7 (hα g) (q3 _))
            (q6 (q10 _ _ _)
              (q6 (q7 (q3 _) (hα f)) (q9 _ _ _)))))
    rw [← hEq] at hRHS
    have hWh : TwoCell.IsIso (B.hcomp (T.comp g f) (B.id2 (α.app X))) :=
      q18 (hα (B.comp1 g f)) hRHS
    exact q27 (α.app X) (β.app X) (n.app X) (n.isIso X) hWh
  · have hEq := α.nat_id X
    have hRHS : TwoCell.IsIso
        (B.vcomp (B.hcomp (B.id2 (α.app X)) ((idLax B).id X))
          (B.vcomp (B.rightUnitorInv (α.app X)) (B.leftUnitor (α.app X)))) :=
      q6 (q7 (q3 _) (q3 _))
        (q6 (q14 _) (q11 _))
    rw [← hEq] at hRHS
    have hWh : TwoCell.IsIso (B.hcomp (T.id X) (B.id2 (α.app X))) :=
      q18 (hα (B.id1 X)) hRHS
    exact q27 (α.app X) (β.app X) (n.app X) (n.isIso X) hWh
  · have hEq := α.nat_twoCell μ
    have h1 : q1 (B.hcomp (T.map2 μ) (B.id2 (α.app X))) := by
      rcases hR with ⟨γ, hγ⟩
      exact ⟨B.hcomp γ (B.id2 (α.app X)), by rw [B.interchange, hγ, B.vcomp_id_left, B.hcomp_id]⟩
    have h2 : q1 (B.vcomp (α.nat v) (B.hcomp (T.map2 μ) (B.id2 (α.app X)))) := by
      rcases hα v with ⟨invV, _, hVR⟩
      rcases h1 with ⟨γ, hγ⟩
      exact ⟨B.vcomp γ invV, by rw [B.vcomp_assoc, ← B.vcomp_assoc _ γ, hγ, B.vcomp_id_left, hVR]⟩
    rw [hEq] at h2
    have h3 : q1 (B.hcomp (B.id2 (α.app Y)) μ) :=
      q21 h2
    exact q24 (α.app Y) (β.app Y) (m.app Y) (m.isIso Y) h3
  · have hEq := α.nat_twoCell μ
    have h1 : TwoCell.IsIso (B.vcomp (α.nat v) (B.hcomp (T.map2 μ) (B.id2 (α.app X)))) :=
      q6 (hα v) (q7 hI (q3 _))
    rw [hEq] at h1
    have h2 : TwoCell.IsIso (B.hcomp (B.id2 (α.app Y)) μ) :=
      q19 (hα u) h1
    exact q25 (α.app Y) (β.app Y) (m.app Y) (m.isIso Y) h2

private lemma q39 {B C : Bicategory} (e : BiEquivData B C) :
    e.leftAdj.IsPseudo ∧ e.rightAdj.IsPseudo := by
  have hGF := q38 (compLax e.rightAdj e.leftAdj)
    e.unit e.unitInv e.unitLeft e.unitRight
  have hFG := q38 (compLax e.leftAdj e.rightAdj)
    e.counitInv e.counit e.counitRight e.counitLeft
  have hF_reflR : ∀ {X Y : B.Obj} {u v : B.Hom X Y} (μ : B.TwoCell u v),
      q1 (e.leftAdj.map2 μ) → q1 μ := by
    intro X Y u v μ hR
    apply hGF.2.1 μ
    rcases hR with ⟨γ, hγ⟩
    refine ⟨e.rightAdj.map2 γ, ?_⟩
    change B.vcomp (e.rightAdj.map2 (e.leftAdj.map2 μ)) (e.rightAdj.map2 γ) =
      B.id2 (e.rightAdj.map1 (e.leftAdj.map1 v))
    rw [← e.rightAdj.map2_vcomp, hγ, e.rightAdj.map2_id]
  have hG_reflI : ∀ {X Y : C.Obj} {u v : C.Hom X Y} (μ : C.TwoCell u v),
      TwoCell.IsIso (e.rightAdj.map2 μ) → TwoCell.IsIso μ := by
    intro X Y u v μ hI
    apply hFG.2.2 μ
    rcases hI with ⟨γ, hL, hR⟩
    refine ⟨e.leftAdj.map2 γ, ?_, ?_⟩
    · change C.vcomp (e.leftAdj.map2 γ) (e.leftAdj.map2 (e.rightAdj.map2 μ)) =
        C.id2 (e.leftAdj.map1 (e.rightAdj.map1 u))
      rw [← e.leftAdj.map2_vcomp, hL, e.leftAdj.map2_id]
    · change C.vcomp (e.leftAdj.map2 (e.rightAdj.map2 μ)) (e.leftAdj.map2 γ) =
        C.id2 (e.leftAdj.map1 (e.rightAdj.map1 v))
      rw [← e.leftAdj.map2_vcomp, hR, e.leftAdj.map2_id]
  have hG_reflR : ∀ {X Y : C.Obj} {u v : C.Hom X Y} (μ : C.TwoCell u v),
      q1 (e.rightAdj.map2 μ) → q1 μ := by
    intro X Y u v μ hR
    apply hFG.2.1 μ
    rcases hR with ⟨γ, hγ⟩
    refine ⟨e.leftAdj.map2 γ, ?_⟩
    change C.vcomp (e.leftAdj.map2 (e.rightAdj.map2 μ)) (e.leftAdj.map2 γ) =
      C.id2 (e.leftAdj.map1 (e.rightAdj.map1 v))
    rw [← e.leftAdj.map2_vcomp, hγ, e.leftAdj.map2_id]
  have hF_reflI : ∀ {X Y : B.Obj} {u v : B.Hom X Y} (μ : B.TwoCell u v),
      TwoCell.IsIso (e.leftAdj.map2 μ) → TwoCell.IsIso μ := by
    intro X Y u v μ hI
    apply hGF.2.2 μ
    rcases hI with ⟨γ, hL, hR⟩
    refine ⟨e.rightAdj.map2 γ, ?_, ?_⟩
    · change B.vcomp (e.rightAdj.map2 γ) (e.rightAdj.map2 (e.leftAdj.map2 μ)) =
        B.id2 (e.rightAdj.map1 (e.leftAdj.map1 u))
      rw [← e.rightAdj.map2_vcomp, hL, e.rightAdj.map2_id]
    · change B.vcomp (e.rightAdj.map2 (e.leftAdj.map2 μ)) (e.rightAdj.map2 γ) =
        B.id2 (e.rightAdj.map1 (e.leftAdj.map1 v))
      rw [← e.rightAdj.map2_vcomp, hR, e.rightAdj.map2_id]
  refine ⟨⟨fun {X Y Z} g f => ?_, fun X => ?_⟩, ⟨fun {X Y Z} g f => ?_, fun X => ?_⟩⟩
  · have h1 := hGF.1.1 g f
    have h2 := hFG.1.1 (e.leftAdj.map1 g) (e.leftAdj.map1 f)
    have hL : q0 (e.rightAdj.comp (e.leftAdj.map1 g) (e.leftAdj.map1 f)) :=
      q16 h1
    have hR : q1 (e.rightAdj.comp (e.leftAdj.map1 g) (e.leftAdj.map1 f)) :=
      hF_reflR _ (q17 h2)
    have hGcomp := q2 hL hR
    exact hG_reflI _ (q19 hGcomp h1)
  · have h1 := hGF.1.2 X
    have h2 := hFG.1.2 (e.leftAdj.obj X)
    have hL : q0 (e.rightAdj.id (e.leftAdj.obj X)) := q16 h1
    have hR : q1 (e.rightAdj.id (e.leftAdj.obj X)) :=
      hF_reflR _ (q17 h2)
    have hGid := q2 hL hR
    exact hG_reflI _ (q19 hGid h1)
  · have h1 := hFG.1.1 g f
    have h2 := hGF.1.1 (e.rightAdj.map1 g) (e.rightAdj.map1 f)
    have hL : q0 (e.leftAdj.comp (e.rightAdj.map1 g) (e.rightAdj.map1 f)) :=
      q16 h1
    have hR : q1 (e.leftAdj.comp (e.rightAdj.map1 g) (e.rightAdj.map1 f)) :=
      hG_reflR _ (q17 h2)
    have hFcomp := q2 hL hR
    exact hF_reflI _ (q19 hFcomp h1)
  · have h1 := hFG.1.2 X
    have h2 := hGF.1.2 (e.rightAdj.obj X)
    have hL : q0 (e.leftAdj.id (e.rightAdj.obj X)) := q16 h1
    have hR : q1 (e.leftAdj.id (e.rightAdj.obj X)) :=
      hG_reflR _ (q17 h2)
    have hFid := q2 hL hR
    exact hF_reflI _ (q19 hFid h1)

private lemma q40 (tFl : Flavor) (B C : Bicategory) :
    EquivRel .lax tFl B C ↔ EquivRel .pseudo tFl B C := by
  constructor
  · rintro ⟨e, ⟨_, _, hU, hC⟩, hUi, hCi⟩
    have hP := q39 e
    exact ⟨e, ⟨hP.1, hP.2, hU, hC⟩, hUi, hCi⟩
  · rintro ⟨e, ⟨_, _, hU, hC⟩, hUi, hCi⟩
    exact ⟨e, ⟨trivial, trivial, hU, hC⟩, hUi, hCi⟩

/-! ## Section 3: Part 2 — Complete Implication Hierarchy -/

private lemma q41 {B C : Bicategory} {F : LaxFunctor B C}
    {f1 f2 : Flavor} (hle : Flavor.le f1 f2) (h : F.HasFlavor f1) : F.HasFlavor f2 := by
  cases f1 <;> cases f2
  · exact h
  · exact q30 h
  · exact trivial
  · exact False.elim hle
  · exact h
  · exact trivial
  · exact False.elim hle
  · exact False.elim hle
  · exact trivial

private lemma q42 {B C : Bicategory} {F G : LaxFunctor B C}
    {α : LaxTrans F G} {t1 t2 : Flavor} (hle : Flavor.le t1 t2) (h : α.HasFlavor t1) :
    α.HasFlavor t2 := by
  cases t1 <;> cases t2
  · exact h
  · exact q31 h
  · exact trivial
  · exact False.elim hle
  · exact h
  · exact trivial
  · exact False.elim hle
  · exact False.elim hle
  · exact trivial

private lemma q43 (B : Bicategory) : compLax (idLax B) (idLax B) = idLax B := by
  cases B with
  | mk Obj Hom TwoCell id1 comp1 id2 vcomp hcomp vcomp_id_left vcomp_id_right vcomp_assoc
       hcomp_id interchange assoc assocInv assoc_inv_left assoc_inv_right assoc_nat
       leftUnitor leftUnitorInv leftUnitor_inv_left leftUnitor_inv_right leftUnitor_nat
       rightUnitor rightUnitorInv rightUnitor_inv_left rightUnitor_inv_right rightUnitor_nat
       pentagon triangle =>
    unfold compLax idLax
    simp only [vcomp_id_left]

private lemma q44 (B C : Bicategory) (h : B = C) : IsoRel .strict B C := by
  subst h
  exact ⟨idLax B, idLax B, q28 B, q28 B, q43 B, q43 B⟩

/-- Kelly's coherence lemma: `leftUnitor (g ∘ f) • assoc (id1 Z) g f = leftUnitor g * id2 f`. -/
private lemma q45 {B : Bicategory} {X Y Z : B.Obj}
    (g : B.Hom Y Z) (f : B.Hom X Y) :
    B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f) =
      B.hcomp (B.leftUnitor g) (B.id2 f) := by
  have hCancelL : ∀ {u v : B.Hom X Z} (α β : B.TwoCell u v),
      B.hcomp (B.id2 (B.id1 Z)) α = B.hcomp (B.id2 (B.id1 Z)) β → α = β := by
    intro u v α β heq
    have h1 := congrArg (B.vcomp (B.leftUnitor v)) heq
    rw [B.leftUnitor_nat, B.leftUnitor_nat] at h1
    have h2 := congrArg (fun t => B.vcomp t (B.leftUnitorInv u)) h1
    simpa [B.vcomp_assoc, B.leftUnitor_inv_right, B.vcomp_id_right] using h2
  apply hCancelL
  have hStep :
      B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f)))
        (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
          (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) =
      B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.hcomp (B.leftUnitor g) (B.id2 f)))
        (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
          (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) := by
    have hSplit : B.hcomp (B.id2 (B.id1 Z)) (B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f)) =
        B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor (B.comp1 g f)))
          (B.hcomp (B.id2 (B.id1 Z)) (B.assoc (B.id1 Z) g f)) := by
      rw [B.interchange, B.vcomp_id_left]
    calc
      B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f)))
          (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
            (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f)))
        = B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor (B.comp1 g f)))
            (B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.assoc (B.id1 Z) g f))
              (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
                (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f)))) := by
          rw [hSplit, B.vcomp_assoc]
      _ = B.vcomp (B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor (B.comp1 g f)))
            (B.assoc (B.id1 Z) (B.id1 Z) (B.comp1 g f)))
            (B.assoc (B.comp1 (B.id1 Z) (B.id1 Z)) g f) := by
          rw [B.pentagon, ← B.vcomp_assoc]
      _ = B.vcomp (B.hcomp (B.rightUnitor (B.id1 Z)) (B.id2 (B.comp1 g f)))
            (B.assoc (B.comp1 (B.id1 Z) (B.id1 Z)) g f) := by
          rw [B.triangle]
      _ = B.vcomp (B.assoc (B.id1 Z) g f)
            (B.hcomp (B.hcomp (B.rightUnitor (B.id1 Z)) (B.id2 g)) (B.id2 f)) := by
          have ha := B.assoc_nat (B.rightUnitor (B.id1 Z)) (B.id2 g) (B.id2 f)
          rw [B.hcomp_id] at ha
          exact ha.symm
      _ = B.vcomp (B.assoc (B.id1 Z) g f)
            (B.vcomp (B.hcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor g)) (B.id2 f))
              (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) := by
          rw [← B.triangle (B.id1 Z) g, B.interchange, B.vcomp_id_left]
      _ = B.vcomp (B.vcomp (B.assoc (B.id1 Z) g f)
            (B.hcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor g)) (B.id2 f)))
            (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f)) := by
          rw [B.vcomp_assoc]
      _ = B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.hcomp (B.leftUnitor g) (B.id2 f)))
            (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
              (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) := by
          rw [B.assoc_nat, B.vcomp_assoc]
  have hInv : TwoCell.IsIso
      (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
        (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) :=
    q6 (q9 _ _ _) (q7 (q9 _ _ _) (q3 _))
  rcases hInv with ⟨γ, _, hR⟩
  have h2 := congrArg (fun t => B.vcomp t γ) hStep
  rw [B.vcomp_assoc, hR, B.vcomp_id_right, B.vcomp_assoc, hR, B.vcomp_id_right] at h2
  exact h2

/-- Kelly's coherence lemma: `rightUnitor (g ∘ f) = (id2 g * rightUnitor f) • assoc g f (id1 X)`. -/
private lemma q46 {B : Bicategory} {X Y Z : B.Obj}
    (g : B.Hom Y Z) (f : B.Hom X Y) :
    B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X)) =
      B.rightUnitor (B.comp1 g f) := by
  have hCancelR : ∀ {u v : B.Hom X Z} (α β : B.TwoCell u v),
      B.hcomp α (B.id2 (B.id1 X)) = B.hcomp β (B.id2 (B.id1 X)) → α = β := by
    intro u v α β heq
    have h1 := congrArg (B.vcomp (B.rightUnitor v)) heq
    rw [B.rightUnitor_nat, B.rightUnitor_nat] at h1
    have h2 := congrArg (fun t => B.vcomp t (B.rightUnitorInv u)) h1
    simpa [B.vcomp_assoc, B.rightUnitor_inv_right, B.vcomp_id_right] using h2
  apply hCancelR
  have hStep :
      B.vcomp (B.hcomp (B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X)))
          (B.id2 (B.id1 X)))
        (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)) =
      B.vcomp (B.hcomp (B.rightUnitor (B.comp1 g f)) (B.id2 (B.id1 X)))
        (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)) := by
    have hTri1 : B.vcomp (B.hcomp (B.rightUnitor (B.comp1 g f)) (B.id2 (B.id1 X)))
        (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)) =
        B.hcomp (B.id2 (B.comp1 g f)) (B.leftUnitor (B.id1 X)) := by
      rw [← B.triangle, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    have hTri2 : B.vcomp (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))
        (B.assocInv f (B.id1 X) (B.id1 X)) =
        B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X)) := by
      rw [← B.triangle, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    rw [hTri1]
    have hPent :
        B.vcomp (B.hcomp (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
          (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)) =
        B.vcomp (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))
          (B.vcomp (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
            (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
      have hp := B.pentagon g f (B.id1 X) (B.id1 X)
      calc
        B.vcomp (B.hcomp (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
            (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X))
          = B.vcomp (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))
              (B.vcomp (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
                (B.vcomp
                  (B.vcomp (B.hcomp (B.id2 g) (B.assoc f (B.id1 X) (B.id1 X)))
                    (B.vcomp (B.assoc g (B.comp1 f (B.id1 X)) (B.id1 X))
                      (B.hcomp (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))))
                  (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)))) := by
            rw [← B.vcomp_assoc (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X))),
              ← B.vcomp_assoc (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X))),
              B.interchange, B.vcomp_id_left, B.assoc_inv_left, B.hcomp_id, B.vcomp_id_left,
              ← B.vcomp_assoc (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X)),
              ← B.vcomp_assoc (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X)),
              B.assoc_inv_left, B.vcomp_id_left]
        _ = B.vcomp (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))
              (B.vcomp (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
                (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
            rw [hp, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    calc
      B.vcomp (B.hcomp (B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X)))
          (B.id2 (B.id1 X)))
        (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X))
        = B.vcomp (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X)))
            (B.vcomp (B.hcomp (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
              (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X))) := by
          rw [← B.vcomp_assoc, B.interchange, B.vcomp_id_left]
      _ = B.vcomp (B.vcomp (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X)))
            (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X)))
            (B.vcomp (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
              (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
          rw [hPent, ← B.vcomp_assoc]
      _ = B.vcomp (B.assocInv g f (B.id1 X))
            (B.vcomp (B.vcomp (B.hcomp (B.id2 g) (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X))))
                (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X))))
              (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
          have ha : B.vcomp (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X)))
              (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X)) =
              B.vcomp (B.assocInv g f (B.id1 X))
                (B.hcomp (B.id2 g) (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))) := by
            have h0 := B.assoc_nat (B.id2 g) (B.rightUnitor f) (B.id2 (B.id1 X))
            calc
              B.vcomp (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                  (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))
                = B.vcomp (B.assocInv g f (B.id1 X))
                    (B.vcomp (B.vcomp (B.assoc g f (B.id1 X))
                        (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X))))
                      (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))) := by
                  rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_left]
              _ = B.vcomp (B.assocInv g f (B.id1 X))
                    (B.hcomp (B.id2 g) (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))) := by
                  rw [h0, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
          rw [ha, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id2 g) (B.hcomp (B.rightUnitor f) _))]
      _ = B.vcomp (B.assocInv g f (B.id1 X))
            (B.vcomp (B.hcomp (B.id2 g) (B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X))))
              (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
          rw [B.interchange, B.vcomp_id_left, hTri2]
      _ = B.hcomp (B.id2 (B.comp1 g f)) (B.leftUnitor (B.id1 X)) := by
          have h0 := B.assoc_nat (B.id2 g) (B.id2 f) (B.leftUnitor (B.id1 X))
          rw [B.hcomp_id] at h0
          rw [← h0, ← B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_left]
  have h2 := congrArg (fun t => B.vcomp t (B.assoc (B.comp1 g f) (B.id1 X) (B.id1 X))) hStep
  simpa [B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_right] using h2

/-- Kelly's coherence lemma: `leftUnitor (id1 X) = rightUnitor (id1 X)`. -/
private lemma q47 {B : Bicategory} (X : B.Obj) :
    B.leftUnitor (B.id1 X) = B.rightUnitor (B.id1 X) := by
  have h1 : B.hcomp (B.id2 (B.id1 X)) (B.leftUnitor (B.id1 X)) =
      B.leftUnitor (B.comp1 (B.id1 X) (B.id1 X)) := by
    have hnat := B.leftUnitor_nat (B.leftUnitor (B.id1 X))
    have h2 := congrArg (B.vcomp (B.leftUnitorInv (B.id1 X))) hnat
    simpa [← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left] using h2
  have h2 : B.hcomp (B.leftUnitor (B.id1 X)) (B.id2 (B.id1 X)) =
      B.hcomp (B.rightUnitor (B.id1 X)) (B.id2 (B.id1 X)) := by
    rw [← q45 (B.id1 X) (B.id1 X), ← h1, B.triangle]
  have h3 := congrArg (B.vcomp (B.rightUnitor (B.id1 X))) h2
  rw [B.rightUnitor_nat, B.rightUnitor_nat] at h3
  have h4 := congrArg (fun t => B.vcomp t (B.rightUnitorInv (B.comp1 (B.id1 X) (B.id1 X)))) h3
  simpa [B.vcomp_assoc, B.rightUnitor_inv_right, B.vcomp_id_right] using h4

/-- Identity lax transformation on `idLax B`. -/
private def q48 (B : Bicategory) : LaxTrans (idLax B) (idLax B) where
  app := fun X => B.id1 X
  nat := fun f => B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)
  nat_twoCell := fun {X Y} {f g} α => by
    change B.vcomp (B.vcomp (B.leftUnitorInv g) (B.rightUnitor g)) (B.hcomp α (B.id2 (B.id1 X))) =
      B.vcomp (B.hcomp (B.id2 (B.id1 Y)) α) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
    rw [B.vcomp_assoc, B.rightUnitor_nat, ← B.vcomp_assoc]
    have hL : B.vcomp (B.leftUnitorInv g) α =
        B.vcomp (B.hcomp (B.id2 (B.id1 Y)) α) (B.leftUnitorInv f) := by
      calc
        B.vcomp (B.leftUnitorInv g) α
          = B.vcomp (B.leftUnitorInv g)
              (B.vcomp (B.vcomp α (B.leftUnitor f)) (B.leftUnitorInv f)) := by
            rw [B.vcomp_assoc, B.leftUnitor_inv_right, B.vcomp_id_right]
        _ = B.vcomp (B.leftUnitorInv g)
              (B.vcomp (B.vcomp (B.leftUnitor g) (B.hcomp (B.id2 (B.id1 Y)) α))
                (B.leftUnitorInv f)) := by
            rw [← B.leftUnitor_nat]
        _ = B.vcomp (B.hcomp (B.id2 (B.id1 Y)) α) (B.leftUnitorInv f) := by
            rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left]
    rw [hL, B.vcomp_assoc]
  nat_comp := fun {X Y Z} g f => by
    change B.vcomp (B.vcomp (B.leftUnitorInv (B.comp1 g f)) (B.rightUnitor (B.comp1 g f)))
        (B.hcomp (B.id2 (B.comp1 g f)) (B.id2 (B.id1 X))) =
      B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.id2 (B.comp1 g f)))
        (B.vcomp (B.assoc (B.id1 Z) g f)
          (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv g) (B.rightUnitor g)) (B.id2 f))
            (B.vcomp (B.assocInv g (B.id1 Y) f)
              (B.vcomp (B.hcomp (B.id2 g) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)))
                (B.assoc g f (B.id1 X))))))
    rw [B.hcomp_id, B.hcomp_id, B.vcomp_id_left, B.vcomp_id_right]
    have hLUinv : B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp (B.leftUnitorInv g) (B.id2 f)) =
        B.leftUnitorInv (B.comp1 g f) := by
      have h1 := q45 g f
      calc
        B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp (B.leftUnitorInv g) (B.id2 f))
          = B.vcomp (B.leftUnitorInv (B.comp1 g f))
              (B.vcomp (B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f))
                (B.hcomp (B.leftUnitorInv g) (B.id2 f))) := by
            rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left]
        _ = B.leftUnitorInv (B.comp1 g f) := by
            rw [h1, B.interchange, B.leftUnitor_inv_right, B.vcomp_id_left,
              B.hcomp_id, B.vcomp_id_right]
    have hTri : B.vcomp (B.hcomp (B.rightUnitor g) (B.id2 f)) (B.assocInv g (B.id1 Y) f) =
        B.hcomp (B.id2 g) (B.leftUnitor f) := by
      rw [← B.triangle g f, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    have hInt2 : B.vcomp (B.hcomp (B.id2 g) (B.leftUnitorInv f))
        (B.hcomp (B.id2 g) (B.rightUnitor f)) =
        B.hcomp (B.id2 g) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) := by
      rw [B.interchange, B.vcomp_id_left]
    calc
      B.vcomp (B.leftUnitorInv (B.comp1 g f)) (B.rightUnitor (B.comp1 g f))
        = B.vcomp (B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp (B.leftUnitorInv g) (B.id2 f)))
            (B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X))) := by
          rw [hLUinv, q46]
      _ = B.vcomp (B.assoc (B.id1 Z) g f)
            (B.vcomp (B.hcomp (B.leftUnitorInv g) (B.id2 f))
              (B.vcomp (B.hcomp (B.id2 g) (B.leftUnitor f))
                (B.vcomp (B.hcomp (B.id2 g) (B.leftUnitorInv f))
                  (B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X)))))) := by
          rw [← B.vcomp_assoc (B.hcomp (B.id2 g) (B.leftUnitor f)), B.interchange,
            B.vcomp_id_left, B.leftUnitor_inv_right, B.hcomp_id, B.vcomp_id_left, B.vcomp_assoc]
      _ = B.vcomp (B.assoc (B.id1 Z) g f)
            (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv g) (B.rightUnitor g)) (B.id2 f))
              (B.vcomp (B.assocInv g (B.id1 Y) f)
                (B.vcomp (B.hcomp (B.id2 g) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)))
                  (B.assoc g f (B.id1 X))))) := by
          rw [← hTri, ← B.vcomp_assoc (B.hcomp (B.leftUnitorInv g) (B.id2 f)),
            ← B.vcomp_assoc (B.hcomp (B.leftUnitorInv g) (B.id2 f)), B.interchange,
            B.vcomp_id_left, B.vcomp_assoc,
            ← B.vcomp_assoc (B.hcomp (B.id2 g) (B.leftUnitorInv f)), hInt2]
  nat_id := fun X => by
    change B.vcomp (B.vcomp (B.leftUnitorInv (B.id1 X)) (B.rightUnitor (B.id1 X)))
        (B.hcomp (B.id2 (B.id1 X)) (B.id2 (B.id1 X))) =
      B.vcomp (B.hcomp (B.id2 (B.id1 X)) (B.id2 (B.id1 X)))
        (B.vcomp (B.rightUnitorInv (B.id1 X)) (B.leftUnitor (B.id1 X)))
    rw [B.hcomp_id, B.vcomp_id_right, B.vcomp_id_left, ← q47 X]
    have hL : B.vcomp (B.leftUnitorInv (B.id1 X)) (B.leftUnitor (B.id1 X)) =
        B.id2 (B.comp1 (B.id1 X) (B.id1 X)) := B.leftUnitor_inv_left _
    have hR : B.vcomp (B.rightUnitorInv (B.id1 X)) (B.leftUnitor (B.id1 X)) =
        B.id2 (B.comp1 (B.id1 X) (B.id1 X)) := by
      rw [q47 X, B.rightUnitor_inv_left]
    rw [hL, hR]

private lemma q49 (B : Bicategory) : (q48 B).IsPseudo :=
  fun f => q6 (q12 f) (q13 f)

private lemma q50 {B : Bicategory} (hB : B.IsStrictlyUnital) :
    (q48 B).IsStrict := by
  intro X Y f
  rcases hB.1 f with ⟨hL, hLU⟩
  rcases hB.2 f with ⟨hR, hRU⟩
  have hLUinv : B.leftUnitorInv f = eqToTwoCell hL.symm := by
    have h2 : B.vcomp (B.leftUnitor f) (eqToTwoCell hL.symm) = B.id2 f := by
      rw [hLU, q5]
      rfl
    calc
      B.leftUnitorInv f = B.vcomp (B.leftUnitorInv f) (B.id2 f) := (B.vcomp_id_right _).symm
      _ = B.vcomp (B.leftUnitorInv f) (B.vcomp (B.leftUnitor f) (eqToTwoCell hL.symm)) := by
          rw [h2]
      _ = eqToTwoCell hL.symm := by rw [← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left]
  refine ⟨hR.trans hL.symm, ?_⟩
  change B.vcomp (B.leftUnitorInv f) (B.rightUnitor f) = eqToTwoCell (hR.trans hL.symm)
  rw [hLUinv, hRU, q5]

/-- The canonical invertible modification `q48 B ∘ q48 B ≅ q48 B`. -/
private def q51 (B : Bicategory) : CompIdMod (q48 B) (q48 B) where
  app := fun X => B.leftUnitor (B.id1 X)
  isIso := fun X => q11 (B.id1 X)
  nat := fun {X Y} f => by
    change B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
        (B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X))) =
      B.vcomp (B.hcomp (B.leftUnitor (B.id1 Y)) (B.id2 f))
        (B.vcomp (B.assocInv (B.id1 Y) (B.id1 Y) f)
          (B.vcomp (B.hcomp (B.id2 (B.id1 Y)) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)))
            (B.vcomp (B.assoc (B.id1 Y) f (B.id1 X))
              (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                (B.assocInv f (B.id1 X) (B.id1 X))))))
    have hLUinv : B.vcomp (B.hcomp (B.leftUnitor (B.id1 Y)) (B.id2 f))
        (B.assocInv (B.id1 Y) (B.id1 Y) f) = B.leftUnitor (B.comp1 (B.id1 Y) f) := by
      rw [← q45 (B.id1 Y) f, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    have hTriX : B.vcomp (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))
        (B.assocInv f (B.id1 X) (B.id1 X)) = B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X)) := by
      rw [← B.triangle f (B.id1 X), B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    have hRU : B.vcomp (B.leftUnitor (B.comp1 f (B.id1 X))) (B.assoc (B.id1 Y) f (B.id1 X)) =
        B.hcomp (B.leftUnitor f) (B.id2 (B.id1 X)) := q45 f (B.id1 X)
    calc
      B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
          (B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X)))
        = B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
            (B.vcomp (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))
              (B.assocInv f (B.id1 X) (B.id1 X))) := by
          rw [hTriX]
      _ = B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
            (B.vcomp (B.vcomp (B.hcomp (B.leftUnitor f) (B.id2 (B.id1 X)))
                (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X))))
              (B.assocInv f (B.id1 X) (B.id1 X))) := by
          rw [B.interchange, B.vcomp_id_left, ← B.vcomp_assoc (B.leftUnitor f),
            B.leftUnitor_inv_right, B.vcomp_id_left]
      _ = B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
            (B.vcomp (B.leftUnitor (B.comp1 f (B.id1 X)))
              (B.vcomp (B.assoc (B.id1 Y) f (B.id1 X))
                (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                  (B.assocInv f (B.id1 X) (B.id1 X))))) := by
          rw [← hRU, B.vcomp_assoc (B.leftUnitor _), B.vcomp_assoc (B.leftUnitor _),
            B.vcomp_assoc (B.assoc _ _ _)]
      _ = B.vcomp (B.vcomp (B.leftUnitor (B.comp1 (B.id1 Y) f))
              (B.hcomp (B.id2 (B.id1 Y)) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))))
            (B.vcomp (B.assoc (B.id1 Y) f (B.id1 X))
              (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                (B.assocInv f (B.id1 X) (B.id1 X)))) := by
          rw [← B.vcomp_assoc, B.leftUnitor_nat]
      _ = B.vcomp (B.hcomp (B.leftUnitor (B.id1 Y)) (B.id2 f))
            (B.vcomp (B.assocInv (B.id1 Y) (B.id1 Y) f)
              (B.vcomp (B.hcomp (B.id2 (B.id1 Y)) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)))
                (B.vcomp (B.assoc (B.id1 Y) f (B.id1 X))
                  (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                    (B.assocInv f (B.id1 X) (B.id1 X)))))) := by
          rw [← hLUinv, B.vcomp_assoc, B.vcomp_assoc]

private def q52 {C : Bicategory} {X1 X2 Y1 Y2 : C.Obj}
    (hX : X1 = X2) (hY : Y1 = Y2)
    {f1 g1 : C.Hom X1 Y1} {f2 g2 : C.Hom X2 Y2}
    (hf : HEq f1 f2) (hg : HEq g1 g2)
    (α : C.TwoCell f1 g1) : C.TwoCell f2 g2 := by
  subst hX; subst hY
  have hf' : f1 = f2 := eq_of_heq hf
  have hg' : g1 = g2 := eq_of_heq hg
  subst hf'; subst hg'
  exact α

private lemma q53 {C : Bicategory} {X1 X2 Y1 Y2 : C.Obj}
    (hX : X1 = X2) (hY : Y1 = Y2)
    {f1 g1 : C.Hom X1 Y1} {f2 g2 : C.Hom X2 Y2}
    (hf : HEq f1 f2) (hg : HEq g1 g2)
    {α : C.TwoCell f1 g1} (hα : TwoCell.IsIso α) :
    TwoCell.IsIso (q52 hX hY hf hg α) := by
  subst hX; subst hY
  have hf' : f1 = f2 := eq_of_heq hf
  have hg' : g1 = g2 := eq_of_heq hg
  subst hf'; subst hg'
  exact hα

/-- Constructive inverse of `F.id X` for a bicategory isomorphism `(F, G)`. -/
private lemma q54 {B C : Bicategory} {fFl tFl : Flavor}
    (hIso : IsoRel fFl B C)
    (htB : (q48 B).HasFlavor tFl) (htC : (q48 C).HasFlavor tFl) :
    EquivRel fFl tFl B C := by
  rcases hIso with ⟨F, G, hF, hG, hGF, hFG⟩
  have hGp : G.IsPseudo := q34 G F hFG hGF
  have hFp : F.IsPseudo := q34 F G hGF hFG
  have hObjB : ∀ X : B.Obj, G.obj (F.obj X) = X := fun X =>
    congrFun (congrArg LaxFunctor.obj hGF) X
  have hObjC : ∀ Y : C.Obj, F.obj (G.obj Y) = Y := fun Y =>
    congrFun (congrArg LaxFunctor.obj hFG) Y
  -- Pack unit, counit, inverses, modifications, and triangle isos via transport
  have hBuild : ∀ (T1 : LaxFunctor B B) (T2 : LaxFunctor C C),
      T1 = idLax B → T2 = idLax C →
      ∃ (u : LaxTrans (idLax B) T1) (ui : LaxTrans T1 (idLax B))
        (c : LaxTrans T2 (idLax C)) (ci : LaxTrans (idLax C) T2)
        (_ : CompIdMod ui u) (_ : CompIdMod u ui)
        (_ : CompIdMod ci c) (_ : CompIdMod c ci)
        (tL : ∀ (X : B.Obj) (hL : F.obj (T1.obj X) = T2.obj (F.obj X)),
          C.TwoCell (C.comp1 (c.app (F.obj X)) (hL ▸ F.map1 (u.app X))) (C.id1 (F.obj X)))
        (tR : ∀ (Y : C.Obj) (hR : T1.obj (G.obj Y) = G.obj (T2.obj Y)),
          B.TwoCell (B.comp1 (G.map1 (c.app Y)) (hR ▸ u.app (G.obj Y))) (B.id1 (G.obj Y))),
        u.HasFlavor tFl ∧ ui.HasFlavor tFl ∧ c.HasFlavor tFl ∧ ci.HasFlavor tFl ∧
        (∀ X hL, TwoCell.IsIso (tL X hL)) ∧ (∀ Y hR, TwoCell.IsIso (tR Y hR)) := by
    intro T1 T2 h1 h2
    subst h1
    subst h2
    let invFid : ∀ X : B.Obj, C.TwoCell (F.map1 (B.id1 X)) (C.id1 (F.obj X)) := fun X =>
      q52 (hObjC (F.obj X)) (hObjC (F.obj X))
        (by
          have hGen : ∀ (X' : B.Obj), X' = X → HEq (F.map1 (B.id1 X')) (F.map1 (B.id1 X)) := by
            intro X' hX; subst hX; rfl
          exact hGen (G.obj (F.obj X)) (hObjB X))
        (by
          have hGen : ∀ (H : LaxFunctor C C), H = idLax C →
              HEq (H.map1 (C.id1 (F.obj X))) (C.id1 (F.obj X)) := by
            intro H hH; subst hH; rfl
          exact hGen (compLax F G) hFG)
        (F.map2 (G.id (F.obj X)))
    let invGid : ∀ Y : C.Obj, B.TwoCell (G.map1 (C.id1 Y)) (B.id1 (G.obj Y)) := fun Y =>
      q52 (hObjB (G.obj Y)) (hObjB (G.obj Y))
        (by
          have hGen : ∀ (Y' : C.Obj), Y' = Y → HEq (G.map1 (C.id1 Y')) (G.map1 (C.id1 Y)) := by
            intro Y' hY; subst hY; rfl
          exact hGen (F.obj (G.obj Y)) (hObjC Y))
        (by
          have hGen : ∀ (H : LaxFunctor B B), H = idLax B →
              HEq (H.map1 (B.id1 (G.obj Y))) (B.id1 (G.obj Y)) := by
            intro H hH; subst hH; rfl
          exact hGen (compLax G F) hGF)
        (G.map2 (F.id (G.obj Y)))
    refine ⟨q48 B, q48 B, q48 C, q48 C,
      q51 B, q51 B, q51 C, q51 C,
      fun X _ => C.vcomp (C.leftUnitor (C.id1 (F.obj X)))
        (C.hcomp (C.id2 (C.id1 (F.obj X))) (invFid X)),
      fun Y _ => B.vcomp (B.rightUnitor (B.id1 (G.obj Y)))
        (B.hcomp (invGid Y) (B.id2 (B.id1 (G.obj Y)))),
      htB, htB, htC, htC,
      fun X _ => q6 (q11 _)
        (q7 (q3 _)
          (q53 _ _ _ _ (q8 F (hGp.2 (F.obj X))))),
      fun Y _ => q6 (q13 _)
        (q7
          (q53 _ _ _ _ (q8 G (hFp.2 (G.obj Y))))
          (q3 _))⟩
  rcases hBuild (compLax G F) (compLax F G) hGF hFG with
    ⟨u, ui, c, ci, uL, uR, cL, cR, tL, tR, hu, hui, hc, hci, htL, htR⟩
  exact ⟨{
    leftAdj := F
    rightAdj := G
    unit := u
    counit := c
    triLeft := fun X => tL X rfl
    triLeftIso := fun X => htL X rfl
    triRight := fun Y => tR Y rfl
    triRightIso := fun Y => htR Y rfl
    unitInv := ui
    counitInv := ci
    unitLeft := uL
    unitRight := uR
    counitLeft := cL
    counitRight := cR
  }, ⟨hF, hG, hu, hc⟩, hui, hci⟩

/-! ## Section 4: Part 3 — Concrete Separating Bicategories & Incomparabilities -/

/-! ### 4a. `StrictIso` does not imply `Eq` -/

private def q55 : Bool → Bool → Type
  | false, false => PUnit
  | false, true => PUnit
  | true, false => Empty
  | true, true => PUnit

private def q56 : {X Y Z : Bool} → q55 Y Z → q55 X Y → q55 X Z
  | false, false, false, _, _ => PUnit.unit
  | false, false, true, _, _ => PUnit.unit
  | false, true, false, e, _ => Empty.elim e
  | false, true, true, _, _ => PUnit.unit
  | true, false, false, _, e => Empty.elim e
  | true, false, true, _, e => Empty.elim e
  | true, true, false, e, _ => Empty.elim e
  | true, true, true, _, _ => PUnit.unit

private def q57 : (X : Bool) → q55 X X
  | false => PUnit.unit
  | true => PUnit.unit

private lemma q58 {X Y : Bool} (f g : q55 X Y) : f = g := by
  cases X <;> cases Y
  · cases f; cases g; rfl
  · cases f; cases g; rfl
  · exact Empty.elim f
  · cases f; cases g; rfl

/-- The walking arrow bicategory `false → true` (strict, locally discrete). -/
private def q59 : Bicategory where
  Obj := Bool
  Hom := q55
  TwoCell := fun f g => PLift (f = g)
  id1 := q57
  comp1 := q56
  id2 := fun _ => ⟨rfl⟩
  vcomp := fun β α => ⟨α.down.trans β.down⟩
  hcomp := fun β α => ⟨by rw [α.down, β.down]⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun h g f => ⟨q58 _ _⟩
  assocInv := fun h g f => ⟨q58 _ _⟩
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun f => ⟨q58 _ _⟩
  leftUnitorInv := fun f => ⟨q58 _ _⟩
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun f => ⟨q58 _ _⟩
  rightUnitorInv := fun f => ⟨q58 _ _⟩
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma q60 {P : Prop} (a b : PLift P) : a = b := by
  cases a; cases b; rfl

private lemma q61 {B C : Bicategory} (F G : LaxFunctor B C)
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap1 : ∀ {X Y} (f : B.Hom X Y), HEq (F.map1 f) (G.map1 f))
    (hmap2 : ∀ {X Y} {f g : B.Hom X Y} (α : B.TwoCell f g), HEq (F.map2 α) (G.map2 α))
    (hcomp : ∀ {X Y Z} (g : B.Hom Y Z) (f : B.Hom X Y), HEq (F.comp g f) (G.comp g f))
    (hid : ∀ X, HEq (F.id X) (G.id X)) : F = G := by
  cases F with | mk obj1 map1_1 map2_1 comp1 id1 _ _ _ _ _ _ =>
  cases G with | mk obj2 map1_2 map2_2 comp2 id2 _ _ _ _ _ _ =>
  have ho : obj1 = obj2 := funext hobj
  subst ho
  have hm1 : @map1_1 = @map1_2 := funext fun _ => funext fun _ => funext fun f => eq_of_heq (hmap1 f)
  subst hm1
  have hm2 : @map2_1 = @map2_2 :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun α => eq_of_heq (hmap2 α)
  subst hm2
  have hc : @comp1 = @comp2 :=
    funext fun _ => funext fun _ => funext fun _ => funext fun g => funext fun f => eq_of_heq (hcomp g f)
  subst hc
  have hi : id1 = id2 := funext fun X => eq_of_heq (hid X)
  subst hi
  rfl

private lemma q62 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma q63 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) :
    ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma q64 : q59.IsStrictlyUnital :=
  ⟨fun _ => ⟨q58 _ _, q60 _ _⟩,
   fun _ => ⟨q58 _ _, q60 _ _⟩⟩

private def q65 : Bool → Bool → Type
  | false, false => PUnit
  | false, true => Empty
  | true, false => PUnit
  | true, true => PUnit

private def q66 : {X Y Z : Bool} → q65 Y Z → q65 X Y → q65 X Z
  | false, false, false, _, _ => PUnit.unit
  | false, false, true, e, _ => Empty.elim e
  | false, true, false, _, e => Empty.elim e
  | false, true, true, _, e => Empty.elim e
  | true, false, false, _, _ => PUnit.unit
  | true, false, true, e, _ => Empty.elim e
  | true, true, false, _, _ => PUnit.unit
  | true, true, true, _, _ => PUnit.unit

private def q67 : (X : Bool) → q65 X X
  | false => PUnit.unit
  | true => PUnit.unit

private lemma q68 {X Y : Bool} (f g : q65 X Y) : f = g := by
  cases X <;> cases Y
  · cases f; cases g; rfl
  · exact Empty.elim f
  · cases f; cases g; rfl
  · cases f; cases g; rfl

/-- The walking arrow bicategory `true → false` (strictly isomorphic to `q59`, not equal). -/
private def q69 : Bicategory where
  Obj := Bool
  Hom := q65
  TwoCell := fun f g => PLift (f = g)
  id1 := q67
  comp1 := q66
  id2 := fun _ => ⟨rfl⟩
  vcomp := fun β α => ⟨α.down.trans β.down⟩
  hcomp := fun β α => ⟨by rw [α.down, β.down]⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun h g f => ⟨q68 _ _⟩
  assocInv := fun h g f => ⟨q68 _ _⟩
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun f => ⟨q68 _ _⟩
  leftUnitorInv := fun f => ⟨q68 _ _⟩
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun f => ⟨q68 _ _⟩
  rightUnitorInv := fun f => ⟨q68 _ _⟩
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private def q70 : {X Y : Bool} → q55 X Y → q65 (!X) (!Y)
  | false, false, _ => PUnit.unit
  | false, true, _ => PUnit.unit
  | true, false, e => Empty.elim e
  | true, true, _ => PUnit.unit

private def q71 : {X Y : Bool} → q65 X Y → q55 (!X) (!Y)
  | false, false, _ => PUnit.unit
  | false, true, e => Empty.elim e
  | true, false, _ => PUnit.unit
  | true, true, _ => PUnit.unit

private def q72 : LaxFunctor q59 q69 where
  obj := fun b => !b
  map1 := q70
  map2 := fun α => ⟨by rw [α.down]⟩
  comp := fun g f => ⟨q68 _ _⟩
  id := fun X => ⟨q68 _ _⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  comp_nat := fun _ _ => rfl
  comp_assoc := fun _ _ _ => rfl
  comp_left_unit := fun _ => rfl
  comp_right_unit := fun _ => rfl

private def q73 : LaxFunctor q69 q59 where
  obj := fun b => !b
  map1 := q71
  map2 := fun α => ⟨by rw [α.down]⟩
  comp := fun g f => ⟨q58 _ _⟩
  id := fun X => ⟨q58 _ _⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  comp_nat := fun _ _ => rfl
  comp_assoc := fun _ _ _ => rfl
  comp_left_unit := fun _ => rfl
  comp_right_unit := fun _ => rfl

private lemma q74 : ∃ B C, IsoRel .strict B C ∧ B ≠ C := by
  refine ⟨q59, q69, ⟨q72, q73, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun _ _ => ⟨q68 _ _, q60 _ _⟩,
      fun _ => ⟨q68 _ _, q60 _ _⟩⟩
  · exact ⟨fun _ _ => ⟨q58 _ _, q60 _ _⟩,
      fun _ => ⟨q58 _ _, q60 _ _⟩⟩
  · refine q61 (compLax q73 q72) (idLax q59)
      (fun b => by cases b <;> rfl)
      (fun {X Y} f => by cases X <;> cases Y <;> first | exact Empty.elim f | (cases f; rfl))
      (fun {X Y} {f g} α => by
        cases X <;> cases Y <;> first | exact Empty.elim f | (cases f; cases g; cases α; rfl))
      (fun {X Y Z} g f => by
        cases X <;> cases Y <;> cases Z <;>
          first | exact Empty.elim f | exact Empty.elim g | (cases f; cases g; rfl))
      (fun X => by cases X <;> rfl)
  · refine q61 (compLax q72 q73) (idLax q69)
      (fun b => by cases b <;> rfl)
      (fun {X Y} f => by cases X <;> cases Y <;> first | exact Empty.elim f | (cases f; rfl))
      (fun {X Y} {f g} α => by
        cases X <;> cases Y <;> first | exact Empty.elim f | (cases f; cases g; cases α; rfl))
      (fun {X Y Z} g f => by
        cases X <;> cases Y <;> cases Z <;>
          first | exact Empty.elim f | exact Empty.elim g | (cases f; cases g; rfl))
      (fun X => by cases X <;> rfl)
  · intro hEq
    have hProp : ∀ B : Bicategory,
        (∀ h : B.Obj = Bool, Nonempty (B.Hom (h.symm ▸ false) (h.symm ▸ true))) →
        B = q69 → False := by
      intro B hB hBeq
      subst hBeq
      rcases hB rfl with ⟨e⟩
      exact Empty.elim e
    exact hProp q59 (fun _ => ⟨PUnit.unit⟩) hEq

/-! ### 4b. `PseudoIso` does not imply `(Strict, Lax)-Adj` (in either direction) -/

/-- Normalized 2-cochain `φ : Fin 3 × Fin 3 → Bool` with `φ 1 1 = true`, else `false`. -/
private def q75 (a b : Fin 3) : Bool := (a == 1) && (b == 1)

/-- Coboundary 3-cocycle `α = dφ : Fin 3 × Fin 3 × Fin 3 → Bool`. -/
private def q76 (a b c : Fin 3) : Bool :=
  xor (xor (q75 b c) (q75 (a + b) c)) (xor (q75 a (b + c)) (q75 a b))

private lemma q77 (k h g f : Fin 3) :
    xor (q76 h g f) (xor (q76 k (h + g) f) (q76 k h g)) =
      xor (q76 k h (g + f)) (q76 (k + h) g f) := by
  revert k h g f
  refine q62 ?_ ?_ ?_ <;> refine q62 ?_ ?_ ?_ <;>
    refine q62 ?_ ?_ ?_ <;> refine q62 ?_ ?_ ?_ <;> rfl

private lemma q78 (g f : Fin 3) : q76 g 0 f = false := by
  revert g f
  refine q62 ?_ ?_ ?_ <;> refine q62 ?_ ?_ ?_ <;> rfl

private lemma q79 (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma q80 (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private lemma q81 (a : Bool) : xor a a = false := by
  cases a <;> rfl

private lemma q82 (a : Bool) : xor false a = a := by
  cases a <;> rfl

private lemma q83 (a : Bool) : xor a false = a := by
  cases a <;> rfl

private lemma q84 (a b c : Fin 3) : (a + b) + c = a + (b + c) := by
  revert a b c
  refine q62 ?_ ?_ ?_ <;> refine q62 ?_ ?_ ?_ <;>
    refine q62 ?_ ?_ ?_ <;> rfl

private lemma q85 (a : Fin 3) : 0 + a = a := by
  revert a; refine q62 rfl rfl rfl

private lemma q86 (a : Fin 3) : a + 0 = a := by
  revert a; refine q62 rfl rfl rfl

/-- One-object bicategory graded by `Fin 3` with 2-cell group `Bool` (`ℤ/2`) and associator `α`. -/
private def q87 (α : Fin 3 → Fin 3 → Fin 3 → Bool)
    (hPent : ∀ k h g f, xor (α h g f) (xor (α k (h + g) f) (α k h g)) =
      xor (α k h (g + f)) (α (k + h) g f))
    (hTri : ∀ g f, α g 0 f = false) : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => Fin 3
  TwoCell := fun a b => PLift (a = b) × Bool
  id1 := fun _ => 0
  comp1 := fun a b => a + b
  id2 := fun _ => (⟨rfl⟩, false)
  vcomp := fun β α => (⟨α.1.down.trans β.1.down⟩, xor β.2 α.2)
  hcomp := fun β α => (⟨by rw [α.1.down, β.1.down]⟩, xor β.2 α.2)
  vcomp_id_left := fun ⟨⟨h⟩, b⟩ => by cases h; apply Prod.ext; rfl; exact q82 b
  vcomp_id_right := fun ⟨⟨h⟩, b⟩ => by cases h; apply Prod.ext; rfl; exact q83 b
  vcomp_assoc := fun ⟨⟨h1⟩, b1⟩ ⟨⟨h2⟩, b2⟩ ⟨⟨h3⟩, b3⟩ => by
    cases h1; cases h2; cases h3; apply Prod.ext; rfl; exact q79 b1 b2 b3
  hcomp_id := fun _ _ => rfl
  interchange := fun ⟨⟨_⟩, b2⟩ ⟨⟨_⟩, b1⟩ ⟨⟨_⟩, a2⟩ ⟨⟨_⟩, a1⟩ => by
    apply Prod.ext
    · rfl
    · cases b2 <;> cases b1 <;> cases a2 <;> cases a1 <;> rfl
  assoc := fun h g f => (⟨q84 h g f⟩, α h g f)
  assocInv := fun h g f => (⟨(q84 h g f).symm⟩, α h g f)
  assoc_inv_left := fun h g f => by apply Prod.ext; rfl; exact q81 _
  assoc_inv_right := fun h g f => by apply Prod.ext; rfl; exact q81 _
  assoc_nat := fun {W X Y Z} {h h' g g' f f'} ⟨⟨hh⟩, bh⟩ ⟨⟨hg⟩, bg⟩ ⟨⟨hf⟩, bf⟩ => by
    subst hh; subst hg; subst hf
    apply Prod.ext
    · rfl
    · cases α h g f <;> cases bh <;> cases bg <;> cases bf <;> rfl
  leftUnitor := fun f => (⟨q85 f⟩, false)
  leftUnitorInv := fun f => (⟨(q85 f).symm⟩, false)
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun ⟨⟨_⟩, b⟩ => by apply Prod.ext; rfl; cases b <;> rfl
  rightUnitor := fun f => (⟨q86 f⟩, false)
  rightUnitorInv := fun f => (⟨(q86 f).symm⟩, false)
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun ⟨⟨_⟩, b⟩ => by apply Prod.ext; rfl; cases b <;> rfl
  pentagon := fun k h g f => by
    apply Prod.ext
    · rfl
    · simp only [q82, q83]
      exact hPent k h g f
  triangle := fun g f => by
    apply Prod.ext
    · rfl
    · simp only [q82, q83]
      exact hTri g f

private def q88 : Bicategory :=
  q87 (fun _ _ _ => false) (fun _ _ _ _ => rfl) (fun _ _ => rfl)

private def q89 : Bicategory :=
  q87 q76 q77 q78

private lemma q90 {α : Fin 3 → Fin 3 → Fin 3 → Bool}
    {hP hT} {a b : Fin 3} (h : a = b) :
    (⟨h⟩, false) = eqToTwoCell (B := q87 α hP hT) (X := PUnit.unit) (Y := PUnit.unit) h := by
  subst h; rfl

private lemma q91 (α : Fin 3 → Fin 3 → Fin 3 → Bool)
    (hP : ∀ k h g f, xor (α h g f) (xor (α k (h + g) f) (α k h g)) =
      xor (α k h (g + f)) (α (k + h) g f))
    (hT : ∀ g f, α g 0 f = false) : (q87 α hP hT).IsStrictlyUnital :=
  ⟨fun f => ⟨q85 f, q90 _⟩,
   fun f => ⟨q86 f, q90 _⟩⟩

private def q92 : LaxFunctor q88 q89 where
  obj := fun _ => PUnit.unit
  map1 := fun a => a
  map2 := fun μ => μ
  comp := fun a b => (⟨rfl⟩, q75 a b)
  id := fun _ => (⟨rfl⟩, false)
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  comp_nat := fun {X Y Z} {g g' f f'} ⟨⟨h1⟩, b1⟩ ⟨⟨h2⟩, b2⟩ => by
    subst h1; subst h2; apply Prod.ext; rfl
    change xor (xor b1 b2) (q75 g f) = xor (q75 g f) (xor b1 b2)
    cases q75 g f <;> cases b1 <;> cases b2 <;> rfl
  comp_assoc := fun (h g f : Fin 3) => by
    apply Prod.ext
    · rfl
    · change xor false (xor (q75 (h + g) f) (xor (q75 h g) false)) =
        xor (q75 h (g + f)) (xor (xor false (q75 g f)) (q76 h g f))
      revert h g f
      refine q62 ?_ ?_ ?_ <;> refine q62 ?_ ?_ ?_ <;>
        refine q62 ?_ ?_ ?_ <;> rfl
  comp_left_unit := fun f => by
    apply Prod.ext; rfl; revert f; refine q62 rfl rfl rfl
  comp_right_unit := fun f => by
    apply Prod.ext; rfl; revert f; refine q62 rfl rfl rfl

private def q93 : LaxFunctor q89 q88 where
  obj := fun _ => PUnit.unit
  map1 := fun a => a
  map2 := fun μ => μ
  comp := fun a b => (⟨rfl⟩, q75 a b)
  id := fun _ => (⟨rfl⟩, false)
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  comp_nat := fun {X Y Z} {g g' f f'} ⟨⟨h1⟩, b1⟩ ⟨⟨h2⟩, b2⟩ => by
    subst h1; subst h2; apply Prod.ext; rfl
    change xor (xor b1 b2) (q75 g f) = xor (q75 g f) (xor b1 b2)
    cases q75 g f <;> cases b1 <;> cases b2 <;> rfl
  comp_assoc := fun (h g f : Fin 3) => by
    apply Prod.ext
    · rfl
    · change xor (q76 h g f) (xor (q75 (h + g) f) (xor (q75 h g) false)) =
        xor (q75 h (g + f)) (xor (xor false (q75 g f)) false)
      revert h g f
      refine q62 ?_ ?_ ?_ <;> refine q62 ?_ ?_ ?_ <;>
        refine q62 ?_ ?_ ?_ <;> rfl
  comp_left_unit := fun f => by
    apply Prod.ext; rfl; revert f; refine q62 rfl rfl rfl
  comp_right_unit := fun f => by
    apply Prod.ext; rfl; revert f; refine q62 rfl rfl rfl

private lemma q94 {α : Fin 3 → Fin 3 → Fin 3 → Bool}
    {hP hT} {a b : Fin 3} (h : a = b) :
    (eqToTwoCell (B := q87 α hP hT) (X := PUnit.unit) (Y := PUnit.unit) h).2 = false := by
  subst h; rfl

/-- Any strict functor `H : q88 → q89` must map every 1-cell to `0`. -/
private lemma q95 (H : LaxFunctor q88 q89)
    (hS : H.IsStrict) : ∀ a : Fin 3,
      @Eq (Fin 3) (H.map1 (X := PUnit.unit) (Y := PUnit.unit) a) 0 := by
  let m : Fin 3 → Fin 3 := fun a => H.map1 (X := PUnit.unit) (Y := PUnit.unit) a
  have hId0 : m 0 = 0 := by
    rcases hS.2 PUnit.unit with ⟨h0, _⟩
    exact h0.symm
  have hAdd : ∀ a b : Fin 3, m (a + b) = m a + m b := fun a b => by
    rcases hS.1 (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) a b with ⟨h, _⟩
    exact h.symm
  have hCompSnd : ∀ a b : Fin 3, (H.comp (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) a b).2 = false :=
    fun a b => by
      rcases hS.1 (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) a b with ⟨h, hEq⟩
      rw [hEq]
      exact q94 h
  have hAssocEq : ∀ h g f : Fin 3, q76 (m h) (m g) (m f) = false := by
    intro h g f
    have hEq := congrArg Prod.snd
      (H.comp_assoc (W := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) h g f)
    have hMapId : (H.map2 (q88.assoc (W := PUnit.unit) (X := PUnit.unit)
        (Y := PUnit.unit) (Z := PUnit.unit) h g f)).2 = false := by
      have hA : q88.assoc (W := PUnit.unit) (X := PUnit.unit)
          (Y := PUnit.unit) (Z := PUnit.unit) h g f =
          eqToTwoCell (B := q88) (X := PUnit.unit) (Y := PUnit.unit) (q84 h g f) :=
        q90 (q84 h g f)
      rw [hA]
      have hGen : ∀ {u v : Fin 3} (heq : u = v),
          (H.map2 (eqToTwoCell (B := q88) (X := PUnit.unit) (Y := PUnit.unit) heq)).2 = false := by
        intro u v heq; subst heq
        exact congrArg Prod.snd (H.map2_id (X := PUnit.unit) (Y := PUnit.unit) u)
      exact hGen (q84 h g f)
    change xor (H.map2 (q88.assoc h g f)).2
        (xor (H.comp (h + g) f).2 (xor (H.comp h g).2 false)) =
      xor (H.comp h (g + f)).2
        (xor (xor false (H.comp g f).2) (q76 (m h) (m g) (m f))) at hEq
    rw [hMapId, hCompSnd, hCompSnd, hCompSnd, hCompSnd] at hEq
    simpa [q82, q83] using hEq.symm
  have h1_zero : m 1 = 0 := by
    have h1 : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2 := by
      rcases m 1 with ⟨val, hlt⟩
      match val with
      | 0 => left; rfl
      | 1 => right; left; rfl
      | 2 => right; right; rfl
    rcases h1 with h0 | h1 | h2
    · exact h0
    · have h2v : m 2 = 2 := by
        have := hAdd 1 1
        rw [h1] at this
        exact this
      have ha := hAssocEq 1 1 2
      rw [h1, h2v] at ha
      exact absurd ha (by decide)
    · have h2v : m 2 = 1 := by
        have := hAdd 1 1
        rw [h2] at this
        exact this
      have ha := hAssocEq 1 1 2
      rw [h2, h2v] at ha
      exact absurd ha (by decide)
  change ∀ a : Fin 3, m a = 0
  refine q62 hId0 h1_zero ?_
  have := hAdd 1 1
  rw [h1_zero] at this
  exact this

private lemma q96 :
    ∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      IsoRel .pseudo B C ∧ ¬ AdjRel .strict .lax B C ∧ ¬ AdjRel .strict .lax C B := by
  refine ⟨q88, q89,
    q91 _ _ _, q91 _ _ _,
    ⟨q92, q93, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun a b => ⟨(⟨rfl⟩, q75 a b), ?_, ?_⟩, fun _ => q3 _⟩
    · apply Prod.ext; rfl; exact q81 _
    · apply Prod.ext; rfl; exact q81 _
  · refine ⟨fun a b => ⟨(⟨rfl⟩, q75 a b), ?_, ?_⟩, fun _ => q3 _⟩
    · apply Prod.ext; rfl; exact q81 _
    · apply Prod.ext; rfl; exact q81 _
  · unfold compLax idLax q92 q93
    congr 1
    funext X Y Z g f
    apply Prod.ext; rfl; exact q81 _
  · unfold compLax idLax q92 q93
    congr 1
    funext X Y Z g f
    apply Prod.ext; rfl; exact q81 _
  · rintro ⟨a, hL, hR, _, _⟩
    have hF0 := q95 a.leftAdj hL
    have hG0 : @Eq (Fin 3) (a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 3)) 0 := by
      rcases hR.2 PUnit.unit with ⟨h0, _⟩
      exact h0.symm
    let e : Fin 3 := a.unit.app PUnit.unit
    let fl1 : Fin 3 := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 3)
    let rfl1 : Fin 3 := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) fl1
    have hNat1 : rfl1 + e = e + 1 :=
      (a.unit.nat (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 3)).1.down
    have hR0 : rfl1 = 0 := by
      have hfl : fl1 = 0 := hF0 1
      change @Eq (Fin 3) (a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) fl1) 0
      rw [hfl]
      exact hG0
    rw [hR0, q85] at hNat1
    exact q62 (P := fun x => x = x + 1 → False)
      (by decide) (by decide) (by decide) e hNat1
  · rintro ⟨a, _, hR, _, _⟩
    have hG0 := q95 a.rightAdj hR
    let e : Fin 3 := a.unit.app PUnit.unit
    let fl1 : Fin 3 := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 3)
    let rfl1 : Fin 3 := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) fl1
    have hNat1 : rfl1 + e = e + 1 :=
      (a.unit.nat (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 3)).1.down
    have hR0 : rfl1 = 0 := hG0 fl1
    rw [hR0, q85] at hNat1
    exact q62 (P := fun x => x = x + 1 → False)
      (by decide) (by decide) (by decide) e hNat1

/-! ### 4c. `(Strict, Strict)-Adj` does not imply `(Lax, Lax)-Equiv` -/

/-- The terminal bicategory `1`. -/
private def q97 : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  TwoCell := fun _ _ => PUnit
  id1 := fun _ => PUnit.unit
  comp1 := fun _ _ => PUnit.unit
  id2 := fun _ => PUnit.unit
  vcomp := fun _ _ => PUnit.unit
  hcomp := fun _ _ => PUnit.unit
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun _ _ _ => PUnit.unit
  assocInv := fun _ _ _ => PUnit.unit
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun _ => PUnit.unit
  leftUnitorInv := fun _ => PUnit.unit
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun _ => PUnit.unit
  rightUnitorInv := fun _ => PUnit.unit
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma q98 : q97.IsStrictlyUnital :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

private lemma q99 :
    ∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      AdjRel .strict .strict B C ∧ ¬ EquivRel .lax .lax B C := by
  let L : LaxFunctor q97 q59 := {
    obj := fun _ => false
    map1 := fun _ => PUnit.unit
    map2 := fun _ => ⟨rfl⟩
    comp := fun _ _ => ⟨rfl⟩
    id := fun _ => ⟨rfl⟩
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let R : LaxFunctor q59 q97 := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => PUnit.unit
    map2 := fun _ => PUnit.unit
    comp := fun _ _ => PUnit.unit
    id := fun _ => PUnit.unit
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let u : LaxTrans (idLax q97) (compLax R L) := {
    app := fun _ => PUnit.unit
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let c : LaxTrans (compLax L R) (idLax q59) := {
    app := fun b => match b with | false => PUnit.unit | true => PUnit.unit
    nat := fun _ => ⟨q58 _ _⟩
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  refine ⟨q97, q59, q98, q64,
    ⟨{
      leftAdj := L
      rightAdj := R
      unit := u
      counit := c
      triLeft := fun _ => ⟨rfl⟩
      triLeftIso := fun _ => q3 _
      triRight := fun _ => PUnit.unit
      triRightIso := fun _ => q3 _
    }, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
       ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
       fun _ => ⟨rfl, rfl⟩,
       fun _ => ⟨q58 _ _, q60 _ _⟩⟩, ?_⟩
  rintro ⟨e, _⟩
  have h1 : e.rightAdj.obj true = PUnit.unit := rfl
  have h0 : e.rightAdj.obj false = PUnit.unit := rfl
  have hx : e.leftAdj.obj PUnit.unit = false ∨ e.leftAdj.obj PUnit.unit = true := by
    cases e.leftAdj.obj PUnit.unit
    · left; rfl
    · right; rfl
  rcases hx with hF | hT
  · have hm : q59.Hom true (e.leftAdj.obj (e.rightAdj.obj true)) := e.counitInv.app true
    rw [h1, hF] at hm
    exact Empty.elim hm
  · have hm : q59.Hom (e.leftAdj.obj (e.rightAdj.obj false)) false := e.counit.app false
    rw [h0, hT] at hm
    exact Empty.elim hm

/-! ### 4d. `(Strict, Pseudo)-Equiv` does not imply `(Lax, Strict)-Adj` (in either direction) -/

/-- One-object bicategory with chaotic groupoid on `Fin 2` (addition mod 2). -/
private def q100 : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => Fin 2
  TwoCell := fun _ _ => PUnit
  id1 := fun _ => 0
  comp1 := fun a b => a + b
  id2 := fun _ => PUnit.unit
  vcomp := fun _ _ => PUnit.unit
  hcomp := fun _ _ => PUnit.unit
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun _ _ _ => PUnit.unit
  assocInv := fun _ _ _ => PUnit.unit
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun _ => PUnit.unit
  leftUnitorInv := fun _ => PUnit.unit
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun _ => PUnit.unit
  rightUnitorInv := fun _ => PUnit.unit
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma q101 : q100.IsStrictlyUnital :=
  ⟨fun f => ⟨by revert f; refine q63 rfl rfl, rfl⟩,
   fun f => ⟨by revert f; refine q63 rfl rfl, rfl⟩⟩

private lemma q102 :
    ∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      EquivRel .strict .pseudo B C ∧
      ¬ AdjRel .lax .strict B C ∧ ¬ AdjRel .lax .strict C B := by
  let L : LaxFunctor q97 q100 := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => (0 : Fin 2)
    map2 := fun _ => PUnit.unit
    comp := fun _ _ => PUnit.unit
    id := fun _ => PUnit.unit
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let R : LaxFunctor q100 q97 := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => PUnit.unit
    map2 := fun _ => PUnit.unit
    comp := fun _ _ => PUnit.unit
    id := fun _ => PUnit.unit
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let u : LaxTrans (idLax q97) (compLax R L) := {
    app := fun _ => PUnit.unit
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let ui : LaxTrans (compLax R L) (idLax q97) := {
    app := fun _ => PUnit.unit
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let c : LaxTrans (compLax L R) (idLax q100) := {
    app := fun _ => (0 : Fin 2)
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let ci : LaxTrans (idLax q100) (compLax L R) := {
    app := fun _ => (0 : Fin 2)
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  refine ⟨q97, q100, q98, q101,
    ⟨{
      leftAdj := L
      rightAdj := R
      unit := u
      counit := c
      triLeft := fun _ => PUnit.unit
      triLeftIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩
      triRight := fun _ => PUnit.unit
      triRightIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩
      unitInv := ui
      counitInv := ci
      unitLeft := { app := fun _ => PUnit.unit, isIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩,
                    nat := fun _ => rfl }
      unitRight := { app := fun _ => PUnit.unit, isIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩,
                     nat := fun _ => rfl }
      counitLeft := { app := fun _ => PUnit.unit, isIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩,
                      nat := fun _ => rfl }
      counitRight := { app := fun _ => PUnit.unit, isIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩,
                       nat := fun _ => rfl }
    }, ⟨⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
        ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
        fun _ => ⟨PUnit.unit, rfl, rfl⟩,
        fun _ => ⟨PUnit.unit, rfl, rfl⟩⟩,
       fun _ => ⟨PUnit.unit, rfl, rfl⟩,
       fun _ => ⟨PUnit.unit, rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨a, _, _, _, hcS⟩
    let e : Fin 2 := a.counit.app PUnit.unit
    let lr0 : Fin 2 := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit)
      (a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 2))
    let lr1 : Fin 2 := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit)
      (a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 2))
    rcases hcS (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 2) with ⟨h0, _⟩
    rcases hcS (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 2) with ⟨h1, _⟩
    have h0' : (0 : Fin 2) + e = e + lr0 := h0
    have h1' : (1 : Fin 2) + e = e + lr1 := h1
    have hEqR : lr0 = lr1 := rfl
    rw [hEqR] at h0'
    have h01 : (0 : Fin 2) + e = (1 : Fin 2) + e := h0'.trans h1'.symm
    exact q63 (P := fun x => (0 : Fin 2) + x = 1 + x → False)
      (by decide) (by decide) e h01
  · rintro ⟨a, _, _, huS, _⟩
    let e : Fin 2 := a.unit.app PUnit.unit
    let rl0 : Fin 2 := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit)
      (a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 2))
    let rl1 : Fin 2 := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit)
      (a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 2))
    rcases huS (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 2) with ⟨h0, _⟩
    rcases huS (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 2) with ⟨h1, _⟩
    have h0' : rl0 + e = e + (0 : Fin 2) := h0
    have h1' : rl1 + e = e + (1 : Fin 2) := h1
    have hEqL : rl0 = rl1 := rfl
    rw [hEqL] at h0'
    have h01 : e + (0 : Fin 2) = e + (1 : Fin 2) := h0'.symm.trans h1'
    exact q63 (P := fun x => x + (0 : Fin 2) = x + 1 → False)
      (by decide) (by decide) e h01

/-! ### 4e. `(Strict, Lax)-Adj` does not imply `(Lax, Pseudo)-Adj` (in either direction) -/

/-- One-object monoidal poset `(Nat, +, ≤)`. -/
private def q103 : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => Nat
  TwoCell := fun m n => PLift (m ≤ n)
  id1 := fun _ => 0
  comp1 := fun m n => m + n
  id2 := fun _ => ⟨Nat.le_refl _⟩
  vcomp := fun β α => ⟨Nat.le_trans α.down β.down⟩
  hcomp := fun β α => ⟨Nat.add_le_add β.down α.down⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun h g f => ⟨Nat.le_of_eq (Nat.add_assoc h g f)⟩
  assocInv := fun h g f => ⟨Nat.le_of_eq (Nat.add_assoc h g f).symm⟩
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun f => ⟨Nat.le_of_eq (Nat.zero_add f)⟩
  leftUnitorInv := fun f => ⟨Nat.le_of_eq (Nat.zero_add f).symm⟩
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun f => ⟨Nat.le_of_eq (Nat.add_zero f)⟩
  rightUnitorInv := fun f => ⟨Nat.le_of_eq (Nat.add_zero f).symm⟩
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma q104 : q103.IsStrictlyUnital :=
  ⟨fun f => ⟨Nat.zero_add f, rfl⟩, fun f => ⟨Nat.add_zero f, rfl⟩⟩

private lemma q105 :
    ∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      AdjRel .strict .lax B C ∧
      ¬ AdjRel .lax .pseudo B C ∧ ¬ AdjRel .lax .pseudo C B := by
  let L : LaxFunctor q103 q97 := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => PUnit.unit
    map2 := fun _ => PUnit.unit
    comp := fun _ _ => PUnit.unit
    id := fun _ => PUnit.unit
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let R : LaxFunctor q97 q103 := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => (0 : Nat)
    map2 := fun _ => ⟨Nat.le_refl 0⟩
    comp := fun _ _ => ⟨Nat.le_refl 0⟩
    id := fun _ => ⟨Nat.le_refl 0⟩
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let u : LaxTrans (idLax q103) (compLax R L) := {
    app := fun _ => (0 : Nat)
    nat := fun (n : Nat) => ⟨Nat.zero_le (0 + n)⟩
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let c : LaxTrans (compLax L R) (idLax q97) := {
    app := fun _ => PUnit.unit
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  refine ⟨q103, q97, q104, q98,
    ⟨{
      leftAdj := L
      rightAdj := R
      unit := u
      counit := c
      triLeft := fun _ => PUnit.unit
      triLeftIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩
      triRight := fun _ => ⟨Nat.le_refl _⟩
      triRightIso := fun _ => ⟨⟨Nat.le_refl _⟩, rfl, rfl⟩
    }, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
       ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
       trivial, trivial⟩, ?_, ?_⟩
  · rintro ⟨a, _, _, huP, _⟩
    let c0 : Nat := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) PUnit.unit
    let e0 : Nat := a.unit.app PUnit.unit
    have hLe : c0 + e0 ≤ e0 + (c0 + 1) :=
      (a.unit.nat (X := PUnit.unit) (Y := PUnit.unit) (c0 + 1)).down
    rcases huP (X := PUnit.unit) (Y := PUnit.unit) (c0 + 1) with ⟨inv, _, _⟩
    have hGe : e0 + (c0 + 1) ≤ c0 + e0 := inv.down
    have hEq : e0 + (c0 + 1) = e0 + c0 := by
      have := Nat.le_antisymm hGe hLe
      rw [Nat.add_comm c0 e0] at this
      exact this
    have h1 : c0 + 1 = c0 := Nat.add_left_cancel hEq
    exact Nat.succ_ne_self c0 h1
  · rintro ⟨a, _, _, _, hcP⟩
    let c0 : Nat := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) PUnit.unit
    let e0 : Nat := a.counit.app PUnit.unit
    have hLe : (c0 + 1) + e0 ≤ e0 + c0 :=
      (a.counit.nat (X := PUnit.unit) (Y := PUnit.unit) (c0 + 1)).down
    rw [Nat.add_comm e0 c0, Nat.add_assoc, Nat.add_comm 1 e0, ← Nat.add_assoc] at hLe
    exact Nat.not_succ_le_self (c0 + e0) hLe

/-! ### 4f. Structural non-collapse of lax functors in `(Lax, Lax)-Adj` -/

/-- One-object monoidal poset `(Bool × Bool, ∨, ≤)` (subsets of a 2-element set under union). -/
private def q106 (x y : Bool × Bool) : Prop :=
  (x.1 = true → y.1 = true) ∧ (x.2 = true → y.2 = true)

private def q107 (x y : Bool × Bool) : Bool × Bool :=
  (x.1 || y.1, x.2 || y.2)

private lemma q108 (x : Bool × Bool) : q106 x x := ⟨id, id⟩

private lemma q109 {x y z : Bool × Bool} (h1 : q106 x y) (h2 : q106 y z) : q106 x z :=
  ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩

private lemma q110 {x1 x2 y1 y2 : Bool × Bool} (hx : q106 x1 x2) (hy : q106 y1 y2) :
    q106 (q107 x1 y1) (q107 x2 y2) := by
  rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩; rcases y1 with ⟨c1, d1⟩; rcases y2 with ⟨c2, d2⟩
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;>
    simp_all [q106, q107]

private def q111 : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => Bool × Bool
  TwoCell := fun x y => PLift (q106 x y)
  id1 := fun _ => (false, false)
  comp1 := q107
  id2 := fun x => ⟨q108 x⟩
  vcomp := fun β α => ⟨q109 α.down β.down⟩
  hcomp := fun β α => ⟨q110 β.down α.down⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun h g f => ⟨by
    rcases h with ⟨h1, h2⟩; rcases g with ⟨g1, g2⟩; rcases f with ⟨f1, f2⟩
    cases h1 <;> cases h2 <;> cases g1 <;> cases g2 <;> cases f1 <;> cases f2 <;>
      simp [q106, q107]⟩
  assocInv := fun h g f => ⟨by
    rcases h with ⟨h1, h2⟩; rcases g with ⟨g1, g2⟩; rcases f with ⟨f1, f2⟩
    cases h1 <;> cases h2 <;> cases g1 <;> cases g2 <;> cases f1 <;> cases f2 <;>
      simp [q106, q107]⟩
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> simp [q106, q107]⟩
  leftUnitorInv := fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> simp [q106, q107]⟩
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> simp [q106, q107]⟩
  rightUnitorInv := fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> simp [q106, q107]⟩
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma q112 : q111.IsStrictlyUnital :=
  ⟨fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> rfl, rfl⟩,
   fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> rfl, rfl⟩⟩

private lemma q113 :
    ∃ (B C : Bicategory) (a : BiAdjData B C),
      B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      a.HasFlavor .lax .lax ∧ ¬ a.leftAdj.IsPseudo := by
  let L : LaxFunctor q111 q111 := {
    obj := fun _ => PUnit.unit
    map1 := fun x => (x.1 && x.2, x.1 && x.2)
    map2 := fun {X Y} {x y} α => ⟨by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases α with ⟨⟨h1, h2⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [q106]⟩
    comp := fun x y => ⟨by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp [q111, q106, q107]⟩
    id := fun _ => ⟨q108 _⟩
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let R : LaxFunctor q111 q111 := {
    obj := fun _ => PUnit.unit
    map1 := fun x => (x.1 || x.2, x.1 || x.2)
    map2 := fun {X Y} {x y} α => ⟨by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases α with ⟨⟨h1, h2⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [q106]⟩
    comp := fun x y => ⟨by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp [q111, q106, q107]⟩
    id := fun _ => ⟨q108 _⟩
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let u : LaxTrans (idLax q111) (compLax R L) := {
    app := fun _ => (false, false)
    nat := fun x => ⟨by rcases x with ⟨a, b⟩; cases a <;> cases b <;> simp [q111, q106, q107, compLax, idLax, L, R]⟩
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let c : LaxTrans (compLax L R) (idLax q111) := {
    app := fun _ => (false, false)
    nat := fun x => ⟨by rcases x with ⟨a, b⟩; cases a <;> cases b <;> simp [q111, q106, q107, compLax, idLax, L, R]⟩
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let a : BiAdjData q111 q111 := {
    leftAdj := L
    rightAdj := R
    unit := u
    counit := c
    triLeft := fun _ => ⟨q108 _⟩
    triLeftIso := fun _ => ⟨⟨q108 _⟩, rfl, rfl⟩
    triRight := fun _ => ⟨q108 _⟩
    triRightIso := fun _ => ⟨⟨q108 _⟩, rfl, rfl⟩
  }
  refine ⟨q111, q111, a, q112, q112,
    ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
  intro hP
  rcases hP.1 (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) (true, false) (false, true) with
    ⟨inv, _, _⟩
  have hFalse : false = true := inv.down.1 rfl
  exact Bool.noConfusion hFalse

end OMA.P_mo_390881

/-- Solution to MO 390881. -/
theorem OMA.solution : type_of% @OMA.S_mo_390881.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_390881.q35
  · exact OMA.P_mo_390881.q37
  · exact OMA.P_mo_390881.q40
  · exact OMA.P_mo_390881.q44
  · intro f1 f2 B C hle ⟨F, G, hF, hG, hGF, hFG⟩
    exact ⟨F, G, OMA.P_mo_390881.q41 hle hF,
      OMA.P_mo_390881.q41 hle hG, hGF, hFG⟩
  · intro fFl B C hIso
    exact OMA.P_mo_390881.q54 hIso
      (OMA.P_mo_390881.q49 B) (OMA.P_mo_390881.q49 C)
  · intro fFl B C hB hC hIso
    exact OMA.P_mo_390881.q54 hIso
      (OMA.P_mo_390881.q50 hB) (OMA.P_mo_390881.q50 hC)
  · intro f1 f2 t1 t2 B C hf ht ⟨e, ⟨hL, hR, hU, hC⟩, hUi, hCi⟩
    exact ⟨e, ⟨OMA.P_mo_390881.q41 hf hL,
      OMA.P_mo_390881.q41 hf hR,
      OMA.P_mo_390881.q42 ht hU,
      OMA.P_mo_390881.q42 ht hC⟩,
      OMA.P_mo_390881.q42 ht hUi,
      OMA.P_mo_390881.q42 ht hCi⟩
  · intro fFl tFl B C ⟨e, hAdj, _, _⟩
    exact ⟨e.toBiAdjData, hAdj⟩
  · intro f1 f2 t1 t2 B C hf ht ⟨a, hL, hR, hU, hC⟩
    exact ⟨a, OMA.P_mo_390881.q41 hf hL,
      OMA.P_mo_390881.q41 hf hR,
      OMA.P_mo_390881.q42 ht hU,
      OMA.P_mo_390881.q42 ht hC⟩
  · exact OMA.P_mo_390881.q74
  · exact OMA.P_mo_390881.q96
  · exact OMA.P_mo_390881.q99
  · exact OMA.P_mo_390881.q102
  · exact OMA.P_mo_390881.q105
  · exact OMA.P_mo_390881.q113
