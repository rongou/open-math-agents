import OMAStatements.S_mo_376110

-- Crux: For every universe u there exist C : Cat.{u, u} and A, E : Over C such
-- that Nonempty (Retract A E), E.hom.toFunctor.IsFibered, and
-- ¬ A.hom.toFunctor.IsFibered. Take C to be the walking arrow, let E have Boolean
-- labels on lower endomorphisms and upward arrows, and let A have the same
-- lower endomorphisms and only the false upward arrow.

open CategoryTheory HomotopicalAlgebra

universe u

namespace FiberedRetract

private inductive Shape
  | base | small | large

private structure Point (_ : Shape) : Type u where
  upper : Bool

private def allowed (shape : Shape) : Bool → Bool → Bool → Prop
  | false, false, tag => match shape with
    | .base => tag = true
    | _ => True
  | false, true, tag => match shape with
    | .base => tag = true
    | .small => tag = false
    | .large => True
  | true, false, _ => False
  | true, true, tag => tag = true

private structure Edge {shape : Shape} (a b : Point.{u} shape) : Type u where
  tag : Bool
  valid : allowed shape a.upper b.upper tag

private theorem edge_ext {shape : Shape} {a b : Point.{u} shape} {f g : Edge a b}
    (h : f.tag = g.tag) : f = g := by
  cases f
  cases g
  cases h
  rfl

private instance (shape : Shape) : Category.{u} (Point.{u} shape) where
  Hom := Edge
  id a := ⟨true, by
    rcases a with ⟨_ | _⟩ <;> cases shape <;> simp [allowed]⟩
  comp {a b c} f g := ⟨f.tag && g.tag, by
    have hf := f.valid
    have hg := g.valid
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
      cases shape <;> simp_all [allowed]⟩
  id_comp _ := by apply edge_ext; rfl
  comp_id _ := by apply edge_ext; exact Bool.and_true _
  assoc _ _ _ := by apply edge_ext; exact Bool.and_assoc _ _ _

private instance (a b : Point.{u} .base) : Subsingleton (a ⟶ b) := by
  constructor
  intro f g
  apply edge_ext
  have hf := f.valid
  have hg := g.valid
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp_all [allowed]

private def projection (shape : Shape) : Point.{u} shape ⥤ Point.{u} .base where
  obj a := ⟨a.upper⟩
  map {a b} f := ⟨true, by
    have hf := f.valid
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp_all [allowed]⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def inclusion : Point.{u} .small ⥤ Point.{u} .large where
  obj a := ⟨a.upper⟩
  map {a b} f := ⟨f.tag, by
    have hf := f.valid
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp_all [allowed]⟩
  map_id _ := by apply edge_ext; rfl
  map_comp _ _ := by apply edge_ext; rfl

private def collapseTag (a b t : Bool) : Bool := if !a && b then false else t

private def collapse : Point.{u} .large ⥤ Point.{u} .small where
  obj a := ⟨a.upper⟩
  map {a b} f := ⟨collapseTag a.upper b.upper f.tag, by
    have hf := f.valid
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp_all [allowed, collapseTag]⟩
  map_id a := by
    apply edge_ext
    rcases a with ⟨_ | _⟩ <;> rfl
  map_comp {a b c} f g := by
    have hf := f.valid
    have hg := g.valid
    apply edge_ext
    change collapseTag a.upper c.upper (f.tag && g.tag) =
      (collapseTag a.upper b.upper f.tag && collapseTag b.upper c.upper g.tag)
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
      simp_all [allowed, collapseTag]

private def baseArrow : (⟨false⟩ : Point.{u} .base) ⟶ ⟨true⟩ := ⟨true, rfl⟩

private def largeArrow : (⟨false⟩ : Point.{u} .large) ⟶ ⟨true⟩ := ⟨true, trivial⟩

private theorem lift_of_thin {shape : Shape} {a b : Point.{u} shape}
    (f : (projection shape).obj a ⟶ (projection shape).obj b) (g : a ⟶ b) :
    (projection shape).IsHomLift f g := by
  obtain rfl : f = (projection shape).map g := Subsingleton.elim _ _
  infer_instance

private theorem largeArrow_cartesian :
    (projection .large).IsStronglyCartesian baseArrow.{u} largeArrow.{u} where
  toIsHomLift := lift_of_thin _ _
  universal_property' := by
    intro a g f _
    rcases a with ⟨_ | _⟩
    · let lift : (⟨false⟩ : Point.{u} .large) ⟶ ⟨false⟩ := ⟨f.tag, trivial⟩
      refine ⟨lift, ⟨lift_of_thin _ _, ?_⟩, ?_⟩
      · apply edge_ext
        exact Bool.and_true _
      · intro other h
        apply edge_ext
        have htag := congrArg Edge.tag h.2
        change (other.tag && true) = f.tag at htag
        exact (Bool.and_true _).symm.trans htag
    · exact False.elim g.valid

private theorem identity_cartesian (a : Point.{u} .large) :
    (projection .large).IsStronglyCartesian (𝟙 ((projection .large).obj a)) (𝟙 a) := by
  infer_instance

private theorem large_fibered : (projection.{u} .large).IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro a R f
  rcases a with ⟨_ | _⟩ <;> rcases R with ⟨_ | _⟩
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact ⟨_, 𝟙 _, identity_cartesian _⟩
  · exact False.elim f.valid
  · obtain rfl : f = baseArrow := Subsingleton.elim _ _
    exact ⟨_, largeArrow, largeArrow_cartesian⟩
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact ⟨_, 𝟙 _, identity_cartesian _⟩

private theorem small_not_fibered : ¬ (projection.{u} .small).IsFibered := by
  intro h
  obtain ⟨a, f, hf⟩ := Functor.IsPreFibered.exists_isCartesian'
    (p := projection .small) (a := ⟨true⟩) baseArrow
  rcases a with ⟨_ | _⟩
  · let zero : (⟨false⟩ : Point.{u} .small) ⟶ ⟨false⟩ := ⟨false, trivial⟩
    have equal : zero ≫ f = 𝟙 _ ≫ f := by
      apply edge_ext
      have ht : f.tag = false := f.valid
      change (false && f.tag) = (true && f.tag)
      simp [ht]
    have hz := @Functor.IsCartesian.ext _ _ _ _ (projection .small) _ _ _ _
      baseArrow f hf _ zero (𝟙 _) (lift_of_thin _ _) (lift_of_thin _ _) equal
    exact Bool.false_ne_true (congrArg Edge.tag hz)
  · have hLift := @Functor.IsCartesian.toIsHomLift _ _ _ _ (projection .small)
      _ _ _ _ baseArrow f hf
    have hdom := @IsHomLift.domain_eq _ _ _ _ (projection .small) _ _ _ _ baseArrow f hLift
    exact Bool.false_ne_true (congrArg Point.upper hdom).symm

private def base : Cat.{u, u} := Cat.of (Point.{u} .base)

private def small : Over base.{u} := Over.mk (projection .small).toCatHom

private def large : Over base.{u} := Over.mk (projection .large).toCatHom

private def small_retract : Retract small.{u} large.{u} where
  i := Over.homMk inclusion.toCatHom (by rfl)
  r := Over.homMk collapse.toCatHom (by rfl)
  retract := by
    apply Over.OverMorphism.ext
    apply Cat.ext
    change inclusion ⋙ collapse = 𝟭 _
    refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
    intro a b f
    change HEq (collapse.map (inclusion.map f)) f
    apply heq_of_eq
    apply edge_ext
    change collapseTag a.upper b.upper f.tag = f.tag
    have hf := f.valid
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp_all [allowed, collapseTag]

private theorem fibrant_of_retract {D : Type u} [Category D] [ModelCategory D]
    {X Y : D} (r : Retract X Y) (hY : IsFibrant Y) : IsFibrant X := by
  change Fibration (Limits.terminal.from X)
  rw [fibration_iff]
  have hr : RetractArrow (Limits.terminal.from X) (Limits.terminal.from Y) :=
    { i := Arrow.homMk r.i (𝟙 _) (Limits.terminalIsTerminal.hom_ext _ _)
      r := Arrow.homMk r.r (𝟙 _) (Limits.terminalIsTerminal.hom_ext _ _)
      retract := by
        apply Arrow.hom_ext
        · exact r.retract
        · exact Category.comp_id _ }
  exact (fibrations D).of_retract hr ((fibration_iff _).1 hY)

end FiberedRetract

open FiberedRetract in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376110.main) := by
  intro h
  obtain ⟨M, hM⟩ := h base
  letI := M
  have hLarge : IsFibrant large := (hM large).1 large_fibered
  have hSmall : IsFibrant small := fibrant_of_retract small_retract hLarge
  exact small_not_fibered ((hM small).2 hSmall)
