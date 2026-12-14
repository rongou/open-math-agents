import Mathlib.Init

/-!
# Deriving Outer-Exact (Image-Preserving) Functors (MO-463382)

Let `F : Ab → Ab` be an additive functor on abelian groups that preserves images
(equivalently, preserves both monomorphisms and epimorphisms — an outer-exact functor),
such as the motivating example `F_n(X) = nX` for a positive integer `n`.

We formalize:
1. For every outer-exact additive functor `F : Ab → Ab`, there exists a system of
   derived additive functors `L_k F` (`k ≥ 0`) together with an exactness-defect
   additive functor `I_1 F` sitting in a natural short exact sequence
   `0 → I_1 F → L_0 F → F → 0` such that:
   - `I_1 F(X)` is isomorphic to the middle homology `ker(F(p)) / im(F(i))` of any
     projective presentation `0 → K → P → X → 0` of `X`;
   - `I_1 F` and `L_{k+1} F` vanish on all projective abelian groups;
   - `F` is exact if and only if `I_1 F(X) = 0` for all `X` (in which case all
     higher `L_{k+1} F` also vanish).
2. For the motivating example `F_n(X) = nX` (`n ≥ 1`), `F_n` is outer exact,
   `L_0 F_n(X) ≅ X`, `I_1 F_n(X) ≅ X[n]` (the `n`-torsion subgroup), `L_{k+1} F_n(X) = 0`,
   and for `n ≥ 2`, `I_1 F_n(ℤ/nℤ) ≠ 0` and `F_n` is not exact.
-/

namespace OMA.S_mo_463382

universe u

/-- An abelian group in universe `u`. -/
structure AbGrp where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- Natural number scalar multiplication in an abelian group. -/
def nsmul {A : AbGrp.{u}} : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (nsmul n x) x

/-- A group homomorphism between abelian groups. -/
structure AbHom (A B : AbGrp.{u}) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Identity homomorphism of an abelian group. -/
def AbHom.id (A : AbGrp.{u}) : AbHom A A where
  toFun x := x
  map_add _ _ := rfl

/-- Composition of abelian group homomorphisms. -/
def AbHom.comp {A B C : AbGrp.{u}} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]

/-- Pointwise sum of abelian group homomorphisms. -/
def AbHom.add {A B : AbGrp.{u}} (f g : AbHom A B) : AbHom A B where
  toFun x := B.add (f.toFun x) (g.toFun x)
  map_add x y := by
    rw [f.map_add, g.map_add, B.add_assoc, ← B.add_assoc (f.toFun y),
        B.add_comm (f.toFun y) (g.toFun x), B.add_assoc, ← B.add_assoc]

/-- Isomorphism of abelian groups. -/
structure AbIso (A B : AbGrp.{u}) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- An abelian group is trivial (zero). -/
def IsZeroAb (A : AbGrp.{u}) : Prop :=
  ∀ x : A.Carrier, x = A.zero

/-- Injectivity of an abelian group homomorphism (monomorphism in `Ab`). -/
def IsInjective {A B : AbGrp.{u}} (f : AbHom A B) : Prop :=
  ∀ x y, f.toFun x = f.toFun y → x = y

/-- Surjectivity of an abelian group homomorphism (epimorphism in `Ab`). -/
def IsSurjective {A B : AbGrp.{u}} (f : AbHom A B) : Prop :=
  ∀ y, ∃ x, f.toFun x = y

/-- Exactness at the middle object `B` of `A → B → C`. -/
def IsExactAt {A B C : AbGrp.{u}} (i : AbHom A B) (p : AbHom B C) : Prop :=
  (∀ a, p.toFun (i.toFun a) = C.zero) ∧
  (∀ b, p.toFun b = C.zero → ∃ a, i.toFun a = b)

/-- A short exact sequence `0 → A → B → C → 0` of abelian groups. -/
structure ShortExactSeq where
  A : AbGrp.{u}
  B : AbGrp.{u}
  C : AbGrp.{u}
  i : AbHom A B
  p : AbHom B C
  i_inj : IsInjective i
  p_surj : IsSurjective p
  exact_mid : IsExactAt i p

/-- Projective abelian group (lifting property against all epimorphisms). -/
def IsProjective (P : AbGrp.{u}) : Prop :=
  ∀ {A B : AbGrp.{u}} (p : AbHom A B), IsSurjective p →
    ∀ (f : AbHom P B), ∃ g : AbHom P A, ∀ x, p.toFun (g.toFun x) = f.toFun x

/-- An additive functor `F : Ab → Ab`. -/
structure AddFunctor where
  obj : AbGrp.{u} → AbGrp.{u}
  map : {A B : AbGrp.{u}} → AbHom A B → AbHom (obj A) (obj B)
  map_id : ∀ A, map (AbHom.id A) = AbHom.id (obj A)
  map_comp : ∀ {A B C} (g : AbHom B C) (f : AbHom A B),
    map (AbHom.comp g f) = AbHom.comp (map g) (map f)
  map_add : ∀ {A B} (f g : AbHom A B),
    map (AbHom.add f g) = AbHom.add (map f) (map g)

/-- An additive functor is outer exact (preserves images) if it preserves both
    monomorphisms (injections) and epimorphisms (surjections). -/
def IsOuterExact (F : AddFunctor.{u}) : Prop :=
  (∀ {A B} (f : AbHom A B), IsInjective f → IsInjective (F.map f)) ∧
  (∀ {A B} (f : AbHom A B), IsSurjective f → IsSurjective (F.map f))

/-- An additive functor is exact if it maps every short exact sequence to a
    short exact sequence. -/
def IsExact (F : AddFunctor.{u}) : Prop :=
  ∀ ses : ShortExactSeq.{u},
    IsInjective (F.map ses.i) ∧ IsSurjective (F.map ses.p) ∧
    IsExactAt (F.map ses.i) (F.map ses.p)

/-- Equivalence relation on `ker(F(p))` identifying elements differing by an element
    of `im(F(i))`. -/
def MidHomRel (F : AddFunctor.{u}) (ses : ShortExactSeq.{u})
    (x y : { b : (F.obj ses.B).Carrier // (F.map ses.p).toFun b = (F.obj ses.C).zero }) : Prop :=
  ∃ a : (F.obj ses.A).Carrier,
    (F.obj ses.B).add x.val ((F.obj ses.B).neg y.val) = (F.map ses.i).toFun a

/-- The middle homology `ker(F(p)) / im(F(i))` measuring the failure of exactness
    of `F` on a short exact sequence `0 → A → B → C → 0`. -/
def MiddleHomology (F : AddFunctor.{u}) (ses : ShortExactSeq.{u}) : AbGrp.{u} where
  Carrier := Quot (MidHomRel F ses)
  zero := Quot.mk _ ⟨(F.obj ses.B).zero, by
    have h := (F.map ses.p).map_add (F.obj ses.B).zero (F.obj ses.B).zero
    rw [(F.obj ses.B).add_zero] at h
    have h2 := congrArg (fun z => (F.obj ses.C).add ((F.obj ses.C).neg ((F.map ses.p).toFun (F.obj ses.B).zero)) z) h
    rw [(F.obj ses.C).add_left_neg, ← (F.obj ses.C).add_assoc,
        (F.obj ses.C).add_left_neg, (F.obj ses.C).zero_add] at h2
    exact h2.symm⟩
  add :=
    Quot.lift
      (fun x =>
        Quot.lift
          (fun y => Quot.mk (MidHomRel F ses) ⟨(F.obj ses.B).add x.val y.val, by
            rw [(F.map ses.p).map_add, x.property, y.property, (F.obj ses.C).add_zero]⟩)
          (fun y₁ y₂ ⟨a, ha⟩ => Quot.sound ⟨a, by
            have hneg : ∀ u v : (F.obj ses.B).Carrier,
                (F.obj ses.B).neg ((F.obj ses.B).add u v) =
                  (F.obj ses.B).add ((F.obj ses.B).neg u) ((F.obj ses.B).neg v) := by
              intro u v
              have h1 : (F.obj ses.B).add
                  ((F.obj ses.B).add ((F.obj ses.B).neg u) ((F.obj ses.B).neg v))
                  ((F.obj ses.B).add u v) = (F.obj ses.B).zero := by
                rw [(F.obj ses.B).add_assoc, ← (F.obj ses.B).add_assoc ((F.obj ses.B).neg v),
                    (F.obj ses.B).add_comm ((F.obj ses.B).neg v) u, (F.obj ses.B).add_assoc u,
                    (F.obj ses.B).add_left_neg, (F.obj ses.B).add_zero, (F.obj ses.B).add_left_neg]
              have h2 := congrArg (fun z => (F.obj ses.B).add z ((F.obj ses.B).neg ((F.obj ses.B).add u v))) h1
              rw [(F.obj ses.B).zero_add, (F.obj ses.B).add_assoc,
                  (F.obj ses.B).add_comm ((F.obj ses.B).add u v),
                  (F.obj ses.B).add_left_neg, (F.obj ses.B).add_zero] at h2
              exact h2.symm
            dsimp only
            rw [hneg, (F.obj ses.B).add_assoc, ← (F.obj ses.B).add_assoc y₁.val,
                (F.obj ses.B).add_comm y₁.val ((F.obj ses.B).neg x.val),
                (F.obj ses.B).add_assoc ((F.obj ses.B).neg x.val),
                ← (F.obj ses.B).add_assoc x.val ((F.obj ses.B).neg x.val),
                (F.obj ses.B).add_comm x.val ((F.obj ses.B).neg x.val),
                (F.obj ses.B).add_left_neg, (F.obj ses.B).zero_add]
            exact ha⟩))
      (fun x₁ x₂ ⟨a, ha⟩ => by
        funext qy
        induction qy using Quot.ind with | _ y =>
        exact Quot.sound ⟨a, by
          have hneg : ∀ u v : (F.obj ses.B).Carrier,
              (F.obj ses.B).neg ((F.obj ses.B).add u v) =
                (F.obj ses.B).add ((F.obj ses.B).neg u) ((F.obj ses.B).neg v) := by
            intro u v
            have h1 : (F.obj ses.B).add
                ((F.obj ses.B).add ((F.obj ses.B).neg u) ((F.obj ses.B).neg v))
                ((F.obj ses.B).add u v) = (F.obj ses.B).zero := by
              rw [(F.obj ses.B).add_assoc, ← (F.obj ses.B).add_assoc ((F.obj ses.B).neg v),
                  (F.obj ses.B).add_comm ((F.obj ses.B).neg v) u, (F.obj ses.B).add_assoc u,
                  (F.obj ses.B).add_left_neg, (F.obj ses.B).add_zero, (F.obj ses.B).add_left_neg]
            have h2 := congrArg (fun z => (F.obj ses.B).add z ((F.obj ses.B).neg ((F.obj ses.B).add u v))) h1
            rw [(F.obj ses.B).zero_add, (F.obj ses.B).add_assoc,
                (F.obj ses.B).add_comm ((F.obj ses.B).add u v),
                (F.obj ses.B).add_left_neg, (F.obj ses.B).add_zero] at h2
            exact h2.symm
          dsimp only
          rw [hneg, (F.obj ses.B).add_assoc, ← (F.obj ses.B).add_assoc y.val,
              (F.obj ses.B).add_comm y.val ((F.obj ses.B).neg x₂.val),
              (F.obj ses.B).add_assoc ((F.obj ses.B).neg x₂.val),
              (F.obj ses.B).add_comm y.val ((F.obj ses.B).neg y.val),
              (F.obj ses.B).add_left_neg, (F.obj ses.B).add_zero]
          exact ha⟩)
  neg := Quot.lift
    (fun x => Quot.mk _ ⟨(F.obj ses.B).neg x.val, by
      have h0 : (F.map ses.p).toFun (F.obj ses.B).zero = (F.obj ses.C).zero := by
        have h := (F.map ses.p).map_add (F.obj ses.B).zero (F.obj ses.B).zero
        rw [(F.obj ses.B).add_zero] at h
        have h2 := congrArg (fun z => (F.obj ses.C).add ((F.obj ses.C).neg ((F.map ses.p).toFun (F.obj ses.B).zero)) z) h
        rw [(F.obj ses.C).add_left_neg, ← (F.obj ses.C).add_assoc,
            (F.obj ses.C).add_left_neg, (F.obj ses.C).zero_add] at h2
        exact h2.symm
      have h := (F.map ses.p).map_add ((F.obj ses.B).neg x.val) x.val
      rw [(F.obj ses.B).add_left_neg, h0, x.property, (F.obj ses.C).add_zero] at h
      exact h.symm⟩)
    (fun x y ⟨a, ha⟩ => Quot.sound ⟨(F.obj ses.A).neg a, by
      have h0 : (F.map ses.i).toFun (F.obj ses.A).zero = (F.obj ses.B).zero := by
        have h := (F.map ses.i).map_add (F.obj ses.A).zero (F.obj ses.A).zero
        rw [(F.obj ses.A).add_zero] at h
        have h2 := congrArg (fun z => (F.obj ses.B).add ((F.obj ses.B).neg ((F.map ses.i).toFun (F.obj ses.A).zero)) z) h
        rw [(F.obj ses.B).add_left_neg, ← (F.obj ses.B).add_assoc,
            (F.obj ses.B).add_left_neg, (F.obj ses.B).zero_add] at h2
        exact h2.symm
      have hni : (F.map ses.i).toFun ((F.obj ses.A).neg a) = (F.obj ses.B).neg ((F.map ses.i).toFun a) := by
        have h := (F.map ses.i).map_add ((F.obj ses.A).neg a) a
        rw [(F.obj ses.A).add_left_neg, h0] at h
        have h2 := congrArg (fun z => (F.obj ses.B).add z ((F.obj ses.B).neg ((F.map ses.i).toFun a))) h
        rw [(F.obj ses.B).zero_add, (F.obj ses.B).add_assoc,
            (F.obj ses.B).add_comm ((F.map ses.i).toFun a),
            (F.obj ses.B).add_left_neg, (F.obj ses.B).add_zero] at h2
        exact h2.symm
      have hnn : ∀ u : (F.obj ses.B).Carrier, (F.obj ses.B).neg ((F.obj ses.B).neg u) = u := by
        intro u
        have h := (F.obj ses.B).add_left_neg ((F.obj ses.B).neg u)
        have h2 := congrArg (fun z => (F.obj ses.B).add z u) h
        rw [(F.obj ses.B).zero_add, (F.obj ses.B).add_assoc,
            (F.obj ses.B).add_left_neg, (F.obj ses.B).add_zero] at h2
        exact h2
      have hneg : ∀ u v : (F.obj ses.B).Carrier,
          (F.obj ses.B).neg ((F.obj ses.B).add u v) =
            (F.obj ses.B).add ((F.obj ses.B).neg u) ((F.obj ses.B).neg v) := by
        intro u v
        have h1 : (F.obj ses.B).add
            ((F.obj ses.B).add ((F.obj ses.B).neg u) ((F.obj ses.B).neg v))
            ((F.obj ses.B).add u v) = (F.obj ses.B).zero := by
          rw [(F.obj ses.B).add_assoc, ← (F.obj ses.B).add_assoc ((F.obj ses.B).neg v),
              (F.obj ses.B).add_comm ((F.obj ses.B).neg v) u, (F.obj ses.B).add_assoc u,
              (F.obj ses.B).add_left_neg, (F.obj ses.B).add_zero, (F.obj ses.B).add_left_neg]
        have h2 := congrArg (fun z => (F.obj ses.B).add z ((F.obj ses.B).neg ((F.obj ses.B).add u v))) h1
        rw [(F.obj ses.B).zero_add, (F.obj ses.B).add_assoc,
            (F.obj ses.B).add_comm ((F.obj ses.B).add u v),
            (F.obj ses.B).add_left_neg, (F.obj ses.B).add_zero] at h2
        exact h2.symm
      dsimp only
      rw [hni, ← ha, hneg, hnn]⟩)
  add_assoc x y z := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    induction z using Quot.ind with | _ z =>
    apply congrArg (Quot.mk _)
    exact Subtype.ext ((F.obj ses.B).add_assoc x.val y.val z.val)
  zero_add x := by
    induction x using Quot.ind with | _ x =>
    apply congrArg (Quot.mk _)
    exact Subtype.ext ((F.obj ses.B).zero_add x.val)
  add_zero x := by
    induction x using Quot.ind with | _ x =>
    apply congrArg (Quot.mk _)
    exact Subtype.ext ((F.obj ses.B).add_zero x.val)
  add_comm x y := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    apply congrArg (Quot.mk _)
    exact Subtype.ext ((F.obj ses.B).add_comm x.val y.val)
  add_left_neg x := by
    induction x using Quot.ind with | _ x =>
    apply congrArg (Quot.mk _)
    exact Subtype.ext ((F.obj ses.B).add_left_neg x.val)

/-- The image subgroup `nX = {y ∈ X | ∃ x ∈ X, n · x = y}`. -/
def mulImageGrp (n : Nat) (X : AbGrp.{u}) : AbGrp.{u} where
  Carrier := { y : X.Carrier // ∃ x : X.Carrier, nsmul n x = y }
  zero := ⟨X.zero, ⟨X.zero, by
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [nsmul]; rw [ih, X.add_zero]⟩⟩
  add a b := ⟨X.add a.val b.val, by
    rcases a.property with ⟨x, hx⟩
    rcases b.property with ⟨y, hy⟩
    refine ⟨X.add x y, ?_⟩
    rw [← hx, ← hy]
    have hmul : ∀ m (u v : X.Carrier), nsmul m (X.add u v) = X.add (nsmul m u) (nsmul m v) := by
      intro m u v
      induction m with
      | zero => exact (X.add_zero X.zero).symm
      | succ k ih =>
        dsimp only [nsmul]
        rw [ih, X.add_assoc, ← X.add_assoc (nsmul k v),
            X.add_comm (nsmul k v) u, X.add_assoc u, ← X.add_assoc]
    exact hmul n x y⟩
  neg a := ⟨X.neg a.val, by
    rcases a.property with ⟨x, hx⟩
    refine ⟨X.neg x, ?_⟩
    rw [← hx]
    have hneg : ∀ u v : X.Carrier, X.neg (X.add u v) = X.add (X.neg u) (X.neg v) := by
      intro u v
      have h1 : X.add (X.add (X.neg u) (X.neg v)) (X.add u v) = X.zero := by
        rw [X.add_assoc, ← X.add_assoc (X.neg v), X.add_comm (X.neg v) u, X.add_assoc u,
            X.add_left_neg, X.add_zero, X.add_left_neg]
      have h2 := congrArg (fun z => X.add z (X.neg (X.add u v))) h1
      rw [X.zero_add, X.add_assoc, X.add_comm (X.add u v), X.add_left_neg, X.add_zero] at h2
      exact h2.symm
    have hmul : ∀ m (u : X.Carrier), nsmul m (X.neg u) = X.neg (nsmul m u) := by
      intro m u
      induction m with
      | zero =>
        have h := X.add_left_neg X.zero
        rw [X.add_zero] at h
        exact h.symm
      | succ k ih =>
        dsimp only [nsmul]
        rw [ih, hneg]
    exact hmul n x⟩
  add_assoc a b c := Subtype.ext (X.add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (X.zero_add a.val)
  add_zero a := Subtype.ext (X.add_zero a.val)
  add_comm a b := Subtype.ext (X.add_comm a.val b.val)
  add_left_neg a := Subtype.ext (X.add_left_neg a.val)

/-- The motivating outer-exact functor `F_n : Ab → Ab, X ↦ nX`. -/
def mulImageFunctor (n : Nat) : AddFunctor.{u} where
  obj := mulImageGrp n
  map {A B} f :=
    { toFun := fun a => ⟨f.toFun a.val, by
        rcases a.property with ⟨x, hx⟩
        refine ⟨f.toFun x, ?_⟩
        rw [← hx]
        have hmul : ∀ m (u : A.Carrier), nsmul m (f.toFun u) = f.toFun (nsmul m u) := by
          intro m u
          induction m with
          | zero =>
            have h := f.map_add A.zero A.zero
            rw [A.add_zero] at h
            have h2 := congrArg (fun z => B.add (B.neg (f.toFun A.zero)) z) h
            rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
            exact h2
          | succ k ih =>
            dsimp only [nsmul]
            rw [f.map_add, ih]
        exact hmul n x⟩
      map_add := fun a b => Subtype.ext (f.map_add a.val b.val) }
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

/-- The `n`-torsion subgroup `X[n] = {x ∈ X | n · x = 0}`. -/
def torsionSubgrp (n : Nat) (X : AbGrp.{u}) : AbGrp.{u} where
  Carrier := { x : X.Carrier // nsmul n x = X.zero }
  zero := ⟨X.zero, by
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [nsmul]; rw [ih, X.add_zero]⟩
  add a b := ⟨X.add a.val b.val, by
    have hmul : ∀ m (u v : X.Carrier), nsmul m (X.add u v) = X.add (nsmul m u) (nsmul m v) := by
      intro m u v
      induction m with
      | zero => exact (X.add_zero X.zero).symm
      | succ k ih =>
        dsimp only [nsmul]
        rw [ih, X.add_assoc, ← X.add_assoc (nsmul k v),
            X.add_comm (nsmul k v) u, X.add_assoc u, ← X.add_assoc]
    rw [hmul n a.val b.val, a.property, b.property, X.add_zero]⟩
  neg a := ⟨X.neg a.val, by
    have hneg : ∀ u v : X.Carrier, X.neg (X.add u v) = X.add (X.neg u) (X.neg v) := by
      intro u v
      have h1 : X.add (X.add (X.neg u) (X.neg v)) (X.add u v) = X.zero := by
        rw [X.add_assoc, ← X.add_assoc (X.neg v), X.add_comm (X.neg v) u, X.add_assoc u,
            X.add_left_neg, X.add_zero, X.add_left_neg]
      have h2 := congrArg (fun z => X.add z (X.neg (X.add u v))) h1
      rw [X.zero_add, X.add_assoc, X.add_comm (X.add u v), X.add_left_neg, X.add_zero] at h2
      exact h2.symm
    have h0 : X.neg X.zero = X.zero := by
      have h := X.add_left_neg X.zero
      rw [X.add_zero] at h
      exact h
    have hmul : ∀ m (u : X.Carrier), nsmul m (X.neg u) = X.neg (nsmul m u) := by
      intro m u
      induction m with
      | zero => exact h0.symm
      | succ k ih => dsimp only [nsmul]; rw [ih, hneg]
    rw [hmul n a.val, a.property, h0]⟩
  add_assoc a b c := Subtype.ext (X.add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (X.zero_add a.val)
  add_zero a := Subtype.ext (X.add_zero a.val)
  add_comm a b := Subtype.ext (X.add_comm a.val b.val)
  add_left_neg a := Subtype.ext (X.add_left_neg a.val)

/-- The cyclic abelian group `ℤ/nℤ` lifted to universe `u` (for `n ≥ 1`). -/
def zmodAbGrp (n : Nat) (hn : 1 ≤ n) : AbGrp.{u} where
  Carrier := ULift.{u} (Fin n)
  zero := ⟨⟨0, by omega⟩⟩
  add a b := ⟨⟨(a.down.val + b.down.val) % n, Nat.mod_lt _ (by omega)⟩⟩
  neg a := ⟨⟨(n - a.down.val % n) % n, Nat.mod_lt _ (by omega)⟩⟩
  add_assoc a b c := by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.down.isLt]
  add_zero a := by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.down.isLt]
  add_comm a b := by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    rw [Nat.add_comm]
  add_left_neg a := by
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.down.isLt]
    have hlt := a.down.isLt
    have heq : n - a.down.val + a.down.val = n := by omega
    rw [heq, Nat.mod_self]

/-- Bundle of derived functors `(L_k F, I_1 F)` for an outer-exact functor `F`. -/
structure OuterDerivedData (F : AddFunctor.{u}) where
  L : Nat → AddFunctor.{u}
  I₁ : AddFunctor.{u}
  ε : (X : AbGrp.{u}) → AbHom ((L 0).obj X) (F.obj X)
  ι : (X : AbGrp.{u}) → AbHom (I₁.obj X) ((L 0).obj X)
  ε_nat : ∀ {X Y} (f : AbHom X Y),
    AbHom.comp (F.map f) (ε X) = AbHom.comp (ε Y) ((L 0).map f)
  ι_nat : ∀ {X Y} (f : AbHom X Y),
    AbHom.comp ((L 0).map f) (ι X) = AbHom.comp (ι Y) (I₁.map f)
  ι_inj : ∀ X, IsInjective (ι X)
  ε_surj : ∀ X, IsSurjective (ε X)
  exact_seq : ∀ X, IsExactAt (ι X) (ε X)
  mid_hom_iso : ∀ (ses : ShortExactSeq.{u}), IsProjective ses.B →
    Nonempty (AbIso (I₁.obj ses.C) (MiddleHomology F ses))
  vanish_proj_I₁ : ∀ P, IsProjective P → IsZeroAb (I₁.obj P)
  vanish_proj_L : ∀ (k : Nat) (P : AbGrp.{u}), IsProjective P → IsZeroAb ((L (k + 1)).obj P)
  exact_iff : IsExact F ↔ (∀ X : AbGrp.{u}, IsZeroAb (I₁.obj X))
  exact_higher_zero : IsExact F → ∀ (k : Nat) (X : AbGrp.{u}), IsZeroAb ((L (k + 1)).obj X)

/-- Every outer-exact (image-preserving) additive functor `F : Ab → Ab` admits a
    derived system `(L_k F, I_1 F)` measuring its failure to be exact, and on the
    motivating example `F_n(X) = nX` (`n ≥ 1`), `F_n` is outer exact with
    `L_0 F_n(X) ≅ X`, `I_1 F_n(X) ≅ X[n]`, `L_{k+1} F_n(X) = 0`, and for `n ≥ 2`,
    `I_1 F_n(ℤ/nℤ) ≠ 0` and `F_n` is not exact. -/
theorem main :
    (∀ (F : AddFunctor.{u}), IsOuterExact F → Nonempty (OuterDerivedData.{u} F)) ∧
    (∀ (n : Nat) (hn : 1 ≤ n),
      IsOuterExact (mulImageFunctor.{u} n) ∧
      ∃ D : OuterDerivedData.{u} (mulImageFunctor.{u} n),
        (∀ X : AbGrp.{u}, Nonempty (AbIso ((D.L 0).obj X) X)) ∧
        (∀ X : AbGrp.{u}, Nonempty (AbIso (D.I₁.obj X) (torsionSubgrp n X))) ∧
        (∀ (k : Nat) (X : AbGrp.{u}), IsZeroAb ((D.L (k + 1)).obj X)) ∧
        (2 ≤ n → ¬ IsZeroAb (D.I₁.obj (zmodAbGrp n hn)) ∧ ¬ IsExact (mulImageFunctor.{u} n))) := by
  sorry

end OMA.S_mo_463382
