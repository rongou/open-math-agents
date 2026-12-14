import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace OMA.S_mo_376099

/-!
# Pullbacks in the category of 2-term L-infinity algebras (Lie 2-algebras)

We formalize 2-term L-infinity algebras (Lie 2-algebras) over a commutative ring R
together with weak L-infinity morphisms (and the strict subcategory where the
bilinear homotopy component f2 vanishes). We show:
1. For any strict cospan a : A -> C <- B : b, the explicit degreewise fiber
   product A x_C B with componentwise differential and brackets is a categorical
   pullback in both the weak and strict categories.
2. Over any nontrivial commutative ring R, the category of Lie 2-algebras with
   weak L-infinity morphisms is not complete: the concrete cospan of abelian
   Lie 2-algebras (0 -> R^2) --(det)--> (R -> 0) <--(0)-- (0 -> 0) admits no
   pullback.
-/

/-- A 2-term L-infinity algebra (Lie 2-algebra) over a commutative ring R,
concentrated in homological degrees 0 and 1. -/
structure Lie2Alg (R : Type) [CommRing R] where
  V0 : Type
  V1 : Type
  [addCommGroup0 : AddCommGroup V0]
  [addCommGroup1 : AddCommGroup V1]
  [module0 : Module R V0]
  [module1 : Module R V1]
  d : V1 →ₗ[R] V0
  l20 : V0 →ₗ[R] V0 →ₗ[R] V0
  l21 : V0 →ₗ[R] V1 →ₗ[R] V1
  l3 : V0 →ₗ[R] V0 →ₗ[R] V0 →ₗ[R] V1
  l20_self : ∀ x, l20 x x = 0
  l3_alt12 : ∀ x z, l3 x x z = 0
  l3_alt23 : ∀ x y, l3 x y y = 0
  d_l21 : ∀ x h, d (l21 x h) = l20 x (d h)
  peiffer : ∀ h k, l21 (d h) k + l21 (d k) h = 0
  jacobi0 : ∀ x y z,
    l20 (l20 x y) z + l20 (l20 y z) x + l20 (l20 z x) y = d (l3 x y z)
  jacobi1 : ∀ x y h,
    l21 (l20 x y) h - l21 x (l21 y h) + l21 y (l21 x h) = l3 x y (d h)
  coherence : ∀ w x y z,
    l21 w (l3 x y z) - l21 x (l3 w y z) + l21 y (l3 w x z) - l21 z (l3 w x y)
      - l3 (l20 w x) y z + l3 (l20 w y) x z - l3 (l20 w z) x y
      - l3 (l20 x y) w z + l3 (l20 x z) w y - l3 (l20 y z) w x = 0

instance {R : Type} [CommRing R] (A : Lie2Alg R) : AddCommGroup A.V0 := A.addCommGroup0
instance {R : Type} [CommRing R] (A : Lie2Alg R) : AddCommGroup A.V1 := A.addCommGroup1
instance {R : Type} [CommRing R] (A : Lie2Alg R) : Module R A.V0 := A.module0
instance {R : Type} [CommRing R] (A : Lie2Alg R) : Module R A.V1 := A.module1

/-- A weak L-infinity morphism between 2-term L-infinity algebras. -/
structure WeakMor {R : Type} [CommRing R] (A B : Lie2Alg R) where
  f0 : A.V0 →ₗ[R] B.V0
  f1 : A.V1 →ₗ[R] B.V1
  f2 : A.V0 →ₗ[R] A.V0 →ₗ[R] B.V1
  f2_self : ∀ x, f2 x x = 0
  comm_d : ∀ h, B.d (f1 h) = f0 (A.d h)
  map_l20 : ∀ x y, f0 (A.l20 x y) - B.l20 (f0 x) (f0 y) = B.d (f2 x y)
  map_l21 : ∀ x h, f1 (A.l21 x h) - B.l21 (f0 x) (f1 h) = f2 x (A.d h)
  map_l3 : ∀ x y z,
    f1 (A.l3 x y z) - B.l3 (f0 x) (f0 y) (f0 z) =
      f2 (A.l20 x y) z + f2 (A.l20 y z) x + f2 (A.l20 z x) y
        - B.l21 (f0 x) (f2 y z) - B.l21 (f0 y) (f2 z x) - B.l21 (f0 z) (f2 x y)

/-- A weak morphism is strict when its bilinear homotopy component vanishes. -/
def WeakMor.IsStrict {R : Type} [CommRing R] {A B : Lie2Alg R} (f : WeakMor A B) : Prop :=
  f.f2 = 0

/-- Composition of weak L-infinity morphisms. -/
def WeakMor.comp {R : Type} [CommRing R] {A B C : Lie2Alg R}
    (g : WeakMor B C) (f : WeakMor A B) : WeakMor A C where
  f0 := g.f0.comp f.f0
  f1 := g.f1.comp f.f1
  f2 :=
    { toFun := fun x =>
        (g.f1.comp (f.f2 x)) + (g.f2 (f.f0 x)).comp f.f0
      map_add' := fun x₁ x₂ => by
        ext y; simp [map_add, add_add_add_comm]
      map_smul' := fun r x => by
        ext y; simp [map_smul, smul_add] }
  f2_self := fun x => by
    simp [f.f2_self, g.f2_self]
  comm_d := fun h => by
    simp [g.comm_d, f.comm_d]
  map_l20 := fun x y => by
    have h1 := congrArg g.f0 (f.map_l20 x y)
    have h2 := g.map_l20 (f.f0 x) (f.f0 y)
    simp only [LinearMap.comp_apply, map_sub] at h1 h2 ⊢
    change g.f0 (f.f0 (A.l20 x y)) - C.l20 (g.f0 (f.f0 x)) (g.f0 (f.f0 y)) =
      C.d (g.f1 (f.f2 x y) + g.f2 (f.f0 x) (f.f0 y))
    rw [map_add, g.comm_d]
    have h3 : g.f0 (f.f0 (A.l20 x y)) - C.l20 (g.f0 (f.f0 x)) (g.f0 (f.f0 y)) =
        (g.f0 (f.f0 (A.l20 x y)) - g.f0 (B.l20 (f.f0 x) (f.f0 y))) +
        (g.f0 (B.l20 (f.f0 x) (f.f0 y)) - C.l20 (g.f0 (f.f0 x)) (g.f0 (f.f0 y))) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [h3, h1, h2]
  map_l21 := fun x h => by
    have h1 := congrArg g.f1 (f.map_l21 x h)
    have h2 := g.map_l21 (f.f0 x) (f.f1 h)
    simp only [LinearMap.comp_apply, map_sub] at h1 h2 ⊢
    rw [f.comm_d] at h2
    change g.f1 (f.f1 (A.l21 x h)) - C.l21 (g.f0 (f.f0 x)) (g.f1 (f.f1 h)) =
      g.f1 (f.f2 x (A.d h)) + g.f2 (f.f0 x) (f.f0 (A.d h))
    have h3 : g.f1 (f.f1 (A.l21 x h)) - C.l21 (g.f0 (f.f0 x)) (g.f1 (f.f1 h)) =
        (g.f1 (f.f1 (A.l21 x h)) - g.f1 (B.l21 (f.f0 x) (f.f1 h))) +
        (g.f1 (B.l21 (f.f0 x) (f.f1 h)) - C.l21 (g.f0 (f.f0 x)) (g.f1 (f.f1 h))) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [h3, h1, h2]
  map_l3 := fun x y z => by
    have g2_skew : ∀ u v, g.f2 u v + g.f2 v u = 0 := fun u v => by
      have h := g.f2_self (u + v)
      simp only [map_add, LinearMap.add_apply, g.f2_self, zero_add, add_zero] at h
      rw [add_comm] at h
      exact h
    have g2_swap : ∀ u v, g.f2 u v = -g.f2 v u := fun u v =>
      eq_neg_of_add_eq_zero_left (g2_skew u v)
    have step : ∀ u v w,
        g.f1 (B.l21 (f.f0 w) (f.f2 u v)) =
          C.l21 (g.f0 (f.f0 w)) (g.f1 (f.f2 u v))
            - g.f2 (f.f0 (A.l20 u v)) (f.f0 w)
            + g.f2 (B.l20 (f.f0 u) (f.f0 v)) (f.f0 w) := fun u v w => by
      have h := g.map_l21 (f.f0 w) (f.f2 u v)
      rw [← f.map_l20 u v] at h
      have h' : g.f1 (B.l21 (f.f0 w) (f.f2 u v)) =
          C.l21 (g.f0 (f.f0 w)) (g.f1 (f.f2 u v)) +
            g.f2 (f.f0 w) (f.f0 (A.l20 u v) - B.l20 (f.f0 u) (f.f0 v)) :=
        eq_add_of_sub_eq' h
      rw [h', map_sub, g2_swap (f.f0 w) (f.f0 (A.l20 u v)),
          g2_swap (f.f0 w) (B.l20 (f.f0 u) (f.f0 v))]
      abel
    have hf := congrArg g.f1 (f.map_l3 x y z)
    have hg := g.map_l3 (f.f0 x) (f.f0 y) (f.f0 z)
    simp only [map_add, map_sub] at hf hg
    change g.f1 (f.f1 (A.l3 x y z)) - C.l3 (g.f0 (f.f0 x)) (g.f0 (f.f0 y)) (g.f0 (f.f0 z)) =
      (g.f1 (f.f2 (A.l20 x y) z) + g.f2 (f.f0 (A.l20 x y)) (f.f0 z))
        + (g.f1 (f.f2 (A.l20 y z) x) + g.f2 (f.f0 (A.l20 y z)) (f.f0 x))
        + (g.f1 (f.f2 (A.l20 z x) y) + g.f2 (f.f0 (A.l20 z x)) (f.f0 y))
        - C.l21 (g.f0 (f.f0 x)) (g.f1 (f.f2 y z) + g.f2 (f.f0 y) (f.f0 z))
        - C.l21 (g.f0 (f.f0 y)) (g.f1 (f.f2 z x) + g.f2 (f.f0 z) (f.f0 x))
        - C.l21 (g.f0 (f.f0 z)) (g.f1 (f.f2 x y) + g.f2 (f.f0 x) (f.f0 y))
    simp only [map_add]
    have hsplit :
        g.f1 (f.f1 (A.l3 x y z)) - C.l3 (g.f0 (f.f0 x)) (g.f0 (f.f0 y)) (g.f0 (f.f0 z)) =
          (g.f1 (f.f1 (A.l3 x y z)) - g.f1 (B.l3 (f.f0 x) (f.f0 y) (f.f0 z))) +
          (g.f1 (B.l3 (f.f0 x) (f.f0 y) (f.f0 z)) -
            C.l3 (g.f0 (f.f0 x)) (g.f0 (f.f0 y)) (g.f0 (f.f0 z))) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [hsplit, hf, hg, step y z x, step z x y, step x y z]
    abel

/-- Universal property of a categorical pullback in the category of Lie 2-algebras
with weak L-infinity morphisms. -/
def IsPullback {R : Type} [CommRing R] {A B C P : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C)
    (pA : WeakMor P A) (pB : WeakMor P B) : Prop :=
  a.comp pA = b.comp pB ∧
    ∀ (X : Lie2Alg R) (f : WeakMor X A) (g : WeakMor X B),
      a.comp f = b.comp g →
      ∃! u : WeakMor X P, pA.comp u = f ∧ pB.comp u = g

/-- Degree-0 carrier submodule of the explicit fiber product. -/
def fiberProductSub0 {R : Type} [CommRing R] {A B C : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C) : Submodule R (A.V0 × B.V0) :=
  LinearMap.ker (a.f0.comp (LinearMap.fst R A.V0 B.V0) - b.f0.comp (LinearMap.snd R A.V0 B.V0))

/-- Degree-1 carrier submodule of the explicit fiber product. -/
def fiberProductSub1 {R : Type} [CommRing R] {A B C : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C) : Submodule R (A.V1 × B.V1) :=
  LinearMap.ker (a.f1.comp (LinearMap.fst R A.V1 B.V1) - b.f1.comp (LinearMap.snd R A.V1 B.V1))

/-- Explicit degreewise fiber product of two strict morphisms of Lie 2-algebras. -/
def fiberProduct {R : Type} [CommRing R] {A B C : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C) (ha : a.IsStrict) (hb : b.IsStrict) : Lie2Alg R where
  V0 := fiberProductSub0 a b
  V1 := fiberProductSub1 a b
  d :=
    { toFun := fun h =>
        ⟨(A.d h.1.1, B.d h.1.2), by
          have hh : a.f1 h.1.1 = b.f1 h.1.2 := sub_eq_zero.mp h.2
          change a.f0 (A.d h.1.1) - b.f0 (B.d h.1.2) = 0
          rw [← a.comm_d, ← b.comm_d, hh, sub_self]⟩
      map_add' := fun h₁ h₂ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun r h => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  l20 :=
    { toFun := fun x =>
        { toFun := fun y =>
            ⟨(A.l20 x.1.1 y.1.1, B.l20 x.1.2 y.1.2), by
              have hx : a.f0 x.1.1 = b.f0 x.1.2 := sub_eq_zero.mp x.2
              have hy : a.f0 y.1.1 = b.f0 y.1.2 := sub_eq_zero.mp y.2
              have ha0 : a.f0 (A.l20 x.1.1 y.1.1) = C.l20 (a.f0 x.1.1) (a.f0 y.1.1) := by
                have h := a.map_l20 x.1.1 y.1.1
                rw [ha] at h; simp at h; exact sub_eq_zero.mp h
              have hb0 : b.f0 (B.l20 x.1.2 y.1.2) = C.l20 (b.f0 x.1.2) (b.f0 y.1.2) := by
                have h := b.map_l20 x.1.2 y.1.2
                rw [hb] at h; simp at h; exact sub_eq_zero.mp h
              change a.f0 (A.l20 x.1.1 y.1.1) - b.f0 (B.l20 x.1.2 y.1.2) = 0
              rw [ha0, hb0, hx, hy, sub_self]⟩
          map_add' := fun y₁ y₂ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
          map_smul' := fun r y => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
      map_add' := fun x₁ x₂ => by
        ext y <;> simp [map_add]
      map_smul' := fun r x => by
        ext y <;> simp [map_smul] }
  l21 :=
    { toFun := fun x =>
        { toFun := fun h =>
            ⟨(A.l21 x.1.1 h.1.1, B.l21 x.1.2 h.1.2), by
              have hx : a.f0 x.1.1 = b.f0 x.1.2 := sub_eq_zero.mp x.2
              have hh : a.f1 h.1.1 = b.f1 h.1.2 := sub_eq_zero.mp h.2
              have ha1 : a.f1 (A.l21 x.1.1 h.1.1) = C.l21 (a.f0 x.1.1) (a.f1 h.1.1) := by
                have hm := a.map_l21 x.1.1 h.1.1
                rw [ha] at hm; simp at hm; exact sub_eq_zero.mp hm
              have hb1 : b.f1 (B.l21 x.1.2 h.1.2) = C.l21 (b.f0 x.1.2) (b.f1 h.1.2) := by
                have hm := b.map_l21 x.1.2 h.1.2
                rw [hb] at hm; simp at hm; exact sub_eq_zero.mp hm
              change a.f1 (A.l21 x.1.1 h.1.1) - b.f1 (B.l21 x.1.2 h.1.2) = 0
              rw [ha1, hb1, hx, hh, sub_self]⟩
          map_add' := fun h₁ h₂ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
          map_smul' := fun r h => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
      map_add' := fun x₁ x₂ => by
        ext h <;> simp [map_add]
      map_smul' := fun r x => by
        ext h <;> simp [map_smul] }
  l3 :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z =>
                ⟨(A.l3 x.1.1 y.1.1 z.1.1, B.l3 x.1.2 y.1.2 z.1.2), by
                  have hx : a.f0 x.1.1 = b.f0 x.1.2 := sub_eq_zero.mp x.2
                  have hy : a.f0 y.1.1 = b.f0 y.1.2 := sub_eq_zero.mp y.2
                  have hz : a.f0 z.1.1 = b.f0 z.1.2 := sub_eq_zero.mp z.2
                  have ha3 : a.f1 (A.l3 x.1.1 y.1.1 z.1.1) =
                      C.l3 (a.f0 x.1.1) (a.f0 y.1.1) (a.f0 z.1.1) := by
                    have hm := a.map_l3 x.1.1 y.1.1 z.1.1
                    rw [ha] at hm; simp at hm; exact sub_eq_zero.mp hm
                  have hb3 : b.f1 (B.l3 x.1.2 y.1.2 z.1.2) =
                      C.l3 (b.f0 x.1.2) (b.f0 y.1.2) (b.f0 z.1.2) := by
                    have hm := b.map_l3 x.1.2 y.1.2 z.1.2
                    rw [hb] at hm; simp at hm; exact sub_eq_zero.mp hm
                  change a.f1 (A.l3 x.1.1 y.1.1 z.1.1) - b.f1 (B.l3 x.1.2 y.1.2 z.1.2) = 0
                  rw [ha3, hb3, hx, hy, hz, sub_self]⟩
              map_add' := fun z₁ z₂ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
              map_smul' := fun r z => Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
          map_add' := fun y₁ y₂ => by
            ext z <;> simp [map_add]
          map_smul' := fun r y => by
            ext z <;> simp [map_smul] }
      map_add' := fun x₁ x₂ => by
        ext y z <;> simp [map_add]
      map_smul' := fun r x => by
        ext y z <;> simp [map_smul] }
  l20_self := fun x => Subtype.ext (Prod.ext (A.l20_self x.1.1) (B.l20_self x.1.2))
  l3_alt12 := fun x z => Subtype.ext (Prod.ext (A.l3_alt12 x.1.1 z.1.1) (B.l3_alt12 x.1.2 z.1.2))
  l3_alt23 := fun x y => Subtype.ext (Prod.ext (A.l3_alt23 x.1.1 y.1.1) (B.l3_alt23 x.1.2 y.1.2))
  d_l21 := fun x h => Subtype.ext (Prod.ext (A.d_l21 x.1.1 h.1.1) (B.d_l21 x.1.2 h.1.2))
  peiffer := fun h k => Subtype.ext (Prod.ext (A.peiffer h.1.1 k.1.1) (B.peiffer h.1.2 k.1.2))
  jacobi0 := fun x y z =>
    Subtype.ext (Prod.ext (A.jacobi0 x.1.1 y.1.1 z.1.1) (B.jacobi0 x.1.2 y.1.2 z.1.2))
  jacobi1 := fun x y h =>
    Subtype.ext (Prod.ext (A.jacobi1 x.1.1 y.1.1 h.1.1) (B.jacobi1 x.1.2 y.1.2 h.1.2))
  coherence := fun w x y z =>
    Subtype.ext (Prod.ext
      (A.coherence w.1.1 x.1.1 y.1.1 z.1.1)
      (B.coherence w.1.2 x.1.2 y.1.2 z.1.2))

/-- First projection from the fiber product. -/
def fiberProductFst {R : Type} [CommRing R] {A B C : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C) (ha : a.IsStrict) (hb : b.IsStrict) :
    WeakMor (fiberProduct a b ha hb) A where
  f0 := (LinearMap.fst R A.V0 B.V0).comp (fiberProductSub0 a b).subtype
  f1 := (LinearMap.fst R A.V1 B.V1).comp (fiberProductSub1 a b).subtype
  f2 := 0
  f2_self := fun _ => rfl
  comm_d := fun _ => rfl
  map_l20 := fun x y => by
    change A.l20 x.1.1 y.1.1 - A.l20 x.1.1 y.1.1 = A.d 0
    rw [sub_self, map_zero]
  map_l21 := fun x h => by
    change A.l21 x.1.1 h.1.1 - A.l21 x.1.1 h.1.1 = 0
    exact sub_self _
  map_l3 := fun x y z => by
    change A.l3 x.1.1 y.1.1 z.1.1 - A.l3 x.1.1 y.1.1 z.1.1 =
      0 + 0 + 0 - A.l21 x.1.1 0 - A.l21 y.1.1 0 - A.l21 z.1.1 0
    simp

/-- Second projection from the fiber product. -/
def fiberProductSnd {R : Type} [CommRing R] {A B C : Lie2Alg R}
    (a : WeakMor A C) (b : WeakMor B C) (ha : a.IsStrict) (hb : b.IsStrict) :
    WeakMor (fiberProduct a b ha hb) B where
  f0 := (LinearMap.snd R A.V0 B.V0).comp (fiberProductSub0 a b).subtype
  f1 := (LinearMap.snd R A.V1 B.V1).comp (fiberProductSub1 a b).subtype
  f2 := 0
  f2_self := fun _ => rfl
  comm_d := fun _ => rfl
  map_l20 := fun x y => by
    change B.l20 x.1.2 y.1.2 - B.l20 x.1.2 y.1.2 = B.d 0
    rw [sub_self, map_zero]
  map_l21 := fun x h => by
    change B.l21 x.1.2 h.1.2 - B.l21 x.1.2 h.1.2 = 0
    exact sub_self _
  map_l3 := fun x y z => by
    change B.l3 x.1.2 y.1.2 z.1.2 - B.l3 x.1.2 y.1.2 z.1.2 =
      0 + 0 + 0 - B.l21 x.1.2 0 - B.l21 y.1.2 0 - B.l21 z.1.2 0
    simp

/-- Abelian 2-term L-infinity algebra with all differentials and brackets zero. -/
def abelianLie2Alg (R : Type) [CommRing R] (V0 V1 : Type)
    [AddCommGroup V0] [AddCommGroup V1] [Module R V0] [Module R V1] : Lie2Alg R where
  V0 := V0
  V1 := V1
  d := 0
  l20 := 0
  l21 := 0
  l3 := 0
  l20_self := fun _ => rfl
  l3_alt12 := fun _ _ => rfl
  l3_alt23 := fun _ _ => rfl
  d_l21 := fun _ _ => rfl
  peiffer := fun _ _ => add_zero 0
  jacobi0 := fun _ _ _ => by simp
  jacobi1 := fun _ _ _ => by simp
  coherence := fun _ _ _ _ => by simp

/-- Standard alternating 2x2 determinant bilinear form on R^2. -/
def detBilin (R : Type) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] R where
  toFun x :=
    { toFun := fun y => x.1 * y.2 - x.2 * y.1
      map_add' := fun y₁ y₂ => by change x.1 * (y₁.2 + y₂.2) - x.2 * (y₁.1 + y₂.1) = _; ring
      map_smul' := fun r y => by change x.1 * (r * y.2) - x.2 * (r * y.1) = r * (x.1 * y.2 - x.2 * y.1); ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y
    change (x₁.1 + x₂.1) * y.2 - (x₁.2 + x₂.2) * y.1 = (x₁.1 * y.2 - x₁.2 * y.1) + (x₂.1 * y.2 - x₂.2 * y.1)
    ring
  map_smul' r x := by
    apply LinearMap.ext; intro y
    change (r * x.1) * y.2 - (r * x.2) * y.1 = r * (x.1 * y.2 - x.2 * y.1)
    ring

/-- Concrete non-strict weak L-infinity morphism (0 -> R^2) -> (R -> 0)
given by the 2x2 determinant in its bilinear component f2. -/
def detWeakMor (R : Type) [CommRing R] :
    WeakMor (abelianLie2Alg R (R × R) PUnit) (abelianLie2Alg R PUnit R) where
  f0 := 0
  f1 := 0
  f2 := detBilin R
  f2_self := fun x => by
    change x.1 * x.2 - x.2 * x.1 = 0
    ring
  comm_d := fun _ => rfl
  map_l20 := fun _ _ => rfl
  map_l21 := fun x _ => by
    change (0 : R) - 0 = detBilin R x (0 : R × R)
    simp
  map_l3 := fun x y z => by
    change (0 : R) - 0 =
      (0 * z.2 - 0 * z.1) + (0 * x.2 - 0 * x.1) + (0 * y.2 - 0 * y.1) - 0 - 0 - 0
    ring

/-- Zero morphism (0 -> 0) -> (R -> 0) of abelian Lie 2-algebras. -/
def zeroWeakMor (R : Type) [CommRing R] :
    WeakMor (abelianLie2Alg R PUnit PUnit) (abelianLie2Alg R PUnit R) where
  f0 := 0
  f1 := 0
  f2 := 0
  f2_self := fun _ => rfl
  comm_d := fun _ => rfl
  map_l20 := fun _ _ => rfl
  map_l21 := fun _ _ => sub_self 0
  map_l3 := fun _ _ _ => by simp

/-- Main theorem for mo-376099:
1. For any strict cospan a : A -> C <- B : b of Lie 2-algebras over a commutative
   ring R, the explicit fiber product is a pullback in both the weak and strict
   categories.
2. Over any nontrivial commutative ring R, the category of Lie 2-algebras with
   weak L-infinity morphisms does not have all pullbacks (hence is not complete):
   the concrete cospan detWeakMor : (0 -> R^2) -> (R -> 0) <- (0 -> 0) : zeroWeakMor
   admits no pullback. -/
theorem main :
    (∀ {R : Type} [CommRing R] {A B C : Lie2Alg R}
      (a : WeakMor A C) (b : WeakMor B C) (ha : a.IsStrict) (hb : b.IsStrict),
      IsPullback a b (fiberProductFst a b ha hb) (fiberProductSnd a b ha hb) ∧
        (∀ {X : Lie2Alg R} (f : WeakMor X A) (g : WeakMor X B),
          a.comp f = b.comp g → f.IsStrict → g.IsStrict →
          ∃! u : WeakMor X (fiberProduct a b ha hb),
            u.IsStrict ∧
            (fiberProductFst a b ha hb).comp u = f ∧
            (fiberProductSnd a b ha hb).comp u = g)) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      ¬ ∃ (P : Lie2Alg R)
        (pA : WeakMor P (abelianLie2Alg R (R × R) PUnit))
        (pB : WeakMor P (abelianLie2Alg R PUnit PUnit)),
        IsPullback (detWeakMor R) (zeroWeakMor R) pA pB) := by
  sorry

end OMA.S_mo_376099
