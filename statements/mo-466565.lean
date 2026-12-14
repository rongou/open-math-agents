import Mathlib

/-!
# A coaugmented comonoid of real probability laws

Source: https://mathoverflow.net/questions/466565

The slice over the additive, multiplicatively scaled real line has a
cartesian tensor: pairs with equal grades, with operations coordinatewise.
For probability laws the grade is the expectation. On arbitrary elements
the pure pairing is `x ⊗ y = (E[y] • x, E[x] • y)`; in particular the two
pairings with the Dirac law at one are morphisms. The diagonal, expectation,
and Dirac section satisfy the coaugmented comonoid diagrams, including the
primitive formula on centered laws and the stated formula on every law.
Dilation by zero is the pushforward to the Dirac law at zero.

The theorem also detects the obstruction to demanding additivity of the
pure pairing in every argument for all inputs: a tensor whose right scalar
pairing recovers dilation would then identify doubling with self-convolution.
-/

namespace OMA.S_mo_466565

open MeasureTheory
open scoped ENNReal

structure Law where
  μ : Measure ℝ
  probability : IsProbabilityMeasure μ
  integrable : Integrable (fun x : ℝ => x) μ

instance (x : Law) : IsProbabilityMeasure x.μ := x.probability

noncomputable def mean (x : Law) : ℝ := ∫ t, t ∂x.μ

noncomputable def dirac (r : ℝ) : Law :=
  ⟨Measure.dirac r, inferInstance, integrable_dirac (by simp)⟩

noncomputable def sum (x y : Law) : Law where
  μ := x.μ.conv y.μ
  probability := inferInstance
  integrable := by
    unfold Measure.conv
    apply (integrable_map_measure (by fun_prop) (by fun_prop)).2
    exact (measurePreserving_fst.integrable_comp_of_integrable x.integrable).add
      (measurePreserving_snd.integrable_comp_of_integrable y.integrable)

noncomputable def dilate (r : ℝ) (x : Law) : Law where
  μ := x.μ.map (fun t => r * t)
  probability := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 x.probability
  integrable := by
    apply (integrable_map_measure (by fun_prop) (by fun_prop)).2
    exact x.integrable.const_mul r

/-- An object with two operations graded by the corresponding real operations. -/
structure OverReal where
  carrier : Type
  grade : carrier → ℝ
  add : carrier → carrier → carrier
  scale : ℝ → carrier → carrier
  grade_add : ∀ x y, grade (add x y) = grade x + grade y
  grade_scale : ∀ r x, grade (scale r x) = r * grade x

structure Hom (A B : OverReal) where
  toFun : A.carrier → B.carrier
  map_grade : ∀ x, B.grade (toFun x) = A.grade x
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_scale : ∀ r x, toFun (A.scale r x) = B.scale r (toFun x)

def unit : OverReal := ⟨ℝ, id, (· + ·), (· * ·), fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable abbrev laws : OverReal where
  carrier := Law
  grade := mean
  add := sum
  scale := dilate
  grade_add x y := by
    change (∫ t, t ∂Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (x.μ.prod y.μ)) = _
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hx : Integrable (fun p : ℝ × ℝ => p.1) (x.μ.prod y.μ) :=
      measurePreserving_fst.integrable_comp_of_integrable x.integrable
    have hy : Integrable (fun p : ℝ × ℝ => p.2) (x.μ.prod y.μ) :=
      measurePreserving_snd.integrable_comp_of_integrable y.integrable
    rw [integral_add hx hy]
    congr 1
    · rw [← integral_map (f := fun t : ℝ => t) (by fun_prop) (by fun_prop)]
      rw [measurePreserving_fst.map_eq]
      rfl
    · rw [← integral_map (f := fun t : ℝ => t) (by fun_prop) (by fun_prop)]
      rw [measurePreserving_snd.map_eq]
      rfl
  grade_scale r x := by
    change (∫ t, t ∂x.μ.map (fun t => r * t)) = _
    rw [integral_map (by fun_prop) (by fun_prop)]
    exact integral_smul r (fun t : ℝ => t)

def toUnit (A : OverReal) : Hom A unit :=
  ⟨A.grade, fun _ => rfl, A.grade_add, A.grade_scale⟩

def identity (A : OverReal) : Hom A A := ⟨id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def tensor (A B : OverReal) : OverReal where
  carrier := {p : A.carrier × B.carrier // A.grade p.1 = B.grade p.2}
  grade p := A.grade p.1.1
  add p q := ⟨(A.add p.1.1 q.1.1, B.add p.1.2 q.1.2), by
    rw [A.grade_add, B.grade_add, p.2, q.2]⟩
  scale r p := ⟨(A.scale r p.1.1, B.scale r p.1.2), by
    rw [A.grade_scale, B.grade_scale, p.2]⟩
  grade_add p q := A.grade_add p.1.1 q.1.1
  grade_scale r p := A.grade_scale r p.1.1

def first (A B : OverReal) : Hom (tensor A B) A :=
  ⟨fun p => p.1.1, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def second (A B : OverReal) : Hom (tensor A B) B :=
  ⟨fun p => p.1.2, fun p => p.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩

def pair {A B C : OverReal} (f : Hom A B) (g : Hom A C) : Hom A (tensor B C) where
  toFun x := ⟨(f.toFun x, g.toFun x), (f.map_grade x).trans (g.map_grade x).symm⟩
  map_grade := f.map_grade
  map_add x y := Subtype.ext (Prod.ext (f.map_add x y) (g.map_add x y))
  map_scale r x := Subtype.ext (Prod.ext (f.map_scale r x) (g.map_scale r x))

def comp {A B C : OverReal} (f : Hom B C) (g : Hom A B) : Hom A C where
  toFun x := f.toFun (g.toFun x)
  map_grade x := (f.map_grade _).trans (g.map_grade x)
  map_add x y := by rw [g.map_add, f.map_add]
  map_scale r x := by rw [g.map_scale, f.map_scale]

def tensorMap {A B C D : OverReal} (f : Hom A C) (g : Hom B D) :
    Hom (tensor A B) (tensor C D) :=
  pair (comp f (first A B)) (comp g (second A B))

def associate (A B C : OverReal) : Hom (tensor (tensor A B) C) (tensor A (tensor B C)) :=
  pair (comp (first A B) (first (tensor A B) C))
    (pair (comp (second A B) (first (tensor A B) C)) (second (tensor A B) C))

def diagonal (A : OverReal) : Hom A (tensor A A) := pair (identity A) (identity A)

def purePair (A B : OverReal) (x : A.carrier) (y : B.carrier) : (tensor A B).carrier :=
  ⟨(A.scale (B.grade y) x, B.scale (A.grade x) y), by
    rw [A.grade_scale, B.grade_scale, mul_comm]⟩

def IsProduct (A B : OverReal) : Prop :=
  ∀ (C : OverReal) (f : Hom C A) (g : Hom C B),
    ∃! h : Hom C (tensor A B), comp (first A B) h = f ∧ comp (second A B) h = g

def ComonoidLaws (A : OverReal) (d : Hom A (tensor A A)) (u : Hom unit A) : Prop :=
  comp (toUnit A) u = identity unit ∧
  comp (first A unit) (comp (tensorMap (identity A) (toUnit A)) d) = identity A ∧
  comp (second unit A) (comp (tensorMap (toUnit A) (identity A)) d) = identity A ∧
  comp (associate A A A) (comp (tensorMap d (identity A)) d) =
    comp (tensorMap (identity A) d) d ∧
  comp d u = comp (tensorMap u u) (diagonal unit)

theorem main :
    (∀ A : OverReal, ∃! f : Hom A unit, True) ∧
    (∀ A B : OverReal, IsProduct A B) ∧
    (∀ (A B C D : OverReal) (f : Hom A C) (g : Hom B D) x y,
      (tensorMap f g).toFun (purePair A B x y) = purePair C D (f.toFun x) (g.toFun y)) ∧
    ∃ u : Hom unit laws, (∀ r, u.toFun r = dirac r) ∧
      ComonoidLaws laws (diagonal laws) u ∧
      (∀ x : Law, ∃! p : Law × ℝ, mean p.1 = 0 ∧ x = sum p.1 (dirac p.2)) ∧
      (∀ x : Law,
        (pair (comp u (toUnit laws)) (identity laws)).toFun x = purePair laws laws (dirac 1) x ∧
        (pair (identity laws) (comp u (toUnit laws))).toFun x = purePair laws laws x (dirac 1)) ∧
      (∀ x : Law, mean x = 0 →
        (diagonal laws).toFun x =
          (tensor laws laws).add (purePair laws laws (dirac 1) x)
            (purePair laws laws x (dirac 1))) ∧
      (diagonal laws).toFun (dirac 1) = purePair laws laws (dirac 1) (dirac 1) ∧
      (∀ (z : Law) (r : ℝ), mean z = 0 →
        (diagonal laws).toFun (sum z (dirac r)) =
          (tensor laws laws).add
            ((tensor laws laws).add (purePair laws laws (dirac 1) z)
              (purePair laws laws z (dirac 1)))
            ((tensor laws laws).scale r (purePair laws laws (dirac 1) (dirac 1)))) ∧
      (∀ (x : Law) (r : ℝ), (first laws unit).toFun (purePair laws unit x r) = dilate r x) ∧
      ¬ ∃ t : Law → ℝ → Law,
        (∀ x r, t x r = dilate r x) ∧ (∀ x r s, t x (r + s) = sum (t x r) (t x s)) := by
  sorry

end OMA.S_mo_466565
