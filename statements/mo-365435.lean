import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Ferrand pinching A' = A + mB has a unique prime ideal lying over m
Source: https://mathoverflow.net/questions/365435

Given a finite/integral morphism `g : Spec B → Spec A` and a closed point
`y = m ∈ Spec A`, the question asks whether one can construct an intermediate
finite cover `Spec A' → Spec A` (agreeing with `Spec B` outside `y`) whose
fiber over `y` consists of a single closed point. As explained in the comments,
the Ferrand pinching subring `A' = A + mB ⊂ B` (sections of `B` whose image in
`B / mB` comes from `A / m`) provides this construction.

We formalize that for any commutative rings `A, B` with an integral algebra
structure `[Algebra A B]`, any maximal ideal `m : Ideal A` whose extension
`mB = m.map (algebraMap A B)` is proper (`mB ≠ ⊤`), the pinched subring
`pinchSubring A B m := { x : B | ∃ a : A, x - algebraMap A B a ∈ mB }` and
its ideal `pinchIdeal := mB.comap (pinchSubring A B m).subtype` satisfy:
(1) `A ⧸ m ≃+* pinchSubring A B m ⧸ pinchIdeal` (so `pinchIdeal` is maximal);
(2) `pinchIdeal` lies over `m`;
(3) `pinchIdeal` is the UNIQUE prime ideal of `pinchSubring A B m` lying over `m`.

Credit: @yhay81
-/

namespace OMA.S_mo_365435

/-- The Ferrand pinching subring `A' = A + mB ⊆ B` of elements congruent mod `mB`
to an element of `A`. -/
def pinchSubring (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (m : Ideal A) :
    Subring B where
  carrier := { x : B | ∃ a : A, x - algebraMap A B a ∈ m.map (algebraMap A B) }
  one_mem' := ⟨1, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    have h : x + y - algebraMap A B (a + b) =
        (x - algebraMap A B a) + (y - algebraMap A B b) := by
      rw [map_add]; ring
    rw [h]
    exact Ideal.add_mem _ ha hb
  neg_mem' := by
    rintro x ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    have h : -x - algebraMap A B (-a) = -(x - algebraMap A B a) := by
      rw [map_neg]; ring
    rw [h]
    exact Submodule.neg_mem _ ha
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    have h : x * y - algebraMap A B (a * b) =
        (x - algebraMap A B a) * y + algebraMap A B a * (y - algebraMap A B b) := by
      rw [map_mul]; ring
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_right y _ ha) (Ideal.mul_mem_left _ _ hb)

/-- The canonical ring homomorphism `A →+* pinchSubring A B m`. -/
def pinchAlgebraMap (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (m : Ideal A) :
    A →+* pinchSubring A B m where
  toFun a := ⟨algebraMap A B a, ⟨a, by simp⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

/-- The pinched ideal `mB ∩ A'` inside `pinchSubring A B m`. -/
def pinchIdeal (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (m : Ideal A) :
    Ideal (pinchSubring A B m) :=
  (m.map (algebraMap A B)).comap (pinchSubring A B m).subtype

theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
      (∀ b : B, IsIntegral A b) →
      ∀ (m : Ideal A) [m.IsMaximal],
      m.map (algebraMap A B) ≠ ⊤ →
      Nonempty ((A ⧸ m) ≃+* (pinchSubring A B m ⧸ pinchIdeal A B m)) ∧
      (pinchIdeal A B m).IsMaximal ∧
      (pinchIdeal A B m).comap (pinchAlgebraMap A B m) = m ∧
      ∀ (P : Ideal (pinchSubring A B m)),
        P.IsPrime →
        P.comap (pinchAlgebraMap A B m) = m →
        P = pinchIdeal A B m := by
  sorry

end OMA.S_mo_365435
