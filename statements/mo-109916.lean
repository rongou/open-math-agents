import Mathlib

/-!
# Left adjoints to the forgetful functors out of metric Boolean algebras

Source: https://mathoverflow.net/questions/109916
Credit: MathOverflow question 109916 ("Categorical properties of metric Boolean algebras").

Following Kolmogorov, a Boolean algebra `B` is *metric* if it carries a map `μ : B → ℝ` with
1. `x ∧ y = 0 ⇒ μ(x ∨ y) = μ x + μ y`, and
2. `x ≠ 0 ⇒ μ x > 0`;
the composite `d(x, y) = μ(x + y)` of symmetric difference and `μ` is then a metric. The asker
considers `Bool` (Boolean algebras), `Met` (metric spaces with non-expansive maps) and `MBool`
(metric Boolean algebras with non-expansive Boolean homomorphisms), and asks:
* what are the main differences between the categories `MBool` and `Bool`?
* do the two forgetful functors `MBool → Bool` and `MBool → Met` have left adjoints?

Formalization notes:
* The first bullet is open-ended ("main differences") and has no single formal counterpart; `main`
  formalizes the second, precise bullet, for both forgetful functors.
* `MBool` below: objects are a Boolean algebra (on a `Type`) with `μ` satisfying exactly axioms 1
  and 2; the distance is `d x y = μ (x ∆ y)` (`∆` is Mathlib's symmetric difference `symmDiff`).
  Morphisms are Boolean homomorphisms (`BoundedLatticeHom`, which automatically preserve
  complements) that are non-expansive: `d (f x) (f y) ≤ d x y`.
* `Bool` is Mathlib's category `BoolAlg` of Boolean algebras.
* `Met` below: objects are metric spaces (on a `Type`), morphisms are non-expansive maps
  (`LipschitzWith 1`). The forgetful functor equips a metric Boolean algebra with its metric
  `d`; the metric axioms for `d` are proved below (`MBool.metricSpace`).
* "Has a left adjoint" is: there is a functor `F` with an adjunction `F ⊣ U`.
-/

namespace OMA.S_mo_109916

open CategoryTheory

/-- A metric Boolean algebra in Kolmogorov's sense. -/
structure MBool where
  /-- the underlying type -/
  carrier : Type
  [str : BooleanAlgebra carrier]
  /-- the measure `μ : B → ℝ` -/
  μ : carrier → ℝ
  /-- axiom 1: additivity on disjoint elements -/
  additive : ∀ x y : carrier, x ⊓ y = ⊥ → μ (x ⊔ y) = μ x + μ y
  /-- axiom 2: positivity on nonzero elements -/
  pos : ∀ x : carrier, x ≠ ⊥ → 0 < μ x

instance (B : MBool) : BooleanAlgebra B.carrier := B.str

instance : CoeSort MBool Type := ⟨MBool.carrier⟩

/-- The distance `d x y = μ (x ∆ y)` of a metric Boolean algebra. -/
def MBool.d (B : MBool) (x y : B) : ℝ := B.μ (symmDiff x y)

/-- Morphisms of `MBool`: non-expansive Boolean homomorphisms. -/
structure MBool.Hom (B C : MBool) where
  /-- the underlying Boolean homomorphism -/
  toHom : BoundedLatticeHom B C
  /-- non-expansiveness -/
  nonexp : ∀ x y : B, C.d (toHom x) (toHom y) ≤ B.d x y

instance : Category MBool where
  Hom := MBool.Hom
  id B := ⟨BoundedLatticeHom.id B, fun _ _ => le_rfl⟩
  comp f g := ⟨g.toHom.comp f.toHom, fun x y => (g.nonexp _ _).trans (f.nonexp x y)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The metric `d x y = μ (x ∆ y)` on a metric Boolean algebra. -/
noncomputable def MBool.metricSpace (B : MBool) : MetricSpace B where
  dist := B.d
  dist_self x := by
    have h := B.additive ⊥ ⊥ (by simp)
    simp only [bot_sup_eq] at h
    simp only [MBool.d, symmDiff_self]
    linarith
  dist_comm x y := by simp [MBool.d, symmDiff_comm]
  dist_triangle x y z := by
    have hbot : B.μ ⊥ = 0 := by
      have h := B.additive ⊥ ⊥ (by simp)
      simp only [bot_sup_eq] at h
      linarith
    have nonneg : ∀ w : B.carrier, 0 ≤ B.μ w := fun w => by
      by_cases hw : w = ⊥
      · rw [hw, hbot]
      · exact (B.pos w hw).le
    have mono : ∀ u v : B.carrier, u ≤ v → B.μ u ≤ B.μ v := fun u v huv => by
      have h2 := B.additive u (v \ u) (by simp [inf_sdiff_self_right])
      rw [sup_sdiff_cancel_right huv] at h2
      linarith [nonneg (v \ u)]
    have subadd : ∀ u v : B.carrier, B.μ (u ⊔ v) ≤ B.μ u + B.μ v := fun u v => by
      have h := B.additive u (v \ u) (by simp [inf_sdiff_self_right])
      rw [sup_sdiff_self_right] at h
      linarith [mono (v \ u) v sdiff_le]
    exact (mono _ _ (symmDiff_triangle x y z)).trans (subadd _ _)
  eq_of_dist_eq_zero {x y} h := by
    by_contra hxy
    have := B.pos (symmDiff x y) (fun h' => hxy (symmDiff_eq_bot.1 h'))
    exact (ne_of_gt this) h

/-- A metric space (on a `Type`). -/
structure MetSp where
  /-- the underlying type -/
  carrier : Type
  [str : MetricSpace carrier]

instance (X : MetSp) : MetricSpace X.carrier := X.str

instance : CoeSort MetSp Type := ⟨MetSp.carrier⟩

/-- The category `Met` of metric spaces and non-expansive maps. -/
instance : Category MetSp where
  Hom X Y := {f : X → Y // LipschitzWith 1 f}
  id X := ⟨id, LipschitzWith.id⟩
  comp f g := ⟨g.1 ∘ f.1, by simpa using g.2.comp f.2⟩

/-- The forgetful functor `MBool → Bool`. -/
def forgetToBool : MBool ⥤ BoolAlg where
  obj B := BoolAlg.of B
  map f := BoolAlg.ofHom f.toHom

/-- A metric Boolean algebra as a metric space. -/
noncomputable def MBool.toMetSp (B : MBool) : MetSp := @MetSp.mk B B.metricSpace

/-- The forgetful functor `MBool → Met`, equipping `B` with the metric `d`. -/
noncomputable def forgetToMet : MBool ⥤ MetSp where
  obj B := B.toMetSp
  map {B C} f := ⟨fun x : B => f.toHom x, LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]; exact f.nonexp x y⟩

/-- MathOverflow 109916: neither forgetful functor `MBool → Bool` nor `MBool → Met` has a left
adjoint. -/
theorem main :
    (¬ ∃ F : BoolAlg.{0} ⥤ MBool, Nonempty (F ⊣ forgetToBool)) ∧
    (¬ ∃ F : MetSp ⥤ MBool, Nonempty (F ⊣ forgetToMet)) := by
  sorry

end OMA.S_mo_109916
