import Mathlib

/-!
# Comparing the projections after interchanging two cobordisms
Source: https://mathoverflow.net/questions/495822

Use the convention (x,0) ~ (f x,1). Write W from M to N and V for its
inverse. A and B are the product identifications of WV and VW relative
to their outside boundaries. We retain only the underlying topological
data of the construction. The question takes the constructed k as given.
On V it keeps the representative and on W it applies the equivalence e
whose boundary values are f and g. The two equations for k specify this
cut and regluing, without any condition on its circle coordinate.

The last assertion gives the real lift method for arbitrary circle-valued
maps, whether or not they are fibrations.
-/

noncomputable section
namespace OMA.S_mo_495822
open scoped unitInterval

variable {M N W V : Type} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace W] [TopologicalSpace V]

def seam (b : N → W) (c : N → V) (s t : W ⊕ V) : Prop :=
  ∃ y, s = Sum.inl (b y) ∧ t = Sum.inr (c y)

abbrev JoinSpace (b : N → W) (c : N → V) := Quot (seam b c)

def left (b : N → W) (c : N → V) (w : W) : JoinSpace b c :=
  Quot.mk _ (Sum.inl w)

def right (b : N → W) (c : N → V) (v : V) : JoinSpace b c :=
  Quot.mk _ (Sum.inr v)

def ends (f : M ≃ₜ M) (s t : M × I) : Prop :=
  ∃ x, s = (x, 0) ∧ t = (f x, 1)

abbrev Torus (f : M ≃ₜ M) := Quot (ends f)

def q (f : M ≃ₜ M) (z : M × I) : Torus f := Quot.mk _ z

def proj (f : M ≃ₜ M) : C(Torus f, AddCircle (1 : ℝ)) where
  toFun := Quot.lift (fun z : M × I => ((z.2 : ℝ) : AddCircle (1 : ℝ))) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    change ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_period, AddCircle.coe_zero])
  continuous_toFun := continuous_quot_lift _ ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_subtype_val.comp continuous_snd))

theorem main :
    (∀ (M N W V : Type) [TopologicalSpace M] [TopologicalSpace N]
      [TopologicalSpace W] [TopologicalSpace V]
      (f : M ≃ₜ M) (g : N ≃ₜ N)
      (a : M → W) (b : N → W) (c : N → V) (d : M → V)
      (A : JoinSpace b c ≃ₜ M × I) (B : JoinSpace d a ≃ₜ N × I)
      (e : W ≃ₜ W),
      (∀ x, A (left b c (a x)) = (x, 0)) →
      (∀ x, A (right b c (d x)) = (x, 1)) →
      (∀ y, B (left d a (c y)) = (y, 0)) →
      (∀ y, B (right d a (b y)) = (y, 1)) →
      (∀ x, e (a x) = a (f x)) → (∀ y, e (b y) = b (g y)) →
      (∃ k : C(Torus f, Torus g),
        (∀ w, k (q f (A (left b c w))) = q g (B (right d a (e w)))) ∧
        (∀ v, k (q f (A (right b c v))) = q g (B (left d a v)))) ∧
      (∀ k : C(Torus f, Torus g),
      (∀ w, k (q f (A (left b c w))) = q g (B (right d a (e w)))) →
      (∀ v, k (q f (A (right b c v))) = q g (B (left d a v))) →
      ((proj g).comp k).Homotopic (proj f))) ∧
    (∀ (X : Type) [TopologicalSpace X] (p r : C(X, AddCircle (1 : ℝ))) (u : C(X, ℝ)),
      (∀ x, p x - r x = (u x : AddCircle (1 : ℝ))) → p.Homotopic r) := by
  sorry

end OMA.S_mo_495822
