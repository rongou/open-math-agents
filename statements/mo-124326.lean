import Mathlib

/-!
# Information about permutation characters from a local action

Source: https://mathoverflow.net/questions/124326
-/

namespace OMA.S_mo_124326

abbrev Actors (K : Type*) := K × Equiv.Perm (Fin 4)
abbrev Points (K : Type*) := K × Fin 4

/-- Left translation on the first factor and the full symmetric action on the second. -/
def action (K : Type*) [Group K] : Actors K →* Equiv.Perm (Points K) where
  toFun g := (Equiv.mulLeft g.1).prodCongr g.2
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp [mul_assoc]

/-- The complex permutation representation on coordinate functions. -/
noncomputable def permRep {G X : Type*} [Group G] (p : G →* Equiv.Perm X) :
    Representation ℂ G (X → ℂ) where
  toFun g :=
    { toFun := fun f x => f (p g⁻¹ x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp

/-- The orbit of the point stabilizer is nontrivial, and any ordered pair of
distinct points of that orbit can be taken to any other such ordered pair. -/
def hasTwoTransitiveSuborbit {G X : Type*} [Group G] (p : G →* Equiv.Perm X) : Prop :=
  ∃ (v u : X) (S : Set X), u ≠ v ∧ u ∈ S ∧
    (∀ x, x ∈ S ↔ ∃ g : G, p g v = v ∧ p g u = x) ∧
    (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ≠ u ∧ y ≠ u) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S, x ≠ y → x' ≠ y' →
      ∃ g : G, p g v = v ∧ p g x = x' ∧ p g y = y'

/-- The nontrivial one-dimensional character of the integral unit group. -/
noncomputable def signLine : Representation ℂ ℤˣ ℂ where
  toFun u := ((u : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_comm]

/-- In this finite faithful transitive action with a doubly transitive three-point
suborbit, each inflated K-representation has intertwiner dimension equal to its
degree. For the sign line both its degree and its multiplicity are one. -/
theorem main :
    (∀ (K : Type) [Group K] [Fintype K],
      Function.Injective (action K) ∧
      (∀ x y : Points K, ∃ g, action K g x = y) ∧
      hasTwoTransitiveSuborbit (action K) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ K V),
        Module.finrank ℂ (Representation.IntertwiningMap
          (ρ.comp (MonoidHom.fst K (Equiv.Perm (Fin 4)))) (permRep (action K))) =
          Module.finrank ℂ V) ∧
    let χ := signLine.comp (MonoidHom.fst ℤˣ (Equiv.Perm (Fin 4)))
    Representation.IsIrreducible χ ∧ (∃ g, χ g ≠ 1) ∧ Module.finrank ℂ ℂ = 1 ∧
      Module.finrank ℂ (Representation.IntertwiningMap χ (permRep (action ℤˣ))) = 1 := by
  sorry

end OMA.S_mo_124326
