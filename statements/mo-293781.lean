import Mathlib
/-! # Chevalley-Eilenberg cohomology of polynomial vector fields
https://mathoverflow.net/questions/293781

For the Lie algebra of polynomial derivations, this states the precise
criterion for two adjoint-valued 2-cocycles to determine the same
Chevalley--Eilenberg cohomology class, and its equivalent extension form.
-/
namespace OMA.S_mo_293781
abbrev A (n : ℕ) := Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ)
abbrev Two (n : ℕ) := AlternatingMap ℝ (A n) (A n) (Fin 2)
noncomputable def val₂ {n : ℕ} (c : Two n) (x y : A n) : A n := c ![x,y]
noncomputable def IsCocycle {n : ℕ} (c : Two n) : Prop :=
  ∀ x y z, ⁅x,val₂ c y z⁆ - ⁅y,val₂ c x z⁆ + ⁅z,val₂ c x y⁆ -
    val₂ c ⁅x,y⁆ z + val₂ c ⁅x,z⁆ y - val₂ c ⁅y,z⁆ x = 0
noncomputable def bracket₂ {n : ℕ} (c : Two n) (p q : A n × A n) : A n × A n :=
  (⁅p.1,q.1⁆, ⁅p.1,q.2⁆ + ⁅p.2,q.1⁆ + val₂ c p.1 q.1)
noncomputable def extensionCriterion {n : ℕ} (c d : Two n) : Prop :=
  ∀ e : (A n × A n) ≃ₗ[ℝ] (A n × A n),
    (∀ u, e (0,u) = (0,u)) → (∀ p, (e p).1 = p.1) →
      (∀ p q, e (bracket₂ c p q) = bracket₂ d (e p) (e q)) →
      ∀ x y, val₂ c x y - val₂ d x y = 0
 theorem main : ∀ (n : ℕ) (_ : 0 < n) (c d : Two n),
    IsCocycle c → IsCocycle d →
    ((∃ t : A n →ₗ[ℝ] A n, ∀ x y,
        val₂ c x y - val₂ d x y = ⁅x,t y⁆ + ⁅t x,y⁆ - t ⁅x,y⁆) ↔
      ∃ e : (A n × A n) ≃ₗ[ℝ] (A n × A n),
        (∀ u, e (0,u) = (0,u)) ∧ (∀ p, (e p).1 = p.1) ∧
        ∀ p q, e (bracket₂ c p q) = bracket₂ d (e p) (e q)) := by sorry
end OMA.S_mo_293781
