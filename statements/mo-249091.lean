import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Cartan's canonical embedding of a symmetric space G / K into G

Source: https://mathoverflow.net/questions/249091 (comments by Robert Bryant on the unanswered question).
Credit: @yhay81

In his comments on the question, Robert Bryant recalls Cartan's canonical embedding of a
symmetric space $G / K$ into $G$: given an involution $\sigma : G \to G$ with fixed subgroup
$K = \{g \in G \mid \sigma(g) = g\}$, the map $\iota : G / K \to G$ given by
$\iota(gK) = g \sigma(g)^{-1}$ is well-defined and injective, intertwines left multiplication
on $G / K$ with the $\sigma$-twisted conjugation $h \cdot x = h x \sigma(h)^{-1}$ on $G$, and
when $G$ carries a bi-invariant metric, every $\sigma$-twisted conjugation is an isometry.
This statement formalizes all of these algebraic and metric properties.

Not stated here: exceptional symmetric spaces $E_I, E_{II}, E_{III}, E_{IV}$ of $E_6$ or the
Riemannian metric scale factor.
-/

namespace OMA.S_mo_249091

/-- The subgroup of elements of `G` fixed by an automorphism `σ : MulAut G`. -/
def fixedSubgroup {G : Type} [Group G] (σ : MulAut G) : Subgroup G where
  carrier := {g | σ g = g}
  mul_mem' ha hb := by simp [Set.mem_ofPred_eq] at ha hb ⊢; rw [ha, hb]
  one_mem' := by simp
  inv_mem' ha := by simp [Set.mem_ofPred_eq] at ha ⊢; rw [ha]

/-- Cartan's canonical map `G ⧸ K → G`, `g K ↦ g * (σ g)⁻¹`, is well-defined, injective, and
intertwines left multiplication with `σ`-twisted conjugation; moreover, for any bi-invariant
metric on `G`, every `σ`-twisted conjugation is an isometry. -/
theorem main :
    (∀ (G : Type) [Group G] (σ : MulAut G), (∀ g : G, σ (σ g) = g) →
      ∃ ι : (G ⧸ fixedSubgroup σ) → G,
        (∀ g : G, ι (QuotientGroup.mk g) = g * (σ g)⁻¹) ∧
        Function.Injective ι ∧
        (∀ h g : G, ι (QuotientGroup.mk (h * g)) = h * ι (QuotientGroup.mk g) * (σ h)⁻¹)) ∧
    (∀ (G : Type) [Group G] [MetricSpace G] (σ : MulAut G),
      (∀ h x y : G, dist (h * x) (h * y) = dist x y) →
      (∀ h x y : G, dist (x * h) (y * h) = dist x y) →
        ∀ h : G, Isometry (fun x : G => h * x * (σ h)⁻¹)) := by
  sorry

end OMA.S_mo_249091
