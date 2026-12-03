import Mathlib
/-! Classification of bundles with fixed total space
https://mathoverflow.net/questions/463245 -/
namespace OMA.S_mo_463245
universe u
variable (G E : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E]
structure Act extends MulAction G E where
  cont : Continuous (fun z : G × E => toSMul.smul z.1 z.2)
variable {G E}
def Orb (a : Act G E) := @MulAction.orbitRel G E _ a.toMulAction
abbrev Base (a : Act G E) := Quotient (Orb a)
def Charts (a : Act G E) {B : Type u} [TopologicalSpace B] (p : E → B) : Prop :=
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ h : (p ⁻¹' U) ≃ₜ (U × G),
    (∀ x, ((h x).1 : B) = p x) ∧ ∀ g (x : p ⁻¹' U) (hx : p (a.smul g x) ∈ U),
      (h ⟨a.smul g x,hx⟩).2 = g * (h x).2
structure BundleData (G E : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] where
  act : Act G E
  B : Type u
  top : TopologicalSpace B
  p : E → B
  quot : Topology.IsQuotientMap p
  fibers : ∀ x y, p x = p y ↔ (Orb act).r x y
  charts : Charts act p
def Conj (a c : Act G E) (h : E ≃ₜ E) := ∀ g x, h (a.smul g x) = c.smul g (h x)
theorem main : (∀ a : Act G E, (∃ P : BundleData G E, P.act = a) ↔ Charts a (Quotient.mk (Orb a))) ∧
  (∀ (P Q : BundleData G E) (h : E ≃ₜ E), Conj P.act Q.act h ↔ Conj P.act Q.act h ∧ ∃ k : @Homeomorph P.B Q.B P.top Q.top, ∀ x, k (P.p x) = Q.p (h x)) := by sorry
end OMA.S_mo_463245
