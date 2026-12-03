import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Polish

/-!
# Can closure rules characterize families of Gδ sets?

Source: https://mathoverflow.net/questions/109191
Credit: @NicholasWierenga

We interpret a positive universal closure rule as saying that whenever a specified family of
premises is present, at least one of finitely many specified conclusions is present. Allowing an
arbitrary set of rules encodes restrictions on the premise families, including cardinality,
disjointness, and nesting. The two clauses ask about realizability by arbitrary and by Polish
topologies, with the rules allowed to depend on the underlying set.
-/

namespace OMA.S_mo_109191

structure ClosureRule (X : Type) where
  premises : Set (Set X)
  conclusions : Finset (Set X)

def Satisfies {X : Type} (G : Set (Set X)) (rule : ClosureRule X) : Prop :=
  rule.premises ⊆ G → ∃ s ∈ rule.conclusions, s ∈ G

def Characterizable {X : Type} (realizable : Set (Set X) → Prop) : Prop :=
  ∃ rules : Set (ClosureRule X), ∀ G : Set (Set X),
    realizable G ↔ ∀ rule ∈ rules, Satisfies G rule

def Realizable {X : Type} (G : Set (Set X)) : Prop :=
  ∃ t : TopologicalSpace X, ∀ s : Set X, s ∈ G ↔ @IsGδ X t s

def PolishRealizable {X : Type} (G : Set (Set X)) : Prop :=
  ∃ t : TopologicalSpace X, @PolishSpace X t ∧ ∀ s : Set X, s ∈ G ↔ @IsGδ X t s

/-- Both realizability questions have negative answers for positive universal closure rules. -/
theorem main :
    (¬ ∀ X : Type, Characterizable (@Realizable X)) ∧
    (¬ ∀ X : Type, Characterizable (@PolishRealizable X)) := by
  sorry

end OMA.S_mo_109191
