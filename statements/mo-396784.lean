import Mathlib.Order.Filter.CountableInter
import Mathlib.Topology.Constructions
import Mathlib.Topology.GDelta.Basic

/-!
# Countably complete maximal nowhere-meager filters

Source: https://mathoverflow.net/questions/396784
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The source asks whether the existence of such a filter on Cantor space is consistent.
Here the statement is oriented as nonexistence, so a filter of the requested kind
would refute it. Maximality ranges over all filters whose members are nowhere meager.
-/

namespace OMA.S_mo_396784

local instance : TopologicalSpace Bool := ⊥

/-- Cantor space with the product topology on copies of the discrete two-point space. -/
abbrev CantorSpace := ℕ → Bool

def IsNowhereMeager (s : Set CantorSpace) : Prop :=
  ∀ U : Set CantorSpace, IsOpen U → U.Nonempty → ¬ IsMeagre (s ∩ U)

def IsNowhereMeagerFilter (F : Filter CantorSpace) : Prop :=
  ∀ s ∈ F, IsNowhereMeager s

theorem main :
    ∀ F : Filter CantorSpace, IsNowhereMeagerFilter F →
      (∀ G : Filter CantorSpace, G ≤ F → IsNowhereMeagerFilter G → G = F) →
      ¬ CountableInterFilter F := by
  sorry

end OMA.S_mo_396784
