import Mathlib

/-!
# Well-founded families of sets and topological convergence

Source: https://mathoverflow.net/questions/125540
Credit: @romius

Spadaro asks three existence questions, in increasing order of strength. Each of the
three affirmative answers is named separately. We use Hausdorff spaces, as in the
compactification in the question. A nontrivial sequence converging to a point is
taken in its complement. Cardinal-indexed sequences use the initial ordinal.
-/

namespace OMA.S_mo_125540

universe u

open Set Filter Cardinal
open scoped Topology Cardinal

/-- Each nonempty subspace has a relatively isolated point. -/
def Scattered (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, s.Nonempty → ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x}

/-- Countable intersections of opens are open. -/
def IsPSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsGδ U → IsOpen U

/-- A nonempty well-ordered net from each nonclosed set converges outside it. -/
def Pseudoradial (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, ¬ IsClosed s → ∃ (p : X) (_ : p ∉ s) (o : Ordinal.{u}),
    Nonempty o.ToType ∧ ∃ f : o.ToType → s,
      Tendsto (fun i => (f i : X)) atTop (𝓝 p)

/-- A sequence of length the initial ordinal of κ, taking values away from p. -/
def ConvergesFromOutside {X : Type u} [TopologicalSpace X] (κ : Cardinal.{u}) (p : X) : Prop :=
  ∃ f : κ.ord.ToType → X, (∀ i, f i ≠ p) ∧ Tendsto f atTop (𝓝 p)

/-- A regular uncountable subfamily retains its cardinality below a single member. -/
def Thick {α : Type*} (A : Set (Set α)) : Prop :=
  ∀ E : Set A, ℵ₀ < #E → (#E).IsRegular →
    ∃ a : A, #({b : A | b ∈ E ∧ b ≤ a} : Set A) = #E

/-- A countable cofinal subfamily covers A by its principal lower sets. -/
def Small {α : Type*} (A : Set (Set α)) : Prop :=
  ∃ C : Set A, C.Countable ∧ IsCofinal C

def FirstQuestion : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    T2Space X ∧ LindelofSpace X ∧ Scattered X ∧ IsPSpace X ∧ ¬ Pseudoradial X

def SecondQuestion : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ CompactSpace X ∧
    Scattered X ∧ ∃ p : X, ¬ (𝓝 p).IsCountablyGenerated ∧
      ∀ κ : Cardinal, ℵ₀ < κ → κ.IsRegular → ¬ ConvergesFromOutside κ p

def ThirdQuestion : Prop :=
  ∃ (α : Type) (A : Set (Set α)),
    WellFounded ((· < ·) : A → A → Prop) ∧
    (∀ a ∈ A, ∀ b ∈ A, a ∩ b ∈ A ∨ a ∩ b = ∅) ∧ Thick A ∧ ¬ Small A

theorem main : FirstQuestion ∧ SecondQuestion ∧ ThirdQuestion := by
  sorry

end OMA.S_mo_125540

