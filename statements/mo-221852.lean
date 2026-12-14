import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

/-!
# MathOverflow 221852
Source: https://mathoverflow.net/questions/221852
Credit: @agi2029

Cost-preserving Set Cover reduction for the shortest path formulation.
In the complete unit graph, every list without repetitions is a simple
path of length one less than the number of vertices. The extra vertex
none forms its own mandatory singleton group. Groups may overlap.
-/

namespace OMA.S_mo_221852

variable {m n : ℕ}

def Cover (S : Fin n → Finset (Fin m)) (C : Finset (Fin n)) : Prop :=
  ∀ i, ∃ j ∈ C, i ∈ S j

def groups (S : Fin n → Finset (Fin m)) : Option (Fin m) → Finset (Option (Fin n))
  | none => {none}
  | some i => (Finset.univ.filter fun j => i ∈ S j).image some

def Visits (G : Option (Fin m) → Finset (Option (Fin n)))
    (p : List (Option (Fin n))) : Prop :=
  p.Nodup ∧ ∀ g, ∃ v ∈ p, v ∈ G g

def decode (p : List (Option (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun j => some j ∈ p

theorem main : ∀ {m n : ℕ} (S : Fin n → Finset (Fin m)),
    (∀ C, Cover S C → ∃ p, Visits (groups S) p ∧ p.length - 1 = C.card) ∧
    (∀ p, Visits (groups S) p → Cover S (decode p) ∧ (decode p).card ≤ p.length - 1) ∧
    (∀ (r : ℕ) p, Visits (groups S) p →
      (∀ q, Visits (groups S) q → p.length - 1 ≤ r * (q.length - 1)) →
      Cover S (decode p) ∧ ∀ C, Cover S C → (decode p).card ≤ r * C.card) := by
  sorry

end OMA.S_mo_221852
