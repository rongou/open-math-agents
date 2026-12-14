import Mathlib

/-! # Is there an algorithm for generating sets of routes that satisfy edge volume constraints?
Source: https://mathoverflow.net/questions/220736

In a finite observation window, a trip occupies one edge at each slice from its start to its end. It may remain on the same road segment or proceed to an incident outgoing segment. Explanations count indistinguishable trips of each trace. -/
namespace OMA.S_mo_220736

abbrev Trace (e t : ℕ) := Fin t → Option (Fin e)

def Trip {v e t : ℕ} (src dst : Fin e → Fin v) (r : Trace e t) : Prop :=
  (∃ i, (r i).isSome) ∧
  (∀ i j k, i ≤ j → j ≤ k → (r i).isSome → (r k).isSome → (r j).isSome) ∧
  (∀ i j a b, j.val = i.val + 1 → r i = some a → r j = some b → a = b ∨ dst a = src b)

instance {v e t} (s d : Fin e → Fin v) (r : Trace e t) : Decidable (Trip s d r) := by unfold Trip; infer_instance

def Explains {v e t} (s d : Fin e → Fin v) (n : Fin t → Fin e → ℕ) (m : Trace e t → ℕ) : Prop :=
  (∀ r, m r ≠ 0 → Trip s d r) ∧
  ∀ i a, (∑ r : Trace e t, if r i = some a then m r else 0) = n i a

instance {v e t} (s d : Fin e → Fin v) (n : Fin t → Fin e → ℕ) (m : Trace e t → ℕ) : Decidable (Explains s d n m) := by unfold Explains; infer_instance

def bound {e t} (n : Fin t → Fin e → ℕ) := ∑ i, ∑ a, n i a

/-- Enumerate bounded multiplicity vectors, lift to natural counts, and check the data. -/
def generate {v e t} (s d : Fin e → Fin v) (n : Fin t → Fin e → ℕ) : Finset (Trace e t → ℕ) :=
  ((Finset.univ : Finset (Trace e t → Fin (bound n + 1))).image (fun f r => (f r).val)).filter (Explains s d n)

/-- Sound and complete even among vectors with no multiplicity bound imposed. -/
theorem main : ∀ {v e t} (s d : Fin e → Fin v) (n : Fin t → Fin e → ℕ) (m : Trace e t → ℕ), m ∈ generate s d n ↔ Explains s d n m := by sorry

end OMA.S_mo_220736
