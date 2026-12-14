import Mathlib

/-!
# Reconstructing an adjacency polynomial from three cards

Source: https://mathoverflow.net/questions/373493
Reference: B. Bollobás, Almost every graph has reconstruction number three,
https://doi.org/10.1002/jgt.3190140102.

Use the uniform model of labeled simple graphs. A card is the
induced graph after deleting one vertex. Bollobás's theorem supplies
three cards that determine the entire graph up to isomorphism with
probability tending to one. The same cards therefore determine the
adjacency characteristic polynomial.
-/

namespace OMA.S_mo_373493

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def card {n : ℕ} (G : Graph n) (v : Fin n) :=
  G.induce {w : Fin n | w ≠ v}

def SameCards {n : ℕ} (G H : Graph n) (v : Fin 3 ↪ Fin n) : Prop :=
  ∃ w : Fin 3 ↪ Fin n, ∀ i, Nonempty (SimpleGraph.Iso (card G (v i)) (card H (w i)))

noncomputable def adjacencyPolynomial {n : ℕ} (G : Graph n) : Polynomial ℤ := by
  classical
  exact (G.adjMatrix ℤ).charpoly

def DeterminesPolynomial {n : ℕ} (G : Graph n) : Prop :=
  ∃ v : Fin 3 ↪ Fin n, ∀ H : Graph n, SameCards G H v →
    adjacencyPolynomial G = adjacencyPolynomial H

noncomputable def probability (n : ℕ) : ℝ :=
  (Nat.card {G : Graph n // DeterminesPolynomial G} : ℝ) / (Nat.card (Graph n) : ℝ)

theorem main :
    Filter.Tendsto probability Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_373493
