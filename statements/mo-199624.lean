import Mathlib

/-!
# A determinantal approximation to the hard-core process on a finite graph

Source: https://mathoverflow.net/questions/199624/approximate-determinantal-point-process
Question by Andy Mack. Formalization and proof by @rhys-3.

The question asks for an example of a random subset process with a quantitative
total variation approximation by a determinantal process. On a finite graph,
condition independent Bernoulli vertex selections on their forming an independent
set. This is the hard-core law with activity p/(1-p). Its approximant has
kernel pI. The total variation error equals the probability of selecting both
ends of at least one edge, and is at most the number of edges times p squared.

Edges are pairs of distinct vertices. An undirected graph may be encoded by
choosing either orientation of each edge once. On the three-vertex path
the error is exactly p²(2-p), and the hard-core law admits no Hermitian
inclusion kernel for any 0 < p < 1.
-/

namespace OMA.S_mo_199624

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Mass of a subset under independent Bernoulli vertex selection. -/
def bernoulli (p : ℝ) (s : Finset V) : ℝ :=
  ∏ i : V, if i ∈ s then p else 1 - p

/-- The chosen vertices contain no edge. -/
def Free (E : Finset (V × V)) (s : Finset V) : Prop :=
  ∀ e ∈ E, ¬ (e.1 ∈ s ∧ e.2 ∈ s)

/-- Probability that the Bernoulli selection is independent. -/
noncomputable def goodMass (E : Finset (V × V)) (p : ℝ) : ℝ := by
  classical
  exact ∑ s : Finset V, if Free E s then bernoulli p s else 0

/-- The hard-core law, obtained by conditioning on independence. -/
noncomputable def hardCore (E : Finset (V × V)) (p : ℝ) (s : Finset V) : ℝ := by
  classical
  exact if Free E s then bernoulli p s / goodMass E p else 0

/-- Total variation of two finite laws, in the half-L1 convention. -/
noncomputable def tv (P Q : Finset V → ℝ) : ℝ :=
  (∑ s : Finset V, |P s - Q s|) / 2

/-- Inclusion probability of a fixed vertex set. -/
def inclusion (Q : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ s : Finset V, if A ⊆ s then Q s else 0

/-- The diagonal inclusion kernel of the approximating law. -/
def kernel (p : ℝ) : Matrix V V ℝ := Matrix.diagonal (fun _ => p)

theorem main :
    (∀ (V : Type*) [Fintype V] [DecidableEq V]
      (E : Finset (V × V)), (∀ e ∈ E, e.1 ≠ e.2) →
      ∀ p : ℝ, 0 ≤ p → p < 1 →
        (∀ s : Finset V, 0 ≤ bernoulli p s) ∧ (∑ s : Finset V, bernoulli p s) = 1 ∧
        (kernel (V := V) p).PosSemidef ∧
        (∀ A : Finset V, inclusion (bernoulli p) A =
          ((kernel p).submatrix (fun i : A => (i : V)) (fun i : A => (i : V))).det) ∧
        (∀ s, 0 ≤ hardCore E p s) ∧ (∑ s, hardCore E p s) = 1 ∧
        tv (hardCore E p) (bernoulli p) = 1 - goodMass E p ∧
        tv (hardCore E p) (bernoulli p) ≤ E.card * p ^ 2) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      tv (hardCore ({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) p) (bernoulli p) =
        p ^ 2 * (2 - p) ∧
      ¬ ∃ K : Matrix (Fin 3) (Fin 3) ℂ, K.IsHermitian ∧
        ∀ A : Finset (Fin 3), (inclusion (hardCore {(0, 1), (1, 2)} p) A : ℂ) =
          (K.submatrix (fun i : A => (i : Fin 3)) (fun i : A => (i : Fin 3))).det) := by
  sorry

end OMA.S_mo_199624
