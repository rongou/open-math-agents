import Mathlib

/-!
# Expanding graphs from iterated zig-zag product

Source: https://mathoverflow.net/questions/181336
Asked by Ievgen Bondarenko.
Credit: @evnsnclr

The second question asks whether a zig-zag step strictly increases the second eigenvalue
relative to the outer graph, which is the previous graph in the displayed recurrence.
The answer gives a non-strict lower bound and leaves equality possible.
https://mathoverflow.net/a/335692

The opening sentence uses the zig-zag product of Reingold, Vadhan, and Wigderson. We use
their finite undirected regular graphs with locally numbered edge ends, represented by an
involutive rotation map. This allows loops and parallel edges, including the multiplicities
that arise in the graph products in the question. A port fixed by the rotation contributes
one loop step. The inner vertices label the outer edge ends. The product takes an inner
step, crosses the outer edge, and takes another inner step. Both degrees are positive for
normalization. Each input has at least two vertices, as in the opening comparison of
second eigenvalues.

The question cites the eigenvalue bound of Reingold, Vadhan, and Wigderson for the
normalized adjacency matrix. Their Definition 2.2 orders eigenvalues by absolute value,
counting multiplicity. For these symmetric stochastic matrices the second eigenvalue
in this sense is the maximum absolute Rayleigh quotient on zero-sum unit vectors.
https://www.math.mcgill.ca/goren/667.2010/Reingold.Vadhan.Wigderson.pdf#page=12

Not stated here: existence of an expanding family by unsquared iteration, which requires
a uniform spectral gap across the family.

We enumerated the three-step walks and checked their normalized matrix against the product
of the two within-cloud matrices and the rotation permutation between them. Summing each
cloud-to-cloud block and dividing by the cloud size recovered the outer normalized
adjacency exactly. With the four-vertex path with one loop at each endpoint as
the inner graph, numerical diagonalization gave a second eigenvalue in absolute value of
0.900969 for both the doubled seven-cycle and its zig-zag product, and 0.250000 and 0.723777
for the complete graph on five vertices and its product. For the doubled cycle, forward
ports are 0 and 3 and pair with backward
ports 1 and 2 respectively. For the complete graph, port i moves by i + 1 modulo 5.
-/

namespace OMA.S_mo_181336

/-- A regular undirected multigraph with locally numbered edge ends. -/
structure RotationGraph (V L : Type) where
  rotate : V × L → V × L
  involutive : Function.Involutive rotate

/-- An edge end contributes one to the multiplicity of its destination. -/
noncomputable def normalizedAdjacency {V L : Type} [Fintype L] [DecidableEq V]
    (G : RotationGraph V L) : Matrix V V ℝ :=
  fun u v => (∑ i : L, if (G.rotate (u, i)).1 = v then (1 : ℝ) else 0) / Fintype.card L

/-- The normalized adjacency of the zig-zag product on outer vertices paired with ports. -/
noncomputable def zigZagAdjacency {V L K : Type} [Fintype L] [Fintype K]
    [DecidableEq V] [DecidableEq L] (G : RotationGraph V L) (H : RotationGraph L K) :
    Matrix (V × L) (V × L) ℝ :=
  fun x y => ∑ i : L,
    let z := G.rotate (x.1, i)
    if z.1 = y.1 then normalizedAdjacency H x.2 i * normalizedAdjacency H z.2 y.2 else 0

/-- For a symmetric stochastic matrix on at least two vertices, the second largest eigenvalue magnitude. -/
noncomputable def secondEigenvalue {V : Type} [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : V → ℝ,
    (∑ v, f v) = 0 ∧ (∑ v, (f v) ^ 2) = 1 ∧
    r = |∑ u, ∑ v, f u * A u v * f v|}

theorem main :
    ∀ {n D d : ℕ}, 2 ≤ n → 2 ≤ D → 0 < d →
      ∀ (G : RotationGraph (Fin n) (Fin D)) (H : RotationGraph (Fin D) (Fin d)),
        secondEigenvalue (normalizedAdjacency G) < secondEigenvalue (zigZagAdjacency G H) := by
  sorry

end OMA.S_mo_181336

