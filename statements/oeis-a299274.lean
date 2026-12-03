import Mathlib

/-!
# A299274: Coordination sequence for "hal" 3D uniform tiling.

Source: https://oeis.org/A299274
Credit: @ColeBallard

Conjecture stated here (OEIS A299274, offset 0), from N. J. A. Sloane, Feb 13 2018: "Based on the
120 terms computed from the definition by Davide M. Proserpio, and using gfun, it appears that the
g.f. is p(x)/q(x)", with
  p(x) = 6*x^43 + 12*x^42 + 26*x^41 + ... + 41*x^3 + 16*x^2 + 5*x + 1
         (all 44 coefficients in `pCoeffs` below),
  q(x) = (x + 1)*(x^2 + 1)*(x^6 + x^3 + 1)*(x^2 + x + 1)^2*(x^4 - x^3 + x^2 - x + 1)^2*(1 - x)^3
         *(x^4 + x^3 + x^2 + x + 1)^3
       = (1-x^3)*(1-x^4)*(1-x^5)*(1-x^9)*(1-x^10)^2/((1-x)^3*(1+x)^2),
"at present I am only willing to state it as a conjecture". It is stated as `mk a * q = p`, with
q in the first factored form and p as its list of 44 coefficients.

The net. hal (RCSR; also HL42, 4/3/c8, Grünbaum's uniform tiling #21, the f-tCO-trille tiling of
The Symmetries of Things; Wells' 4-connected Fm-3m net 96(k)) is the vertex-edge graph of a uniform
tiling of 3-space. It is uninodal: its vertices form the single orbit of the Wyckoff position 96k
(w, u, u) of the space group Fm-3m (No. 225), cubic cell of side 1. Here the uniform embedding is
used: w = (3√2 - 2)/28 ≈ 0.0801, u = (4 + √2)/28 ≈ 0.1934, where every vertex has exactly four
nearest neighbours, all at distance 2w (the edge length), and these are its edges (the next
distance is ≈ 0.226). Every vertex has degree 4.
The graph is periodic under the fcc lattice spanned by t1 = (0, 1/2, 1/2), t2 = (1/2, 0, 1/2),
t3 = (1/2, 1/2, 0), with 24 vertices per primitive cell. The vertex (x, y, z, i) is the point
x t1 + y t2 + z t3 + p_i, where p_i (fractional cubic coordinates) is:
  i = 0: V at (0.0801, 0.1934, 0.1934)
  i = 1: V at (0.0801, 0.1934, 0.8066)
  i = 2: V at (0.0801, 0.3066, 0.3066)
  i = 3: V at (0.0801, 0.3066, 0.6934)
  i = 4: V at (0.1934, 0.0801, 0.1934)
  i = 5: V at (0.1934, 0.0801, 0.8066)
  i = 6: V at (0.1934, 0.1934, 0.0801)
  i = 7: V at (0.1934, 0.1934, 0.9199)
  i = 8: V at (0.1934, 0.3066, 0.4199)
  i = 9: V at (0.1934, 0.3066, 0.5801)
  i = 10: V at (0.1934, 0.4199, 0.3066)
  i = 11: V at (0.1934, 0.4199, 0.6934)
  i = 12: V at (0.3066, 0.0801, 0.3066)
  i = 13: V at (0.3066, 0.0801, 0.6934)
  i = 14: V at (0.3066, 0.1934, 0.4199)
  i = 15: V at (0.3066, 0.1934, 0.5801)
  i = 16: V at (0.3066, 0.3066, 0.0801)
  i = 17: V at (0.3066, 0.3066, 0.9199)
  i = 18: V at (0.3066, 0.4199, 0.1934)
  i = 19: V at (0.3066, 0.4199, 0.8066)
  i = 20: V at (0.4199, 0.1934, 0.3066)
  i = 21: V at (0.4199, 0.1934, 0.6934)
  i = 22: V at (0.4199, 0.3066, 0.1934)
  i = 23: V at (0.4199, 0.3066, 0.8066)
`adj i` lists the neighbours of (0, 0, 0, i) as quadruples (dx, dy, dz, j); the edge set is
invariant under the lattice translations (and symmetric), so (x, y, z, i) is adjacent exactly to the
(x + dx, y + dy, z + dz, j). The net is vertex-transitive, so the base vertex (0, 0, 0, 0) is
arbitrary. From it this graph reproduces all 121 terms (n = 0..120) of the b-file of A299274
(D. M. Proserpio, ToposPro), and the same holds from every vertex for n = 0..12.
(Computed from this graph, the conjectured identity also holds for the coefficients n = 0..1000.)
-/

namespace OMA.S_oeis_a299274

/-- `(x, y, z, i)` is the vertex `i` of the primitive cell, translated by `x t1 + y t2 + z t3`. -/
abbrev Vertex := ℤ × ℤ × ℤ × Fin 24

/-- The neighbours of `(0, 0, 0, i)`, as `(dx, dy, dz, j)`. -/
def adj : Fin 24 → List (ℤ × ℤ × ℤ × Fin 24) := ![
  [(0, -1, 0, 21), (0, 0, 0, 2), (0, 0, 0, 4), (0, 0, 0, 6)],
  [(0, 0, 0, 3), (0, 0, 0, 5), (0, 0, 0, 7), (1, 0, -1, 20)],
  [(0, -1, 0, 23), (0, 0, 0, 0), (0, 0, 0, 8), (0, 0, 0, 10)],
  [(0, 0, 0, 1), (0, 0, 0, 9), (0, 0, 0, 11), (1, 0, -1, 22)],
  [(-1, 0, 0, 11), (0, 0, 0, 0), (0, 0, 0, 6), (0, 0, 0, 12)],
  [(0, 0, 0, 1), (0, 0, 0, 7), (0, 0, 0, 13), (0, 1, -1, 10)],
  [(-1, -1, 1, 7), (0, 0, 0, 0), (0, 0, 0, 4), (0, 0, 0, 16)],
  [(0, 0, 0, 1), (0, 0, 0, 5), (0, 0, 0, 17), (1, 1, -1, 6)],
  [(0, 0, 0, 2), (0, 0, 0, 9), (0, 0, 0, 10), (0, 0, 0, 14)],
  [(0, 0, 0, 3), (0, 0, 0, 8), (0, 0, 0, 11), (0, 0, 0, 15)],
  [(0, -1, 1, 5), (0, 0, 0, 2), (0, 0, 0, 8), (0, 0, 0, 18)],
  [(0, 0, 0, 3), (0, 0, 0, 9), (0, 0, 0, 19), (1, 0, 0, 4)],
  [(-1, 0, 0, 19), (0, 0, 0, 4), (0, 0, 0, 14), (0, 0, 0, 20)],
  [(0, 0, 0, 5), (0, 0, 0, 15), (0, 0, 0, 21), (0, 1, -1, 18)],
  [(0, 0, 0, 8), (0, 0, 0, 12), (0, 0, 0, 15), (0, 0, 0, 20)],
  [(0, 0, 0, 9), (0, 0, 0, 13), (0, 0, 0, 14), (0, 0, 0, 21)],
  [(-1, -1, 1, 17), (0, 0, 0, 6), (0, 0, 0, 18), (0, 0, 0, 22)],
  [(0, 0, 0, 7), (0, 0, 0, 19), (0, 0, 0, 23), (1, 1, -1, 16)],
  [(0, -1, 1, 13), (0, 0, 0, 10), (0, 0, 0, 16), (0, 0, 0, 22)],
  [(0, 0, 0, 11), (0, 0, 0, 17), (0, 0, 0, 23), (1, 0, 0, 12)],
  [(-1, 0, 1, 1), (0, 0, 0, 12), (0, 0, 0, 14), (0, 0, 0, 22)],
  [(0, 0, 0, 13), (0, 0, 0, 15), (0, 0, 0, 23), (0, 1, 0, 0)],
  [(-1, 0, 1, 3), (0, 0, 0, 16), (0, 0, 0, 18), (0, 0, 0, 20)],
  [(0, 0, 0, 17), (0, 0, 0, 19), (0, 0, 0, 21), (0, 1, 0, 2)]]

/-- The neighbours of a vertex: translate the neighbour list of its vertex type. -/
def neighbors (v : Vertex) : Finset Vertex :=
  ((adj v.2.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, v.2.2.1 + d.2.2.1, d.2.2.2))).toFinset

/-- The vertices at graph distance at most `n` from the base vertex `(0, 0, 0, 0)`. -/
def ball : ℕ → Finset Vertex
  | 0 => {(0, 0, 0, 0)}
  | n + 1 => ball n ∪ (ball n).biUnion neighbors

/-- The coordination sequence: the number of vertices at distance exactly `n` from the base. -/
def a : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((ball (n + 1)).card : ℤ) - (ball n).card

/-- The numerator `p(x)`: its coefficients of `x^0, x^1, ..., x^43`. -/
def pCoeffs : List ℤ :=
  [1, 5, 16, 41, 87, 166, 285, 453, 680, 964, 1308, 1701, 2127, 2567, 2992, 3379, 3695,
    3931, 4040, 4038, 3887, 3630, 3267, 2835, 2367, 1889, 1426, 1006, 645, 368, 173, 50,
    -10, -35, -30, -14, 9, 31, 45, 47, 38, 26, 12, 6]

open PowerSeries in
/-- Sloane's conjectured generating function `p(x)/q(x)`, as `A(x) * q(x) = p(x)`, with `q` in
the factored form of the OEIS entry. -/
theorem main :
    mk a * ((X + 1) * (X ^ 2 + 1) * (X ^ 6 + X ^ 3 + 1) * (X ^ 2 + X + 1) ^ 2 *
        (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) ^ 2 * (1 - X) ^ 3 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 3 :
          PowerSeries ℤ) =
      mk fun n => pCoeffs.getD n 0 := by
  sorry

end OMA.S_oeis_a299274
