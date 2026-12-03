import Mathlib

/-!
# Recovering a binary function on a lattice by studying its sum along closed walks

Source: https://mathoverflow.net/questions/462058
Question by GSofer. Formalization credit: @Brean0.

The source starts both coordinates at 1. Subtracting 1 from each puts the device at
`(0, 0)` in the same quarter-plane. The observation at length `2 * n` is a multiset
with one entry per ordered closed walk. A single reflection exchanges the two axes.

Injectivity modulo this reflection also gives an effective way to recover any finite
ball up to reflection. For a fixed radius, if no finite observation prefix determined
the ball, compactness of pairs of binary labelings would give a pair agreeing on every
observation and disagreeing on that ball in both orientations. Each prefix can be
tested by exhaustive enumeration since a closed walk of length twice N stays within
distance N of the corner. One can search for a sufficient prefix and enumerate the
compatible ball labelings. The theorem concerns the source's single-device question.
-/

namespace OMA.S_mo_462058

abbrev Vertex := ℕ × ℕ

/-- Each legal unit step occurs once. A boundary vertex has no step through either axis. -/
def neighbors (v : Vertex) : List Vertex :=
  [(v.1 + 1, v.2), (v.1, v.2 + 1)] ++
    (if v.1 = 0 then [] else [(v.1 - 1, v.2)]) ++
    (if v.2 = 0 then [] else [(v.1, v.2 - 1)])

/-- All sums for walks of the specified length from `v` to the corner.
The zero-length walk contributes its single vertex. Each further step prepends one
vertex, so a positive-length walk from the corner counts it at both endpoints. -/
def walkSums (f : Vertex → Bool) : ℕ → Vertex → Multiset ℕ
  | 0, v => if v = (0, 0) then {(f v).toNat} else 0
  | m + 1, v =>
      (((neighbors v) : Multiset Vertex).bind (walkSums f m)).map
        (fun s => (f v).toNat + s)

theorem main :
    ∀ f g : Vertex → Bool,
      (∀ n : ℕ, walkSums f (2 * n) (0, 0) = walkSums g (2 * n) (0, 0)) →
      f = g ∨ (∀ v : Vertex, f v = g (v.2, v.1)) := by
  sorry

end OMA.S_mo_462058
