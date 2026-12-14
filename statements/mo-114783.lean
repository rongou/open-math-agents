import Mathlib

/-!
# Triangulation of fundamental domains for surfaces and generators

Source: https://mathoverflow.net/questions/114783
Credit: @bufoproover

Start with a `2n`-gon whose sides are identified in pairs, with no cyclically
adjacent sides paired. It is a reduced fundamental polygon for a closed
orientable surface of genus `n / 2`: `n` is even and at least two, and all the
polygon vertices are identified in the quotient. Fix a triangulation by
diagonals between existing vertices. Cut and reglue only along sides of
these triangles, keeping the full side pairing and introducing no new
vertices or subdivisions.

The pointwise minimax question in the source clarification is to determine,
for the given triangulation and pairing, the minimum over all resulting
polygons of the maximum gap between identified sides. The gap counts sides
strictly between the pair along the shorter cyclic boundary arc. Thus the
standard polygon made of successive commutator blocks has maximum gap one.
The experiments at `n = 4` and `n = 6` are not a prescribed value for the
optimum in general.

Triangles have indices `0` through `2n - 3`, their oriented sides have
indices `0` through `2` in cyclic order, and boundary positions have indices
`0` through `2n - 1` in cyclic order. The full pairing `p` is a
fixed-point-free involution on triangle sides, with each gluing reversing the
side direction. Applying `p` and then taking the next side in the triangle
gives the permutation whose cycles are the quotient vertices.

An assembly swaps the sides glued in the interior and fixes the exposed sides.
The interior pairs connect all triangles and leave `2n` exposed sides, so
they are a spanning tree in the dual multigraph. Every such tree is allowed:
one can cut the initial polygon into its triangles and reglue along that tree.
The boundary order is the first return to exposed sides under the walk that
applies the assembly permutation and then turns to the next triangle side.
The nonadjacency assumption is on the initial polygon.

The finite formula for the optimum selects `2n - 3` pairs, using the
lexicographically earlier side of each pair as its representative. It retains
a selection exactly when the walk on all triangle sides is one cycle. For each
exposed pair, counting exposed sides on the walk in each direction gives the
two intervening-side counts. The formula counts the thresholds from `0` through
`n - 1` that all retained selections fail. The theorem states that this
number is the least actual maximum gap among the permitted assemblies.
-/

namespace OMA.S_mo_114783

abbrev TriangleSide (n : ℕ) : Type :=
  Fin (2 * n - 2) × Fin 3

def triangleTurn (n : ℕ) : Equiv.Perm (TriangleSide n) :=
  Equiv.prodCongr (Equiv.refl (Fin (2 * n - 2))) (finRotate 3)

def IsAssembly (n : ℕ) (p q : Equiv.Perm (TriangleSide n))
    (b : Fin (2 * n) ≃ ↥(Function.fixedPoints ⇑q)) : Prop :=
  let walk : Equiv.Perm (TriangleSide n) := q.trans (triangleTurn n)
  (∀ d : TriangleSide n, q d = d ∨ q d = p d) ∧
  (∀ d e : TriangleSide n,
    Relation.EqvGen
      (fun x y : TriangleSide n => y = triangleTurn n x ∨ y = q x) d e) ∧
  (∀ i : Fin (2 * n), ∃ k : ℕ,
    0 < k ∧
    (walk ^ k) (b i).val = (b (finRotate (2 * n) i)).val ∧
    (∀ j : ℕ, 0 < j → j < k →
      let d := (walk ^ j) (b i).val
      q d ≠ d))

def shorterGap {m : ℕ} (i j : Fin m) : ℕ :=
  let d := Nat.dist i.val j.val
  min d (m - d) - 1

def assemblyMaxGap (n : ℕ) (p q : Equiv.Perm (TriangleSide n))
    (b : Fin (2 * n) ≃ ↥(Function.fixedPoints ⇑q)) : ℕ :=
  (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))).sup fun ij =>
    if p (b ij.1).val = (b ij.2).val then shorterGap ij.1 ij.2 else 0

def glueAt {n : ℕ} (p : Equiv.Perm (TriangleSide n))
    (s : Finset (TriangleSide n)) (d : TriangleSide n) : TriangleSide n :=
  if d ∈ s ∨ p d ∈ s then p d else d

def dartOrbit {n : ℕ} (p : Equiv.Perm (TriangleSide n))
    (s : Finset (TriangleSide n)) (d : TriangleSide n) : List (TriangleSide n) :=
  List.iterate (fun e => triangleTurn n (glueAt p s e)) d (3 * (2 * n - 2))

def orbitGap {n : ℕ} (p : Equiv.Perm (TriangleSide n))
    (s : Finset (TriangleSide n)) (d e : TriangleSide n) : ℕ :=
  let segment := (dartOrbit p s d).takeWhile (fun x => decide (x ≠ e))
  segment.countP (fun x => decide (glueAt p s x = x)) - 1

def minimaxGap (n : ℕ) (p : Equiv.Perm (TriangleSide n)) : ℕ :=
  let darts : Finset (TriangleSide n) := Finset.univ
  let reps := darts.filter fun d =>
    3 * d.1.val + d.2.val < 3 * (p d).1.val + (p d).2.val
  let trees := (Finset.powersetCard (2 * n - 3) reps).filter fun s =>
    (darts.filter fun d => (dartOrbit p s d).toFinset.card ≠ darts.card).card = 0
  ((Finset.range n).filter fun N =>
    (trees.filter fun s =>
      (darts.filter fun d =>
        glueAt p s d = d ∧
          N < orbitGap p s d (p d) ∧ N < orbitGap p s (p d) d).card = 0).card = 0).card

theorem main :
    ∀ n : ℕ, 2 ≤ n → Even n →
      ∀ (p q : Equiv.Perm (TriangleSide n))
        (b : Fin (2 * n) ≃ ↥(Function.fixedPoints ⇑q)),
        Function.Involutive p →
        (∀ d : TriangleSide n, p d ≠ d) →
        (∀ d e : TriangleSide n,
          Equiv.Perm.SameCycle (p.trans (triangleTurn n)) d e) →
        IsAssembly n p q b →
        (∀ i : Fin (2 * n), p (b i).val ≠ (b (finRotate (2 * n) i)).val) →
        IsLeast
          {N : ℕ | ∃ (r : Equiv.Perm (TriangleSide n))
              (c : Fin (2 * n) ≃ ↥(Function.fixedPoints ⇑r)),
              IsAssembly n p r c ∧ assemblyMaxGap n p r c = N}
          (minimaxGap n p) := by
  sorry

end OMA.S_mo_114783
