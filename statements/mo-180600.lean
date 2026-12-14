import Mathlib.Init

/-!
# Unavoidable subgraphs of planar trivalent maps (`mo-180600`)

We formalize the foundational unavoidable-configuration theorems for finite planar trivalent
(3-regular) maps — equivalently, dual simple planar triangulations — using Euler's formula and
discharging:

1. **Euler's Face-Size Theorem**: Every planar trivalent map `M` satisfies
   `∑_f (6 - sides f) = 12`, hence contains a face with `sides f ≤ 5`.
2. **12-Pentagon Lower Bound**: If `M` has no small faces (`∀ f, 5 ≤ sides f`), then `M`
   contains at least `12` pentagons.
3. **Wernicke's Discharging Theorem (1904)**:
   - *Independent-set cycle bound*: In any planar trivalent map with no two adjacent pentagons,
     every face `f` with `2 ≤ sides f` has at most `⌊sides f / 2⌋` adjacent pentagons
     (`2 * pentNeighbors M f ≤ sides f`).
   - *Unavoidable `{5-5, 5-6}` edge*: Every planar trivalent map with no small faces contains two
     adjacent faces `u, v` with `sides u = 5` and `sides v ≤ 6` (a pentagon adjacent to either
     another pentagon or a hexagon).
4. **Explicit Sharpness Witnesses**:
   - The cube (`F = 6`, all faces 4-gons) shows `{5}` alone is not unavoidable when small faces
     are allowed.
   - The dodecahedron (`F = 12`, all faces 5-gons) achieves the exact `12`-pentagon lower bound
     and has no `5-6` edge, showing `{5-6}` alone is not unavoidable.
-/

namespace OMA.S_mo_180600

/-- Sum of `f 0 + f 1 + ⋯ + f (n - 1)` in `ℤ`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Count of indices `i : Fin n` with `p i = true`. -/
def finCount : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => finCount n (fun i => p i.castSucc) + if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0

/-- A finite simple planar trivalent map (dual to a simple planar triangulation) on `F` faces,
with cyclic face-neighbor lists `nbr f` around each face `f` and Euler's relation
`∑_f (6 - sides f) = 12`. -/
structure PlanarCubicMap where
  F : Nat
  sides : Fin F → Nat
  adj : Fin F → Fin F → Bool
  nbr : (f : Fin F) → Fin (sides f) → Fin F
  sides_pos : ∀ f, 1 ≤ sides f
  adj_symm : ∀ u v, adj u v = adj v u
  adj_irrefl : ∀ u, adj u u = false
  nbr_inj : ∀ f (a b : Fin (sides f)), nbr f a = nbr f b → a = b
  adj_iff : ∀ u v, adj u v = true ↔ ∃ k : Fin (sides u), nbr u k = v
  trivalent_cycle : ∀ f (k : Fin (sides f)),
    adj (nbr f k) (nbr f ⟨(k.val + 1) % sides f, Nat.mod_lt _ (sides_pos f)⟩) = true
  euler : finSum F (fun f => (6 : Int) - (sides f : Int)) = 12

/-- Boolean predicate indicating whether face `f` is a pentagon (`sides f = 5`). -/
def isPentagon (M : PlanarCubicMap) (f : Fin M.F) : Bool :=
  M.sides f == 5

/-- Condition that `M` has no small faces (every face has at least `5` sides). -/
def noSmallFaces (M : PlanarCubicMap) : Prop :=
  ∀ f : Fin M.F, 5 ≤ M.sides f

/-- Number of pentagons adjacent to face `f` in `M`. -/
def pentNeighbors (M : PlanarCubicMap) (f : Fin M.F) : Nat :=
  finCount (M.sides f) (fun k => isPentagon M (M.nbr f k))

/-- Main theorem establishing Euler's face-size bound, the 12-pentagon lower bound,
Wernicke's discharging theorem (`{5-5, 5-6}` unavoidable), and concrete cube/dodecahedron
sharpness witnesses. -/
theorem main :
    (∀ M : PlanarCubicMap, ∃ f : Fin M.F, M.sides f ≤ 5) ∧
    (∀ M : PlanarCubicMap, noSmallFaces M → 12 ≤ finCount M.F (isPentagon M)) ∧
    (∀ M : PlanarCubicMap,
      (∀ u v : Fin M.F, M.adj u v = true → M.sides u = 5 → M.sides v ≠ 5) →
      ∀ f : Fin M.F, 2 ≤ M.sides f → 2 * pentNeighbors M f ≤ M.sides f) ∧
    (∀ M : PlanarCubicMap, noSmallFaces M →
      ∃ u v : Fin M.F, M.adj u v = true ∧ M.sides u = 5 ∧ M.sides v ≤ 6) ∧
    (∃ M : PlanarCubicMap, M.F = 6 ∧ ∀ f : Fin M.F, M.sides f = 4) ∧
    (∃ M : PlanarCubicMap,
      M.F = 12 ∧ noSmallFaces M ∧ finCount M.F (isPentagon M) = 12 ∧
      ∀ u v : Fin M.F, M.adj u v = true → ¬ (M.sides u = 5 ∧ M.sides v = 6)) := by
  sorry

end OMA.S_mo_180600
