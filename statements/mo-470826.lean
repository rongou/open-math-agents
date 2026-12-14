import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Option

/-!
# Doubly Transitive Groups with an Abelian Normal Subgroup in a Point Stabilizer (mo-470826)

Elementary, CFSG-free structural theory for finite doubly transitive permutation groups `G`
acting faithfully on a finite set `X`, such that a point stabilizer `G_x` contains an
abelian normal subgroup `N_x` acting semiregularly on `X \ {x}`, with focus on the
regime where `|X|` is even, `|N_x|` is odd, and `|X| - 1` is an odd prime power.

## Main Results (`main`)
1. **Divisibility, parity, trivial intersection, and conjugate counting**:
   - `|N_x| ∣ (|X| - 1)`.
   - Whenever `|X|` is even, `|N_x|` is automatically odd.
   - Trivial Intersection (TI) property: for every `g ∈ G` with `g x ≠ x`,
     `N_x ∩ (g N_x g⁻¹) = {1}`.
   - Disjoint non-identity conjugates bound: `|X| * (|N_x| - 1) + 1 ≤ |G|`.
2. **Regular case (`|N_x| = |X| - 1`) — semidirect product & self-centralization**:
   - For every `y ≠ x`, `|G_x| = |N_x| * |G_{x, y}|` and `N_x ∩ G_{x, y} = {1}`.
   - `N_x` is self-centralizing in `G_x`: `C_{G_x}(N_x) = N_x`.
   - For every `g ∈ G_{x, y}`, `|Fix(g)| = 1 + |C_{N_x}(g)|`.
3. **Involution fixed-point parity and inversion theorem (`|X|` even, `|N_x|` odd)**:
   - Every involution `t ∈ G` has an even number of fixed points and `t ∉ N_x`.
   - If `N_x` acts regularly on `X \ {x}` and `t ∈ G_x` is an involution fixing at most
     2 points of `X`, then `|Fix(t)| = 2` and `t` inverts every element of `N_x`
     (`t * h * t⁻¹ = h⁻¹` for all `h ∈ N_x`).
4. **Infinite realization in the target regime (`PGL_2(K)` on `P^1(K)`)**:
   - For every finite field `K` of odd cardinality `q` (covering every odd prime power
     `|X| - 1 = q`), there exist a doubly transitive permutation group `G` on `Option K`
     (`|X| = q + 1` even) and an abelian normal subgroup `N` of `G_∞` of odd order `q`
     acting regularly on `K`, together with an involution `t ∈ G_∞` fixing exactly 2 points.
-/

namespace OMA.S_mo_470826

/-- A finite permutation group acting faithfully on a finite set `X`. -/
structure FinPermGroup (X : Type*) [Fintype X] [DecidableEq X] where
  carrier : Finset (Equiv.Perm X)
  one_mem : (1 : Equiv.Perm X) ∈ carrier
  mul_mem : ∀ g h, g ∈ carrier → h ∈ carrier → g * h ∈ carrier
  inv_mem : ∀ g, g ∈ carrier → g⁻¹ ∈ carrier

/-- Double transitivity of a permutation group on `X`. -/
def IsDoublyTransitive {X : Type*} [Fintype X] [DecidableEq X]
    (G : FinPermGroup X) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : X, x₁ ≠ x₂ → y₁ ≠ y₂ →
    ∃ g ∈ G.carrier, g x₁ = y₁ ∧ g x₂ = y₂

/-- The stabilizer `G_x` of a point `x : X`. -/
def pointStab {X : Type*} [Fintype X] [DecidableEq X]
    (G : FinPermGroup X) (x : X) : Finset (Equiv.Perm X) :=
  G.carrier.filter (fun g => g x = x)

/-- The two-point stabilizer `G_{x, y}` of `x, y : X`. -/
def twoPointStab {X : Type*} [Fintype X] [DecidableEq X]
    (G : FinPermGroup X) (x y : X) : Finset (Equiv.Perm X) :=
  G.carrier.filter (fun g => g x = x ∧ g y = y)

/-- `N` is an abelian normal subgroup of the point stabilizer `G_x`. -/
def IsAbelianNormalInStab {X : Type*} [Fintype X] [DecidableEq X]
    (G : FinPermGroup X) (x : X) (N : Finset (Equiv.Perm X)) : Prop :=
  (1 : Equiv.Perm X) ∈ N ∧
  N ⊆ pointStab G x ∧
  (∀ a ∈ N, ∀ b ∈ N, a * b ∈ N) ∧
  (∀ a ∈ N, a⁻¹ ∈ N) ∧
  (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
  (∀ g ∈ pointStab G x, ∀ h ∈ N, g * h * g⁻¹ ∈ N)

/-- `N` acts semiregularly on `X \ {x}` (no non-identity element fixes any `y ≠ x`). -/
def ActsSemiregularlyOff {X : Type*} [Fintype X] [DecidableEq X]
    (N : Finset (Equiv.Perm X)) (x : X) : Prop :=
  ∀ h ∈ N, ∀ y : X, y ≠ x → h y = y → h = 1

/-- `N` acts regularly (sharply transitively) on `X \ {x}`. -/
def ActsRegularlyOff {X : Type*} [Fintype X] [DecidableEq X]
    (N : Finset (Equiv.Perm X)) (x : X) : Prop :=
  ActsSemiregularlyOff N x ∧
  ∀ y z : X, y ≠ x → z ≠ x → ∃ h ∈ N, h y = z

/-- Conjugate subset `g N g⁻¹`. -/
def conjSubgroup {X : Type*} [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (N : Finset (Equiv.Perm X)) : Finset (Equiv.Perm X) :=
  N.image (fun h => g * h * g⁻¹)

/-- The set of fixed points of a permutation `g : Equiv.Perm X`. -/
def fixSet {X : Type*} [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) : Finset X :=
  Finset.univ.filter (fun z => g z = z)

theorem main :
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (G : FinPermGroup X) (x : X)
        (N : Finset (Equiv.Perm X)),
      3 ≤ Fintype.card X →
      IsDoublyTransitive G →
      IsAbelianNormalInStab G x N →
      ActsSemiregularlyOff N x →
      (N.card ∣ Fintype.card X - 1 ∧
        (Fintype.card X % 2 = 0 → N.card % 2 = 1) ∧
        (∀ g ∈ G.carrier, g x ≠ x → N ∩ conjSubgroup g N = {1}) ∧
        Fintype.card X * (N.card - 1) + 1 ≤ G.carrier.card) ∧
      (ActsRegularlyOff N x →
        (∀ y : X, y ≠ x →
          (pointStab G x).card = N.card * (twoPointStab G x y).card ∧
          N ∩ twoPointStab G x y = {1} ∧
          ∀ g ∈ twoPointStab G x y,
            (fixSet g).card = 1 + (N.filter (fun h => g * h * g⁻¹ = h)).card) ∧
        (∀ g ∈ pointStab G x, (∀ h ∈ N, g * h = h * g) → g ∈ N)) ∧
      (Fintype.card X % 2 = 0 →
        (∀ t ∈ G.carrier, t ≠ 1 → t * t = 1 → (fixSet t).card % 2 = 0 ∧ t ∉ N) ∧
        (ActsRegularlyOff N x →
          ∀ t ∈ pointStab G x, t ≠ 1 → t * t = 1 → (fixSet t).card ≤ 2 →
            (fixSet t).card = 2 ∧ ∀ h ∈ N, t * h * t⁻¹ = h⁻¹))) ∧
    (∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 2 = 1 →
      ∃ (G : FinPermGroup (Option K)) (N : Finset (Equiv.Perm (Option K))),
        Fintype.card (Option K) = Fintype.card K + 1 ∧
        N.card = Fintype.card K ∧
        IsDoublyTransitive G ∧
        IsAbelianNormalInStab G none N ∧
        ActsRegularlyOff N none ∧
        ∃ t ∈ pointStab G none, t ≠ 1 ∧ t * t = 1 ∧ (fixSet t).card = 2) := by
  sorry

end OMA.S_mo_470826
