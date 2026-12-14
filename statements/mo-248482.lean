import Mathlib

/-!
# Tilings of the plane and meromorphic functions on the plane

Source: https://mathoverflow.net/questions/248482
Credit: @bufoproover

Dixon's elliptic functions repeat by translation from tile to tile in the
regular hexagon tiling. For which other periodic tilings can one nonconstant
doubly periodic meromorphic function on the plane repeat its restrictions
by translations or by translations followed by rotations? In the motivating
tiling by hexagons, squares, and triangles, the comparisons are between
hexagons, between squares, and between triangles, not across those shapes.
The withdrawn aperiodic question is not included.

Here a tiling is a set of subsets of the complex plane that cover the plane,
each with nonempty interior and with distinct tiles having disjoint
interiors. No compactness, polygonality, or local finiteness is imposed.
A tiling is periodic if two real-linearly independent translations
preserve the tile family. The two independent periods of the function
need not be specified by the tiling.

Two distinct tiles are compared when they are directly congruent: a
translation or a translation followed by a rotation carries one whole
tile onto the other. Reflections and changes of scale are not allowed.
A single function must work for all such pairs. After pullback along the
chosen motion, the restrictions must agree on the first tile. The function
is represented in Mathlib's meromorphic normal form, with the analytic
value at regular or removable points and the conventional value zero at
poles, so pointwise equality of these representatives does not depend on
arbitrary values assigned at poles.

The classification is that such a function exists exactly when there is
one orientation-preserving wallpaper group for which each direct-congruence
class of tiles is contained in a single orbit. This is a group of complex
affine isometries containing two real-linearly independent translations
and discrete in the topology given by the images of zero and one.
The same group is used for all classes, but it need not preserve the
tiling as a whole.
-/

namespace OMA.S_mo_248482

abbrev DirectMotion := AffineIsometryEquiv ℂ ℂ ℂ

def IsPlaneTiling (T : Set (Set ℂ)) : Prop :=
  Set.sUnion T = Set.univ ∧
    (∀ A ∈ T, (interior A).Nonempty) ∧
    (∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint (interior A) (interior B))

def HasTwoDirections (P : ℂ → Prop) : Prop :=
  ∃ p q : ℂ, LinearIndependent ℝ (![p, q] : Fin 2 → ℂ) ∧ P p ∧ P q

def TilePeriod (T : Set (Set ℂ)) (p : ℂ) : Prop :=
  (fun A : Set ℂ => (fun z : ℂ => z + p) '' A) '' T = T

def DirectlyCongruent (A B : Set ℂ) : Prop :=
  ∃ e : DirectMotion, (e : ℂ → ℂ) '' A = B

def MatchesTiles (T : Set (Set ℂ)) (f : ℂ → ℂ) : Prop :=
  ∀ A ∈ T, ∀ B ∈ T, A ≠ B → DirectlyCongruent A B →
    ∃ e : DirectMotion, (e : ℂ → ℂ) '' A = B ∧
      Set.EqOn f (fun z => f (e z)) A

def IsDirectWallpaperGroup (G : Subgroup DirectMotion) : Prop :=
  DiscreteTopology
      ↥((fun e : DirectMotion => (e 0, e 1)) '' (G : Set DirectMotion)) ∧
    HasTwoDirections (fun p => ∃ e ∈ G, ∀ z : ℂ, e z = z + p)

theorem main :
    ∀ T : Set (Set ℂ), IsPlaneTiling T → HasTwoDirections (TilePeriod T) →
      ((∃ f : ℂ → ℂ, MeromorphicNFOn f Set.univ ∧
          (∃ z w : ℂ, f z ≠ f w) ∧
          HasTwoDirections (Function.Periodic f) ∧ MatchesTiles T f) ↔
        (∃ G : Subgroup DirectMotion, IsDirectWallpaperGroup G ∧
          ∀ A ∈ T, ∀ B ∈ T, A ≠ B → DirectlyCongruent A B →
            ∃ e ∈ G, (e : ℂ → ℂ) '' A = B)) := by
  sorry

end OMA.S_mo_248482
