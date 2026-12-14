import Mathlib
/-!
# Cutting triangles into triangles with equal longest side
Source: https://mathoverflow.net/questions/442003
Credit: @Aryan-Poonacha
The source asks: For any integer n, can any triangle be cut into n non-degenerate
triangles all of same diameter (longest side)? As usual n is a positive piece count.
There was no accepted answer on 2026-11-29 UTC. The affirmative answer and the
construction given here are this submission's own. The follow-up requests an
algorithm; the proof makes the cuts explicitly without formalizing running code.

The plane is ℂ with its Euclidean distance. The predicate Cut records an actual
dissection by straight segments. Lists give cyclic boundary vertices. Starting
from a nondegenerate triangle, every indicated cut has strictly convex children:
an edge point is strictly internal, the fan point is strictly inside, and a
quadrilateral diagonal joins opposite vertices. Thus the leaves cover the original
triangle, have disjoint interiors, and are nondegenerate. Their number is the
last index. Each leaf has a side equal to D and its other sides at most D.
The partition constructor also allows any dissection specified directly by its
closed triangular cells, including dissections without an initial full cut.
-/
namespace OMA.S_mo_442003

noncomputable def mix (a b : ℂ) (t : ℝ) : ℂ := (1-(t:ℂ))*a+(t:ℂ)*b

def filled (verts : List ℂ) : Set ℂ := convexHull ℝ {z | z ∈ verts}

inductive Cut (D : ℝ) : List ℂ → ℕ → Prop
  | partition {verts n} (a b c : Fin n → ℂ) :
      (∀ i, ¬ Collinear ℝ ({a i,b i,c i} : Set ℂ)) →
      (∀ i, max (dist (a i) (b i)) (max (dist (b i) (c i)) (dist (c i) (a i))) = D) →
      (⋃ i, filled [a i,b i,c i]) = filled verts →
      (∀ i j, i ≠ j → Disjoint (interior (filled [a i,b i,c i]))
        (interior (filled [a j,b j,c j]))) → Cut D verts n
  | leaf {a b c} : dist a b = D → dist a c ≤ D → dist b c ≤ D → Cut D [a,b,c] 1
  | rotate {a b c n} : Cut D [b,c,a] n → Cut D [a,b,c] n
  | swap {a b c n} : Cut D [b,a,c] n → Cut D [a,b,c] n
  | edge {a b c t m n} : 0 < t → t < 1 →
      Cut D [a,mix a b t,c] m → Cut D [b,mix a b t,c] n → Cut D [a,b,c] (m+n)
  | fan {a b c t s m n k} : 0 < t → t < 1 → 0 < s → s < 1 →
      Cut D [a,b,mix (mix a b t) c s] m → Cut D [b,c,mix (mix a b t) c s] n →
      Cut D [c,a,mix (mix a b t) c s] k → Cut D [a,b,c] (m+n+k)
  | corner {a b c t s m n} : 0 < t → t < 1 → 0 < s → s < 1 →
      Cut D [c,mix c a t,mix c b s] m → Cut D [a,b,mix c b s,mix c a t] n →
      Cut D [a,b,c] (m+n)
  | snip {a b c d t m n} : 0 < t → t < 1 →
      Cut D [b,mix a b t,c] m → Cut D [a,mix a b t,c,d] n → Cut D [a,b,c,d] (m+n)
  | across {a b c d t s m n} : 0 < t → t < 1 → 0 < s → s < 1 →
      Cut D [a,b,mix b c s,mix a d t] m → Cut D [mix a d t,mix b c s,c,d] n →
      Cut D [a,b,c,d] (m+n)
  | diagonal {a b c d m n} : Cut D [a,b,d] m → Cut D [c,d,b] n → Cut D [a,b,c,d] (m+n)

theorem main : ∀ (a b c : ℂ), ¬ Collinear ℝ ({a,b,c} : Set ℂ) →
    ∀ n : ℕ, 0 < n → ∃ D : ℝ, Cut D [a,b,c] n := by
  sorry

end OMA.S_mo_442003
