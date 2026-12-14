import Mathlib

/-!
# Relative canonical sheaf and weighted blow up
Source: https://mathoverflow.net/questions/284028

Toric divisor formulation. In order, the rays are the coordinate rays, the
weighted blowup ray, and the ray resolving the index-two cone. The latter is
the half-sum of the generators of that cone (the ordinary vertex blowup of
the Veronese cone). Divisor coefficients use orders of vanishing, so local
Cartier equations are characters pairing to the given coefficients.
-/
namespace OMA.S_mo_284028

abbrev M := Fin 3 → ℤ

def ray : Fin 5 → M := ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,2], ![1,1,1]]
def ord (m : M) (i : Fin 5) : ℤ := ∑ j, m j * ray i j

-- Maximal cones after the two successive star subdivisions.
def charts : List (List (Fin 5)) := [[0,2,3],[1,2,3],[0,1,4],[0,3,4],[1,3,4]]
def Cartier (d : Fin 5 → ℤ) : Prop := ∀ c ∈ charts, ∃ m : M, ∀ i ∈ c, ord m i = d i

-- K_Z has coefficient -1 at each ray; K_X is minus the divisor of xyz.
def relativeK (i : Fin 5) : ℤ := ord ![1,1,1] i - 1

theorem main :
    (∃ m : M, ord m 0 = 0 ∧ ord m 1 = 0 ∧ ord m 3 = 2) ∧
    (∀ m : M, ord m 0 = 0 → ord m 1 = 0 → ord m 3 = 2 →
      (ord m 4 : ℚ) / 2 = 1 / 2) ∧
    relativeK = ![0,0,0,3,2] ∧ Cartier relativeK := by
  sorry

end OMA.S_mo_284028
