import Mathlib

/-! Exact density of a point matched to a specified site in a uniform optimal
assignment. Source: Gilles Mordant, MathOverflow 322039 (CC BY-SA 4.0).
The sites can be any distinct points; this includes the square grid of the
question. Coordinates are ordinary Lebesgue coordinates in the unit cube.
The permutations in the conditioning event minimize squared Euclidean cost.
-/

namespace OMA.S_mo_322039
open MeasureTheory Set
open scoped ENNReal
noncomputable section
abbrev Pt (d : ℕ) := Fin d → ℝ
abbrev Space (n d : ℕ) := Fin n → Pt d
def box (n d : ℕ) : Set (Space n d) := Set.pi Set.univ fun _ => Icc (0 : Pt d) 1
def cost {n d} (g : Space n d) (p : Equiv.Perm (Fin n)) (z : Space n d) : ℝ :=
  ∑ i, ∑ j, (z i j-g (p i) j)^2
def assigned {n d} (g : Space n d) (i : Fin n) : Set (Space n d) :=
  {z | z ∈ box n d ∧ ∃ p : Equiv.Perm (Fin n), p i=i ∧ ∀ q, cost g p z ≤ cost g q z}
def polytope {n d} (g : Space n d) : Set (Space n d) :=
  box n d ∩ {z | ∀ q : Equiv.Perm (Fin n),
    (∑ i, ∑ j, z i j * g (q i) j) ≤ ∑ i, ∑ j, z i j*g i j}
def density {n d} (g : Space (n+1) d) (i : Fin (n+1)) (x : Pt d) : ℝ≥0∞ :=
  (n+1).factorial * volume {y : Space n d |
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Pt d) i).symm (x,y) ∈ polytope g}

theorem main : ∀ (n d : ℕ) (g : Space (n+1) d) (hg : Function.Injective g)
    (i : Fin (n+1)),
    Convex ℝ (polytope g) ∧ 0 < volume (assigned g i) ∧ Measurable (density g i) ∧
    (∫⁻ x, density g i x) = 1 ∧
    ∀ B : Set (Pt d), MeasurableSet B →
      volume (assigned g i ∩ {z | z i ∈ B}) =
        volume (assigned g i) * ∫⁻ x in B, density g i x := by
  sorry

end
end OMA.S_mo_322039

