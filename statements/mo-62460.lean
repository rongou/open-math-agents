import Mathlib

open Matrix

/-!
# possible mumford-tate groups

Source: https://mathoverflow.net/questions/62460
Credit: @pankajarm

What is stated: The asker asks whether a representation can be such that every group
element fixes some nonzero vector, yet no single nonzero vector is fixed by all elements
(no copy of the trivial representation), floating the standard action of SO_3(R) on R^3 as
the shape of such an example. We state exactly this for SO(3) acting on R^3:
  (1) every A in SO(3) has a nonzero fixed vector (A *ᵥ v = v for some v ≠ 0); AND
  (2) there is no nonzero vector fixed by all of SO(3).
Together they show the phenomenon is possible, which answers the question affirmatively.

Reading choices: SO(3) is Matrix.specialOrthogonalGroup (Fin 3) ℝ (orthogonal, det = 1);
the representation is the defining action by matrix-vector multiplication on R^3 = (Fin 3 → ℝ);
fixed means A *ᵥ v = v; containing the trivial representation means having a common nonzero
fixed vector.

Asks left out: the general Mumford-Tate / abelian-variety framing; we settle the concrete
linear-algebra example the asker proposes, which is what the yes/no hinges on.

How it is settled: proved in the proof file. Part (1) is Euler's rotation theorem
(det (A - 1) = 0 via orthogonality and det A = 1). Part (2) uses the two rotations
diag(1,-1,-1) and diag(-1,-1,1), whose only common fixed vector is 0.
-/

namespace OMA.S_mo_62460

theorem main :
    (∀ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ A *ᵥ v = v) ∧
      ¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
          ∀ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, A *ᵥ v = v := by sorry

end OMA.S_mo_62460
