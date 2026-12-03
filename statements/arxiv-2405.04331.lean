import Mathlib

/-!
# Three-rotation average for a traceless two-by-two matrix

Thomas Hales and Koundinya Vajjha, *Packings of Smoothed Polygons*, Lemma 3.2.2.
https://arxiv.org/abs/2405.04331

Let J generate counterclockwise rotations and R be rotation by π/3.
For traceless Y, the sum of the conjugates of JY by the identity, R², and R⁴
is a scalar matrix with coefficient three halves of the trace of JY.
-/

namespace OMA.S_arxiv_2405_04331

abbrev PlaneMatrix := Matrix (Fin 2) (Fin 2) ℝ

def J : PlaneMatrix := !![0, -1; 1, 0]

noncomputable def rotTwo : PlaneMatrix :=
  !![-1 / 2, -Real.sqrt 3 / 2; Real.sqrt 3 / 2, -1 / 2]

noncomputable def rotFour : PlaneMatrix :=
  !![-1 / 2, Real.sqrt 3 / 2; -Real.sqrt 3 / 2, -1 / 2]

theorem main : ∀ Y : PlaneMatrix, Y.trace = 0 →
    J * Y + rotTwo.transpose * J * Y * rotTwo + rotFour.transpose * J * Y * rotFour =
      (3 * (J * Y).trace / 2) • (1 : PlaneMatrix) := by
  sorry

end OMA.S_arxiv_2405_04331
