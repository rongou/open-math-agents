import OMAStatements.S_mo_503825
import Mathlib

open OMA.S_mo_503825

theorem OMA.solution : type_of% @OMA.S_mo_503825.main := by
  intro u v hu hv hdu hdv x
  have hw1 : deriv (u * v) = fun y => deriv u y * v y + u y * deriv v y := by
    funext y
    exact deriv_mul (hu y) (hv y)
  have hw2 : deriv (deriv (u * v)) =
      fun y => (-2) * (u y * v y) + 2 * (deriv u y * deriv v y) := by
    funext y
    rw [hw1]
    have h1 : HasDerivAt (fun z => deriv u z * v z)
        ((-u y) * v y + deriv u y * deriv v y) y :=
      (hdu y).mul (hv y).hasDerivAt
    have h2 : HasDerivAt (fun z => u z * deriv v z)
        (deriv u y * deriv v y + u y * (-v y)) y :=
      (hu y).hasDerivAt.mul (hdv y)
    have hsum : HasDerivAt (fun z => deriv u z * v z + u z * deriv v z)
        (((-u y) * v y + deriv u y * deriv v y) +
          (deriv u y * deriv v y + u y * (-v y))) y :=
      h1.add h2
    rw [hsum.deriv]
    ring
  have hw3 : deriv (deriv (deriv (u * v))) =
      fun y => (-4) * (deriv u y * v y + u y * deriv v y) := by
    funext y
    rw [hw2]
    have hA : HasDerivAt (fun z => u z * v z)
        (deriv u y * v y + u y * deriv v y) y :=
      (hu y).hasDerivAt.mul (hv y).hasDerivAt
    have hneg2A : HasDerivAt (fun z => (-2) * (u z * v z))
        ((-2) * (deriv u y * v y + u y * deriv v y)) y :=
      hA.const_mul (-2)
    have hB : HasDerivAt (fun z => deriv u z * deriv v z)
        ((-u y) * deriv v y + deriv u y * (-v y)) y :=
      (hdu y).mul (hdv y)
    have h2B : HasDerivAt (fun z => 2 * (deriv u z * deriv v z))
        (2 * ((-u y) * deriv v y + deriv u y * (-v y))) y :=
      hB.const_mul 2
    have hsum : HasDerivAt
        (fun z => (-2) * (u z * v z) + 2 * (deriv u z * deriv v z))
        ((-2) * (deriv u y * v y + u y * deriv v y) +
          2 * ((-u y) * deriv v y + deriv u y * (-v y))) y :=
      hneg2A.add h2B
    rw [hsum.deriv]
    ring
  have hw1x : deriv (u * v) x = deriv u x * v x + u x * deriv v x :=
    congrFun hw1 x
  have hw3x : deriv (deriv (deriv (u * v))) x =
      (-4) * (deriv u x * v x + u x * deriv v x) :=
    congrFun hw3 x
  rw [hw3x, hw1x]
  ring
