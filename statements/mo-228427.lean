import Mathlib

/-!
# del Pezzo surfaces and exceptional algebras

Source: https://mathoverflow.net/questions/228427
Credit: @pankajarm

What is stated: for the degree 1 del Pezzo surface (P^2 blown up at 8 general points), whose
Picard lattice is Z^(1,8) with basis H, E_1, ..., E_8 and form diag(1,-1,...,-1), the classes D
with D.D = -1 and D.K = -1 (the exceptional, i.e. (-1)-curve, classes; K = -3H + sum E_i) number
exactly 240, and D maps to D + K gives a bijection from them onto the vectors v with v.v = -2 and
v.K = 0, i.e. the roots of the E_8 lattice K^perp. So 240 is the number of roots of E_8, which is
why it equals dim E_8 - rank E_8 = 248 - 8: the (-1)-curves are not a representation but the
root system (the nonzero weights of the adjoint representation).
Reading choices: a class D = a H - sum b_i E_i is encoded as the pair (a, b) with b : Fin 8 -> Z;
ip is the intersection form and K the canonical class. The numerical characterization of
(-1)-curves by D.D = D.K = -1 on a del Pezzo surface is classical (Manin) and is the
convention used here.
Asks left out: the n = 7 case (where 56 is the dimension of the minuscule 56-dimensional
representation of E_7, so no factor 2 is needed) and the fundamental versus adjoint remark.
How it is settled: proved, by bounding the coordinates via Cauchy-Schwarz and counting with a
verified recursion, in the proof file.
-/

namespace OMA.S_mo_228427

/-- The intersection form on Z^(1,8): (a, b).(a', b') = a a' - sum b_i b'_i. -/
def ip (x y : ℤ × (Fin 8 → ℤ)) : ℤ := x.1 * y.1 - ∑ i, x.2 i * y.2 i

/-- The canonical class K = -3H + sum E_i, i.e. (-3, -1, ..., -1). -/
def K : ℤ × (Fin 8 → ℤ) := (-3, fun _ => -1)

/-- Exceptional classes: D.D = -1 and D.K = -1. -/
def Exc : Set (ℤ × (Fin 8 → ℤ)) := {D | ip D D = -1 ∧ ip D K = -1}

/-- Roots of the E_8 lattice K^perp: v.v = -2 and v.K = 0. -/
def Roots : Set (ℤ × (Fin 8 → ℤ)) := {v | ip v v = -2 ∧ ip v K = 0}

theorem main : Exc.ncard = 240 ∧ Set.BijOn (fun D => D + K) Exc Roots := by sorry

end OMA.S_mo_228427
