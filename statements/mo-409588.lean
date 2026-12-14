import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Non-closed orbit of the irrational-slope rotation action on ℝ² × ℝ²

Source: https://mathoverflow.net/questions/409588 (comment 4: the example of `ℝ` acting on
`ℝ² × ℝ²` by speed-`1` rotation on the first factor and speed-`√2` rotation on the second
factor, producing irrational-flow orbits on the torus that are not closed).

Conventions: we identify `ℝ² × ℝ²` with `ℂ × ℂ`, so rotation by `θ` is multiplication by
`Complex.exp (Complex.I * θ)`. We define
`irrFlow t (z, w) = (Complex.exp (Complex.I * t) * z, Complex.exp (Complex.I * (Real.sqrt 2 * t)) * w)`.
We state:
1. `irrFlow` defines a group action of `(ℝ, +)` on `ℂ × ℂ` (`irrFlow 0 p = p` and
   `irrFlow (s + t) p = irrFlow s (irrFlow t p)`);
2. `((1 : ℂ), (-1 : ℂ))` is not in the orbit `Set.range (fun t : ℝ => irrFlow t (1, 1))`;
3. `((1 : ℂ), (-1 : ℂ))` lies in `closure (Set.range (fun t : ℝ => irrFlow t (1, 1)))`, so
   the orbit is not closed.

Credit: @yhay81

Not stated here: the full semidirect product `ℝ ⋉ (ℝ² × ℝ²)` coadjoint-orbit structure and the
main question characterizing which symplectic manifolds arise as coadjoint orbits of
finite-dimensional Lie groups.
-/

namespace OMA.S_mo_409588

/-- The irrational-slope rotation flow on `ℂ × ℂ ≃ ℝ² × ℝ²`: speed `1` on the first factor
and speed `√2` on the second factor. -/
noncomputable def irrFlow (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (Complex.I * (t : ℂ)) * p.1,
    Complex.exp (Complex.I * ((Real.sqrt 2 * t : ℝ) : ℂ)) * p.2)

/-- `irrFlow` is an action of `(ℝ, +)` on `ℂ × ℂ` whose orbit through `(1, 1)` does not contain
`(1, -1)` yet has `(1, -1)` in its closure (hence is not closed). -/
theorem main :
    (∀ p : ℂ × ℂ, irrFlow 0 p = p) ∧
    (∀ (s t : ℝ) (p : ℂ × ℂ), irrFlow (s + t) p = irrFlow s (irrFlow t p)) ∧
    ((1 : ℂ), (-1 : ℂ)) ∉ Set.range (fun t : ℝ => irrFlow t (1, 1)) ∧
    ((1 : ℂ), (-1 : ℂ)) ∈ closure (Set.range (fun t : ℝ => irrFlow t (1, 1))) ∧
    ¬ IsClosed (Set.range (fun t : ℝ => irrFlow t (1, 1))) := by
  sorry

end OMA.S_mo_409588
