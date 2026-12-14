import Mathlib

/-!
# MathOverflow 272100: Large-$x$ asymptotic expansion of the geodesic-area auxiliary function $t(x)$

Source: https://mathoverflow.net/questions/272100

In the integral for the area between a geodesic segment on an oblate ellipsoid and the equator,
the auxiliary function is
$$t(x) = x + \sqrt{x^{-1} + 1}\,\operatorname{arsinh}(\sqrt{x}).$$
The MathOverflow answer notes that for the large-eccentricity ($e' \to \infty$) series evaluation
of the area integral, $t(x)$ has the leading asymptotic expansion
$$t(x) = x + \ln 2 + \frac{1}{2}\ln x + o(1) \qquad (x \to +\infty).$$
We prove this exact asymptotic limit.
-/

namespace OMA.S_mo_272100

/-- The auxiliary function $t(x) = x + \sqrt{x^{-1} + 1}\,\operatorname{arsinh}(\sqrt{x})$
from the geodesic area integral. -/
noncomputable def geodesicAux (x : ℝ) : ℝ :=
  x + Real.sqrt (x⁻¹ + 1) * Real.arsinh (Real.sqrt x)

theorem main :
    Filter.Tendsto
      (fun x : ℝ => geodesicAux x - (x + Real.log 2 + (1 / 2 : ℝ) * Real.log x))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_272100
