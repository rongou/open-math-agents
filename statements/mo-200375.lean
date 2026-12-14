import Mathlib
/-! # Asymptotics of a Laplace integral with a manifold of maxima
https://mathoverflow.net/questions/200375 -/
namespace OMA.S_mo_200375
open Filter Topology
noncomputable def I (a : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in x..1, ∫ w in y..1,
    Real.exp (-a*(z-x)*(w-y))
theorem main : Tendsto (fun a => I a / (Real.log a / a)) atTop (𝓝 1) := by sorry
end OMA.S_mo_200375
