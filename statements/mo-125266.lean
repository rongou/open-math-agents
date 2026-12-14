import Mathlib

/-! # Sign convention in generalised Gauss-Bonnet
https://mathoverflow.net/questions/125266 -/

namespace OMA.S_mo_125266

noncomputable section

abbrev V := Fin 2 → ℝ

/-- `R(u,v)w` with the convention in which the sectional curvature is
`⟨R(e₀,e₁)e₁,e₀⟩`. Coordinates are in a positively oriented orthonormal frame. -/
structure Curvature where
  R : V → V → V → V
  linear₁ : ∀ (a b : ℝ) u u' v w, R (a • u + b • u') v w = a • R u v w + b • R u' v w
  linear₂ : ∀ (a b : ℝ) u v v' w, R u (a • v + b • v') w = a • R u v w + b • R u v' w
  alternate : ∀ u w, R u u w = 0
  skew : ∀ u v w z, dotProduct (R u v w) z = -dotProduct (R u v z) w

def e (i : Fin 2) : V := fun j => if j = i then 1 else 0

def area (u v : V) : ℝ := u 0 * v 1 - u 1 * v 0

def gaussian (C : Curvature) : ℝ := C.R (e 0) (e 1) (e 1) 0

def outputMatrix (C : Curvature) (u v : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => C.R u v (e j) i

def pairingMatrix (C : Curvature) (u v : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => dotProduct (C.R u v (e i)) (e j)

def pf (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (A 0 1 - A 1 0) / 2

/-- In two dimensions, the input-first pairing matrix is the negative of the
usual output-first curvature matrix, explaining the apparent sign reversal. -/
theorem main : ∀ (C : Curvature) (u v : V),
    pairingMatrix C u v = (outputMatrix C u v).transpose ∧
    pairingMatrix C u v = -outputMatrix C u v ∧
    pf ((-(2 * Real.pi)⁻¹) • pairingMatrix C u v) =
      gaussian C / (2 * Real.pi) * area u v ∧
    pf ((-(2 * Real.pi)⁻¹) • outputMatrix C u v) =
      -(gaussian C / (2 * Real.pi) * area u v) := by sorry

end
end OMA.S_mo_125266
