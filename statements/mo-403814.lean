import Mathlib
/-! Interior derivative of the meromorphic twistor three-form in spinor coordinates.
https://mathoverflow.net/questions/403814 -/
namespace OMA.S_mo_403814
abbrev Spin := ℂ × ℂ
noncomputable def br (s t : Spin) := s.1*t.2-s.2*t.1
noncomputable def hat (s : Spin) : Spin := (-star s.2, star s.1)
/-- Two rows of the spacetime variation, and the homogeneous fibre variation. -/
structure Tang where
  row0 : Spin
  row1 : Spin
  fibre : Spin
noncomputable def coord (k m : Spin) (u : Tang) := k.2 * br u.row0 m - k.1 * br u.row1 m
noncomputable def barChi (k m : Spin) : Tang := ⟨(k.1*m.1,k.1*m.2),(k.2*m.1,k.2*m.2),0⟩
/-- Half the epsilon-antisymmetrized spacetime two-form contracted twice with pi. -/
noncomputable def area (p : Spin) (u v : Tang) := br u.row0 p * br v.row1 p - br v.row0 p * br u.row1 p
noncomputable def omega (p : Spin) (phi : ℂ) (a b c : Tang) := phi * (br a.fibre p * area p b c - br b.fibre p * area p a c + br c.fibre p * area p a b)
/-- Pointwise away from poles, phi is the local value of the meromorphic factor. -/
theorem main : ∀ (k m p : Spin), br k (hat k) = 1 → br m (hat m) = 1 → p ≠ 0 → ∀ (phi : ℂ) (u v : Tang),
  omega p phi (barChi k m) u v = (br u.fibre p * (coord k (hat m) v * br m p - coord k m v * br (hat m) p) - br v.fibre p * (coord k (hat m) u * br m p - coord k m u * br (hat m) p)) * br m p * phi := by sorry
end OMA.S_mo_403814
