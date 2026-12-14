import Mathlib

/-! Source: https://mathoverflow.net/questions/206998 -/

namespace OMA.S_mo_206998

def minimizer (p : ℕ) [NeZero p] : ZMod p := 0

/-- A constant algorithm minimizes the maximum of the least nonnegative residues of the scaled coordinates. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) (c : ZMod p),
    Finset.univ.sup (fun i => (minimizer p * a i).val) ≤
      Finset.univ.sup (fun i => (c * a i).val) := by sorry

end OMA.S_mo_206998
