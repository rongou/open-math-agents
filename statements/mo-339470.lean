import Mathlib
/-! # Lusztig's q-analog of weight multiplicity with product formula
https://mathoverflow.net/questions/339470 -/
namespace OMA.S_mo_339470
open Polynomial
/-- Type A2 q-Kostant partition polynomial in simple-root coordinates: k is the multiplicity of the highest root. -/
noncomputable def part (x y : ℤ) : Polynomial ℤ :=
  if 0 ≤ x ∧ 0 ≤ y then ∑ k ∈ Finset.range (min x.toNat y.toNat + 1), X ^ (x.toNat + y.toNat - k) else 0
/-- Weyl alternating sum for highest weight (L,L) and target (L-a,L-b), in the simple root basis. The shifted highest weight is (t,t). -/
noncomputable def mult (L a b : ℕ) : Polynomial ℤ :=
  let t : ℤ := (L : ℤ) + 1
  let u := t - a
  let v := t - b
  part (t-u) (t-v) - part (-u) (t-v) - part (t-u) (-v) + part (-t-u) (-v) + part (-u) (-t-v) - part (-t-u) (-t-v)
/-- The q-integer [n]. -/
noncomputable def qint (n : ℕ) : Polynomial ℤ := ∑ i ∈ Finset.range n, X ^ i
 theorem main : ∀ L a b : ℕ, 0 < b → b ≤ a → 2*a ≤ L →
    mult L a b = X ^ a * qint (b+1) ∧ (mult L a b).eval 1 = (b:ℤ)+1 := by sorry
end OMA.S_mo_339470
