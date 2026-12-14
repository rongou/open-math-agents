import Mathlib

namespace OMA.S_mo_322983

/-- The preimage of `A` under the positive-slope affine map `x ↦ a*x+b`. -/
def affinePreimage (A : Set ℕ+) (a : ℕ+) (b : ℤ) : Set ℕ+ :=
  {x | ((a : ℕ) : ℤ) * ((x : ℕ) : ℤ) + b ∈
    (fun y : ℕ+ => ((y : ℕ) : ℤ)) '' A}

/--
MathOverflow 322983, Jakub Konieczny, CC BY-SA 4.0.
https://mathoverflow.net/questions/322983

Konieczny's property has a finite-sums characterization. Every IP set has an
IP subset whose image under a positive-slope integer affine map lies in `A`.
Here `Hindman.FS` takes all nonempty finite sums of distinct sequence indices.
-/
theorem main :
    ∀ A : Set ℕ+,
    (∀ U : Ultrafilter ℕ+, @Add.add (Ultrafilter ℕ+) Ultrafilter.add U U = U →
      ∃ a : ℕ+, ∃ b : ℤ, affinePreimage A a b ∈ U) ↔
    (∀ s : Stream' ℕ+, ∃ t : Stream' ℕ+, ∃ a : ℕ+, ∃ b : ℤ,
      Hindman.FS t ⊆ Hindman.FS s ∩ affinePreimage A a b) := by
  sorry

end OMA.S_mo_322983
