import Mathlib

namespace OMA.S_mo_432324

/-- Johnson-type double-counting upper bound on the intersection of a Reed-Solomon code
of degree `< d` over a field `F` with a combinatorial subcube `S_0 × ⋯ × S_{n-1}`
where each `S_i` has size at most `s`. Whenever `s * (d - 1) < n`, the number of
codewords in the subcube satisfies `|A| * (n - s * (d - 1)) ≤ s * (n - (d - 1))`. -/
theorem main :
    ∀ (F : Type) [Field F] [DecidableEq F] (n d s : ℕ)
      (α : Fin n → F) (_ : Function.Injective α)
      (S : Fin n → Finset F) (_ : ∀ i : Fin n, (S i).card ≤ s)
      (A : Finset (Polynomial F))
      (_ : ∀ f ∈ A, f.degree < (d : WithBot ℕ))
      (_ : ∀ f ∈ A, ∀ i : Fin n, f.eval (α i) ∈ S i),
      s * (d - 1) < n →
      A.card * (n - s * (d - 1)) ≤ s * (n - (d - 1)) := by
  sorry

end OMA.S_mo_432324
