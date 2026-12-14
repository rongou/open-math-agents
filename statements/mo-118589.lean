import Mathlib

/-!
# The rectangular-character Whittaker series

Source: https://mathoverflow.net/questions/118589

The source reduces the normalized Whittaker integral to a character series by the
Casselman–Shalika–Shintani formula. Here its series parameter is (t=q^{-(s+n-1)}).
On a diagonal matrix with Satake parameters `α`, the eigenvalues on the
`(n-1)`st exterior power are `wedgeEigenvalues n α`. The representation of
highest weight `(d,…,d,0)` is the degree-`d` symmetric power of that exterior
power: equivalently, it is the degree-`d` symmetric power of the dual standard
representation twisted by the degree-`d` determinant character.
Its trace is the sum of weights on the degree-`d` monomial basis.
The conjugate character gives the other factor of the summand.

The recursion for the answer involves only two suffixes of the eigenvalue
vectors and a factor `1 - t * x i * y j` at each pair of suffixes. The convergence
hypothesis holds for sufficiently large real part of `s`. Coincident parameters
are allowed, including repeated poles of the resulting rational function.
-/

namespace OMA.S_mo_118589

/-- Eigenvalues of the exterior power of degree one less than the dimension. -/
noncomputable def wedgeEigenvalues (n : ℕ) (α : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, α j

/-- Trace on the monomial basis of a homogeneous symmetric power. -/
noncomputable def symTrace (n : ℕ) (x : Fin n → ℂ) (d : ℕ) : ℂ :=
  ((List.Nat.antidiagonalTuple n d).map (fun e => ∏ i, x i ^ e i)).sum

/-- The rectangular highest-weight character on the Satake diagonal. -/
noncomputable def rectangularTrace (n : ℕ) (α : Fin n → ℂ) (d : ℕ) : ℂ :=
  symTrace n (wedgeEigenvalues n α) d

/-- A finite rational evaluation using the two suffixes of each weight vector. -/
noncomputable def evaluation : (n m : ℕ) → (Fin n → ℂ) → (Fin m → ℂ) → ℂ → ℂ
  | 0, _, _, _, _ => 1
  | _ + 1, 0, _, _, _ => 1
  | n + 1, m + 1, x, y, t =>
    (evaluation n (m + 1) (fun i => x i.succ) y t +
      evaluation (n + 1) m x (fun j => y j.succ) t -
      evaluation n m (fun i => x i.succ) (fun j => y j.succ) t) /
      (1 - t * x 0 * y 0)
termination_by n m _ _ _ => n + m

theorem main :
    ∀ (n : ℕ) (_ : 3 ≤ n) (α : Fin n → ℂ) (t : ℂ),
      (∀ i j, ‖t * wedgeEigenvalues n α i * star (wedgeEigenvalues n α j)‖ < 1) →
      HasSum (fun d => rectangularTrace n α d * star (rectangularTrace n α d) * t ^ d)
        (evaluation n n (wedgeEigenvalues n α) (fun j => star (wedgeEigenvalues n α j)) t) := by
  sorry

end OMA.S_mo_118589
