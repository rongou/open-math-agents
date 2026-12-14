import Mathlib

/-!
# Parity of the entry sum of (0,1)-matrices with no row sum equal to a column sum
Source: https://mathoverflow.net/questions/212568

Let `T n` be the set of `n x n` (0,1)-matrices (encoded as `Bool` matrices) in which no row sum
equals any column sum, and let `S A` be the sum of all entries of `A`.  The asker observed that for
even `n` most `A` in `T n` have `S A` even.

The claim below makes the parity picture exact in two ways.
* For odd `n`, exactly as many matrices of `T n` have even entry sum as odd entry sum (the
  complement `J - A` is a parity-reversing involution of `T n`), so the even-`n` phenomenon is
  specific to even `n`.
* For even `n >= 2`, at least `2^((n-1)^2)` matrices of `T n` have even entry sum: all matrices with
  every row sum even and every column sum odd lie in `T n`; these are a free `(n-1) x (n-1)` block
  plus forced border entries.
-/

namespace OMA.S_mo_212568

/-- Row sum of a 0-1 matrix. -/
def rowSum {n : ℕ} (A : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => A i j = true)).card

/-- Column sum of a 0-1 matrix. -/
def colSum {n : ℕ} (A : Fin n → Fin n → Bool) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun i => A i j = true)).card

/-- Sum of all entries. -/
def total {n : ℕ} (A : Fin n → Fin n → Bool) : ℕ := ∑ i, rowSum A i

/-- The matrices of order `n` with no row sum equal to a column sum. -/
def T (n : ℕ) : Finset (Fin n → Fin n → Bool) :=
  Finset.univ.filter (fun A => ∀ i j, rowSum A i ≠ colSum A j)

theorem main : ∀ n : ℕ,
    (Odd n → ((T n).filter (fun A => Even (total A))).card
              = ((T n).filter (fun A => Odd (total A))).card) ∧
    (Even n → 0 < n →
      2 ^ ((n - 1) ^ 2) ≤ ((T n).filter (fun A => Even (total A))).card) := by
  sorry

end OMA.S_mo_212568
