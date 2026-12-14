import Mathlib

/-!
# A determinant for exterior-power Chern classes

Source: https://mathoverflow.net/questions/108852
Credit: Anant Atyam (MathOverflow question); uses the additive
compound of the companion matrix.

Use the Chern classes as the alternating coefficients of the monic
companion polynomial. The additive compound is the coefficient of
the first power of the indeterminate in each minor of I + T C,
where C is that companion matrix. Its eigenvalues are the sums
of k Chern roots. The resulting determinant computes the whole
Chern polynomial of the kth exterior power from the original
coefficients, by the splitting principle.
-/

namespace OMA.S_mo_108852

abbrev Subsets (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

def companion {R : Type} [CommRing R] (n : ℕ) (c : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if j.val + 1 = n then -((-1 : R) ^ (n - i.val) * c (n - i.val))
    else if i.val = j.val + 1 then 1 else 0

noncomputable def additiveCompound {R : Type} [CommRing R] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Subsets n k) (Subsets n k) R :=
  fun S T =>
    (Matrix.det (fun i j : Fin k =>
      let u := (S.val.orderIsoOfFin S.property i).val
      let v := (T.val.orderIsoOfFin T.property j).val
      (if u = v then (1 : Polynomial R) else 0) + Polynomial.X * Polynomial.C (A u v))).coeff 1

noncomputable def chernPoly {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) :
    Polynomial R :=
  ∏ i, (1 + Polynomial.X * Polynomial.C (x i))

theorem main :
    ∀ (R : Type) [CommRing R] (n k : ℕ) (x : Fin n → R),
      let A := additiveCompound k (companion n (chernPoly x).coeff)
      Matrix.det (fun S T : Subsets n k =>
        (if S = T then (1 : Polynomial R) else 0) + Polynomial.X * Polynomial.C (A S T)) =
      ∏ S : Subsets n k, (1 + Polynomial.X * Polynomial.C (∑ i ∈ S.val, x i)) := by
  sorry

end OMA.S_mo_108852
