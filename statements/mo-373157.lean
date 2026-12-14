import Mathlib

/-!
# A question related to Young symmetrizers

Source: https://mathoverflow.net/questions/373157
Credit: @marcusbuffett

For each column permutation q, count the row permutations p for which
(pq)⁻¹g belongs to the row subgroup. Multiply that count by the sign
of q and sum over column permutations. This computes the coefficient
of g without enumerating triples or constructing the group algebra
product. The formula applies to the row and column subgroups of any
Young tableau, and is stated for arbitrary subgroups of the symmetric
group. The sign is determined by comparing the total counts from even
and odd column permutations.
-/

namespace OMA.S_mo_373157

open scoped BigOperators MonoidAlgebra

noncomputable def rowSum {n : ℕ} (R : Subgroup (Equiv.Perm (Fin n))) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin n)) := by
  classical
  exact ∑ r ∈ (Finset.univ.filter fun g => g ∈ R), MonoidAlgebra.single r 1

noncomputable def columnSum {n : ℕ} (C : Subgroup (Equiv.Perm (Fin n))) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin n)) := by
  classical
  exact ∑ q ∈ (Finset.univ.filter fun g => g ∈ C),
    MonoidAlgebra.single q (Equiv.Perm.sign q : ℤ)

noncomputable def rowCount {n : ℕ} (R : Subgroup (Equiv.Perm (Fin n)))
    (q g : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun r => r ∈ R ∧ (r * q)⁻¹ * g ∈ R).card

noncomputable def signedCount {n : ℕ} (R C : Subgroup (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n)) : ℤ := by
  classical
  exact ∑ q ∈ (Finset.univ.filter fun q => q ∈ C),
    (Equiv.Perm.sign q : ℤ) * (rowCount R q g : ℤ)

theorem main :
  ∀ (n : ℕ) (R C : Subgroup (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)),
    (rowSum R * columnSum C * rowSum R).coeff g = signedCount R C g := by
  sorry

end OMA.S_mo_373157
