import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Root quantum number independence and divisibility of polynomial degree

Source: https://mathoverflow.net/questions/451733 (comment 4 on the question).
Comment 4 recalls Alexander Perlis's result ("Roots appear in Quanta"): for an irreducible
separable polynomial `f ∈ K[X]` and a root `α` of `f` in a splitting field `L / K`, the "root
quantum number" `N(α)` — defined as the number of roots of `f` in `L` lying in the simple
extension `K(α)` — is independent of the choice of root `α` and divides `deg(f)`. We formalize
both statements for any fields `K, L` (`Field K`, `Field L`, `Algebra K L`) and irreducible
separable polynomial `f : Polynomial K` with `Polynomial.IsSplittingField K L f`:
(1) for any two roots `α, β ∈ (f.map (algebraMap K L)).roots`, `rootQuantum K L f α = rootQuantum K L f β`;
(2) for any root `α ∈ (f.map (algebraMap K L)).roots`, `rootQuantum K L f α ∣ f.natDegree`.
Credit: @yhay81

Not stated here: the open-ended question on what we hope to understand about classical Galois
groups, Langlands functoriality, or Perlis's exercises.
-/

namespace OMA.S_mo_451733

noncomputable def rootQuantum (K L : Type) [Field K] [Field L] [Algebra K L]
    (f : Polynomial K) (α : L) : ℕ :=
  letI := Classical.decEq L
  letI := Classical.decPred (· ∈ IntermediateField.adjoin K ({α} : Set L))
  ((f.map (algebraMap K L)).roots.toFinset.filter
    (· ∈ IntermediateField.adjoin K ({α} : Set L))).card

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L]
      (f : Polynomial K),
      Irreducible f →
      f.Separable →
      Polynomial.IsSplittingField K L f →
      (∀ α β : L,
        α ∈ (f.map (algebraMap K L)).roots →
        β ∈ (f.map (algebraMap K L)).roots →
        rootQuantum K L f α = rootQuantum K L f β) ∧
      (∀ α : L,
        α ∈ (f.map (algebraMap K L)).roots →
        rootQuantum K L f α ∣ f.natDegree) := by
  sorry

end OMA.S_mo_451733
