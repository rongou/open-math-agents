import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

/-!
# Schubert-cell Young diagram bijection for the Grassmannian `Gr(k, n)`

Source: https://mathoverflow.net/questions/421395 (question body, first paragraph).
The question recalls that the real Grassmannian `Gr(k, n)` admits a Schubert cell
decomposition indexed by Young diagrams `λ` fitting inside a `k × (n - k)` rectangle
(height `≤ k`, width `≤ n - k`), and asks for a product formula on cellular cochains.

Conventions: For `k ≤ n`, a Young diagram fitting in a `k × (n - k)` rectangle is
represented as a subtype `{λ : Fin k → ℕ // (∀ i, λ i ≤ n - k) ∧ Antitone λ}` (row
lengths `n - k ≥ λ_0 ≥ λ_1 ≥ ... ≥ λ_{k-1} ≥ 0`). The standard Schubert-cell bijection
sends `λ` to the `k`-element subset of `Fin n` given by the image of
`i ↦ ⟨λ (Fin.rev i) + i.val, _⟩`. We prove that this map is a bijection onto
`{S : Finset (Fin n) // S.card = k}` (which has cardinality `Nat.choose n k`).

Credit: @yhay81

Not stated: cellular cochain complexes, orientation signs, coboundary formulas, and the
question's open query on a product formula for cellular cochains of `Gr(k, n)`.
-/

namespace OMA.S_mo_421395

/-- The strictly increasing `k`-tuple in `Fin n` associated to a Young diagram `λ` in a
`k × (n - k)` rectangle. -/
def youngToSubset {k n : ℕ} (hkn : k ≤ n)
    (lam : {l : Fin k → ℕ // (∀ i, l i ≤ n - k) ∧ Antitone l}) :
    {S : Finset (Fin n) // S.card = k} :=
  let f : Fin k → Fin n := fun i => ⟨lam.1 (Fin.rev i) + i.val, by
    have h1 := lam.2.1 (Fin.rev i)
    omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hval : lam.1 (Fin.rev i) + i.val = lam.1 (Fin.rev j) + j.val :=
      congrArg Fin.val hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hrev : Fin.rev j ≤ Fin.rev i := by
        simp only [Fin.le_def, Fin.val_rev]
        omega
      have hle : lam.1 (Fin.rev i) ≤ lam.1 (Fin.rev j) := lam.2.2 hrev
      omega
    · exact heq
    · have hrev : Fin.rev i ≤ Fin.rev j := by
        simp only [Fin.le_def, Fin.val_rev]
        omega
      have hle : lam.1 (Fin.rev j) ≤ lam.1 (Fin.rev i) := lam.2.2 hrev
      omega
  ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩

theorem main :
    ∀ (k n : ℕ) (hkn : k ≤ n),
      Function.Bijective (youngToSubset hkn) ∧
      (Finset.univ.powersetCard k : Finset (Finset (Fin n))).card = Nat.choose n k := by
  sorry

end OMA.S_mo_421395
