import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
Splits `R3.H3.R1.H2` (`(KS_{r, 2})` for `r ≥ 6` restricted by `Theorem 1` and `Theorem 2_2`) into:
- `H1`: `(KS_{6, 2})` at `n = 18` (`r = 6, s = 2`),
- `H2`: `(KS_{r, 2})` for `r ≥ 7`.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1_H2_R1

open Finset

/-- The Kleitman-point inequality `(KS_{6, 2})` at `n = 18`. -/
def H1 : Prop :=
  ∀ (F : Finset (Finset (Fin 18))),
    (F : Set (Finset (Fin 18))).Sized 6 →
    (∀ E ∈ F, ∀ i j : Fin 18, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
    ¬ F.HasHypergraphMatching 3 →
    let last : Fin 18 := ⟨17, by omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := (17 : ℕ).choose 6 - F0.card
    (15 : ℕ).choose 6 * F1.card ≤ M * ((17 : ℕ).choose 5 - (15 : ℕ).choose 5)

/-- `(KS_{r, 2})` for `r ≥ 7` with `Theorem 1` and `Theorem 2_2` restrictions. -/
def H2 : Prop :=
  ∀ (r : ℕ) (_ : 7 ≤ r) (F : Finset (Finset (Fin (3 * r)))),
    (F : Set (Finset (Fin (3 * r)))).Sized r →
    (∀ E ∈ F, ∀ i j : Fin (3 * r), i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
    ¬ F.HasHypergraphMatching 3 →
    (F.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r)) ∉ E)).HasHypergraphMatching 2 →
    (3 * r - 1).choose r - (F.filter (fun E => (⟨3 * r - 1, by omega⟩ : Fin (3 * r)) ∉ E)).card <
      (3 * (r - 1)).choose r →
    let last : Fin (3 * r) := ⟨3 * r - 1, by omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := (3 * r - 1).choose r - F0.card
    (3 * (r - 1)).choose r * F1.card ≤
      M * ((3 * r - 1).choose (r - 1) - (3 * r - 1 - 2).choose (r - 1))

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 r hr F hFr hFsh hFM hnu2 hMlt
  by_cases hr6 : r = 6
  · subst r
    exact h1 F hFr hFsh hFM
  · exact h2 r (by omega) F hFr hFsh hFM hnu2 hMlt

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1_H2_R1
