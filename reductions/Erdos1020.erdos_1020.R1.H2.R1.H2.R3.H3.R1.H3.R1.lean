import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
Splits `R3.H3.R1.H3` (`(KS_{r, s})` for `r ≥ 5, s ≥ 3` restricted by `Theorem 2_s`) into:
- `H1`: `(KS_{5, 3})` at `n = 20` (`r = 5, s = 3`),
- `H2`: remaining `(r ≥ 5, s ≥ 3)` with `¬(r = 5 ∧ s = 3)`.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1_H3_R1

open Finset

/-- The Kleitman-point inequality `(KS_{5, 3})` at `n = 20`. -/
def H1 : Prop :=
  ∀ (F : Finset (Finset (Fin 20))),
    (F : Set (Finset (Fin 20))).Sized 5 →
    (∀ E ∈ F, ∀ i j : Fin 20, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
    ¬ F.HasHypergraphMatching 4 →
    let last : Fin 20 := ⟨19, by omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := (19 : ℕ).choose 5 - F0.card
    (16 : ℕ).choose 5 * F1.card ≤ M * ((19 : ℕ).choose 4 - (16 : ℕ).choose 4)

/-- Remaining `(KS_{r, s})` for `r ≥ 5, s ≥ 3`, `¬(r = 5 ∧ s = 3)`, with `Theorem 2_s` restriction. -/
def H2 : Prop :=
  ∀ (r s : ℕ) (hr : 5 ≤ r) (hs : 3 ≤ s) (_ : ¬(r = 5 ∧ s = 3))
    (F : Finset (Finset (Fin ((s + 1) * r)))),
      (F : Set (Finset (Fin ((s + 1) * r)))).Sized r →
      (∀ E ∈ F, ∀ i j : Fin ((s + 1) * r), i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
      ¬ F.HasHypergraphMatching (s + 1) →
      let last : Fin ((s + 1) * r) := ⟨(s + 1) * r - 1, by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
        omega⟩
      let F0 := F.filter (fun E => last ∉ E)
      let F1 := F.filter (fun E => last ∈ E)
      let M := ((s + 1) * r - 1).choose r - F0.card
      M < ((s + 1) * (r - 1)).choose r →
      ((s + 1) * (r - 1)).choose r * F1.card ≤
        M * (((s + 1) * r - 1).choose (r - 1) - ((s + 1) * r - 1 - s).choose (r - 1))

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1.H3 := by
  intro h1 h2 r s hr hs F hFr hFsh hFM
  dsimp only
  intro hMlt
  by_cases h53 : r = 5 ∧ s = 3
  · rcases h53 with ⟨rfl, rfl⟩
    exact h1 F hFr hFsh hFM
  · exact h2 r s hr hs h53 F hFr hFsh hFM hMlt

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1_H3_R1
