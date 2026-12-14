import OMAReductions.R_arxiv_2402_02199_R1
import Mathlib.Tactic

/-! The covering step of the two-neighborly box conjecture, split by dimension.

The step is vacuous in every dimension where no family beats the predicted size.
So it follows from the exact upper bounds in dimensions 3 to 7 (the values
6, 9, 12, 16, 21, which the literature reports as computer verified) together with
the step itself from dimension 8 on, the first case with no known verification.
H1 (dimensions 3 and 4) and H2 (dimension 5) have kernel-checked proofs from
branch-and-colour certificates. H3 and H4 stay open as Lean steps. -/
namespace OMA.R_arxiv_2402_02199_R1_H2_R1
open OMA.S_arxiv_2402_02199

private theorem tt2 : termsThrough 2 = 1 := by decide
private theorem tt3 : termsThrough 3 = 3 := by decide
private theorem tt4 : termsThrough 4 = 4 := by decide
private theorem tt5 : termsThrough 5 = 5 := by decide
private theorem tt6 : termsThrough 6 = 7 := by decide

private theorem entry_eq (j m : ℕ) (hm : 2 ≤ m) (hin : j + 1 ≤ termsThrough m)
    (hlow : ∀ m' : ℕ, 2 ≤ m' → m' < m → termsThrough m' < j + 1) : entry j = m := by
  unfold entry
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm, hin⟩
  · refine le_csInf ⟨m, hm, hin⟩ ?_
    rintro m' ⟨h2, ht⟩
    by_contra hlt
    have := hlow m' h2 (by omega)
    omega

private theorem entry0 : entry 0 = 2 :=
  entry_eq 0 2 le_rfl (by rw [tt2]) (fun m' h2 hlt => by omega)

private theorem entry1 : entry 1 = 3 :=
  entry_eq 1 3 (by norm_num) (by rw [tt3]; norm_num) (fun m' h2 hlt => by
    have : m' = 2 := by omega
    subst this; rw [tt2]; norm_num)

private theorem entry2 : entry 2 = 3 :=
  entry_eq 2 3 (by norm_num) (by rw [tt3]) (fun m' h2 hlt => by
    have : m' = 2 := by omega
    subst this; rw [tt2]; norm_num)

private theorem entry3 : entry 3 = 4 :=
  entry_eq 3 4 (by norm_num) (by rw [tt4]) (fun m' h2 hlt => by
    have : m' = 2 ∨ m' = 3 := by omega
    rcases this with rfl | rfl
    · rw [tt2]; norm_num
    · rw [tt3]; norm_num)

private theorem entry4 : entry 4 = 5 :=
  entry_eq 4 5 (by norm_num) (by rw [tt5]) (fun m' h2 hlt => by
    have : m' = 2 ∨ m' = 3 ∨ m' = 4 := by omega
    rcases this with rfl | rfl | rfl
    · rw [tt2]; norm_num
    · rw [tt3]; norm_num
    · rw [tt4]; norm_num)

private theorem pm3 : proposedMaximum 3 = 6 := by
  simp [proposedMaximum, entry0]

private theorem pm4 : proposedMaximum 4 = 9 := by
  simp [proposedMaximum, Finset.sum_range_succ, entry0, entry1]

private theorem pm5 : proposedMaximum 5 = 12 := by
  simp [proposedMaximum, Finset.sum_range_succ, entry0, entry1, entry2]

private theorem pm6 : proposedMaximum 6 = 16 := by
  simp [proposedMaximum, Finset.sum_range_succ, entry0, entry1, entry2, entry3]

private theorem pm7 : proposedMaximum 7 = 21 := by
  simp [proposedMaximum, Finset.sum_range_succ, entry0, entry1, entry2, entry3, entry4]

/-- The exact upper bounds n(2,3) ≤ 6 and n(2,4) ≤ 9. -/
def H1 : Prop :=
  (∀ m ∈ codeSizes 3, m ≤ 6) ∧ (∀ m ∈ codeSizes 4, m ≤ 9)

/-- The exact upper bound n(2,5) ≤ 12. -/
def H2 : Prop :=
  ∀ m ∈ codeSizes 5, m ≤ 12

/-- The exact upper bounds n(2,6) ≤ 16 and n(2,7) ≤ 21. -/
def H3 : Prop :=
  (∀ m ∈ codeSizes 6, m ≤ 16) ∧ (∀ m ∈ codeSizes 7, m ≤ 21)

/-- The covering step from dimension 8 on. -/
def H4 : Prop :=
  ∀ d : ℕ, 7 ≤ d → ∀ S : Finset (Word (d+1)),
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ distance u v ∧ distance u v ≤ 2) →
    S.card = proposedMaximum (d+1) + 1 →
    (∀ (i : Fin (d+1)) (b : Bool),
      proposedMaximum (d+1) < (S.filter (fun u => u i = some b)).card + proposedMaximum d) →
    ∃ (i : Fin (d+1)) (C : Finset (Word (d+1))),
      C ⊆ S ∧ C.card + proposedMaximum d ≤ proposedMaximum (d+1) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → distance u v = 1 →
        ((u i = some false ∧ v i = some true) ∨ (u i = some true ∧ v i = some false)) →
        u ∈ C ∨ v ∈ C

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2402_02199_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_arxiv_2402_02199_R1.H2
  intro d hd S hS hcard hbal
  by_cases h7 : 7 ≤ d
  · exact h4 d h7 S hS hcard hbal
  · exfalso
    have hcases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hle := h1.1 _ ⟨S, rfl, hS⟩
      have e : proposedMaximum (2 + 1) = 6 := pm3
      omega
    · have hle := h1.2 _ ⟨S, rfl, hS⟩
      have e : proposedMaximum (3 + 1) = 9 := pm4
      omega
    · have hle := h2 _ ⟨S, rfl, hS⟩
      have e : proposedMaximum (4 + 1) = 12 := pm5
      omega
    · have hle := h3.1 _ ⟨S, rfl, hS⟩
      have e : proposedMaximum (5 + 1) = 16 := pm6
      omega
    · have hle := h3.2 _ ⟨S, rfl, hS⟩
      have e : proposedMaximum (6 + 1) = 21 := pm7
      omega

end OMA.R_arxiv_2402_02199_R1_H2_R1
