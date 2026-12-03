import Mathlib

/-! Motzkin paths and simultaneous (n,n+1,n+2)-core partitions in the finite
first-column beta-set representation. Source: Tewodros Amdeberhan,
MathOverflow 257011. Schleppy–Dimitrov (2026) give direct bijections.
This theorem gives a bijection from actual 4321-avoiding involutions on Fin n
to simultaneous core partitions in their first-column beta-set representation. See also Yang–Zhong–Zhou. -/

namespace OMA.S_mo_257011

def Path (n : ℕ) (h : ℕ → ℕ) : Prop :=
  h 0 = 0 ∧ (∀ j, n ≤ j → h j = 0) ∧
  ∀ j, h j ≤ h (j+1) + 1 ∧ h (j+1) ≤ h j + 1

def Core (n : ℕ) (B : Set ℕ) : Prop :=
  B.Finite ∧ 0 ∉ B ∧ ∀ b ∈ B, ∀ s, n ≤ s → s ≤ n+2 → s ≤ b → b-s ∈ B

def beta (n : ℕ) (h : ℕ → ℕ) : Set ℕ :=
  {b | b / (n+1) < h (b % (n+1))}

end OMA.S_mo_257011

namespace OMA.S_mo_257011

def extended {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if hi : i < n then (p ⟨i,hi⟩).val else i

def admissible (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {p | Function.Involutive p ∧ ∀ a b c d : Fin n, a < b → b < c → c < d →
    ¬ (p d < p c ∧ p c < p b ∧ p b < p a)}

def heightOf {n : ℕ} (p : Equiv.Perm (Fin n)) (j : ℕ) : ℕ :=
  ((Finset.range j).filter (fun i => i < extended p i)).card -
  ((Finset.range j).filter (fun i => extended p i < i)).card

/-- For the beta set of first-column hook lengths, a cell is specified by an occupied
position b and a vacant position t<b. Occupied positions strictly between them are
the leg and vacant positions strictly between them are the arm. -/
noncomputable def hook (B : Set ℕ) (b t : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioo t b).filter (fun x => x ∈ B)).card +
    ((Finset.Ioo t b).filter (fun x => x ∉ B)).card + 1

def simultaneous (n : ℕ) : Set (Set ℕ) := {B | B.Finite ∧ 0 ∉ B ∧
  ∀ b ∈ B, ∀ t < b, t ∉ B → hook B b t ∉ Set.Icc n (n+2)}

theorem main : ∀ n : ℕ, 0 < n →
    Set.BijOn (fun p : Equiv.Perm (Fin n) => beta n (heightOf p))
      (admissible n) (simultaneous n) := by
  sorry

end OMA.S_mo_257011
