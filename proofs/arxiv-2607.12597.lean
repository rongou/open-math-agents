import OMAStatements.S_arxiv_2607_12597
import Mathlib

open OMA.S_arxiv_2607_12597

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_12597.main := by
  intro ℓ hℓ
  let tooth (i : ℕ) : ℕ := if i % 2 = 0 then ℓ - i / 2 else ℓ + (i + 1) / 2
  let lab : Vert ℓ → ℕ | .inl i => spineLabel (2 * ℓ + 1) i | .inr i => tooth i
  have na {a b c : ℕ} (h : a = b + c ∨ b = a + c) : Int.natAbs ((a : ℤ) - b) = c := by
    rcases h with rfl | rfl <;> push_cast <;> simp
  have ds (i : Fin ℓ) : diff lab (.inl i) = 2 * ℓ - i := by
    simp only [diff, ends, lab, Fin.val_castSucc, Fin.val_succ]; refine na ?_; unfold spineLabel; split_ifs <;> omega
  have dt (i : Fin ℓ) : diff lab (.inr i) = ℓ - i := by
    simp only [diff, ends, lab, Fin.val_castSucc]; refine na ?_; unfold spineLabel tooth; split_ifs <;> omega
  refine ⟨lab, ⟨?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · rintro (i | i) <;> simp only [lab, spineLabel, tooth] <;> split_ifs <;> omega
  · rintro (i | i) (j | j) h <;> simp only [lab, spineLabel, tooth] at h
    all_goals try (congr 1; ext)
    all_goals split_ifs at h <;> omega
  · rintro (i | i) (j | j) h <;> simp only [ds, dt] at h
    all_goals try (congr 1; ext)
    all_goals omega
  · rintro (i | i) <;> simp only [ds, dt] <;> omega
