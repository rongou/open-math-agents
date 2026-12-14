import OMAStatements.S_mo_405454

open OMA.S_mo_405454

namespace OMA.P_mo_405454

def runMax (f : ℕ → Line → ℝ) : ℕ → Line → ℝ
  | 0 => f 0
  | n + 1 => runMax f n ⊔ f (n + 1)

end OMA.P_mo_405454

theorem OMA.solution : type_of% @OMA.S_mo_405454.main := by
  intro I u hu hsup hmono
  refine ⟨?_, ?_⟩
  · intro f hf
    let h := OMA.P_mo_405454.runMax f
    have h0 : h 0 = f 0 := rfl
    have hs : ∀ n, h (n + 1) = h n ⊔ f (n + 1) := fun n => rfl
    have hHK : ∀ n, HK I (h n) ∧ h n ≤ u := by
      intro n
      induction n with
      | zero => rw [h0]; exact hf 0
      | succ n ih =>
        rw [hs]
        exact ⟨hsup _ _ ih.1 (hf (n + 1)).1 ih.2 (hf (n + 1)).2, sup_le ih.2 (hf (n + 1)).2⟩
    have hmon : Monotone h := by
      apply monotone_nat_of_le_succ
      intro n
      rw [hs]
      exact le_sup_left
    have hfh : ∀ n, f n ≤ h n := by
      intro n
      cases n with
      | zero => rw [h0]
      | succ n => rw [hs]; exact le_sup_right
    have hub : ∀ b, b ∈ upperBounds (Set.range f) → ∀ n, h n ≤ b := by
      intro b hb n
      induction n with
      | zero => rw [h0]; exact hb ⟨0, rfl⟩
      | succ n ih => rw [hs]; exact sup_le ih (hb ⟨n + 1, rfl⟩)
    have hbdd : ∀ x, BddAbove (Set.range fun n => h n x) := by
      intro x
      refine ⟨u x, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hHK n).2 x
    refine ⟨fun x => ⨆ n, h n x, hmono h hmon hHK, ?_, ?_, ?_⟩
    · intro x
      exact ciSup_le fun n => (hHK n).2 x
    · rintro _ ⟨n, rfl⟩
      intro x
      exact le_trans (hfh n x) (le_ciSup (hbdd x) n)
    · intro b hb x
      exact ciSup_le fun n => hub b hb n x
  · refine ⟨fun n => u - fun _ => (n : ℝ), ?_, ?_⟩
    · intro n
      refine ⟨hu.sub (BoxIntegral.integrable_const _), ?_⟩
      intro x
      simp
    · rintro ⟨l, hl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (u 0 - l 0)
      have := hl ⟨n, rfl⟩ 0
      simp at this
      linarith
