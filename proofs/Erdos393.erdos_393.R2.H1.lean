import OMAReductions.R_Erdos393_erdos_393_R2
open Finset

-- Step Erdos393.erdos_393.R2.H1: hypothesis H1 of reduction Erdos393.erdos_393.R2
-- Credit: @muhuuh
-- For n ≥ 2 the defining set of f(n) is nonempty (1·2⋯n = n!, as in the file's `one_le_f`), so f(n)
-- belongs to it; eventually no m ∈ [1, b] belongs to it, hence f(n) > b.

open Filter
open scoped Nat

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R2.H1 := by
  intro h
  refine Filter.tendsto_atTop.mpr (fun b => ?_)
  filter_upwards [h b, eventually_ge_atTop 2] with n hn hn2
  have hne : {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
      ∏ i ∈ s, i = n !}.Nonempty := by
    have hprod : ∏ i ∈ Ico 1 (n + 1), i = n ! := prod_Ico_id_eq_factorial n
    refine ⟨n - 1, by omega, 1, Ico 1 (n + 1), ?_, ?_, ?_, hprod⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_Ico.1 hi
      exact mem_Icc.2 ⟨h1, by omega⟩
    · exact mem_Ico.2 ⟨le_rfl, by omega⟩
    · exact mem_Ico.2 ⟨by omega, by omega⟩
  obtain ⟨h1, a, s, hs, ha, ham, hprod⟩ := Nat.sInf_mem hne
  unfold Erdos393.f
  by_contra hlt
  push_neg at hlt
  exact hn _ h1 hlt.le a s hs ha ham hprod
