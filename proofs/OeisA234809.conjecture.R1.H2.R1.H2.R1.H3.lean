import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R1_H2_R1_H3


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12001 : ∀ n : ℕ, 12001 ≤ n → n ≤ 12500 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12501 : ∀ n : ℕ, 12501 ≤ n → n ≤ 13000 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13001 : ∀ n : ℕ, 13001 ≤ n → n ≤ 13500 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13501 : ∀ n : ℕ, 13501 ≤ n → n ≤ 14000 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14001 : ∀ n : ℕ, 14001 ≤ n → n ≤ 14500 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14501 : ∀ n : ℕ, 14501 ≤ n → n ≤ 15000 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15001 : ∀ n : ℕ, 15001 ≤ n → n ≤ 15500 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15501 : ∀ n : ℕ, 15501 ≤ n → n ≤ 16000 → ¬ Even n → 
    (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inl (by norm_num)
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact Or.inr ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)

end OMA.Sol_OeisA234809_conjecture_R1_H2_R1_H2_R1_H3

open OMA.Sol_OeisA234809_conjecture_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro n h1 h2 x0
  by_cases c12001 : n ≤ 12500
  · exact C12001 n (by omega) c12001 x0
  by_cases c12501 : n ≤ 13000
  · exact C12501 n (by omega) c12501 x0
  by_cases c13001 : n ≤ 13500
  · exact C13001 n (by omega) c13001 x0
  by_cases c13501 : n ≤ 14000
  · exact C13501 n (by omega) c13501 x0
  by_cases c14001 : n ≤ 14500
  · exact C14001 n (by omega) c14001 x0
  by_cases c14501 : n ≤ 15000
  · exact C14501 n (by omega) c14501 x0
  by_cases c15001 : n ≤ 15500
  · exact C15001 n (by omega) c15001 x0
  exact C15501 n (by omega) h2 x0
