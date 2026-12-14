import OMAStatements.S_mo_370785
import Mathlib

/-!
By induction the returned index is at most `n` and its value is at most every value seen so
far. If `f x < t` for some `x`, the open set `{f < t}` meets the dense sequence at some index
`N`, and from then on the best value is at most `f (a N) < t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_370785.main := by
  intro X _ f a hf ha
  have h1 : ∀ n, OMA.S_mo_370785.bestIndex f a n ≤ n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      show (if f (a (n + 1)) < f (a (OMA.S_mo_370785.bestIndex f a n)) then n + 1
        else OMA.S_mo_370785.bestIndex f a n) ≤ n + 1
      split_ifs
      · exact le_rfl
      · exact ih.trans (Nat.le_succ n)
  have h2 : ∀ n k, k ≤ n → f (a (OMA.S_mo_370785.bestIndex f a n)) ≤ f (a k) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [Nat.le_zero.mp hk]
      exact le_rfl
    | succ n ih =>
      intro k hk
      have hstep : f (a (OMA.S_mo_370785.bestIndex f a (n + 1))) ≤ f (a (n + 1)) ∧
          f (a (OMA.S_mo_370785.bestIndex f a (n + 1))) ≤
            f (a (OMA.S_mo_370785.bestIndex f a n)) := by
        show f (a (if f (a (n + 1)) < f (a (OMA.S_mo_370785.bestIndex f a n)) then n + 1
            else OMA.S_mo_370785.bestIndex f a n)) ≤ f (a (n + 1)) ∧
          f (a (if f (a (n + 1)) < f (a (OMA.S_mo_370785.bestIndex f a n)) then n + 1
            else OMA.S_mo_370785.bestIndex f a n)) ≤ f (a (OMA.S_mo_370785.bestIndex f a n))
        split_ifs with hlt
        · exact ⟨le_rfl, hlt.le⟩
        · exact ⟨not_lt.mp hlt, le_rfl⟩
      rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
      · exact hstep.2.trans (ih k (Nat.lt_succ_iff.mp hk'))
      · rw [le_antisymm hk hk']
        exact hstep.1
  refine ⟨h1, h2, ?_⟩
  rintro t ⟨x, hx⟩
  obtain ⟨N, hN⟩ := ha.exists_mem_open (isOpen_lt hf continuous_const) ⟨x, hx⟩
  exact ⟨N, fun n hn => (h2 n N hn).trans_lt hN⟩
