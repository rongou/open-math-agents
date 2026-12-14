import OMAReductions.R_oeis_a308180_R1
import Mathlib

-- Step oeis-a308180.R1.H2: hypothesis H2 of reduction oeis-a308180.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a308180


open OMA.S_oeis_a308180

theorem OMA.solution : OMA.R_oeis_a308180_R1.H2 := by
  intro T hT
  have row : ∀ x, T x 0 = x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      rw [hT x 0 (Nat.zero_le x)]
      apply le_antisymm
      · apply Nat.sInf_le
        intro a b hab hp hl
        unfold Precedes at hp
        unfold SameLine at hl
        have hb : b = 0 := by omega
        subst b
        rw [ih a (by omega)]
        omega
      · apply le_csInf
        · refine ⟨x, ?_⟩
          intro a b hab hp hl
          unfold Precedes at hp
          unfold SameLine at hl
          have hb : b = 0 := by omega
          subst b
          rw [ih a (by omega)]
          omega
        · intro v hv
          by_contra! h
          exact hv v 0 (Nat.zero_le v) (Or.inl (by omega)) (Or.inr (Or.inl rfl)) (ih v h)
  intro n hn
  by_contra h
  let s := (Finset.range (2*n+1)).product (Finset.range (2*n+1))
  let f : ℕ × ℕ → ℕ := fun p => T p.1 p.2
  have hex : {v : ℕ | ∀ a b : ℕ, b ≤ a → Precedes a b n n →
      SameLine a b n n → T a b ≠ v}.Nonempty := by
    refine ⟨s.sup f + 1, ?_⟩
    intro a b _ hp _
    unfold Precedes at hp
    have hm : (a,b) ∈ s := by simp [s]; omega
    exact Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := f) hm))
  rw [hT n n le_rfl] at hn
  have hm := Nat.sInf_mem hex
  rw [hn] at hm
  exact hm n 0 (Nat.zero_le n) (Or.inl (by omega)) (Or.inl rfl) (row n)
