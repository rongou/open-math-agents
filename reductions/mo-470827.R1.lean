import OMAStatements.S_mo_470827

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_470827_R1

open OMA.S_mo_470827 (IsZeroAdditive)

/-- An odd second term with first term `1` forces an arithmetic progression from index `1`. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 < b → b % 2 = 1 → ∀ u : ℕ → ℕ, IsZeroAdditive 1 b u →
    ∀ n : ℕ, 1 ≤ n → u n = b + 2 * (n - 1)

/-- Regularity for the remaining bases: the first term exceeds `1`, or it is `1`
and the second term is even. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → (1 < a ∨ (a = 1 ∧ b % 2 = 0)) →
    ∀ u : ℕ → ℕ, IsZeroAdditive a b u → OMA.S_mo_470827.IsRegular u

/-- Every earlier term is odd. The next odd integer is therefore admissible,
while the preceding even integer is the sum of the first and last earlier terms. -/
theorem odd_base_progression : H1 := by
  intro b hb hodd u hu n hn
  obtain ⟨hzero, hone, hrec⟩ := hu
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases heq : n = 1
    · subst n
      simpa using hone
    have hn2 : 2 ≤ n := by omega
    have hprev := ih (n - 1) (by omega) (by omega)
    have hprior : ∀ k : ℕ, k < n → u k % 2 = 1 := by
      intro k hk
      by_cases h : k = 0
      · subst k
        simp [hzero]
      · have hk' := ih k hk (by omega)
        omega
    let S : Set ℕ := {m | u (n - 1) < m ∧
      ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ u i + u j = m}
    have hcand : u (n - 1) + 2 ∈ S := by
      change u (n - 1) < u (n - 1) + 2 ∧
        ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ u i + u j = u (n - 1) + 2
      constructor
      · omega
      · rintro ⟨i, j, hij, hj, hsum⟩
        have hi := hprior i (lt_trans hij hj)
        have hj' := hprior j hj
        have hp := hprior (n - 1) (by omega)
        omega
    have hgreedy : u n = sInf S := hrec n hn2
    have hmem : u n ∈ S := by
      rw [hgreedy]
      exact Nat.sInf_mem ⟨_, hcand⟩
    have hle : u n ≤ u (n - 1) + 2 := by
      rw [hgreedy]
      exact Nat.sInf_le hcand
    change u (n - 1) < u n ∧ ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ u i + u j = u n at hmem
    have hskip : u n ≠ u (n - 1) + 1 := by
      intro he
      apply hmem.2
      refine ⟨0, n - 1, by omega, by omega, ?_⟩
      omega
    have hlt := hmem.1
    omega

/-- The progression in the odd case gives period `1`; every other base falls under H2. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_470827.main := by
  intro h1 h2 a b ha hab u hu
  by_cases ha1 : a = 1
  · subst a
    by_cases hb : b % 2 = 1
    · have hform := h1 b hab hb u hu
      refine ⟨1, 1, by omega, ?_⟩
      intro n hn
      rw [hform (n + 1 + 1) (by omega), hform (n + 1) (by omega), hform n hn]
      omega
    · exact h2 1 b ha hab (Or.inr ⟨rfl, by omega⟩) u hu
  · exact h2 a b ha hab (Or.inl (by omega)) u hu

end OMA.R_mo_470827_R1
