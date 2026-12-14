import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Source: reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean
namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- If 3 divides the order of a simple candidate, the order must equal 3. -/
def H1 : Prop :=
  ∀ (A : Type) [Group A] [Finite A] [IsSimpleGroup A], Odd (Nat.card A) →
    (∀ H : Subgroup A, H ≠ ⊤ → Group.IsSolvable H) →
    3 ∣ Nat.card A → Nat.card A = 3

/-- The simple groups of order prime to 6 with solvable proper subgroups have prime order. -/
def H2 : Prop :=
  ∀ (A : Type) [Group A] [Finite A] [IsSimpleGroup A], Odd (Nat.card A) →
    (∀ H : Subgroup A, H ≠ ⊤ → Group.IsSolvable H) →
    ¬ 3 ∣ Nat.card A → (Nat.card A).Prime

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro three coprime
  have solve (n : ℕ) : ∀ (A : Type) [Group A] [Finite A],
      Nat.card A = n → Odd (Nat.card A) → Group.IsSolvable A := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro A _ _ order odd
      rcases subsingleton_or_nontrivial A with hsub | nt
      · exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
      have proper (H : Subgroup A) (ht : H ≠ ⊤) : Group.IsSolvable H := by
        have smaller : Nat.card H < Nat.card A := by
          rw [← H.card_mul_index]
          exact lt_mul_of_one_lt_right Nat.card_pos (Subgroup.one_lt_index_of_ne_top ht)
        exact ih _ (smaller.trans_eq order) H rfl (Odd.of_dvd_nat odd H.card_subgroup_dvd_card)
      by_contra bad
      have normal (H : Subgroup A) (hn : H.Normal) : H = ⊥ ∨ H = ⊤ := by
        by_cases ht : H = ⊤
        · exact Or.inr ht
        left
        by_contra hb
        have smaller : Nat.card (A ⧸ H) < Nat.card A := by
          rw [H.card_eq_card_quotient_mul_card_subgroup]
          exact lt_mul_of_one_lt_right Nat.card_pos (H.one_lt_card_iff_ne_bot.mpr hb)
        have quotient : Group.IsSolvable (A ⧸ H) :=
          ih _ (smaller.trans_eq order) (A ⧸ H) rfl (Odd.of_dvd_nat odd H.card_quotient_dvd_card)
        exact bad ((Group.isSolvable_iff_subgroup_quotient H).mpr ⟨proper H ht, quotient⟩)
      letI : IsSimpleGroup A := { toNontrivial := nt, eq_bot_or_eq_top_of_normal := normal }
      have prime : (Nat.card A).Prime := by
        by_cases h3 : 3 ∣ Nat.card A
        · rw [three A odd proper h3]
          decide
        · exact coprime A odd proper h3
      letI : Fact (Nat.card A).Prime := ⟨prime⟩
      letI cyc : IsCyclic A := isCyclic_of_prime_card (p := Nat.card A) rfl
      exact bad (Group.isSolvable_of_comm (IsCyclic.commGroup (α := A)).mul_comm)
  intro A _ _ odd
  exact solve _ A rfl odd

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
