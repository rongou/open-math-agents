import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1
import Mathlib

/-!
# Removing higher prime powers from a binary correlation

Write n = 6k+1. The parameters q = 6b+1 and p = 6(k-2b)-1
automatically give p + 2q = n on the indicated interval.
Compare the number of prime-power hits with the exceptional hits.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H1_R1

open scoped Classical

/-- Lower bound for the simultaneous prime-power count. -/
def H1 : Prop :=
  ∀ k : ℕ, 1667 ≤ k →
    let pp := fun m : ℕ => ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = m
    let A := (Finset.Icc 2 ((k - 2) / 2)).filter
      (fun b => pp (6 * b + 1) ∧ pp (6 * (k - 2 * b) - 1))
    Nat.sqrt k ≤ A.card

/-- Pairs with at least one higher power contribute fewer hits. -/
def H2 : Prop :=
  ∀ k : ℕ, 1667 ≤ k →
    let pp := fun m : ℕ => ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = m
    let A := (Finset.Icc 2 ((k - 2) / 2)).filter
      (fun b => pp (6 * b + 1) ∧ pp (6 * (k - 2 * b) - 1))
    (A.filter (fun b => ¬ ((6 * b + 1).Prime ∧ (6 * (k - 2 * b) - 1).Prime))).card <
      Nat.sqrt k

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1.H1 := by
  intro lower error n hn hm _ _ _ _ _ _ _
  let k := (n - 1) / 6
  have hk : 1667 ≤ k := by unfold k; omega
  have heq : n = 6 * k + 1 := by unfold k; omega
  let pp := fun m : ℕ => ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = m
  let A := (Finset.Icc 2 ((k - 2) / 2)).filter
    (fun b => pp (6 * b + 1) ∧ pp (6 * (k - 2 * b) - 1))
  let bad := fun b : ℕ => ¬ ((6 * b + 1).Prime ∧ (6 * (k - 2 * b) - 1).Prime)
  have lo : Nat.sqrt k ≤ A.card := lower k hk
  have hi : (A.filter bad).card < Nat.sqrt k := error k hk
  by_contra none
  have sub : A ⊆ A.filter bad := by
    intro b hb
    refine Finset.mem_filter.mpr ⟨hb, ?_⟩
    obtain ⟨hmin, hmax⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    rintro ⟨hq, hp⟩
    exact none ⟨6 * (k - 2 * b) - 1, 6 * b + 1, hp, hq,
      by omega, by omega, by omega, by omega, by omega⟩
  exact (Nat.not_lt_of_ge (lo.trans (Finset.card_le_card sub))) hi

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H1_R1
