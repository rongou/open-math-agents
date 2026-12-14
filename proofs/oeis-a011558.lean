import OMAStatements.S_oeis_a011558
import Mathlib

/-! The author of PR #26720 gave the first proof. This shortening builds on
the binary expansion argument contributed in PR #100147. -/

open OMA.S_oeis_a011558

/-- The remainder determines the small parts, and the quotient determines
the large parts. -/
private theorem selection_fiber {n : ℕ} (p : Selection) :
    weight 5 p = n ↔ p.one.toNat + 2 * p.two.toNat = n % 5 ∧
      p.exponents = (n / 5).bitIndices.toFinset := by
  have hs : p.one.toNat + 2 * p.two.toNat < 5 := by
    have := Bool.toNat_le p.one
    have := Bool.toNat_le p.two
    omega
  change _ ↔ _ ∧ p.exponents = Finset.equivBitIndices (n / 5)
  rw [weight, ← Finset.mul_sum, ← Equiv.symm_apply_eq, Finset.equivBitIndices_symm_apply]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a011558.main := by
  intro n
  let pick (r : ℕ) : Selection :=
    ⟨decide (r % 2 = 1), decide (2 ≤ r), (n / 5).bitIndices.toFinset⟩
  have fiber : {p : Selection | weight 5 p = n} =
      (if n % 5 = 4 then ∅ else {pick (n % 5)}) := by
    ext ⟨o, t, e⟩
    rw [Set.mem_ofPred_eq, selection_fiber]
    have hr := Nat.mod_lt n (by decide : 0 < 5)
    generalize n % 5 = r at *
    interval_cases r <;> cases o <;> cases t <;> simp [pick]
  rw [fiber, a]
  split_ifs <;> simp_all <;> omega

