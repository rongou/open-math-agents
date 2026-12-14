import OMAStatements.S_mo_514921
import Mathlib.Tactic.NormNum

-- Credit: @loeforte
-- The two strategies follow Nate River's answer, https://mathoverflow.net/a/516202.

open scoped BigOperators
open BlindGame

private def alice : AlicePlan where
  first := true
  next := fun _ firstDraw public₂ => firstDraw && (public₂ != some false)

private def bob : BobPlan where
  first := fun _ => false
  next := fun public₁ _ draw₂ public₃ =>
    match public₁, draw₂ with
    | none, true => false
    | none, false => public₃ != some true
    | some true, true => false
    | some true, false => public₃ == some false
    | some false, true => public₃ != some true
    | some false, false => true

private theorem aliceVodka (b : BobPlan) : -2 ≤ vodkaFirst alice b := by
  cases h : b.first (some true)
  · cases h₁ : b.next (some true) false true (some false) <;>
      cases h₂ : b.next (some true) false false (some true) <;>
      cases h₃ : b.next (some true) false false (some false) <;>
      simp [vodkaFirst, play, publicDraw, passValue, payoff, alice, h, h₁, h₂, h₃] <;> norm_num
  · cases h₁ : b.next (some true) true true (some false) <;>
      cases h₂ : b.next (some true) true false none <;>
      simp [vodkaFirst, play, publicDraw, passValue, payoff, alice, h, h₁, h₂] <;> norm_num

private theorem aliceTequila (b : BobPlan) : 1 ≤ tequilaFirst alice b := by
  cases h : b.first (some false)
  · cases h₁ : b.next (some false) false true none <;>
      cases h₂ : b.next (some false) false false none <;>
      simp [tequilaFirst, play, publicDraw, passValue, payoff, alice, h, h₁, h₂] <;> norm_num
  · cases h₁ : b.next (some false) true true none <;>
      cases h₂ : b.next (some false) true false none <;>
      simp [tequilaFirst, play, publicDraw, passValue, payoff, alice, h, h₁, h₂] <;> norm_num

private theorem bobBound (a : AlicePlan) : payoffSum a bob ≤ -1 := by
  rcases a with ⟨first, next⟩
  cases first
  · cases hv : next false true none <;> cases ht : next false false none <;>
      simp [payoffSum, vodkaFirst, tequilaFirst, play, publicDraw, passValue, payoff,
        bob, hv, ht] <;> norm_num
  · cases hv : next true true none <;> cases ht : next true false none <;>
      simp [payoffSum, vodkaFirst, tequilaFirst, play, publicDraw, passValue, payoff,
        bob, hv, ht] <;> norm_num

private theorem aliceMean (b : BobPlan) : -(1 / 6 : ℝ) ≤ meanPayoff alice b := by
  have h : (-1 : ℤ) ≤ payoffSum alice b := by
    unfold payoffSum
    linarith [aliceVodka b, aliceTequila b]
  have hr : (-1 : ℝ) ≤ (payoffSum alice b : ℝ) := by exact_mod_cast h
  unfold meanPayoff
  linarith

private theorem bobMean (a : AlicePlan) : meanPayoff a bob ≤ -(1 / 6 : ℝ) := by
  have hr : (payoffSum a bob : ℝ) ≤ -1 := by exact_mod_cast bobBound a
  unfold meanPayoff
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_514921.main := by
  constructor
  · intro ι _ pass draws hbalance
    have hsplit : (∑ i, (if pass i then 0 else drinkSign (draws i))) -
        (∑ i, passValue (pass i) (draws i)) = ∑ i, drinkSign (draws i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases pass i <;> cases draws i <;> decide
    exact sub_eq_zero.mp (hsplit.trans hbalance)
  · refine ⟨alice, bob, le_antisymm (bobMean alice) (aliceMean bob), aliceMean, bobMean, ?_, ?_⟩
    · intro ι _ weight plan hnonneg htotal
      calc
        -(1 / 6 : ℝ) = ∑ i, weight i * -(1 / 6 : ℝ) := by
          rw [← Finset.sum_mul, htotal, one_mul]
        _ ≤ ∑ i, weight i * meanPayoff alice (plan i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (aliceMean (plan i)) (hnonneg i)
    · intro ι _ weight plan hnonneg htotal
      calc
        (∑ i, weight i * meanPayoff (plan i) bob) ≤ ∑ i, weight i * -(1 / 6 : ℝ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bobMean (plan i)) (hnonneg i)
        _ = -(1 / 6 : ℝ) := by rw [← Finset.sum_mul, htotal, one_mul]

