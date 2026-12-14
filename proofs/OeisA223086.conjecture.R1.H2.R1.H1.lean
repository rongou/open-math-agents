import OMAReductions.R_OeisA223086_conjecture_R1_H2_R1
import Mathlib

/-!
A return to 64 is recorded by moving to the fixed point 0, as in
`OeisA223086.conjecture.R1.H1`. The finite computation certifies the endpoint
of the modified orbit by evaluating consecutive blocks.
-/

namespace A223086FiniteCheck

open OeisA223086

private def checkedStep (x : ℕ) : ℕ :=
  let y := step x
  if y = 64 then 0 else y

private theorem zero_stays_zero (n : ℕ) : (checkedStep^[n]) 0 = 0 :=
  Function.iterate_fixed (f := checkedStep) rfl n

private theorem checkedStep_spec (n : ℕ) :
    (checkedStep^[n]) 64 = 0 ∨
      ((checkedStep^[n]) 64 = (step^[n]) 64 ∧ (0 < n → (step^[n]) 64 ≠ 64)) := by
  induction n with
  | zero => exact Or.inr ⟨rfl, fun hn => absurd hn (lt_irrefl 0)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases ih with h | ⟨h, _⟩
    · exact Or.inl (by rw [h]; rfl)
    · rw [h, checkedStep]
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, fun _ => ‹step ((step^[n]) 64) ≠ 64›⟩

private def checkedBlock : ℕ → ℕ → ℕ
  | 0, x => checkedStep x
  | d + 1, x =>
    match checkedBlock d x with
    | 0 => 0
    | y + 1 => checkedBlock d (y + 1)

private theorem checkedBlock_eq (d x : ℕ) : checkedBlock d x = (checkedStep^[2^d]) x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [checkedBlock, pow_succ, Nat.mul_two, Function.iterate_add_apply, ← ih x]
    generalize checkedBlock d x = y
    cases y with
    | zero => exact (zero_stays_zero _).symm
    | succ y => exact ih (y + 1)

private theorem no_return {n : ℕ} (h : (checkedStep^[n]) 64 ≠ 0)
    (k : ℕ) (hk : 0 < k) (hle : k ≤ n) : (step^[k]) 64 ≠ 64 := by
  intro hreturn
  have hz := (checkedStep_spec k).resolve_right fun ⟨_, hne⟩ => hne hk hreturn
  exact h (by rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hz, zero_stays_zero])

private theorem extend_nonzero {n x y : ℕ} (h : checkedBlock 12 x = y)
    (htail : (checkedStep^[4096 * n]) y ≠ 0) :
    (checkedStep^[4096 * (n + 1)]) x ≠ 0 := by
  rwa [Nat.mul_succ, Function.iterate_add_apply, show 4096 = 2 ^ 12 from rfl, ← checkedBlock_eq, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem endpoint_nonzero : (checkedStep^[1048576]) 64 ≠ 0 := by
  change (checkedStep^[4096 * 256]) 64 ≠ 0
  iterate 256
    refine extend_nonzero (by as_aux_lemma => conv => lhs; whnf) ?_
  decide +kernel

end A223086FiniteCheck

theorem OMA.solution : OMA.R_OeisA223086_conjecture_R1_H2_R1.H1 :=
  A223086FiniteCheck.no_return A223086FiniteCheck.endpoint_nonzero
