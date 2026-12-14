import OMAStatements.S_oeis_a225664
import Mathlib

/- Clark Kimberling's A225664. Statement PR #31211 and first disproof PR
#37142. The two-step descent on [k, 2] comes from that disproof. Starting
with two ones and k zeros enters the descent after a single histogram.
This gives the family 11 * 10^k for every k ≥ 3. -/

namespace TwoOnes
open OMA.S_oeis_a225664

private lemma spike (n : ℕ) : histogram (bump n []) = [n, 1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bump 0 (histogram (bump n [])) = _
    rw [ih]
    rfl

private lemma descend (n : ℕ) : histogram^[2] [n + 3, 2] = [n + 2, 2] := by
  change bump 0 (bump 0 (bump 1 (histogram (bump n [])))) = _
  rw [spike]
  rfl

private lemma reach (t : ℕ) : histogram^[2*t] [t+3, 2] = [3, 2] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, descend, ih]

private lemma enters {v : List ℕ} {t : ℕ} (h : histogram v = [t+3, 2]) :
    oddPreperiod v := by
  have hit : histogram^[2*(t+1)] v = [0, 0, 1, 1] := by
    rw [show 2*(t+1) = 1+(2*t+1) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, h, reach]
    rfl
  refine ⟨t+1, ?_⟩
  dsimp only
  rw [hit]
  decide

private lemma zeros (n : ℕ) : histogram (List.replicate (n+1) 0) = [n+1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bump 0 (histogram (List.replicate (n+1) 0)) = _
    rw [ih]
    rfl

private lemma decimal_family (t : ℕ) : oddPreperiod (decimal (10^(t+3)*11)) := by
  apply enters (t := t)
  rw [decimal, if_neg (by positivity), Nat.digits_base_pow_mul (by decide) (by decide),
    show Nat.digits 10 11 = [1, 1] by decide]
  simp only [List.reverse_append, List.reverse_replicate]
  change bump 1 (bump 1 (histogram (List.replicate (t+3) 0))) = _
  rw [zeros]
  rfl

theorem infinite : {n : ℕ | oddPreperiod (decimal n)}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun t : ℕ => 10^(t+3)*11) _ decimal_family
  intro i j h
  change 10^(i+3)*11 = 10^(j+3)*11 at h
  have e : 10^(i+3) = 10^(j+3) := by omega
  have := Nat.pow_right_injective (by decide : 2 ≤ 10) e
  omega

end TwoOnes

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225664.main) := TwoOnes.infinite
