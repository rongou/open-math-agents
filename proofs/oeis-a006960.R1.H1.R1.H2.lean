import OMAReductions.R_oeis_a006960_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a006960.R1.H2.R1.H2.lean (author @sashaMSU)
-- Same method as that merged proof (kernel-checked start value, then a kernel-checked two-step
-- orbit), shifted to the even iterations.

open OMA.S_oeis_a006960

private instance (x : ℕ) : Decidable (IsPalindrome x) := by
  unfold IsPalindrome
  infer_instance

private def stepStart : ℕ := 8916578521706454391861373030412642572044545972149855098

set_option maxRecDepth 8192 in
private lemma stepStart_spec : revAdd^[122] 196 = stepStart := by
  decide +kernel

private def evenOrbit : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len + 1, x => x :: evenOrbit len (revAdd (revAdd x))

private lemma evenOrbit_mem (len i x : ℕ) (hi : i < len) :
    revAdd^[2 * i] x ∈ evenOrbit len x := by
  induction i generalizing len x with
  | zero =>
    cases len with
    | zero => omega
    | succ len => simp [evenOrbit]
  | succ i ih =>
    cases len with
    | zero => omega
    | succ len =>
      change revAdd^[2 * (i + 1)] x ∈ x :: evenOrbit len (revAdd (revAdd x))
      apply List.mem_cons_of_mem
      rw [show 2 * (i + 1) = 2 * i + 2 by omega, Function.iterate_add_apply]
      exact ih len (revAdd (revAdd x)) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma checkedOrbit :
    (evenOrbit 40 stepStart).all (fun x => decide (¬ IsPalindrome x)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006960_R1_H1_R1.H2 := by
  intro k hlo hhi heven
  have hi : (k - 122) / 2 < 40 := by omega
  have hk : k = 2 * ((k - 122) / 2) + 122 := by omega
  rw [hk, Function.iterate_add_apply, stepStart_spec]
  exact of_decide_eq_true
    ((List.all_eq_true.mp checkedOrbit) _ (evenOrbit_mem 40 ((k - 122) / 2) stepStart hi))
