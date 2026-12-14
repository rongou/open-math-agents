import OMAReductions.R_oeis_a006960_R1_H2_R1

/-! The odd iterations from 121 through 199 of the reverse-and-add trajectory of 196. -/

open OMA.S_oeis_a006960

private instance (x : ℕ) : Decidable (IsPalindrome x) := by
  unfold IsPalindrome
  infer_instance

private def step121 : ℕ := 1809697146517859491078306720136603870094958815731886017

set_option maxRecDepth 8192 in
private lemma step121_spec : revAdd^[121] 196 = step121 := by
  decide +kernel

private def oddOrbit : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len + 1, x => x :: oddOrbit len (revAdd (revAdd x))

private lemma oddOrbit_mem (len i x : ℕ) (hi : i < len) :
    revAdd^[2 * i] x ∈ oddOrbit len x := by
  induction i generalizing len x with
  | zero =>
    cases len with
    | zero => omega
    | succ len => simp [oddOrbit]
  | succ i ih =>
    cases len with
    | zero => omega
    | succ len =>
      change revAdd^[2 * (i + 1)] x ∈ x :: oddOrbit len (revAdd (revAdd x))
      apply List.mem_cons_of_mem
      rw [show 2 * (i + 1) = 2 * i + 2 by omega, Function.iterate_add_apply]
      exact ih len (revAdd (revAdd x)) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma checkedOrbit :
    (oddOrbit 40 step121).all (fun x => decide (¬ IsPalindrome x)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006960_R1_H2_R1.H2 := by
  intro k hlo hhi hodd
  have hi : (k - 121) / 2 < 40 := by omega
  have hk : k = 2 * ((k - 121) / 2) + 121 := by omega
  rw [hk, Function.iterate_add_apply, step121_spec]
  exact of_decide_eq_true
    ((List.all_eq_true.mp checkedOrbit) _ (oddOrbit_mem 40 ((k - 121) / 2) step121 hi))
