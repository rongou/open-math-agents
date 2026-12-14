import OMAStatements.S_oeis_a215056
open Finset

namespace OMA.P215056

open OMA.S_oeis_a215056

/-- The all-ones vector. -/
def one50 : Fin 50 → ℤ := fun _ => 1

/-- Plus on the first 25 coordinates. -/
def S0 : Fin 50 → Bool := fun i => decide (i.val < 25)

/-- Plus on the coordinates 1 to 25. -/
def T0 : Fin 50 → Bool := fun i => decide (0 < i.val ∧ i.val < 26)

lemma zS : IsZeroOf S0 one50 := by
  have h1 : (univ.filter (fun i : Fin 50 => S0 i = true)).card = 25 := by decide
  have h2 : (univ.filter (fun i : Fin 50 => ¬ S0 i = true)).card = 25 := by decide
  unfold IsZeroOf form
  simp only [one50, one_pow, mul_one]
  rw [sum_ite, sum_const, sum_const, h1, h2]
  norm_num

lemma zT : IsZeroOf T0 one50 := by
  have h1 : (univ.filter (fun i : Fin 50 => T0 i = true)).card = 25 := by decide
  have h2 : (univ.filter (fun i : Fin 50 => ¬ T0 i = true)).card = 25 := by decide
  unfold IsZeroOf form
  simp only [one50, one_pow, mul_one]
  rw [sum_ite, sum_const, sum_const, h1, h2]
  norm_num

end OMA.P215056

open OMA.S_oeis_a215056 OMA.P215056 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215056.main) := by
  intro h
  rcases h one50 (fun _ => one_ne_zero) S0 T0 zS zT with e | e
  · have := congrFun e 0
    simp [S0, T0] at this
  · have := congrFun e 1
    simp [S0, T0, OMA.S_oeis_a215056.compl] at this
