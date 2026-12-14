import OMAStatements.S_oeis_a131439
open OMA.S_oeis_a131439
open fwdDiff

namespace P131439

theorem seq_eq (n : ℕ) : OMA.S_oeis_a131439.sequence n = (fwdDiff 1)^[n] input 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold OMA.S_oeis_a131439.sequence
  simp
theorem itm (m : ℕ) : (fwdDiff 1)^[m + 2] input = fun k : ℕ => ((k : ℤ) + 7 + 2 * m) * 2 ^ (k + 1) := by
  induction m with
  | zero =>
    funext k
    simp [fwdDiff, input]; ring
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k
    simp [fwdDiff]; ring

end P131439

theorem OMA.solution : type_of% @OMA.S_oeis_a131439.main := by
  refine ⟨by decide, by decide, fun k => ?_⟩
  rw [P131439.seq_eq, P131439.itm]
  simp
  ring

