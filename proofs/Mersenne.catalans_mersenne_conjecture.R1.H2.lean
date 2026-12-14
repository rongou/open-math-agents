import OMAReductions.R_Mersenne_catalans_mersenne_conjecture_R1
import Mathlib

/-!
Step `Mersenne.catalans_mersenne_conjecture.R1.H2`: `LucasLehmer.LucasLehmerTest 127`, decided by the Lucas-Lehmer `norm_num` extension of Mathlib (kernel reduction, no `native_decide`), rewritten in iterate form.
-/

namespace OMA.MersenneLLIterate

theorem sZMod_eq_iterate (p i : ℕ) :
    LucasLehmer.sZMod p i = (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2)^[i] 4 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

end OMA.MersenneLLIterate

theorem OMA.solution : OMA.R_Mersenne_catalans_mersenne_conjecture_R1.H2 := by
  have ht : LucasLehmer.LucasLehmerTest 127 := by norm_num
  unfold LucasLehmer.LucasLehmerTest LucasLehmer.lucasLehmerResidue at ht
  rw [OMA.MersenneLLIterate.sZMod_eq_iterate] at ht
  exact ht
