import OMAReductions.R_Mersenne_catalans_mersenne_conjecture_R1
import Mathlib

/-!
Step `Mersenne.catalans_mersenne_conjecture.R1.H1`: the Lucas-Lehmer criterion, `lucas_lehmer_sufficiency` in Mathlib, once the iterate is identified with `LucasLehmer.sZMod`.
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

theorem OMA.solution : OMA.R_Mersenne_catalans_mersenne_conjecture_R1.H1 := by
  intro p hp3 _ h
  have ht : LucasLehmer.LucasLehmerTest p := by
    unfold LucasLehmer.LucasLehmerTest LucasLehmer.lucasLehmerResidue
    rw [OMA.MersenneLLIterate.sZMod_eq_iterate]
    exact h
  exact lucas_lehmer_sufficiency p (by omega) ht
