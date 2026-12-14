import OMAStatements.S_oeis_a130058
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ReduceModChar

/-!
The witness is the square of 3842760169, listed in OEIS A376896.
It suffices to check the two powers modulo the square itself.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a130058.main) := by
  intro h
  let k : ℕ := 14766805716452908561
  have hsq : ¬ Squarefree k := by
    intro hs
    have hu : IsUnit (3842760169 : ℕ) := hs 3842760169 dvd_rfl
    exact (by decide : (3842760169 : ℕ) ≠ 1) (Nat.isUnit_iff.mp hu)
  have hmod : 2 ^ (k - 1) ≡ 3 ^ (k - 1) [MOD k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    change (2 : ZMod k) ^ (k - 1) = 3 ^ (k - 1)
    reduce_mod_char
  have hdiv := h k (by decide) (fun hp => hsq hp.prime.squarefree) hmod.dvd' hsq
  exact (by decide : ¬ 23 ^ 2 ∣ k) hdiv

