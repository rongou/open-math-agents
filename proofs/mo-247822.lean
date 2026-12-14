import OMAStatements.S_mo_247822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  intro S
  constructor
  · rintro ⟨X, hX⟩
    by_contra hS
    rw [not_subsingleton_iff_nontrivial] at hS
    have h2 : 2 ≤ Cardinal.mk S := Cardinal.two_le_iff.mpr (exists_pair_ne S)
    have key : ∀ n, Cardinal.mk (X (n + 1)) < Cardinal.mk (X n) := by
      intro n
      obtain ⟨e⟩ := hX n
      rw [Cardinal.mk_congr e, ← Cardinal.power_def]
      exact lt_of_lt_of_le (Cardinal.cantor _) (Cardinal.power_le_power_right h2)
    obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) (fun n => Cardinal.mk (X n))
    exact hn (key n)
  · intro hS
    rcases isEmpty_or_nonempty S with hE | hN
    · refine ⟨fun n => if n % 2 = 0 then PUnit else PEmpty, fun n => ?_⟩
      beta_reduce
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [if_pos h, if_neg (show ¬ (n + 1) % 2 = 0 by omega)]
        exact ⟨Equiv.ofUnique _ _⟩
      · rw [if_neg (show ¬ n % 2 = 0 by omega), if_pos (show (n + 1) % 2 = 0 by omega)]
        have : IsEmpty (PUnit → S) := ⟨fun f => hE.elim (f PUnit.unit)⟩
        exact ⟨Equiv.equivOfIsEmpty _ _⟩
    · obtain ⟨s⟩ := hN
      have : Unique S := uniqueOfSubsingleton s
      exact ⟨fun _ => PUnit, fun n => ⟨Equiv.ofUnique _ _⟩⟩
