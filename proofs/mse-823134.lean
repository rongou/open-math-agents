import OMAStatements.S_mse_823134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_823134.main := by
  intro B h
  by_contra a
  push_neg at a
  choose! M b using a
  obtain ⟨p, q, c, d, e, f, g⟩ := h (3 + ∑ d ∈ Finset.range (B + 1), M d)
  have i : 3 ≤ p := le_trans (Nat.le_add_right 3 _) c
  have j : Odd p := f.odd_of_ne_two (by omega)
  have k : Odd q := g.odd_of_ne_two (by omega)
  have l : 0 < q - p := Nat.sub_pos_of_lt d
  have m : Even (q - p) := Nat.Odd.sub_odd k j
  have n : q - p ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
  have o : M (q - p) ≤ ∑ d ∈ Finset.range (B + 1), M d :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) n
  have t : p + (q - p) = q := by omega
  have r := b (q - p) l e m p (by omega) f
  rw [t] at r
  exact r g
