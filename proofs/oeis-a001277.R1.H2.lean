import OMAReductions.R_oeis_a001277_R1
import Mathlib

-- Step oeis-a001277.R1.H2: hypothesis H2 of reduction oeis-a001277.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a001277


namespace OMA.AuxStep
open OMA.S_oeis_a001277

theorem closed : ∀ b r : ℕ, b ≤ r → avoid r b =
    ∑ j ∈ Finset.range (b+1), (-1:ℤ)^j * (b.choose j : ℤ) * ((r-j).factorial : ℤ) := by
  intro b
  induction b with
  | zero => intro r _; simp [avoid]
  | succ b ih =>
    intro r hr
    have h1 := ih r (by omega)
    have h2 := ih (r-1) (by omega)
    show avoid r b - avoid (r-1) b = _
    rw [h1, h2]
    set T : ℕ → ℤ := fun j => (-1:ℤ)^j * (b.choose j : ℤ) * ((r-j).factorial : ℤ) with hT
    have hA : ∑ j ∈ Finset.range (b+2), T j = ∑ j ∈ Finset.range (b+1), T j := by
      rw [Finset.sum_range_succ]; simp [hT]
    have hB : ∑ j ∈ Finset.range (b+2), T j = ∑ j ∈ Finset.range (b+1), T (j+1) + T 0 :=
      Finset.sum_range_succ' _ _
    rw [Finset.sum_range_succ' _ (b+1)]
    have key : ∀ j, (-1:ℤ)^(j+1) * (((b+1).choose (j+1) : ℕ) : ℤ) * ((r-(j+1)).factorial : ℤ)
        = T (j+1) - (-1:ℤ)^j * (b.choose j : ℤ) * (((r-1)-j).factorial : ℤ) := by
      intro j
      have e : r - 1 - j = r - (j+1) := by omega
      rw [e, Nat.choose_succ_succ]; simp only [hT, Nat.cast_add, pow_succ]; ring
    simp only [key, Finset.sum_sub_distrib]
    have h0 : T 0 = ((r.factorial : ℕ) : ℤ) := by simp [hT]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
    rw [← h0] at *
    linarith

theorem e_rec (r : ℕ) : avoid (r+1) (r+1) = (r+1) * avoid r r + (-1:ℤ)^(r+1) := by
  rw [closed _ _ le_rfl, closed _ _ le_rfl, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, Nat.factorial_zero]
  rw [Finset.mul_sum]
  have : ∀ j ∈ Finset.range (r+1), (-1:ℤ)^j * ((r+1).choose j : ℤ) * (((r+1)-j).factorial : ℤ)
      = (r+1) * ((-1:ℤ)^j * (r.choose j : ℤ) * ((r-j).factorial : ℤ)) := by
    intro j hj
    have hj' : j ≤ r := by simpa [Nat.lt_succ_iff] using hj
    have h := Nat.choose_mul_succ_eq r j
    have e : r + 1 - j = (r - j) + 1 := by omega
    rw [e, Nat.factorial_succ]
    have h' : ((r.choose j : ℕ) : ℤ) * ((r:ℤ)+1) = (((r+1).choose j : ℕ) : ℤ) * (((r+1-j : ℕ)) : ℤ) := by
      exact_mod_cast h
    rw [e] at h'
    push_cast at h' ⊢
    linear_combination (-1:ℤ)^j * ((r-j).factorial : ℤ) * (-h')
  rw [Finset.sum_congr rfl this]
  simp

theorem e_rec2 (m : ℕ) : avoid (m+2) (m+2) = (m+1) * (avoid (m+1) (m+1) + avoid m m) := by
  have h1 := e_rec (m+1)
  have h2 := e_rec m
  push_cast at h1 h2
  linear_combination h1 + h2

theorem D_rec (m : ℕ) : avoid (m+3) (m+2) = ((m:ℤ)+2) * avoid (m+2) (m+1) + ((m:ℤ)+1) * avoid (m+1) m := by
  have d3 : avoid (m+3) (m+2) = avoid (m+3) (m+3) + avoid (m+2) (m+2) := by
    show avoid (m+3) (m+2) = _
    have : avoid (m+3) (m+3) = avoid (m+3) (m+2) - avoid (m+2) (m+2) := rfl
    linarith
  have d2 : avoid (m+2) (m+1) = avoid (m+2) (m+2) + avoid (m+1) (m+1) := by
    have : avoid (m+2) (m+2) = avoid (m+2) (m+1) - avoid (m+1) (m+1) := rfl
    linarith
  have d1 : avoid (m+1) m = avoid (m+1) (m+1) + avoid m m := by
    have : avoid (m+1) (m+1) = avoid (m+1) m - avoid m m := rfl
    linarith
  have a1 : avoid (m+3) (m+3) = (((m+1:ℕ):ℤ)+1) * (avoid (m+2) (m+2) + avoid (m+1) (m+1)) := e_rec2 (m+1)
  have a0 := e_rec2 m
  rw [d3, d2, d1]
  push_cast at a1 a0
  linear_combination a1 + a0

theorem a_eq (m : ℕ) : a (m+1) = ∑ r ∈ Finset.range m, ((r:ℤ)+1) * avoid (r+1) r := by
  unfold a
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have e : m + 1 - (1 + (m - 1 - i)) = i + 1 := by omega
  rw [e, Finset.sum_const, Finset.card_range]
  have e2 : i + 1 - 1 = i := by omega
  rw [e2]
  simp [nsmul_eq_mul]

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a001277_R1.H2 := by
  unfold OMA.R_oeis_a001277_R1.H2
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 : m + 4 - 1 = m + 3 := by omega
  have e3 : m + 4 - 3 = m + 1 := by omega
  rw [e1, e3, OMA.AuxStep.a_eq (m+3), OMA.AuxStep.a_eq (m+2), OMA.AuxStep.a_eq m]
  have s2 : ∀ f : ℕ → ℤ, ∑ r ∈ Finset.range (m+2), f r = ∑ r ∈ Finset.range m, f r + f m + f (m+1) := by
    intro f; rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have s3 : ∀ f : ℕ → ℤ, ∑ r ∈ Finset.range (m+3), f r = ∑ r ∈ Finset.range m, f r + f m + f (m+1) + f (m+2) := by
    intro f; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [s3, s2]
  have h := OMA.AuxStep.D_rec m
  push_cast
  linear_combination ((m:ℤ)+3) * h
