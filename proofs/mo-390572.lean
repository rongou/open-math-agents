import OMAStatements.S_mo_390572
import Mathlib

/-!
Let S k be the prefix sum of x over range k and set y j = floor (S (j+1)) - floor (S j).
Since 0 <= x j <= 1, each y j is 0 or 1. Every row is an interval or the complement of an
interval, so its x-sum is S r - S l or q - (S r - S l); the row constraint makes S r - S l an
integer b, hence floor (S r) = floor (S l) + b, and the y-sums telescope to the same values.
-/

theorem OMA.solution : type_of% @OMA.S_mo_390572.main := by
  intro m n rows hrows x q hx hrow htot
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ k, S k = ∑ j ∈ Finset.range k, x j := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℤ, ∀ j, y j = ⌊S (j + 1)⌋ - ⌊S j⌋ := ⟨_, fun _ => rfl⟩
  have hI : ∀ l r, l ≤ r → ∑ j ∈ Finset.Ico l r, x j = S r - S l := by
    intro l r h
    rw [Finset.sum_Ico_eq_sub _ h, hS, hS]
  have hIy : ∀ l r, l ≤ r → ∑ j ∈ Finset.Ico l r, y j = ⌊S r⌋ - ⌊S l⌋ := by
    intro l r h
    rw [Finset.sum_congr rfl (fun j _ => hy j)]
    exact Finset.sum_Ico_sub (f := fun k => ⌊S k⌋) h
  have hS0 : S 0 = 0 := by rw [hS, Finset.sum_range_zero]
  have hSn : S n = q := by rw [hS, htot]
  have hytot : ∑ j ∈ Finset.range n, y j = q := by
    rw [Finset.sum_congr rfl (fun j _ => hy j)]
    rw [Finset.sum_range_sub (fun k => ⌊S k⌋) n]
    simp only [hS0, hSn, Int.floor_intCast, Int.floor_zero, sub_zero]
  refine ⟨y, ?_, ?_, hytot⟩
  · intro j hj
    have h1 : S (j + 1) = S j + x j := by rw [hS, hS, Finset.sum_range_succ]
    obtain ⟨h0, h1'⟩ := hx j hj
    have a : ⌊S j⌋ ≤ ⌊S (j + 1)⌋ := Int.floor_mono (by linarith)
    have b : ⌊S (j + 1)⌋ ≤ ⌊S j + 1⌋ := Int.floor_mono (by linarith)
    rw [Int.floor_add_one] at b
    rw [hy j]
    omega
  · intro i
    obtain ⟨l, r, hlr, hrn, h | h⟩ := hrows i
    · have hx1 := hrow i
      rw [h, hI l r hlr] at hx1
      rw [h, hIy l r hlr]
      have : S r = S l + 1 := by linarith
      rw [this, Int.floor_add_one]
      ring
    · have hsub : Finset.Ico l r ⊆ Finset.range n := by
        intro j hj
        simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        omega
      have hx1 := hrow i
      rw [h, Finset.sum_sdiff_eq_sub hsub, hI l r hlr, htot] at hx1
      rw [h, Finset.sum_sdiff_eq_sub hsub, hIy l r hlr, hytot]
      have : S r = S l + ((q - 1 : ℤ) : ℝ) := by push_cast; linarith
      rw [this, Int.floor_add_intCast]
      ring
