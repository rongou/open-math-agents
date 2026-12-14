import FormalConjectures.ErdosProblems.«295»

/-! H1 bounds the additive excess in terms of the largest denominator.
H2 asks for a replacement with subexponential denominators at bounded
additive cost whenever the minimum length is within a fixed excess.
If the original limit holds then H2 is vacuous for each fixed excess.
-/

namespace OMA.R_Erdos295_erdos_295_R2
open Filter Erdos295

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (Y : ℕ) (S : Finset ℕ),
    N ≤ Y → (∀ y ∈ S, N ≤ y ∧ y ≤ Y) → (∑ y ∈ S, 1 / (y : ℝ)) = 1 →
    c * N ≤ ((S.card : ℝ) - (Real.exp 1 - 1) * N + 4) * Real.log (3 * (Y : ℝ))

def H2 : Prop :=
  ∀ C : ℝ, ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    (k N : ℝ) - (Real.exp 1 - 1) * N ≤ C →
    ∃ (Y : ℕ) (S : Finset ℕ), N ≤ Y ∧ (∀ y ∈ S, N ≤ y ∧ y ≤ Y) ∧
      (∑ y ∈ S, 1 / (y : ℝ)) = 1 ∧ (S.card : ℝ) ≤ k N + B ∧
      Real.log (3 * (Y : ℝ)) ≤ δ * N

theorem main : H1 → H2 → type_of% @Erdos295.erdos_295 := by
  rintro ⟨c, hc, hlarge⟩ hcompress
  refine tendsto_atTop.mpr ?_
  intro C
  obtain ⟨B, hB⟩ := hcompress C
  let A := |C + B + 4| + 1
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [hlarge, hB (c / A) (div_pos hc hA), eventually_ge_atTop 1]
    with N hl hr hN
  by_contra! hsmall
  obtain ⟨Y, S, hY, hS, hs, hcard, hlog⟩ := hr hsmall.le
  have hpos : 0 < Real.log (3 * (Y : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hN.trans hY
    linarith
  have hexcess : (S.card : ℝ) - (Real.exp 1 - 1) * N + 4 < A := by
    unfold A
    linarith [le_abs_self (C + B + 4)]
  apply lt_irrefl (c * (N : ℝ))
  calc
    _ ≤ ((S.card : ℝ) - (Real.exp 1 - 1) * N + 4) * Real.log (3 * (Y : ℝ)) :=
      hl Y S hY hS hs
    _ < A * Real.log (3 * (Y : ℝ)) := mul_lt_mul_of_pos_right hexcess hpos
    _ ≤ A * (c / A * N) := mul_le_mul_of_nonneg_left hlog hA.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hA.ne']

end OMA.R_Erdos295_erdos_295_R2
