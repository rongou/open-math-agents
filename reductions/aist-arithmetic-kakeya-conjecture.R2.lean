import OMAStatements.S_aist_arithmetic_kakeya_conjecture
import Mathlib

/-!
A linear residual entropy reduction for the arithmetic Kakeya conjecture.
The difficult case requires that every rational-linear reconstruction of the
second coordinate from the difference leave a quantitative amount of entropy.
-/
namespace OMA.R_aist_arithmetic_kakeya_conjecture_R2

open scoped BigOperators Classical
open OMA.S_aist_arithmetic_kakeya_conjecture

private theorem lowResidualProjection {n k : ℕ} (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    (r : Fin k → ℚ) (hr : Function.Injective r) (hs : ∀ i, r i ≠ -1)
    (w x y : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (T : ℝ →ₗ[ℚ] ℝ)
    (hbound : ((k : ℝ) - 1) *
      (entropy w (fun j => x j - y j) - entropy w (fun j => y j - T (x j - y j))) ≤
        ∑ i : Fin k, entropy w (fun j => x j + (r i : ℝ) * y j))
    (hLow : (1 + ε) * ((k : ℝ) - 1) * entropy w (fun j => y j - T (x j - y j)) ≤
      (ε * ((k : ℝ) - 1) - 1) * entropy w (fun j => x j - y j)) :
    ∃ i : Fin k, entropy w (fun j => x j - y j) ≤
      (1 + ε) * entropy w (fun j => x j + (r i : ℝ) * y j) := by
  classical
  let H (i : Fin k) := entropy w (fun j => x j + (r i : ℝ) * y j)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ H hne
  refine ⟨i, ?_⟩
  let D := entropy w (fun j => x j - y j)
  let C := entropy w (fun j => y j - T (x j - y j))
  have hOne : (0 : ℝ) ≤ 1 + ε := by linarith
  have hsum : ∑ j, H j ≤ (k : ℝ) * H i := by
    calc
      ∑ j, H j ≤ ∑ _ : Fin k, H i := Finset.sum_le_sum hi
      _ = (k : ℝ) * H i := by simp
  have hE : ((k : ℝ) - 1) * (D - C) ≤ (k : ℝ) * H i :=
    hbound.trans hsum
  have hmul := mul_le_mul_of_nonneg_left hE hOne
  have hD : (k : ℝ) * D ≤ (1 + ε) * ((k : ℝ) - 1) * (D - C) := by
    change (1 + ε) * ((k : ℝ) - 1) * C ≤ (ε * ((k : ℝ) - 1) - 1) * D at hLow
    nlinarith only [hLow]
  have hh : (k : ℝ) * D ≤ (k : ℝ) * ((1 + ε) * H i) := by
    calc
      _ ≤ (1 + ε) * (((k : ℝ) - 1) * (D - C)) := by simpa only [mul_assoc] using hD
      _ ≤ (1 + ε) * ((k : ℝ) * H i) := hmul
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mp hh

/-- Sum bound for a pencil with a rational-linear correction. -/
def H1 : Prop :=
  ∀ {n k : ℕ}, 0 < k → ∀ (r : Fin k → ℚ), Function.Injective r →
    (∀ i, r i ≠ -1) →
    ∀ (w x y : Fin n → ℝ), (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
      ∀ T : ℝ →ₗ[ℚ] ℝ,
        ((k : ℝ) - 1) *
          (entropy w (fun j => x j - y j) - entropy w (fun j => y j - T (x j - y j))) ≤
          ∑ i : Fin k, entropy w (fun j => x j + (r i : ℝ) * y j)

/-- Transfer restricted to samples for which every linear residual has substantial entropy. -/
def H2 : Prop :=
      ∀ ε : ℝ, 0 < ε →
        ∃ (k : ℕ) (r : Fin k → ℚ), 0 < k ∧ 2 ≤ ε * ((k : ℝ) - 1) ∧
          Function.Injective r ∧ (∀ i, r i ≠ -1) ∧
          ∀ (n : ℕ) (w x y : Fin n → ℝ), (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
            (∀ T : ℝ →ₗ[ℚ] ℝ,
              (ε * ((k : ℝ) - 1) - 1) * entropy w (fun j => x j - y j) <
                (1 + ε) * ((k : ℝ) - 1) * entropy w (fun j => y j - T (x j - y j))) →
            ∃ i : Fin k, entropy w (fun j => x j - y j) ≤
              (1 + ε) * entropy w (fun j => x j + (r i : ℝ) * y j)

theorem main : H1 → H2 → type_of% @OMA.S_aist_arithmetic_kakeya_conjecture.main := by
  intro h1 h2 ε hε
  obtain ⟨k,r,hk,_,hr,hs,hHigh⟩ := h2 ε hε
  refine ⟨Finset.univ.image r,
    Finset.image_nonempty.mpr ⟨⟨0,hk⟩,Finset.mem_univ _⟩, ?_, ?_⟩
  · intro hh
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hh
    exact hs i he
  intro n w x y hw hm
  have hex : ∃ i : Fin k, entropy w (fun j => x j - y j) ≤
        (1 + ε) * entropy w (fun j => x j + (r i : ℝ) * y j) := by
    by_cases h : ∃ T : ℝ →ₗ[ℚ] ℝ,
      (1 + ε) * ((k : ℝ) - 1) * entropy w (fun j => y j - T (x j - y j)) ≤
        (ε * ((k : ℝ) - 1) - 1) * entropy w (fun j => x j - y j)
    · obtain ⟨T,hT⟩ := h
      exact lowResidualProjection hk ε hε r hr hs w x y hw hm T (h1 hk r hr hs w x y hw hm T) hT
    · exact hHigh n w x y hw hm (fun T => lt_of_not_ge fun hT => h ⟨T,hT⟩)
  obtain ⟨i,hi⟩ := hex
  exact ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i), hi⟩

end OMA.R_aist_arithmetic_kakeya_conjecture_R2
