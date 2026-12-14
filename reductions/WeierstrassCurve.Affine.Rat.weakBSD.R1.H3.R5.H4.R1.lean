import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5

-- Credit: @Oceanswave

/-!
# Log-Concavity & Global Exponential Envelope Reduction for Coarse 2-Selmer BSD Growth

`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H4` asks that for every elliptic curve `E / ℚ`
with meromorphic continuation `L` of order `a` at `s = 1`, the 2-descent product
`D n * s n = |E(ℚ) / 2^n E(ℚ)| * |Ш(E)[2^n]|` satisfies the coarse step-ratio bounds
`D (n + 1) * s (n + 1) < 4 * 2^a * (D n * s n)` and `2^a * (D n * s n) < 4 * D (n + 1) * s (n + 1)`
infinitely often.

Because the step ratios of both `|A / 2^n A|` and `|B[2^n]|` are unconditionally non-increasing
(including in the infinite case where `Nat.card = 0`), the product `f n := D n * s n` is
unconditionally log-concave: `f (n + 2) * f n ≤ f (n + 1) ^ 2`. Any log-concave sequence
satisfying a global two-sided exponential envelope `c₁ * 2^(a*n) ≤ f n ≤ c₂ * 2^(a*n)`
automatically meets the factor-4 step-ratio window infinitely often:
* `H1`: **Unconditional Log-Concavity of the 2-Descent Product**: for every elliptic curve
  `E / ℚ` and every `n : ℕ`, `D (n + 2) * s (n + 2) * (D n * s n) ≤ (D (n + 1) * s (n + 1)) ^ 2`.
* `H2`: **Global Two-Sided Exponential Asymptotics**: for every elliptic curve `E / ℚ` with
  meromorphic continuation `L` of order `a` at `s = 1`, there exist `c₁ c₂ N₀ : ℕ` (`0 < c₁`)
  such that `c₁ * 2 ^ (a * n) ≤ D n * s n ≤ c₂ * 2 ^ (a * n)` for all `n ≥ N₀`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H4_R1

private lemma lt_four_pow (t : ℕ) : t < 4 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    omega

private lemma freq_ratio_of_logConcave_envelope (f : ℕ → ℕ) (a c₁ c₂ N₀ : ℕ)
    (hc₁ : 0 < c₁)
    (hconc : ∀ n : ℕ, f (n + 2) * f n ≤ f (n + 1) ^ 2)
    (henv : ∀ n : ℕ, N₀ ≤ n → c₁ * 2 ^ (a * n) ≤ f n ∧ f n ≤ c₂ * 2 ^ (a * n)) :
    ∃ᶠ n : ℕ in Filter.atTop,
      f (n + 1) < 4 * 2 ^ a * f n ∧ 2 ^ a * f n < 4 * f (n + 1) := by
  rw [Filter.frequently_atTop]
  intro M
  by_contra hno
  have hall : ∀ n : ℕ, M ≤ n →
      ¬ (f (n + 1) < 4 * 2 ^ a * f n ∧ 2 ^ a * f n < 4 * f (n + 1)) :=
    fun n hn h => hno ⟨n, hn, h⟩
  let N : ℕ := max N₀ M
  have hpos : ∀ n : ℕ, N ≤ n → 0 < f n := by
    intro n hn
    have hpow_pos : 0 < 2 ^ (a * n) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hc₁ hpow_pos) (henv n (le_trans (le_max_left _ _) hn)).1
  by_cases hdown : ∃ m : ℕ, N ≤ m ∧ 4 * f (m + 1) ≤ 2 ^ a * f m
  · obtain ⟨m, hmN, hm⟩ := hdown
    have hstep : ∀ k : ℕ, 4 * f (m + k + 1) ≤ 2 ^ a * f (m + k) := by
      intro k
      induction k with
      | zero => exact hm
      | succ k ih =>
        have hc := hconc (m + k)
        have hmul : (4 * f (m + (k + 1) + 1)) * f (m + k) ≤
            (2 ^ a * f (m + (k + 1))) * f (m + k) := by
          calc (4 * f (m + (k + 1) + 1)) * f (m + k)
              = 4 * (f (m + k + 2) * f (m + k)) := by ring
            _ ≤ 4 * (f (m + k + 1) ^ 2) := Nat.mul_le_mul_left 4 hc
            _ = (4 * f (m + k + 1)) * f (m + k + 1) := by ring
            _ ≤ (2 ^ a * f (m + k)) * f (m + k + 1) := Nat.mul_le_mul_right _ ih
            _ = (2 ^ a * f (m + (k + 1))) * f (m + k) := by ring
        exact Nat.le_of_mul_le_mul_right hmul (hpos (m + k) (by omega))
    have hpow : ∀ k : ℕ, 4 ^ k * f (m + k) ≤ 2 ^ (a * k) * f m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc 4 ^ (k + 1) * f (m + (k + 1))
            = 4 ^ k * (4 * f (m + k + 1)) := by rw [pow_succ, Nat.add_assoc]; ring
          _ ≤ 4 ^ k * (2 ^ a * f (m + k)) := Nat.mul_le_mul_left _ (hstep k)
          _ = 2 ^ a * (4 ^ k * f (m + k)) := by ring
          _ ≤ 2 ^ a * (2 ^ (a * k) * f m) := Nat.mul_le_mul_left _ ih
          _ = 2 ^ (a * (k + 1)) * f m := by rw [Nat.mul_add, Nat.mul_one, pow_add]; ring
    let k : ℕ := f m + 1
    have hlow := (henv (m + k) (le_trans (le_max_left N₀ M) (le_trans hmN (Nat.le_add_right m k)))).1
    have hmul : (4 ^ k * (c₁ * 2 ^ (a * m))) * 2 ^ (a * k) ≤ f m * 2 ^ (a * k) := by
      calc (4 ^ k * (c₁ * 2 ^ (a * m))) * 2 ^ (a * k)
          = 4 ^ k * (c₁ * 2 ^ (a * (m + k))) := by rw [Nat.mul_add, pow_add]; ring
        _ ≤ 4 ^ k * f (m + k) := Nat.mul_le_mul_left _ hlow
        _ ≤ 2 ^ (a * k) * f m := hpow k
        _ = f m * 2 ^ (a * k) := by ring
    have hle : 4 ^ k * (c₁ * 2 ^ (a * m)) ≤ f m :=
      Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    have h1 : 0 < c₁ * 2 ^ (a * m) :=
      Nat.mul_pos hc₁ (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    have h4le : 4 ^ k ≤ f m := le_trans (Nat.le_mul_of_pos_right (4 ^ k) h1) hle
    have hlt := lt_four_pow k
    omega
  · have hup_step : ∀ n : ℕ, N ≤ n → 4 * 2 ^ a * f n ≤ f (n + 1) := by
      intro n hn
      have hgt : 2 ^ a * f n < 4 * f (n + 1) := by
        by_contra hle
        exact hdown ⟨n, hn, by omega⟩
      have hnot := hall n (le_trans (le_max_right _ _) hn)
      by_contra hlt
      exact hnot ⟨by omega, hgt⟩
    have hup : ∀ k : ℕ, 4 ^ k * 2 ^ (a * k) * f N ≤ f (N + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc 4 ^ (k + 1) * 2 ^ (a * (k + 1)) * f N
            = 4 * 2 ^ a * (4 ^ k * 2 ^ (a * k) * f N) := by
                rw [pow_succ, Nat.mul_add, Nat.mul_one, pow_add]; ring
          _ ≤ 4 * 2 ^ a * f (N + k) := Nat.mul_le_mul_left _ ih
          _ ≤ f (N + (k + 1)) := hup_step (N + k) (by omega)
    let k : ℕ := c₂ * 2 ^ (a * N) + 1
    have hhi := (henv (N + k) (le_trans (le_max_left N₀ M) (Nat.le_add_right N k))).2
    have hmul : (4 ^ k * f N) * 2 ^ (a * k) ≤ (c₂ * 2 ^ (a * N)) * 2 ^ (a * k) := by
      calc (4 ^ k * f N) * 2 ^ (a * k)
          = 4 ^ k * 2 ^ (a * k) * f N := by ring
        _ ≤ f (N + k) := hup k
        _ ≤ c₂ * 2 ^ (a * (N + k)) := hhi
        _ = (c₂ * 2 ^ (a * N)) * 2 ^ (a * k) := by rw [Nat.mul_add, pow_add]; ring
    have hle : 4 ^ k * f N ≤ c₂ * 2 ^ (a * N) :=
      Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    have hfN : 0 < f N := hpos N le_rfl
    have h4le : 4 ^ k ≤ c₂ * 2 ^ (a * N) :=
      le_trans (Nat.le_mul_of_pos_right (4 ^ k) hfN) hle
    have hlt := lt_four_pow k
    omega

/-- Unconditional log-concavity of the 2-descent product `D n * s n` for every elliptic curve
over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    let D : ℕ → ℕ := fun k ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ k) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun k ↦ Nat.card {x : E.tateShafarevich // (2 ^ k : ℕ) • x = 0}
    D (n + 2) * s (n + 2) * (D n * s n) ≤ (D (n + 1) * s (n + 1)) ^ 2

/-- Global two-sided exponential envelope `D n * s n ≍ 2 ^ (a * n)` for the 2-descent product
at the analytic order `a` of `L(E, s)` at `s = 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    let D : ℕ → ℕ := fun k ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ k) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun k ↦ Nat.card {x : E.tateShafarevich // (2 ^ k : ℕ) • x = 0}
    ∃ c₁ c₂ N₀ : ℕ, 0 < c₁ ∧ ∀ n : ℕ, N₀ ≤ n →
      c₁ * 2 ^ (a * n) ≤ D n * s n ∧ D n * s n ≤ c₂ * 2 ^ (a * n)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5.H4 := by
  dsimp only [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5.H4]
  intro h1 h2 E _ L a hMero hOrd
  have h2E := h2 E L a hMero hOrd
  dsimp only at h2E ⊢
  obtain ⟨c₁, c₂, N₀, hc₁, henv⟩ := h2E
  exact freq_ratio_of_logConcave_envelope _ a c₁ c₂ N₀ hc₁
    (fun n => by have hn := h1 E n; dsimp only at hn; exact hn) henv

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H4_R1
