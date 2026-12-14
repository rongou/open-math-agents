import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5

-- Credit: @Oceanswave

/-!
# Bilinear prime-window collapsing and `k = 0` elimination for `ChowlaLiouvilleConjecture.R1.H3.R5.H4`

For any nonempty prime windows `P₁ = (H₁, H₂] ∩ Primes` and `P₂ = (H₃, H₄] ∩ Primes` (guaranteed
nonempty by Bertrand's postulate whenever `1 ≤ H₁`, `2 * H₁ ≤ H₂`, `1 ≤ H₃`, `2 * H₃ ≤ H₄`), the
difference between the single `1 / p`-weighted average over `P₂` and the nested double average over
`P₁` and `P₂` collapses algebraically to a single bilinear `1 / (q * p)`-weighted difference sum.

This immediately discharges the degenerate `k = 0` case (where `A(p) = A(q * p)`) and reduces
`R1.H3.R5.H4` to:
* `H1`: Bertrand positivity of the prime-window reciprocal sums together with the exact bilinear
  collapsing identity.
* `H2`: The collapsed bilinear prime-window difference bound restricted to `2 ≤ k` (even) and
  strictly separated prime windows `1 ≤ H₁`, `2 * H₁ ≤ H₂ < H₃`, `2 * H₃ ≤ H₄`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H4_R1

/-- Bertrand positivity and exact bilinear collapsing of single-vs-double prime-window averages. -/
def H1 : Prop :=
  ∀ H₁ H₂ H₃ H₄ : ℕ, 1 ≤ H₁ → 2 * H₁ ≤ H₂ → 1 ≤ H₃ → 2 * H₃ ≤ H₄ →
    let P₁ := (Finset.Ioc H₁ H₂).filter Nat.Prime
    let P₂ := (Finset.Ioc H₃ H₄).filter Nat.Prime
    let W₁ := ∑ q ∈ P₁, 1 / (q : ℝ)
    let W₂ := ∑ p ∈ P₂, 1 / (p : ℝ)
    (0 < W₁ ∧ 0 < W₂) ∧
    ∀ F : ℕ → ℝ,
      (∑ p ∈ P₂, F p / (p : ℝ)) / W₂ -
        (∑ q ∈ P₁, ((∑ p ∈ P₂, F (q * p) / (p : ℝ)) / W₂) / (q : ℝ)) / W₁ =
      (∑ q ∈ P₁, ∑ p ∈ P₂, (F p - F (q * p)) / ((q : ℝ) * (p : ℝ))) / (W₁ * W₂)

/-- Collapsed bilinear prime-window difference bound for even `k ≥ 2` on strictly separated
Bertrand prime windows `1 ≤ H₁`, `2 * H₁ ≤ H₂ < H₃`, `2 * H₃ ≤ H₄`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε →
      ∃ L₁ : ℕ, ∀ H₁ : ℕ, max 1 L₁ ≤ H₁ →
        ∃ L₂ : ℕ, ∀ H₂ : ℕ, max (2 * H₁) L₂ ≤ H₂ →
          ∃ L₃ : ℕ, ∀ H₃ : ℕ, max (H₂ + 1) L₃ ≤ H₃ →
            ∃ L₄ : ℕ, ∀ H₄ : ℕ, max (2 * H₃) L₄ ≤ H₄ →
              ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
                let P₁ := (Finset.Ioc H₁ H₂).filter Nat.Prime
                let P₂ := (Finset.Ioc H₃ H₄).filter Nat.Prime
                let A (c : ℕ) :=
                  (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
                    ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ)
                |(∑ q ∈ P₁, ∑ p ∈ P₂, (A p - A (q * p)) / ((q : ℝ) * (p : ℝ))) /
                  ((∑ q ∈ P₁, 1 / (q : ℝ)) * (∑ p ∈ P₂, 1 / (p : ℝ)))| ≤ ε

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5.H4 := by
  intro hcol hbil k hk g hg hpos ε hε
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, fun H₁ hH₁ => ⟨2 * H₁, fun H₂ hH₂ => ⟨1, fun H₃ hH₃ =>
      ⟨2 * H₃, fun H₄ hH₄ => ⟨0, fun N _ => ?_⟩⟩⟩⟩⟩
    let F : ℕ → ℝ := fun c =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin 0, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ)
    have hFconst : ∀ a b : ℕ, F a = F b := fun a b => by
      simp [F]
    have hid := (hcol H₁ H₂ H₃ H₄ hH₁ hH₂ hH₃ hH₄).2 F
    change |(∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, F p / (p : ℝ)) /
        (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ)) -
      (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
        ((∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, F (q * p) / (p : ℝ)) /
          (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))) / (q : ℝ)) /
        (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (q : ℝ))| ≤ ε
    rw [hid]
    have hzero :
        ∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
          ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime,
            (F p - F (q * p)) / ((q : ℝ) * (p : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
      rw [hFconst p (q * p), sub_self, zero_div]
    rw [hzero, zero_div, abs_zero]
    exact hε.le
  · have hk2 : 2 ≤ k := by
      obtain ⟨m, rfl⟩ := hk
      omega
    obtain ⟨L₁, hL₁⟩ := hbil k hk2 hk g hg hpos ε hε
    refine ⟨max 1 L₁, fun H₁ hH₁ => ?_⟩
    obtain ⟨L₂, hL₂⟩ := hL₁ H₁ hH₁
    refine ⟨max (2 * H₁) L₂, fun H₂ hH₂ => ?_⟩
    obtain ⟨L₃, hL₃⟩ := hL₂ H₂ hH₂
    refine ⟨max (H₂ + 1) L₃, fun H₃ hH₃ => ?_⟩
    obtain ⟨L₄, hL₄⟩ := hL₃ H₃ hH₃
    refine ⟨max (2 * H₃) L₄, fun H₄ hH₄ => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hL₄ H₄ hH₄
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 : 1 ≤ H₁ := le_trans (le_max_left 1 L₁) hH₁
    have h2 : 2 * H₁ ≤ H₂ := le_trans (le_max_left (2 * H₁) L₂) hH₂
    have h3 : 1 ≤ H₃ := by
      have : H₂ + 1 ≤ H₃ := le_trans (le_max_left (H₂ + 1) L₃) hH₃
      omega
    have h4 : 2 * H₃ ≤ H₄ := le_trans (le_max_left (2 * H₃) L₄) hH₄
    let F : ℕ → ℝ := fun c =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ)
    have hid := (hcol H₁ H₂ H₃ H₄ h1 h2 h3 h4).2 F
    change |(∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, F p / (p : ℝ)) /
        (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ)) -
      (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
        ((∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, F (q * p) / (p : ℝ)) /
          (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))) / (q : ℝ)) /
        (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (q : ℝ))| ≤ ε
    rw [hid]
    exact hN₀ N hN

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H4_R1
