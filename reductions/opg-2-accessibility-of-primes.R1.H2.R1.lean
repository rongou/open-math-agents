import OMAReductions.R_opg_2_accessibility_of_primes_R1
import Mathlib

/-!
2-Accessibility of Primes (`OMA.R_opg_2_accessibility_of_primes_R1.H2`):
5-prime Fejér kernel for `1 / 5 ≤ ε`, discretization to `1 / n`, and finite-vs-asymptotic split.

-- Credit: @dk8827, @julianibarz

Proves `OMA.R_opg_2_accessibility_of_primes_R1.H2` unconditionally for all `1 / 5 ≤ ε` via the
5-prime Fejér kernel `F = {5, 11, 17, 23, 29}` (`p + 1 = 6 * {1, 2, 3, 4, 5}`) with weights
`w = (5, 4, 3, 2, 1) / 15`, discretizes uncountable `0 < ε < 1 / 5` to countable reciprocal
integers `1 / (n : ℝ)` (`6 ≤ n`), and splits into the finite trigonometric LP regime `6 ≤ n ≤ 100`
(`H1`, 95 concrete instances) and the asymptotic Kamae–Mendès France / Ruzsa regime `100 < n` (`H2`).
-/

namespace OMA.R_opg_2_accessibility_of_primes_R1_H2_R1

private lemma fejer_five_nonneg (x : ℝ) :
    0 ≤ 6 + 10 * Real.cos x + 8 * Real.cos (2 * x) + 6 * Real.cos (3 * x) +
      4 * Real.cos (4 * x) + 2 * Real.cos (5 * x) := by
  let c : ℝ := Real.cos x
  let s : ℝ := Real.sin x
  have hs_sq : s ^ 2 = 1 - c ^ 2 := by
    dsimp only [c, s]
    linarith [Real.cos_sq_add_sin_sq x]
  have hc2 : Real.cos (2 * x) = 2 * c ^ 2 - 1 := by
    rw [show 2 * x = x + x by ring, Real.cos_add]
    calc Real.cos x * Real.cos x - Real.sin x * Real.sin x
        = c ^ 2 - s ^ 2 := by dsimp only [c, s]; ring
      _ = c ^ 2 - (1 - c ^ 2) := by rw [hs_sq]
      _ = 2 * c ^ 2 - 1 := by ring
  have hs2 : Real.sin (2 * x) = s * (2 * c) := by
    rw [show 2 * x = x + x by ring, Real.sin_add]
    dsimp only [c, s]
    ring
  have hc3 : Real.cos (3 * x) = 4 * c ^ 3 - 3 * c := by
    rw [show 3 * x = x + 2 * x by ring, Real.cos_add, hc2, hs2]
    calc Real.cos x * (2 * c ^ 2 - 1) - Real.sin x * (s * (2 * c))
        = c * (2 * c ^ 2 - 1) - s ^ 2 * (2 * c) := by dsimp only [c, s]; ring
      _ = c * (2 * c ^ 2 - 1) - (1 - c ^ 2) * (2 * c) := by rw [hs_sq]
      _ = 4 * c ^ 3 - 3 * c := by ring
  have hs3 : Real.sin (3 * x) = s * (4 * c ^ 2 - 1) := by
    rw [show 3 * x = x + 2 * x by ring, Real.sin_add, hc2, hs2]
    dsimp only [c, s]
    ring
  have hc4 : Real.cos (4 * x) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    rw [show 4 * x = x + 3 * x by ring, Real.cos_add, hc3, hs3]
    calc Real.cos x * (4 * c ^ 3 - 3 * c) - Real.sin x * (s * (4 * c ^ 2 - 1))
        = c * (4 * c ^ 3 - 3 * c) - s ^ 2 * (4 * c ^ 2 - 1) := by dsimp only [c, s]; ring
      _ = c * (4 * c ^ 3 - 3 * c) - (1 - c ^ 2) * (4 * c ^ 2 - 1) := by rw [hs_sq]
      _ = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by ring
  have hs4 : Real.sin (4 * x) = s * (8 * c ^ 3 - 4 * c) := by
    rw [show 4 * x = x + 3 * x by ring, Real.sin_add, hc3, hs3]
    dsimp only [c, s]
    ring
  have hc5 : Real.cos (5 * x) = 16 * c ^ 5 - 20 * c ^ 3 + 5 * c := by
    rw [show 5 * x = x + 4 * x by ring, Real.cos_add, hc4, hs4]
    calc Real.cos x * (8 * c ^ 4 - 8 * c ^ 2 + 1) - Real.sin x * (s * (8 * c ^ 3 - 4 * c))
        = c * (8 * c ^ 4 - 8 * c ^ 2 + 1) - s ^ 2 * (8 * c ^ 3 - 4 * c) := by
            dsimp only [c, s]; ring
      _ = c * (8 * c ^ 4 - 8 * c ^ 2 + 1) - (1 - c ^ 2) * (8 * c ^ 3 - 4 * c) := by rw [hs_sq]
      _ = 16 * c ^ 5 - 20 * c ^ 3 + 5 * c := by ring
  have hs5 : Real.sin (5 * x) = s * (16 * c ^ 4 - 12 * c ^ 2 + 1) := by
    rw [show 5 * x = x + 4 * x by ring, Real.sin_add, hc4, hs4]
    dsimp only [c, s]
    ring
  have hfejer :
      6 + 10 * Real.cos x + 8 * Real.cos (2 * x) + 6 * Real.cos (3 * x) +
        4 * Real.cos (4 * x) + 2 * Real.cos (5 * x) =
      (1 + c + Real.cos (2 * x) + Real.cos (3 * x) + Real.cos (4 * x) + Real.cos (5 * x)) ^ 2 +
        (s + Real.sin (2 * x) + Real.sin (3 * x) + Real.sin (4 * x) + Real.sin (5 * x)) ^ 2 := by
    rw [hc2, hc3, hc4, hc5, hs2, hs3, hs4, hs5]
    dsimp only [c]
    calc 6 + 10 * Real.cos x + 8 * (2 * Real.cos x ^ 2 - 1) +
          6 * (4 * Real.cos x ^ 3 - 3 * Real.cos x) +
          4 * (8 * Real.cos x ^ 4 - 8 * Real.cos x ^ 2 + 1) +
          2 * (16 * Real.cos x ^ 5 - 20 * Real.cos x ^ 3 + 5 * Real.cos x)
        = (1 + Real.cos x + (2 * Real.cos x ^ 2 - 1) + (4 * Real.cos x ^ 3 - 3 * Real.cos x) +
            (8 * Real.cos x ^ 4 - 8 * Real.cos x ^ 2 + 1) +
            (16 * Real.cos x ^ 5 - 20 * Real.cos x ^ 3 + 5 * Real.cos x)) ^ 2 +
          (1 - Real.cos x ^ 2) *
            (1 + 2 * Real.cos x + (4 * Real.cos x ^ 2 - 1) +
              (8 * Real.cos x ^ 3 - 4 * Real.cos x) +
              (16 * Real.cos x ^ 4 - 12 * Real.cos x ^ 2 + 1)) ^ 2 := by ring
      _ = (1 + Real.cos x + (2 * Real.cos x ^ 2 - 1) + (4 * Real.cos x ^ 3 - 3 * Real.cos x) +
            (8 * Real.cos x ^ 4 - 8 * Real.cos x ^ 2 + 1) +
            (16 * Real.cos x ^ 5 - 20 * Real.cos x ^ 3 + 5 * Real.cos x)) ^ 2 +
          s ^ 2 *
            (1 + 2 * Real.cos x + (4 * Real.cos x ^ 2 - 1) +
              (8 * Real.cos x ^ 3 - 4 * Real.cos x) +
              (16 * Real.cos x ^ 4 - 12 * Real.cos x ^ 2 + 1)) ^ 2 := by
          rw [← hs_sq]
      _ = _ := by ring
  rw [hfejer]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma sum_five_primes (f : ℕ → ℝ) :
    ∑ p ∈ ({5, 11, 17, 23, 29} : Finset ℕ), f p =
      f 5 + f 11 + f 17 + f 23 + f 29 := by
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma large_eps_five_primes {ε : ℝ} (hε : 1 / 5 ≤ ε) :
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, -ε ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p + 1 : ℕ) : ℝ) * θ) := by
  let F : Finset ℕ := {5, 11, 17, 23, 29}
  let w : ℕ → ℝ := fun p =>
    if p = 5 then 5 / 15
    else if p = 11 then 4 / 15
    else if p = 17 then 3 / 15
    else if p = 23 then 2 / 15
    else if p = 29 then 1 / 15
    else 0
  refine ⟨F, w, ?_, ?_, ?_⟩
  · intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · dsimp only [F]
    rw [sum_five_primes]
    dsimp only [w]
    norm_num
  · intro θ
    dsimp only [F]
    rw [sum_five_primes]
    let x : ℝ := 12 * Real.pi * θ
    have hx1 : 2 * Real.pi * ((5 + 1 : ℕ) : ℝ) * θ = x := by dsimp only [x]; push_cast; ring
    have hx2 : 2 * Real.pi * ((11 + 1 : ℕ) : ℝ) * θ = 2 * x := by dsimp only [x]; push_cast; ring
    have hx3 : 2 * Real.pi * ((17 + 1 : ℕ) : ℝ) * θ = 3 * x := by dsimp only [x]; push_cast; ring
    have hx4 : 2 * Real.pi * ((23 + 1 : ℕ) : ℝ) * θ = 4 * x := by dsimp only [x]; push_cast; ring
    have hx5 : 2 * Real.pi * ((29 + 1 : ℕ) : ℝ) * θ = 5 * x := by dsimp only [x]; push_cast; ring
    have hw5 : w 5 = 5 / 15 := by dsimp only [w]; norm_num
    have hw11 : w 11 = 4 / 15 := by dsimp only [w]; norm_num
    have hw17 : w 17 = 3 / 15 := by dsimp only [w]; norm_num
    have hw23 : w 23 = 2 / 15 := by dsimp only [w]; norm_num
    have hw29 : w 29 = 1 / 15 := by dsimp only [w]; norm_num
    rw [hx1, hx2, hx3, hx4, hx5, hw5, hw11, hw17, hw23, hw29]
    have hfej := fejer_five_nonneg x
    linarith

/-- Shifted-prime `p + 1` non-negative cosine polynomial property at discrete reciprocal thresholds `1 / n` for `6 ≤ n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 100 →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, -(1 / (n : ℝ)) ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p + 1 : ℕ) : ℝ) * θ)

/-- Kamae–Mendès France (1978) / Ruzsa (1984) shifted-prime `p + 1` cosine polynomial property at discrete reciprocal thresholds `1 / n` for `100 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, -(1 / (n : ℝ)) ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p + 1 : ℕ) : ℝ) * θ)

theorem main : H1 → H2 → OMA.R_opg_2_accessibility_of_primes_R1.H2 := by
  intro h1 h2 ε hε_pos
  rcases le_or_gt (1 / 5 : ℝ) ε with hε_ge | hε_lt
  · exact large_eps_five_primes hε_ge
  · let n : ℕ := ⌈1 / ε⌉₊
    have h_le_n : 1 / ε ≤ (n : ℝ) := Nat.le_ceil (1 / ε)
    have h1_le_nε : 1 ≤ (n : ℝ) * ε := by
      have hmul := mul_le_mul_of_nonneg_right h_le_n hε_pos.le
      rwa [div_mul_cancel₀ 1 hε_pos.ne'] at hmul
    have h5_lt_n_real : (5 : ℝ) < (n : ℝ) := by
      nlinarith
    have h5_lt_n : 5 < n := by
      exact_mod_cast h5_lt_n_real
    have h6 : 6 ≤ n := by omega
    have hrec_le : 1 / (n : ℝ) ≤ ε := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      calc 1 / (n : ℝ) ≤ ((n : ℝ) * ε) / (n : ℝ) :=
            div_le_div_of_nonneg_right h1_le_nε hn_pos.le
        _ = ε := by field_simp [hn_ne]
    rcases le_or_gt n 100 with hn100 | hn100
    · obtain ⟨F, w, hF, hw, hcos⟩ := h1 n h6 hn100
      exact ⟨F, w, hF, hw, fun θ => (neg_le_neg hrec_le).trans (hcos θ)⟩
    · obtain ⟨F, w, hF, hw, hcos⟩ := h2 n hn100
      exact ⟨F, w, hF, hw, fun θ => (neg_le_neg hrec_le).trans (hcos θ)⟩

end OMA.R_opg_2_accessibility_of_primes_R1_H2_R1
