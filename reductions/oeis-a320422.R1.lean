import OMAStatements.S_oeis_a320422

/-! Thomas Young's polygon formula follows from an Euler count and an incidence
census. The census counts only intersections of at least three chords. -/

namespace OMA.R_oeis_a320422_R1

open OMA.S_oeis_a320422

open Classical in
/-- Euler's face formula with the crossing-pair count from cyclic endpoint order.
Here f(d) counts interior points incident with exactly d legal chords. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → let n := 2 * k + 1
  ∀ f : ℕ → ℤ, (∀ d : ℕ, 3 ≤ d → ({z ∈ gonInterior n | (((Finset.range n).product (Finset.range n)).filter fun ij =>
        ij.1 ≠ ij.2 ∧ ij.1 ≠ (ij.2 + 1) % n ∧
          z ∈ segment ℝ (vertex n ij.1) (edgeMidpoint n ij.2)).card = d}.ncard : ℤ) = f d) →
    6 * (a n : ℤ) + 3 * (∑ d ∈ Finset.Icc (3 : ℕ) (n ^ 2 + 3),
      ((d : ℤ) - 1) * ((d : ℤ) - 2) * f d) =
        6 * (1 + (n : ℤ) * (n - 2)) + (n : ℤ) ^ 2 * (n - 1) * (n - 2)

open Classical in
/-- All higher incidences come from the center or a mirror pair on an axis. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → let n := 2 * k + 1
  ∀ d : ℕ, 3 ≤ d → ({z ∈ gonInterior n | (((Finset.range n).product (Finset.range n)).filter fun ij =>
        ij.1 ≠ ij.2 ∧ ij.1 ≠ (ij.2 + 1) % n ∧
          z ∈ segment ℝ (vertex n ij.1) (edgeMidpoint n ij.2)).card = d}.ncard : ℤ) =
    (if d = n then 1 else 0) +
      (if d = 3 then (n : ℤ) * k * ((k : ℤ) - 1) else 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a320422.main := by
  intro h₁ h₂ k hk
  let n := 2 * k + 1
  have hn : n ∈ Finset.Icc 3 (n ^ 2 + 3) := by
    apply Finset.mem_Icc.mpr
    constructor
    · dsimp [n]; omega
    · nlinarith only [Nat.le_mul_self n]
  have hthree : 3 ∈ Finset.Icc 3 (n ^ 2 + 3) := by simp
  let f (d : ℕ) : ℤ := (if d = n then 1 else 0) +
    (if d = 3 then (n : ℤ) * k * ((k : ℤ) - 1) else 0)
  let w (d : ℕ) : ℤ := ((d : ℤ) - 1) * ((d : ℤ) - 2)
  have he := h₁ k hk f (h₂ k hk)
  have hl : ∑ d ∈ Finset.Icc (3 : ℕ) (n ^ 2 + 3), w d * f d =
      w n + w 3 * ((n : ℤ) * k * ((k : ℤ) - 1)) := by
    simp [f, mul_add, mul_ite, Finset.sum_add_distrib, hn, hthree]
  change 6 * (a n : ℤ) + 3 * (∑ d ∈ Finset.Icc (3 : ℕ) (n ^ 2 + 3), w d * f d) = _ at he
  rw [hl] at he
  have hpos : 3 * k ≤ 4 * k ^ 2 := by nlinarith [Nat.le_mul_self k]
  have hresult : 3 * a (2 * k + 1) = k * (2 * k + 1) * (4 * k ^ 2 - 3 * k + 5) := by
    zify [hpos]
    dsimp [w, n] at he
    nlinarith only [he]
  omega

end OMA.R_oeis_a320422_R1
