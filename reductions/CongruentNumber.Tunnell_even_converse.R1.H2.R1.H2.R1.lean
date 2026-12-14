import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Reduction R1 of `CongruentNumber.Tunnell_even_converse.R1.H2.R1.H2`

Decomposes the even-twist positive-`finrank` weak BSD implication (`H2` of
`CongruentNumber.Tunnell_even_converse.R1.H2.R1`) into three clean pieces:
* `H1`: arithmetic odd-squarefree factorization (`n = 2 * m` with `Odd m`, `Squarefree m`,
  `65 ≤ m`) together with the finite-rank non-torsion criterion (`Module.rank ℤ G < ℵ₀` plus a
  point of infinite order implies `1 ≤ Module.finrank ℤ G`);
* `H2`: Mordell–Weil finite rank (`Module.rank ℤ E_{2m}.Point < ℵ₀`) for odd squarefree `m ≥ 65`;
* `H3`: existence of a rational point of infinite order on `E_{2m}` from analytic vanishing
  `meromorphicOrderAt L 1 ≥ 1` for odd squarefree `m ≥ 65`.
-/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1

/-- Odd-squarefree factorization `n = 2 * m` (`65 ≤ m`) for even squarefree `n ≥ 127`, paired with
the finite-rank non-torsion criterion `Module.rank ℤ G < ℵ₀ → (∃ non-torsion) → 1 ≤ finrank ℤ G`. -/
def H1 : Prop :=
  (∀ n : ℕ, 127 ≤ n → Squarefree n → Even n →
    ∃ m : ℕ, n = 2 * m ∧ Odd m ∧ Squarefree m ∧ 65 ≤ m) ∧
  (∀ (G : Type) [AddCommGroup G],
    Module.rank ℤ G < Cardinal.aleph0 →
    (∃ P : G, ∀ k : ℤ, k ≠ 0 → k • P ≠ 0) →
    1 ≤ Module.finrank ℤ G)

/-- Mordell–Weil finite rank for the even congruent-number curves `y² = x³ - (2m)² x` with odd
squarefree `m ≥ 65`. -/
def H2 : Prop :=
  ∀ m : ℕ, 65 ≤ m → Squarefree m → Odd m →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(((2 * m : ℕ) : ℚ) ^ 2), 0⟩
    Module.rank ℤ E.Point < Cardinal.aleph0

/-- Analytic rank at least `1` yields a rational point of infinite order on the even
congruent-number curve `y² = x³ - (2m)² x` for odd squarefree `m ≥ 65`. -/
def H3 : Prop :=
  ∀ m : ℕ, 65 ≤ m → Squarefree m → Odd m →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(((2 * m : ℕ) : ℚ) ^ 2), 0⟩
    (∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1) →
    ∃ P : E.Point, ∀ k : ℤ, k ≠ 0 → k • P ≠ 0

theorem main : H1 → H2 → H3 →
    OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1.H2 := by
  rintro ⟨hfact, hrank⟩ hmw hpt n hn hsq heven
  dsimp only
  intro hL
  obtain ⟨m, rfl, hodd, hsqm, hm65⟩ := hfact n hn hsq heven
  exact hrank _ (hmw m hm65 hsqm hodd) (hpt m hm65 hsqm hodd hL)

end OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1
