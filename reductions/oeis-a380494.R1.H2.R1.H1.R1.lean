import OMAReductions.R_oeis_a380494_R1_H2_R1

-- Reduction oeis-a380494.R1.H2.R1.H1.R1 of step oeis-a380494.R1.H2.R1.H1
-- Credit: @charlesbreeze

namespace OMA.R_oeis_a380494_R1_H2_R1_H1_R1

open OMA.S_oeis_a380494

/-- The explicit witness indices for the primes through 19. -/
def H1 : Prop :=
  let t : ℕ → ℕ := fun p =>
    if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else
    if p = 7 then 6 else if p = 11 then 19 else if p = 13 then 27 else
    if p = 17 then 51 else if p = 19 then 66 else 0
  (∀ p, p ≤ 19 → p.Prime → a (t p + 1) = p) ∧
  (∀ p q, p.Prime → q.Prime → p < q → q ≤ 19 → t p < t q)

/-- The remaining primes, with the cross-ordering against the fixed small table. -/
def H2 : Prop :=
  let lo : ℕ → ℕ := fun p =>
    if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else
    if p = 7 then 6 else if p = 11 then 19 else if p = 13 then 27 else
    if p = 17 then 51 else if p = 19 then 66 else 0
  ∃ hi : ℕ → ℕ,
    (∀ p, 19 < p → p ≤ 113 → p.Prime → a (hi p + 1) = p) ∧
    (∀ p q, p.Prime → q.Prime → p < q → 19 < p → q ≤ 113 → hi p < hi q) ∧
    (∀ p q, p.Prime → q.Prime → p < q → p ≤ 19 → 19 < q → q ≤ 113 →
      lo p < hi q)

theorem main : H1 → H2 → OMA.R_oeis_a380494_R1_H2_R1.H1 := by
  intro hlow hrest
  dsimp [H1] at hlow
  dsimp [H2] at hrest
  obtain ⟨hloOcc, hloOrder⟩ := hlow
  obtain ⟨hi, hhiOcc, hhiOrder, hcross⟩ := hrest
  let lo : ℕ → ℕ := fun p =>
    if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 4 else
    if p = 7 then 6 else if p = 11 then 19 else if p = 13 then 27 else
    if p = 17 then 51 else if p = 19 then 66 else 0
  refine ⟨fun p => if p ≤ 19 then lo p else hi p, ?_, ?_⟩
  · intro p hp hprime
    by_cases hp19 : p ≤ 19
    · simpa [hp19, lo] using hloOcc p hp19 hprime
    · have hpgt : 19 < p := by omega
      simpa [hp19] using hhiOcc p hpgt hp hprime
  · intro p q hp hq hpq hq113
    by_cases hp19 : p ≤ 19
    · by_cases hq19 : q ≤ 19
      · simpa [hp19, hq19, lo] using hloOrder p q hp hq hpq hq19
      · have hqgt : 19 < q := by omega
        simpa [hp19, hq19, lo] using hcross p q hp hq hpq hp19 hqgt hq113
    · have hqgt : 19 < q := by omega
      have hq19 : ¬ q ≤ 19 := by omega
      simpa [hp19, hq19] using hhiOrder p q hp hq hpq (by omega) hq113

end OMA.R_oeis_a380494_R1_H2_R1_H1_R1
