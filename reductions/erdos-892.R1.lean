import OMAStatements.S_erdos_892

-- Credit: @JohannesDav
namespace OMA.R_erdos_892_R1

open OMA.S_erdos_892

/-- Replace the input by a squarefree sequence while preserving the gcd
condition and controlling each term. A construction uses a thin set P of
prime labels. Put all P-factors and all repeated prime powers of b into d,
leaving a squarefree cofactor m coprime to every label. Encode b as m*q(d)
for distinct labels q(d) bounded by a constant times d. Equality of a gcd
with a third image forces all three labels to coincide. Sorting the images
gives the required sequence. -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoNontrivialGcd b →
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 0 < s n) ∧ NoNontrivialGcd s ∧
      (∀ n, Squarefree (s n)) ∧ ∃ C > (0 : ℝ), ∀ n, (s n : ℝ) ≤ C * (b n : ℝ)

/-- Primitive domination for squarefree inputs, where divisibility is inclusion
of prime supports and gcd is their intersection. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, StrictMono s → (∀ n, 0 < s n) → NoNontrivialGcd s →
    (∀ n, Squarefree (s n)) →
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧ Primitive a ∧
      ∃ D > (0 : ℝ), ∀ n, (a n : ℝ) ≤ D * (s n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_892.main := by
  intro replaceInput solveSquarefree b hb hpos hgcd
  obtain ⟨s, hs, hspos, hsgcd, hsq, C, hC, hCs⟩ := replaceInput b hb hpos hgcd
  obtain ⟨a, ha, hapos, haprim, D, hD, hDa⟩ := solveSquarefree s hs hspos hsgcd hsq
  refine ⟨a, ha, hapos, haprim, D * C, mul_pos hD hC, ?_⟩
  intro n
  calc
    (a n : ℝ) ≤ D * (s n : ℝ) := hDa n
    _ ≤ D * (C * (b n : ℝ)) := mul_le_mul_of_nonneg_left (hCs n) hD.le
    _ = (D * C) * (b n : ℝ) := (mul_assoc _ _ _).symm

end OMA.R_erdos_892_R1
