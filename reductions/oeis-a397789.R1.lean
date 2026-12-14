import OMAStatements.S_oeis_a397789

/-!
# oeis-a397789.R1: a prime cube strictly between `m ^ 2` and `m ^ 2 + g ^ 2`

The target says that for consecutive primes `p₁ < p₂` and a prime `q`, never
`(p₁ + p₂) ^ 2 < 4 * q ^ 3 < 2 * (p₁ ^ 2 + p₂ ^ 2)`.
Since `2 * (p₁ ^ 2 + p₂ ^ 2) = (p₁ + p₂) ^ 2 + (p₂ - p₁) ^ 2`, the window has width the
squared gap. For `p₁ = 2` the only pair is `(2, 3)`, where the window `(25, 26)` holds no
integer. Otherwise both primes are odd: with midpoint `m = p₁ + g` and half-gap `g`
(`p₂ = p₁ + 2 * g`) the condition reads `m ^ 2 < q ^ 3 < m ^ 2 + g ^ 2`, a prime cube
lying within `g ^ 2` above a square (a Hall-type question, as prime gaps are small).

* `H1`: consecutive primes are `(2, 3)` or both odd with an even gap (provable).
* `H2`: for consecutive odd primes `p₁ < p₁ + 2 * g`, no prime `q` has
  `(p₁ + g) ^ 2 < q ^ 3 < (p₁ + g) ^ 2 + g ^ 2` (the open core).
-/

namespace OMA.R_oeis_a397789_R1

/-- Consecutive primes are `2, 3`, or both odd with an even gap. -/
def H1 : Prop :=
  ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ →
    (¬ ∃ p : ℕ, p.Prime ∧ p₁ < p ∧ p < p₂) →
    (p₁ = 2 ∧ p₂ = 3) ∨ (p₁ % 2 = 1 ∧ ∃ g : ℕ, 0 < g ∧ p₂ = p₁ + 2 * g)

/-- No prime cube lies strictly between the squared midpoint `m ^ 2` of two consecutive odd
primes and `m ^ 2 + g ^ 2`, where `g` is half their gap. -/
def H2 : Prop :=
  ∀ p₁ g q : ℕ, p₁.Prime → (p₁ + 2 * g).Prime → q.Prime → p₁ % 2 = 1 → 0 < g →
    (¬ ∃ p : ℕ, p.Prime ∧ p₁ < p ∧ p < p₁ + 2 * g) →
    ¬ ((p₁ + g) ^ 2 < q ^ 3 ∧ q ^ 3 < (p₁ + g) ^ 2 + g ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397789.main := by
  intro h1 h2 p₁ p₂ q hp₁ hp₂ hq hlt hcons hwin
  obtain ⟨hA, hB⟩ := hwin
  rcases h1 p₁ p₂ hp₁ hp₂ hlt hcons with ⟨rfl, rfl⟩ | ⟨hodd, g, hg, rfl⟩
  · generalize q ^ 3 = Q at hA hB
    norm_num at hA hB <;> omega
  · have e1 : (p₁ + (p₁ + 2 * g)) ^ 2 = 4 * (p₁ + g) ^ 2 := by ring
    have e2 : p₁ ^ 2 + (p₁ + 2 * g) ^ 2 = 2 * ((p₁ + g) ^ 2 + g ^ 2) := by ring
    rw [e1] at hA
    rw [e2] at hB
    apply h2 p₁ g q hp₁ hp₂ hq hodd hg hcons
    generalize q ^ 3 = Q at hA hB ⊢
    generalize (p₁ + g) ^ 2 = M at hA hB ⊢
    generalize g ^ 2 = G at hB ⊢
    constructor <;> omega

end OMA.R_oeis_a397789_R1
