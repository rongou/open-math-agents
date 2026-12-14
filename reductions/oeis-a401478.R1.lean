import OMAStatements.S_oeis_a401478

/-!
The A401478 conjecture follows from a mixed-power local-to-global theorem.
Replacing arbitrary 6-full summands with six sixth powers and one seventh power
gives a fixed polynomial for the congruence and integer representation steps.
This follows the reduction strategy of A401477.R1 in PR #127081.
-/

-- Credit: @Orion258

namespace OMA.R_oeis_a401478_R1

open OMA.S_oeis_a401478

private lemma full_of_power {x k : ℕ} (hk : 6 ≤ k) (hx : 0 < x ^ k) :
    IsFull 6 (x ^ k) :=
  ⟨hx, fun _ hp hd => pow_dvd_pow_of_dvd_of_le (hp.dvd_of_dvd_pow hd) hk⟩

private lemma sum_without_zeros (l : List ℕ) : (l.filter (· != 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x = 0 <;> simp [hx, ih]

/-- The mixed-power sum represents every residue modulo every prime power. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → ∀ k : ℕ, ∃ a b c d e f g : ℕ,
    Nat.ModEq (p ^ k) (a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 + g ^ 7) n

/-- Every sufficiently large locally soluble value has a nonnegative integer representation. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ a b c d e f g : ℕ,
      Nat.ModEq (p ^ k) (a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 + g ^ 7) n) →
    ∃ a b c d e f g : ℕ, a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 + g ^ 7 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401478.main := by
  intro hlocal hglobal
  obtain ⟨N, hN⟩ := hglobal
  apply (Set.finite_lt_nat N).subset
  intro n hn
  change n < N
  by_contra! hlarge
  obtain ⟨a, b, c, d, e, f, g, hsum⟩ := hN n hlarge (hlocal n)
  let powers : List ℕ := [a ^ 6, b ^ 6, c ^ 6, d ^ 6, e ^ 6, f ^ 6, g ^ 7]
  refine hn ⟨powers.filter (· != 0), (List.length_filter_le _ _).trans (by rfl), ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, hnz⟩ := List.mem_filter.mp hx
    have hpos : 0 < x := Nat.pos_of_ne_zero (by simpa using hnz)
    simp only [powers, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact full_of_power (by decide) hpos
  · rw [sum_without_zeros]
    simpa [powers, Nat.add_assoc] using hsum

end OMA.R_oeis_a401478_R1
