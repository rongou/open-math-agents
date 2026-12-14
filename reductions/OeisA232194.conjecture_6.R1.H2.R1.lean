import OMAReductions.R_OeisA232194_conjecture_6_R1

/-!
# A prime-square relaxation of Sun's prime representation conjecture

Choose three distinct positive offsets with prime complementary summands. Allow
their quadratic values to be primes or squares of primes. The Pell equation for
a fixed coefficient has at most two positive denominators in the relevant range,
so one of the three quadratic values must be prime.
-/

namespace OMA.R_OeisA232194_conjecture_6_R1_H2_R1

/-- Find three candidates when prime squares are also allowed. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ u v w : ℕ, 0 < u ∧ u < v ∧ v < w ∧ w < n ∧
    ∀ q ∈ ({u, v, w} : Finset ℕ), (n - q).Prime ∧
      ((n * q ^ 2 + 1).Prime ∨ ∃ r : ℕ, r.Prime ∧ n * q ^ 2 + 1 = r ^ 2)

/-- No three positive denominators up to n can give squares. -/
def H2 : Prop :=
  ∀ n u v w : ℕ, 0 < u → u < v → v < w → w ≤ n →
    ¬ (IsSquare (n * u ^ 2 + 1) ∧ IsSquare (n * v ^ 2 + 1) ∧ IsSquare (n * w ^ 2 + 1))

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_6_R1.H2 := by
  intro candidates squareBound n hn
  obtain ⟨u, v, w, hu, huv, hvw, hwn, good⟩ := candidates n hn
  by_contra missing
  have square (q : ℕ) (hq : q ∈ ({u, v, w} : Finset ℕ)) (hqpos : 0 < q) (hqn : q ≤ n) :
      IsSquare (n * q ^ 2 + 1) := by
    obtain ⟨hp, hvalue⟩ := good q hq
    rcases hvalue with prime | ⟨r, _, hr⟩
    · exact (missing ⟨n - q, q, hqpos, Nat.sub_add_cancel hqn, hp, prime⟩).elim
    · exact ⟨r, by simpa only [pow_two] using hr⟩
  exact squareBound n u v w hu huv hvw hwn.le
    ⟨square u (by simp) hu (by omega), square v (by simp) (by omega) (by omega),
      square w (by simp) (by omega) hwn.le⟩

end OMA.R_OeisA232194_conjecture_6_R1_H2_R1
