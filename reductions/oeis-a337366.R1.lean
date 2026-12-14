import OMAStatements.S_oeis_a337366

/-!
A337366. It suffices to test products that are not cube multiples of earlier
eligible products. For these, scan only the smallest cube z³ ≤ N/3. Each
divisor d of the remainder gives a single square test, with no search over
the two other roots. The identity behind it is
  4(x³+y³) = (x+y)((x+y)² + 3(x-y)²).
The criterion is exact, including the boundary cases with zero roots.
-/

namespace OMA.R_oeis_a337366_R1

open OMA.S_oeis_a337366

def H1 : Prop := ∀ n : ℕ, n ≤ 48 → n ≠ 1 → ∃ x y z : ℕ, cp n = x^3 + y^3 + z^3

def H2 : Prop :=
  ∀ n : ℕ, 48 < n → (∀ i < n, i ≠ 1 → ∀ t : ℕ, cp n ≠ cp i * t^3) →
    ∃ z : ℕ, 3*z^3 ≤ cp n ∧ ∃ d ∈ (cp n-z^3).divisors,
      let q := (cp n-z^3) / d
      let w := Nat.sqrt ((4*q - d^2) / 3)
      w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q

theorem ordered_test {x y z : ℕ} (hy : y ≤ x) (hz : z ≤ y)
    (hp : 0 < x^3 + y^3 + z^3) :
  ∃ r : ℕ, 3*r^3 ≤ (x^3+y^3+z^3) ∧ ∃ d ∈ (x^3+y^3+z^3-r^3).divisors,
    let q := (x^3+y^3+z^3-r^3) / d
    let w := Nat.sqrt ((4*q - d^2) / 3)
    w + 2*r ≤ d ∧ d^2 + 3*w^2 = 4*q := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hy
  have hd : 0 < y+a+y := by
    by_contra! h
    obtain ⟨rfl, rfl, rfl⟩ : y = 0 ∧ a = 0 ∧ z = 0 := by omega
    contradiction
  have he : (y+a)^3 + y^3 = (y+a+y)*(y^2+y*a+a^2) := by ring
  refine ⟨z, ?_, y+a+y, ?_, ?_⟩
  · have h₁ := Nat.pow_le_pow_left hz 3
    have h₂ := Nat.pow_le_pow_left (show y ≤ y+a by omega) 3
    omega
  · rw [Nat.add_sub_cancel, he, Nat.mem_divisors]
    have ha : 0 < y+a := by omega
    exact ⟨dvd_mul_right _ _, by rw [← he]; positivity⟩
  · dsimp only
    rw [Nat.add_sub_cancel, he, Nat.mul_div_cancel_left _ hd]
    have eq : 4*(y^2+y*a+a^2) = (y+a+y)^2 + 3*a^2 := by ring
    rw [eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 3),
      show Nat.sqrt (a^2) = a by rw [sq, Nat.sqrt_eq]]
    exact ⟨by omega, rfl⟩

theorem test_iff {N : ℕ} (hp : 0 < N) :
  (∃ z : ℕ, 3*z^3 ≤ N ∧ ∃ d ∈ (N-z^3).divisors,
    let q := (N-z^3) / d
    let w := Nat.sqrt ((4*q - d^2) / 3)
    w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q) ↔
  ∃ x y z : ℕ, N = x^3 + y^3 + z^3 := by
  constructor
  · rintro ⟨z, hz, d, hd, ht⟩
    let q := (N-z^3) / d
    let w := Nat.sqrt ((4*q - d^2) / 3)
    obtain ⟨hw, he⟩ : w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q := ht
    have hq : d*q = N-z^3 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have par : d % 2 = w % 2 := by
      have h := congrArg (· % 2) he
      rw [Nat.add_mod, Nat.mul_mod 3, Nat.mul_mod 4, Nat.pow_mod, Nat.pow_mod w] at h
      have h₁ := Nat.mod_lt d (by decide : 0 < 2)
      have h₂ := Nat.mod_lt w (by decide : 0 < 2)
      interval_cases hd' : d % 2 <;> interval_cases hw' : w % 2 <;>
        simp at h ⊢
    let y := (d-w)/2
    have ed : d = w + 2*y := by unfold y; omega
    refine ⟨w+y, y, z, ?_⟩
    have eq : 4*((w+y)^3+y^3) = 4*(d*q) := by
      rw [show 4*(d*q) = d*(4*q) by ring, ← he, ed]
      ring
    omega
  · rintro ⟨x, y, z, rfl⟩
    have aux : ∀ a b c : ℕ, b ≤ a → 0 < a^3+b^3+c^3 →
      ∃ z : ℕ, 3*z^3 ≤ (a^3+b^3+c^3) ∧ ∃ d ∈ (a^3+b^3+c^3-z^3).divisors,
        let q := (a^3+b^3+c^3-z^3) / d
        let w := Nat.sqrt ((4*q - d^2) / 3)
        w + 2*z ≤ d ∧ d^2 + 3*w^2 = 4*q := by
      intro a b c h pos
      rcases le_total c b with h' | h'
      · exact ordered_test h h' pos
      rcases le_total c a with g | g
      · rw [add_right_comm]
        exact ordered_test g h' (by omega)
      rw [show a^3+b^3+c^3 = c^3+a^3+b^3 by ring]
      exact ordered_test g h (by omega)
    rcases le_total y x with h | h
    · exact aux x y z h hp
    rw [add_comm (x^3)]
    exact aux y x z h (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337366.main := by
  intro small large n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n ≤ 48
    · exact small n h hn
    by_cases e : ∃ i < n, i ≠ 1 ∧ ∃ t : ℕ, cp n = cp i * t^3
    · obtain ⟨i, hi, hi', t, ht⟩ := e
      obtain ⟨x,y,z,eq⟩ := ih i hi hi'
      exact ⟨x*t,y*t,z*t, by rw [ht, eq]; ring⟩
    push Not at e
    have ht := large n (by omega) e
    by_cases hp : 0 < cp n
    · exact (test_iff hp).mp ht
    exact ⟨0,0,0,by simp [Nat.eq_zero_of_not_pos hp]⟩

end OMA.R_oeis_a337366_R1
