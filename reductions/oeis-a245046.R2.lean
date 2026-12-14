import OMAStatements.S_oeis_a245046

/-!
# Fibonacci products and integral points on elliptic curves

Credit: @mdunn416

Fix a positive n and one Fibonacci factor a = F(i). Write c = F(n)².
The other factor F(j) satisfies L(j)² = 5F(j)² + 4ε for ε = (-1)^j.
If k²+c = aF(j), put X = 5k² and Y = 5kaL(j). These are integral coordinates on

    Y² = X³ + 10c X² + (25c² + 20εa²) X.

For a > 0 each sign gives a nonsingular cubic. Siegel's integral-point
finiteness theorem therefore gives finitely many k for each fixed factor.
The reduction proves this implication in Lean. The remaining problem-specific
hypothesis asks for a bound, depending on n, on an index of one factor in a
representation of each non-Fibonacci solution. The second hypothesis is the
indicated special case of Siegel's theorem.

Sources: https://oeis.org/A245046 and J. H. Silverman, The Arithmetic of
Elliptic Curves, second edition, Chapter IX, Theorem 3.1.
-/

namespace OMA.R_oeis_a245046_R2

open OMA.S_oeis_a245046

/-- Every solution has a representation with one factor index bounded in terms of n. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ M : ℕ, ∀ k ∈ solutions n,
  ∃ i ≤ M, ∃ j : ℕ, Nat.fib i ≠ Nat.fib j ∧
    k^2 + (Nat.fib n)^2 = Nat.fib i * Nat.fib j

/-- Siegel finiteness for the x-coordinates of integral points on
y² = x³ + A x² + B x. The hypotheses say that the cubic has no repeated root. -/
def H2 : Prop := ∀ A B : ℤ, B ≠ 0 → A^2 ≠ 4*B →
  {x : ℤ | ∃ y : ℤ, y^2 = x^3 + A*x^2 + B*x}.Finite

/-- The Fibonacci-Lucas identity written using Fibonacci numbers alone. -/
private theorem lucas_identity (j : ℕ) :
    (2*(Nat.fib (j+1) : ℤ) - (Nat.fib j : ℤ))^2 - 5*(Nat.fib j : ℤ)^2 =
      4*(-1 : ℤ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    change (2*(Nat.fib (j+2) : ℤ) - (Nat.fib (j+1) : ℤ))^2 -
      5*(Nat.fib (j+1) : ℤ)^2 = 4*(-1 : ℤ)^(j+1)
    rw [Nat.fib_add_two, pow_succ (-1 : ℤ) j]
    push_cast
    linear_combination -ih

private theorem five_not_ratio {a c : ℤ} (hc : 0 < c) : 5*c^2 ≠ 4*a^2 := by
  intro h
  have hq : (5 : ℚ)*(c : ℚ)^2 = 4*(a : ℚ)^2 := by exact_mod_cast h
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs : IsSquare (5 : ℚ) := by
    refine ⟨2*(a : ℚ)/c, ?_⟩
    field_simp [hcq]
    nlinarith only [hq]
  exact (by decide : Nat.Prime 5).not_isSquare (Rat.isSquare_natCast_iff.mp hs)

private theorem signs_nonsingular {a c e : ℤ} (ha : 0 < a) (hc : 0 < c)
    (he : e = 1 ∨ e = -1) :
    25*c^2+20*e*a^2 ≠ 0 ∧ (10*c)^2 ≠ 4*(25*c^2+20*e*a^2) := by
  have ha2 : 0 < a^2 := by positivity
  have hc2 : 0 < c^2 := by positivity
  have hne := five_not_ratio (a := a) hc
  rcases he with rfl | rfl <;> constructor <;> intro h <;> first
    | apply hne; nlinarith only [h]
    | nlinarith only [h, ha2, hc2]

/-- The algebraic map from a Fibonacci product to an integral cubic point. -/
private theorem point_of_product {k a c : ℤ} {j : ℕ}
    (heq : k^2+c = a*(Nat.fib j : ℤ)) :
    ∃ y : ℤ, y^2 = (5*k^2)^3 + 10*c*(5*k^2)^2 +
      (25*c^2 + 20*(-1 : ℤ)^j*a^2)*(5*k^2) := by
  let L : ℤ := 2*(Nat.fib (j+1) : ℤ) - (Nat.fib j : ℤ)
  have hL : L^2 - 5*(Nat.fib j : ℤ)^2 = 4*(-1 : ℤ)^j := lucas_identity j
  refine ⟨5*k*a*L, ?_⟩
  calc
    _ = 25*k^2*(5*(a*(Nat.fib j : ℤ))^2 + 4*(-1 : ℤ)^j*a^2) := by
      linear_combination 25*k^2*a^2*hL
    _ = _ := by rw [← heq]; ring

/-- For fixed n and i, Siegel finiteness applies even if k is allowed to be Fibonacci. -/
theorem fixed_factor_finite (siegel : H2) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    {k : ℕ | ∃ j : ℕ, k^2 + (Nat.fib n)^2 = Nat.fib i * Nat.fib j}.Finite := by
  let a : ℤ := Nat.fib i
  let c : ℤ := (Nat.fib n : ℤ)^2
  have hf := Nat.fib_pos.mpr hn
  have hc : 0 < c := by dsimp [c]; positivity
  by_cases hz : Nat.fib i = 0
  · apply Set.finite_empty.subset
    rintro k ⟨j, hj⟩
    simp [hz] at hj
    omega
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Nat.pos_of_ne_zero hz
  let xs (e : ℤ) := {x : ℤ | ∃ y : ℤ, y^2 = x^3 + 10*c*x^2 + (25*c^2+20*e*a^2)*x}
  have fin (e : ℤ) (he : e = 1 ∨ e = -1) : (xs e).Finite := by
    obtain ⟨hb, hd⟩ := signs_nonsingular ha hc he
    exact siegel _ _ hb hd
  let f (k : ℕ) : ℤ := 5*(k : ℤ)^2
  have inj : Function.Injective f := by
    intro u v huv
    change 5*(u : ℤ)^2 = 5*(v : ℤ)^2 at huv
    have he : u^2 = v^2 := by exact_mod_cast (by linarith : (u : ℤ)^2 = (v : ℤ)^2)
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) he
  apply Set.Finite.of_finite_image (f := f) ?_ inj.injOn
  apply ((fin 1 (Or.inl rfl)).union (fin (-1) (Or.inr rfl))).subset
  rintro _ ⟨k, ⟨j, hj⟩, rfl⟩
  have h : (k : ℤ)^2+c=a*(Nat.fib j : ℤ) := by dsimp [a,c]; exact_mod_cast hj
  have hp := point_of_product h
  rcases neg_one_pow_eq_or ℤ j with e | e
  · left; simpa only [xs, f, Set.mem_ofPred_eq, e] using hp
  · right; simpa only [xs, f, Set.mem_ofPred_eq, e] using hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245046.main := by
  intro bounded siegel n hn
  obtain ⟨M, hM⟩ := bounded n hn
  have hfinite := (Set.finite_Iic M).biUnion fun i _ => fixed_factor_finite siegel hn i
  apply hfinite.subset
  intro k hk
  obtain ⟨i, hi, j, _, he⟩ := hM k hk
  exact Set.mem_iUnion₂.mpr ⟨i, hi, j, he⟩

end OMA.R_oeis_a245046_R2
