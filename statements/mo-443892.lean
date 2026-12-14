import Mathlib

/-!
# Baker–Brumer independence for p-adic logarithms

Source: https://mathoverflow.net/questions/443892
Credit: @romechenko

Brumer's linear independence theorem applies to principal units
algebraic over the rationals. The second conjunct gives an example in
`ℚ₂(i)`: the units `5` and `1 + 2i` are multiplicatively independent
modulo roots of unity, as seen at the two primes of `ℤ[i]` above five.
The question about algebraic independence asks for more than the
linear independence asserted here.
-/

namespace OMA.S_mo_443892

noncomputable def padicLog (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) : ℂ_[p] :=
  ∑' n : ℕ, (-1 : ℂ_[p]) ^ n * (x - 1) ^ (n + 1) / ((n + 1 : ℕ) : ℂ_[p])

def IndepOverAlgebraic (p n : ℕ) [Fact p.Prime] (x : Fin n → ℂ_[p]) : Prop :=
  ∀ c : Fin n → ℂ_[p], (∀ i, IsAlgebraic ℚ (c i)) →
    (∑ i, c i * x i) = 0 → ∀ i, c i = 0

theorem main :
    (∀ (p n : ℕ) [Fact p.Prime] (a : Fin n → ℂ_[p]),
      (∀ i, IsAlgebraic ℚ (a i) ∧ ‖a i - 1‖ < 1) →
      LinearIndependent ℚ (fun i => padicLog p (a i)) →
      IndepOverAlgebraic p n (fun i => padicLog p (a i))) ∧
    (∀ [Fact (Nat.Prime 2)], ∃ i : ℂ_[2], i ^ 2 = -1 ∧
      let a : Fin 2 → ℂ_[2] := ![5, 1 + 2 * i]
      (∀ j, IsAlgebraic ℚ (a j) ∧ ‖a j - 1‖ < 1) ∧
      LinearIndependent ℚ (fun j => padicLog 2 (a j)) ∧
      IndepOverAlgebraic 2 2 (fun j => padicLog 2 (a j))) := by
  sorry

end OMA.S_mo_443892
