import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2

/-! Reduce height finiteness to a support bound and a fixed-length product estimate. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2_H2_R1

/-- Uniform cardinality bound for the complementary prime support. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ (h : ℕ) (P T : Finset ℕ), 20 ≤ h →
    h ∉ ({21, 23, 30, 32, 36, 38, 39} : Finset ℕ) →
    T ⊆ P →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    2 ^ (2 ^ h) + 1 = ∏ p ∈ P \ T, p →
    2 ^ 15 * (∏ p ∈ P, (p + 1)) =
      2 ^ (2 ^ h + 1) * 19683 * (∏ p ∈ T, p) →
    P.card ≤ k

/-- Bounded-length products of successor ratios at a fixed rational value
have bounded denominators, including the distinguished denominator x. -/
def H2 : Prop :=
  ∀ (a b k : ℕ), 0 < a → 0 < b → ∃ B : ℕ, ∀ (x : ℕ) (P : Finset ℕ),
    0 < x → (∀ p ∈ P, 0 < p) → P.card ≤ k →
    a * (x + 1) * (∏ p ∈ P, (p + 1)) = b * x * (∏ p ∈ P, p) → x ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2.H2 := by
  rintro ⟨k, hk⟩ bounded
  obtain ⟨B, hB⟩ := bounded (2 ^ 15) (2 * 19683) k (by decide) (by decide)
  apply (Set.finite_Iic B).subset
  rintro h ⟨hh, he, P, T, hT, hp, hF, eqn⟩
  have hc := hk h P T hh he hT hp hF eqn
  have prodP : (2 ^ (2 ^ h) + 1) * (∏ p ∈ T, p) = ∏ p ∈ P, p := by
    rw [hF, Finset.prod_sdiff hT]
  have hx := hB (2 ^ (2 ^ h)) P (by positivity) (fun p hm => (hp p hm).1.pos) hc
  have bound : 2 ^ (2 ^ h) ≤ B := by
    apply hx
    calc
      _ = (2 ^ (2 ^ h) + 1) * (2 ^ 15 * (∏ p ∈ P, (p + 1))) := by ac_rfl
      _ = _ := by rw [eqn, pow_succ, ← prodP]; ac_rfl
  exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (le_trans (Nat.le_of_lt Nat.lt_two_pow_self) bound)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H2_R2_H2_R1
