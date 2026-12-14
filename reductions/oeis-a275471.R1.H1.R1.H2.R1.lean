import OMAReductions.R_oeis_a275471_R1_H1_R1

/-! For n = 128b + 113, the exponent 2 handles a representation of
128b + 97 by z² + 32(u²+v²). The exponent 3 with z = 7 handles
b itself a sum of two squares. Only parameters failing both tests remain.
The change of variables uses the same-parity identity noted by Z.-W. Sun
in OEIS A275471. -/

namespace OMA.R_oeis_a275471_R1_H1_R1_H2_R1

open OMA.S_oeis_a275471

/-- A fixed witness with exponent three for an infinite family of parameters. -/
def H1 : Prop := ∀ u v : ℕ, ∃ x y : ℕ,
  P (128 * (u ^ 2 + v ^ 2) + 113) 3 x y 7

/-- Outside both explicit families, it suffices to find a square and a
scaled sum of two squares at an exponent of at least three. -/
def H2 : Prop := ∀ b : ℕ, (¬ ∃ u v : ℕ, b = u ^ 2 + v ^ 2) →
  (¬ ∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) →
  ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

/-- The coordinates |u−v| and u+v are ordered, have the same parity,
and their squared norms add up to twice the original squared norm. -/
theorem of_norm {n k z : ℕ} (u v : ℕ)
    (h : n = z ^ 2 + 4 ^ k * (1 + 2 * (u ^ 2 + v ^ 2))) :
    ∃ x y : ℕ, P n k x y z := by
  wlog huv : u ≤ v generalizing u v
  · apply this v u (by simpa only [add_comm (v ^ 2) (u ^ 2)] using h) (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  exact ⟨d, u + (u + d), by omega, by omega, by rw [h]; ring⟩

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1.H2 := by
  intro squares residual b
  rw [show 16 * (8 * b + 7) + 1 = 128 * b + 113 by ring]
  by_cases small : ∃ u v : ℕ, b = u ^ 2 + v ^ 2
  · obtain ⟨u, v, rfl⟩ := small
    obtain ⟨x, y, hp⟩ := squares u v
    exact ⟨3, x, y, 7, hp⟩
  by_cases binary : ∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)
  · obtain ⟨u, v, z, h⟩ := binary
    obtain ⟨x, y, hp⟩ := of_norm (k := 2) (z := z) (n := 128 * b + 113) u v
      (by norm_num; linarith)
    exact ⟨2, x, y, z, hp⟩
  · obtain ⟨t, u, v, z, he⟩ := residual b small binary
    obtain ⟨x, y, hp⟩ := of_norm u v he
    exact ⟨t + 3, x, y, z, hp⟩

end OMA.R_oeis_a275471_R1_H1_R1_H2_R1
