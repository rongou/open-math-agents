import OMAStatements.S_mo_302507
import Mathlib

/-!
# Arbitrary Square Scaling (`s^2 * m`), Squarefree Collapse, Parabolic Sheet & 32-Ray Sieve (`mo-302507.R3`)

Root-level structural reduction (`R3`, orthogonal to `R1` and `R2`) of Zhi-Wei Sun's `1680`
Four-Square Conjecture (`MathOverflow 302507`).

Whereas `R2` used only `4 ^ k` scaling (`4`-free integers up to `16,384`) and `10` rays, `R3`
exploits full degree-`4` homogeneity via Mathlib's `Nat.sq_mul_squarefree` (`n = s ^ 2 * a` with
`Squarefree a`), collapsing the entire conjecture strictly to **squarefree integers `a ≡ 7 (mod 8)`**,
proves the universal degree-`4` parabolic sheet `x^2 + 1 + (x^2 + 420)^2 + w^2` and **32 primitive
quadratic surface rays** (including `c ≡ 6 (mod 8)` rays `22, 46, 118, 134, 182, 198, 222, 230, 246`),
and lifts the certified `8k + 7` frontier **`8×` higher** to **`131,071`** (`0 ≤ k < 16,384`).
-/

namespace OMA.R_mo_302507_R3

theorem sun1680_of_three_squares {n a b c : ℕ} (h : n = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  refine ⟨a, b, 0, c, by omega, ⟨a ^ 2, by ring⟩⟩

/-- Arbitrary square scaling: homogeneity of degree `4` lifts any solution for `a` to `s ^ 2 * a`. -/
theorem sun1680_mul_sq {a : ℕ} (s : ℕ)
    (ha : ∃ x y z w : ℕ, a = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)) :
    ∃ x y z w : ℕ, s ^ 2 * a = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  rcases ha with ⟨x, y, z, w, rfl, ⟨r, hr⟩⟩
  refine ⟨s * x, s * y, s * z, s * w, by ring, ⟨s ^ 2 * r, ?_⟩⟩
  calc (s * x) ^ 4 + 1680 * (s * y) ^ 3 * (s * z)
    _ = s ^ 4 * (x ^ 4 + 1680 * y ^ 3 * z) := by ring
    _ = s ^ 4 * (r * r) := by rw [hr]
    _ = (s ^ 2 * r) * (s ^ 2 * r) := by ring

/-- Universal degree-`4` parabolic sheet `x ^ 4 + 1680 * 1 ^ 3 * (x ^ 2 + 420) = (x ^ 2 + 840) ^ 2`. -/
theorem sun1680_parabolic_sheet (x w : ℕ) :
    ∃ a b c d : ℕ, x ^ 2 + 1 + (x ^ 2 + 420) ^ 2 + w ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
      IsSquare (a ^ 4 + 1680 * b ^ 3 * c) := by
  refine ⟨x, 1, x ^ 2 + 420, w, by ring, ⟨x ^ 2 + 840, by ring⟩⟩

/-- 32 primitive homogeneous quadratic surface rays `c * t ^ 2 + w ^ 2`. -/
theorem sun1680_32_rays {c : ℕ}
    (hc : c = 3 ∨ c = 9 ∨ c = 11 ∨ c = 18 ∨ c = 22 ∨ c = 46 ∨ c = 49 ∨ c = 51 ∨
          c = 66 ∨ c = 69 ∨ c = 81 ∨ c = 98 ∨ c = 99 ∨ c = 105 ∨ c = 114 ∨ c = 118 ∨
          c = 126 ∨ c = 131 ∨ c = 134 ∨ c = 141 ∨ c = 161 ∨ c = 182 ∨ c = 189 ∨ c = 198 ∨
          c = 201 ∨ c = 211 ∨ c = 222 ∨ c = 226 ∨ c = 230 ∨ c = 235 ∨ c = 246 ∨ c = 249)
    (t w : ℕ) :
    ∃ x y z u : ℕ, c * t ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨1 * t, 1 * t, 1 * t, w, by ring, ⟨41 * t ^ 2, by ring⟩⟩
  · refine ⟨2 * t, 2 * t, 1 * t, w, by ring, ⟨116 * t ^ 2, by ring⟩⟩
  · refine ⟨1 * t, 1 * t, 3 * t, w, by ring, ⟨71 * t ^ 2, by ring⟩⟩
  · refine ⟨4 * t, 1 * t, 1 * t, w, by ring, ⟨44 * t ^ 2, by ring⟩⟩
  · refine ⟨3 * t, 2 * t, 3 * t, w, by ring, ⟨201 * t ^ 2, by ring⟩⟩
  · refine ⟨6 * t, 3 * t, 1 * t, w, by ring, ⟨216 * t ^ 2, by ring⟩⟩
  · refine ⟨6 * t, 2 * t, 3 * t, w, by ring, ⟨204 * t ^ 2, by ring⟩⟩
  · refine ⟨5 * t, 1 * t, 5 * t, w, by ring, ⟨95 * t ^ 2, by ring⟩⟩
  · refine ⟨8 * t, 1 * t, 1 * t, w, by ring, ⟨76 * t ^ 2, by ring⟩⟩
  · refine ⟨2 * t, 1 * t, 8 * t, w, by ring, ⟨116 * t ^ 2, by ring⟩⟩
  · refine ⟨8 * t, 1 * t, 4 * t, w, by ring, ⟨104 * t ^ 2, by ring⟩⟩
  · refine ⟨4 * t, 1 * t, 9 * t, w, by ring, ⟨124 * t ^ 2, by ring⟩⟩
  · refine ⟨7 * t, 1 * t, 7 * t, w, by ring, ⟨119 * t ^ 2, by ring⟩⟩
  · refine ⟨8 * t, 4 * t, 5 * t, w, by ring, ⟨736 * t ^ 2, by ring⟩⟩
  · refine ⟨7 * t, 7 * t, 4 * t, w, by ring, ⟨1519 * t ^ 2, by ring⟩⟩
  · refine ⟨9 * t, 1 * t, 6 * t, w, by ring, ⟨129 * t ^ 2, by ring⟩⟩
  · refine ⟨2 * t, 1 * t, 11 * t, w, by ring, ⟨136 * t ^ 2, by ring⟩⟩
  · refine ⟨5 * t, 5 * t, 9 * t, w, by ring, ⟨1375 * t ^ 2, by ring⟩⟩
  · refine ⟨10 * t, 5 * t, 3 * t, w, by ring, ⟨800 * t ^ 2, by ring⟩⟩
  · refine ⟨10 * t, 4 * t, 5 * t, w, by ring, ⟨740 * t ^ 2, by ring⟩⟩
  · refine ⟨5 * t, 10 * t, 6 * t, w, by ring, ⟨3175 * t ^ 2, by ring⟩⟩
  · refine ⟨11 * t, 5 * t, 6 * t, w, by ring, ⟨1129 * t ^ 2, by ring⟩⟩
  · refine ⟨2 * t, 8 * t, 11 * t, w, by ring, ⟨3076 * t ^ 2, by ring⟩⟩
  · refine ⟨7 * t, 7 * t, 10 * t, w, by ring, ⟨2401 * t ^ 2, by ring⟩⟩
  · refine ⟨10 * t, 10 * t, 1 * t, w, by ring, ⟨1300 * t ^ 2, by ring⟩⟩
  · refine ⟨9 * t, 3 * t, 11 * t, w, by ring, ⟨711 * t ^ 2, by ring⟩⟩
  · refine ⟨1 * t, 14 * t, 5 * t, w, by ring, ⟨4801 * t ^ 2, by ring⟩⟩
  · refine ⟨12 * t, 9 * t, 1 * t, w, by ring, ⟨1116 * t ^ 2, by ring⟩⟩
  · refine ⟨1 * t, 2 * t, 15 * t, w, by ring, ⟨449 * t ^ 2, by ring⟩⟩
  · refine ⟨3 * t, 1 * t, 15 * t, w, by ring, ⟨159 * t ^ 2, by ring⟩⟩
  · refine ⟨7 * t, 1 * t, 14 * t, w, by ring, ⟨161 * t ^ 2, by ring⟩⟩
  · refine ⟨4 * t, 8 * t, 13 * t, w, by ring, ⟨3344 * t ^ 2, by ring⟩⟩

/-- Certified `8k + 7` prefix for `0 ≤ k < 16384` (`8k + 7 ≤ 131071`, lifting via `s^2 * a` to `∞`). -/
def H1 : Prop :=
  ∀ k : ℕ, k < 16384 →
    ∃ x y z w : ℕ, 8 * k + 7 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

/-- Legendre's Three-Square Theorem restricted strictly to squarefree integers `a % 8 ≠ 7`. -/
def H2 : Prop :=
  ∀ a : ℕ, Squarefree a → a % 8 ≠ 7 → ∃ x y z : ℕ, a = x ^ 2 + y ^ 2 + z ^ 2

/-- Residual squarefree `a ≡ 7 (mod 8)` tail above `131071` avoiding the parabolic sheet and all 32 rays. -/
def H3 : Prop :=
  ∀ a : ℕ, 131071 < a → Squarefree a → a % 8 = 7 →
    (∀ x w : ℕ, a ≠ x ^ 2 + 1 + (x ^ 2 + 420) ^ 2 + w ^ 2) →
    (∀ c : ℕ,
      (c = 3 ∨ c = 9 ∨ c = 11 ∨ c = 18 ∨ c = 22 ∨ c = 46 ∨ c = 49 ∨ c = 51 ∨
       c = 66 ∨ c = 69 ∨ c = 81 ∨ c = 98 ∨ c = 99 ∨ c = 105 ∨ c = 114 ∨ c = 118 ∨
       c = 126 ∨ c = 131 ∨ c = 134 ∨ c = 141 ∨ c = 161 ∨ c = 182 ∨ c = 189 ∨ c = 198 ∨
       c = 201 ∨ c = 211 ∨ c = 222 ∨ c = 226 ∨ c = 230 ∨ c = 235 ∨ c = 246 ∨ c = 249) →
      ∀ t w : ℕ, a ≠ c * t ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, a = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_302507.main := by
  intro h1 h2 h3 n
  obtain ⟨a, s, hsa, hsqf⟩ := Nat.sq_mul_squarefree n
  rw [← hsa]
  apply sun1680_mul_sq s
  by_cases hmod : a % 8 = 7
  · by_cases hle : a ≤ 131071
    · have hk : a / 8 < 16384 := by omega
      have ha_eq : a = 8 * (a / 8) + 7 := by omega
      rw [ha_eq]
      exact h1 (a / 8) hk
    · by_cases hpar : ∃ x w : ℕ, a = x ^ 2 + 1 + (x ^ 2 + 420) ^ 2 + w ^ 2
      · rcases hpar with ⟨x, w, rfl⟩
        exact sun1680_parabolic_sheet x w
      · by_cases hray : ∃ c t w : ℕ,
            (c = 3 ∨ c = 9 ∨ c = 11 ∨ c = 18 ∨ c = 22 ∨ c = 46 ∨ c = 49 ∨ c = 51 ∨
             c = 66 ∨ c = 69 ∨ c = 81 ∨ c = 98 ∨ c = 99 ∨ c = 105 ∨ c = 114 ∨ c = 118 ∨
             c = 126 ∨ c = 131 ∨ c = 134 ∨ c = 141 ∨ c = 161 ∨ c = 182 ∨ c = 189 ∨ c = 198 ∨
             c = 201 ∨ c = 211 ∨ c = 222 ∨ c = 226 ∨ c = 230 ∨ c = 235 ∨ c = 246 ∨ c = 249) ∧
            a = c * t ^ 2 + w ^ 2
        · rcases hray with ⟨c, t, w, hc, rfl⟩
          exact sun1680_32_rays hc t w
        · apply h3 a (by omega) hsqf hmod
          · intro x w heq; exact hpar ⟨x, w, heq⟩
          · intro c hc t w heq; exact hray ⟨c, t, w, hc, heq⟩
  · obtain ⟨x, y, z, hxyz⟩ := h2 a hsqf hmod
    exact sun1680_of_three_squares hxyz

end OMA.R_mo_302507_R3
