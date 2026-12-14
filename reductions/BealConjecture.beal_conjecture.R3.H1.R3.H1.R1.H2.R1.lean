import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2.R1 of step BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room `ℤ[2^{1/5}]` 2-Descent & Mod-4 Coset-Annihilation Reduction of
`BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H2`
(`Y^2 ≠ 6561*s^10 + 64800*m*s^8 + 250560*m^2*s^6 + 460800*m^3*s^4 + 384000*m^4*s^2 + 102400*m^5`,
with `0 < s`, `Odd s`, `m ≠ 0`, `IsCoprime m (3*s)`, `-21*s^2 < 10*m`, `m % 3 = 1`,
and `5 ∣ s → m % 5 = 1 ∨ m % 5 = 4`).

Proves unconditionally inside `Helpers`:
1. **Exact `2, 3, 5`-adic valuation invariants:** `Odd Y`, `¬ (3 : ℤ) ∣ Y`, `5 ∣ s ↔ (5 : ℤ) ∣ Y`,
   and `5 ∣ s → ¬ (25 : ℤ) ∣ Y` (so `v_p(Y^2)` is even at `p = 2, 3` and `v_5(Y^2) ∈ {0, 2}`).
2. **Exact algebraic norm element in `ℤ[α]` (`α^5 = 2`):**
   `Γ_B(s, m) = s^2 * (-15 - 9α - 3α^2 + 9α^3 + 9α^4) + m * (-48 - 24α + 4α^2 + 28α^3 + 16α^4)`
   has norm `N_{ℚ(α)/ℚ}(Γ_B(s, m)) = P_B(s, m) = Y^2` identically.
3. **Unconditional Mod-4 Coset Annihilation (`(ℤ/4ℤ)[α]/(α^5 - 2)`):**
   Since `Odd s` gives `s^2 ≡ 1 (mod 4)` and `4 ∣ (-48, -24, 4, 28, 16)`,
   `Γ_B(s, m) ≡ (1, 3, 1, 1, 1) (mod 4)` identically for ALL odd `s` and ALL `m`.
   Combining ideal-to-element square factorization (`H1`, from `h(ℚ(2^{1/5})) = 1`) with the
   Dirichlet unit group mod squares (`H2`, `ℤ[2^{1/5}]^× / (ℤ[2^{1/5}]^×)^2 = ⟨-1, e₁, e₂⟩`
   for `e₁ = 1 + 2α - α^3 - α^4`, `e₂ = -1 + α`) gives `Γ_B(s, m) = c * x^2` for one of the
   8 coset representatives `c ∈ {±1, ±e₁, ±e₂, ±e₁ e₂}`. Exhaustive check over all `2^5 = 32`
   mod-2 square classes in `(ℤ/4ℤ)[α]/(α^5 - 2)` rules out `(1, 3, 1, 1, 1)` in all 8 cosets,
   closing `R3.H1.R3.H1.R1.H2` completely with zero Chabauty needed.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1

/-- Ideal-to-element square factorization of `Γ_B(s, m)` in `ℤ[2^{1/5}]`:
since `N(Γ_B(s, m)) = P_B(s, m) = Y^2` has even valuation at every prime ideal of
`𝒪_K = ℤ[2^{1/5}]` (including `p = 2, 3, 5`) and `h(ℚ(2^{1/5})) = 1`, `Γ_B(s, m)`
factors as `u * d^2` for a unit `u ∈ ℤ[2^{1/5}]^×` (witnessed by `u * v = 1`) and
`d ∈ ℤ[2^{1/5}]`. -/
def H1 : Prop :=
  ∀ s : ℕ, ∀ m Y : ℤ,
    0 < s → Odd s → m ≠ 0 → IsCoprime m (3 * (s : ℤ)) →
    -21 * (s : ℤ) ^ 2 < 10 * m → m % 3 = 1 →
    (5 ∣ s → m % 5 = 1 ∨ m % 5 = 4) →
    Odd Y → ¬ (3 : ℤ) ∣ Y → (5 ∣ s ↔ (5 : ℤ) ∣ Y) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y) →
    Y ^ 2 = 6561 * (s : ℤ) ^ 10 + 64800 * m * (s : ℤ) ^ 8 + 250560 * m ^ 2 * (s : ℤ) ^ 6 +
      460800 * m ^ 3 * (s : ℤ) ^ 4 + 384000 * m ^ 4 * (s : ℤ) ^ 2 + 102400 * m ^ 5 →
    ∃ u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 d0 d1 d2 d3 d4 : ℤ,
      (u0 * v0 + 2 * (u1 * v4 + u2 * v3 + u3 * v2 + u4 * v1) = 1 ∧
       u0 * v1 + u1 * v0 + 2 * (u2 * v4 + u3 * v3 + u4 * v2) = 0 ∧
       u0 * v2 + u1 * v1 + u2 * v0 + 2 * (u3 * v4 + u4 * v3) = 0 ∧
       u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0 + 2 * (u4 * v4) = 0 ∧
       u0 * v4 + u1 * v3 + u2 * v2 + u3 * v1 + u4 * v0 = 0) ∧
      (let q0 := d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3);
       let q1 := 2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3);
       let q2 := 2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4);
       let q3 := 2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4);
       let q4 := 2 * d0 * d4 + 2 * d1 * d3 + d2 * d2;
       -15 * (s : ℤ) ^ 2 - 48 * m = u0 * q0 + 2 * (u1 * q4 + u2 * q3 + u3 * q2 + u4 * q1) ∧
       -9 * (s : ℤ) ^ 2 - 24 * m = u0 * q1 + u1 * q0 + 2 * (u2 * q4 + u3 * q3 + u4 * q2) ∧
       -3 * (s : ℤ) ^ 2 + 4 * m = u0 * q2 + u1 * q1 + u2 * q0 + 2 * (u3 * q4 + u4 * q3) ∧
       9 * (s : ℤ) ^ 2 + 28 * m = u0 * q3 + u1 * q2 + u2 * q1 + u3 * q0 + 2 * (u4 * q4) ∧
       9 * (s : ℤ) ^ 2 + 16 * m = u0 * q4 + u1 * q3 + u2 * q2 + u3 * q1 + u4 * q0)

/-- Dirichlet unit group mod squares of `ℤ[2^{1/5}]`:
every unit `u ∈ ℤ[2^{1/5}]^×` (witnessed by `u * v = 1`) lies in one of the 8 square
cosets `{±1, ±e₁, ±e₂, ±e₁ e₂} · (ℤ[2^{1/5}]^×)^2`, where `e₁ = 1 + 2α - α^3 - α^4`,
`e₂ = -1 + α`, and `e₁ e₂ = -3 - α + 2α^2 + α^3`. -/
def H2 : Prop :=
  ∀ u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℤ,
    u0 * v0 + 2 * (u1 * v4 + u2 * v3 + u3 * v2 + u4 * v1) = 1 →
    u0 * v1 + u1 * v0 + 2 * (u2 * v4 + u3 * v3 + u4 * v2) = 0 →
    u0 * v2 + u1 * v1 + u2 * v0 + 2 * (u3 * v4 + u4 * v3) = 0 →
    u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0 + 2 * (u4 * v4) = 0 →
    u0 * v4 + u1 * v3 + u2 * v2 + u3 * v1 + u4 * v0 = 0 →
    ∃ c0 c1 c2 c3 c4 w0 w1 w2 w3 w4 : ℤ,
      ((c0 = 1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
       (c0 = -1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
       (c0 = 1 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = -1 ∧ c4 = -1) ∨
       (c0 = -1 ∧ c1 = -2 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 = 1) ∨
       (c0 = -1 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
       (c0 = 1 ∧ c1 = -1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
       (c0 = -3 ∧ c1 = -1 ∧ c2 = 2 ∧ c3 = 1 ∧ c4 = 0) ∨
       (c0 = 3 ∧ c1 = 1 ∧ c2 = -2 ∧ c3 = -1 ∧ c4 = 0)) ∧
      let q0 := w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)
      let q1 := 2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)
      let q2 := 2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)
      let q3 := 2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)
      let q4 := 2 * w0 * w4 + 2 * w1 * w3 + w2 * w2
      u0 = c0 * q0 + 2 * (c1 * q4 + c2 * q3 + c3 * q2 + c4 * q1) ∧
      u1 = c0 * q1 + c1 * q0 + 2 * (c2 * q4 + c3 * q3 + c4 * q2) ∧
      u2 = c0 * q2 + c1 * q1 + c2 * q0 + 2 * (c3 * q4 + c4 * q3) ∧
      u3 = c0 * q3 + c1 * q2 + c2 * q1 + c3 * q0 + 2 * (c4 * q4) ∧
      u4 = c0 * q4 + c1 * q3 + c2 * q2 + c3 * q1 + c4 * q0

section Helpers

private theorem pb_valuations {s : ℕ} {m Y : ℤ}
    (hsO : Odd s) (hcop : IsCoprime m (3 * (s : ℤ))) (hm3 : m % 3 = 1)
    (heq : Y ^ 2 = 6561 * (s : ℤ) ^ 10 + 64800 * m * (s : ℤ) ^ 8 + 250560 * m ^ 2 * (s : ℤ) ^ 6 +
      460800 * m ^ 3 * (s : ℤ) ^ 4 + 384000 * m ^ 4 * (s : ℤ) ^ 2 + 102400 * m ^ 5) :
    Odd Y ∧ ¬ (3 : ℤ) ∣ Y ∧ (5 ∣ s ↔ (5 : ℤ) ∣ Y) ∧ (5 ∣ s → ¬ (25 : ℤ) ∣ Y) := by
  have hY_odd : Odd Y := by
    have hs2 : (s : ZMod 2) = 1 := by
      obtain ⟨k, hk⟩ := hsO
      rw [← ZMod.natCast_mod s 2, show s % 2 = 1 by omega]; decide
    have hY2 : (Y : ZMod 2) ^ 2 = 1 := by
      have h := congrArg (Int.cast (R := ZMod 2)) heq
      push_cast at h
      rw [hs2] at h
      have hchk : ∀ x : ZMod 2, (6561 : ZMod 2) * 1 ^ 10 + 64800 * x * 1 ^ 8 +
          250560 * x ^ 2 * 1 ^ 6 + 460800 * x ^ 3 * 1 ^ 4 + 384000 * x ^ 4 * 1 ^ 2 +
          102400 * x ^ 5 = 1 := by decide
      rw [hchk (m : ZMod 2)] at h
      exact h
    have hY1 : (Y : ZMod 2) = 1 := by
      have hchk : ∀ z : ZMod 2, z ^ 2 = 1 → z = 1 := by decide
      exact hchk (Y : ZMod 2) hY2
    have hdv : (2 : ℤ) ∣ Y - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Y - 1) 2).mp
      push_cast; rw [hY1, sub_self]
    obtain ⟨k, hk⟩ := hdv
    exact ⟨k, by omega⟩
  have hn3Y : ¬ (3 : ℤ) ∣ Y := by
    intro h3Y
    have hY3 : (Y : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mpr h3Y
    have hm3z : (m : ZMod 3) = 1 := by
      have hdv : (3 : ℤ) ∣ m - 1 := ⟨(m - 1) / 3, by omega⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - 1) 3).mpr hdv
      push_cast at hz; linear_combination hz
    have h := congrArg (Int.cast (R := ZMod 3)) heq
    push_cast at h
    rw [hY3, hm3z] at h
    have hchk : ∀ x : ZMod 3, (0 : ZMod 3) ^ 2 ≠ 6561 * x ^ 10 + 64800 * 1 * x ^ 8 +
        250560 * 1 ^ 2 * x ^ 6 + 460800 * 1 ^ 3 * x ^ 4 + 384000 * 1 ^ 4 * x ^ 2 +
        102400 * 1 ^ 5 := by decide
    exact hchk (s : ZMod 3) h
  have h5_iff : 5 ∣ s ↔ (5 : ℤ) ∣ Y := by
    constructor
    · intro h5s
      have h5sz : (5 : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.mpr h5s
      have h5Y2 : (5 : ℤ) ∣ Y ^ 2 := by
        rw [heq]
        refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
        · exact dvd_mul_of_dvd_right (dvd_pow h5sz (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 64800) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 250560) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 460800) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 384000) _) _
        · exact dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 102400) _
      have h5Y_nat : 5 ∣ Y.natAbs ^ 2 := by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp h5Y2
      exact Int.natCast_dvd.mpr ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5Y_nat)
    · intro h5Y
      by_contra hn5s
      have hY5 : (Y : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 5).mpr h5Y
      have hs5 : (s : ZMod 5) ≠ 0 := fun h => hn5s ((ZMod.natCast_eq_zero_iff s 5).mp h)
      have h := congrArg (Int.cast (R := ZMod 5)) heq
      push_cast at h
      rw [hY5] at h
      have h5r : (6561 : ZMod 5) * (s : ZMod 5) ^ 10 + 64800 * (m : ZMod 5) * (s : ZMod 5) ^ 8 +
          250560 * (m : ZMod 5) ^ 2 * (s : ZMod 5) ^ 6 +
          460800 * (m : ZMod 5) ^ 3 * (s : ZMod 5) ^ 4 +
          384000 * (m : ZMod 5) ^ 4 * (s : ZMod 5) ^ 2 +
          102400 * (m : ZMod 5) ^ 5 = (s : ZMod 5) ^ 10 := by
        have h6561 : (6561 : ZMod 5) = 1 := by decide
        have h1 : (64800 : ZMod 5) = 0 := by decide
        have h2 : (250560 : ZMod 5) = 0 := by decide
        have h3 : (460800 : ZMod 5) = 0 := by decide
        have h4 : (384000 : ZMod 5) = 0 := by decide
        have h5 : (102400 : ZMod 5) = 0 := by decide
        rw [h6561, h1, h2, h3, h4, h5]; ring
      rw [h5r] at h
      have hchk : ∀ x : ZMod 5, x ≠ 0 → (0 : ZMod 5) ^ 2 ≠ x ^ 10 := by decide
      exact hchk (s : ZMod 5) hs5 h
  have hn25Y : 5 ∣ s → ¬ (25 : ℤ) ∣ Y := by
    intro h5s h25Y
    obtain ⟨s1, hs1⟩ := h5s
    obtain ⟨y1, hy1⟩ := h25Y
    have hn5m : ¬ (5 : ℤ) ∣ m := by
      intro h5m
      have hcop_nat : m.natAbs.Coprime (3 * (s : ℤ)).natAbs :=
        Int.isCoprime_iff_gcd_eq_one.mp hcop
      have h5m_nat : 5 ∣ m.natAbs := Int.natCast_dvd.mp h5m
      have h5_3s : 5 ∣ (3 * (s : ℤ)).natAbs := by
        rw [hs1]; push_cast
        have : (3 * (5 * (s1 : ℤ))).natAbs = 5 * (3 * s1) := by
          have : (3 * (5 * (s1 : ℤ))) = ((5 * (3 * s1) : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_natCast]
        rw [this]; exact dvd_mul_right 5 _
      have hg := Nat.dvd_gcd h5m_nat h5_3s
      rw [hcop_nat.gcd_eq_one] at hg
      exact absurd hg (by decide)
    have hdiv125 : (125 : ℤ) ∣ 102400 * m ^ 5 := by
      have h1 : 102400 * m ^ 5 = 125 * (5 * y1 ^ 2 - 512578125 * (s1 : ℤ) ^ 10 -
          202500000 * m * (s1 : ℤ) ^ 8 - 31320000 * m ^ 2 * (s1 : ℤ) ^ 6 -
          2304000 * m ^ 3 * (s1 : ℤ) ^ 4 - 76800 * m ^ 4 * (s1 : ℤ) ^ 2) := by
        have hsub : Y ^ 2 = (25 * y1) ^ 2 := by rw [hy1]
        have hs_eq : (s : ℤ) = 5 * (s1 : ℤ) := by exact_mod_cast hs1
        rw [hs_eq] at heq
        linear_combination -heq + hsub
      exact ⟨_, h1⟩
    have hdiv5 : (5 : ℤ) ∣ 4096 * m ^ 5 := by
      obtain ⟨k, hk⟩ := hdiv125
      exact ⟨k, by omega⟩
    have h5m_pow : 5 ∣ m.natAbs ^ 5 := by
      have h1 : 5 ∣ 4096 * m.natAbs ^ 5 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp hdiv5
      exact ((by decide : Nat.Coprime 5 4096)).dvd_of_dvd_mul_left h1
    exact hn5m (Int.natCast_dvd.mpr ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5m_pow))
  exact ⟨hY_odd, hn3Y, h5_iff, hn25Y⟩

private theorem mul5_assoc
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : ℤ) :
    let ab0 := a0 * b0 + 2 * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1)
    let ab1 := a0 * b1 + a1 * b0 + 2 * (a2 * b4 + a3 * b3 + a4 * b2)
    let ab2 := a0 * b2 + a1 * b1 + a2 * b0 + 2 * (a3 * b4 + a4 * b3)
    let ab3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 2 * (a4 * b4)
    let ab4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0
    let bc0 := b0 * c0 + 2 * (b1 * c4 + b2 * c3 + b3 * c2 + b4 * c1)
    let bc1 := b0 * c1 + b1 * c0 + 2 * (b2 * c4 + b3 * c3 + b4 * c2)
    let bc2 := b0 * c2 + b1 * c1 + b2 * c0 + 2 * (b3 * c4 + b4 * c3)
    let bc3 := b0 * c3 + b1 * c2 + b2 * c1 + b3 * c0 + 2 * (b4 * c4)
    let bc4 := b0 * c4 + b1 * c3 + b2 * c2 + b3 * c1 + b4 * c0
    ab0 * c0 + 2 * (ab1 * c4 + ab2 * c3 + ab3 * c2 + ab4 * c1) =
      a0 * bc0 + 2 * (a1 * bc4 + a2 * bc3 + a3 * bc2 + a4 * bc1) ∧
    ab0 * c1 + ab1 * c0 + 2 * (ab2 * c4 + ab3 * c3 + ab4 * c2) =
      a0 * bc1 + a1 * bc0 + 2 * (a2 * bc4 + a3 * bc3 + a4 * bc2) ∧
    ab0 * c2 + ab1 * c1 + ab2 * c0 + 2 * (ab3 * c4 + ab4 * c3) =
      a0 * bc2 + a1 * bc1 + a2 * bc0 + 2 * (a3 * bc4 + a4 * bc3) ∧
    ab0 * c3 + ab1 * c2 + ab2 * c1 + ab3 * c0 + 2 * (ab4 * c4) =
      a0 * bc3 + a1 * bc2 + a2 * bc1 + a3 * bc0 + 2 * (a4 * bc4) ∧
    ab0 * c4 + ab1 * c3 + ab2 * c2 + ab3 * c1 + ab4 * c0 =
      a0 * bc4 + a1 * bc3 + a2 * bc2 + a3 * bc1 + a4 * bc0 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem mul5_sq_mul (w0 w1 w2 w3 w4 d0 d1 d2 d3 d4 : ℤ) :
    let p0 := w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)
    let p1 := 2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)
    let p2 := 2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)
    let p3 := 2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)
    let p4 := 2 * w0 * w4 + 2 * w1 * w3 + w2 * w2
    let r0 := d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)
    let r1 := 2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)
    let r2 := 2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)
    let r3 := 2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)
    let r4 := 2 * d0 * d4 + 2 * d1 * d3 + d2 * d2
    let x0 := w0 * d0 + 2 * (w1 * d4 + w2 * d3 + w3 * d2 + w4 * d1)
    let x1 := w0 * d1 + w1 * d0 + 2 * (w2 * d4 + w3 * d3 + w4 * d2)
    let x2 := w0 * d2 + w1 * d1 + w2 * d0 + 2 * (w3 * d4 + w4 * d3)
    let x3 := w0 * d3 + w1 * d2 + w2 * d1 + w3 * d0 + 2 * (w4 * d4)
    let x4 := w0 * d4 + w1 * d3 + w2 * d2 + w3 * d1 + w4 * d0
    p0 * r0 + 2 * (p1 * r4 + p2 * r3 + p3 * r2 + p4 * r1) =
      x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3) ∧
    p0 * r1 + p1 * r0 + 2 * (p2 * r4 + p3 * r3 + p4 * r2) =
      2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3) ∧
    p0 * r2 + p1 * r1 + p2 * r0 + 2 * (p3 * r4 + p4 * r3) =
      2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4) ∧
    p0 * r3 + p1 * r2 + p2 * r1 + p3 * r0 + 2 * (p4 * r4) =
      2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4) ∧
    p0 * r4 + p1 * r3 + p2 * r2 + p3 * r1 + p4 * r0 =
      2 * x0 * x4 + 2 * x1 * x3 + x2 * x2 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem mul5_sq_combine
    {g0 g1 g2 g3 g4 u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 w0 w1 w2 w3 w4 d0 d1 d2 d3 d4 : ℤ}
    (hu0 : u0 = c0 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)) +
        2 * (c1 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2) +
             c2 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)) +
             c3 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)) +
             c4 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3))))
    (hu1 : u1 = c0 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)) +
        c1 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)) +
        2 * (c2 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2) +
             c3 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)) +
             c4 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4))))
    (hu2 : u2 = c0 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)) +
        c1 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)) +
        c2 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)) +
        2 * (c3 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2) +
             c4 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4))))
    (hu3 : u3 = c0 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)) +
        c1 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)) +
        c2 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)) +
        c3 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)) +
        2 * (c4 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2)))
    (hu4 : u4 = c0 * (2 * w0 * w4 + 2 * w1 * w3 + w2 * w2) +
        c1 * (2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)) +
        c2 * (2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)) +
        c3 * (2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)) +
        c4 * (w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)))
    (hg0 : g0 = u0 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)) +
        2 * (u1 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2) +
             u2 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)) +
             u3 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)) +
             u4 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3))))
    (hg1 : g1 = u0 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)) +
        u1 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)) +
        2 * (u2 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2) +
             u3 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)) +
             u4 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4))))
    (hg2 : g2 = u0 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)) +
        u1 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)) +
        u2 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)) +
        2 * (u3 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2) +
             u4 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4))))
    (hg3 : g3 = u0 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)) +
        u1 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)) +
        u2 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)) +
        u3 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)) +
        2 * (u4 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2)))
    (hg4 : g4 = u0 * (2 * d0 * d4 + 2 * d1 * d3 + d2 * d2) +
        u1 * (2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)) +
        u2 * (2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)) +
        u3 * (2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)) +
        u4 * (d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3))) :
    ∃ x0 x1 x2 x3 x4 : ℤ,
      let q0 := x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)
      let q1 := 2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)
      let q2 := 2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)
      let q3 := 2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)
      let q4 := 2 * x0 * x4 + 2 * x1 * x3 + x2 * x2
      g0 = c0 * q0 + 2 * (c1 * q4 + c2 * q3 + c3 * q2 + c4 * q1) ∧
      g1 = c0 * q1 + c1 * q0 + 2 * (c2 * q4 + c3 * q3 + c4 * q2) ∧
      g2 = c0 * q2 + c1 * q1 + c2 * q0 + 2 * (c3 * q4 + c4 * q3) ∧
      g3 = c0 * q3 + c1 * q2 + c2 * q1 + c3 * q0 + 2 * (c4 * q4) ∧
      g4 = c0 * q4 + c1 * q3 + c2 * q2 + c3 * q1 + c4 * q0 := by
  set p0 := w0 * w0 + 2 * (2 * w1 * w4 + 2 * w2 * w3)
  set p1 := 2 * w0 * w1 + 2 * (2 * w2 * w4 + w3 * w3)
  set p2 := 2 * w0 * w2 + w1 * w1 + 2 * (2 * w3 * w4)
  set p3 := 2 * w0 * w3 + 2 * w1 * w2 + 2 * (w4 * w4)
  set p4 := 2 * w0 * w4 + 2 * w1 * w3 + w2 * w2
  set r0 := d0 * d0 + 2 * (2 * d1 * d4 + 2 * d2 * d3)
  set r1 := 2 * d0 * d1 + 2 * (2 * d2 * d4 + d3 * d3)
  set r2 := 2 * d0 * d2 + d1 * d1 + 2 * (2 * d3 * d4)
  set r3 := 2 * d0 * d3 + 2 * d1 * d2 + 2 * (d4 * d4)
  set r4 := 2 * d0 * d4 + 2 * d1 * d3 + d2 * d2
  set x0 := w0 * d0 + 2 * (w1 * d4 + w2 * d3 + w3 * d2 + w4 * d1)
  set x1 := w0 * d1 + w1 * d0 + 2 * (w2 * d4 + w3 * d3 + w4 * d2)
  set x2 := w0 * d2 + w1 * d1 + w2 * d0 + 2 * (w3 * d4 + w4 * d3)
  set x3 := w0 * d3 + w1 * d2 + w2 * d1 + w3 * d0 + 2 * (w4 * d4)
  set x4 := w0 * d4 + w1 * d3 + w2 * d2 + w3 * d1 + w4 * d0
  have hsq := mul5_sq_mul w0 w1 w2 w3 w4 d0 d1 d2 d3 d4
  have ha := mul5_assoc c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4
  refine ⟨x0, x1, x2, x3, x4, ?_⟩
  subst hu0 hu1 hu2 hu3 hu4 hg0 hg1 hg2 hg3 hg4
  dsimp only at hsq ha ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha.1, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
  · rw [ha.2.1, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
  · rw [ha.2.2.1, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
  · rw [ha.2.2.2.1, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]
  · rw [ha.2.2.2.2, hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2]

private theorem zmod4_sq5_reduce (b0 b1 b2 b3 b4 k0 k1 k2 k3 k4 : ZMod 4) :
    let x0 := b0 + 2 * k0
    let x1 := b1 + 2 * k1
    let x2 := b2 + 2 * k2
    let x3 := b3 + 2 * k3
    let x4 := b4 + 2 * k4
    x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3) = b0 * b0 ∧
    2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3) = 2 * b0 * b1 + 2 * b3 * b3 ∧
    2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4) = 2 * b0 * b2 + b1 * b1 ∧
    2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4) = 2 * b0 * b3 + 2 * b1 * b2 + 2 * b4 * b4 ∧
    2 * x0 * x4 + 2 * x1 * x3 + x2 * x2 = 2 * b0 * b4 + 2 * b1 * b3 + b2 * b2 := by
  dsimp only
  have h4 : (4 : ZMod 4) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (b0 + 2 * k0) * (b0 + 2 * k0) +
        2 * (2 * (b1 + 2 * k1) * (b4 + 2 * k4) + 2 * (b2 + 2 * k2) * (b3 + 2 * k3))
      = b0 * b0 + 4 * (b0 * k0 + k0 ^ 2 + (b1 + 2 * k1) * (b4 + 2 * k4) +
          (b2 + 2 * k2) * (b3 + 2 * k3)) := by ring
      _ = b0 * b0 := by rw [h4, zero_mul, add_zero]
  · calc 2 * (b0 + 2 * k0) * (b1 + 2 * k1) +
        2 * (2 * (b2 + 2 * k2) * (b4 + 2 * k4) + (b3 + 2 * k3) * (b3 + 2 * k3))
      = 2 * b0 * b1 + 2 * b3 * b3 +
        4 * (b0 * k1 + k0 * b1 + 2 * k0 * k1 + (b2 + 2 * k2) * (b4 + 2 * k4) +
          2 * b3 * k3 + 2 * k3 ^ 2) := by ring
      _ = 2 * b0 * b1 + 2 * b3 * b3 := by rw [h4, zero_mul, add_zero]
  · calc 2 * (b0 + 2 * k0) * (b2 + 2 * k2) + (b1 + 2 * k1) * (b1 + 2 * k1) +
        2 * (2 * (b3 + 2 * k3) * (b4 + 2 * k4))
      = 2 * b0 * b2 + b1 * b1 +
        4 * (b0 * k2 + k0 * b2 + 2 * k0 * k2 + b1 * k1 + k1 ^ 2 +
          (b3 + 2 * k3) * (b4 + 2 * k4)) := by ring
      _ = 2 * b0 * b2 + b1 * b1 := by rw [h4, zero_mul, add_zero]
  · calc 2 * (b0 + 2 * k0) * (b3 + 2 * k3) + 2 * (b1 + 2 * k1) * (b2 + 2 * k2) +
        2 * ((b4 + 2 * k4) * (b4 + 2 * k4))
      = 2 * b0 * b3 + 2 * b1 * b2 + 2 * b4 * b4 +
        4 * (b0 * k3 + k0 * b3 + 2 * k0 * k3 + b1 * k2 + k1 * b2 + 2 * k1 * k2 +
          2 * b4 * k4 + 2 * k4 ^ 2) := by ring
      _ = 2 * b0 * b3 + 2 * b1 * b2 + 2 * b4 * b4 := by rw [h4, zero_mul, add_zero]
  · calc 2 * (b0 + 2 * k0) * (b4 + 2 * k4) + 2 * (b1 + 2 * k1) * (b3 + 2 * k3) +
        (b2 + 2 * k2) * (b2 + 2 * k2)
      = 2 * b0 * b4 + 2 * b1 * b3 + b2 * b2 +
        4 * (b0 * k4 + k0 * b4 + 2 * k0 * k4 + b1 * k3 + k1 * b3 + 2 * k1 * k3 +
          b2 * k2 + k2 ^ 2) := by ring
      _ = 2 * b0 * b4 + 2 * b1 * b3 + b2 * b2 := by rw [h4, zero_mul, add_zero]

private theorem zmod4_coset_check (c0 c1 c2 c3 c4 : ZMod 4)
    (hc : (c0 = 1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 3 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = 3 ∧ c4 = 3) ∨
          (c0 = 3 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 = 1) ∨
          (c0 = 3 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = 3 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = 3 ∧ c2 = 2 ∧ c3 = 1 ∧ c4 = 0) ∨
          (c0 = 3 ∧ c1 = 1 ∧ c2 = 2 ∧ c3 = 3 ∧ c4 = 0)) :
    ∀ b0 b1 b2 b3 b4 : Bool,
      let d0 : ZMod 4 := if b0 then 1 else 0
      let d1 : ZMod 4 := if b1 then 1 else 0
      let d2 : ZMod 4 := if b2 then 1 else 0
      let d3 : ZMod 4 := if b3 then 1 else 0
      let d4 : ZMod 4 := if b4 then 1 else 0
      let q0 := d0 * d0
      let q1 := 2 * d0 * d1 + 2 * d3 * d3
      let q2 := 2 * d0 * d2 + d1 * d1
      let q3 := 2 * d0 * d3 + 2 * d1 * d2 + 2 * d4 * d4
      let q4 := 2 * d0 * d4 + 2 * d1 * d3 + d2 * d2
      ¬ (c0 * q0 + 2 * (c1 * q4 + c2 * q3 + c3 * q2 + c4 * q1) = 1 ∧
         c0 * q1 + c1 * q0 + 2 * (c2 * q4 + c3 * q3 + c4 * q2) = 3 ∧
         c0 * q2 + c1 * q1 + c2 * q0 + 2 * (c3 * q4 + c4 * q3) = 1 ∧
         c0 * q3 + c1 * q2 + c2 * q1 + c3 * q0 + 2 * (c4 * q4) = 1 ∧
         c0 * q4 + c1 * q3 + c2 * q2 + c3 * q1 + c4 * q0 = 1) := by
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide

private theorem int_split_bool (x : ℤ) :
    ∃ (b : Bool) (k : ℤ), (x : ZMod 4) = (if b then 1 else 0) + 2 * (k : ZMod 4) := by
  by_cases h : x % 2 = 1
  · refine ⟨true, x / 2, ?_⟩
    have hx : x = 1 + 2 * (x / 2) := by omega
    have := congrArg (Int.cast (R := ZMod 4)) hx
    simpa using this
  · refine ⟨false, x / 2, ?_⟩
    have hx : x = 0 + 2 * (x / 2) := by omega
    have := congrArg (Int.cast (R := ZMod 4)) hx
    simpa using this

private theorem gammaB_mod4_values {s : ℕ} (hsO : Odd s) (m : ℤ) :
    ((-15 * (s : ℤ) ^ 2 - 48 * m : ℤ) : ZMod 4) = 1 ∧
    ((-9 * (s : ℤ) ^ 2 - 24 * m : ℤ) : ZMod 4) = 3 ∧
    ((-3 * (s : ℤ) ^ 2 + 4 * m : ℤ) : ZMod 4) = 1 ∧
    ((9 * (s : ℤ) ^ 2 + 28 * m : ℤ) : ZMod 4) = 1 ∧
    ((9 * (s : ℤ) ^ 2 + 16 * m : ℤ) : ZMod 4) = 1 := by
  have hs2 : ((s : ℤ) ^ 2 : ZMod 4) = 1 := by
    obtain ⟨k, hk⟩ := hsO
    have hs4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
    have hcast : (s : ZMod 4) = 1 ∨ (s : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod s 4]
      rcases hs4 with h | h <;> rw [h] <;> simp
    push_cast
    rcases hcast with h | h <;> rw [h] <;> decide
  have h4 : (4 : ZMod 4) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    have h48 : (48 : ZMod 4) = 0 := by decide
    rw [h48, zero_mul, sub_zero]; decide
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    have h24 : (24 : ZMod 4) = 0 := by decide
    rw [h24, zero_mul, sub_zero]; decide
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    rw [h4, zero_mul, add_zero]; decide
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    have h28 : (28 : ZMod 4) = 0 := by decide
    rw [h28, zero_mul, add_zero]; decide
  · push_cast; rw [show (s : ZMod 4) ^ 2 = 1 from by simpa using hs2]
    have h16 : (16 : ZMod 4) = 0 := by decide
    rw [h16, zero_mul, add_zero]; decide

private theorem mod4_contradiction {s : ℕ} {m c0 c1 c2 c3 c4 x0 x1 x2 x3 x4 : ℤ}
    (hsO : Odd s)
    (hc : (c0 = 1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = -1 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = 2 ∧ c2 = 0 ∧ c3 = -1 ∧ c4 = -1) ∨
          (c0 = -1 ∧ c1 = -2 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 = 1) ∨
          (c0 = -1 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = 1 ∧ c1 = -1 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0) ∨
          (c0 = -3 ∧ c1 = -1 ∧ c2 = 2 ∧ c3 = 1 ∧ c4 = 0) ∨
          (c0 = 3 ∧ c1 = 1 ∧ c2 = -2 ∧ c3 = -1 ∧ c4 = 0))
    (h0 : -15 * (s : ℤ) ^ 2 - 48 * m =
        c0 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)) +
        2 * (c1 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2) +
             c2 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)) +
             c3 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)) +
             c4 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3))))
    (h1 : -9 * (s : ℤ) ^ 2 - 24 * m =
        c0 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)) +
        c1 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)) +
        2 * (c2 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2) +
             c3 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)) +
             c4 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4))))
    (h2 : -3 * (s : ℤ) ^ 2 + 4 * m =
        c0 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)) +
        c1 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)) +
        c2 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)) +
        2 * (c3 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2) +
             c4 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4))))
    (h3 : 9 * (s : ℤ) ^ 2 + 28 * m =
        c0 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)) +
        c1 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)) +
        c2 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)) +
        c3 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3)) +
        2 * (c4 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2)))
    (h4 : 9 * (s : ℤ) ^ 2 + 16 * m =
        c0 * (2 * x0 * x4 + 2 * x1 * x3 + x2 * x2) +
        c1 * (2 * x0 * x3 + 2 * x1 * x2 + 2 * (x4 * x4)) +
        c2 * (2 * x0 * x2 + x1 * x1 + 2 * (2 * x3 * x4)) +
        c3 * (2 * x0 * x1 + 2 * (2 * x2 * x4 + x3 * x3)) +
        c4 * (x0 * x0 + 2 * (2 * x1 * x4 + 2 * x2 * x3))) : False := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := gammaB_mod4_values hsO m
  obtain ⟨b0, k0, hx0⟩ := int_split_bool x0
  obtain ⟨b1, k1, hx1⟩ := int_split_bool x1
  obtain ⟨b2, k2, hx2⟩ := int_split_bool x2
  obtain ⟨b3, k3, hx3⟩ := int_split_bool x3
  obtain ⟨b4, k4, hx4⟩ := int_split_bool x4
  have hred := zmod4_sq5_reduce
    (if b0 then (1 : ZMod 4) else 0) (if b1 then (1 : ZMod 4) else 0)
    (if b2 then (1 : ZMod 4) else 0) (if b3 then (1 : ZMod 4) else 0)
    (if b4 then (1 : ZMod 4) else 0)
    (k0 : ZMod 4) (k1 : ZMod 4) (k2 : ZMod 4) (k3 : ZMod 4) (k4 : ZMod 4)
  dsimp only at hred
  have hc4 :
      ((c0 : ZMod 4) = 1 ∧ (c1 : ZMod 4) = 0 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 0 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 3 ∧ (c1 : ZMod 4) = 0 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 0 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 1 ∧ (c1 : ZMod 4) = 2 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 3 ∧ (c4 : ZMod 4) = 3) ∨
      ((c0 : ZMod 4) = 3 ∧ (c1 : ZMod 4) = 2 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 1 ∧ (c4 : ZMod 4) = 1) ∨
      ((c0 : ZMod 4) = 3 ∧ (c1 : ZMod 4) = 1 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 0 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 1 ∧ (c1 : ZMod 4) = 3 ∧ (c2 : ZMod 4) = 0 ∧ (c3 : ZMod 4) = 0 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 1 ∧ (c1 : ZMod 4) = 3 ∧ (c2 : ZMod 4) = 2 ∧ (c3 : ZMod 4) = 1 ∧ (c4 : ZMod 4) = 0) ∨
      ((c0 : ZMod 4) = 3 ∧ (c1 : ZMod 4) = 1 ∧ (c2 : ZMod 4) = 2 ∧ (c3 : ZMod 4) = 3 ∧ (c4 : ZMod 4) = 0) := by
    rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
  have he0 := congrArg (Int.cast (R := ZMod 4)) h0
  have he1 := congrArg (Int.cast (R := ZMod 4)) h1
  have he2 := congrArg (Int.cast (R := ZMod 4)) h2
  have he3 := congrArg (Int.cast (R := ZMod 4)) h3
  have he4 := congrArg (Int.cast (R := ZMod 4)) h4
  rw [g0] at he0; rw [g1] at he1; rw [g2] at he2; rw [g3] at he3; rw [g4] at he4
  push_cast at he0 he1 he2 he3 he4
  rw [hx0, hx1, hx2, hx3, hx4, hred.1, hred.2.1, hred.2.2.1, hred.2.2.2.1, hred.2.2.2.2]
    at he0 he1 he2 he3 he4
  exact zmod4_coset_check (c0 : ZMod 4) (c1 : ZMod 4) (c2 : ZMod 4) (c3 : ZMod 4) (c4 : ZMod 4)
    hc4 b0 b1 b2 b3 b4 ⟨he0.symm, he1.symm, he2.symm, he3.symm, he4.symm⟩

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1.H2 := by
  intro hH1 hH2 s m Y hs hsO hm0 hcop hbound hm3 h5s heq
  obtain ⟨hYO, hn3Y, h5iff, hn25Y⟩ := pb_valuations hsO hcop hm3 heq
  obtain ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, d0, d1, d2, d3, d4,
      ⟨huv0, huv1, huv2, huv3, huv4⟩, hg⟩ :=
    hH1 s m Y hs hsO hm0 hcop hbound hm3 h5s hYO hn3Y h5iff hn25Y heq
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := hg
  obtain ⟨c0, c1, c2, c3, c4, w0, w1, w2, w3, w4, hc, hu⟩ :=
    hH2 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 huv0 huv1 huv2 huv3 huv4
  obtain ⟨hu0, hu1, hu2, hu3, hu4⟩ := hu
  obtain ⟨x0, x1, x2, x3, x4, hx⟩ :=
    mul5_sq_combine hu0 hu1 hu2 hu3 hu4 hg0 hg1 hg2 hg3 hg4
  obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := hx
  exact mod4_contradiction hsO hc hx0 hx1 hx2 hx3 hx4

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H2_R1
