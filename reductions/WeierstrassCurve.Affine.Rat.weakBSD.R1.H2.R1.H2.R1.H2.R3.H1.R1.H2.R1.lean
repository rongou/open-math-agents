import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R1.H2
-- Credit: @hafidh561
--
-- The target bounds the Mordell-Weil rank plus the dyadic dimension of the
-- persistently 2-divisible classes of order two by `a + 1`, where `a >= 2` is
-- the order of the L-series at `s = 1`.  Two independent inputs are separated:
--
-- H1: the one-sided weak BSD rank inequality with a one-step slack,
--     `rk E(Q) <= ord_{s=1} L(E,s) + 1` (the classical rank comparison of
--     [DD2010], Conjecture 2.1, in the direction rank <= analytic rank).
-- H2: the 2-primary component of the Tate-Shafarevich group has bounded
--     exponent; this is what makes the persistently 2-divisible classes of
--     order two vanish (a consequence of the Cassels-Tate pairing; the
--     finiteness of Sha would give it directly).
--
-- The dyadic term in the target is *proved* here from H2: a bounded exponent
-- kills every class that is divisible by arbitrarily high powers of two.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1_H2_R1

open WeierstrassCurve

/-- One-sided weak BSD rank inequality over `Q`, with one step of slack. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
  Module.finrank ℤ E.Point ≤ a + 1

/-- The 2-primary part of the Tate-Shafarevich group has bounded exponent. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  ∃ b : ℕ, ∀ x : E.tateShafarevich,
    (∃ k : ℕ, (2 ^ k : ℕ) • x = 0) → (2 ^ b : ℕ) • x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1.H2 := by
  intro h1 h2 E hE L a hL ha ha2
  obtain ⟨b, hb⟩ := h2 E
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  have hzero : ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 →
      (∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x) → x = 0 := by
    intro x hx2 hdiv
    obtain ⟨y, hy⟩ := hdiv b
    have htor : (2 ^ (b + 1) : ℕ) • y = 0 := by
      rw [pow_succ', mul_smul, hy]
      exact hx2
    have hzy : (2 ^ b : ℕ) • y = 0 := hb y ⟨b + 1, htor⟩
    rw [← hy, hzy]
  have hsub : Subsingleton V := by
    constructor
    rintro ⟨x, hx2, hdiv⟩ ⟨y, hy2, hydiv⟩
    have hxy : x = y := by rw [hzero x hx2 hdiv, hzero y hy2 hydiv]
    exact Subtype.ext hxy
  haveI := hsub
  haveI : Nonempty V := ⟨⟨0, by simp, fun _ => ⟨0, by simp⟩⟩⟩
  have hcard : Nat.card V = 1 := Nat.card_unique
  have hlog : Nat.log 2 (Nat.card V) = 0 := by
    rw [hcard]
    exact Nat.log_one_right 2
  change Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ≤ a + 1
  have hrank := h1 E L a hL ha ha2
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1_H2_R1
