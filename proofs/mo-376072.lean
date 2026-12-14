import OMAStatements.S_mo_376072
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_376072

private theorem bezout_simple (p q : ℤ) (hg : Int.gcd p q = 1)
    (t₁ t₂ : ℝ) (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ < 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ < 1)
    (heq : torusEq (t₁ * (p : ℝ), t₁ * (q : ℝ)) (t₂ * (p : ℝ), t₂ * (q : ℝ))) :
    t₁ = t₂ := by
  rcases heq with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  have hbez : (Int.gcd p q : ℤ) = p * Int.gcdA p q + q * Int.gcdB p q :=
    Int.gcd_eq_gcd_ab p q
  rw [hg] at hbez
  have hbezR : (1 : ℝ) = (p : ℝ) * (Int.gcdA p q : ℝ) + (q : ℝ) * (Int.gcdB p q : ℝ) := by
    exact_mod_cast hbez
  set k : ℤ := m * Int.gcdA p q + n * Int.gcdB p q
  have hdiff : t₁ - t₂ = (k : ℝ) := by
    have hkR : (k : ℝ) = (m : ℝ) * (Int.gcdA p q : ℝ) + (n : ℝ) * (Int.gcdB p q : ℝ) := by
      dsimp only [k]; push_cast; ring
    rw [hkR, ← hm, ← hn]
    calc t₁ - t₂ = (t₁ - t₂) * 1 := by ring
      _ = (t₁ - t₂) * ((p : ℝ) * (Int.gcdA p q : ℝ) + (q : ℝ) * (Int.gcdB p q : ℝ)) := by
          rw [← hbezR]
      _ = (t₁ * (p : ℝ) - t₂ * (p : ℝ)) * (Int.gcdA p q : ℝ) +
          (t₁ * (q : ℝ) - t₂ * (q : ℝ)) * (Int.gcdB p q : ℝ) := by ring
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
  have hk_lt : (k : ℝ) < 1 := by linarith
  have hk_gtZ : (-1 : ℤ) < k := by exact_mod_cast hk_gt
  have hk_ltZ : k < 1 := by exact_mod_cast hk_lt
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero] at hdiff
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_376072.main := by
  refine ⟨bezout_simple, ?_⟩
  intro a b c ha hdet
  -- Pick N : ℕ large enough that a * (n + N) + b > 0 for all n ≥ 0
  let N : ℕ := Nat.ceil (|b| / a) + 1
  have hN : |b| / a < (N : ℝ) := by
    have h1 : |b| / a ≤ (Nat.ceil (|b| / a) : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) = (Nat.ceil (|b| / a) : ℝ) + 1 := by
      dsimp only [N]; push_cast; ring
    linarith
  have haN : |b| < a * (N : ℝ) := by linarith [(div_lt_iff₀ ha).mp hN]
  refine ⟨fun k => (((k + N : ℕ) : ℤ), (1 : ℤ)), ?_, ?_, ?_⟩
  · intro k
    simp
  · intro k
    unfold geoLen
    refine Real.sqrt_pos.mpr ?_
    dsimp only
    simp only [Int.cast_natCast, Int.cast_one]
    set x : ℝ := ((k + N : ℕ) : ℝ)
    have hquad : a * (a * x ^ 2 + 2 * b * x * 1 + c * 1 ^ 2) =
        (a * x + b) ^ 2 + (a * c - b ^ 2) := by ring
    have hpos : 0 < (a * x + b) ^ 2 + (a * c - b ^ 2) := by
      nlinarith [sq_nonneg (a * x + b)]
    nlinarith
  · intro k
    unfold geoLen
    refine Real.sqrt_lt_sqrt ?_ ?_
    · dsimp only
      simp only [Int.cast_natCast, Int.cast_one]
      set x : ℝ := ((k + N : ℕ) : ℝ)
      have hquad : a * (a * x ^ 2 + 2 * b * x * 1 + c * 1 ^ 2) =
          (a * x + b) ^ 2 + (a * c - b ^ 2) := by ring
      nlinarith [sq_nonneg (a * x + b)]
    · set x : ℝ := ((k + N : ℕ) : ℝ)
      have hx_ge : (N : ℝ) ≤ x := by
        dsimp only [x]; push_cast; linarith
      have hxb : 0 < a * x + b := by
        have h1 : -|b| ≤ b := neg_abs_le b
        have h2 : a * (N : ℝ) ≤ a * x := mul_le_mul_of_nonneg_left hx_ge ha.le
        linarith
      have hnext : (((k + 1 + N : ℕ) : ℤ) : ℝ) = x + 1 := by
        dsimp only [x]; push_cast; ring
      have hcurr : (((k + N : ℕ) : ℤ) : ℝ) = x := by
        dsimp only [x]; push_cast; ring
      rw [hnext, hcurr]
      simp only [Int.cast_one]
      nlinarith
