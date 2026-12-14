import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1

-- Reduction wp-unique-games-conjecture.R1.H2.R1.H1.R1.H1.R1 of step wp-unique-games-conjecture.R1.H2.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Integer Fourier-Character Bias and Dyadic-Completeness Reduction for 3LIN Hardness

Converts the rational 3LIN satisfaction fraction `success t a` into its exact `±1`-character
Fourier representation `1/2 + bias(t, a) / (2 * |r|)` over `ℤ` and discretizes arbitrary
completeness error `ξ ∈ (0, 1/100)` to dyadic parameters `1 / 2^k` (`k ≥ 7`). Proving this
bridge (`H1`) eliminates `ℚ`, division, `countP`, `xor`, and continuous rational `ξ` from the
distinct-variable 3LIN NP-hardness obligation (`H2`), leaving pure integer character-correlation
bounds matching Hastad's Fourier analysis of the Long Code test.
-/

namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H1_R1

open OMA.S_wp_unique_games_conjecture

/-- Exact `±1`-character Fourier formula for 3LIN satisfaction fraction and dyadic
discretization of rational completeness error `ξ > 0` by `1 / 2^k` with `k ≥ 7`. -/
def H1 : Prop :=
  (∀ (t : (n : ℕ) × {r : List (Fin n × Fin n × Fin n × Bool) // r ≠ []}) (a : Fin t.1 → Bool),
    (t.2.val.countP (fun e => (xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2) : ℚ) /
      t.2.val.length =
    (1 : ℚ) / 2 +
      ((t.2.val.map fun e =>
        (if a e.1 then (-1 : ℤ) else 1) * (if a e.2.1 then -1 else 1) *
        (if a e.2.2.1 then -1 else 1) * (if e.2.2.2 then -1 else 1)).sum : ℚ) /
      (2 * (t.2.val.length : ℚ))) ∧
  (∀ ξ : ℚ, 0 < ξ → ∃ k : ℕ, 7 ≤ k ∧ (1 : ℚ) / (2 : ℚ) ^ k ≤ ξ)

/-- Dyadic-completeness polynomial-time reduction from `Sat3` to distinct-variable 3LIN tables
stated purely in terms of integer `±1`-character correlation bounds. -/
def H2 : Prop :=
  let Table := (n : ℕ) × {r : List (Fin n × Fin n × Fin n × Bool) // r ≠ []}
  let bits := fun t : Table => ([t.1, t.2.val.length] ++ t.2.val.flatMap fun e =>
    [e.1.val, e.2.1.val, e.2.2.1.val, if e.2.2.2 then 1 else 0]).flatMap fun n =>
      List.replicate n true ++ [false]
  let distinct := fun t : Table =>
    ∀ e ∈ t.2.val, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1
  let bias := fun (t : Table) (a : Fin t.1 → Bool) =>
    (t.2.val.map fun e =>
      (if a e.1 then (-1 : ℤ) else 1) * (if a e.2.1 then -1 else 1) *
      (if a e.2.2.1 then -1 else 1) * (if e.2.2.2 then -1 else 1)).sum
  let Sat3 := fun x : List Bool => ∃ cs : List (Fin 3 → ℕ × Bool),
    x = (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t =>
      (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false] ∧
    ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2
  ∀ k : ℕ, 7 ≤ k → ∃ f : List Bool → Table,
    PolyTime id bits f ∧ ∀ x, distinct (f x) ∧
      (Sat3 x → ∃ a, ((2 : ℤ) ^ k - 2) * ((f x).2.val.length : ℤ) ≤ (2 : ℤ) ^ k * bias (f x) a) ∧
      (¬Sat3 x → ∀ a, 5 * bias (f x) a ≤ 3 * ((f x).2.val.length : ℤ))

theorem main : H1 → H2 → OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨hfourier, hdyad⟩ h2 ξ hξ _
  obtain ⟨k, hk7, hkξ⟩ := hdyad ξ hξ
  obtain ⟨f, hf, hspec⟩ := h2 k hk7
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨hdist, hcomp, hsound⟩ := hspec x
  refine ⟨hdist, fun hsat => ?_, fun hnsat a => ?_⟩
  · obtain ⟨a, ha⟩ := hcomp hsat
    refine ⟨a, ?_⟩
    dsimp only at ha
    set B : ℤ := ((f x).2.val.map fun e =>
      (if a e.1 then (-1 : ℤ) else 1) * (if a e.2.1 then -1 else 1) *
      (if a e.2.2.1 then -1 else 1) * (if e.2.2.2 then -1 else 1)).sum
    have hlen_pos : (0 : ℚ) < ((f x).2.val.length : ℚ) :=
      Nat.cast_pos.mpr (List.length_pos_of_ne_nil (f x).2.property)
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have h2L_pos : (0 : ℚ) < 2 * ((f x).2.val.length : ℚ) := by positivity
    have ha_q : ((2 : ℚ) ^ k - 2) * ((f x).2.val.length : ℚ) ≤ (2 : ℚ) ^ k * (B : ℚ) := by
      have h1 := (Int.cast_le (R := ℚ)).mpr ha
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at h1
      exact h1
    have hξ_mul : (1 : ℚ) ≤ ξ * (2 : ℚ) ^ k := (div_le_iff₀ hpow_pos).mp hkξ
    have hcoeff : (2 : ℚ) ^ k * (1 - 2 * ξ) ≤ (2 : ℚ) ^ k - 2 := by
      have hexp : (2 : ℚ) ^ k * (1 - 2 * ξ) = (2 : ℚ) ^ k - 2 * (ξ * (2 : ℚ) ^ k) := by ring
      linarith
    have hbias_mul : (2 : ℚ) ^ k * ((1 - 2 * ξ) * ((f x).2.val.length : ℚ)) ≤
        (2 : ℚ) ^ k * (B : ℚ) := by
      have hmul : (2 : ℚ) ^ k * ((1 - 2 * ξ) * ((f x).2.val.length : ℚ)) =
          ((2 : ℚ) ^ k * (1 - 2 * ξ)) * ((f x).2.val.length : ℚ) := by ring
      rw [hmul]
      exact le_trans (mul_le_mul_of_nonneg_right hcoeff hlen_pos.le) ha_q
    have hbias : (1 - 2 * ξ) * ((f x).2.val.length : ℚ) ≤ (B : ℚ) :=
      le_of_mul_le_mul_left hbias_mul hpow_pos
    have hdiv : (1 : ℚ) / 2 - ξ ≤ (B : ℚ) / (2 * ((f x).2.val.length : ℚ)) := by
      rw [le_div_iff₀ h2L_pos]
      have hring : ((1 : ℚ) / 2 - ξ) * (2 * ((f x).2.val.length : ℚ)) =
          (1 - 2 * ξ) * ((f x).2.val.length : ℚ) := by ring
      linarith
    dsimp only
    rw [hfourier (f x) a]
    change (1 : ℚ) - ξ ≤ (1 : ℚ) / 2 + (B : ℚ) / (2 * ((f x).2.val.length : ℚ))
    linarith
  · have ha := hsound hnsat a
    dsimp only at ha
    set B : ℤ := ((f x).2.val.map fun e =>
      (if a e.1 then (-1 : ℤ) else 1) * (if a e.2.1 then -1 else 1) *
      (if a e.2.2.1 then -1 else 1) * (if e.2.2.2 then -1 else 1)).sum
    have h2L_pos : (0 : ℚ) < 2 * ((f x).2.val.length : ℚ) := by
      have hlen_pos : (0 : ℚ) < ((f x).2.val.length : ℚ) :=
        Nat.cast_pos.mpr (List.length_pos_of_ne_nil (f x).2.property)
      positivity
    have ha_q : 5 * (B : ℚ) ≤ 3 * ((f x).2.val.length : ℚ) := by
      have h1 := (Int.cast_le (R := ℚ)).mpr ha
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h1
      exact h1
    have hdiv : (B : ℚ) / (2 * ((f x).2.val.length : ℚ)) ≤ 3 / 10 := by
      rw [div_le_iff₀ h2L_pos]
      linarith
    dsimp only
    rw [hfourier (f x) a]
    change (1 : ℚ) / 2 + (B : ℚ) / (2 * ((f x).2.val.length : ℚ)) ≤ 4 / 5
    linarith

end OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H1_R1
