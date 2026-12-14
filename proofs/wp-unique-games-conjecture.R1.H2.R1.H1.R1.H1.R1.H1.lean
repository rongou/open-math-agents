import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H1_R1

-- Proof of wp-unique-games-conjecture.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `wp-unique-games-conjecture.R1.H2.R1.H1.R1.H1.R1.H1`

Proves the exact `±1`-character Fourier bias identity for arbitrary 3LIN tables and the dyadic
discretization bound `1 / 2^k ≤ ξ` with `k ≥ 7`.
-/

private lemma bool_parity_char_true {b1 b2 b3 b : Bool}
    (h : ((xor (xor b1 b2) b3) == b) = true) :
    (if b1 then (-1 : ℤ) else 1) * (if b2 then -1 else 1) *
      (if b3 then -1 else 1) * (if b then -1 else 1) = 1 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b <;> first | rfl | cases h

private lemma bool_parity_char_false {b1 b2 b3 b : Bool}
    (h : ((xor (xor b1 b2) b3) == b) = false) :
    (if b1 then (-1 : ℤ) else 1) * (if b2 then -1 else 1) *
      (if b3 then -1 else 1) * (if b then -1 else 1) = -1 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b <;> first | rfl | cases h

private lemma countP_bias_int {n : ℕ} (r : List (Fin n × Fin n × Fin n × Bool))
    (a : Fin n → Bool) :
    2 * (r.countP (fun e => (xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2) : ℤ) -
      (r.length : ℤ) =
    (r.map fun e =>
      (if a e.1 then (-1 : ℤ) else 1) * (if a e.2.1 then -1 else 1) *
      (if a e.2.2.1 then -1 else 1) * (if e.2.2.2 then -1 else 1)).sum := by
  induction r with
  | nil => simp
  | cons e rs ih =>
    cases hp : ((xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2)
    · have hval := bool_parity_char_false hp
      simp only [List.countP_cons, hp, Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons,
        List.map_cons, List.sum_cons, hval]
      push_cast
      linarith
    · have hval := bool_parity_char_true hp
      simp only [List.countP_cons, hp, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons,
        hval]
      push_cast
      linarith

private lemma fourier_success_eq
    (t : (n : ℕ) × {r : List (Fin n × Fin n × Fin n × Bool) // r ≠ []})
    (a : Fin t.1 → Bool) :
    (t.2.val.countP (fun e => (xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2) : ℚ) /
      t.2.val.length =
    (1 : ℚ) / 2 +
      ((t.2.val.map fun e =>
        (if a e.1 then (-1 : ℤ) else 1) * (if a e.2.1 then -1 else 1) *
        (if a e.2.2.1 then -1 else 1) * (if e.2.2.2 then -1 else 1)).sum : ℚ) /
      (2 * (t.2.val.length : ℚ)) := by
  have hlen : (t.2.val.length : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (List.length_pos_of_ne_nil t.2.property))
  have hint := countP_bias_int t.2.val a
  have hq : 2 * (t.2.val.countP
      (fun e => (xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2) : ℚ) -
      (t.2.val.length : ℚ) =
      ((t.2.val.map fun e =>
        (if a e.1 then (-1 : ℤ) else 1) * (if a e.2.1 then -1 else 1) *
        (if a e.2.2.1 then -1 else 1) * (if e.2.2.2 then -1 else 1)).sum : ℚ) := by
    rw [← hint]
    push_cast
    rfl
  rw [← hq]
  field_simp [hlen]
  ring

private lemma exists_dyadic_le (ξ : ℚ) (hξ : 0 < ξ) :
    ∃ k : ℕ, 7 ≤ k ∧ (1 : ℚ) / (2 : ℚ) ^ k ≤ ξ := by
  refine ⟨max 7 ξ.den, le_max_left 7 ξ.den, ?_⟩
  have hden_pos : (0 : ℚ) < (ξ.den : ℚ) := Nat.cast_pos.mpr ξ.pos
  have hnum_ge : (1 : ℚ) ≤ (ξ.num : ℚ) := by
    have hnum_pos : (0 : ℤ) < ξ.num := Rat.num_pos.mpr hξ
    exact_mod_cast (show (1 : ℤ) ≤ ξ.num by omega)
  have h1 : (1 : ℚ) / (ξ.den : ℚ) ≤ ξ := by
    conv_rhs => rw [← Rat.num_div_den ξ]
    exact div_le_div_of_nonneg_right hnum_ge hden_pos.le
  have hpow_ge : (ξ.den : ℚ) ≤ (2 : ℚ) ^ (max 7 ξ.den) := by
    have hnat : ξ.den ≤ 2 ^ (max 7 ξ.den) :=
      le_trans (le_max_right 7 ξ.den) (Nat.le_of_lt (max 7 ξ.den).lt_two_pow_self)
    exact_mod_cast hnat
  have h2 : (1 : ℚ) / (2 : ℚ) ^ (max 7 ξ.den) ≤ (1 : ℚ) / (ξ.den : ℚ) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    linarith
  exact le_trans h2 h1

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H1_R1.H1 :=
  ⟨fourier_success_eq, exists_dyadic_le⟩
