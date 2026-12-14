import OMAReductions.R_oeis_a282871_R1

theorem a282871_small : OMA.S_oeis_a282871.a 0 = 1 ∧ OMA.S_oeis_a282871.a 1 = 0 ∧ OMA.S_oeis_a282871.a 2 = 11 ∧ OMA.S_oeis_a282871.a 3 = 1 ∧ OMA.S_oeis_a282871.a 4 = 1110 ∧ OMA.S_oeis_a282871.a 5 = 110 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem a282871_cell (n : ℕ) (x y : ℤ) (c l r d u : Bool) (hc : OMA.S_oeis_a282871.state n x y = c) (hl : OMA.S_oeis_a282871.state n (x - 1) y = l) (hr : OMA.S_oeis_a282871.state n (x + 1) y = r) (hd : OMA.S_oeis_a282871.state n x (y - 1) = d) (hu : OMA.S_oeis_a282871.state n x (y + 1) = u) : OMA.S_oeis_a282871.state (n + 1) x y = Nat.testBit 617 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) := by
  show OMA.S_oeis_a282871.step (OMA.S_oeis_a282871.state n) x y = _
  unfold OMA.S_oeis_a282871.step
  rw [hc, hl, hr, hd, hu]

theorem a282871_s0 (x y : ℤ) (h : ¬(x = 0 ∧ y = 0)) : OMA.S_oeis_a282871.state 0 x y = false := by
  show decide (x = 0 ∧ y = 0) = false
  exact decide_eq_false h

theorem a282871_bg (n : ℕ) (hn : 1 ≤ n) : ∀ x y : ℤ, ((n:ℤ) < x + y ∨ (n:ℤ) < x - y ∨ (n:ℤ) < -x + y ∨ (n:ℤ) < -x - y) → OMA.S_oeis_a282871.state n x y = true := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro x y h
    exact (a282871_cell 0 x y false false false false false
      (a282871_s0 x y (by omega)) (a282871_s0 (x - 1) y (by omega))
      (a282871_s0 (x + 1) y (by omega)) (a282871_s0 x (y - 1) (by omega))
      (a282871_s0 x (y + 1) (by omega))).trans (by decide)
  | succ n hn ih =>
    intro x y h
    exact (a282871_cell n x y true true true true true
      (ih x y (by omega)) (ih (x - 1) y (by omega)) (ih (x + 1) y (by omega))
      (ih x (y - 1) (by omega)) (ih x (y + 1) (by omega))).trans (by decide)

theorem a282871_symy (n : ℕ) : ∀ x y : ℤ, OMA.S_oeis_a282871.state n x (-y) = OMA.S_oeis_a282871.state n x y := by
  induction n with
  | zero =>
    intro x y
    show decide (x = 0 ∧ -y = 0) = decide (x = 0 ∧ y = 0)
    simp
  | succ n ih =>
    intro x y
    rw [a282871_cell n x (-y) (OMA.S_oeis_a282871.state n x y) (OMA.S_oeis_a282871.state n (x - 1) y)
        (OMA.S_oeis_a282871.state n (x + 1) y) (OMA.S_oeis_a282871.state n x (y + 1))
        (OMA.S_oeis_a282871.state n x (y - 1))
        (ih x y) (ih (x - 1) y) (ih (x + 1) y)
        (by rw [show -y - 1 = -(y + 1) by ring]; exact ih x (y + 1))
        (by rw [show -y + 1 = -(y - 1) by ring]; exact ih x (y - 1)),
      a282871_cell n x y (OMA.S_oeis_a282871.state n x y) (OMA.S_oeis_a282871.state n (x - 1) y)
        (OMA.S_oeis_a282871.state n (x + 1) y) (OMA.S_oeis_a282871.state n x (y - 1))
        (OMA.S_oeis_a282871.state n x (y + 1)) rfl rfl rfl rfl rfl]
    congr 1
    ring

theorem a282871_symx (n : ℕ) : ∀ x y : ℤ, OMA.S_oeis_a282871.state n (-x) y = OMA.S_oeis_a282871.state n x y := by
  induction n with
  | zero =>
    intro x y
    show decide (-x = 0 ∧ y = 0) = decide (x = 0 ∧ y = 0)
    simp
  | succ n ih =>
    intro x y
    rw [a282871_cell n (-x) y (OMA.S_oeis_a282871.state n x y) (OMA.S_oeis_a282871.state n (x + 1) y)
        (OMA.S_oeis_a282871.state n (x - 1) y) (OMA.S_oeis_a282871.state n x (y - 1))
        (OMA.S_oeis_a282871.state n x (y + 1))
        (ih x y)
        (by rw [show -x - 1 = -(x + 1) by ring]; exact ih (x + 1) y)
        (by rw [show -x + 1 = -(x - 1) by ring]; exact ih (x - 1) y)
        (ih x (y - 1)) (ih x (y + 1)),
      a282871_cell n x y (OMA.S_oeis_a282871.state n x y) (OMA.S_oeis_a282871.state n (x - 1) y)
        (OMA.S_oeis_a282871.state n (x + 1) y) (OMA.S_oeis_a282871.state n x (y - 1))
        (OMA.S_oeis_a282871.state n x (y + 1)) rfl rfl rfl rfl rfl]
    congr 1
    ring

theorem a282871_swap (n : ℕ) : ∀ x y : ℤ, OMA.S_oeis_a282871.state n y x = OMA.S_oeis_a282871.state n x y := by
  induction n with
  | zero =>
    intro x y
    show decide (y = 0 ∧ x = 0) = decide (x = 0 ∧ y = 0)
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  | succ n ih =>
    intro x y
    rw [a282871_cell n y x (OMA.S_oeis_a282871.state n x y) (OMA.S_oeis_a282871.state n x (y - 1))
        (OMA.S_oeis_a282871.state n x (y + 1)) (OMA.S_oeis_a282871.state n (x - 1) y)
        (OMA.S_oeis_a282871.state n (x + 1) y)
        (ih x y) (ih x (y - 1)) (ih x (y + 1)) (ih (x - 1) y) (ih (x + 1) y),
      a282871_cell n x y (OMA.S_oeis_a282871.state n x y) (OMA.S_oeis_a282871.state n (x - 1) y)
        (OMA.S_oeis_a282871.state n (x + 1) y) (OMA.S_oeis_a282871.state n x (y - 1))
        (OMA.S_oeis_a282871.state n x (y + 1)) rfl rfl rfl rfl rfl]
    congr 1
    ring

theorem a282871_symy' (n : ℕ) (x y y' : ℤ) (h : y' = -y) : OMA.S_oeis_a282871.state n x y' = OMA.S_oeis_a282871.state n x y := by
  subst h
  exact a282871_symy n x y

theorem a282871_symx' (n : ℕ) (x x' y : ℤ) (h : x' = -x) : OMA.S_oeis_a282871.state n x' y = OMA.S_oeis_a282871.state n x y := by
  subst h
  exact a282871_symx n x y

theorem a282871_axis_nb (n : ℕ) (x y : ℤ) (hx : x = 0) (hy : y = 1 ∨ y = -1) : OMA.S_oeis_a282871.state n x y = OMA.S_oeis_a282871.state n (-1) 0 := by
  subst hx
  have h1 : OMA.S_oeis_a282871.state n 0 1 = OMA.S_oeis_a282871.state n (-1) 0 := by
    rw [a282871_symx n 1 0]
    exact a282871_swap n 1 0
  rcases hy with hy | hy
  · subst hy; exact h1
  · subst hy; rw [a282871_symy n 0 1]; exact h1

theorem a282871_m12 (n : ℕ) : OMA.S_oeis_a282871.state n (-1) 2 = OMA.S_oeis_a282871.state n (-2) 1 := by
  rw [a282871_symx n 1 2, a282871_symx n 2 1]
  exact a282871_swap n 2 1

theorem a282871_inv (n : ℕ) (hn : 4 ≤ n) : (∀ x y : ℤ, y = 0 → -(n:ℤ) + 2 * ((n:ℤ) % 2) < x → x < 0 → OMA.S_oeis_a282871.state n x y = true) ∧ (∀ x y : ℤ, y = 0 → -(n:ℤ) ≤ x → x ≤ 0 → (x = 0 ∨ x ≤ -(n:ℤ) + 2 * ((n:ℤ) % 2)) → OMA.S_oeis_a282871.state n x y = false) ∧ (∀ x y : ℤ, x = -1 → y = 1 → OMA.S_oeis_a282871.state n x y = false) ∧ (n % 2 = 0 → ∀ x y : ℤ, x = -(n:ℤ) + 1 → y = 1 → OMA.S_oeis_a282871.state n x y = true) ∧ (n % 2 = 1 → ∀ x y : ℤ, x = -(n:ℤ) + 1 → y = 1 → OMA.S_oeis_a282871.state n x y = false) ∧ ((n % 4 = 0 ∨ n % 4 = 1) → ∀ x y : ℤ, x = -(n:ℤ) + 2 → y = 2 → OMA.S_oeis_a282871.state n x y = true) ∧ ((n % 4 = 2 ∨ n % 4 = 3) → ∀ x y : ℤ, x = -(n:ℤ) + 2 → y = 2 → OMA.S_oeis_a282871.state n x y = false) ∧ (∀ x y : ℤ, x = -(n:ℤ) + 2 → y = 1 → OMA.S_oeis_a282871.state n x y = true) ∧ (n % 4 = 2 → ∀ x y : ℤ, x = -(n:ℤ) + 3 → y = 1 → OMA.S_oeis_a282871.state n x y = true) ∧ (n % 4 ≠ 2 → ∀ x y : ℤ, x = -(n:ℤ) + 3 → y = 1 → OMA.S_oeis_a282871.state n x y = false) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hy h1 h2
      subst hy
      have h3 : -3 ≤ x := by omega
      interval_cases x <;> decide +kernel
    · intro x y hy h1 h2 h3
      subst hy
      rcases h3 with h3 | h3
      · subst h3; decide +kernel
      · have hx : x = -4 := by omega
        subst hx; decide +kernel
    · intro x y hx hy; subst hx hy; decide +kernel
    · intro _ x y hx hy; subst hx hy; decide +kernel
    · intro hp; exfalso; omega
    · intro _ x y hx hy; subst hx hy; decide +kernel
    · intro hp; exfalso; omega
    · intro x y hx hy; subst hx hy; decide +kernel
    · intro hp; exfalso; omega
    · intro _ x y hx hy; subst hx hy; decide +kernel
  | succ n hn ih =>
    obtain ⟨hAon, hAoff, hB, hD1on, hD1off, hD2on, hD2off, hE1, hF1on, hF1off⟩ := ih
    have bg : ∀ x y : ℤ, ((n:ℤ) < x + y ∨ (n:ℤ) < x - y ∨ (n:ℤ) < -x + y ∨ (n:ℤ) < -x - y) →
        OMA.S_oeis_a282871.state n x y = true := a282871_bg n (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hy h1 h2
      subst hy
      rcases (show x = -1 ∨ (x ≤ -2 ∧ -(n:ℤ) + 2 * ((n:ℤ) % 2) + 2 ≤ x) ∨
          (n % 2 = 1 ∧ (x = -(n:ℤ) ∨ x = -(n:ℤ) + 1 ∨ x = -(n:ℤ) + 2 ∨ x = -(n:ℤ) + 3)) by omega)
        with hx | hx | ⟨hp, hx | hx | hx | hx⟩
      · exact (a282871_cell n x 0 true true false false false
          (hAon x 0 rfl (by omega) (by omega))
          (hAon (x - 1) 0 rfl (by omega) (by omega))
          (hAoff (x + 1) 0 rfl (by omega) (by omega) (Or.inl (by omega)))
          ((a282871_symy' n x 1 (0 - 1) (by omega)).trans (hB x 1 hx rfl))
          (hB x (0 + 1) hx (by omega))).trans (by decide)
      · rw [a282871_cell n x 0 true true true (OMA.S_oeis_a282871.state n x 1) (OMA.S_oeis_a282871.state n x 1)
          (hAon x 0 rfl (by omega) (by omega))
          (hAon (x - 1) 0 rfl (by omega) (by omega))
          (hAon (x + 1) 0 rfl (by omega) (by omega))
          (a282871_symy' n x 1 (0 - 1) (by omega))
          (congrArg (OMA.S_oeis_a282871.state n x) (by norm_num))]
        generalize OMA.S_oeis_a282871.state n x 1 = v
        cases v <;> decide
      · exact (a282871_cell n x 0 false true false true true
          (hAoff x 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (bg (x - 1) 0 (by omega))
          (hAoff (x + 1) 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (bg x (0 - 1) (by omega))
          (bg x (0 + 1) (by omega))).trans (by decide)
      · exact (a282871_cell n x 0 false false false false false
          (hAoff x 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (hAoff (x - 1) 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (hAoff (x + 1) 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          ((a282871_symy' n x 1 (0 - 1) (by omega)).trans (hD1off hp x 1 hx rfl))
          (hD1off hp x (0 + 1) hx (by omega))).trans (by decide)
      · exact (a282871_cell n x 0 false false true true true
          (hAoff x 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (hAoff (x - 1) 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (hAon (x + 1) 0 rfl (by omega) (by omega))
          ((a282871_symy' n x 1 (0 - 1) (by omega)).trans (hE1 x 1 hx rfl))
          (hE1 x (0 + 1) hx (by omega))).trans (by decide)
      · exact (a282871_cell n x 0 true false true false false
          (hAon x 0 rfl (by omega) (by omega))
          (hAoff (x - 1) 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (hAon (x + 1) 0 rfl (by omega) (by omega))
          ((a282871_symy' n x 1 (0 - 1) (by omega)).trans (hF1off (by omega) x 1 hx rfl))
          (hF1off (by omega) x (0 + 1) hx (by omega))).trans (by decide)
    · intro x y hy h1 h2 h3
      subst hy
      rcases (show x = 0 ∨ x = -(n:ℤ) - 1 ∨ (n % 2 = 0 ∧ (x = -(n:ℤ) ∨ x = -(n:ℤ) + 1)) by omega)
        with hx | hx | ⟨hp, hx | hx⟩
      · exact (a282871_cell n x 0 false true true true true
          (hAoff x 0 rfl (by omega) (by omega) (Or.inl hx))
          (hAon (x - 1) 0 rfl (by omega) (by omega))
          ((a282871_symx' n (-1) (x + 1) 0 (by omega)).trans (hAon (-1) 0 rfl (by omega) (by omega)))
          ((a282871_axis_nb n x (0 - 1) hx (Or.inr (by omega))).trans (hAon (-1) 0 rfl (by omega) (by omega)))
          ((a282871_axis_nb n x (0 + 1) hx (Or.inl (by omega))).trans (hAon (-1) 0 rfl (by omega) (by omega)))).trans (by decide)
      · exact (a282871_cell n x 0 true true false true true
          (bg x 0 (by omega))
          (bg (x - 1) 0 (by omega))
          (hAoff (x + 1) 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (bg x (0 - 1) (by omega))
          (bg x (0 + 1) (by omega))).trans (by decide)
      · exact (a282871_cell n x 0 false true true true true
          (hAoff x 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (bg (x - 1) 0 (by omega))
          (hAon (x + 1) 0 rfl (by omega) (by omega))
          (bg x (0 - 1) (by omega))
          (bg x (0 + 1) (by omega))).trans (by decide)
      · exact (a282871_cell n x 0 true false true true true
          (hAon x 0 rfl (by omega) (by omega))
          (hAoff (x - 1) 0 rfl (by omega) (by omega) (Or.inr (by omega)))
          (hAon (x + 1) 0 rfl (by omega) (by omega))
          ((a282871_symy' n x 1 (0 - 1) (by omega)).trans (hD1on hp x 1 hx rfl))
          (hD1on hp x (0 + 1) hx (by omega))).trans (by decide)
    · intro x y hx hy
      subst hx hy
      rw [a282871_cell n (-1) 1 false (OMA.S_oeis_a282871.state n (-2) 1) true true (OMA.S_oeis_a282871.state n (-2) 1)
        (hB (-1) 1 rfl rfl)
        (by norm_num)
        ((a282871_axis_nb n (-1 + 1) 1 (by norm_num) (Or.inl rfl)).trans (hAon (-1) 0 rfl (by omega) (by omega)))
        (hAon (-1) (1 - 1) (by norm_num) (by omega) (by omega))
        (by rw [show (1:ℤ) + 1 = 2 by norm_num]; exact a282871_m12 n)]
      generalize OMA.S_oeis_a282871.state n (-2) 1 = v
      cases v <;> decide
    · intro hp x y hx hy
      exact (a282871_cell n x y true true false false true
        (bg x y (by omega))
        (bg (x - 1) y (by omega))
        (hD1off (by omega) (x + 1) y (by omega) hy)
        (hAoff x (y - 1) (by omega) (by omega) (by omega) (Or.inr (by omega)))
        (bg x (y + 1) (by omega))).trans (by decide)
    · intro hp x y hx hy
      exact (a282871_cell n x y true true true false true
        (bg x y (by omega))
        (bg (x - 1) y (by omega))
        (hD1on (by omega) (x + 1) y (by omega) hy)
        (hAoff x (y - 1) (by omega) (by omega) (by omega) (Or.inr (by omega)))
        (bg x (y + 1) (by omega))).trans (by decide)
    · intro hp x y hx hy
      rcases (show n % 4 = 3 ∨ n % 4 = 0 by omega) with h4 | h4
      · exact (a282871_cell n x y true true false false true
          (bg x y (by omega))
          (bg (x - 1) y (by omega))
          (hD2off (Or.inr h4) (x + 1) y (by omega) hy)
          (hD1off (by omega) x (y - 1) (by omega) (by omega))
          (bg x (y + 1) (by omega))).trans (by decide)
      · exact (a282871_cell n x y true true true true true
          (bg x y (by omega))
          (bg (x - 1) y (by omega))
          (hD2on (Or.inl h4) (x + 1) y (by omega) hy)
          (hD1on (by omega) x (y - 1) (by omega) (by omega))
          (bg x (y + 1) (by omega))).trans (by decide)
    · intro hp x y hx hy
      rcases (show n % 4 = 1 ∨ n % 4 = 2 by omega) with h4 | h4
      · exact (a282871_cell n x y true true true false true
          (bg x y (by omega))
          (bg (x - 1) y (by omega))
          (hD2on (Or.inr h4) (x + 1) y (by omega) hy)
          (hD1off (by omega) x (y - 1) (by omega) (by omega))
          (bg x (y + 1) (by omega))).trans (by decide)
      · exact (a282871_cell n x y true true false true true
          (bg x y (by omega))
          (bg (x - 1) y (by omega))
          (hD2off (Or.inl h4) (x + 1) y (by omega) hy)
          (hD1on (by omega) x (y - 1) (by omega) (by omega))
          (bg x (y + 1) (by omega))).trans (by decide)
    · intro x y hx hy
      rcases Nat.mod_two_eq_zero_or_one n with hp | hp
      · exact (a282871_cell n x y true true true true true
          (hD1on hp x y (by omega) hy)
          (bg (x - 1) y (by omega))
          (hE1 (x + 1) y (by omega) hy)
          (hAon x (y - 1) (by omega) (by omega) (by omega))
          (bg x (y + 1) (by omega))).trans (by decide)
      · exact (a282871_cell n x y false true true false true
          (hD1off hp x y (by omega) hy)
          (bg (x - 1) y (by omega))
          (hE1 (x + 1) y (by omega) hy)
          (hAoff x (y - 1) (by omega) (by omega) (by omega) (Or.inr (by omega)))
          (bg x (y + 1) (by omega))).trans (by decide)
    · intro hp x y hx hy
      have h4 : n % 4 = 1 := by omega
      exact (a282871_cell n x y true false false false true
        (hE1 x y (by omega) hy)
        (hD1off (by omega) (x - 1) y (by omega) hy)
        (hF1off (by omega) (x + 1) y (by omega) hy)
        (hAoff x (y - 1) (by omega) (by omega) (by omega) (Or.inr (by omega)))
        (hD2on (Or.inr h4) x (y + 1) (by omega) (by omega))).trans (by decide)
    · intro hp x y hx hy
      rcases (show n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h4 | h4 | h4
      · exact (a282871_cell n x y true true false true true
          (hE1 x y (by omega) hy)
          (hD1on (by omega) (x - 1) y (by omega) hy)
          (hF1off (by omega) (x + 1) y (by omega) hy)
          (hAon x (y - 1) (by omega) (by omega) (by omega))
          (hD2on (Or.inl h4) x (y + 1) (by omega) (by omega))).trans (by decide)
      · exact (a282871_cell n x y true true true true false
          (hE1 x y (by omega) hy)
          (hD1on (by omega) (x - 1) y (by omega) hy)
          (hF1on h4 (x + 1) y (by omega) hy)
          (hAon x (y - 1) (by omega) (by omega) (by omega))
          (hD2off (Or.inl h4) x (y + 1) (by omega) (by omega))).trans (by decide)
      · exact (a282871_cell n x y true false false false false
          (hE1 x y (by omega) hy)
          (hD1off (by omega) (x - 1) y (by omega) hy)
          (hF1off (by omega) (x + 1) y (by omega) hy)
          (hAoff x (y - 1) (by omega) (by omega) (by omega) (Or.inr (by omega)))
          (hD2off (Or.inr h4) x (y + 1) (by omega) (by omega))).trans (by decide)

theorem a282871_axis_even (n : ℕ) (hn : 4 ≤ n) (hpar : n % 2 = 0) (x : ℤ) (hx1 : -(n : ℤ) ≤ x) (hx2 : x ≤ 0) : OMA.S_oeis_a282871.state n x 0 = (decide (x < 0) && decide (-(n : ℤ) < x)) := by
  obtain ⟨hAon, hAoff, -⟩ := a282871_inv n hn
  have key : OMA.S_oeis_a282871.state n x 0 = decide (x < 0 ∧ -(n:ℤ) < x) := by
    by_cases hc : x < 0 ∧ -(n:ℤ) < x
    · rw [decide_eq_true hc]
      exact hAon x 0 rfl (by omega) hc.1
    · rw [decide_eq_false hc]
      exact hAoff x 0 rfl hx1 hx2 (by omega)
  exact key.trans (by
    first
      | simp
      | (by_cases h1 : x < 0 <;> by_cases h2 : -(n:ℤ) < x <;> simp [h1, h2]))

theorem a282871_axis_odd (n : ℕ) (hn : 4 ≤ n) (hpar : n % 2 = 1) (x : ℤ) (hx1 : -(n : ℤ) ≤ x) (hx2 : x ≤ 0) : OMA.S_oeis_a282871.state n x 0 = (decide (x < 0) && decide (-(n : ℤ) + 2 < x)) := by
  obtain ⟨hAon, hAoff, -⟩ := a282871_inv n hn
  have hmod : ((n:ℤ) % 2) = 1 := by omega
  have key : OMA.S_oeis_a282871.state n x 0 = decide (x < 0 ∧ -(n:ℤ) + 2 < x) := by
    by_cases hc : x < 0 ∧ -(n:ℤ) + 2 < x
    · rw [decide_eq_true hc]
      exact hAon x 0 rfl (by omega) hc.1
    · rw [decide_eq_false hc]
      exact hAoff x 0 rfl hx1 hx2 (by omega)
  rw [key]
  first
    | simp
    | (by_cases h1 : x < 0 <;> by_cases h2 : -(n:ℤ) + 2 < x <;> simp [h1, h2])

theorem a282871_axis (n : ℕ) (hn : 4 ≤ n) (x : ℤ) (hx1 : -(n : ℤ) ≤ x) (hx2 : x ≤ 0) : OMA.S_oeis_a282871.state n x 0 = (decide (x < 0) && decide ((if n % 2 = 0 then -(n : ℤ) else -(n : ℤ) + 2) < x)) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h]
    exact a282871_axis_even n hn h x hx1 hx2
  · rw [if_neg (show ¬ (n % 2 = 0) by omega)]
    exact a282871_axis_odd n hn h x hx1 hx2

theorem a282871_geo (K : ℕ) (hK : 1 ≤ K) : (∑ j ∈ Finset.range K, (if 0 < j then (10:ℤ) ^ j else 0)) * 9 = 10 ^ K - 10 := by
  induction K, hK using Nat.le_induction with
  | base => norm_num [Finset.sum_range_one]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, if_pos (by omega), add_mul, ih, pow_succ]
    ring

theorem a282871_sumcond (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n + 1) (f : ℕ → Bool) (hf : ∀ j, j < n + 1 → f j = (decide (0 < j) && decide (j < K))) : (∑ j ∈ Finset.range (n + 1), ((f j).toNat : ℤ) * 10 ^ j) * 9 = 10 ^ K - 10 := by
  have key : ∀ m, K ≤ m → m ≤ n + 1 → ∑ j ∈ Finset.range m, ((f j).toNat : ℤ) * 10 ^ j = ∑ j ∈ Finset.range K, (if 0 < j then (10:ℤ) ^ j else 0) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hf j (by omega)]
      by_cases h0 : 0 < j
      · simp [h0, hj]
      · have hj0 : j = 0 := by omega
        subst hj0
        simp
    | succ m hm ih =>
      intro hm2
      rw [Finset.sum_range_succ, hf m (by omega), ih (by omega)]
      simp [show ¬ m < K by omega]
  rw [key (n + 1) hKn le_rfl]
  exact a282871_geo K hK

theorem a282871_formula (n : ℕ) (hn : 4 ≤ n) : (OMA.S_oeis_a282871.a n : ℤ) * 9 = if n % 2 = 0 then (10 : ℤ) ^ n - 10 else (10 : ℤ) ^ (n - 2) - 10 := by
  have h1 : (OMA.S_oeis_a282871.a n : ℤ) = ∑ j ∈ Finset.range (n + 1), ((OMA.S_oeis_a282871.state n (-(j:ℤ)) 0).toNat : ℤ) * 10 ^ j := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => ((OMA.S_oeis_a282871.state n (-(j:ℤ)) 0).toNat : ℤ) * 10 ^ j) (n + 1)]
    unfold OMA.S_oeis_a282871.a
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have e : n + 1 - 1 - i = n - i := by omega
    have e2 : -(((n - i : ℕ) : ℤ)) = (i:ℤ) - n := by
      rw [Nat.cast_sub (by omega)]; ring
    show (((OMA.S_oeis_a282871.state n ((i:ℤ) - n) 0).toNat * 10 ^ (n - i) : ℕ) : ℤ) = ((OMA.S_oeis_a282871.state n (-((n + 1 - 1 - i : ℕ) : ℤ)) 0).toNat : ℤ) * 10 ^ (n + 1 - 1 - i)
    rw [e, e2]
    push_cast
    ring
  rw [h1]
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · rw [if_pos hp]
    have hf : ∀ j, j < n + 1 → OMA.S_oeis_a282871.state n (-(j:ℤ)) 0 = (decide (0 < j) && decide (j < n)) := by
      intro j hj
      have c1 : (-(j:ℤ) < 0) ↔ 0 < j := by omega
      have c2 : (-(n:ℤ) < -(j:ℤ)) ↔ j < n := by omega
      rw [a282871_axis n hn (-(j:ℤ)) (by omega) (by omega), if_pos hp]
      simp only [c1, c2]
    exact a282871_sumcond n n (by omega) (by omega) (fun j => OMA.S_oeis_a282871.state n (-(j:ℤ)) 0) hf
  · rw [if_neg (by omega)]
    have hf : ∀ j, j < n + 1 → OMA.S_oeis_a282871.state n (-(j:ℤ)) 0 = (decide (0 < j) && decide (j < n - 2)) := by
      intro j hj
      have c1 : (-(j:ℤ) < 0) ↔ 0 < j := by omega
      have c2 : (-(n:ℤ) + 2 < -(j:ℤ)) ↔ j < n - 2 := by omega
      rw [a282871_axis n hn (-(j:ℤ)) (by omega) (by omega), if_neg (by omega)]
      simp only [c1, c2]
    exact a282871_sumcond n (n - 2) (by omega) (by omega) (fun j => OMA.S_oeis_a282871.state n (-(j:ℤ)) 0) hf

theorem a282871_rec (n : ℕ) (hn : 4 ≤ n) : (OMA.S_oeis_a282871.a (n + 2) : ℤ) = 100 * (OMA.S_oeis_a282871.a n : ℤ) + 110 := by
  have h1 := a282871_formula n hn
  have h2 := a282871_formula (n + 2) (by omega)
  have hp : (n + 2) % 2 = n % 2 := by omega
  rw [hp] at h2
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h] at h1 h2
    have e : (10:ℤ) ^ (n + 2) = 100 * 10 ^ n := by ring
    rw [e] at h2
    linarith
  · have h' : ¬ (n % 2 = 0) := by omega
    rw [if_neg h'] at h1 h2
    rw [show n + 2 - 2 = n by omega] at h2
    have e : (10:ℤ) ^ n = 100 * 10 ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega]
      rw [pow_add]; ring
    rw [e] at h2
    linarith

theorem a282871_ps_of_coeffs (f : ℕ → ℤ) (h0 : f 0 = 1) (h1 : f 1 = 0) (h2 : f 2 = 11) (h3 : f 3 = 1) (h4 : f 4 = 1110) (h5 : f 5 = 110) (hrec : ∀ n : ℕ, 4 ≤ n → f (n + 2) = 100 * f n + 110) : PowerSeries.mk f * ((1 - PowerSeries.X) * (1 - 10 * PowerSeries.X) * (1 + 10 * PowerSeries.X)) = (1 - PowerSeries.X - 89 * PowerSeries.X ^ 2 + 90 * PowerSeries.X ^ 3 + 9 * PowerSeries.X ^ 4 + 100 * PowerSeries.X ^ 6 : PowerSeries ℤ) := by
  have h6 : f 6 = 111110 := by
    have := hrec 4 le_rfl
    rw [h4] at this
    norm_num at this
    exact this
  have hc100 : (PowerSeries.C (R := ℤ) 100) = 100 := by first | exact map_ofNat _ 100 | simp
  have hc89 : (PowerSeries.C (R := ℤ) 89) = 89 := by first | exact map_ofNat _ 89 | simp
  have hc90 : (PowerSeries.C (R := ℤ) 90) = 90 := by first | exact map_ofNat _ 90 | simp
  have hc9 : (PowerSeries.C (R := ℤ) 9) = 9 := by first | exact map_ofNat _ 9 | simp
  have e1 : (PowerSeries.mk f * ((1 - PowerSeries.X) * (1 - 10 * PowerSeries.X) * (1 + 10 * PowerSeries.X)) : PowerSeries ℤ) = PowerSeries.mk f - PowerSeries.X ^ 1 * PowerSeries.mk f - PowerSeries.C (R := ℤ) 100 * (PowerSeries.X ^ 2 * PowerSeries.mk f) + PowerSeries.C (R := ℤ) 100 * (PowerSeries.X ^ 3 * PowerSeries.mk f) := by
    rw [hc100]
    ring
  have e2 : (1 - PowerSeries.X - 89 * PowerSeries.X ^ 2 + 90 * PowerSeries.X ^ 3 + 9 * PowerSeries.X ^ 4 + 100 * PowerSeries.X ^ 6 : PowerSeries ℤ) = 1 - PowerSeries.X ^ 1 - PowerSeries.C (R := ℤ) 89 * PowerSeries.X ^ 2 + PowerSeries.C (R := ℤ) 90 * PowerSeries.X ^ 3 + PowerSeries.C (R := ℤ) 9 * PowerSeries.X ^ 4 + PowerSeries.C (R := ℤ) 100 * PowerSeries.X ^ 6 := by
    rw [hc89, hc90, hc9, hc100]
    ring
  rw [e1, e2]
  refine PowerSeries.ext fun n => ?_
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have a1 : f (m + 7) = 100 * f (m + 5) + 110 := by
      have := hrec (m + 5) (by omega)
      first
        | exact this
        | (rw [show m + 5 + 2 = m + 7 by omega] at this; exact this)
        | simpa using this
    have a2 : f (m + 6) = 100 * f (m + 4) + 110 := by
      have := hrec (m + 4) (by omega)
      first
        | exact this
        | (rw [show m + 4 + 2 = m + 6 by omega] at this; exact this)
        | simpa using this
    have i1 : (1:ℕ) ≤ m + 7 := by omega
    have i2 : (2:ℕ) ≤ m + 7 := by omega
    have i3 : (3:ℕ) ≤ m + 7 := by omega
    have s1 : m + 7 - 1 = m + 6 := by omega
    have s2 : m + 7 - 2 = m + 5 := by omega
    have s3 : m + 7 - 3 = m + 4 := by omega
    have n0 : m + 7 ≠ 0 := by omega
    have n1 : m + 7 ≠ 1 := by omega
    have n2 : m + 7 ≠ 2 := by omega
    have n3 : m + 7 ≠ 3 := by omega
    have n4 : m + 7 ≠ 4 := by omega
    have n6 : m + 7 ≠ 6 := by omega
    have n0' : (0:ℕ) ≠ m + 7 := by omega
    have n1' : (1:ℕ) ≠ m + 7 := by omega
    have n2' : (2:ℕ) ≠ m + 7 := by omega
    have n3' : (3:ℕ) ≠ m + 7 := by omega
    have n4' : (4:ℕ) ≠ m + 7 := by omega
    have n6' : (6:ℕ) ≠ m + 7 := by omega
    (try simp only [i1, i2, i3, s1, s2, s3, n0, n1, n2, n3, n4, n6, n0', n1', n2', n3', n4', n6', if_true, if_false, ite_true, ite_false, mul_zero, mul_one, sub_zero, add_zero])
    first
      | linarith
      | (split_ifs <;> first | omega | linarith)
      | omega

theorem OMA.solution : OMA.R_oeis_a282871_R1.H1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a282871_small
  exact a282871_ps_of_coeffs (fun n => (OMA.S_oeis_a282871.a n : ℤ)) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4]) (by simp [h5]) (fun n hn => a282871_rec n hn)
