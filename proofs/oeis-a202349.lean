import OMAStatements.S_oeis_a202349

/-!
Answer (yes) to the question in OEIS A202349, following Charlie Neder's argument.

`6 a(n) = 7 * 2^(n+1) + e(n)` where `e` has period 6 with values -8, -10, -2, 8, 10, 2
(both sides satisfy the recurrence, since `2^n` and a 6-periodic sequence with this pattern
do). Hence the first and second differences are `(7 * 2^(n+1) + e(n+1) - e(n)) / 6` and
`(7 * 2^(n+1) + e(n+2) - 2 e(n+1) + e(n)) / 6`, each perturbation of absolute value at most 10.
Two of the three sequences agreeing at indices `i ≠ j` would force
`7 |2^(i+1) - 2^(j+1)| ≤ 20`, so `{i, j} = {0, 1}`, which is checked directly; at equal
indices the three perturbations differ (a check on `n mod 6`).
-/


open OMA.S_oeis_a202349

/-- The periodic part of `6 a(n) - 7 * 2^(n+1)`. -/
def e (n : ℕ) : ℤ :=
  match n % 6 with
  | 0 => -8
  | 1 => -10
  | 2 => -2
  | 3 => 8
  | 4 => 10
  | _ => 2

theorem e_mod (n : ℕ) : e n = e (n % 6) := by
  unfold e
  rw [Nat.mod_mod]

theorem e_shift (n k : ℕ) : e (n + k) = e ((n % 6 + k) % 6) := by
  rw [e_mod, e_mod ((n % 6 + k) % 6), Nat.mod_mod]
  congr 1
  omega

theorem e_rec (n : ℕ) : e (n + 3) = 3 * e (n + 2) - 3 * e (n + 1) + 2 * e n := by
  rw [e_shift n 3, e_shift n 2, e_shift n 1, e_mod n]
  have h := Nat.mod_lt n (show 6 > 0 by norm_num)
  interval_cases (n % 6) <;> rfl

theorem closed : ∀ n, 6 * a n = 7 * 2 ^ (n + 1) + e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | n + 3, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have h2 := ih (n + 2) (by omega)
      have hr : a (n + 3) = 3 * a (n + 2) - 3 * a (n + 1) + 2 * a n := rfl
      rw [hr, e_rec n]
      have p : (2 : ℤ) ^ (n + 3 + 1) = 8 * 2 ^ (n + 1) := by ring
      have p1 : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
      have p2 : (2 : ℤ) ^ (n + 2 + 1) = 4 * 2 ^ (n + 1) := by ring
      rw [p1] at h1
      rw [p2] at h2
      rw [p]
      linarith

/-- The perturbations of the first and second differences. -/
def e1 (n : ℕ) : ℤ := e (n + 1) - e n

def e2 (n : ℕ) : ℤ := e (n + 2) - 2 * e (n + 1) + e n

theorem closed1 (n : ℕ) : 6 * d1 n = 7 * 2 ^ (n + 1) + e1 n := by
  unfold d1 e1
  have h0 := closed n
  have h1 := closed (n + 1)
  have p : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
  rw [p] at h1
  linarith

theorem closed2 (n : ℕ) : 6 * d2 n = 7 * 2 ^ (n + 1) + e2 n := by
  unfold d2 e2
  have h0 := closed1 n
  have h1 := closed1 (n + 1)
  unfold e1 at h0 h1
  have p : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
  rw [p] at h1
  linarith

theorem E (n : ℕ) : (-10 ≤ e n ∧ e n ≤ 10) ∧ (-10 ≤ e1 n ∧ e1 n ≤ 10) ∧ (-10 ≤ e2 n ∧ e2 n ≤ 10) ∧
    e n ≠ e1 n ∧ e n ≠ e2 n ∧ e1 n ≠ e2 n := by
  unfold e1 e2
  rw [e_shift n 2, e_shift n 1, e_mod n]
  have h := Nat.mod_lt n (show 6 > 0 by norm_num)
  interval_cases (n % 6) <;> simp [e]

/-- `7 * 2^(x+1) + u = 7 * 2^(y+1) + v` with small `u, v` and `x < y` forces `x = 0, y = 1`. -/
theorem sep_lt (x y : ℕ) (u v : ℤ) (hu : -10 ≤ u ∧ u ≤ 10) (hv : -10 ≤ v ∧ v ≤ 10)
    (h : 7 * 2 ^ (x + 1) + u = 7 * 2 ^ (y + 1) + v) (hxy : x < y) : x = 0 ∧ y = 1 := by
  have hp : (2 : ℤ) ^ (x + 2) ≤ 2 ^ (y + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hq : (2 : ℤ) ^ (x + 2) = 2 * 2 ^ (x + 1) := by ring
  have hx : x = 0 := by
    by_contra hx
    have : (2 : ℤ) ^ 2 ≤ 2 ^ (x + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  subst hx
  refine ⟨rfl, ?_⟩
  by_contra hy
  have : (2 : ℤ) ^ 3 ≤ 2 ^ (y + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at h hq
  linarith

theorem sep (x y : ℕ) (u v : ℤ) (hu : -10 ≤ u ∧ u ≤ 10) (hv : -10 ≤ v ∧ v ≤ 10)
    (h : 7 * 2 ^ (x + 1) + u = 7 * 2 ^ (y + 1) + v) :
    x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact Or.inr (Or.inl (sep_lt x y u v hu hv h hxy))
  · exact Or.inl hxy
  · have := sep_lt y x v u hv hu h.symm hxy
    exact Or.inr (Or.inr ⟨this.2, this.1⟩)

theorem small : a 0 = 1 ∧ a 1 = 3 ∧ d1 0 = 2 ∧ d1 1 = 6 ∧ d2 0 = 4 ∧ d2 1 = 5 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩


open OMA.S_oeis_a202349 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202349.main := by
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := small
  refine ⟨fun n => ?_, fun i j => ⟨?_, ?_, ?_⟩⟩
  · show d2 (n + 1) - d2 n = a n
    have h0 := closed n
    have h1 := closed2 n
    have h2 := closed2 (n + 1)
    unfold e2 at h1 h2
    have r := e_rec n
    have p : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [p] at h2
    linarith
  · intro h
    have h' : 7 * 2 ^ (i + 1) + e i = 7 * 2 ^ (j + 1) + e1 j := by
      rw [← closed, ← closed1, h]
    rcases sep i j _ _ ((E i).1) ((E j).2.1) h' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (E i).2.2.2.1 (by linarith [closed i, closed1 i])
    · rw [s0, s3] at h; norm_num at h
    · rw [s1, s2] at h; norm_num at h
  · intro h
    have h' : 7 * 2 ^ (i + 1) + e i = 7 * 2 ^ (j + 1) + e2 j := by
      rw [← closed, ← closed2, h]
    rcases sep i j _ _ ((E i).1) ((E j).2.2.1) h' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (E i).2.2.2.2.1 (by linarith [closed i, closed2 i])
    · rw [s0, s5] at h; norm_num at h
    · rw [s1, s4] at h; norm_num at h
  · intro h
    have h' : 7 * 2 ^ (i + 1) + e1 i = 7 * 2 ^ (j + 1) + e2 j := by
      rw [← closed1, ← closed2, h]
    rcases sep i j _ _ ((E i).2.1) ((E j).2.2.1) h' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (E i).2.2.2.2.2 (by linarith [closed1 i, closed2 i])
    · rw [s2, s5] at h; norm_num at h
    · rw [s3, s4] at h; norm_num at h
