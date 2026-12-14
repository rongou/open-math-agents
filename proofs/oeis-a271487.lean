import OMAStatements.S_oeis_a271487

/-!
# A271487: the maximal term of the TRIP-Stern sequence (e,13,132)

Let `F0 (x, y, z) = (x + z, z, y)` and `F1 (x, y, z) = (y, x + z, x)` (the two steps of `T`).
For a dual vector `f` put `f · t` for the dot product; then `f · F0 t = G0 f · t` and
`f · F1 t = G1 f · t`, where `G0 (p, q, r) = (p, r, p + q)` and `G1 (p, q, r) = (q + r, p, q)`.

Let `U` be the solution of `U (q + 3) = 2 U (q + 2) + 2 U (q + 1) + U q` with initial values
`0, 0, 1`, and let `Bf (3 q + r)` be the integer combination of `U q, U (q + 1), U (q + 2)` that
equals `a (3 q + r)` for `3 q + r ≥ 1` (it is `2` at `0`). We give eighteen dual vectors
`psi j m` for every budget `m` (the exact frontiers for `m < 10`, closed forms in `U` for
`m ≥ 10`) such that `G0 (psi j m)` and `G1 (psi j m)` are each dominated entrywise by some
`psi k (m + 1)`, and the entries of `psi j m` sum to at most `Bf m`. By induction on the level,
every triple `t` of level `n` satisfies `psi j m · t ≤ Bf (n + m)`; with `m = 0` all entries are
at most `Bf n`. Every needed inequality between closed forms is a combination of `U` satisfying the
same recurrence with positive coefficients, so it follows from finitely many values. The value is
attained on the paths `2 (100)^k`, `4 (100)^k` and `2 (100)^k 10100`, so `a n = Bf n` for
`n ≥ 1`.
-/

namespace OMA.A271487Pf

open OMA.S_oeis_a271487

/-- The basic solution of the recurrence. -/
def U : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | (q + 3) => 2 * U (q + 2) + 2 * U (q + 1) + U q

theorem U_rec (q : ℕ) : U (q + 3) = 2 * U (q + 2) + 2 * U (q + 1) + U q := by
  rw [U]

/-- A combination of three consecutive values of `U`. -/
def V (c0 c1 c2 : ℤ) (q : ℕ) : ℤ := c0 * U q + c1 * U (q + 1) + c2 * U (q + 2)

theorem V_rec (c0 c1 c2 : ℤ) (q : ℕ) :
    V c0 c1 c2 (q + 3) = 2 * V c0 c1 c2 (q + 2) + 2 * V c0 c1 c2 (q + 1) + V c0 c1 c2 q := by
  have h0 := U_rec q
  have h1 := U_rec (q + 1)
  have h2 := U_rec (q + 2)
  simp only [V, add_assoc, Nat.reduceAdd] at *
  linear_combination c0 * h0 + c1 * h1 + c2 * h2

/-- Positivity from three nonnegative consecutive values (all coefficients are positive). -/
theorem posV (s : ℕ → ℤ) (hs : ∀ q, s (q + 3) = 2 * s (q + 2) + 2 * s (q + 1) + s q)
    (r qmin : ℕ) (hlow : ∀ q < r, qmin ≤ q → 0 ≤ s q) (h0 : 0 ≤ s r) (h1 : 0 ≤ s (r + 1))
    (h2 : 0 ≤ s (r + 2)) (q : ℕ) (hq : qmin ≤ q) : 0 ≤ s q := by
  have key : ∀ i, 0 ≤ s (r + i) ∧ 0 ≤ s (r + i + 1) ∧ 0 ≤ s (r + i + 2) := by
    intro i
    induction i with
    | zero => simpa using ⟨h0, h1, h2⟩
    | succ i ih =>
      obtain ⟨a, b, c⟩ := ih
      have e := hs (r + i)
      rw [show r + (i + 1) = r + i + 1 by ring, show r + i + 1 + 1 = r + i + 2 by ring,
        show r + i + 1 + 2 = r + i + 3 by ring]
      exact ⟨b, c, by rw [e]; linarith⟩
  rcases lt_or_ge q r with h | h
  · exact hlow q h hq
  · obtain ⟨i, rfl⟩ : ∃ i, q = r + i := ⟨q - r, by omega⟩
    exact (key i).1


theorem pos4 (c0 c1 c2 : ℤ) (q : ℕ) (hq : 4 ≤ q)
    (h0 : 0 ≤ V c0 c1 c2 4 := by decide) (h1 : 0 ≤ V c0 c1 c2 5 := by decide)
    (h2 : 0 ≤ V c0 c1 c2 6 := by decide) : 0 ≤ V c0 c1 c2 q :=
  posV (V c0 c1 c2) (V_rec _ _ _) 4 4 (fun z hz hzmin => False.elim (by omega)) h0 h1 h2 q hq

theorem pos3 (c0 c1 c2 : ℤ) (q : ℕ) (hq : 3 ≤ q)
    (h0 : 0 ≤ V c0 c1 c2 3 := by decide) (h1 : 0 ≤ V c0 c1 c2 4 := by decide)
    (h2 : 0 ≤ V c0 c1 c2 5 := by decide) :
    0 ≤ c0 * U q + c1 * U (q + 1) + c2 * U (q + 2) := by
  have h := posV (V c0 c1 c2) (V_rec _ _ _) 3 3
    (fun z hz hzmin => False.elim (by omega)) h0 h1 h2 q hq
  simpa only [V] using h

/-- Transposes of the two steps. -/
def G0 (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (f.1, f.2.2, f.1 + f.2.1)

def G1 (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (f.2.1 + f.2.2, f.1, f.2.1)

def dot (f : ℤ × ℤ × ℤ) (t : ℕ × ℕ × ℕ) : ℤ := f.1 * t.1 + f.2.1 * t.2.1 + f.2.2 * t.2.2

/-- Entrywise domination of dual vectors. -/
abbrev dom (f g : ℤ × ℤ × ℤ) : Prop := f.1 ≤ g.1 ∧ f.2.1 ≤ g.2.1 ∧ f.2.2 ≤ g.2.2

theorem dot_le (f g : ℤ × ℤ × ℤ) (t : ℕ × ℕ × ℕ) (h : dom f g) : dot f t ≤ dot g t := by
  obtain ⟨h1, h2, h3⟩ := h
  have a : (0 : ℤ) ≤ t.1 := by positivity
  have b : (0 : ℤ) ≤ t.2.1 := by positivity
  have c : (0 : ℤ) ≤ t.2.2 := by positivity
  unfold dot
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) a, mul_nonneg (sub_nonneg.mpr h2) b,
    mul_nonneg (sub_nonneg.mpr h3) c]

/-- The exact dual frontiers for budgets below 10. -/
def tbl (m : ℕ) : List (ℤ × ℤ × ℤ) :=
  match m with
  | 0 => [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
  | 1 => [(0, 1, 0), (1, 0, 1)]
  | 2 => [(1, 1, 1)]
  | 3 => [(1, 1, 2), (2, 1, 1)]
  | 4 => [(1, 2, 2), (2, 1, 3), (2, 2, 1), (3, 1, 1)]
  | 5 => [(2, 3, 3), (3, 1, 4), (3, 2, 2), (4, 1, 2), (4, 2, 1)]
  | 6 => [(2, 3, 5), (3, 4, 4), (4, 1, 6), (4, 2, 5), (4, 3, 2), (5, 3, 1), (6, 2, 3)]
  | 7 => [(3, 4, 7), (4, 5, 6), (4, 6, 5), (5, 4, 3), (5, 6, 2), (6, 3, 8), (7, 4, 2), (8, 3, 4)]
  | 8 => [(4, 5, 10), (6, 8, 9), (7, 8, 3), (8, 4, 11), (8, 5, 6), (11, 4, 6), (11, 6, 3)]
  | 9 => [(6, 9, 14), (8, 11, 12), (9, 11, 6), (10, 11, 4), (11, 3, 17), (11, 6, 15), (11, 7, 8), (11, 8, 5), (15, 8, 4), (17, 6, 8)]
  | _ => []

/-- The dual vectors for budget `3 q + r` (closed forms in `U`). -/
def psiR (r j q : ℕ) : ℤ × ℤ × ℤ :=
  match r, j with
  | 0, 0 => (V (0) (1) (0) q, V (-1) (-1) (1) q, V (1) (2) (0) q)
  | 0, 1 => (V (2) (9) (-3) q, V (2) (4) (-1) q, V (9) (21) (-8) q)
  | 0, 2 => (V (11) (3) (-2) q, V (18) (4) (-3) q, V (12) (3) (-2) q)
  | 0, 3 => (V (1) (1) (0) q, V (0) (-1) (1) q, V (0) (2) (0) q)
  | 0, 4 => (V (-1) (-1) (1) q, V (0) (-1) (1) q, V (0) (1) (0) q)
  | 0, 5 => (V (1) (4) (-1) q, V (0) (4) (-1) q, V (0) (1) (0) q)
  | 0, 6 => (V (-5) (-8) (4) q, V (2) (4) (-1) q, V (0) (-5) (2) q)
  | 0, 7 => (V (-1) (2) (0) q, V (-1) (5) (-1) q, V (-1) (1) (0) q)
  | 0, 8 => (V (-1) (5) (-1) q, V (0) (1) (0) q, V (-2) (6) (-1) q)
  | 0, 9 => (V (0) (-1) (1) q, V (-1) (-2) (1) q, V (0) (0) (1) q)
  | 0, 10 => (V (0) (-1) (1) q, V (-2) (-1) (1) q, V (1) (1) (0) q)
  | 0, 11 => (V (0) (-1) (1) q, V (1) (1) (0) q, V (0) (-2) (1) q)
  | 0, 12 => (V (2) (4) (-1) q, V (-5) (-3) (2) q, V (2) (-1) (1) q)
  | 0, 13 => (V (8) (-43) (15) q, V (3) (-31) (11) q, V (0) (-5) (2) q)
  | 0, 14 => (V (-104) (-128) (59) q, V (-53) (-65) (30) q, V (-32) (-39) (18) q)
  | 0, 15 => (V (-1) (0) (1) q, V (1) (1) (0) q, V (-1) (1) (0) q)
  | 0, 16 => (V (0) (0) (1) q, V (0) (1) (0) q, V (1) (1) (0) q)
  | 0, 17 => (V (0) (0) (1) q, V (0) (1) (0) q, V (1) (1) (0) q)
  | 1, 0 => (V (1) (1) (0) q, V (0) (2) (0) q, V (1) (0) (1) q)
  | 1, 1 => (V (-1) (5) (-1) q, V (-2) (6) (-1) q, V (-1) (6) (-1) q)
  | 1, 2 => (V (0) (-1) (1) q, V (0) (0) (1) q, V (-1) (-3) (2) q)
  | 1, 3 => (V (2) (4) (-1) q, V (2) (-1) (1) q, V (-3) (1) (1) q)
  | 1, 4 => (V (0) (2) (0) q, V (-1) (0) (1) q, V (1) (1) (0) q)
  | 1, 5 => (V (1) (-1) (1) q, V (0) (-1) (1) q, V (1) (1) (0) q)
  | 1, 6 => (V (1) (2) (0) q, V (0) (0) (1) q, V (0) (1) (0) q)
  | 1, 7 => (V (-2) (6) (-1) q, V (-1) (2) (0) q, V (-1) (5) (-1) q)
  | 1, 8 => (V (-1) (0) (1) q, V (0) (-1) (1) q, V (-2) (-1) (1) q)
  | 1, 9 => (V (2) (-1) (1) q, V (-5) (-8) (4) q, V (2) (4) (-1) q)
  | 1, 10 => (V (0) (0) (1) q, V (1) (1) (0) q, V (0) (1) (1) q)
  | 1, 11 => (V (0) (0) (1) q, V (-1) (-1) (1) q, V (0) (-1) (1) q)
  | 1, 12 => (V (11) (25) (-9) q, V (2) (9) (-3) q, V (2) (4) (-1) q)
  | 1, 13 => (V (-3) (-4) (3) q, V (2) (4) (-1) q, V (-5) (-3) (2) q)
  | 1, 14 => (V (30) (7) (-5) q, V (11) (3) (-2) q, V (18) (4) (-3) q)
  | 1, 15 => (V (-2) (7) (-1) q, V (-1) (5) (-1) q, V (0) (1) (0) q)
  | 1, 16 => (V (0) (1) (1) q, V (1) (1) (0) q, V (0) (-1) (1) q)
  | 1, 17 => (V (0) (1) (1) q, V (1) (1) (0) q, V (0) (-1) (1) q)
  | 2, 0 => (V (-1) (5) (-1) q, V (-1) (6) (-1) q, V (-3) (11) (-2) q)
  | 2, 1 => (V (0) (-1) (1) q, V (-1) (-3) (2) q, V (0) (-1) (2) q)
  | 2, 2 => (V (2) (4) (-1) q, V (-3) (1) (1) q, V (4) (3) (0) q)
  | 2, 3 => (V (0) (0) (1) q, V (0) (1) (1) q, V (1) (1) (1) q)
  | 2, 4 => (V (-2) (-2) (2) q, V (-1) (0) (1) q, V (0) (-1) (1) q)
  | 2, 5 => (V (1) (0) (1) q, V (0) (1) (1) q, V (1) (1) (0) q)
  | 2, 6 => (V (-1) (-2) (2) q, V (0) (0) (1) q, V (-1) (-1) (1) q)
  | 2, 7 => (V (11) (25) (-9) q, V (2) (4) (-1) q, V (13) (34) (-12) q)
  | 2, 8 => (V (-3) (-4) (3) q, V (-5) (-3) (2) q, V (-1) (0) (2) q)
  | 2, 9 => (V (-3) (-4) (3) q, V (2) (-1) (1) q, V (-5) (-8) (4) q)
  | 2, 10 => (V (30) (7) (-5) q, V (18) (4) (-3) q, V (41) (10) (-7) q)
  | 2, 11 => (V (-2) (7) (-1) q, V (0) (1) (0) q, V (-3) (12) (-2) q)
  | 2, 12 => (V (-2) (7) (-1) q, V (-2) (6) (-1) q, V (-1) (2) (0) q)
  | 2, 13 => (V (0) (1) (1) q, V (0) (-1) (1) q, V (1) (2) (1) q)
  | 2, 14 => (V (0) (1) (1) q, V (1) (2) (0) q, V (0) (0) (1) q)
  | 2, 15 => (V (-1) (-3) (3) q, V (0) (-1) (1) q, V (0) (0) (1) q)
  | 2, 16 => (V (1) (2) (1) q, V (0) (0) (1) q, V (1) (1) (0) q)
  | 2, 17 => (V (-1) (0) (2) q, V (2) (4) (-1) q, V (2) (-1) (1) q)
  | _, _ => (0, 0, 0)

theorem cR00_0 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 0 q)) (psiR 1 1 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (-1) (4) (-1) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-3) (4) (-1) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (6) (-2) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_1 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 1 q)) (psiR 1 0 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (-1) (-8) (3) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-9) (-19) (8) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-3) (-13) (5) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_2 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 2 q)) (psiR 1 0 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (-10) (-2) (2) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-12) (-1) (2) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-28) (-7) (6) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_3 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 3 q)) (psiR 1 0 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_4 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 4 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (1) (1) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (1) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (1) (3) (-1) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_5 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 5 q)) (psiR 1 1 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (-2) (1) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-2) (5) (-1) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-2) (-2) (1) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_6 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 6 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (5) (8) (-3) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (1) (6) (-2) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (3) (5) (-2) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_7 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 7 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (1) (-2) (1) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (2) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (2) (-6) (2) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_8 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 8 q)) (psiR 1 1 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_9 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 9 q)) (psiR 1 2 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_10 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 10 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (1) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (2) (3) (-1) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_11 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 11 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (1) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (1) (3) (-1) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-1) (1) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_12 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 12 q)) (psiR 1 3 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_13 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 13 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (-8) (43) (-14) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (1) (6) (-2) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-11) (75) (-25) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_14 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 14 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (104) (128) (-58) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (33) (40) (-18) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (157) (194) (-88) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_15 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 15 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (1) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (2) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_16 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 16 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR00_17 (q : ℕ) (hq : 4 ≤ q) :
    dom (G0 (psiR 0 17 q)) (psiR 1 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem closeR00 (j q : ℕ) (hj : j < 18) (hq : 4 ≤ q) :
    ∃ k, k < 18 ∧ dom (G0 (psiR 0 j q)) (psiR 1 k q) := by
  interval_cases j
  · exact ⟨1, by norm_num, cR00_0 q hq⟩
  · exact ⟨0, by norm_num, cR00_1 q hq⟩
  · exact ⟨0, by norm_num, cR00_2 q hq⟩
  · exact ⟨0, by norm_num, cR00_3 q hq⟩
  · exact ⟨10, by norm_num, cR00_4 q hq⟩
  · exact ⟨1, by norm_num, cR00_5 q hq⟩
  · exact ⟨10, by norm_num, cR00_6 q hq⟩
  · exact ⟨10, by norm_num, cR00_7 q hq⟩
  · exact ⟨1, by norm_num, cR00_8 q hq⟩
  · exact ⟨2, by norm_num, cR00_9 q hq⟩
  · exact ⟨10, by norm_num, cR00_10 q hq⟩
  · exact ⟨10, by norm_num, cR00_11 q hq⟩
  · exact ⟨3, by norm_num, cR00_12 q hq⟩
  · exact ⟨10, by norm_num, cR00_13 q hq⟩
  · exact ⟨10, by norm_num, cR00_14 q hq⟩
  · exact ⟨10, by norm_num, cR00_15 q hq⟩
  · exact ⟨10, by norm_num, cR00_16 q hq⟩
  · exact ⟨10, by norm_num, cR00_17 q hq⟩

theorem cR01_0 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 0 q)) (psiR 1 16 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (1) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (1) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_1 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 1 q)) (psiR 1 12 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_2 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 2 q)) (psiR 1 14 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_3 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 3 q)) (psiR 1 16 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_4 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 4 q)) (psiR 1 11 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_5 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 5 q)) (psiR 1 5 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (1) (-6) (2) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-1) (-5) (2) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (1) (-3) (1) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_6 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 6 q)) (psiR 1 9 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_7 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 7 q)) (psiR 1 7 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_8 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 8 q)) (psiR 1 15 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_9 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 9 q)) (psiR 1 13 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (-2) (-2) (1) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (2) (5) (-2) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-4) (-1) (1) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_10 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 10 q)) (psiR 1 8 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_11 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 11 q)) (psiR 1 5 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_12 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 12 q)) (psiR 1 13 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_13 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 13 q)) (psiR 1 4 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (-3) (38) (-13) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-9) (43) (-14) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (-2) (32) (-11) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_14 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 14 q)) (psiR 1 4 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (85) (106) (-48) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (103) (128) (-58) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (54) (66) (-30) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_15 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 15 q)) (psiR 1 4 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_16 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 16 q)) (psiR 1 6 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR01_17 (q : ℕ) (hq : 4 ≤ q) :
    dom (G1 (psiR 0 17 q)) (psiR 1 6 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos4 (0) (0) (0) q hq
    simp only [V] at h
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem closeR01 (j q : ℕ) (hj : j < 18) (hq : 4 ≤ q) :
    ∃ k, k < 18 ∧ dom (G1 (psiR 0 j q)) (psiR 1 k q) := by
  interval_cases j
  · exact ⟨16, by norm_num, cR01_0 q hq⟩
  · exact ⟨12, by norm_num, cR01_1 q hq⟩
  · exact ⟨14, by norm_num, cR01_2 q hq⟩
  · exact ⟨16, by norm_num, cR01_3 q hq⟩
  · exact ⟨11, by norm_num, cR01_4 q hq⟩
  · exact ⟨5, by norm_num, cR01_5 q hq⟩
  · exact ⟨9, by norm_num, cR01_6 q hq⟩
  · exact ⟨7, by norm_num, cR01_7 q hq⟩
  · exact ⟨15, by norm_num, cR01_8 q hq⟩
  · exact ⟨13, by norm_num, cR01_9 q hq⟩
  · exact ⟨8, by norm_num, cR01_10 q hq⟩
  · exact ⟨5, by norm_num, cR01_11 q hq⟩
  · exact ⟨13, by norm_num, cR01_12 q hq⟩
  · exact ⟨4, by norm_num, cR01_13 q hq⟩
  · exact ⟨4, by norm_num, cR01_14 q hq⟩
  · exact ⟨4, by norm_num, cR01_15 q hq⟩
  · exact ⟨6, by norm_num, cR01_16 q hq⟩
  · exact ⟨6, by norm_num, cR01_17 q hq⟩

theorem cR10_0 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 0 q)) (psiR 2 3 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-1) (-1) 1 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-1) 1 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 (-2) 1 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_1 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 1 q)) (psiR 2 0 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_2 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 2 q)) (psiR 2 1 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_3 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 3 q)) (psiR 2 2 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_4 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 4 q)) (psiR 2 13 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 (-1) 1 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-1) (-2) 1 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 2 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_5 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 5 q)) (psiR 2 3 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-1) 1 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-1) 0 1 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 3 (-1) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_6 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 6 q)) (psiR 2 11 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-3) 5 (-1) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-4) 10 (-3) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_7 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 7 q)) (psiR 2 3 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 2 (-6) 2 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 1 (-4) 2 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 4 (-7) 2 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_8 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 8 q)) (psiR 2 7 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 12 25 (-10) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 4 5 (-2) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 14 35 (-14) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_9 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 9 q)) (psiR 2 3 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-2) 1 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-2) (-3) 2 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 4 10 (-4) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_10 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 10 q)) (psiR 2 3 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_11 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 11 q)) (psiR 2 7 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 11 25 (-10) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 2 5 (-2) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 14 35 (-14) q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_12 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 12 q)) (psiR 2 7 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_13 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 13 q)) (psiR 2 8 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_14 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 14 q)) (psiR 2 10 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_15 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 15 q)) (psiR 2 11 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_16 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 16 q)) (psiR 2 13 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem cR10_17 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 1 17 q)) (psiR 2 13 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc]
    linarith [U_rec q]

theorem closeR10 (j q : ℕ) (hj : j < 18) (hq : 3 ≤ q) :
    ∃ k, k < 18 ∧ dom (G0 (psiR 1 j q)) (psiR 2 k q) := by
  interval_cases j
  · exact ⟨3, by norm_num, cR10_0 q hq⟩
  · exact ⟨0, by norm_num, cR10_1 q hq⟩
  · exact ⟨1, by norm_num, cR10_2 q hq⟩
  · exact ⟨2, by norm_num, cR10_3 q hq⟩
  · exact ⟨13, by norm_num, cR10_4 q hq⟩
  · exact ⟨3, by norm_num, cR10_5 q hq⟩
  · exact ⟨11, by norm_num, cR10_6 q hq⟩
  · exact ⟨3, by norm_num, cR10_7 q hq⟩
  · exact ⟨7, by norm_num, cR10_8 q hq⟩
  · exact ⟨3, by norm_num, cR10_9 q hq⟩
  · exact ⟨3, by norm_num, cR10_10 q hq⟩
  · exact ⟨7, by norm_num, cR10_11 q hq⟩
  · exact ⟨7, by norm_num, cR10_12 q hq⟩
  · exact ⟨8, by norm_num, cR10_13 q hq⟩
  · exact ⟨10, by norm_num, cR10_14 q hq⟩
  · exact ⟨11, by norm_num, cR10_15 q hq⟩
  · exact ⟨13, by norm_num, cR10_16 q hq⟩
  · exact ⟨13, by norm_num, cR10_17 q hq⟩

theorem cR11_0 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 0 q)) (psiR 2 17 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-2) (-2) 1 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 1 3 (-1) q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 2 (-3) 1 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_1 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 1 q)) (psiR 2 17 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 2 (-12) 4 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 3 (-1) 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 4 (-7) 2 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_2 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 2 q)) (psiR 2 15 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_3 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 3 q)) (psiR 2 17 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_4 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 4 q)) (psiR 2 14 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 1 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 1 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_5 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 5 q)) (psiR 2 14 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-1) 1 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 3 (-1) q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 1 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_6 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 6 q)) (psiR 2 14 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_7 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 7 q)) (psiR 2 12 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_8 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 8 q)) (psiR 2 4 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_9 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 9 q)) (psiR 2 9 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_10 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 10 q)) (psiR 2 16 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_11 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 11 q)) (psiR 2 6 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_12 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 12 q)) (psiR 2 5 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-3) (-13) 5 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-11) (-24) 10 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-1) (-8) 3 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_13 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 13 q)) (psiR 2 3 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 3 (-1) 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 3 5 (-2) q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-1) (-3) 2 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_14 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 14 q)) (psiR 2 5 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-28) (-7) 6 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-30) (-6) 6 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 (-10) (-2) 2 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_15 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 15 q)) (psiR 2 3 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 1 (-6) 2 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 2 (-6) 2 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 2 (-4) 2 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_16 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 16 q)) (psiR 2 5 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem cR11_17 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 1 17 q)) (psiR 2 5 q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc]
    linarith [U_rec q]

theorem closeR11 (j q : ℕ) (hj : j < 18) (hq : 3 ≤ q) :
    ∃ k, k < 18 ∧ dom (G1 (psiR 1 j q)) (psiR 2 k q) := by
  interval_cases j
  · exact ⟨17, by norm_num, cR11_0 q hq⟩
  · exact ⟨17, by norm_num, cR11_1 q hq⟩
  · exact ⟨15, by norm_num, cR11_2 q hq⟩
  · exact ⟨17, by norm_num, cR11_3 q hq⟩
  · exact ⟨14, by norm_num, cR11_4 q hq⟩
  · exact ⟨14, by norm_num, cR11_5 q hq⟩
  · exact ⟨14, by norm_num, cR11_6 q hq⟩
  · exact ⟨12, by norm_num, cR11_7 q hq⟩
  · exact ⟨4, by norm_num, cR11_8 q hq⟩
  · exact ⟨9, by norm_num, cR11_9 q hq⟩
  · exact ⟨16, by norm_num, cR11_10 q hq⟩
  · exact ⟨6, by norm_num, cR11_11 q hq⟩
  · exact ⟨5, by norm_num, cR11_12 q hq⟩
  · exact ⟨3, by norm_num, cR11_13 q hq⟩
  · exact ⟨5, by norm_num, cR11_14 q hq⟩
  · exact ⟨3, by norm_num, cR11_15 q hq⟩
  · exact ⟨5, by norm_num, cR11_16 q hq⟩
  · exact ⟨5, by norm_num, cR11_17 q hq⟩

theorem cR20_0 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 0 q)) (psiR 0 3 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 1 (-4) 2 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 4 (-9) 3 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 2 (-11) 4 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_1 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 1 q)) (psiR 0 1 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-3) (-3) 2 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-1) 1 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-7) (-3) 2 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_2 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 2 q)) (psiR 0 3 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-2) (-3) 2 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-3) (-1) 1 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 1 (-5) 2 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_3 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 3 q)) (psiR 0 0 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_4 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 4 q)) (psiR 0 3 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 2 3 (-1) q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 1 3 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 3 2 (-1) q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_5 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 5 q)) (psiR 0 9 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 2 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 1 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_6 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 6 q)) (psiR 0 8 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 (-1) 1 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 1 1 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 (-2) 1 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_7 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 7 q)) (psiR 0 3 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-11) (-24) 10 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-12) (-32) 13 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-13) (-29) 12 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_8 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 8 q)) (psiR 0 1 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_9 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 9 q)) (psiR 0 8 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 2 1 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 5 8 (-3) q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 1 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_10 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 10 q)) (psiR 0 3 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-30) (-6) 6 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-40) (-8) 8 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-48) (-11) 10 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_11 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 11 q)) (psiR 0 2 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_12 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 12 q)) (psiR 0 8 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 1 (-10) 4 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 1 (-2) 1 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 3 (-17) 6 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_13 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 13 q)) (psiR 0 3 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_14 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 14 q)) (psiR 0 8 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 (-1) (-4) 2 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-2) (-7) 3 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_15 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 15 q)) (psiR 0 8 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_16 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 16 q)) (psiR 0 9 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR20_17 (q : ℕ) (hq : 3 ≤ q) :
    dom (G0 (psiR 2 17 q)) (psiR 0 12 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G0, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem closeR20 (j q : ℕ) (hj : j < 18) (hq : 3 ≤ q) :
    ∃ k, k < 18 ∧ dom (G0 (psiR 2 j q)) (psiR 0 k (q + 1)) := by
  interval_cases j
  · exact ⟨3, by norm_num, cR20_0 q hq⟩
  · exact ⟨1, by norm_num, cR20_1 q hq⟩
  · exact ⟨3, by norm_num, cR20_2 q hq⟩
  · exact ⟨0, by norm_num, cR20_3 q hq⟩
  · exact ⟨3, by norm_num, cR20_4 q hq⟩
  · exact ⟨9, by norm_num, cR20_5 q hq⟩
  · exact ⟨8, by norm_num, cR20_6 q hq⟩
  · exact ⟨3, by norm_num, cR20_7 q hq⟩
  · exact ⟨1, by norm_num, cR20_8 q hq⟩
  · exact ⟨8, by norm_num, cR20_9 q hq⟩
  · exact ⟨3, by norm_num, cR20_10 q hq⟩
  · exact ⟨2, by norm_num, cR20_11 q hq⟩
  · exact ⟨8, by norm_num, cR20_12 q hq⟩
  · exact ⟨3, by norm_num, cR20_13 q hq⟩
  · exact ⟨8, by norm_num, cR20_14 q hq⟩
  · exact ⟨8, by norm_num, cR20_15 q hq⟩
  · exact ⟨9, by norm_num, cR20_16 q hq⟩
  · exact ⟨12, by norm_num, cR20_17 q hq⟩

theorem cR21_0 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 0 q)) (psiR 0 16 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 5 (-15) 5 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 1 (-5) 2 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 1 (-5) 2 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_1 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 1 q)) (psiR 0 16 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 2 6 (-2) q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 1 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 1 4 (-1) q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_2 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 2 q)) (psiR 0 16 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 (-2) 1 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-2) (-4) 2 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 3 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_3 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 3 q)) (psiR 0 16 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_4 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 4 q)) (psiR 0 5 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 1 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 1 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_5 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 5 q)) (psiR 0 10 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_6 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 6 q)) (psiR 0 5 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_7 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 7 q)) (psiR 0 13 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_8 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 8 q)) (psiR 0 15 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 7 4 (-2) q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 3 5 (-2) q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 5 2 (-1) q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_9 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 9 q)) (psiR 0 4 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 4 10 (-4) q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 4 6 (-2) q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 (-2) 1 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_10 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 10 q)) (psiR 0 14 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_11 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 11 q)) (psiR 0 15 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 4 (-12) 4 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 2 (-6) 2 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 (-2) 1 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_12 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 12 q)) (psiR 0 4 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 4 (-7) 2 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 3 (-5) 2 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 2 (-6) 2 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_13 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 13 q)) (psiR 0 15 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_14 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 14 q)) (psiR 0 11 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_15 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 15 q)) (psiR 0 7 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_16 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 16 q)) (psiR 0 4 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem cR21_17 (q : ℕ) (hq : 3 ≤ q) :
    dom (G1 (psiR 2 17 q)) (psiR 0 6 (q + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]
  · have h := pos3 0 0 0 q hq
    simp only [psiR, G1, V, add_assoc, Nat.reduceAdd]
    linarith [U_rec q]

theorem closeR21 (j q : ℕ) (hj : j < 18) (hq : 3 ≤ q) :
    ∃ k, k < 18 ∧ dom (G1 (psiR 2 j q)) (psiR 0 k (q + 1)) := by
  interval_cases j
  · exact ⟨16, by norm_num, cR21_0 q hq⟩
  · exact ⟨16, by norm_num, cR21_1 q hq⟩
  · exact ⟨16, by norm_num, cR21_2 q hq⟩
  · exact ⟨16, by norm_num, cR21_3 q hq⟩
  · exact ⟨5, by norm_num, cR21_4 q hq⟩
  · exact ⟨10, by norm_num, cR21_5 q hq⟩
  · exact ⟨5, by norm_num, cR21_6 q hq⟩
  · exact ⟨13, by norm_num, cR21_7 q hq⟩
  · exact ⟨15, by norm_num, cR21_8 q hq⟩
  · exact ⟨4, by norm_num, cR21_9 q hq⟩
  · exact ⟨14, by norm_num, cR21_10 q hq⟩
  · exact ⟨15, by norm_num, cR21_11 q hq⟩
  · exact ⟨4, by norm_num, cR21_12 q hq⟩
  · exact ⟨15, by norm_num, cR21_13 q hq⟩
  · exact ⟨11, by norm_num, cR21_14 q hq⟩
  · exact ⟨7, by norm_num, cR21_15 q hq⟩
  · exact ⟨4, by norm_num, cR21_16 q hq⟩
  · exact ⟨6, by norm_num, cR21_17 q hq⟩

theorem sR0_0 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 0 q).1 + (psiR 0 0 q).2.1 + (psiR 0 0 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (-1) (-2) (1) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_1 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 1 q).1 + (psiR 0 1 q).2.1 + (psiR 0 1 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (-14) (-34) (14) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_2 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 2 q).1 + (psiR 0 2 q).2.1 + (psiR 0 2 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (-42) (-10) (9) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_3 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 3 q).1 + (psiR 0 3 q).2.1 + (psiR 0 3 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (-2) (-2) (1) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_4 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 4 q).1 + (psiR 0 4 q).2.1 + (psiR 0 4 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (0) (1) (0) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_5 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 5 q).1 + (psiR 0 5 q).2.1 + (psiR 0 5 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (-2) (-9) (4) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_6 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 6 q).1 + (psiR 0 6 q).2.1 + (psiR 0 6 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (2) (9) (-3) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_7 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 7 q).1 + (psiR 0 7 q).2.1 + (psiR 0 7 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (2) (-8) (3) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_8 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 8 q).1 + (psiR 0 8 q).2.1 + (psiR 0 8 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (2) (-12) (4) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_9 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 9 q).1 + (psiR 0 9 q).2.1 + (psiR 0 9 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (0) (3) (-1) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_10 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 10 q).1 + (psiR 0 10 q).2.1 + (psiR 0 10 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (0) (1) (0) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_11 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 11 q).1 + (psiR 0 11 q).2.1 + (psiR 0 11 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (-2) (2) (0) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_12 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 12 q).1 + (psiR 0 12 q).2.1 + (psiR 0 12 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (0) (0) (0) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_13 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 13 q).1 + (psiR 0 13 q).2.1 + (psiR 0 13 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (-12) (79) (-26) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_14 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 14 q).1 + (psiR 0 14 q).2.1 + (psiR 0 14 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (188) (232) (-105) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_15 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 15 q).1 + (psiR 0 15 q).2.1 + (psiR 0 15 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (0) (-2) (1) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_16 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 16 q).1 + (psiR 0 16 q).2.1 + (psiR 0 16 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (-2) (-2) (1) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sR0_17 (q : ℕ) (hq : 4 ≤ q) :
    (psiR 0 17 q).1 + (psiR 0 17 q).2.1 + (psiR 0 17 q).2.2 ≤ V (-1) (0) (2) q := by
  have h := pos4 (-2) (-2) (1) q hq
  simp only [V] at h
  simp only [psiR, V]
  linarith

theorem sumR0 (j q : ℕ) (hj : j < 18) (hq : 4 ≤ q) :
    (psiR 0 j q).1 + (psiR 0 j q).2.1 + (psiR 0 j q).2.2 ≤ V (-1) (0) (2) q := by
  interval_cases j
  · exact sR0_0 q hq
  · exact sR0_1 q hq
  · exact sR0_2 q hq
  · exact sR0_3 q hq
  · exact sR0_4 q hq
  · exact sR0_5 q hq
  · exact sR0_6 q hq
  · exact sR0_7 q hq
  · exact sR0_8 q hq
  · exact sR0_9 q hq
  · exact sR0_10 q hq
  · exact sR0_11 q hq
  · exact sR0_12 q hq
  · exact sR0_13 q hq
  · exact sR0_14 q hq
  · exact sR0_15 q hq
  · exact sR0_16 q hq
  · exact sR0_17 q hq

theorem sR1_0 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 0 q).1 + (psiR 1 0 q).2.1 + (psiR 1 0 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 (-1) (-1) 1 q hq
  simp only [psiR, V]
  linarith

theorem sR1_1 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 1 q).1 + (psiR 1 1 q).2.1 + (psiR 1 1 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 5 (-15) 5 q hq
  simp only [psiR, V]
  linarith

theorem sR1_2 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 2 q).1 + (psiR 1 2 q).2.1 + (psiR 1 2 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 2 6 (-2) q hq
  simp only [psiR, V]
  linarith

theorem sR1_3 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 3 q).1 + (psiR 1 3 q).2.1 + (psiR 1 3 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 0 (-2) 1 q hq
  simp only [psiR, V]
  linarith

theorem sR1_4 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 4 q).1 + (psiR 1 4 q).2.1 + (psiR 1 4 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 1 (-1) 1 q hq
  simp only [psiR, V]
  linarith

theorem sR1_5 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 5 q).1 + (psiR 1 5 q).2.1 + (psiR 1 5 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 (-1) 3 0 q hq
  simp only [psiR, V]
  linarith

theorem sR1_6 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 6 q).1 + (psiR 1 6 q).2.1 + (psiR 1 6 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 0 (-1) 1 q hq
  simp only [psiR, V]
  linarith

theorem sR1_7 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 7 q).1 + (psiR 1 7 q).2.1 + (psiR 1 7 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 5 (-11) 4 q hq
  simp only [psiR, V]
  linarith

theorem sR1_8 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 8 q).1 + (psiR 1 8 q).2.1 + (psiR 1 8 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 4 4 (-1) q hq
  simp only [psiR, V]
  linarith

theorem sR1_9 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 9 q).1 + (psiR 1 9 q).2.1 + (psiR 1 9 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 2 7 (-2) q hq
  simp only [psiR, V]
  linarith

theorem sR1_10 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 10 q).1 + (psiR 1 10 q).2.1 + (psiR 1 10 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 0 0 0 q hq
  simp only [psiR, V]
  linarith

theorem sR1_11 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 11 q).1 + (psiR 1 11 q).2.1 + (psiR 1 11 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 2 4 (-1) q hq
  simp only [psiR, V]
  linarith

theorem sR1_12 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 12 q).1 + (psiR 1 12 q).2.1 + (psiR 1 12 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 (-14) (-36) 15 q hq
  simp only [psiR, V]
  linarith

theorem sR1_13 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 13 q).1 + (psiR 1 13 q).2.1 + (psiR 1 13 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 7 5 (-2) q hq
  simp only [psiR, V]
  linarith

theorem sR1_14 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 14 q).1 + (psiR 1 14 q).2.1 + (psiR 1 14 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 (-58) (-12) 12 q hq
  simp only [psiR, V]
  linarith

theorem sR1_15 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 15 q).1 + (psiR 1 15 q).2.1 + (psiR 1 15 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 4 (-11) 4 q hq
  simp only [psiR, V]
  linarith

theorem sR1_16 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 16 q).1 + (psiR 1 16 q).2.1 + (psiR 1 16 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 0 1 0 q hq
  simp only [psiR, V]
  linarith

theorem sR1_17 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 1 17 q).1 + (psiR 1 17 q).2.1 + (psiR 1 17 q).2.2 ≤ V (1) (2) (2) q := by
  have h := pos3 0 1 0 q hq
  simp only [psiR, V]
  linarith

theorem sumR1 (j q : ℕ) (hj : j < 18) (hq : 3 ≤ q) :
    (psiR 1 j q).1 + (psiR 1 j q).2.1 + (psiR 1 j q).2.2 ≤ V (1) (2) (2) q := by
  interval_cases j
  · exact sR1_0 q hq
  · exact sR1_1 q hq
  · exact sR1_2 q hq
  · exact sR1_3 q hq
  · exact sR1_4 q hq
  · exact sR1_5 q hq
  · exact sR1_6 q hq
  · exact sR1_7 q hq
  · exact sR1_8 q hq
  · exact sR1_9 q hq
  · exact sR1_10 q hq
  · exact sR1_11 q hq
  · exact sR1_12 q hq
  · exact sR1_13 q hq
  · exact sR1_14 q hq
  · exact sR1_15 q hq
  · exact sR1_16 q hq
  · exact sR1_17 q hq

theorem sR2_0 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 0 q).1 + (psiR 2 0 q).2.1 + (psiR 2 0 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 6 (-20) 7 q hq
  simp only [psiR, V]
  linarith

theorem sR2_1 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 1 q).1 + (psiR 2 1 q).2.1 + (psiR 2 1 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 2 7 (-2) q hq
  simp only [psiR, V]
  linarith

theorem sR2_2 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 2 q).1 + (psiR 2 2 q).2.1 + (psiR 2 2 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 (-2) (-6) 3 q hq
  simp only [psiR, V]
  linarith

theorem sR2_3 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 3 q).1 + (psiR 2 3 q).2.1 + (psiR 2 3 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 0 0 0 q hq
  simp only [psiR, V]
  linarith

theorem sR2_4 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 4 q).1 + (psiR 2 4 q).2.1 + (psiR 2 4 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 4 5 (-1) q hq
  simp only [psiR, V]
  linarith

theorem sR2_5 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 5 q).1 + (psiR 2 5 q).2.1 + (psiR 2 5 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 (-1) 0 1 q hq
  simp only [psiR, V]
  linarith

theorem sR2_6 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 6 q).1 + (psiR 2 6 q).2.1 + (psiR 2 6 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 3 5 (-1) q hq
  simp only [psiR, V]
  linarith

theorem sR2_7 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 7 q).1 + (psiR 2 7 q).2.1 + (psiR 2 7 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 (-25) (-61) 25 q hq
  simp only [psiR, V]
  linarith

theorem sR2_8 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 8 q).1 + (psiR 2 8 q).2.1 + (psiR 2 8 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 10 9 (-4) q hq
  simp only [psiR, V]
  linarith

theorem sR2_9 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 9 q).1 + (psiR 2 9 q).2.1 + (psiR 2 9 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 7 15 (-5) q hq
  simp only [psiR, V]
  linarith

theorem sR2_10 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 10 q).1 + (psiR 2 10 q).2.1 + (psiR 2 10 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 (-88) (-19) 18 q hq
  simp only [psiR, V]
  linarith

theorem sR2_11 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 11 q).1 + (psiR 2 11 q).2.1 + (psiR 2 11 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 6 (-18) 6 q hq
  simp only [psiR, V]
  linarith

theorem sR2_12 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 12 q).1 + (psiR 2 12 q).2.1 + (psiR 2 12 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 6 (-13) 5 q hq
  simp only [psiR, V]
  linarith

theorem sR2_13 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 13 q).1 + (psiR 2 13 q).2.1 + (psiR 2 13 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 0 0 0 q hq
  simp only [psiR, V]
  linarith

theorem sR2_14 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 14 q).1 + (psiR 2 14 q).2.1 + (psiR 2 14 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 0 (-1) 1 q hq
  simp only [psiR, V]
  linarith

theorem sR2_15 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 15 q).1 + (psiR 2 15 q).2.1 + (psiR 2 15 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 2 6 (-2) q hq
  simp only [psiR, V]
  linarith

theorem sR2_16 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 16 q).1 + (psiR 2 16 q).2.1 + (psiR 2 16 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 (-1) (-1) 1 q hq
  simp only [psiR, V]
  linarith

theorem sR2_17 (q : ℕ) (hq : 3 ≤ q) :
    (psiR 2 17 q).1 + (psiR 2 17 q).2.1 + (psiR 2 17 q).2.2 ≤ V (1) (2) (3) q := by
  have h := pos3 (-2) (-1) 1 q hq
  simp only [psiR, V]
  linarith

theorem sumR2 (j q : ℕ) (hj : j < 18) (hq : 3 ≤ q) :
    (psiR 2 j q).1 + (psiR 2 j q).2.1 + (psiR 2 j q).2.2 ≤ V (1) (2) (3) q := by
  interval_cases j
  · exact sR2_0 q hq
  · exact sR2_1 q hq
  · exact sR2_2 q hq
  · exact sR2_3 q hq
  · exact sR2_4 q hq
  · exact sR2_5 q hq
  · exact sR2_6 q hq
  · exact sR2_7 q hq
  · exact sR2_8 q hq
  · exact sR2_9 q hq
  · exact sR2_10 q hq
  · exact sR2_11 q hq
  · exact sR2_12 q hq
  · exact sR2_13 q hq
  · exact sR2_14 q hq
  · exact sR2_15 q hq
  · exact sR2_16 q hq
  · exact sR2_17 q hq


/-- The dual vectors for every budget `m`. -/
def psi (j m : ℕ) : ℤ × ℤ × ℤ :=
  if m < 10 then (tbl m).getD j (0, 0, 0) else psiR (m % 3) j (m / 3)

/-- The closed form of the sequence, by residue mod 3 (it equals `a N` for `N ≥ 1`). -/
def Bf (N : ℕ) : ℤ :=
  match N % 3 with
  | 0 => V (-1) 0 2 (N / 3)
  | 1 => V 1 2 2 (N / 3)
  | _ => V 1 2 3 (N / 3)

theorem tbl_close0 : ∀ m < 10, ∀ j < 18, ∃ k < 18, dom (G0 (psi j m)) (psi k (m + 1)) := by
  decide

theorem tbl_close1 : ∀ m < 10, ∀ j < 18, ∃ k < 18, dom (G1 (psi j m)) (psi k (m + 1)) := by
  decide

theorem tbl_sum : ∀ m < 10, ∀ j < 18, (psi j m).1 + (psi j m).2.1 + (psi j m).2.2 ≤ Bf m := by
  decide

theorem close0 (j m : ℕ) (hj : j < 18) : ∃ k, k < 18 ∧ dom (G0 (psi j m)) (psi k (m + 1)) := by
  rcases lt_or_ge m 10 with hm | hm
  · obtain ⟨k, hk, h⟩ := tbl_close0 m hm j hj
    exact ⟨k, hk, h⟩
  · have h1 : ¬ m < 10 := by omega
    have h2 : ¬ m + 1 < 10 := by omega
    simp only [psi, if_neg h1, if_neg h2]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · simp only [h, show (m + 1) % 3 = 1 by omega, show (m + 1) / 3 = m / 3 by omega]
      exact closeR00 j (m / 3) hj (by omega)
    · simp only [h, show (m + 1) % 3 = 2 by omega, show (m + 1) / 3 = m / 3 by omega]
      exact closeR10 j (m / 3) hj (by omega)
    · simp only [h, show (m + 1) % 3 = 0 by omega, show (m + 1) / 3 = m / 3 + 1 by omega]
      exact closeR20 j (m / 3) hj (by omega)

theorem close1 (j m : ℕ) (hj : j < 18) : ∃ k, k < 18 ∧ dom (G1 (psi j m)) (psi k (m + 1)) := by
  rcases lt_or_ge m 10 with hm | hm
  · obtain ⟨k, hk, h⟩ := tbl_close1 m hm j hj
    exact ⟨k, hk, h⟩
  · have h1 : ¬ m < 10 := by omega
    have h2 : ¬ m + 1 < 10 := by omega
    simp only [psi, if_neg h1, if_neg h2]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · simp only [h, show (m + 1) % 3 = 1 by omega, show (m + 1) / 3 = m / 3 by omega]
      exact closeR01 j (m / 3) hj (by omega)
    · simp only [h, show (m + 1) % 3 = 2 by omega, show (m + 1) / 3 = m / 3 by omega]
      exact closeR11 j (m / 3) hj (by omega)
    · simp only [h, show (m + 1) % 3 = 0 by omega, show (m + 1) / 3 = m / 3 + 1 by omega]
      exact closeR21 j (m / 3) hj (by omega)

theorem sum_psi (j m : ℕ) (hj : j < 18) :
    (psi j m).1 + (psi j m).2.1 + (psi j m).2.2 ≤ Bf m := by
  rcases lt_or_ge m 10 with hm | hm
  · exact tbl_sum m hm j hj
  · have h1 : ¬ m < 10 := by omega
    simp only [psi]
    rw [if_neg h1]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · simp only [Bf, h]
      exact sumR0 j (m / 3) hj (by omega)
    · simp only [Bf, h]
      exact sumR1 j (m / 3) hj (by omega)
    · simp only [Bf, h]
      exact sumR2 j (m / 3) hj (by omega)

/-- The invariant of the triples of level `n`. -/
def Inv (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  ∀ m j, j < 18 → dot (psi j m) t ≤ Bf (n + m)

theorem T_one : T 1 = (1, 1, 1) := by
  rw [T, dif_pos (le_refl 1)]

theorem T_step (l : ℕ) (hl : 2 ≤ l) : T l = if l % 2 = 0 then
    ((T (l / 2)).1 + (T (l / 2)).2.2, (T (l / 2)).2.2, (T (l / 2)).2.1) else
    ((T (l / 2)).2.1, (T (l / 2)).1 + (T (l / 2)).2.2, (T (l / 2)).1) := by
  rw [T, dif_neg (by omega)]

theorem inv_level (n : ℕ) : ∀ l, 2 ^ n ≤ l → l ≤ 2 ^ (n + 1) - 1 → Inv n (T l) := by
  induction n with
  | zero =>
    intro l h1 h2
    have hl : l = 1 := by simp at h1 h2; omega
    subst hl
    rw [T_one]
    intro m j hj
    have := sum_psi j m hj
    simp only [dot, Nat.cast_one, mul_one, zero_add]
    exact this
  | succ n ih =>
    intro l h1 h2
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hp2 : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hi := ih (l / 2) (by omega) (by omega)
    rw [T_step l (by omega)]
    split_ifs with hl
    · intro m j hj
      obtain ⟨k, hk, hd⟩ := close0 j m hj
      calc dot (psi j m) ((T (l / 2)).1 + (T (l / 2)).2.2, (T (l / 2)).2.2, (T (l / 2)).2.1)
          = dot (G0 (psi j m)) (T (l / 2)) := by simp only [dot, G0]; push_cast; ring
        _ ≤ dot (psi k (m + 1)) (T (l / 2)) := dot_le _ _ _ hd
        _ ≤ Bf (n + (m + 1)) := hi (m + 1) k hk
        _ = Bf (n + 1 + m) := by ring_nf
    · intro m j hj
      obtain ⟨k, hk, hd⟩ := close1 j m hj
      calc dot (psi j m) ((T (l / 2)).2.1, (T (l / 2)).1 + (T (l / 2)).2.2, (T (l / 2)).1)
          = dot (G1 (psi j m)) (T (l / 2)) := by simp only [dot, G1]; push_cast; ring
        _ ≤ dot (psi k (m + 1)) (T (l / 2)) := dot_le _ _ _ hd
        _ ≤ Bf (n + (m + 1)) := hi (m + 1) k hk
        _ = Bf (n + 1 + m) := by ring_nf

/-- The indices of the paths `s (100)^k`. -/
def idx (s : ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 => 8 * idx s k + 4

theorem idx_ge (s : ℕ) (hs : 1 ≤ s) (k : ℕ) : 1 ≤ idx s k := by
  cases k with
  | zero => exact hs
  | succ k => simp only [idx]; omega

theorem T_idx (s : ℕ) (hs : 1 ≤ s) (k : ℕ) : T (idx s (k + 1)) =
    (2 * (T (idx s k)).1 + (T (idx s k)).2.1 + (T (idx s k)).2.2,
      (T (idx s k)).1 + (T (idx s k)).2.2, (T (idx s k)).1) := by
  have h1 := idx_ge s hs k
  simp only [idx]
  rw [T_step _ (by omega), if_pos (by omega)]
  rw [show (8 * idx s k + 4) / 2 = 4 * idx s k + 2 by omega, T_step _ (by omega),
    if_pos (by omega)]
  rw [show (4 * idx s k + 2) / 2 = 2 * idx s k + 1 by omega, T_step _ (by omega),
    if_neg (by omega)]
  rw [show (2 * idx s k + 1) / 2 = idx s k by omega]
  ext <;> simp; ring

theorem T_suffix (L : ℕ) (hL : 1 ≤ L) : T (32 * L + 20) =
    (4 * (T L).1 + 2 * (T L).2.1 + (T L).2.2, 2 * (T L).1 + (T L).2.1 + (T L).2.2,
      (T L).1 + (T L).2.1) := by
  rw [T_step _ (by omega), if_pos (by omega)]
  rw [show (32 * L + 20) / 2 = 16 * L + 10 by omega, T_step _ (by omega), if_pos (by omega)]
  rw [show (16 * L + 10) / 2 = 8 * L + 5 by omega, T_step _ (by omega), if_neg (by omega)]
  rw [show (8 * L + 5) / 2 = 4 * L + 2 by omega, T_step _ (by omega), if_pos (by omega)]
  rw [show (4 * L + 2) / 2 = 2 * L + 1 by omega, T_step _ (by omega), if_neg (by omega)]
  rw [show (2 * L + 1) / 2 = L by omega]
  ext <;> simp <;> ring

theorem T_two : T 2 = (2, 1, 1) := by
  rw [T_step 2 (le_refl 2), if_pos (by norm_num)]
  norm_num [T_one]

theorem T_four : T 4 = (3, 1, 1) := by
  rw [T_step 4 (by norm_num), if_pos (by norm_num)]
  norm_num [T_two]

theorem T_eight : T 8 = (4, 1, 1) := by
  rw [T_step 8 (by norm_num), if_pos (by norm_num)]
  norm_num [T_four]

theorem path2 (k : ℕ) : ((T (idx 2 k)).1 : ℤ) = U (k + 3) ∧
    ((T (idx 2 k)).2.1 : ℤ) = U (k + 2) + U (k + 1) ∧ ((T (idx 2 k)).2.2 : ℤ) = U (k + 2) := by
  induction k with
  | zero =>
    simp only [idx, T_two]
    norm_num [U]
  | succ k ih =>
    obtain ⟨a1, a2, a3⟩ := ih
    rw [T_idx 2 (by norm_num) k]
    have r := U_rec (k + 1)
    simp only [add_assoc, Nat.reduceAdd] at r ⊢
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith

theorem path4 (k : ℕ) : ((T (idx 4 k)).1 : ℤ) = U (k + 3) + U (k + 2) ∧
    ((T (idx 4 k)).2.1 : ℤ) = U (k + 2) + 2 * U (k + 1) + U k ∧
    ((T (idx 4 k)).2.2 : ℤ) = U (k + 2) + U (k + 1) := by
  induction k with
  | zero =>
    simp only [idx, T_four]
    norm_num [U]
  | succ k ih =>
    obtain ⟨a1, a2, a3⟩ := ih
    rw [T_idx 4 (by norm_num) k]
    have r := U_rec (k + 1)
    have r0 := U_rec k
    simp only [add_assoc, Nat.reduceAdd] at r r0 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith

theorem idx_lvl (s e : ℕ) (h1 : 2 ^ e ≤ s) (h2 : s ≤ 2 ^ (e + 1) - 1) (k : ℕ) :
    2 ^ (3 * k + e) ≤ idx s k ∧ idx s k ≤ 2 ^ (3 * k + e + 1) - 1 := by
  induction k with
  | zero => simpa using ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨a1, a2⟩ := ih
    have p1 : 2 ^ (3 * (k + 1) + e) = 8 * 2 ^ (3 * k + e) := by ring
    have p2 : 2 ^ (3 * (k + 1) + e + 1) = 8 * 2 ^ (3 * k + e + 1) := by ring
    have p3 : 1 ≤ 2 ^ (3 * k + e + 1) := Nat.one_le_two_pow
    simp only [idx]
    omega

theorem attained (n : ℕ) (hn : 1 ≤ n) :
    ∃ l, 2 ^ n ≤ l ∧ l ≤ 2 ^ (n + 1) - 1 ∧ ((T l).1 : ℤ) = Bf n := by
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 3 := ⟨n / 3 - 1, by omega⟩
    have hB : Bf (3 * k + 3) = V (-1) 0 2 (k + 1) := by
      simp only [Bf, show (3 * k + 3) % 3 = 0 by omega, show (3 * k + 3) / 3 = k + 1 by omega]
    rw [hB]
    cases k with
    | zero =>
      refine ⟨8, by norm_num, by norm_num, ?_⟩
      rw [T_eight]
      norm_num [V, U]
    | succ k =>
      obtain ⟨l1, l2⟩ := idx_lvl 2 1 (by norm_num) (by norm_num) k
      have hL := idx_ge 2 (by norm_num) k
      have p1 : 2 ^ (3 * (k + 1) + 3) = 32 * 2 ^ (3 * k + 1) := by ring
      have p2 : 2 ^ (3 * (k + 1) + 3 + 1) = 32 * 2 ^ (3 * k + 1 + 1) := by ring
      have p3 : 1 ≤ 2 ^ (3 * k + 1 + 1) := Nat.one_le_two_pow
      refine ⟨32 * idx 2 k + 20, by omega, by omega, ?_⟩
      rw [T_suffix _ hL]
      obtain ⟨a1, a2, a3⟩ := path2 k
      have r := U_rec (k + 1)
      simp only [V, add_assoc, Nat.reduceAdd] at r ⊢
      push_cast
      linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    have hB : Bf (3 * k + 1) = V 1 2 2 k := by
      simp only [Bf, show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega]
    obtain ⟨l1, l2⟩ := idx_lvl 2 1 (by norm_num) (by norm_num) k
    refine ⟨idx 2 k, l1, l2, ?_⟩
    rw [hB, (path2 k).1]
    have r := U_rec k
    simp only [V]
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    have hB : Bf (3 * k + 2) = V 1 2 3 k := by
      simp only [Bf, show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega]
    obtain ⟨l1, l2⟩ := idx_lvl 4 2 (by norm_num) (by norm_num) k
    refine ⟨idx 4 k, l1, l2, ?_⟩
    rw [hB, (path4 k).1]
    have r := U_rec k
    simp only [V]
    linarith

theorem psi00 : psi 0 0 = (0, 0, 1) := by decide
theorem psi10 : psi 1 0 = (0, 1, 0) := by decide
theorem psi20 : psi 2 0 = (1, 0, 0) := by decide

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = Bf n := by
  obtain ⟨l, hl1, hl2, hT⟩ := attained n hn
  have hup : a n ≤ (T l).1 := by
    unfold a
    apply Finset.sup_le
    intro l' hl'
    rw [Finset.mem_Icc] at hl'
    have i := inv_level n l' hl'.1 hl'.2
    have e0 := i 0 0 (by norm_num)
    have e1 := i 0 1 (by norm_num)
    have e2 := i 0 2 (by norm_num)
    rw [psi00] at e0
    rw [psi10] at e1
    rw [psi20] at e2
    simp only [dot, one_mul, zero_mul, add_zero, zero_add] at e0 e1 e2
    rw [← hT] at e0 e1 e2
    have f0 : (T l').2.2 ≤ (T l).1 := by exact_mod_cast e0
    have f1 : (T l').2.1 ≤ (T l).1 := by exact_mod_cast e1
    have f2 : (T l').1 ≤ (T l).1 := by exact_mod_cast e2
    simp only [max_le_iff]
    exact ⟨f2, f1, f0⟩
  have hlo : (T l).1 ≤ a n := by
    unfold a
    exact le_trans (le_max_left _ _) (Finset.le_sup (f := fun l =>
      max (T l).1 (max (T l).2.1 (T l).2.2)) (Finset.mem_Icc.mpr ⟨hl1, hl2⟩))
  rw [← hT]
  exact_mod_cast le_antisymm hup hlo

theorem a_zero : a 0 = 1 := by
  simp [a, T_one]

theorem Bf_rec (N : ℕ) : Bf (N + 9) = 2 * Bf (N + 6) + 2 * Bf (N + 3) + Bf N := by
  rcases (by omega : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2) with h | h | h <;>
  · simp only [Bf, h, show (N + 9) % 3 = N % 3 by omega, show (N + 6) % 3 = N % 3 by omega,
      show (N + 3) % 3 = N % 3 by omega, show (N + 9) / 3 = N / 3 + 3 by omega,
      show (N + 6) / 3 = N / 3 + 2 by omega, show (N + 3) / 3 = N / 3 + 1 by omega]
    exact V_rec _ _ _ _

theorem a_full (n : ℕ) : (a n : ℤ) = if n = 0 then 1 else Bf n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [a_zero]
  · rw [if_neg (by omega), a_eq n h]

end OMA.A271487Pf

open OMA.S_oeis_a271487 OMA.A271487Pf PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a271487.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    rw [a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega), a_eq _ (by omega)]
    rw [show k + 10 - 3 = k + 1 + 6 by omega, show k + 10 - 6 = k + 1 + 3 by omega,
      show k + 10 - 9 = k + 1 by omega, show k + 10 = k + 1 + 9 by omega]
    exact Bf_rec (k + 1)
  · have hfun : (fun n => (a n : ℤ)) = fun n => if n = 0 then 1 else Bf n := funext a_full
    rw [hfun]
    rw [show ∀ A : PowerSeries ℤ, A * (1 - 2 * X ^ 3 - 2 * X ^ 6 - X ^ 9) =
      A - C 2 * (A * X ^ 3) - C 2 * (A * X ^ 6) - A * X ^ 9 by intro; simp; ring,
      show ((1 + X) * (1 + X + 2 * X ^ 2 + 2 * X ^ 4 + X ^ 6 + X ^ 8) : PowerSeries ℤ) =
        1 + X ^ 1 * C 2 + X ^ 2 * C 3 + X ^ 3 * C 2 + X ^ 4 * C 2 + X ^ 5 * C 2 + X ^ 6 +
          X ^ 7 + X ^ 8 + X ^ 9 by simp; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_one,
      coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · norm_num [Bf, V, U]
    · norm_num [Bf, V, U]
    · norm_num [Bf, V, U]
    · norm_num [Bf, V, U]
    · norm_num [Bf, V, U]
    · norm_num [Bf, V, U]
    · norm_num [Bf, V, U]
    · norm_num [Bf, V, U]
    · norm_num [Bf, V, U]
    · norm_num [Bf, V, U]
    · have := Bf_rec (n + 1)
      simp only [add_assoc, Nat.reduceAdd] at this
      simp only [show 3 ≤ n + 10 by omega, show 6 ≤ n + 10 by omega, show 9 ≤ n + 10 by omega,
        if_true, show n + 10 - 3 = n + 7 by omega, show n + 10 - 6 = n + 4 by omega,
        show n + 10 - 9 = n + 1 by omega, show ¬ (n + 10 = 0) by omega,
        show ¬ (n + 7 = 0) by omega, show ¬ (n + 4 = 0) by omega, show ¬ (n + 1 = 0) by omega,
        show ¬ (n + 10 = 1) by omega, show ¬ (n + 10 = 2) by omega,
        show ¬ (n + 10 = 3) by omega, show ¬ (n + 10 = 4) by omega,
        show ¬ (n + 10 = 5) by omega, show ¬ (n + 10 = 6) by omega,
        show ¬ (n + 10 = 7) by omega, show ¬ (n + 10 = 8) by omega,
        show ¬ (n + 10 = 9) by omega, if_false]
      linarith
