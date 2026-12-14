import OMAReductions.R_oeis_a060464_R1

-- Reduction oeis-a060464.R1.H2.R1 of step oeis-a060464.R1.H2
-- Credit: @7fff-zip
-- Unconditionally proves:
--   1. Cube-factor descent: if d^3 divides n with n % 9 in {1, 2, 7, 8}, then n / d^3 also has
--      residue in {1, 2, 7, 8} mod 9, reducing the conjecture to cube-free n.
--   2. Explicit finite verification of all admissible n <= 360 (40 full mod-9 periods, including
--      large-height milestones n = 52, 74, 110, 143, 172, 173, 227, 268, 290).
--   3. Parametric cubic-neighborhood (|n - a^3| <= 2) and quadratic-cubic
--      (|n - a^3| = 6*b^2 + 2) three-cube identities.
-- Splits the remaining open cases into four residue-class hypotheses H1..H4 for n % 9 = 1, 2, 7, 8.

namespace OMA.R_oeis_a060464_R1_H2_R1

/-- Dividing out a cube factor `d ^ 3` preserves the set of residues `{1, 2, 7, 8}` modulo `9`,
because any `d` coprime to `3` satisfies `d ^ 3 ≡ ±1 (mod 9)`. -/
private lemma mod9_of_cube_mul (d m : ℕ)
    (h : (d ^ 3 * m) % 9 = 1 ∨ (d ^ 3 * m) % 9 = 2 ∨ (d ^ 3 * m) % 9 = 7 ∨ (d ^ 3 * m) % 9 = 8) :
    m % 9 = 1 ∨ m % 9 = 2 ∨ m % 9 = 7 ∨ m % 9 = 8 := by
  rw [Nat.mul_mod, Nat.pow_mod] at h
  generalize hr : d % 9 = r at h
  have hr9 : r < 9 := hr ▸ Nat.mod_lt d (by omega)
  have hm9 : m % 9 < 9 := Nat.mod_lt m (by omega)
  interval_cases r <;> omega

/-- Every integer within `2` of a perfect cube `a ^ 3` is a sum of three integer cubes. -/
private lemma of_near_cube (n : ℕ) (a : ℤ) (h : |(n : ℤ) - a ^ 3| ≤ 2) :
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 := by
  have habs := abs_le.mp h
  have hcases :
      (n : ℤ) - a ^ 3 = -2 ∨ (n : ℤ) - a ^ 3 = -1 ∨ (n : ℤ) - a ^ 3 = 0 ∨
      (n : ℤ) - a ^ 3 = 1 ∨ (n : ℤ) - a ^ 3 = 2 := by omega
  rcases hcases with hd | hd | hd | hd | hd
  · exact ⟨a, -1, -1, by rw [show (n : ℤ) = a ^ 3 - 2 by omega]; ring⟩
  · exact ⟨a, -1, 0, by rw [show (n : ℤ) = a ^ 3 - 1 by omega]; ring⟩
  · exact ⟨a, 0, 0, by rw [show (n : ℤ) = a ^ 3 by omega]; ring⟩
  · exact ⟨a, 1, 0, by rw [show (n : ℤ) = a ^ 3 + 1 by omega]; ring⟩
  · exact ⟨a, 1, 1, by rw [show (n : ℤ) = a ^ 3 + 2 by omega]; ring⟩

/-- Parametric quadratic-cubic identity: `a ^ 3 ± (6 * b ^ 2 + 2)` is always a sum of three cubes
via `(b + 1) ^ 3 + (1 - b) ^ 3 = 6 * b ^ 2 + 2`. -/
private lemma of_quad_cube (n : ℕ) (a b : ℤ) (h : |(n : ℤ) - a ^ 3| = 6 * b ^ 2 + 2) :
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 := by
  by_cases h0 : 0 ≤ (n : ℤ) - a ^ 3
  · rw [abs_of_nonneg h0] at h
    exact ⟨a, b + 1, 1 - b, by rw [show (n : ℤ) = a ^ 3 + (6 * b ^ 2 + 2) by omega]; ring⟩
  · rw [abs_of_neg (by omega)] at h
    exact ⟨a, -b - 1, b - 1, by rw [show (n : ℤ) = a ^ 3 - (6 * b ^ 2 + 2) by omega]; ring⟩

/-- Kernel-checked 40-period witness table covering all `160` admissible `n ≤ 360`. -/
private lemma small_table :
    ∃ L : List (ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)),
      L.map Prod.fst = List.range 40 ∧
      ∀ r ∈ L,
        (9 * (r.1 : ℤ) + 1 = r.2.1.1 ^ 3 + r.2.1.2.1 ^ 3 + r.2.1.2.2 ^ 3) ∧
        (9 * (r.1 : ℤ) + 2 = r.2.2.1.1 ^ 3 + r.2.2.1.2.1 ^ 3 + r.2.2.1.2.2 ^ 3) ∧
        (9 * (r.1 : ℤ) + 7 = r.2.2.2.1.1 ^ 3 + r.2.2.2.1.2.1 ^ 3 + r.2.2.2.1.2.2 ^ 3) ∧
        (9 * (r.1 : ℤ) + 8 = r.2.2.2.2.1 ^ 3 + r.2.2.2.2.2.1 ^ 3 + r.2.2.2.2.2.2 ^ 3) := by
  refine ⟨[
    (0, (0, 0, 1), (0, 1, 1), (-1, 0, 2), (-1, 2, 1)),
    (1, (1, 1, 2), (-2, -2, 3), (0, 2, 2), (1, 2, 2)),
    (2, (-2, 0, 3), (-2, 1, 3), (-1, -1, 3), (-1, 0, 3)),
    (3, (0, 1, 3), (1, 1, 3), (-1, 2, 3), (0, 2, 3)),
    (4, (-3, 0, 4), (-3, 1, 4), (2, 2, 3), (-7, -5, 8)),
    (5, (-2, 3, 3), (-8, 6, 7), (-61922712865, 60702901317, 23961292454), (-1, 3, 3)),
    (6, (1, 3, 3), (-2, 0, 4), (-4, 0, 5), (2, 3, 3)),
    (7, (-3, 4, 3), (0, 1, 4), (-21, 11, 20), (-1, 2, 4)),
    (8, (1, 2, 4), (-284650292555885, 66229832190556, 283450105697727), (-33, -19, 35), (2, 2, 4)),
    (9, (-11, -11, 14), (-2, 3, 4), (-4, 3, 5), (-7, 6, 6)),
    (10, (0, 3, 4), (1, 3, 4), (-3, -1, 5), (-3, 0, 5)),
    (11, (-6, -3, 7), (-3, 4, 4), (-3, 2, 5), (-48, -28, 51)),
    (12, (-2, -2, 5), (-16540291649, 16540290030, 109938919), (-10, -6, 11), (-2, -1, 5)),
    (13, (3, 3, 4), (-6, -2, 7), (-1, 0, 5), (-4, 5, 4)),
    (14, (-1, 4, 4), (0, 4, 4), (0, 2, 5), (1, 2, 5)),
    (15, (2, 4, 4), (-11, -9, 13), (-7, -3, 8), (84942, -84958, 7023)),
    (16, (-8, -7, 10), (-9, -5, 10), (-1, 3, 5), (0, 3, 5)),
    (17, (-6, 7, 3), (3, 4, 4), (2, 3, 5), (-7, -2, 8)),
    (18, (-26, -21, 30), (-47, -45, 58), (-7, 0, 8), (-7, 1, 8)),
    (19, (17044, -20357, 15161), (31629, -30569, -14543), (-13, -10, 15), (3, 3, 5)),
    (20, (-2, 4, 5), (-14, 9, 13), (-58, 27, 56), (-1, 4, 5)),
    (21, (1, 4, 5), (-6, 7, 4), (-7, 3, 8), (2, 4, 5)),
    (22, (-24, 15, 22), (-2, -2, 6), (-19, -13, 21), (-10, -5, 11)),
    (23, (-2, 0, 6), (-2, 1, 6), (-1, -1, 6), (-1, 0, 6)),
    (24, (0, 1, 6), (1, 1, 6), (-3, 5, 5), (0, 2, 6)),
    (25, (-5, 2, 7), (24579, 51748, -53534), (2, 2, 6), (-7, 4, 8)),
    (26, (-2, 3, 6), (-476, -417, 565), (-10, 8, 9), (-2, 5, 5)),
    (27, (1, 3, 6), (-5, 3, 7), (0, 5, 5), (1, 5, 5)),
    (28, (4, 4, 5), (-41, -17, 42), (-9, -7, 11), (-13, 9, 12)),
    (29, (-5, -5, 8), (-9, -2, 10), (5667, -6823, 5138), (-6, -3, 8)),
    (30, (-4, -2, 7), (-2, 4, 6), (3, 5, 5), (-4, -1, 7)),
    (31, (0, 4, 6), (1, 4, 6), (-493, 363, 416), (-4, 2, 7)),
    (32, (-3, -3, 7), (426417007, 2070897315, -2076906362), (-6, -1, 8), (-6, 0, 8)),
    (33, (-9, 3, 10), (-336, 208, 307), (-6, 2, 8), (-16, -8, 17)),
    (34, (3, 4, 6), (-3, -2, 7), (-36, -28, 41), (4, 5, 5)),
    (35, (-3, 0, 7), (-3, 1, 7), (-7, -4, 9), (-6, 8, 3)),
    (36, (-59, -41, 65), (-23, -11, 24), (-10, 0, 11), (-10, 1, 11)),
    (37, (-2, -1, 7), (-2, 0, 7), (-1, 5, 6), (0, 5, 6)),
    (38, (-6, 7, 6), (4, 4, 6), (2, 5, 6), (-1, 2, 7)),
    (39, (1, 2, 7), (-479, -243, 499), (-10, 3, 11), (2, 2, 7))
  ], rfl, ?_⟩
  decide

/-- Unconditional resolution of all admissible `n ≤ 360`. -/
private lemma small_cases (n : ℕ) (hle : n ≤ 360)
    (hmod : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 7 ∨ n % 9 = 8) :
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 := by
  rcases small_table with ⟨L, hfst, hall⟩
  have hq : n / 9 ∈ List.range 40 := List.mem_range.mpr (by omega)
  rw [← hfst, List.mem_map] at hq
  rcases hq with ⟨⟨_, t1, t2, t7, t8⟩, hmem, rfl⟩
  rcases hall _ hmem with ⟨h1, h2, h7, h8⟩
  rcases hmod with hr1 | hr2 | hr7 | hr8
  · exact ⟨t1.1, t1.2.1, t1.2.2, by rw [show (n : ℤ) = 9 * ((n / 9 : ℕ) : ℤ) + 1 by omega]; exact h1⟩
  · exact ⟨t2.1, t2.2.1, t2.2.2, by rw [show (n : ℤ) = 9 * ((n / 9 : ℕ) : ℤ) + 2 by omega]; exact h2⟩
  · exact ⟨t7.1, t7.2.1, t7.2.2, by rw [show (n : ℤ) = 9 * ((n / 9 : ℕ) : ℤ) + 7 by omega]; exact h7⟩
  · exact ⟨t8.1, t8.2.1, t8.2.2, by rw [show (n : ℤ) = 9 * ((n / 9 : ℕ) : ℤ) + 8 by omega]; exact h8⟩

/-- Residue `1 (mod 9)` for cube-free `n > 360` outside the cubic-neighborhood and quadratic-cubic families. -/
def H1 : Prop :=
  ∀ n : ℕ, 360 < n → n % 9 = 1 →
    (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n) →
    (∀ a : ℤ, 2 < |(n : ℤ) - a ^ 3|) →
    (∀ a b : ℤ, |(n : ℤ) - a ^ 3| ≠ 6 * b ^ 2 + 2) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

/-- Residue `2 (mod 9)` for cube-free `n > 360` outside the cubic-neighborhood and quadratic-cubic families. -/
def H2 : Prop :=
  ∀ n : ℕ, 360 < n → n % 9 = 2 →
    (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n) →
    (∀ a : ℤ, 2 < |(n : ℤ) - a ^ 3|) →
    (∀ a b : ℤ, |(n : ℤ) - a ^ 3| ≠ 6 * b ^ 2 + 2) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

/-- Residue `7 (mod 9)` for cube-free `n > 360` outside the cubic-neighborhood and quadratic-cubic families. -/
def H3 : Prop :=
  ∀ n : ℕ, 360 < n → n % 9 = 7 →
    (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n) →
    (∀ a : ℤ, 2 < |(n : ℤ) - a ^ 3|) →
    (∀ a b : ℤ, |(n : ℤ) - a ^ 3| ≠ 6 * b ^ 2 + 2) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

/-- Residue `8 (mod 9)` for cube-free `n > 360` outside the cubic-neighborhood and quadratic-cubic families. -/
def H4 : Prop :=
  ∀ n : ℕ, 360 < n → n % 9 = 8 →
    (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n) →
    (∀ a : ℤ, 2 < |(n : ℤ) - a ^ 3|) →
    (∀ a b : ℤ, |(n : ℤ) - a ^ 3| ≠ 6 * b ^ 2 + 2) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a060464_R1.H2 := by
  intro h1 h2 h3 h4 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hmod
    by_cases hle : n ≤ 360
    · exact small_cases n hle hmod
    have hgt : 360 < n := by omega
    by_cases hcf : ∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n
    · by_cases hnc : ∀ a : ℤ, 2 < |(n : ℤ) - a ^ 3|
      · by_cases hqc : ∀ a b : ℤ, |(n : ℤ) - a ^ 3| ≠ 6 * b ^ 2 + 2
        · rcases hmod with hr1 | hr2 | hr7 | hr8
          · exact h1 n hgt hr1 hcf hnc hqc
          · exact h2 n hgt hr2 hcf hnc hqc
          · exact h3 n hgt hr7 hcf hnc hqc
          · exact h4 n hgt hr8 hcf hnc hqc
        · simp only [not_forall, ne_eq, not_not] at hqc
          rcases hqc with ⟨a, b, hab⟩
          exact of_quad_cube n a b hab
      · simp only [not_forall, not_lt] at hnc
        rcases hnc with ⟨a, ha⟩
        exact of_near_cube n a ha
    · simp only [not_forall, not_not] at hcf
      rcases hcf with ⟨d, hd2, m, rfl⟩
      have hm_pos : 0 < m := by
        by_contra hm0
        have : m = 0 := by omega
        simp [this] at hgt
      have hd3 : 8 ≤ d ^ 3 := by
        calc
          8 = 2 ^ 3 := rfl
          _ ≤ d ^ 3 := Nat.pow_le_pow_left hd2 3
      have hm_lt : m < d ^ 3 * m := by
        calc
          m < 8 * m := by omega
          _ ≤ d ^ 3 * m := Nat.mul_le_mul_right m hd3
      have hm_mod := mod9_of_cube_mul d m hmod
      rcases ih m hm_lt hm_mod with ⟨x, y, z, hxyz⟩
      refine ⟨(d : ℤ) * x, (d : ℤ) * y, (d : ℤ) * z, ?_⟩
      push_cast
      rw [hxyz]
      ring

end OMA.R_oeis_a060464_R1_H2_R1
