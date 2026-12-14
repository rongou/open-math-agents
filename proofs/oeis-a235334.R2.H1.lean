import OMAReductions.R_oeis_a235334_R2
import Mathlib

-- Step oeis-a235334.R2.H1: t^4 + 2 = 3 w^2 has only the solution t = 1 in natural numbers.

/-!
The equation t^4 + 2 = 3 w^2 has only the solution t = 1 in natural numbers.

Write (2 + sqrt 3)^k = u k + v k * sqrt 3 and x n = u n + 3 * v n. Every solution of
X^2 + 2 = 3 W^2 is X = x n. Then x n is not a square for n > 0:
n = 1, 2, 3 mod 4 by residues mod 8, n = 4 mod 8 by residues mod 7, n = 8, 16 mod 24 by
residues mod 13, and for n = 8 * 3^r * c (r > 0, 3 not dividing c) the Jacobi symbol of x n
over u (6 * 3^r) is -1 (Cohn's method: two short reciprocity chains).
-/

namespace A235

/-- Powers of 2 + sqrt 3 as pairs of integers. -/
def E : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (2 * (E n).1 + 3 * (E n).2, (E n).1 + 2 * (E n).2)

def u (n : ℕ) : ℤ := (E n).1

def v (n : ℕ) : ℤ := (E n).2

def x (n : ℕ) : ℤ := u n + 3 * v n

lemma u_zero : u 0 = 1 := rfl

lemma v_zero : v 0 = 0 := rfl

lemma u_succ (n : ℕ) : u (n + 1) = 2 * u n + 3 * v n := rfl

lemma v_succ (n : ℕ) : v (n + 1) = u n + 2 * v n := rfl

lemma add_formula (m : ℕ) : ∀ d : ℕ,
    u (m + d) = u m * u d + 3 * (v m * v d) ∧ v (m + d) = u m * v d + v m * u d
  | 0 => by simp [u_zero, v_zero]
  | d + 1 => by
    obtain ⟨h1, h2⟩ := add_formula m d
    rw [← add_assoc, u_succ, v_succ, u_succ, v_succ, h1, h2]
    constructor <;> ring

lemma norm_one : ∀ n : ℕ, u n ^ 2 - 3 * v n ^ 2 = 1
  | 0 => by simp [u_zero, v_zero]
  | n + 1 => by
    rw [u_succ, v_succ]
    linear_combination norm_one n

lemma sub_formula {m d : ℕ} (h : d ≤ m) :
    u (m - d) = u m * u d - 3 * (v m * v d) ∧ v (m - d) = v m * u d - u m * v d := by
  obtain ⟨h1, h2⟩ := add_formula (m - d) d
  rw [Nat.sub_add_cancel h] at h1 h2
  have h3 := norm_one d
  constructor
  · linear_combination (-u d) * h1 + (3 * v d) * h2 - u (m - d) * h3
  · linear_combination (v d) * h1 - (u d) * h2 - v (m - d) * h3

lemma pos_uv : ∀ n : ℕ, 1 ≤ u n ∧ 0 ≤ v n
  | 0 => by simp [u_zero, v_zero]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := pos_uv n
    rw [u_succ, v_succ]
    constructor <;> linarith

lemma x_pos (n : ℕ) : 1 ≤ x n := by
  obtain ⟨h1, h2⟩ := pos_uv n
  unfold x
  linarith

lemma x_eq (j : ℕ) : x j = 3 * v (j + 1) - u (j + 1) := by
  unfold x
  rw [u_succ, v_succ]
  ring

/-- x (m + d) + x (m - d) = 2 u d x m. -/
lemma ident_a {m d : ℕ} (h : d ≤ m) : x (m + d) + x (m - d) = 2 * u d * x m := by
  obtain ⟨h1, h2⟩ := add_formula m d
  obtain ⟨h3, h4⟩ := sub_formula h
  unfold x
  rw [h1, h2, h3, h4]
  ring

/-- x (m + d) - x (m - d - 1) = 2 u m x d. -/
lemma ident_c {m d : ℕ} (h : d + 1 ≤ m) : x (m + d) - x (m - d - 1) = 2 * u m * x d := by
  obtain ⟨h1, h2⟩ := add_formula m d
  obtain ⟨h3, h4⟩ := sub_formula (show d ≤ m by omega)
  have e : m - d - 1 + 1 = m - d := by omega
  rw [x_eq (m - d - 1), e, h3, h4]
  unfold x
  rw [h1, h2]
  ring

/-- u (m + d + 1) - u (m - d) = x m x d. -/
lemma ident_b {m d : ℕ} (h : d ≤ m) : u (m + d + 1) - u (m - d) = x m * x d := by
  obtain ⟨h1, h2⟩ := add_formula m d
  obtain ⟨h3, h4⟩ := sub_formula h
  rw [u_succ, h1, h2, h3]
  unfold x
  ring

/-- Residues repeat with the index once a power is 1 modulo M. -/
lemma per (P : ℕ) (M : ℤ) (hu : M ∣ u P - 1) (hv : M ∣ v P) (r : ℕ) :
    ∀ q : ℕ, M ∣ u (P * q + r) - u r ∧ M ∣ v (P * q + r) - v r
  | 0 => by simp
  | q + 1 => by
    obtain ⟨h1, h2⟩ := per P M hu hv r q
    obtain ⟨a1, a2⟩ := add_formula (P * q + r) P
    have e : P * (q + 1) + r = P * q + r + P := by ring
    rw [e, a1, a2]
    constructor
    · have : u (P * q + r) * u P + 3 * (v (P * q + r) * v P) - u r
          = u (P * q + r) * (u P - 1) + 3 * v (P * q + r) * v P + (u (P * q + r) - u r) := by
        ring
      rw [this]
      exact dvd_add (dvd_add (Dvd.dvd.mul_left hu _) (Dvd.dvd.mul_left hv _)) h1
    · have : u (P * q + r) * v P + v (P * q + r) * u P - v r
          = u (P * q + r) * v P + v (P * q + r) * (u P - 1) + (v (P * q + r) - v r) := by
        ring
      rw [this]
      exact dvd_add (dvd_add (Dvd.dvd.mul_left hv _) (Dvd.dvd.mul_left hu _)) h2

lemma per_mod (P : ℕ) (M : ℤ) (hu : M ∣ u P - 1) (hv : M ∣ v P) (k : ℕ) :
    M ∣ u k - u (k % P) ∧ M ∣ v k - v (k % P) := by
  have h := per P M hu hv (k % P) (k / P)
  rwa [Nat.div_add_mod] at h

lemma val4 : u 4 = 97 ∧ v 4 = 56 := by decide

lemma val3 : u 3 = 26 ∧ v 3 = 15 := by decide

lemma val8 : u 8 = 18817 ∧ v 8 = 10864 := by decide

lemma val12 : u 12 = 3650401 ∧ v 12 = 2107560 := by decide

lemma val1 : u 1 = 2 ∧ v 1 = 1 := by decide

lemma val2 : u 2 = 7 ∧ v 2 = 4 := by decide

lemma mod8 (k : ℕ) : (8 : ℤ) ∣ u k - u (k % 4) ∧ (8 : ℤ) ∣ v k - v (k % 4) := by
  apply per_mod 4 8
  · rw [val4.1]; norm_num
  · rw [val4.2]; norm_num

lemma mod5 (k : ℕ) : (5 : ℤ) ∣ u k - u (k % 3) ∧ (5 : ℤ) ∣ v k - v (k % 3) := by
  apply per_mod 3 5
  · rw [val3.1]; norm_num
  · rw [val3.2]; norm_num

lemma mod7 (k : ℕ) : (7 : ℤ) ∣ u k - u (k % 8) ∧ (7 : ℤ) ∣ v k - v (k % 8) := by
  apply per_mod 8 7
  · rw [val8.1]; norm_num
  · rw [val8.2]; norm_num

lemma mod13 (k : ℕ) : (13 : ℤ) ∣ u k - u (k % 12) ∧ (13 : ℤ) ∣ v k - v (k % 12) := by
  apply per_mod 12 13
  · rw [val12.1]; norm_num
  · rw [val12.2]; norm_num

lemma x_mod8_zero {k : ℕ} (h : k % 4 = 0) : x k % 8 = 1 := by
  obtain ⟨h1, h2⟩ := mod8 k
  rw [h] at h1 h2
  rw [u_zero] at h1
  rw [v_zero] at h2
  unfold x
  omega

lemma x_mod8_one {k : ℕ} (h : k % 4 = 1) : x k % 8 = 5 := by
  obtain ⟨h1, h2⟩ := mod8 k
  rw [h] at h1 h2
  rw [val1.1] at h1
  rw [val1.2] at h2
  unfold x
  omega

lemma x_mod8_two {k : ℕ} (h : k % 4 = 2) : x k % 8 = 3 := by
  obtain ⟨h1, h2⟩ := mod8 k
  rw [h] at h1 h2
  rw [val2.1] at h1
  rw [val2.2] at h2
  unfold x
  omega

lemma x_mod8_three {k : ℕ} (h : k % 4 = 3) : x k % 8 = 7 := by
  obtain ⟨h1, h2⟩ := mod8 k
  rw [h] at h1 h2
  rw [val3.1] at h1
  rw [val3.2] at h2
  unfold x
  omega

lemma u_mod8_two {k : ℕ} (h : k % 4 = 2) : u k % 8 = 7 := by
  obtain ⟨h1, -⟩ := mod8 k
  rw [h, val2.1] at h1
  omega

lemma u_mod8_odd {k : ℕ} (h : k % 2 = 1) : u k % 8 = 2 := by
  obtain ⟨h1, -⟩ := mod8 k
  have hk : k % 4 = 1 ∨ k % 4 = 3 := by omega
  rcases hk with hk | hk
  · rw [hk, val1.1] at h1
    omega
  · rw [hk, val3.1] at h1
    omega

lemma u_mod5 {k : ℕ} (h : k % 3 ≠ 0) : u k % 5 = 2 := by
  obtain ⟨h1, -⟩ := mod5 k
  have hk : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with hk | hk
  · rw [hk, val1.1] at h1
    omega
  · rw [hk, val2.1] at h1
    omega

lemma x_mod7 {k : ℕ} (h : k % 8 = 4) : x k % 7 = 6 := by
  obtain ⟨h1, h2⟩ := mod7 k
  rw [h] at h1 h2
  rw [val4.1] at h1
  rw [val4.2] at h2
  unfold x
  omega

lemma x_mod13_four {k : ℕ} (h : k % 12 = 4) : x k % 13 = 5 := by
  obtain ⟨h1, h2⟩ := mod13 k
  rw [h] at h1 h2
  rw [val4.1] at h1
  rw [val4.2] at h2
  unfold x
  omega

lemma x_mod13_eight {k : ℕ} (h : k % 12 = 8) : x k % 13 = 7 := by
  obtain ⟨h1, h2⟩ := mod13 k
  rw [h] at h1 h2
  rw [val8.1] at h1
  rw [val8.2] at h2
  unfold x
  omega

lemma sq_mod8 (t : ℕ) : t ^ 2 % 8 = 0 ∨ t ^ 2 % 8 = 1 ∨ t ^ 2 % 8 = 4 := by
  have h : t % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  generalize t % 8 = a at h
  interval_cases a <;> simp

lemma sq_mod7 (t : ℕ) : t ^ 2 % 7 ≠ 6 := by
  have h : t % 7 < 7 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  generalize t % 7 = a at h
  interval_cases a <;> simp

lemma sq_mod13 (t : ℕ) : t ^ 2 % 13 ≠ 5 ∧ t ^ 2 % 13 ≠ 7 := by
  have h : t % 13 < 13 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  generalize t % 13 = a at h
  interval_cases a <;> simp

/-- Every solution of X^2 + 2 = 3 W^2 comes from the sequence. -/
lemma param : ∀ W X : ℕ, X ^ 2 + 2 = 3 * W ^ 2 → ∃ n : ℕ, (X : ℤ) = x n ∧ (W : ℤ) = u n + v n := by
  intro W
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    intro X h
    by_cases hX : X < 3
    · interval_cases X
      · omega
      · refine ⟨0, ?_, ?_⟩
        · simp [x, u_zero, v_zero]
        · have hW : W = 1 := by nlinarith
          simp [hW, u_zero, v_zero]
      · exfalso
        have h2 : W ^ 2 = 2 := by omega
        have h3 : W < 2 := by nlinarith
        interval_cases W <;> omega
    · have hX3 : 3 ≤ X := by omega
      have h1 : 3 * W ≤ 2 * X := by
        by_contra hc
        have hc' : 2 * X + 1 ≤ 3 * W := by omega
        nlinarith
      have h2 : X ≤ 2 * W := by
        by_contra hc
        have hc' : 2 * W + 1 ≤ X := by omega
        nlinarith
      have h3 : W < X := by
        by_contra hc
        have hc' : X ≤ W := by omega
        nlinarith
      have hz : (X : ℤ) ^ 2 + 2 = 3 * (W : ℤ) ^ 2 := by exact_mod_cast h
      obtain ⟨X', hX'⟩ : ∃ X' : ℕ, (X' : ℤ) = 2 * X - 3 * W := ⟨2 * X - 3 * W, by omega⟩
      obtain ⟨W', hW'⟩ : ∃ W' : ℕ, (W' : ℤ) = 2 * W - X := ⟨2 * W - X, by omega⟩
      have hlt : W' < W := by omega
      have heq : X' ^ 2 + 2 = 3 * W' ^ 2 := by
        have : (X' : ℤ) ^ 2 + 2 = 3 * (W' : ℤ) ^ 2 := by
          rw [hX', hW']
          linear_combination hz
        exact_mod_cast this
      obtain ⟨n, hxn, hwn⟩ := ih W' hlt X' heq
      refine ⟨n + 1, ?_, ?_⟩
      · unfold x at hxn ⊢
        rw [u_succ, v_succ]
        linarith
      · unfold x at hxn
        rw [u_succ, v_succ]
        linarith

lemma jac_congr {a b : ℤ} {M : ℕ} (h : (M : ℤ) ∣ a - b) : jacobiSym a M = jacobiSym b M := by
  have hba : b ≡ a [ZMOD M] := Int.modEq_iff_dvd.mpr h
  exact (jacobiSym.mod_left' hba).symm

lemma two_sym {b : ℕ} (h : b % 8 = 1 ∨ b % 8 = 7) : jacobiSym 2 b = 1 := by
  have hodd : Odd b := Nat.odd_iff.mpr (by omega)
  have h2 : b % 2 ≠ 0 := by omega
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  simp [h2, h]

lemma five_sym {H : ℕ} (h4 : H % 4 = 1) (h5 : H % 5 = 1) : jacobiSym 5 H = 1 := by
  have hodd : Odd H := Nat.odd_iff.mpr (by omega)
  have h := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := H) (by norm_num) hodd
  have h' : jacobiSym ((H : ℕ) : ℤ) 5 = jacobiSym 1 5 :=
    jacobiSym.mod_left' (by omega)
  rw [jacobiSym.one_left] at h'
  have e : ((5 : ℕ) : ℤ) = 5 := by norm_num
  rw [e] at h
  rw [h, h']

lemma neg_five_sym {H : ℕ} (h4 : H % 4 = 1) (h5 : H % 5 = 1) : jacobiSym (-5) H = 1 := by
  have hodd : Odd H := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg 5 hodd, ZMod.χ₄_nat_one_mod_four h4, five_sym h4 h5]
  norm_num

lemma x_one : x 1 = 5 := by
  unfold x
  rw [val1.1, val1.2]
  norm_num

/-- Half of an odd-index u as a natural number, with its residues. -/
lemma half_u {k : ℕ} (h2 : k % 2 = 1) (h3 : k % 3 ≠ 0) :
    ∃ H : ℕ, u k = 2 * (H : ℤ) ∧ H % 4 = 1 ∧ H % 5 = 1 := by
  have h8 := u_mod8_odd h2
  have h5 := u_mod5 h3
  have hp := (pos_uv k).1
  refine ⟨(u k).toNat / 2, ?_, ?_, ?_⟩ <;> omega

lemma chain_a (T M : ℕ) (hT4 : T % 4 = 2) (hT3 : T % 3 = 0) (hM : (M : ℤ) = u (3 * T)) :
    jacobiSym (x (4 * T)) M = -1 := by
  have hu3 : u (3 * T) % 8 = 7 := u_mod8_two (by omega)
  have hM4 : M % 4 = 3 := by omega
  have hx7 : x (2 * T - 1) % 8 = 7 := x_mod8_three (by omega)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, (Y : ℤ) = x (2 * T - 1) :=
    ⟨(x (2 * T - 1)).toNat, Int.toNat_of_nonneg (by linarith [x_pos (2 * T - 1)])⟩
  have hY8 : Y % 8 = 7 := by omega
  obtain ⟨H, hH, hH4, hH5⟩ := half_u (k := T - 1) (by omega) (by omega)
  have hoddY : Odd Y := Nat.odd_iff.mpr (by omega)
  -- step 1
  have s1 : jacobiSym (x (4 * T)) M = jacobiSym (Y : ℤ) M := by
    apply jac_congr
    have h := ident_c (m := 3 * T) (d := T) (by omega)
    have e1 : 3 * T + T = 4 * T := by omega
    have e2 : 3 * T - T - 1 = 2 * T - 1 := by omega
    rw [e1, e2] at h
    rw [hY, hM, h]
    exact ⟨2 * x T, by ring⟩
  -- step 2
  have s2 : jacobiSym (Y : ℤ) M = -jacobiSym (M : ℤ) Y :=
    jacobiSym.quadratic_reciprocity_three_mod_four (by omega) hM4
  -- step 3
  have s3 : jacobiSym (M : ℤ) Y = jacobiSym (2 * (H : ℤ)) Y := by
    apply jac_congr
    have h := ident_b (m := 2 * T - 1) (d := T) (by omega)
    have e1 : 2 * T - 1 + T + 1 = 3 * T := by omega
    have e2 : 2 * T - 1 - T = T - 1 := by omega
    rw [e1, e2] at h
    rw [hM, ← hH, h, hY]
    exact ⟨x T, by ring⟩
  -- step 4
  have s4 : jacobiSym (2 * (H : ℤ)) Y = jacobiSym (H : ℤ) Y := by
    rw [jacobiSym.mul_left, two_sym (Or.inr hY8), one_mul]
  -- step 5
  have s5 : jacobiSym (H : ℤ) Y = jacobiSym (Y : ℤ) H :=
    jacobiSym.quadratic_reciprocity_one_mod_four hH4 hoddY
  -- step 6
  have s6 : jacobiSym (Y : ℤ) H = jacobiSym (-5) H := by
    apply jac_congr
    have h := ident_a (m := T) (d := T - 1) (by omega)
    have e1 : T + (T - 1) = 2 * T - 1 := by omega
    have e2 : T - (T - 1) = 1 := by omega
    rw [e1, e2, x_one, hH] at h
    rw [hY]
    exact ⟨4 * x T, by linarith⟩
  rw [s1, s2, s3, s4, s5, s6, neg_five_sym hH4 hH5]

lemma chain_b (T M : ℕ) (hT4 : T % 4 = 2) (hT3 : T % 3 = 0) (hM : (M : ℤ) = u (3 * T)) :
    jacobiSym (x (8 * T)) M = -1 := by
  have hu3 : u (3 * T) % 8 = 7 := u_mod8_two (by omega)
  have hM4 : M % 4 = 3 := by omega
  have hoddM : Odd M := Nat.odd_iff.mpr (by omega)
  have hx1 : x (2 * T) % 8 = 1 := x_mod8_zero (by omega)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, (Z : ℤ) = x (2 * T) :=
    ⟨(x (2 * T)).toNat, Int.toNat_of_nonneg (by linarith [x_pos (2 * T)])⟩
  have hZ8 : Z % 8 = 1 := by omega
  obtain ⟨H, hH, hH4, hH5⟩ := half_u (k := T + 1) (by omega) (by omega)
  have hoddZ : Odd Z := Nat.odd_iff.mpr (by omega)
  have s1 : jacobiSym (x (8 * T)) M = jacobiSym (-(Z : ℤ)) M := by
    apply jac_congr
    have h := ident_a (m := 5 * T) (d := 3 * T) (by omega)
    have e1 : 5 * T + 3 * T = 8 * T := by omega
    have e2 : 5 * T - 3 * T = 2 * T := by omega
    rw [e1, e2] at h
    rw [hZ, hM]
    exact ⟨2 * x (5 * T), by linarith⟩
  have s2 : jacobiSym (-(Z : ℤ)) M = -jacobiSym (Z : ℤ) M := by
    rw [jacobiSym.neg _ hoddM, ZMod.χ₄_nat_three_mod_four hM4]
    ring
  have s3 : jacobiSym (Z : ℤ) M = jacobiSym (M : ℤ) Z :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hoddM
  have s4 : jacobiSym (M : ℤ) Z = jacobiSym (2 * (H : ℤ)) Z := by
    apply jac_congr
    have h := ident_b (m := 2 * T) (d := T - 1) (by omega)
    have e1 : 2 * T + (T - 1) + 1 = 3 * T := by omega
    have e2 : 2 * T - (T - 1) = T + 1 := by omega
    rw [e1, e2] at h
    rw [hM, ← hH, h, hZ]
    exact ⟨x (T - 1), by ring⟩
  have s5 : jacobiSym (2 * (H : ℤ)) Z = jacobiSym (H : ℤ) Z := by
    rw [jacobiSym.mul_left, two_sym (Or.inl hZ8), one_mul]
  have s6 : jacobiSym (H : ℤ) Z = jacobiSym (Z : ℤ) H :=
    jacobiSym.quadratic_reciprocity_one_mod_four hH4 hoddZ
  have s7 : jacobiSym (Z : ℤ) H = jacobiSym 5 H := by
    apply jac_congr
    have h := ident_c (m := T + 1) (d := T - 1) (by omega)
    have e1 : T + 1 + (T - 1) = 2 * T := by omega
    have e2 : T + 1 - (T - 1) - 1 = 1 := by omega
    rw [e1, e2, x_one, hH] at h
    rw [hZ]
    exact ⟨4 * x (T - 1), by linarith⟩
  rw [s1, s2, s3, s4, s5, s6, s7, five_sym hH4 hH5]

lemma half_per (T j : ℕ) : u (3 * T) ∣ x (j + 6 * T) + x j := by
  have h := ident_a (m := j + 3 * T) (d := 3 * T) (by omega)
  have e1 : j + 3 * T + 3 * T = j + 6 * T := by omega
  have e2 : j + 3 * T - 3 * T = j := by omega
  rw [e1, e2] at h
  rw [h]
  exact ⟨2 * x (j + 3 * T), by ring⟩

lemma full_per (T k : ℕ) : ∀ q : ℕ, u (3 * T) ∣ x (k + 12 * T * q) - x k
  | 0 => by simp
  | q + 1 => by
    have h0 := full_per T k q
    have h1 := half_per T (k + 12 * T * q)
    have h2 := half_per T (k + 12 * T * q + 6 * T)
    have e : k + 12 * T * q + 6 * T + 6 * T = k + 12 * T * (q + 1) := by ring
    rw [e] at h2
    have : x (k + 12 * T * (q + 1)) - x k
        = (x (k + 12 * T * (q + 1)) + x (k + 12 * T * q + 6 * T))
          - (x (k + 12 * T * q + 6 * T) + x (k + 12 * T * q))
          + (x (k + 12 * T * q) - x k) := by ring
    rw [this]
    exact dvd_add (dvd_sub h2 h1) h0

lemma not_sq_of_jac {a : ℤ} {M : ℕ} (h : jacobiSym a M = -1) (s : ℤ) : a ≠ s ^ 2 := by
  intro hs
  rw [hs, jacobiSym.pow_left] at h
  nlinarith [sq_nonneg (jacobiSym s M)]

lemma case24 (n : ℕ) (hn : 0 < n) (h24 : n % 24 = 0) (s : ℤ) : x n ≠ s ^ 2 := by
  obtain ⟨r, c, hc, hnc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.mp hn) 3
    (by norm_num)
  have hr : r ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hnc
    omega
  have h3r : 3 ∣ 3 ^ r := dvd_pow_self 3 hr
  have hoddr : 3 ^ r % 2 = 1 := by
    have : Odd (3 ^ r) := Odd.pow (by decide)
    exact Nat.odd_iff.mp this
  have h8 : 8 ∣ c := by
    have h8n : 8 ∣ 3 ^ r * c := by
      rw [← hnc]
      omega
    exact (Nat.Coprime.pow_right r (by norm_num : Nat.Coprime 8 3)).dvd_of_dvd_mul_left h8n
  obtain ⟨c', rfl⟩ := h8
  generalize 3 ^ r = k at hnc h3r hoddr
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = u (3 * (2 * k)) :=
    ⟨(u (3 * (2 * k))).toNat, Int.toNat_of_nonneg (by linarith [(pos_uv (3 * (2 * k))).1])⟩
  have hT4 : (2 * k) % 4 = 2 := by omega
  have hT3 : (2 * k) % 3 = 0 := by omega
  have hc3 : c' % 3 = 1 ∨ c' % 3 = 2 := by omega
  rcases hc3 with h1 | h2
  · have e : n = 4 * (2 * k) + 12 * (2 * k) * (c' / 3) := by
      have := Nat.div_add_mod c' 3
      rw [hnc]
      nlinarith
    have hd := full_per (2 * k) (4 * (2 * k)) (c' / 3)
    rw [← e, ← hM] at hd
    have hj := chain_a (2 * k) M hT4 hT3 hM
    rw [← jac_congr hd] at hj
    exact not_sq_of_jac hj s
  · have e : n = 8 * (2 * k) + 12 * (2 * k) * (c' / 3) := by
      have := Nat.div_add_mod c' 3
      rw [hnc]
      nlinarith
    have hd := full_per (2 * k) (8 * (2 * k)) (c' / 3)
    rw [← e, ← hM] at hd
    have hj := chain_b (2 * k) M hT4 hT3 hM
    rw [← jac_congr hd] at hj
    exact not_sq_of_jac hj s

theorem main (t w : ℕ) (h : t ^ 4 + 2 = 3 * w ^ 2) : t = 1 := by
  obtain ⟨n, hn, -⟩ := param w (t ^ 2) (by rw [← h]; ring)
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h1 : x 0 = 1 := by simp [x, u_zero, v_zero]
    rw [h1] at hn
    have h2 : t ^ 2 = 1 := by exact_mod_cast hn
    exact (Nat.pow_eq_one.mp h2).resolve_right (by norm_num)
  · exfalso
    have hs8 := sq_mod8 t
    have hs7 := sq_mod7 t
    have hs13 := sq_mod13 t
    have hxt : x n = (t : ℤ) ^ 2 := by
      rw [← hn]
      push_cast
      ring
    generalize t ^ 2 = sq at hn hs8 hs7 hs13
    by_cases h4 : n % 4 = 0
    · by_cases h8 : n % 8 = 4
      · have := x_mod7 h8
        omega
      · by_cases h3 : n % 3 = 0
        · have h24 : n % 24 = 0 := by omega
          exact case24 n hpos h24 (t : ℤ) hxt
        · have h12 : n % 12 = 4 ∨ n % 12 = 8 := by omega
          rcases h12 with h12 | h12
          · have := x_mod13_four h12
            omega
          · have := x_mod13_eight h12
            omega
    · have h123 : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases h123 with h1 | h2 | h3
      · have := x_mod8_one h1
        omega
      · have := x_mod8_two h2
        omega
      · have := x_mod8_three h3
        omega

end A235

theorem OMA.solution : OMA.R_oeis_a235334_R2.H1 := fun t w h => A235.main t w h
