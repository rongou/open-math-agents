import OMAReductions.R_oeis_a235334_R2
import Mathlib

-- Step oeis-a235334.R2.H2: t^4 + 12 = 7 w^2 has only the solution t = 2 in natural numbers.

/-!
The equation t^4 + 12 = 7 w^2 has only the solution t = 2 in natural numbers.

Both t and w are even: t = 2 s, w = 2 b, and X = 2 s^2 satisfies X^2 + 3 = 7 b^2.
Write (8 + 3 sqrt 7)^k = u k + v k * sqrt 7. Every solution of X^2 + 3 = 7 B^2 is
X = 2 u n + 7 v n or X = 5 u n + 14 v n. The second is 5 mod 7, never twice a square.
For the first, A n = 2 u n + 7 v n: odd n gives an odd value; for even n > 0 write
n = 2 S c with S a power of 3 and 3 not dividing c, and N = 1 + 28 (v S)^2. Then N = 5 mod 8,
N divides u (3 S), A n = +- A (2 S) or +- A (4 S) mod N, and both have Jacobi symbol +1
over N, while twice a square has symbol 0 or -1.
-/

namespace A235H2

/-- Powers of 8 + 3 sqrt 7 as pairs of integers. -/
def E : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (8 * (E n).1 + 21 * (E n).2, 3 * (E n).1 + 8 * (E n).2)

def u (n : ℕ) : ℤ := (E n).1

def v (n : ℕ) : ℤ := (E n).2

def A (n : ℕ) : ℤ := 2 * u n + 7 * v n

lemma u_zero : u 0 = 1 := rfl

lemma v_zero : v 0 = 0 := rfl

lemma u_succ (n : ℕ) : u (n + 1) = 8 * u n + 21 * v n := rfl

lemma v_succ (n : ℕ) : v (n + 1) = 3 * u n + 8 * v n := rfl

lemma add_formula (m : ℕ) : ∀ d : ℕ,
    u (m + d) = u m * u d + 7 * (v m * v d) ∧ v (m + d) = u m * v d + v m * u d
  | 0 => by simp [u_zero, v_zero]
  | d + 1 => by
    obtain ⟨h1, h2⟩ := add_formula m d
    rw [← add_assoc, u_succ, v_succ, u_succ, v_succ, h1, h2]
    constructor <;> ring

lemma norm_one : ∀ n : ℕ, u n ^ 2 - 7 * v n ^ 2 = 1
  | 0 => by simp [u_zero, v_zero]
  | n + 1 => by
    rw [u_succ, v_succ]
    linear_combination norm_one n

lemma pos_uv : ∀ n : ℕ, 1 ≤ u n ∧ 0 ≤ v n
  | 0 => by simp [u_zero, v_zero]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := pos_uv n
    rw [u_succ, v_succ]
    constructor <;> linarith

lemma u_mod7 : ∀ n : ℕ, u n % 7 = 1
  | 0 => by simp [u_zero]
  | n + 1 => by
    have h := u_mod7 n
    rw [u_succ]
    omega

lemma par8 : ∀ n : ℕ, (n % 2 = 0 → u n % 2 = 1 ∧ v n % 8 = 0) ∧
    (n % 2 = 1 → u n % 8 = 0 ∧ v n % 2 = 1)
  | 0 => by simp [u_zero, v_zero]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := par8 n
    rw [u_succ, v_succ]
    constructor
    · intro h
      have := h2 (by omega)
      omega
    · intro h
      have := h1 (by omega)
      omega

lemma dbl (m : ℕ) : u (2 * m) = 2 * u m ^ 2 - 1 ∧ v (2 * m) = 2 * u m * v m := by
  obtain ⟨h1, h2⟩ := add_formula m m
  have h3 := norm_one m
  rw [two_mul, h1, h2]
  constructor
  · linear_combination (-1 : ℤ) * h3
  · ring

lemma tripl (m : ℕ) : u (3 * m) = u m * (1 + 28 * v m ^ 2) := by
  obtain ⟨h1, -⟩ := add_formula (2 * m) m
  obtain ⟨d1, d2⟩ := dbl m
  have h3 := norm_one m
  have e : 3 * m = 2 * m + m := by ring
  rw [e, h1, d1, d2]
  linear_combination (2 * u m) * h3

lemma anti_step (P : ℕ) (M : ℤ) (hu : M ∣ u P + 1) (hv : M ∣ v P) (j : ℕ) :
    M ∣ A (j + P) + A j := by
  obtain ⟨h1, h2⟩ := add_formula j P
  have e : A (j + P) + A j = A j * (u P + 1) + (14 * v j + 7 * u j) * v P := by
    unfold A
    rw [h1, h2]
    ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left hu _) (Dvd.dvd.mul_left hv _)

lemma anti (P : ℕ) (M : ℤ) (hu : M ∣ u P + 1) (hv : M ∣ v P) (k : ℕ) :
    ∀ q : ℕ, M ∣ A (k + P * q) - A k ∨ M ∣ A (k + P * q) + A k
  | 0 => Or.inl (by simp)
  | q + 1 => by
    have hs := anti_step P M hu hv (k + P * q)
    have e : k + P * (q + 1) = k + P * q + P := by ring
    rw [e]
    rcases anti P M hu hv k q with h | h
    · right
      have e2 : A (k + P * q + P) + A k
          = (A (k + P * q + P) + A (k + P * q)) - (A (k + P * q) - A k) := by ring
      rw [e2]
      exact dvd_sub hs h
    · left
      have e2 : A (k + P * q + P) - A k
          = (A (k + P * q + P) + A (k + P * q)) - (A (k + P * q) + A k) := by ring
      rw [e2]
      exact dvd_sub hs h

lemma jac_congr {a b : ℤ} {M : ℕ} (h : (M : ℤ) ∣ a - b) : jacobiSym a M = jacobiSym b M := by
  have hba : b ≡ a [ZMOD M] := Int.modEq_iff_dvd.mpr h
  exact (jacobiSym.mod_left' hba).symm

lemma jac_two {N : ℕ} (h : N % 8 = 5) : jacobiSym 2 N = -1 := by
  have hodd : Odd N := Nat.odd_iff.mpr (by omega)
  have h2 : N % 2 ≠ 0 := by omega
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  simp [h2, h]

lemma no5 (V : ℕ) : (3 * V ^ 2 + 1) % 5 ≠ 0 := by
  have h : V % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  generalize V % 5 = a at h
  interval_cases a <;> simp

lemma jac_seven {N V : ℕ} (hN : N = 1 + 28 * V ^ 2) : jacobiSym 7 N = 1 := by
  have hN4 : N % 4 = 1 := by omega
  have hr := jacobiSym.quadratic_reciprocity_one_mod_four (a := N) (b := 7) hN4 (by decide)
  have e : ((7 : ℕ) : ℤ) = 7 := by norm_num
  rw [e] at hr
  rw [← hr]
  have hc : jacobiSym (N : ℤ) 7 = jacobiSym 1 7 := by
    apply jac_congr
    refine ⟨4 * (V : ℤ) ^ 2, ?_⟩
    rw [hN]
    push_cast
    ring
  rw [hc, jacobiSym.one_left]

lemma jac_V {N V : ℕ} (hN : N = 1 + 28 * V ^ 2) (hV : V % 2 = 1) :
    jacobiSym (V : ℤ) N = 1 := by
  have hN4 : N % 4 = 1 := by omega
  have hr := jacobiSym.quadratic_reciprocity_one_mod_four hN4 (Nat.odd_iff.mpr hV)
  rw [← hr]
  have hc : jacobiSym (N : ℤ) V = jacobiSym 1 V := by
    apply jac_congr
    refine ⟨28 * (V : ℤ), ?_⟩
    rw [hN]
    push_cast
    ring
  rw [hc, jacobiSym.one_left]

lemma jac_dvd {N V W : ℕ} (hN : N = 1 + 28 * V ^ 2) (hW : W % 2 = 1)
    (hd : W ∣ 3 * V ^ 2 + 1) : jacobiSym (W : ℤ) N = 1 := by
  have hN4 : N % 4 = 1 := by omega
  have hr := jacobiSym.quadratic_reciprocity_one_mod_four hN4 (Nat.odd_iff.mpr hW)
  rw [← hr]
  obtain ⟨k, hk⟩ := id hd
  have hk' : 3 * (V : ℤ) ^ 2 + 1 = W * k := by exact_mod_cast hk
  have hc : jacobiSym (N : ℤ) W = jacobiSym ((5 * (V : ℤ)) ^ 2) W := by
    apply jac_congr
    refine ⟨k, ?_⟩
    rw [hN]
    push_cast
    linear_combination hk'
  rw [hc]
  apply jacobiSym.sq_one'
  have h5 : Nat.Coprime 5 W := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_five]
    intro h
    exact no5 V (Nat.mod_eq_zero_of_dvd (dvd_trans h hd))
  have hV : Nat.Coprime V W := by
    have hco : IsCoprime (V : ℤ) (W : ℤ) := ⟨-3 * V, k, by linear_combination (-1 : ℤ) * hk'⟩
    exact Nat.isCoprime_iff_coprime.mp hco
  have h := Nat.Coprime.mul_left h5 hV
  have hg : Int.gcd ((5 * V : ℕ) : ℤ) (W : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact h
  push_cast at hg
  exact hg

lemma jac_prod {N V W : ℕ} (hN : N = 1 + 28 * V ^ 2) (hV : V % 2 = 1) (hW : W % 2 = 1)
    (hd : W ∣ 3 * V ^ 2 + 1) : N % 8 = 5 ∧ jacobiSym (28 * (V : ℤ) * W) N = 1 := by
  have hV2 : V ^ 2 % 2 = 1 := by simp [Nat.pow_mod, hV]
  have h8 : N % 8 = 5 := by omega
  refine ⟨h8, ?_⟩
  have e : 28 * (V : ℤ) * W = 2 * 2 * 7 * V * W := by ring
  rw [e, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
    jac_two h8, jac_seven hN, jac_V hN hV, jac_dvd hN hW hd]
  norm_num

/-- Twice a square is not congruent to plus or minus a residue of symbol 1. -/
lemma kill {N : ℕ} (h8 : N % 8 = 5) {a b : ℤ} (hb : jacobiSym b N = 1)
    (hd : (N : ℤ) ∣ a - b ∨ (N : ℤ) ∣ a + b) (s : ℤ) : a ≠ 2 * s ^ 2 := by
  intro hs
  have hodd : Odd N := Nat.odd_iff.mpr (by omega)
  have h1 : jacobiSym a N = 1 := by
    rcases hd with hd | hd
    · rw [jac_congr hd, hb]
    · have hd' : (N : ℤ) ∣ a - (-b) := by
        have e : a - (-b) = a + b := by ring
        rw [e]
        exact hd
      rw [jac_congr hd', jacobiSym.neg _ hodd, ZMod.χ₄_nat_one_mod_four (by omega), hb]
      norm_num
  rw [hs, jacobiSym.mul_left, jacobiSym.pow_left, jac_two h8] at h1
  nlinarith [sq_nonneg (jacobiSym s N)]

lemma core (S : ℕ) (hS : S % 2 = 1) :
    ∃ N : ℕ, N % 8 = 5 ∧ (N : ℤ) ∣ u (6 * S) + 1 ∧ (N : ℤ) ∣ v (6 * S) ∧
      jacobiSym (A (2 * S)) N = 1 ∧ jacobiSym (A (4 * S)) N = 1 := by
  obtain ⟨hu8, hv2⟩ := (par8 S).2 hS
  obtain ⟨hu1, hv0⟩ := pos_uv S
  have hn := norm_one S
  have hlt : 2 * v S < u S := by
    by_contra hc
    replace hc : u S ≤ 2 * v S := not_lt.mp hc
    have h2 : u S * u S ≤ (2 * v S) * (2 * v S) :=
      mul_le_mul hc hc (by linarith) (by linarith)
    nlinarith
  obtain ⟨V, hV⟩ : ∃ V : ℕ, v S = (V : ℤ) := ⟨(v S).toNat, by omega⟩
  obtain ⟨W1, hW1⟩ : ∃ W1 : ℕ, 2 * (W1 : ℤ) = u S - 2 * v S :=
    ⟨((u S - 2 * v S) / 2).toNat, by omega⟩
  obtain ⟨W2, hW2⟩ : ∃ W2 : ℕ, 2 * (W2 : ℤ) = u S + 2 * v S :=
    ⟨((u S + 2 * v S) / 2).toNat, by omega⟩
  have hVodd : V % 2 = 1 := by omega
  have hW1odd : W1 % 2 = 1 := by omega
  have hW2odd : W2 % 2 = 1 := by omega
  rw [hV] at hn hW1 hW2
  have hprod : 3 * (V : ℤ) ^ 2 + 1 = W1 * (4 * W2) := by
    linear_combination (-1 : ℤ) * hn - (2 * (W2 : ℤ)) * hW1 - (u S - 2 * (V : ℤ)) * hW2
  have hd1 : W1 ∣ 3 * V ^ 2 + 1 := ⟨4 * W2, by exact_mod_cast hprod⟩
  have hd2 : W2 ∣ 3 * V ^ 2 + 1 := ⟨4 * W1, by
    have : 3 * (V : ℤ) ^ 2 + 1 = W2 * (4 * W1) := by rw [hprod]; ring
    exact_mod_cast this⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 1 + 28 * V ^ 2 := ⟨_, rfl⟩
  have hNz : (N : ℤ) = 1 + 28 * (V : ℤ) ^ 2 := by rw [hN]; push_cast; ring
  obtain ⟨h8, j1⟩ := jac_prod hN hVodd hW1odd hd1
  obtain ⟨-, j2⟩ := jac_prod hN hVodd hW2odd hd2
  obtain ⟨d1, d2⟩ := dbl S
  obtain ⟨q1, q2⟩ := dbl (2 * S)
  obtain ⟨s1, s2⟩ := dbl (3 * S)
  have t1 := tripl S
  rw [hV] at d2 t1
  have e4 : 2 * (2 * S) = 4 * S := by ring
  have e6 : 2 * (3 * S) = 6 * S := by ring
  rw [e4] at q1 q2
  rw [e6] at s1 s2
  refine ⟨N, h8, ?_, ?_, ?_, ?_⟩
  · refine ⟨2 * u S ^ 2 * N, ?_⟩
    rw [s1, t1, hNz]
    ring
  · refine ⟨2 * u S * v (3 * S), ?_⟩
    rw [s2, t1, hNz]
    ring
  · rw [← j1]
    apply jac_congr
    refine ⟨2, ?_⟩
    unfold A
    rw [d1, d2, hNz]
    linear_combination 4 * hn - (14 * (V : ℤ)) * hW1
  · rw [← j2]
    apply jac_congr
    refine ⟨2 + 28 * (V : ℤ) ^ 2 + 14 * u S * V, ?_⟩
    unfold A
    rw [q1, q2, d1, d2, hNz]
    linear_combination (16 * u S ^ 2 + 112 * (V : ℤ) ^ 2 + 56 * u S * V) * hn
      - (14 * (V : ℤ)) * hW2

lemma even_case (n : ℕ) (hn : 0 < n) (h2 : n % 2 = 0) (s : ℤ) : A n ≠ 2 * s ^ 2 := by
  obtain ⟨r, c, hc, hnc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.mp hn) 3
    (by norm_num)
  have hoddr : 3 ^ r % 2 = 1 := by
    have : Odd (3 ^ r) := Odd.pow (by decide)
    exact Nat.odd_iff.mp this
  generalize 3 ^ r = S at hnc hoddr
  have hc2 : c % 2 = 0 := by
    have hm := Nat.mul_mod S c 2
    rw [← hnc, h2, hoddr] at hm
    omega
  obtain ⟨N, h8, hu, hv, j1, j2⟩ := core S hoddr
  have hc6 : c % 6 = 2 ∨ c % 6 = 4 := by omega
  rcases hc6 with h6 | h6
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, c = 6 * q + 2 := ⟨c / 6, by omega⟩
    have e : n = 2 * S + 6 * S * q := by rw [hnc, hq]; ring
    have hd := anti (6 * S) N hu hv (2 * S) q
    rw [← e] at hd
    exact kill h8 j1 hd s
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, c = 6 * q + 4 := ⟨c / 6, by omega⟩
    have e : n = 4 * S + 6 * S * q := by rw [hnc, hq]; ring
    have hd := anti (6 * S) N hu hv (4 * S) q
    rw [← e] at hd
    exact kill h8 j2 hd s

/-- Every solution of X^2 + 3 = 7 B^2 comes from one of two sequences. -/
lemma param : ∀ B X : ℕ, X ^ 2 + 3 = 7 * B ^ 2 →
    ∃ n : ℕ, ((X : ℤ) = 2 * u n + 7 * v n ∧ (B : ℤ) = u n + 2 * v n) ∨
      ((X : ℤ) = 5 * u n + 14 * v n ∧ (B : ℤ) = 2 * u n + 5 * v n) := by
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro X h
    by_cases hB : B < 6
    · have hX : X < 16 := by nlinarith
      interval_cases B <;> interval_cases X <;>
        first
        | omega
        | (refine ⟨0, Or.inl ⟨?_, ?_⟩⟩ <;> norm_num [u_zero, v_zero] <;> done)
        | (refine ⟨0, Or.inr ⟨?_, ?_⟩⟩ <;> norm_num [u_zero, v_zero])
    · have hB6 : 6 ≤ B := by omega
      have h1 : 21 * B ≤ 8 * X := by
        by_contra hc
        have hc' : 8 * X + 1 ≤ 21 * B := by omega
        nlinarith
      have h2 : 3 * X ≤ 8 * B := by
        by_contra hc
        have hc' : 8 * B + 1 ≤ 3 * X := by omega
        nlinarith
      have h3 : 7 * B < 3 * X := by
        by_contra hc
        have hc' : 3 * X ≤ 7 * B := by omega
        nlinarith
      have hz : (X : ℤ) ^ 2 + 3 = 7 * (B : ℤ) ^ 2 := by exact_mod_cast h
      obtain ⟨X', hX'⟩ : ∃ X' : ℕ, (X' : ℤ) = 8 * X - 21 * B := ⟨8 * X - 21 * B, by omega⟩
      obtain ⟨B', hB'⟩ : ∃ B' : ℕ, (B' : ℤ) = 8 * B - 3 * X := ⟨8 * B - 3 * X, by omega⟩
      have hlt : B' < B := by omega
      have heq : X' ^ 2 + 3 = 7 * B' ^ 2 := by
        have : (X' : ℤ) ^ 2 + 3 = 7 * (B' : ℤ) ^ 2 := by
          rw [hX', hB']
          linear_combination hz
        exact_mod_cast this
      obtain ⟨n, hn | hn⟩ := ih B' hlt X' heq
      · refine ⟨n + 1, Or.inl ⟨?_, ?_⟩⟩
        · rw [u_succ, v_succ]
          linarith [hn.1, hn.2]
        · rw [u_succ, v_succ]
          linarith [hn.1, hn.2]
      · refine ⟨n + 1, Or.inr ⟨?_, ?_⟩⟩
        · rw [u_succ, v_succ]
          linarith [hn.1, hn.2]
        · rw [u_succ, v_succ]
          linarith [hn.1, hn.2]

lemma fourth_mod4 (t : ℕ) : (t % 2 = 0 ∧ t ^ 4 % 4 = 0) ∨ (t % 2 = 1 ∧ t ^ 4 % 4 = 1) := by
  have h : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have e : t % 2 = (t % 4) % 2 := by omega
  rw [Nat.pow_mod, e]
  generalize t % 4 = a at h
  interval_cases a <;> simp

lemma sq_mod4 (t : ℕ) : (t % 2 = 0 ∧ t ^ 2 % 4 = 0) ∨ (t % 2 = 1 ∧ t ^ 2 % 4 = 1) := by
  have h : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have e : t % 2 = (t % 4) % 2 := by omega
  rw [Nat.pow_mod, e]
  generalize t % 4 = a at h
  interval_cases a <;> simp

lemma sq_mod7 (t : ℕ) : t ^ 2 % 7 = 0 ∨ t ^ 2 % 7 = 1 ∨ t ^ 2 % 7 = 2 ∨ t ^ 2 % 7 = 4 := by
  have h : t % 7 < 7 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  generalize t % 7 = a at h
  interval_cases a <;> simp

theorem main (t w : ℕ) (h : t ^ 4 + 12 = 7 * w ^ 2) : t = 2 := by
  have ht := fourth_mod4 t
  have hw := sq_mod4 w
  have ht2 : t % 2 = 0 := by omega
  have hw2 : w % 2 = 0 := by omega
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = 2 * s := ⟨t / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, w = 2 * b := ⟨w / 2, by omega⟩
  have h' : (2 * s ^ 2) ^ 2 + 3 = 7 * b ^ 2 := by nlinarith [h]
  have hs7 := sq_mod7 s
  obtain ⟨n, hn | hn⟩ := param b (2 * s ^ 2) h'
  · have hx : A n = 2 * (s : ℤ) ^ 2 := by
      have := hn.1
      push_cast at this
      unfold A
      linarith
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · unfold A at hx
      rw [u_zero, v_zero] at hx
      have h1 : (s : ℤ) ^ 2 = 1 := by linarith
      have h2 : s ^ 2 = 1 := by exact_mod_cast h1
      have h3 : s = 1 := (Nat.pow_eq_one.mp h2).resolve_right (by norm_num)
      rw [h3]
    · by_cases he : n % 2 = 0
      · exact absurd hx (even_case n hpos he (s : ℤ))
      · exfalso
        have hv := ((par8 n).2 (by omega)).2
        unfold A at hx
        omega
  · exfalso
    have hu := u_mod7 n
    have hx := hn.1
    push_cast at hx
    have hz : (s : ℤ) ^ 2 = ((s ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hz] at hx
    generalize s ^ 2 = q at hx hs7
    omega

end A235H2

theorem OMA.solution : OMA.R_oeis_a235334_R2.H2 := fun t w h => A235H2.main t w h
