import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Eisenstein `ℤ[ω]` `p`-th Power Descent Reduction of
`BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H1` (unramified signature `(3, 3, p)` for
primes `5 ≤ p`: `4 * b ^ p ≠ a ^ (2 * p) + 3 * t ^ 2`, unifying both signed orientations).

Proves unconditionally inside `main`:
1. **Self-contained Eisenstein `ℤ[ω]` (`ω ^ 2 + ω + 1 = 0`) Euclidean domain & zero-obstruction
   6-unit absorption:** Encapsulated cleanly inside `eis_pow_r_coords` via local `PLift (ℤ × ℤ)`
   instances (zero top-level `structure`/`def`/`instance`). Uses the integer norm bound
   `8 * (ra ^ 2 - ra * rb + rb ^ 2) + 4 * (ra + rb) ^ 2 = 12 * ra ^ 2 + 12 * rb ^ 2 ≤ 6 * m ^ 2`,
   uniform parity-free coprimality `α + conj α = a ^ p` (works for both `Odd a` and `Even a`),
   and exact 6-unit absorption (`w ^ 6 = 1` ⇒ `w = w ^ p` for `p % 6 = 1`, `w = (w ^ 5) ^ p` for
   `p % 6 = 5`) to extract coprime `(u, v : ℤ)` with `u ^ 2 - u * v + v ^ 2 = b`,
   `¬ (3 : ℤ) ∣ u + v`, `¬ (3 : ℤ) ∣ 2 * u - v`, `v % 2 = a % 2`, `(2 * u - v) ∣ a ^ p`,
   `v ∣ t`, and `(⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ p = ⟨2 ^ (p - 1) * a ^ p, 2 ^ (p - 1) * t⟩`.
2. **Preserves all upstream invariants (`t ≠ a ^ p`, `t.Coprime b`, `Odd b`, sharp 2-adic
   dichotomy) and splits cleanly into two walls:**
   * `H1` (`p = 5`, Poonen unramified `(3, 3, 5)` quintic): exact factorization
     `(a : ℤ) ^ 5 = (2 * u - v) * (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4)`,
     `(t : ℤ) = v * (5 * u ^ 4 - 10 * u ^ 3 * v + 5 * u * v ^ 3 - v ^ 4)`, and exact cofactor
     common-prime bound `q = 5`.
   * `H2` (prime `7 ≤ p`): exact `Zsqrtd (-3)` `p`-th power descent with all divisibility,
     mod-3, parity, and 2-adic invariants preserved.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1

/-- Unramified `(3, 3, 5)` Poonen Eisenstein descent wall: `4 * b ^ 5 = a ^ 10 + 3 * t ^ 2`
reduced unconditionally via `ℤ[ω]` 5th-power factorization to coprime Eisenstein coordinates
`(u, v)` with `u ^ 2 - u * v + v ^ 2 = b`, preserving `t ≠ a ^ 5`, `t.Coprime b`, `Odd b`,
and the sharp 2-adic dichotomy, with exact quintic factorization
`(a : ℤ) ^ 5 = (2 * u - v) * (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4)`,
`(t : ℤ) = v * (5 * u ^ 4 - 10 * u ^ 3 * v + 5 * u * v ^ 3 - v ^ 4)`, and cofactor
common-prime bound `q = 5`. -/
def H1 : Prop :=
  ∀ a b t : ℕ, ∀ u v : ℤ,
    0 < a → 7 ≤ b → 0 < t → t ≠ a ^ 5 →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    ((Even a ∧ t % 4 = 2 ∧ 32 ∣ a ^ 5) ∨ (Odd a ∧ Odd t)) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    ¬ (3 : ℤ) ∣ u + v → ¬ (3 : ℤ) ∣ 2 * u - v →
    2 * u - v ≠ 0 → v ≠ 0 → v % 2 = (a : ℤ) % 2 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * u - v →
      (q : ℤ) ∣ u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4 → q = 5) →
    (t : ℤ) = v * (5 * u ^ 4 - 10 * u ^ 3 * v + 5 * u * v ^ 3 - v ^ 4) →
    (a : ℤ) ^ 5 ≠ (2 * u - v) * (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4)

/-- Unramified `(3, 3, p)` Eisenstein `p`-th power descent wall for primes `7 ≤ p`:
`4 * b ^ p = a ^ (2 * p) + 3 * t ^ 2` reduced unconditionally via `ℤ[ω]` `p`-th power
factorization (with zero-obstruction 6-unit absorption) to coprime Eisenstein coordinates
`(u, v)` preserving `t ≠ a ^ p`, `t.Coprime b`, `Odd b`, and the sharp 2-adic dichotomy,
with `u ^ 2 - u * v + v ^ 2 = b`, `(2 * u - v) ∣ a ^ p`, `v ∣ t`, `v % 2 = a % 2`, and
`(⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ p = ⟨2 ^ (p - 1) * a ^ p, 2 ^ (p - 1) * t⟩`. -/
def H2 : Prop :=
  ∀ p a b t : ℕ, ∀ u v : ℤ,
    p.Prime → 7 ≤ p → 0 < a → 7 ≤ b → 0 < t → t ≠ a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ a → ¬ 3 ∣ b → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    ((Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t)) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    ¬ (3 : ℤ) ∣ u + v → ¬ (3 : ℤ) ∣ 2 * u - v →
    2 * u - v ≠ 0 → v ≠ 0 → v % 2 = (a : ℤ) % 2 →
    (2 * u - v) ∣ (a : ℤ) ^ p → v ∣ (t : ℤ) →
    (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ p ≠ ⟨2 ^ (p - 1) * (a : ℤ) ^ p, 2 ^ (p - 1) * (t : ℤ)⟩

section Helpers

private theorem z3_mul_mk (a b c d : ℤ) :
    (⟨a, b⟩ : Zsqrtd (-3)) * ⟨c, d⟩ = ⟨a * c - 3 * b * d, a * d + b * c⟩ := by
  apply Zsqrtd.ext
  · simp only [Zsqrtd.re_mul]; ring
  · simp only [Zsqrtd.im_mul]

private theorem z3_int_mul (k : ℤ) (z : Zsqrtd (-3)) :
    ((k : ℤ) : Zsqrtd (-3)) * z = ⟨k * z.re, k * z.im⟩ := by
  apply Zsqrtd.ext <;>
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring

private theorem z3_odd_pow_dvd (X Y : ℤ) :
    ∀ k : ℕ,
      X ∣ ((⟨X, Y⟩ : Zsqrtd (-3)) ^ (2 * k + 1)).re ∧
      Y ∣ ((⟨X, Y⟩ : Zsqrtd (-3)) ^ (2 * k + 1)).im := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    obtain ⟨⟨rx, hrx⟩, ⟨ry, hry⟩⟩ := ih
    set R : ℤ := ((⟨X, Y⟩ : Zsqrtd (-3)) ^ (2 * k + 1)).re
    set I : ℤ := ((⟨X, Y⟩ : Zsqrtd (-3)) ^ (2 * k + 1)).im
    have hpow : (⟨X, Y⟩ : Zsqrtd (-3)) ^ (2 * (k + 1) + 1) =
        (⟨X, Y⟩ : Zsqrtd (-3)) ^ (2 * k + 1) * ((⟨X, Y⟩ : Zsqrtd (-3)) * ⟨X, Y⟩) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, sq]
    rw [hpow]
    constructor
    · refine ⟨rx * (X ^ 2 - 3 * Y ^ 2) - 6 * I * Y, ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      dsimp only [R, I] at hrx ⊢
      linear_combination (X ^ 2 - 3 * Y ^ 2) * hrx
    · refine ⟨2 * R * X + ry * (X ^ 2 - 3 * Y ^ 2), ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      dsimp only [R, I] at hry ⊢
      linear_combination (X ^ 2 - 3 * Y ^ 2) * hry

private theorem eis_norm_eq_zero_iff (a b : ℤ) :
    a ^ 2 - a * b + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hn
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * hn
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have ha : a = 0 := by rw [hb] at h4; nlinarith [sq_nonneg a]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩; ring

private theorem eis_rounded_bound (a : ℤ) (m : ℕ) (hm : 0 < m) :
    -(m : ℤ) ≤ 2 * (a - (m : ℤ) * a.bdiv m) ∧ 2 * (a - (m : ℤ) * a.bdiv m) ≤ (m : ℤ) := by
  rw [← Int.bmod_eq_self_sub_mul_bdiv]
  have lo := Int.le_bmod (x := a) hm
  have hi := Int.bmod_le (x := a) hm
  omega

private theorem eis_division {a1 b1 a2 b2 : ℤ} (hy : ¬ (a2 = 0 ∧ b2 = 0)) :
    ∃ q1 q2 : ℤ,
      ((a1 - (a2 * q1 - b2 * q2)) ^ 2 -
        (a1 - (a2 * q1 - b2 * q2)) * (b1 - (a2 * q2 + b2 * q1 - b2 * q2)) +
        (b1 - (a2 * q2 + b2 * q1 - b2 * q2)) ^ 2).natAbs <
      (a2 ^ 2 - a2 * b2 + b2 ^ 2).natAbs := by
  set ny : ℤ := a2 ^ 2 - a2 * b2 + b2 ^ 2
  have hny_pos : 0 < ny := by
    have h4 : 4 * ny = (2 * a2 - b2) ^ 2 + 3 * b2 ^ 2 := by dsimp only [ny]; ring
    by_contra hle
    have hz : ny = 0 := by nlinarith [sq_nonneg (2 * a2 - b2), sq_nonneg b2]
    exact hy ((eis_norm_eq_zero_iff a2 b2).mp hz)
  set m : ℕ := ny.natAbs
  have hmy : (m : ℤ) = ny := Int.natAbs_of_nonneg hny_pos.le
  have hm_pos : 0 < m := by omega
  set ea : ℤ := a1 * a2 - a1 * b2 + b1 * b2
  set eb : ℤ := b1 * a2 - a1 * b2
  let q1 : ℤ := ea.bdiv m
  let q2 : ℤ := eb.bdiv m
  refine ⟨q1, q2, ?_⟩
  set da : ℤ := a1 - (a2 * q1 - b2 * q2)
  set db : ℤ := b1 - (a2 * q2 + b2 * q1 - b2 * q2)
  set ra : ℤ := ea - (m : ℤ) * q1
  set rb : ℤ := eb - (m : ℤ) * q2
  have hra : da * a2 - da * b2 + db * b2 = ra := by
    dsimp only [da, db, ea, ra, ny] at hmy ⊢
    linear_combination q1 * hmy
  have hrb : db * a2 - da * b2 = rb := by
    dsimp only [da, db, eb, rb, ny] at hmy ⊢
    linear_combination q2 * hmy
  have hmul : (da ^ 2 - da * db + db ^ 2) * ny = ra ^ 2 - ra * rb + rb ^ 2 := by
    rw [← hra, ← hrb]
    dsimp only [ny]
    ring
  obtain ⟨ha_lo, ha_hi⟩ := eis_rounded_bound ea m hm_pos
  obtain ⟨hb_lo, hb_hi⟩ := eis_rounded_bound eb m hm_pos
  change -(m : ℤ) ≤ 2 * ra at ha_lo
  change 2 * ra ≤ (m : ℤ) at ha_hi
  change -(m : ℤ) ≤ 2 * rb at hb_lo
  change 2 * rb ≤ (m : ℤ) at hb_hi
  set rn : ℤ := ra ^ 2 - ra * rb + rb ^ 2
  have hrn_nn : 0 ≤ rn := by
    have h4 : 4 * rn = (2 * ra - rb) ^ 2 + 3 * rb ^ 2 := by dsimp only [rn]; ring
    nlinarith [sq_nonneg (2 * ra - rb), sq_nonneg rb]
  have hup : 8 * rn + 4 * (ra + rb) ^ 2 = 12 * ra ^ 2 + 12 * rb ^ 2 := by
    dsimp only [rn]; ring
  have hra2 : 4 * ra ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith only [ha_lo, ha_hi]
  have hrb2 : 4 * rb ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith only [hb_lo, hb_hi]
  have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 := sq_pos_of_pos (Int.natCast_pos.mpr hm_pos)
  have hr_lt : rn.natAbs < m * m := by
    have h1 : (rn.natAbs : ℤ) < (m : ℤ) ^ 2 := by
      rw [Int.natAbs_of_nonneg hrn_nn]
      nlinarith only [hup, hra2, hrb2, hm2_pos, sq_nonneg (ra + rb)]
    have h2 : (rn.natAbs : ℤ) < ((m * m : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; nlinarith only [h1]
    exact Int.ofNat_lt.mp h2
  have hmul_abs : (da ^ 2 - da * db + db ^ 2).natAbs * m = rn.natAbs := by
    have h1 := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul] at h1
    exact h1
  exact Nat.lt_of_mul_lt_mul_right (hmul_abs.symm ▸ hr_lt)

private theorem eis_pow_r_coords {r : ℕ} {a b t : ℤ}
    (hr5 : 5 ≤ r) (hr6 : r % 6 = 1 ∨ r % 6 = 5)
    (hb_pos : 0 < b) (hb_odd : b % 2 = 1) (hcop : IsCoprime a b)
    (heq : 4 * b ^ r = a ^ (2 * r) + 3 * t ^ 2) :
    ∃ u v : ℤ,
      IsCoprime u v ∧
      u ^ 2 - u * v + v ^ 2 = b ∧
      v % 2 = a % 2 ∧
      (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ r =
        ⟨2 ^ (r - 1) * a ^ r, 2 ^ (r - 1) * t⟩ := by
  have hpar_sq : ∀ z : ℤ, z % 2 = (z ^ 2) % 2 := fun z => by
    obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, z = 2 * k ∨ z = 2 * k + 1 := ⟨z / 2, by omega⟩
    · rw [hk]
      have h1 : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      rw [h1]; omega
    · rw [hk]
      have h1 : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
      rw [h1]; omega
  have hpar_pow : ∀ (z : ℤ) (n : ℕ), 1 ≤ n → (z ^ n) % 2 = z % 2 := fun z n hn => by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [pow_succ, Int.mul_emod, ih (by omega), ← Int.mul_emod, ← sq, ← hpar_sq z]
  have har_sq : a ^ (2 * r) = (a ^ r) ^ 2 := by rw [mul_comm, pow_mul]
  have hpar_at : (a ^ r) % 2 = t % 2 := by
    have h1 : (a ^ r) ^ 2 % 2 = (a ^ r) % 2 := (hpar_sq (a ^ r)).symm
    have h2 : t ^ 2 % 2 = t % 2 := (hpar_sq t).symm
    rw [har_sq] at heq
    omega
  set x : ℤ := (a ^ r + t) / 2
  have hx_eq : 2 * x - t = a ^ r := by dsimp only [x]; omega
  have hnorm_xt : x ^ 2 - x * t + t ^ 2 = b ^ r := by
    have h4 : 4 * (x ^ 2 - x * t + t ^ 2) = 4 * b ^ r := by
      calc
        4 * (x ^ 2 - x * t + t ^ 2) = (2 * x - t) ^ 2 + 3 * t ^ 2 := by ring
        _ = (a ^ r) ^ 2 + 3 * t ^ 2 := by rw [hx_eq]
        _ = a ^ (2 * r) + 3 * t ^ 2 := by rw [← har_sq]
        _ = 4 * b ^ r := heq.symm
    linarith only [h4]
  let : Zero (PLift (ℤ × ℤ)) := ⟨PLift.up (0, 0)⟩
  let : One (PLift (ℤ × ℤ)) := ⟨PLift.up (1, 0)⟩
  let : Add (PLift (ℤ × ℤ)) :=
    ⟨fun p q => PLift.up (p.down.1 + q.down.1, p.down.2 + q.down.2)⟩
  let : Neg (PLift (ℤ × ℤ)) :=
    ⟨fun p => PLift.up (-p.down.1, -p.down.2)⟩
  let : Mul (PLift (ℤ × ℤ)) :=
    ⟨fun p q => PLift.up (p.down.1 * q.down.1 - p.down.2 * q.down.2,
      p.down.1 * q.down.2 + p.down.2 * q.down.1 - p.down.2 * q.down.2)⟩
  have hext : ∀ {p q : PLift (ℤ × ℤ)}, p.down.1 = q.down.1 → p.down.2 = q.down.2 → p = q := by
    rintro ⟨⟨p1, p2⟩⟩ ⟨⟨q1, q2⟩⟩ h1 h2
    dsimp only at h1 h2
    rw [h1, h2]
  have h0a : ((0 : PLift (ℤ × ℤ))).down.1 = 0 := rfl
  have h0b : ((0 : PLift (ℤ × ℤ))).down.2 = 0 := rfl
  have h1a : ((1 : PLift (ℤ × ℤ))).down.1 = 1 := rfl
  have h1b : ((1 : PLift (ℤ × ℤ))).down.2 = 0 := rfl
  have hadda : ∀ p q : PLift (ℤ × ℤ), (p + q).down.1 = p.down.1 + q.down.1 := fun _ _ => rfl
  have haddb : ∀ p q : PLift (ℤ × ℤ), (p + q).down.2 = p.down.2 + q.down.2 := fun _ _ => rfl
  have hnega : ∀ p : PLift (ℤ × ℤ), (-p).down.1 = -p.down.1 := fun _ => rfl
  have hnegb : ∀ p : PLift (ℤ × ℤ), (-p).down.2 = -p.down.2 := fun _ => rfl
  have hmula : ∀ p q : PLift (ℤ × ℤ),
      (p * q).down.1 = p.down.1 * q.down.1 - p.down.2 * q.down.2 := fun _ _ => rfl
  have hmulb : ∀ p q : PLift (ℤ × ℤ),
      (p * q).down.2 = p.down.1 * q.down.2 + p.down.2 * q.down.1 - p.down.2 * q.down.2 :=
    fun _ _ => rfl
  let : CommRing (PLift (ℤ × ℤ)) := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun _ _ _ => hext (by simp only [hadda]; ring) (by simp only [haddb]; ring)
    zero_add := fun _ =>
      hext (by simp only [hadda, h0a]; ring) (by simp only [haddb, h0b]; ring)
    add_zero := fun _ =>
      hext (by simp only [hadda, h0a]; ring) (by simp only [haddb, h0b]; ring)
    neg_add_cancel := fun _ =>
      hext (by simp only [hadda, hnega, h0a]; ring) (by simp only [haddb, hnegb, h0b]; ring)
    add_comm := fun _ _ => hext (by simp only [hadda]; ring) (by simp only [haddb]; ring)
    left_distrib := fun _ _ _ =>
      hext (by simp only [hmula, hadda, haddb]; ring) (by simp only [hmulb, hadda, haddb]; ring)
    right_distrib := fun _ _ _ =>
      hext (by simp only [hmula, hadda, haddb]; ring) (by simp only [hmulb, hadda, haddb]; ring)
    zero_mul := fun _ =>
      hext (by simp only [hmula, h0a, h0b]; ring) (by simp only [hmulb, h0a, h0b]; ring)
    mul_zero := fun _ =>
      hext (by simp only [hmula, h0a, h0b]; ring) (by simp only [hmulb, h0a, h0b]; ring)
    mul_assoc := fun _ _ _ =>
      hext (by simp only [hmula, hmulb]; ring) (by simp only [hmula, hmulb]; ring)
    one_mul := fun _ =>
      hext (by simp only [hmula, h1a, h1b]; ring) (by simp only [hmulb, h1a, h1b]; ring)
    mul_one := fun _ =>
      hext (by simp only [hmula, h1a, h1b]; ring) (by simp only [hmulb, h1a, h1b]; ring)
    mul_comm := fun _ _ => hext (by simp only [hmula]; ring) (by simp only [hmulb]; ring)
  }
  let : Nontrivial (PLift (ℤ × ℤ)) :=
    ⟨⟨0, 1, fun h => by
      have h1 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.1) h
      rw [h0a, h1a] at h1
      norm_num at h1⟩⟩
  have hsuba : ∀ p q : PLift (ℤ × ℤ), (p - q).down.1 = p.down.1 - q.down.1 := fun _ _ => by
    rw [sub_eq_add_neg, hadda, hnega]; ring
  have hsubb : ∀ p q : PLift (ℤ × ℤ), (p - q).down.2 = p.down.2 - q.down.2 := fun _ _ => by
    rw [sub_eq_add_neg, haddb, hnegb]; ring
  have hint : ∀ k : ℤ, (k : PLift (ℤ × ℤ)) = PLift.up (k, 0) := fun k => by
    refine Int.induction_on k ?_ ?_ ?_
    · rw [Int.cast_zero]; rfl
    · intro i ih
      rw [Int.cast_add, Int.cast_one, ih]
      exact hext (by rw [hadda, h1a]) (by rw [haddb, h1b]; ring)
    · intro i ih
      rw [Int.cast_sub, Int.cast_one, ih]
      exact hext (by rw [hsuba, h1a]) (by rw [hsubb, h1b]; ring)
  let conj (p : PLift (ℤ × ℤ)) : PLift (ℤ × ℤ) := PLift.up (p.down.1 - p.down.2, -p.down.2)
  let norm (p : PLift (ℤ × ℤ)) : ℤ := p.down.1 ^ 2 - p.down.1 * p.down.2 + p.down.2 ^ 2
  have hnorm_one : norm 1 = 1 := by dsimp only [norm]; rw [h1a, h1b]; ring
  have hnorm_mul : ∀ p q : PLift (ℤ × ℤ), norm (p * q) = norm p * norm q := fun _ _ => by
    dsimp only [norm]; rw [hmula, hmulb]; ring
  have hnorm_pow : ∀ (p : PLift (ℤ × ℤ)) (n : ℕ), norm (p ^ n) = (norm p) ^ n := fun p n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, hnorm_one]
    | succ k ih => rw [pow_succ, pow_succ, hnorm_mul, ih]
  have hnorm_nn : ∀ p : PLift (ℤ × ℤ), 0 ≤ norm p := fun p => by
    have h4 : 4 * norm p = (2 * p.down.1 - p.down.2) ^ 2 + 3 * p.down.2 ^ 2 := by
      dsimp only [norm]; ring
    nlinarith [sq_nonneg (2 * p.down.1 - p.down.2), sq_nonneg p.down.2]
  have hnorm_conj : ∀ p : PLift (ℤ × ℤ), (norm p : PLift (ℤ × ℤ)) = p * conj p := fun p => by
    rw [hint]
    exact hext (by rw [hmula]; dsimp only [norm, conj]; ring)
      (by rw [hmulb]; dsimp only [conj]; ring)
  have hnorm_zero : ∀ p : PLift (ℤ × ℤ), norm p = 0 ↔ p = 0 := fun p => by
    constructor
    · intro hn
      obtain ⟨ha, hb⟩ := (eis_norm_eq_zero_iff p.down.1 p.down.2).mp hn
      exact hext ha hb
    · intro hp0; rw [hp0]; dsimp only [norm]; rw [h0a, h0b]; ring
  have hdiv : ∀ p q : PLift (ℤ × ℤ), q ≠ 0 →
      ∃ k : PLift (ℤ × ℤ), (norm (p - q * k)).natAbs < (norm q).natAbs := by
    intro p q hq
    have hqn : ¬ (q.down.1 = 0 ∧ q.down.2 = 0) := fun ⟨h1, h2⟩ => hq (hext h1 h2)
    obtain ⟨q1, q2, hlt⟩ := eis_division (a1 := p.down.1) (b1 := p.down.2) hqn
    refine ⟨PLift.up (q1, q2), ?_⟩
    have h1 : (p - q * PLift.up (q1, q2)).down.1 = p.down.1 - (q.down.1 * q1 - q.down.2 * q2) := by
      rw [hsuba, hmula]
    have h2 : (p - q * PLift.up (q1, q2)).down.2 =
        p.down.2 - (q.down.1 * q2 + q.down.2 * q1 - q.down.2 * q2) := by
      rw [hsubb, hmulb]
    dsimp only [norm]
    rw [h1, h2]
    exact hlt
  let : EuclideanDomain (PLift (ℤ × ℤ)) := by
    classical
    let q (p y : PLift (ℤ × ℤ)) : PLift (ℤ × ℤ) :=
      if h : y = 0 then 0 else (hdiv p y h).choose
    exact {
      quotient := q
      quotient_zero := fun _ => dif_pos rfl
      remainder := fun p y => p - y * q p y
      quotient_mul_add_remainder_eq := fun _ _ => by ring
      r := fun p y => (norm p).natAbs < (norm y).natAbs
      r_wellFounded := (measure fun p : PLift (ℤ × ℤ) => (norm p).natAbs).wf
      remainder_lt := by
        intro p y hy
        simp only [q, dif_neg hy]
        exact (hdiv p y hy).choose_spec
      mul_left_not_lt := by
        intro p y hy
        rw [hnorm_mul, Int.natAbs_mul]
        have hz : 0 < (norm y).natAbs := Int.natAbs_pos.mpr (mt (hnorm_zero y).mp hy)
        exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left (norm p).natAbs hz)
    }
  let := IsBezout.toGCDDomain (PLift (ℤ × ℤ))
  let α : PLift (ℤ × ℤ) := PLift.up (x, t)
  have hα_norm : norm α = b ^ r := hnorm_xt
  have hrel : ∀ z : PLift (ℤ × ℤ), z ∣ α → z ∣ conj α → IsUnit z := by
    intro z hza hzc
    have hzb : z ∣ (b : PLift (ℤ × ℤ)) ^ r := by
      rw [← Int.cast_pow, ← hα_norm, hnorm_conj]
      exact dvd_mul_of_dvd_left hza (conj α)
    have hα_add : α + conj α = (a : PLift (ℤ × ℤ)) ^ r := by
      rw [← Int.cast_pow, hint]
      exact hext (by rw [hadda]; dsimp only [α, conj]; linarith only [hx_eq])
        (by rw [haddb]; dsimp only [α, conj]; ring)
    have hza' : z ∣ (a : PLift (ℤ × ℤ)) ^ r := by
      rw [← hα_add]; exact dvd_add hza hzc
    have hcop_r : IsCoprime ((a : PLift (ℤ × ℤ)) ^ r) ((b : PLift (ℤ × ℤ)) ^ r) := by
      have h1 : IsCoprime (a ^ r) (b ^ r) := (hcop.pow_left).pow_right
      simpa only [map_pow, eq_intCast] using h1.map (Int.castRingHom (PLift (ℤ × ℤ)))
    exact hcop_r.isRelPrime hza' hzb
  have hp : α * conj α = (b : PLift (ℤ × ℤ)) ^ r := by
    rw [← hnorm_conj, hα_norm, Int.cast_pow]
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hrel) hp
  have hun1 : norm (u : PLift (ℤ × ℤ)) = 1 := by
    have hmul : norm (u.val * u.inv) = 1 := by rw [u.val_inv, hnorm_one]
    rw [hnorm_mul] at hmul
    have habs : (norm u.val).natAbs * (norm u.inv).natAbs = 1 := by
      have h1 := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using h1
    have h1 : (norm u.val).natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, habs.symm⟩
    have hnn := hnorm_nn u.val
    rcases Int.natAbs_eq (norm u.val) with h | h <;> omega
  have hu6 : (u : PLift (ℤ × ℤ)) ^ 6 = 1 := by
    set ua : ℤ := (u : PLift (ℤ × ℤ)).down.1
    set ub : ℤ := (u : PLift (ℤ × ℤ)).down.2
    have h4u : (2 * ua - ub) ^ 2 + 3 * ub ^ 2 = 4 := by
      dsimp only [ua, ub]; linear_combination 4 * hun1
    have hub_cases : ub = -1 ∨ ub = 0 ∨ ub = 1 := by
      by_contra h
      have hge2 : ub ≤ -2 ∨ 2 ≤ ub := by omega
      have hsq : 4 ≤ ub ^ 2 := by rcases hge2 with h1 | h1 <;> nlinarith
      nlinarith [sq_nonneg (2 * ua - ub)]
    have hp6 : (u : PLift (ℤ × ℤ)) ^ 6 =
        ((u : PLift (ℤ × ℤ)) * (u : PLift (ℤ × ℤ))) *
        ((u : PLift (ℤ × ℤ)) * (u : PLift (ℤ × ℤ))) *
        ((u : PLift (ℤ × ℤ)) * (u : PLift (ℤ × ℤ))) := by ring
    have hcheck : ∀ c1 c2 : ℤ, ua = c1 → ub = c2 →
        (c1 = 1 ∧ c2 = 0 ∨ c1 = -1 ∧ c2 = 0 ∨ c1 = 0 ∧ c2 = 1 ∨
         c1 = 0 ∧ c2 = -1 ∨ c1 = 1 ∧ c2 = 1 ∨ c1 = -1 ∧ c2 = -1) →
        (u : PLift (ℤ × ℤ)) ^ 6 = 1 := by
      intro c1 c2 ha hb hcases
      have hu_eq : (u : PLift (ℤ × ℤ)) = PLift.up (c1, c2) := hext ha hb
      rw [hp6, hu_eq]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hext (by simp only [hmula, hmulb, h1a]; norm_num)
          (by simp only [hmula, hmulb, h1b]; norm_num)
    rcases hub_cases with hb | hb | hb
    · rw [hb] at h4u
      have hfac : (2 * ua) * (2 * ua + 2) = 0 := by linear_combination h4u
      rcases mul_eq_zero.mp hfac with h | h
      · exact hcheck 0 (-1) (by omega) hb (by right; right; right; left; exact ⟨rfl, rfl⟩)
      · exact hcheck (-1) (-1) (by omega) hb (by right; right; right; right; right; exact ⟨rfl, rfl⟩)
    · rw [hb] at h4u
      have hfac : (2 * ua - 2) * (2 * ua + 2) = 0 := by linear_combination h4u
      rcases mul_eq_zero.mp hfac with h | h
      · exact hcheck 1 0 (by omega) hb (by left; exact ⟨rfl, rfl⟩)
      · exact hcheck (-1) 0 (by omega) hb (by right; left; exact ⟨rfl, rfl⟩)
    · rw [hb] at h4u
      have hfac : (2 * ua) * (2 * ua - 2) = 0 := by linear_combination h4u
      rcases mul_eq_zero.mp hfac with h | h
      · exact hcheck 0 1 (by omega) hb (by right; right; left; exact ⟨rfl, rfl⟩)
      · exact hcheck 1 1 (by omega) hb (by right; right; right; right; left; exact ⟨rfl, rfl⟩)
  have hv_ex : ∃ v : PLift (ℤ × ℤ), v ^ r = (u : PLift (ℤ × ℤ)) := by
    rcases hr6 with hr1 | hr5'
    · refine ⟨(u : PLift (ℤ × ℤ)), ?_⟩
      have hr_eq : r = 6 * (r / 6) + 1 := by omega
      rw [hr_eq, pow_add, pow_mul, hu6, one_pow, one_mul, pow_one]
    · refine ⟨(u : PLift (ℤ × ℤ)) ^ 5, ?_⟩
      have hr_eq : 5 * r = 6 * (5 * (r / 6) + 4) + 1 := by omega
      rw [← pow_mul, hr_eq, pow_add, pow_mul, hu6, one_pow, one_mul, pow_one]
  obtain ⟨v0, hv0⟩ := hv_ex
  set β : PLift (ℤ × ℤ) := w * v0
  have hα_eq : α = β ^ r := by rw [← hu, ← hv0, mul_pow]
  have hnorm_β : norm β = b := by
    have hpow : (norm β) ^ r = b ^ r := by
      rw [← hnorm_pow, ← hα_eq, hα_norm]
    have habs : (norm β).natAbs ^ r = b.natAbs ^ r := by
      have h1 := congrArg Int.natAbs hpow
      simpa only [Int.natAbs_pow] using h1
    have hna : (norm β).natAbs = b.natAbs := (Nat.pow_left_inj (by omega : r ≠ 0)).mp habs
    have h1 := Int.natAbs_of_nonneg (hnorm_nn β)
    have h2 := Int.natAbs_of_nonneg hb_pos.le
    omega
  have hcop_uv : IsCoprime β.down.1 β.down.2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqu : (q : ℤ) ∣ β.down.1 := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_left _ _)
    have hqv : (q : ℤ) ∣ β.down.2 := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_right _ _)
    obtain ⟨u', hu'⟩ := hqu
    obtain ⟨v', hv'⟩ := hqv
    have hβq : β = ((q : ℤ) : PLift (ℤ × ℤ)) * PLift.up (u', v') := by
      rw [hint]
      exact hext (by rw [hmula]; change β.down.1 = (q : ℤ) * u' - 0 * v'; linear_combination hu')
        (by rw [hmulb]; change β.down.2 = (q : ℤ) * v' + 0 * u' - 0 * v'; linear_combination hv')
    have hαq : α = (((q : ℤ) ^ r : ℤ) : PLift (ℤ × ℤ)) * (PLift.up (u', v') : PLift (ℤ × ℤ)) ^ r := by
      rw [hα_eq, hβq, mul_pow, ← Int.cast_pow]
    have hqx : (q : ℤ) ∣ x := by
      have h1 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.1) hαq
      rw [hint, hmula] at h1
      change x = (q : ℤ) ^ r * ((PLift.up (u', v') : PLift (ℤ × ℤ)) ^ r).down.1 -
        0 * ((PLift.up (u', v') : PLift (ℤ × ℤ)) ^ r).down.2 at h1
      exact dvd_trans (dvd_pow_self (q : ℤ) (by omega : r ≠ 0))
        ⟨((PLift.up (u', v') : PLift (ℤ × ℤ)) ^ r).down.1, by linear_combination h1⟩
    have hqt : (q : ℤ) ∣ t := by
      have h1 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.2) hαq
      rw [hint, hmulb] at h1
      change t = (q : ℤ) ^ r * ((PLift.up (u', v') : PLift (ℤ × ℤ)) ^ r).down.2 +
        0 * ((PLift.up (u', v') : PLift (ℤ × ℤ)) ^ r).down.1 -
        0 * ((PLift.up (u', v') : PLift (ℤ × ℤ)) ^ r).down.2 at h1
      exact dvd_trans (dvd_pow_self (q : ℤ) (by omega : r ≠ 0))
        ⟨((PLift.up (u', v') : PLift (ℤ × ℤ)) ^ r).down.2, by linear_combination h1⟩
    have hqa_r : (q : ℤ) ∣ a ^ r := by
      have h1 : a ^ r = 2 * x - t := hx_eq.symm
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_right hqx 2) hqt
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    have hqa : (q : ℤ) ∣ a := hq_int.dvd_of_dvd_pow hqa_r
    have hqb : (q : ℤ) ∣ b := by
      rw [← hnorm_β]
      dsimp only [norm]
      rw [hu', hv']
      exact ⟨(q : ℤ) * (u' ^ 2 - u' * v' + v' ^ 2), by ring⟩
    have hqg : q ∣ Int.gcd a b := Int.dvd_gcd hqa hqb
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hβ3_mod2 : (β ^ 3).down.1 % 2 = 1 ∧ (β ^ 3).down.2 % 2 = 0 := by
    have hcube : β ^ 3 = β * (β * β) := by ring
    have hc1 : (β ^ 3).down.1 =
        β.down.1 ^ 3 - 3 * β.down.1 * β.down.2 ^ 2 + β.down.2 ^ 3 := by
      rw [hcube]; simp only [hmula, hmulb]; ring
    have hc2 : (β ^ 3).down.2 = 3 * β.down.1 ^ 2 * β.down.2 - 3 * β.down.1 * β.down.2 ^ 2 := by
      rw [hcube]; simp only [hmula, hmulb]; ring
    obtain ⟨ku, hku | hku⟩ : ∃ k : ℤ, β.down.1 = 2 * k ∨ β.down.1 = 2 * k + 1 :=
      ⟨β.down.1 / 2, by omega⟩ <;>
    obtain ⟨kv, hkv | hkv⟩ : ∃ k : ℤ, β.down.2 = 2 * k ∨ β.down.2 = 2 * k + 1 :=
      ⟨β.down.2 / 2, by omega⟩
    · exfalso
      have hnb : norm β = 2 * (2 * ku ^ 2 - 2 * ku * kv + 2 * kv ^ 2) := by
        dsimp only [norm]; rw [hku, hkv]; ring
      rw [hnorm_β] at hnb
      omega
    · rw [hc1, hc2, hku, hkv]
      have h1 : (2 * ku) ^ 3 - 3 * (2 * ku) * (2 * kv + 1) ^ 2 + (2 * kv + 1) ^ 3 =
          2 * (4 * ku ^ 3 - 3 * ku * (2 * kv + 1) ^ 2 + 4 * kv ^ 3 + 6 * kv ^ 2 + 3 * kv) + 1 := by ring
      have h2 : 3 * (2 * ku) ^ 2 * (2 * kv + 1) - 3 * (2 * ku) * (2 * kv + 1) ^ 2 =
          2 * (6 * ku ^ 2 * (2 * kv + 1) - 3 * ku * (2 * kv + 1) ^ 2) := by ring
      omega
    · rw [hc1, hc2, hku, hkv]
      have h1 : (2 * ku + 1) ^ 3 - 3 * (2 * ku + 1) * (2 * kv) ^ 2 + (2 * kv) ^ 3 =
          2 * (4 * ku ^ 3 + 6 * ku ^ 2 + 3 * ku - 6 * (2 * ku + 1) * kv ^ 2 + 4 * kv ^ 3) + 1 := by ring
      have h2 : 3 * (2 * ku + 1) ^ 2 * (2 * kv) - 3 * (2 * ku + 1) * (2 * kv) ^ 2 =
          2 * (3 * (2 * ku + 1) ^ 2 * kv - 6 * (2 * ku + 1) * kv ^ 2) := by ring
      omega
    · rw [hc1, hc2, hku, hkv]
      have h1 : (2 * ku + 1) ^ 3 - 3 * (2 * ku + 1) * (2 * kv + 1) ^ 2 + (2 * kv + 1) ^ 3 =
          2 * (4 * ku ^ 3 + 6 * ku ^ 2 - 12 * ku * kv ^ 2 - 12 * ku * kv - 3 * kv +
            4 * kv ^ 3 - 1) + 1 := by ring
      have h2 : 3 * (2 * ku + 1) ^ 2 * (2 * kv + 1) - 3 * (2 * ku + 1) * (2 * kv + 1) ^ 2 =
          2 * (3 * (ku - kv) * (2 * ku + 1) * (2 * kv + 1)) := by ring
      omega
  have hβ3k_mod2 : ∀ k : ℕ, (β ^ (3 * k)).down.1 % 2 = 1 ∧ (β ^ (3 * k)).down.2 % 2 = 0 := by
    intro k
    induction k with
    | zero =>
      rw [mul_zero, pow_zero, h1a, h1b]; omega
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add, hmula, hmulb]
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨h3, h4⟩ := hβ3_mod2
      obtain ⟨a1, ha1⟩ : ∃ z, (β ^ (3 * k)).down.1 = 2 * z + 1 := ⟨(β ^ (3 * k)).down.1 / 2, by omega⟩
      obtain ⟨b1, hb1⟩ : ∃ z, (β ^ (3 * k)).down.2 = 2 * z := ⟨(β ^ (3 * k)).down.2 / 2, by omega⟩
      obtain ⟨a2, ha2⟩ : ∃ z, (β ^ 3).down.1 = 2 * z + 1 := ⟨(β ^ 3).down.1 / 2, by omega⟩
      obtain ⟨b2, hb2⟩ : ∃ z, (β ^ 3).down.2 = 2 * z := ⟨(β ^ 3).down.2 / 2, by omega⟩
      rw [ha1, hb1, ha2, hb2]
      have hd1 : (2 * a1 + 1) * (2 * a2 + 1) - 2 * b1 * (2 * b2) =
          2 * (2 * a1 * a2 + a1 + a2 - 2 * b1 * b2) + 1 := by ring
      have hd2 : (2 * a1 + 1) * (2 * b2) + 2 * b1 * (2 * a2 + 1) - 2 * b1 * (2 * b2) =
          2 * ((2 * a1 + 1) * b2 + b1 * (2 * a2 + 1) - 2 * b1 * b2) := by ring
      omega
  have hv_par : β.down.2 % 2 = a % 2 := by
    have ht_eq : t = (β ^ r).down.2 := by
      have h1 := congrArg (fun z : PLift (ℤ × ℤ) => z.down.2) hα_eq
      exact h1
    have hpar_ta : t % 2 = a % 2 := by rw [← hpar_at, hpar_pow a r (by omega)]
    rw [← hpar_ta, ht_eq]
    rcases hr6 with hr1 | hr5'
    · have hr_eq : r = 3 * (r / 3) + 1 := by omega
      rw [hr_eq, pow_add, pow_one, hmulb (β ^ (3 * (r / 3))) β]
      obtain ⟨h1, h2⟩ := hβ3k_mod2 (r / 3)
      obtain ⟨a1, ha1⟩ : ∃ z, (β ^ (3 * (r / 3))).down.1 = 2 * z + 1 :=
        ⟨(β ^ (3 * (r / 3))).down.1 / 2, by omega⟩
      obtain ⟨b1, hb1⟩ : ∃ z, (β ^ (3 * (r / 3))).down.2 = 2 * z :=
        ⟨(β ^ (3 * (r / 3))).down.2 / 2, by omega⟩
      rw [ha1, hb1]
      have hd : (2 * a1 + 1) * β.down.2 + 2 * b1 * β.down.1 - 2 * b1 * β.down.2 =
          β.down.2 + 2 * (a1 * β.down.2 + b1 * β.down.1 - b1 * β.down.2) := by ring
      omega
    · have hr_eq : r = 3 * (r / 3) + 2 := by omega
      rw [hr_eq, pow_add, sq, hmulb (β ^ (3 * (r / 3))) (β * β), hmula β β, hmulb β β]
      obtain ⟨h1, h2⟩ := hβ3k_mod2 (r / 3)
      obtain ⟨a1, ha1⟩ : ∃ z, (β ^ (3 * (r / 3))).down.1 = 2 * z + 1 :=
        ⟨(β ^ (3 * (r / 3))).down.1 / 2, by omega⟩
      obtain ⟨b1, hb1⟩ : ∃ z, (β ^ (3 * (r / 3))).down.2 = 2 * z :=
        ⟨(β ^ (3 * (r / 3))).down.2 / 2, by omega⟩
      rw [ha1, hb1]
      have hsq_v : (β.down.2 ^ 2) % 2 = β.down.2 % 2 := (hpar_sq β.down.2).symm
      have hd : (2 * a1 + 1) * (β.down.1 * β.down.2 + β.down.2 * β.down.1 - β.down.2 * β.down.2) +
          2 * b1 * (β.down.1 * β.down.1 - β.down.2 * β.down.2) -
          2 * b1 * (β.down.1 * β.down.2 + β.down.2 * β.down.1 - β.down.2 * β.down.2) =
          -(β.down.2 ^ 2) + 2 * (a1 * (2 * β.down.1 * β.down.2 - β.down.2 ^ 2) +
            β.down.1 * β.down.2 + b1 * (β.down.1 ^ 2 - 2 * β.down.1 * β.down.2)) := by ring
      omega
  let φ (z : PLift (ℤ × ℤ)) : Zsqrtd (-3) := ⟨2 * z.down.1 - z.down.2, z.down.2⟩
  have hphi_mul : ∀ p q : PLift (ℤ × ℤ),
      φ p * φ q = ⟨2 * (φ (p * q)).re, 2 * (φ (p * q)).im⟩ := fun p q => by
    dsimp only [φ]
    rw [z3_mul_mk, hmula, hmulb]
    apply Zsqrtd.ext <;> dsimp only <;> ring
  have hphi_pow : ∀ n : ℕ, 1 ≤ n →
      φ β ^ n = ⟨2 ^ (n - 1) * (φ (β ^ n)).re, 2 ^ (n - 1) * (φ (β ^ n)).im⟩ := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; apply Zsqrtd.ext <;> simp
      · have h1 := ih (by omega)
        rw [pow_succ, h1, pow_succ]
        have hmul_phi := hphi_mul (β ^ m) β
        have hsub : m + 1 - 1 = m := by omega
        have hpow2 : (2 : ℤ) ^ m = 2 ^ (m - 1) * 2 := by
          rw [← pow_succ, show m - 1 + 1 = m by omega]
        rw [hsub, hpow2]
        apply Zsqrtd.ext
        · simp only [Zsqrtd.re_mul]
          have hre := congrArg Zsqrtd.re hmul_phi
          simp only [Zsqrtd.re_mul] at hre
          linear_combination (2 : ℤ) ^ (m - 1) * hre
        · simp only [Zsqrtd.im_mul]
          have him := congrArg Zsqrtd.im hmul_phi
          simp only [Zsqrtd.im_mul] at him
          linear_combination (2 : ℤ) ^ (m - 1) * him
  have hz3 : (⟨2 * β.down.1 - β.down.2, β.down.2⟩ : Zsqrtd (-3)) ^ r =
      ⟨2 ^ (r - 1) * a ^ r, 2 ^ (r - 1) * t⟩ := by
    have h1 := hphi_pow r (by omega)
    rw [← hα_eq] at h1
    dsimp only [φ, α] at h1
    rw [hx_eq] at h1
    exact h1
  exact ⟨β.down.1, β.down.2, hcop_uv, hnorm_β, hv_par, hz3⟩

private theorem z3_pow_div_parts {r : ℕ} {a t u v : ℤ} (hr5 : 5 ≤ r) (hodd : Odd r)
    (hz3 : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ r = ⟨2 ^ (r - 1) * a ^ r, 2 ^ (r - 1) * t⟩) :
    (2 * u - v) ∣ a ^ r ∧ v ∣ t := by
  have hr_eq : r = 2 * (r / 2) + 1 := by obtain ⟨k, hk⟩ := hodd; omega
  by_cases hv2 : v % 2 = 0
  · obtain ⟨v', hv'⟩ : ∃ v' : ℤ, v = 2 * v' := ⟨v / 2, by omega⟩
    have hfac : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) = ((2 : ℤ) : Zsqrtd (-3)) * ⟨u - v', v'⟩ := by
      rw [z3_int_mul]
      apply Zsqrtd.ext <;> dsimp only <;> omega
    rw [hfac, mul_pow, ← Int.cast_pow, z3_int_mul] at hz3
    have h2r : (2 : ℤ) ^ r = 2 ^ (r - 1) * 2 := by
      rw [← pow_succ, show r - 1 + 1 = r by omega]
    have h2pos : (0 : ℤ) < 2 ^ (r - 1) := pow_pos (by decide : (0 : ℤ) < 2) (r - 1)
    have hre : a ^ r = 2 * ((⟨u - v', v'⟩ : Zsqrtd (-3)) ^ r).re := by
      have h1 := congrArg Zsqrtd.re hz3
      dsimp only at h1
      rw [h2r] at h1
      have h2 : 2 ^ (r - 1) * (2 * ((⟨u - v', v'⟩ : Zsqrtd (-3)) ^ r).re) =
          2 ^ (r - 1) * a ^ r := by linear_combination h1
      exact (mul_left_cancel₀ h2pos.ne' h2).symm
    have him : t = 2 * ((⟨u - v', v'⟩ : Zsqrtd (-3)) ^ r).im := by
      have h1 := congrArg Zsqrtd.im hz3
      dsimp only at h1
      rw [h2r] at h1
      have h2 : 2 ^ (r - 1) * (2 * ((⟨u - v', v'⟩ : Zsqrtd (-3)) ^ r).im) =
          2 ^ (r - 1) * t := by linear_combination h1
      exact (mul_left_cancel₀ h2pos.ne' h2).symm
    have hdvd := z3_odd_pow_dvd (u - v') v' (r / 2)
    rw [← hr_eq] at hdvd
    obtain ⟨⟨kx, hkx⟩, ⟨ky, hky⟩⟩ := hdvd
    constructor
    · refine ⟨kx, ?_⟩
      rw [hre, hkx, hv']; ring
    · refine ⟨ky, ?_⟩
      rw [him, hky, hv']; ring
  · have hdvd := z3_odd_pow_dvd (2 * u - v) v (r / 2)
    rw [← hr_eq, hz3] at hdvd
    dsimp only at hdvd
    have hcop2 : ∀ z : ℤ, z % 2 = 1 → IsCoprime z ((2 : ℤ) ^ (r - 1)) := fun z hz => by
      have h1 : IsCoprime z (2 : ℤ) := ⟨1, -(z / 2), by omega⟩
      exact h1.pow_right
    have hcx : IsCoprime (2 * u - v) ((2 : ℤ) ^ (r - 1)) := hcop2 (2 * u - v) (by omega)
    have hcv : IsCoprime v ((2 : ℤ) ^ (r - 1)) := hcop2 v (by omega)
    exact ⟨hcx.dvd_of_dvd_mul_left hdvd.1, hcv.dvd_of_dvd_mul_left hdvd.2⟩

private theorem quintic_cofactor_common_prime {u v : ℤ} {q : ℕ}
    (hq : q.Prime) (hcop : IsCoprime u v) (h3s : ¬ (3 : ℤ) ∣ 2 * u - v)
    (hqs : (q : ℤ) ∣ 2 * u - v)
    (hqQ : (q : ℤ) ∣ u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4) :
    q = 5 := by
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have h2v : (2 : ℤ) ∣ v := by
      obtain ⟨k, hk⟩ := hqs
      exact ⟨u - k, by omega⟩
    obtain ⟨v', rfl⟩ := h2v
    have hu_odd : u % 2 = 1 := by
      by_contra h0
      have h2u : (2 : ℤ) ∣ u := ⟨u / 2, by omega⟩
      have h2g : 2 ∣ Int.gcd u (2 * v') := Int.dvd_gcd h2u ⟨v', rfl⟩
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h2g
      omega
    obtain ⟨u', rfl⟩ : ∃ u' : ℤ, u = 2 * u' + 1 := ⟨u / 2, by omega⟩
    obtain ⟨m, hm⟩ := hqQ
    have hoddQ : (2 * u' + 1) ^ 4 - 2 * (2 * u' + 1) ^ 3 * (2 * v') -
        6 * (2 * u' + 1) ^ 2 * (2 * v') ^ 2 + 7 * (2 * u' + 1) * (2 * v') ^ 3 + (2 * v') ^ 4 =
        2 * (8 * u' ^ 4 + 16 * u' ^ 3 + 12 * u' ^ 2 + 4 * u' -
          2 * (2 * u' + 1) ^ 3 * v' - 12 * (2 * u' + 1) ^ 2 * v' ^ 2 +
          28 * (2 * u' + 1) * v' ^ 3 + 8 * v' ^ 4) + 1 := by ring
    omega
  have hq_ne3 : q ≠ 3 := by
    rintro rfl; exact h3s hqs
  have hq_not_v : ¬ (q : ℤ) ∣ v := by
    intro hqv
    have hq2u : (q : ℤ) ∣ 2 * u := by
      have h1 : 2 * u = (2 * u - v) + v := by ring
      rw [h1]; exact dvd_add hqs hqv
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    have hqu : (q : ℤ) ∣ u := by
      rcases hq_int.dvd_mul.mp hq2u with h2 | hu
      · exfalso
        have hq2' : q ∣ 2 := Int.natCast_dvd_natCast.mp h2
        exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
      · exact hu
    have hqg : q ∣ Int.gcd u v := Int.dvd_gcd hqu hqv
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hid : 16 * (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4) =
      (2 * u - v) ^ 4 - 30 * (2 * u - v) ^ 2 * v ^ 2 + 45 * v ^ 4 := by ring
  have hq45 : (q : ℤ) ∣ 45 * v ^ 4 := by
    have h1 : 45 * v ^ 4 =
        16 * (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4) -
        ((2 * u - v) ^ 4 - 30 * (2 * u - v) ^ 2 * v ^ 2) := by linear_combination -hid
    rw [h1]
    refine dvd_sub (dvd_mul_of_dvd_right hqQ 16) (dvd_sub (dvd_pow hqs (by decide : 4 ≠ 0)) ?_)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hqs (by decide : 2 ≠ 0)) 30) (v ^ 2)
  have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  rcases hq_int.dvd_mul.mp hq45 with h45 | hv4
  · have hq45_nat : q ∣ 45 := Int.natCast_dvd_natCast.mp h45
    have hq_mul : q ∣ 9 * 5 := hq45_nat
    rcases hq.dvd_mul.mp hq_mul with h9 | h5
    · exfalso
      have h3 : q ∣ 3 := hq.dvd_of_dvd_pow (n := 2) (by simpa using h9)
      exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
    · exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h5
  · exact absurd (hq_int.dvd_of_dvd_pow hv4) hq_not_v

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1.H1 := by
  intro h1 h2 p a b t hp hp5 ha hb7 ht hta hab htb h3a h3b hb6 hbo hb_primes h2adic heq
  have hb_odd : (b : ℤ) % 2 = 1 := by omega
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    have h3 : ¬ 3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      omega
    omega
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hab.gcd_eq_one
  have heqZ : 4 * (b : ℤ) ^ p = (a : ℤ) ^ (2 * p) + 3 * (t : ℤ) ^ 2 := by
    exact_mod_cast heq
  obtain ⟨u, v, huv_cop, hnorm_uv, hv_par, hz3⟩ :=
    eis_pow_r_coords hp5 hp6 (by omega : (0 : ℤ) < (b : ℤ)) hb_odd hcopZ heqZ
  have h3_add : ¬ (3 : ℤ) ∣ u + v := by
    intro h3
    obtain ⟨k, hk⟩ := h3
    have h3b' : (3 : ℤ) ∣ (b : ℤ) := by
      refine ⟨3 * k ^ 2 - u * v, ?_⟩
      have h1 : (b : ℤ) = (u + v) ^ 2 - 3 * u * v := by linear_combination -hnorm_uv
      rw [h1, hk]; ring
    exact h3b (Int.natCast_dvd_natCast.mp h3b')
  have h3_s : ¬ (3 : ℤ) ∣ 2 * u - v := by
    intro h3
    obtain ⟨k, hk⟩ := h3
    have h3_4b : (3 : ℤ) ∣ 4 * (b : ℤ) := by
      refine ⟨3 * k ^ 2 + v ^ 2, ?_⟩
      have h1 : 4 * (b : ℤ) = (2 * u - v) ^ 2 + 3 * v ^ 2 := by linear_combination -4 * hnorm_uv
      rw [h1, hk]; ring
    have h3b' : 3 ∣ 4 * b := Int.natCast_dvd_natCast.mp h3_4b
    exact h3b ((Nat.prime_three.dvd_mul.mp h3b').resolve_left (by decide))
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨hs_dvd, hv_dvd⟩ := z3_pow_div_parts hp5 hodd_p hz3
  have hs_ne0 : 2 * u - v ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hs_dvd
    have ha0 : (a : ℤ) = 0 := eq_zero_of_pow_eq_zero hs_dvd
    omega
  have hv_ne0 : v ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hv_dvd
    omega
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    have h2adic5 : (Even a ∧ t % 4 = 2 ∧ 32 ∣ a ^ 5) ∨ (Odd a ∧ Odd t) :=
      h2adic.imp (fun h => ⟨h.1, h.2.1, h.2.2.2⟩) id
    have hp5' : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ 5 =
        ((⟨2 * u - v, v⟩ : Zsqrtd (-3)) * ⟨2 * u - v, v⟩) *
        ((⟨2 * u - v, v⟩ : Zsqrtd (-3)) * ⟨2 * u - v, v⟩) *
        ⟨2 * u - v, v⟩ := by ring
    rw [hp5', z3_mul_mk, z3_mul_mk, z3_mul_mk] at hz3
    have ha5 : (a : ℤ) ^ 5 =
        (2 * u - v) * (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4) := by
      have hre := congrArg Zsqrtd.re hz3
      dsimp only at hre
      have h16 : 16 * (a : ℤ) ^ 5 =
          16 * ((2 * u - v) * (u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4)) := by
        linear_combination -hre
      linarith only [h16]
    have ht5 : (t : ℤ) = v * (5 * u ^ 4 - 10 * u ^ 3 * v + 5 * u * v ^ 3 - v ^ 4) := by
      have him := congrArg Zsqrtd.im hz3
      dsimp only at him
      have h16 : 16 * (t : ℤ) =
          16 * (v * (5 * u ^ 4 - 10 * u ^ 3 * v + 5 * u * v ^ 3 - v ^ 4)) := by
        linear_combination -him
      linarith only [h16]
    have hgcd5 : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * u - v →
        (q : ℤ) ∣ u ^ 4 - 2 * u ^ 3 * v - 6 * u ^ 2 * v ^ 2 + 7 * u * v ^ 3 + v ^ 4 → q = 5 :=
      fun _ hq hqs hqQ => quintic_cofactor_common_prime hq huv_cop h3_s hqs hqQ
    exact h1 a b t u v ha hb7 ht hta hab htb h3a h3b hb6 hbo hb_primes h2adic5
      huv_cop hnorm_uv h3_add h3_s hs_ne0 hv_ne0 hv_par hgcd5 ht5 ha5
  · have hp7 : 7 ≤ p := by
      by_contra hlt
      have : p = 6 := by omega
      subst this
      exact absurd hp (by decide)
    exact h2 p a b t u v hp hp7 ha hb7 ht hta hab htb h3a h3b hb6 hbo hb_primes h2adic
      huv_cop hnorm_uv h3_add h3_s hs_ne0 hv_ne0 hv_par hs_dvd hv_dvd hz3

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1
