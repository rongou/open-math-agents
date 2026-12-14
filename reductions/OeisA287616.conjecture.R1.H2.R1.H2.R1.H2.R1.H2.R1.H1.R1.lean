import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Four binary isometries give a smaller primitive representation in parts of the
strict residual cone for A287616. The two denominator-seven moves are recorded
in desk note #1422008. Two more moves of denominators thirteen and seventeen
repair the pentagonal residue. The complement splits into the three possible
classes of `(u % 3, w % 3)`: alignment, `(0, 1)`, or `(2, 0)`.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- The inverse equations force every common output divisor to divide the
denominator. The fixed coordinate and the first output exclude that prime. -/
private theorem primitive_pair {p u v c x y : ℕ} (hp : Nat.Prime p)
    (hprim : u.gcd (v.gcd c) = 1) (a b e f : ℤ)
    (hu : (p : ℤ) * (u : ℤ) = a * (x : ℤ) + b * (y : ℤ))
    (hv : (p : ℤ) * (v : ℤ) = e * (x : ℤ) + f * (y : ℤ))
    (hsafe : c % p ≠ 0 ∨ x % p ≠ 0) : x.gcd (y.gcd c) = 1 := by
  let d := x.gcd (y.gcd c)
  have hd : d ∣ x.gcd (y.gcd c) := Nat.dvd_refl _
  obtain ⟨hdx, hdcY⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨hdy, hdc⟩ := Nat.dvd_gcd_iff.mp hdcY
  have hX := Int.natCast_dvd_natCast.mpr hdx
  have hY := Int.natCast_dvd_natCast.mpr hdy
  have hdu : d ∣ p * u := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_mul, hu]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right hX) (Int.dvd_mul_of_dvd_right hY)
  have hdv : d ∣ p * v := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_mul, hv]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right hX) (Int.dvd_mul_of_dvd_right hY)
  have hdc' := Nat.dvd_trans hdc (Nat.dvd_mul_left c p)
  have hscale := Nat.dvd_gcd hdu (Nat.dvd_gcd hdv hdc')
  have hdp : d ∣ p := by simpa [Nat.gcd_mul_left, hprim] using hscale
  rcases (Nat.dvd_prime hp).mp hdp with h | h
  · exact h
  · have hc0 := Nat.dvd_iff_mod_eq_zero.mp (h ▸ hdc : p ∣ c)
    have hx0 := Nat.dvd_iff_mod_eq_zero.mp (h ▸ hdx : p ∣ x)
    exact False.elim (hsafe.elim (fun hne => hne hc0) (fun hne => hne hx0))

private theorem output_safe {p x a c : ℕ} (hx : p * x = a)
    (h : c % p ≠ 0 ∨ a % (p * p) ≠ 0) : c % p ≠ 0 ∨ x % p ≠ 0 := by
  rcases h with hc | ha
  · exact Or.inl hc
  · right
    intro hx0
    apply ha
    rw [← hx]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.mul_dvd_mul_left p
      (Nat.dvd_iff_mod_eq_zero.mpr hx0))

private theorem uv_seven {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5) (hbound : v < u)
    (h : (u + 4 * v) % 7 = 0) (hsafe : w % 7 ≠ 0 ∨ (u + 4 * v) % 49 ≠ 0) :
    ∃ x y : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd w) = 1 ∧ x % 2 = 1 ∧ y % 6 = 1 := by
  let x := (u + 4 * v) / 7
  let y := (12 * u - v) / 7
  have hx : 7 * x = u + 4 * v := by dsimp [x]; omega
  have hy : 7 * y + v = 12 * u := by
    have hnum : 12 * u - v = 12 * (u + 4 * v) - 49 * v := by omega
    have hmod : (12 * u - v) % 7 = 0 := by rw [hnum, ← hx]; omega
    dsimp [y]
    omega
  have hx' : 7 * (x : ℤ) = (u : ℤ) + 4 * v := by omega
  have hy' : 7 * (y : ℤ) = 12 * (u : ℤ) - v := by omega
  have hnorm : 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 := by
    have hi : 15 * ((u : ℤ) + 4 * v)^2 + 5 * (12 * (u : ℤ) - v)^2 =
        49 * (15 * (u : ℤ)^2 + 5 * (v : ℤ)^2) := by ring
    rw [← hx', ← hy'] at hi
    apply Int.ofNat.inj
    grind
  have hg : x.gcd (y.gcd w) = 1 :=
    primitive_pair (by decide : Nat.Prime 7) hp 1 4 12 (-1) (by omega) (by omega)
      (output_safe hx hsafe)
  exact ⟨x, y, hnorm.trans hn, hg, by omega, by omega⟩

private theorem uw_seven {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hw : w % 10 = 9)
    (hbound : 2 * w < 5 * u)
    (h : (2 * u + 3 * w) % 7 = 0) (hsafe : v % 7 ≠ 0 ∨ (2 * u + 3 * w) % 49 ≠ 0) :
    ∃ x z : ℕ, 15 * x ^ 2 + 5 * v ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (v.gcd z) = 1 ∧ x % 2 = 1 ∧ z % 10 = 1 := by
  let x := (2 * u + 3 * w) / 7
  let z := (15 * u - 2 * w) / 7
  have hx : 7 * x = 2 * u + 3 * w := by dsimp [x]; omega
  have hz : 7 * z + 2 * w = 15 * u := by
    have hnum : 15 * u - 2 * w = 4 * (2 * u + 3 * w) + 7 * u - 14 * w := by omega
    have hmod : (15 * u - 2 * w) % 7 = 0 := by rw [hnum, ← hx]; omega
    dsimp [z]
    omega
  have hx' : 7 * (x : ℤ) = 2 * (u : ℤ) + 3 * w := by omega
  have hz' : 7 * (z : ℤ) = 15 * (u : ℤ) - 2 * w := by omega
  have hnorm : 15 * x ^ 2 + 5 * v ^ 2 + 3 * z ^ 2 = 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 := by
    have hi : 15 * (2 * (u : ℤ) + 3 * w)^2 + 3 * (15 * (u : ℤ) - 2 * w)^2 =
        49 * (15 * (u : ℤ)^2 + 3 * (w : ℤ)^2) := by ring
    rw [← hx', ← hz'] at hi
    apply Int.ofNat.inj
    grind
  have hp' : u.gcd (w.gcd v) = 1 := by rwa [Nat.gcd_comm w v]
  have hg : x.gcd (z.gcd v) = 1 :=
    primitive_pair (by decide : Nat.Prime 7) hp' 2 3 15 (-2) (by omega) (by omega)
      (output_safe hx hsafe)
  exact ⟨x, z, hnorm.trans hn, by rwa [Nat.gcd_comm v z], by omega, by omega⟩

private theorem uv_thirteen {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hu : u % 2 = 1) (hv : v % 6 = 5) (hbound : v < u)
    (h : (11 * u - 4 * v) % 13 = 0)
    (hsafe : w % 13 ≠ 0 ∨ (11 * u - 4 * v) % 169 ≠ 0) :
    ∃ x y : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd w) = 1 ∧ x % 2 = 1 ∧ y % 6 = 1 := by
  let x := (11 * u - 4 * v) / 13
  let y := (12 * u + 11 * v) / 13
  have hx : 13 * x = 11 * u - 4 * v := by dsimp [x]; omega
  have hy : 13 * y = 12 * u + 11 * v := by
    have hnum : 12 * u + 11 * v + 13 * (5 * u - 3 * v) = 7 * (11 * u - 4 * v) := by
      omega
    have hmod : (12 * u + 11 * v) % 13 = 0 := by rw [← hx] at hnum; omega
    dsimp [y]
    omega
  have hx' : 13 * (x : ℤ) = 11 * (u : ℤ) - 4 * v := by omega
  have hy' : 13 * (y : ℤ) = 12 * (u : ℤ) + 11 * v := by omega
  have hnorm : 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 := by
    have hi : 15 * (11 * (u : ℤ) - 4 * v)^2 + 5 * (12 * (u : ℤ) + 11 * v)^2 =
        169 * (15 * (u : ℤ)^2 + 5 * (v : ℤ)^2) := by ring
    rw [← hx', ← hy'] at hi
    apply Int.ofNat.inj
    grind
  have hg : x.gcd (y.gcd w) = 1 :=
    primitive_pair (by decide : Nat.Prime 13) hp 11 4 (-12) 11 (by omega) (by omega)
      (output_safe hx hsafe)
  exact ⟨x, y, hnorm.trans hn, hg, by omega, by omega⟩

private theorem vw_seventeen {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hp : u.gcd (v.gcd w) = 1) (hv : v % 6 = 5) (hw : w % 10 = 9)
    (hbound : 5 * v < w) (h : (7 * v + 12 * w) % 17 = 0)
    (hsafe : u % 17 ≠ 0 ∨ (7 * v + 12 * w) % 289 ≠ 0) :
    ∃ y z : ℕ, 15 * u ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      u.gcd (y.gcd z) = 1 ∧ y % 6 = 1 ∧ z % 2 = 1 := by
  let y := (7 * v + 12 * w) / 17
  let z := (7 * w - 20 * v) / 17
  have hy : 17 * y = 7 * v + 12 * w := by dsimp [y]; omega
  have hz : 17 * z + 20 * v = 7 * w := by
    have hnum : 7 * w - 20 * v = 2 * (7 * v + 12 * w) - 17 * (2 * v + w) := by
      omega
    have hmod : (7 * w - 20 * v) % 17 = 0 := by rw [hnum, ← hy]; omega
    dsimp [z]
    omega
  have hy' : 17 * (y : ℤ) = 7 * (v : ℤ) + 12 * w := by omega
  have hz' : 17 * (z : ℤ) = 7 * (w : ℤ) - 20 * v := by omega
  have hnorm : 15 * u ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 := by
    have hi : 5 * (7 * (v : ℤ) + 12 * w)^2 + 3 * (7 * (w : ℤ) - 20 * v)^2 =
        289 * (5 * (v : ℤ)^2 + 3 * (w : ℤ)^2) := by ring
    rw [← hy', ← hz'] at hi
    apply Int.ofNat.inj
    grind
  have hp' : v.gcd (w.gcd u) = 1 := by rwa [← Nat.gcd_assoc, Nat.gcd_comm (v.gcd w) u]
  have hg : y.gcd (z.gcd u) = 1 :=
    primitive_pair (by decide : Nat.Prime 17) hp' 7 (-12) 20 7 (by omega) (by omega)
      (output_safe hy hsafe)
  rw [← Nat.gcd_assoc, Nat.gcd_comm (y.gcd z) u] at hg
  exact ⟨y, z, hnorm.trans hn, hg, by omega, by omega⟩

private theorem uncovered {a b p : ℕ}
    (h : ¬ (a % p = 0 ∧ (b % p ≠ 0 ∨ a % (p * p) ≠ 0))) (ha : a % p = 0) :
    b % p = 0 ∧ a % (p * p) = 0 :=
  ⟨Classical.byContradiction (fun hb => h ⟨ha, Or.inl hb⟩),
    Classical.byContradiction (fun hb => h ⟨ha, Or.inr hb⟩)⟩

private theorem unaligned_residues {u v w : ℕ} (hv : v % 6 = 5)
    (huw : (u + w) % 3 ≠ 0) (huv : (u + v + 2 * w) % 3 ≠ 0)
    (h : u % 3 ≠ w % 3) :
    (u % 3 = 0 ∧ w % 3 = 1) ∨ (u % 3 = 2 ∧ w % 3 = 0) := by
  have huCases : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hwCases : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases huCases with hu0 | hu1 | hu2 <;>
    rcases hwCases with hw0 | hw1 | hw2 <;> omega

open OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1 (drop_repair)

/-- Aligned residues, for which the parent provides the stronger height and congruence restrictions. -/
def H1 : Prop :=
  ∀ n u v w : ℕ,
  let rank := fun x y z : ℕ =>
    let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
    let b := if odd ∧ y % 6 = 1 then 0 else 1
    let c := if odd ∧ z % 10 = 1 then 0 else 1
    let s := 5 * (b + c) + (if odd ∧ x % 4 ≠ y % 4 then 0 else b) +
      (if (x + z) % 3 = 0 then 0 else c) + (if odd then 0 else 2)
    s * (3 * (120 * n + 23) + 1) + x + y + z
  15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 → u.gcd (v.gcd w) = 1 →
  u % 2 = 1 → w % 10 = 9 → v % 6 = 5 → u % 4 = v % 4 → (u + w) % 3 ≠ 0 →
  v % 8 ≠ w % 8 → v % 16 ≠ (3 * w) % 16 → (v + 3 * w) % 16 ≠ 0 →
  (v + w) % 8 ≠ 0 → (u + v + 2 * w) % 3 ≠ 0 → (3 * u + 2 * w) % 16 ≠ v % 16 →
  (∀ U W t : ℤ, U.natAbs = u → W.natAbs = w → 23 * t = 15 * U + 5 * (v : ℤ) + 3 * W →
    ¬ ((23 : ℤ) ∣ U - 2 * t ∧ (23 : ℤ) ∣ (v : ℤ) - 2 * t ∧ (23 : ℤ) ∣ W - 2 * t) →
    rank u v w ≤ rank (U - 2 * t).natAbs ((v : ℤ) - 2 * t).natAbs (W - 2 * t).natAbs) →
  (v < u ∧ 2 * w < 5 * u ∧ 5 * v < w) →
  ((u + 4 * v) % 7 = 0 → w % 7 = 0 ∧ (u + 4 * v) % 49 = 0) →
  ((2 * u + 3 * w) % 7 = 0 → v % 7 = 0 ∧ (2 * u + 3 * w) % 49 = 0) →
  ((11 * u - 4 * v) % 13 = 0 → w % 13 = 0 ∧ (11 * u - 4 * v) % 169 = 0) →
  ((7 * v + 12 * w) % 17 = 0 → u % 17 = 0 ∧ (7 * v + 12 * w) % 289 = 0) →
  u % 3 = w % 3 → w ≤ u → w % 4 = v % 4 → (7 * u) % 9 ≠ w % 9 →
  (3 * v + 5 * u) % 24 ≠ (2 * w) % 24 →
  ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
    x.gcd (y.gcd z) = 1 ∧ rank x y z < rank u v w

/-- The residual case with the first coordinate divisible by three. -/
def H2 : Prop :=
  ∀ n u v w : ℕ,
  let rank := fun x y z : ℕ =>
    let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
    let b := if odd ∧ y % 6 = 1 then 0 else 1
    let c := if odd ∧ z % 10 = 1 then 0 else 1
    let s := 5 * (b + c) + (if odd ∧ x % 4 ≠ y % 4 then 0 else b) +
      (if (x + z) % 3 = 0 then 0 else c) + (if odd then 0 else 2)
    s * (3 * (120 * n + 23) + 1) + x + y + z
  15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 → u.gcd (v.gcd w) = 1 →
  u % 2 = 1 → w % 10 = 9 → v % 6 = 5 → u % 4 = v % 4 → (u + w) % 3 ≠ 0 →
  v % 8 ≠ w % 8 → v % 16 ≠ (3 * w) % 16 → (v + 3 * w) % 16 ≠ 0 →
  (v + w) % 8 ≠ 0 → (u + v + 2 * w) % 3 ≠ 0 → (3 * u + 2 * w) % 16 ≠ v % 16 →
  (∀ U W t : ℤ, U.natAbs = u → W.natAbs = w → 23 * t = 15 * U + 5 * (v : ℤ) + 3 * W →
    ¬ ((23 : ℤ) ∣ U - 2 * t ∧ (23 : ℤ) ∣ (v : ℤ) - 2 * t ∧ (23 : ℤ) ∣ W - 2 * t) →
    rank u v w ≤ rank (U - 2 * t).natAbs ((v : ℤ) - 2 * t).natAbs (W - 2 * t).natAbs) →
  (v < u ∧ 2 * w < 5 * u ∧ 5 * v < w) →
  ((u + 4 * v) % 7 = 0 → w % 7 = 0 ∧ (u + 4 * v) % 49 = 0) →
  ((2 * u + 3 * w) % 7 = 0 → v % 7 = 0 ∧ (2 * u + 3 * w) % 49 = 0) →
  ((11 * u - 4 * v) % 13 = 0 → w % 13 = 0 ∧ (11 * u - 4 * v) % 169 = 0) →
  ((7 * v + 12 * w) % 17 = 0 → u % 17 = 0 ∧ (7 * v + 12 * w) % 289 = 0) →
  u % 3 = 0 → w % 3 = 1 →
  ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
    x.gcd (y.gcd z) = 1 ∧ rank x y z < rank u v w

/-- The residual case with the third coordinate divisible by three. -/
def H3 : Prop :=
  ∀ n u v w : ℕ,
  let rank := fun x y z : ℕ =>
    let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
    let b := if odd ∧ y % 6 = 1 then 0 else 1
    let c := if odd ∧ z % 10 = 1 then 0 else 1
    let s := 5 * (b + c) + (if odd ∧ x % 4 ≠ y % 4 then 0 else b) +
      (if (x + z) % 3 = 0 then 0 else c) + (if odd then 0 else 2)
    s * (3 * (120 * n + 23) + 1) + x + y + z
  15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 → u.gcd (v.gcd w) = 1 →
  u % 2 = 1 → w % 10 = 9 → v % 6 = 5 → u % 4 = v % 4 → (u + w) % 3 ≠ 0 →
  v % 8 ≠ w % 8 → v % 16 ≠ (3 * w) % 16 → (v + 3 * w) % 16 ≠ 0 →
  (v + w) % 8 ≠ 0 → (u + v + 2 * w) % 3 ≠ 0 → (3 * u + 2 * w) % 16 ≠ v % 16 →
  (∀ U W t : ℤ, U.natAbs = u → W.natAbs = w → 23 * t = 15 * U + 5 * (v : ℤ) + 3 * W →
    ¬ ((23 : ℤ) ∣ U - 2 * t ∧ (23 : ℤ) ∣ (v : ℤ) - 2 * t ∧ (23 : ℤ) ∣ W - 2 * t) →
    rank u v w ≤ rank (U - 2 * t).natAbs ((v : ℤ) - 2 * t).natAbs (W - 2 * t).natAbs) →
  (v < u ∧ 2 * w < 5 * u ∧ 5 * v < w) →
  ((u + 4 * v) % 7 = 0 → w % 7 = 0 ∧ (u + 4 * v) % 49 = 0) →
  ((2 * u + 3 * w) % 7 = 0 → v % 7 = 0 ∧ (2 * u + 3 * w) % 49 = 0) →
  ((11 * u - 4 * v) % 13 = 0 → w % 13 = 0 ∧ (11 * u - 4 * v) % 169 = 0) →
  ((7 * v + 12 * w) % 17 = 0 → u % 17 = 0 ∧ (7 * v + 12 * w) % 289 = 0) →
  u % 3 = 2 → w % 3 = 0 →
  ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
    x.gcd (y.gcd z) = 1 ∧ rank x y z < rank u v w

theorem main : H1 → H2 → H3 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 n u v w
  try dsimp only
  intro hn hp hu hw hv huv huw h8 h16 hplus16 hplus8 _hvu hsum hmix halign hreflect hcone
  have hvOdd : v % 2 = 1 := by omega
  have hwOdd : w % 2 = 1 := by omega
  by_cases huv7 : (u + 4 * v) % 7 = 0 ∧ (w % 7 ≠ 0 ∨ (u + 4 * v) % 49 ≠ 0)
  · obtain ⟨x, y, hq, hg, hx, hy⟩ := uv_seven hn hp hu hv hcone.1 huv7.1 huv7.2
    exact ⟨x, y, w, hq, hg, drop_repair hq hu hv hw huv huw hx (by omega) hwOdd (Or.inl hy)⟩
  by_cases huw7 : (2 * u + 3 * w) % 7 = 0 ∧ (v % 7 ≠ 0 ∨ (2 * u + 3 * w) % 49 ≠ 0)
  · obtain ⟨x, z, hq, hg, hx, hz⟩ := uw_seven hn hp hu hw hcone.2.1 huw7.1 huw7.2
    exact ⟨x, v, z, hq, hg, drop_repair hq hu hv hw huv huw hx hvOdd (by omega) (Or.inr hz)⟩
  by_cases huv13 : (11 * u - 4 * v) % 13 = 0 ∧ (w % 13 ≠ 0 ∨ (11 * u - 4 * v) % 169 ≠ 0)
  · obtain ⟨x, y, hq, hg, hx, hy⟩ := uv_thirteen hn hp hu hv hcone.1 huv13.1 huv13.2
    exact ⟨x, y, w, hq, hg, drop_repair hq hu hv hw huv huw hx (by omega) hwOdd (Or.inl hy)⟩
  by_cases hvw17 : (7 * v + 12 * w) % 17 = 0 ∧ (u % 17 ≠ 0 ∨ (7 * v + 12 * w) % 289 ≠ 0)
  · obtain ⟨y, z, hq, hg, hy, hz⟩ := vw_seventeen hn hp hv hw hcone.2.2 hvw17.1 hvw17.2
    exact ⟨u, y, z, hq, hg, drop_repair hq hu hv hw huv huw hu (by omega) hz (Or.inl hy)⟩
  have h8ne : v % 8 ≠ w % 8 := fun heq => (Nat.not_lt_of_ge (h8 heq)) hcone.2.2
  have r7u := @uncovered (u + 4 * v) w 7 huv7
  have r7w := @uncovered (2 * u + 3 * w) v 7 huw7
  have r13 := @uncovered (11 * u - 4 * v) w 13 huv13
  have r17 := @uncovered (7 * v + 12 * w) u 17 hvw17
  by_cases heq : u % 3 = w % 3
  · obtain ⟨hwle, hw4, hw9, hw24⟩ := halign heq
    exact h1 n u v w hn hp hu hw hv huv huw h8ne h16 hplus16 hplus8 hsum hmix hreflect hcone
      r7u r7w r13 r17 heq hwle hw4 hw9 hw24
  · rcases unaligned_residues hv huw hsum heq with ⟨hu0, hw1⟩ | ⟨hu2, hw0⟩
    · exact h2 n u v w hn hp hu hw hv huv huw h8ne h16 hplus16 hplus8 hsum hmix hreflect hcone
        r7u r7w r13 r17 hu0 hw1
    · exact h3 n u v w hn hp hu hw hv huv huw h8ne h16 hplus16 hplus8 hsum hmix hreflect hcone
        r7u r7w r13 r17 hu2 hw0

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
