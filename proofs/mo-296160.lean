import OMAStatements.S_mo_296160
import Mathlib
open Polynomial Quaternion

noncomputable section
namespace OMA.Aux296

abbrev P := Polynomial (ZMod 2)
abbrev H := ℍ[P, 1, 1, (X : P)]

/-- reduced norm, generic -/
def nrd {R : Type*} [CommRing R] {c₁ c₂ c₃ : R} (q : ℍ[R, c₁, c₂, c₃]) : R := (q * star q).re

def nrd_eq (q : H) : nrd q =
    (q.re^2 + q.re*q.imI + q.imI^2) + X*(q.imJ^2 + q.imJ*q.imK + q.imK^2) := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  grind

/-- congruence modulo m (two-sided ideal m H) -/
def cg (m : P) (p q : H) : Prop := ∃ w : H, p - q = (m : H) * w

/-- the monoid G -/
def InG (g : H) : Prop := X ∣ g.re - 1 ∧ X ∣ g.imI ∧ ∃ r : ℕ, nrd g = (X + 1) ^ r

/-- the three generators of norm X+1 -/
def gen : Fin 3 → H
  | 0 => ⟨1, 0, 1, 0⟩
  | 1 => ⟨1, 0, 0, 1⟩
  | 2 => ⟨1, 0, 1, 1⟩

def wordProd (w : List (Fin 3)) : H := (w.map gen).prod

/-- level-n set -/
def Lv (h : P) (n : ℕ) (y : H) : Prop := ∃ g, InG g ∧ cg (h ^ (n + 1)) g (1 + ((h ^ n : P) : H) * y)


def nrd_mul {R : Type*} [CommRing R] {c₁ c₂ c₃ : R} (p q : ℍ[R, c₁, c₂, c₃]) :
    nrd (p * q) = nrd p * nrd q := by
  have hq : q * star q = ((nrd q : R) : ℍ[R, c₁, c₂, c₃]) := QuaternionAlgebra.mul_star_eq_coe q
  have hp : p * star p = ((nrd p : R) : ℍ[R, c₁, c₂, c₃]) := QuaternionAlgebra.mul_star_eq_coe p
  have : p * q * star (p * q) = ((nrd p * nrd q : R) : ℍ[R, c₁, c₂, c₃]) := by
    rw [star_mul, show p * q * (star q * star p) = p * (q * star q) * star p by
      simp only [mul_assoc], hq, ← QuaternionAlgebra.coe_commutes, mul_assoc, hp,
      ← QuaternionAlgebra.coe_mul, mul_comm]
  unfold nrd; rw [this]; rfl

def mul_star_nrd (q : H) : q * star q = ((nrd q : P) : H) := QuaternionAlgebra.mul_star_eq_coe q

def star_mul_nrd (q : H) : star q * q = ((nrd q : P) : H) := by
  rw [← mul_star_nrd]; exact (star_comm_self' q)

def nrd_star (q : H) : nrd (star q) = nrd q := by
  rw [nrd_eq, nrd_eq]; simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]; grind

def nrd_coe (c : P) : nrd ((c : P) : H) = c ^ 2 := by
  rw [nrd_eq]; simp

def coe_mul_re (m : P) (w : H) : (((m : P) : H) * w).re = m * w.re := by
  rw [QuaternionAlgebra.coe_mul_eq_smul]; rfl
def coe_mul_imI (m : P) (w : H) : (((m : P) : H) * w).imI = m * w.imI := by
  rw [QuaternionAlgebra.coe_mul_eq_smul]; rfl
def coe_mul_imJ (m : P) (w : H) : (((m : P) : H) * w).imJ = m * w.imJ := by
  rw [QuaternionAlgebra.coe_mul_eq_smul]; rfl
def coe_mul_imK (m : P) (w : H) : (((m : P) : H) * w).imK = m * w.imK := by
  rw [QuaternionAlgebra.coe_mul_eq_smul]; rfl

/-! congruences -/
def cg_refl (m : P) (p : H) : cg m p p := ⟨0, by simp⟩
def cg_symm {m : P} {p q : H} (h : cg m p q) : cg m q p := by
  obtain ⟨w, hw⟩ := h; exact ⟨-w, by rw [mul_neg, ← hw]; abel⟩
def cg_trans {m : P} {p q r : H} (h1 : cg m p q) (h2 : cg m q r) : cg m p r := by
  obtain ⟨w, hw⟩ := h1; obtain ⟨v, hv⟩ := h2
  exact ⟨w + v, by rw [mul_add, ← hw, ← hv]; abel⟩
def cg_add {m : P} {p q p' q' : H} (h1 : cg m p q) (h2 : cg m p' q') : cg m (p + p') (q + q') := by
  obtain ⟨w, hw⟩ := h1; obtain ⟨v, hv⟩ := h2
  exact ⟨w + v, by rw [mul_add, ← hw, ← hv]; abel⟩
def cg_mul {m : P} {p q p' q' : H} (h1 : cg m p q) (h2 : cg m p' q') : cg m (p * p') (q * q') := by
  obtain ⟨w, hw⟩ := h1; obtain ⟨v, hv⟩ := h2
  refine ⟨w * p' + q * v, ?_⟩
  have e1 : p = q + (m : H) * w := by rw [← hw]; abel
  have e2 : p' = q' + (m : H) * v := by rw [← hv]; abel
  have hc : q * ((m : H) * v) = (m : H) * (q * v) := by
    rw [← mul_assoc, ← QuaternionAlgebra.coe_commutes, mul_assoc]
  rw [e1, e2, mul_add, add_mul, add_mul, hc]
  simp only [mul_add, mul_assoc]; abel
def cg_mul_left {m : P} {p q : H} (r : H) (h : cg m p q) : cg m (r * p) (r * q) :=
  cg_mul (cg_refl m r) h
def cg_mul_right {m : P} {p q : H} (r : H) (h : cg m p q) : cg m (p * r) (q * r) :=
  cg_mul h (cg_refl m r)
def cg_of_dvd {m m' : P} (hd : m ∣ m') {p q : H} (h : cg m' p q) : cg m p q := by
  obtain ⟨k, rfl⟩ := hd; obtain ⟨w, hw⟩ := h
  exact ⟨(k : H) * w, by rw [hw, QuaternionAlgebra.coe_mul, mul_assoc]⟩
def cg_one (p q : H) : cg 1 p q := ⟨p - q, by simp⟩
def cg_coords {m : P} {p q : H} (h : cg m p q) :
    m ∣ p.re - q.re ∧ m ∣ p.imI - q.imI ∧ m ∣ p.imJ - q.imJ ∧ m ∣ p.imK - q.imK := by
  obtain ⟨w, hw⟩ := h
  refine ⟨⟨w.re, ?_⟩, ⟨w.imI, ?_⟩, ⟨w.imJ, ?_⟩, ⟨w.imK, ?_⟩⟩
  · rw [← coe_mul_re, ← hw]; rfl
  · rw [← coe_mul_imI, ← hw]; rfl
  · rw [← coe_mul_imJ, ← hw]; rfl
  · rw [← coe_mul_imK, ← hw]; rfl
def cg_of_coords {m : P} {p q : H} (h1 : m ∣ p.re - q.re) (h2 : m ∣ p.imI - q.imI)
    (h3 : m ∣ p.imJ - q.imJ) (h4 : m ∣ p.imK - q.imK) : cg m p q := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; obtain ⟨c, hc⟩ := h3; obtain ⟨d, hd⟩ := h4
  refine ⟨⟨a, b, c, d⟩, QuaternionAlgebra.ext ?_ ?_ ?_ ?_⟩
  · show p.re - q.re = _; rw [coe_mul_re]; exact ha
  · show p.imI - q.imI = _; rw [coe_mul_imI]; exact hb
  · show p.imJ - q.imJ = _; rw [coe_mul_imJ]; exact hc
  · show p.imK - q.imK = _; rw [coe_mul_imK]; exact hd
def cg_coe {m c c' : P} (h : m ∣ c - c') : cg m ((c : P) : H) ((c' : P) : H) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨(k : H), by rw [← QuaternionAlgebra.coe_sub, hk, QuaternionAlgebra.coe_mul]⟩

def nrd_cg {m : P} {p q : H} (h : cg m p q) : m ∣ nrd p - nrd q := by
  obtain ⟨w, hw⟩ := h
  have e : p = q + (m : H) * w := by rw [← hw]; abel
  rw [e, nrd_eq, nrd_eq]
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
    QuaternionAlgebra.imK_add, coe_mul_re, coe_mul_imI, coe_mul_imJ, coe_mul_imK]
  exact ⟨q.re * w.imI + q.imI * w.re + X * (q.imJ * w.imK + q.imK * w.imJ) +
    m * (w.re ^ 2 + w.re * w.imI + w.imI ^ 2 + X * (w.imJ ^ 2 + w.imJ * w.imK + w.imK ^ 2)),
    by grind⟩

/-! the monoid G -/
def InG_one : InG 1 := ⟨by simp, by simp, 0, by rw [nrd_eq]; simp⟩

def InG_mul {p q : H} (hp : InG p) (hq : InG q) : InG (p * q) := by
  obtain ⟨p1, p2, r, hr⟩ := hp; obtain ⟨q1, q2, s, hs⟩ := hq
  rw [Polynomial.X_dvd_iff] at p1 p2 q1 q2
  refine ⟨?_, ?_, r + s, by rw [nrd_mul, hr, hs, pow_add]⟩
  · rw [Polynomial.X_dvd_iff]
    simp only [coeff_sub, coeff_one_zero] at p1 q1
    simp only [QuaternionAlgebra.re_mul, coeff_sub, coeff_add, mul_coeff_zero, coeff_one_zero,
      coeff_X_zero, one_mul, zero_mul, p2, q2, mul_zero, add_zero, sub_zero]
    have : p.re.coeff 0 = 1 := by grind
    have : q.re.coeff 0 = 1 := by grind
    simp [*]
  · rw [Polynomial.X_dvd_iff]
    simp only [QuaternionAlgebra.imI_mul, coeff_sub, coeff_add, mul_coeff_zero, coeff_one_zero,
      coeff_X_zero, one_mul, zero_mul, p2, q2, mul_zero, add_zero, sub_zero, zero_add]

def InG_star {p : H} (hp : InG p) : InG (star p) := by
  obtain ⟨p1, p2, r, hr⟩ := hp
  refine ⟨?_, ?_, r, by rw [nrd_star, hr]⟩
  · simp only [QuaternionAlgebra.re_star, one_mul]
    have := dvd_add p1 p2; rwa [show p.re - 1 + p.imI = p.re + p.imI - 1 by ring] at this
  · simpa using p2

def InG_coe (n : ℕ) : InG (((X + 1 : P) ^ n : P) : H) := by
  refine ⟨?_, by rw [QuaternionAlgebra.imI_coe]; exact dvd_zero _, 2 * n, by rw [nrd_coe, ← pow_mul, mul_comm]⟩
  simp only [QuaternionAlgebra.re_coe]
  rw [Polynomial.X_dvd_iff]; simp [coeff_zero_eq_eval_zero]

def InG_pow {p : H} (hp : InG p) (n : ℕ) : InG (p ^ n) := by
  induction n with
  | zero => simpa using InG_one
  | succ n ih => rw [pow_succ]; exact InG_mul ih hp

def InG_wordProd (w : List (Fin 3)) : InG (wordProd w) := by
  unfold wordProd
  induction w with
  | nil => simpa using InG_one
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons]
    refine InG_mul ?_ ih
    refine ⟨?_, ?_, 1, ?_⟩ <;> fin_cases a <;> simp [gen, nrd_eq] <;> grind

/-! powers of X+1 -/
def pow_frob (a b : P) (t : ℕ) : (a + b) ^ (2 ^ t) = a ^ (2 ^ t) + b ^ (2 ^ t) :=
  add_pow_char_pow a b 2 t

def exists_pow_cong (h : P) (e : ℕ) (he : 0 < e) (hh : h ∣ (X + 1) ^ e - 1) (N : ℕ) :
    ∃ E, 0 < E ∧ h ^ N ∣ (X + 1 : P) ^ E - 1 := by
  obtain ⟨s, hs⟩ := hh
  refine ⟨e * 2 ^ N, by positivity, ?_⟩
  have : (X + 1 : P) ^ e = 1 + h * s := by rw [← hs]; ring
  rw [pow_mul, this, pow_frob, one_pow, mul_pow, add_sub_cancel_left]
  exact Dvd.dvd.mul_right (pow_dvd_pow h (Nat.lt_two_pow_self).le) _

def inv_mod (h : P) (e : ℕ) (he : 0 < e) (hh : h ∣ (X + 1) ^ e - 1) {g : H} (hg : InG g)
    (N : ℕ) : ∃ g', InG g' ∧ cg (h ^ N) (g * g') 1 ∧ cg (h ^ N) (g' * g) 1 := by
  obtain ⟨E, hE, hd⟩ := exists_pow_cong h e he hh N
  obtain ⟨-, -, k, hk⟩ := id hg
  have hd2 : h ^ N ∣ (X + 1 : P) ^ (E * (k + 1)) - 1 := by
    rw [pow_mul]; simpa using dvd_trans hd (sub_dvd_pow_sub_pow ((X + 1 : P) ^ E) 1 (k + 1))
  have hle : k ≤ E * (k + 1) := by nlinarith
  refine ⟨star g * (((X + 1 : P) ^ (E * (k + 1) - k) : P) : H), InG_mul (InG_star hg) (InG_coe _), ?_, ?_⟩
  · rw [← mul_assoc, mul_star_nrd, hk, ← QuaternionAlgebra.coe_mul, ← pow_add,
      Nat.add_sub_cancel' hle]
    exact cg_coe (by simpa using hd2)
  · rw [mul_assoc, QuaternionAlgebra.coe_commutes, ← mul_assoc, star_mul_nrd, hk,
      ← QuaternionAlgebra.coe_mul, ← pow_add, Nat.add_sub_cancel' hle]
    exact cg_coe (by simpa using hd2)


def coe_comm (c : P) (x : H) : ((c : P) : H) * x = x * ((c : P) : H) :=
  QuaternionAlgebra.coe_commutes c x

def cg_zero_of {m : P} (k : P) (x : H) : cg m (((m * k : P) : H) * x) 0 :=
  ⟨(k : H) * x, by rw [sub_zero, QuaternionAlgebra.coe_mul, mul_assoc]⟩

def cg_add_zero {m : P} {p q : H} (h : cg m q 0) : cg m (p + q) p := by
  simpa using cg_add (cg_refl m p) h

def Lv_congr {h : P} {n : ℕ} {y y' : H} (hl : Lv h n y) (hc : cg h y y') : Lv h n y' := by
  obtain ⟨g, hg, hgc⟩ := hl
  refine ⟨g, hg, cg_trans hgc (cg_add (cg_refl _ _) ?_)⟩
  obtain ⟨w, hw⟩ := hc
  exact ⟨w, by rw [← mul_sub, hw, ← mul_assoc, ← QuaternionAlgebra.coe_mul, pow_succ]⟩

def Lv_add {h : P} {m : ℕ} {y1 y2 : H} (l1 : Lv h (m + 1) y1) (l2 : Lv h (m + 1) y2) :
    Lv h (m + 1) (y1 + y2) := by
  obtain ⟨g1, hg1, c1⟩ := l1; obtain ⟨g2, hg2, c2⟩ := l2
  refine ⟨g1 * g2, InG_mul hg1 hg2, cg_trans (cg_mul c1 c2) ?_⟩
  have e : (1 + ((h ^ (m + 1) : P) : H) * y1) * (1 + ((h ^ (m + 1) : P) : H) * y2) =
      (1 + ((h ^ (m + 1) : P) : H) * (y1 + y2)) +
        ((h ^ (m + 1 + 1) * h ^ m : P) : H) * (y1 * y2) := by
    rw [show h ^ (m + 1 + 1) * h ^ m = h ^ (m + 1) * h ^ (m + 1) by ring, QuaternionAlgebra.coe_mul]
    simp only [mul_add, add_mul, one_mul, mul_one, mul_assoc]
    rw [← mul_assoc y1, ← coe_comm, mul_assoc]; abel
  rw [e]; exact cg_add_zero (cg_zero_of _ _)

def Lv_zero (h : P) (n : ℕ) : Lv h n 0 := ⟨1, InG_one, by simpa using cg_refl _ (1 : H)⟩

/-- exact form of a level element -/
def Lv_exact {h : P} {n : ℕ} {y : H} (hl : Lv h n y) :
    ∃ g u, InG g ∧ g = 1 + ((h ^ n : P) : H) * u ∧ cg h u y := by
  obtain ⟨g, hg, w, hw⟩ := hl
  refine ⟨g, y + (h : H) * w, hg, ?_, ⟨w, by abel⟩⟩
  rw [mul_add, ← mul_assoc, ← QuaternionAlgebra.coe_mul, ← pow_succ, ← add_assoc, ← hw]; abel

def one_of_inv {m : P} {g g' : H} (hg : cg m g 1) (hi : cg m (g' * g) 1) : cg m g' 1 := by
  have := cg_mul_left g' hg; rw [mul_one] at this
  exact cg_trans (cg_symm this) hi

def sc_mul (c d : P) (x y : H) :
    ((c : P) : H) * x * (((d : P) : H) * y) = ((c * d : P) : H) * (x * y) := by
  rw [mul_assoc, ← mul_assoc x, ← coe_comm d x, mul_assoc, ← mul_assoc ((c : P) : H),
    ← QuaternionAlgebra.coe_mul]

def cg_sub {m : P} {p q p' q' : H} (h1 : cg m p q) (h2 : cg m p' q') : cg m (p - p') (q - q') := by
  obtain ⟨w, hw⟩ := h1; obtain ⟨v, hv⟩ := h2
  exact ⟨w - v, by rw [mul_sub, ← hw, ← hv]; abel⟩

def cg_scale {m : P} (c : P) {p q : H} (hc : cg m p q) :
    cg (c * m) (((c : P) : H) * p) (((c : P) : H) * q) := by
  obtain ⟨w, hw⟩ := hc
  exact ⟨w, by rw [← mul_sub, hw, ← mul_assoc, ← QuaternionAlgebra.coe_mul]⟩

def Lv_bracket {h : P} (e : ℕ) (he : 0 < e) (hh : h ∣ (X + 1) ^ e - 1) {a b : ℕ} {y1 y2 : H}
    (l1 : Lv h (a + 1) y1) (l2 : Lv h (b + 1) y2) :
    Lv h (a + 1 + (b + 1)) (y1 * y2 - y2 * y1) := by
  obtain ⟨g1, u1, hg1, rfl, cu1⟩ := Lv_exact l1
  obtain ⟨g2, u2, hg2, rfl, cu2⟩ := Lv_exact l2
  obtain ⟨i1, hi1, r1, l1'⟩ := inv_mod h e he hh hg1 (a + 1 + (b + 1) + 1)
  obtain ⟨i2, hi2, r2, l2'⟩ := inv_mod h e he hh hg2 (a + 1 + (b + 1) + 1)
  have hcomm : (1 + ((h ^ (a + 1) : P) : H) * u1) * (1 + ((h ^ (b + 1) : P) : H) * u2) =
      (1 + ((h ^ (b + 1) : P) : H) * u2) * (1 + ((h ^ (a + 1) : P) : H) * u1) +
        ((h ^ (a + 1 + (b + 1)) : P) : H) * (u1 * u2 - u2 * u1) := by
    simp only [mul_add, add_mul, one_mul, mul_one, mul_sub, sc_mul]
    rw [mul_comm (h ^ (b + 1)), ← pow_add]; abel
  refine ⟨(1 + ((h ^ (a + 1) : P) : H) * u1) * (1 + ((h ^ (b + 1) : P) : H) * u2) * i1 * i2,
    InG_mul (InG_mul (InG_mul hg1 hg2) hi1) hi2, ?_⟩
  rw [hcomm, add_mul, add_mul]
  refine cg_add ?_ ?_
  · rw [mul_assoc _ (1 + ((h ^ (a + 1) : P) : H) * u1) i1]
    have := cg_mul_right i2 (cg_mul_left (1 + ((h ^ (b + 1) : P) : H) * u2) r1)
    rw [mul_one] at this
    exact cg_trans this r2
  · have g1h : cg h (1 + ((h ^ (a + 1) : P) : H) * u1) 1 := cg_add_zero (by
      simpa [pow_succ', QuaternionAlgebra.coe_mul, mul_assoc] using cg_zero_of (m := h) (h ^ a) u1)
    have g2h : cg h (1 + ((h ^ (b + 1) : P) : H) * u2) 1 := cg_add_zero (by
      simpa [pow_succ', QuaternionAlgebra.coe_mul, mul_assoc] using cg_zero_of (m := h) (h ^ b) u2)
    have hN : h ∣ h ^ (a + 1 + (b + 1) + 1) := dvd_pow_self h (by omega)
    have i1h : cg h i1 1 := one_of_inv g1h (cg_of_dvd hN l1')
    have i2h : cg h i2 1 := one_of_inv g2h (cg_of_dvd hN l2')
    have key : cg h ((u1 * u2 - u2 * u1) * i1 * i2) (y1 * y2 - y2 * y1) := by
      have := cg_mul (cg_mul (cg_sub (cg_mul cu1 cu2) (cg_mul cu2 cu1)) i1h) i2h
      simpa using this
    have := cg_scale (h ^ (a + 1 + (b + 1))) key
    rw [← pow_succ] at this
    simpa [mul_assoc] using this


def LvAll {h : P} (hirr : Irreducible h) (e : ℕ) (he : 0 < e) (hh : h ∣ (X + 1) ^ e - 1)
    (xi : P) (hxi : h ∣ X * xi - 1) (s : P) (hs : ¬ h ∣ s) (Hs : Lv h 1 ⟨0, s, 0, 0⟩)
    (H1 : ∀ y : H, h ∣ y.imI → Lv h 1 y) : ∀ (m : ℕ) (y : H), h ∣ y.imI → Lv h (m + 1) y := by
  obtain ⟨us, hus⟩ : ∃ us, h ∣ s * us - 1 := by
    obtain ⟨α, β, hab⟩ := (hirr.coprime_iff_not_dvd).2 hs
    exact ⟨β, ⟨-α, by rw [← hab]; ring⟩⟩
  intro m
  induction m with
  | zero => exact H1
  | succ m ih =>
    intro y hy
    have b1 := Lv_bracket e he hh (a := 0) (b := m) Hs (ih ⟨0, 0, us * y.imJ, us * y.imK⟩ (by simp))
    have b2 := Lv_bracket e he hh (a := 0) (b := m) (H1 ⟨0, 0, 1, 0⟩ (by simp))
      (ih ⟨0, 0, 0, xi * y.re⟩ (by simp))
    have hsum := Lv_add (m := m + 1) (by rw [show m + 1 + 1 = 0 + 1 + (m + 1) by omega]; exact b1)
      (by rw [show m + 1 + 1 = 0 + 1 + (m + 1) by omega]; exact b2)
    refine Lv_congr hsum ?_
    obtain ⟨k1, hk1⟩ := hxi
    obtain ⟨k2, hk2⟩ := hus
    obtain ⟨k3, hk3⟩ := hy
    apply cg_of_coords
    · exact ⟨y.re * k1, by simp [QuaternionAlgebra.mk_mul_mk]; grind⟩
    · exact ⟨k3, by simp [QuaternionAlgebra.mk_mul_mk]; grind⟩
    · exact ⟨y.imJ * k2, by simp [QuaternionAlgebra.mk_mul_mk]; grind⟩
    · exact ⟨y.imK * k2, by simp [QuaternionAlgebra.mk_mul_mk]; grind⟩

/-- finishing a level: trace-zero elements -/
def finish_level {h : P} (hirr : Irreducible h) (LV : ∀ (m : ℕ) (y : H), h ∣ y.imI → Lv h (m + 1) y)
    (m : ℕ) {x : H} (hx : cg (h ^ (m + 1)) x 1) (hn : h ^ (m + 2) ∣ nrd x - 1) :
    ∃ f, InG f ∧ cg (h ^ (m + 2)) f x := by
  obtain ⟨y, hy⟩ := hx
  have ex : x = 1 + ((h ^ (m + 1) : P) : H) * y := by rw [← hy]; abel
  have hy2 : h ∣ y.imI := by
    have e2 : nrd x - 1 = h ^ (m + 1) * y.imI + h ^ (m + 2) * (h ^ m *
        (y.re ^ 2 + y.re * y.imI + y.imI ^ 2 + X * (y.imJ ^ 2 + y.imJ * y.imK + y.imK ^ 2))) := by
      rw [ex, nrd_eq]
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add, coe_mul_re, coe_mul_imI, coe_mul_imJ, coe_mul_imK,
        QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
        QuaternionAlgebra.imK_one]
      grind
    have h3 : h ^ (m + 2) ∣ h ^ (m + 1) * y.imI := by
      rw [e2] at hn
      exact (dvd_add_left (dvd_mul_right _ _)).1 hn
    rw [pow_succ _ (m + 1)] at h3
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hirr.ne_zero)).1 h3
  obtain ⟨f, hf, hfc⟩ := LV m y hy2
  exact ⟨f, hf, ex ▸ hfc⟩


def nrd_one : nrd (1 : H) = 1 := by rw [nrd_eq]; simp

def claim {h : P} (hirr : Irreducible h) (e : ℕ) (he : 0 < e) (hh : h ∣ (X + 1) ^ e - 1)
    (H0 : ∀ (v : H) (r : ℕ), h ∣ nrd v - (X + 1) ^ r → ∃ g, InG g ∧ cg h g v)
    (LV : ∀ (m : ℕ) (y : H), h ∣ y.imI → Lv h (m + 1) y)
    (HNT : ∀ (m K : ℕ), h ^ (m + 1) ∣ (X + 1) ^ K - 1 → h ^ (m + 2) ∣ (X + 1) ^ K - 1 ∨
      ∃ W, InG W ∧ cg (h ^ (m + 1)) W 1 ∧ h ^ (m + 2) ∣ nrd W - (X + 1) ^ K) :
    ∀ (n : ℕ) (v : H) (r : ℕ), h ^ n ∣ nrd v - (X + 1) ^ r → ∃ g, InG g ∧ cg (h ^ n) g v := by
  intro n
  induction n with
  | zero => intro v r _; exact ⟨1, InG_one, by simpa using cg_one 1 v⟩
  | succ n ih =>
    intro v r hv
    cases n with
    | zero => simpa using H0 v r (by simpa using hv)
    | succ m =>
      obtain ⟨g, hg, hgv⟩ := ih v r (dvd_trans (pow_dvd_pow h (by omega)) hv)
      obtain ⟨g', hg', r1, l1⟩ := inv_mod h e he hh hg (m + 2)
      obtain ⟨-, -, k', hk'⟩ := id hg'
      have hx1 : cg (h ^ (m + 1)) (g' * v) 1 :=
        cg_trans (cg_mul_left g' (cg_symm hgv)) (cg_of_dvd (pow_dvd_pow h (by omega)) l1)
      have hxn : h ^ (m + 2) ∣ nrd (g' * v) - (X + 1) ^ (k' + r) := by
        rw [nrd_mul, hk', pow_add (X + 1 : P) k' r, ← mul_sub]; exact Dvd.dvd.mul_left hv _
      have hK : h ^ (m + 1) ∣ (X + 1) ^ (k' + r) - 1 := by
        have a1 := nrd_cg hx1; rw [nrd_one] at a1
        have a2 := dvd_trans (pow_dvd_pow h (by omega : m + 1 ≤ m + 2)) hxn
        have := dvd_sub a1 a2; rwa [sub_sub_sub_cancel_left] at this
      -- final combination helper
      have fin : ∀ f, cg (h ^ (m + 2)) f (g' * v) → cg (h ^ (m + 1 + 1)) (g * f) v := by
        intro f hf
        have := cg_mul_left g hf; rw [← mul_assoc] at this
        have t2 := cg_mul_right v r1; rw [one_mul] at t2
        exact cg_trans this t2
      rcases HNT m (k' + r) hK with hA | ⟨W, hW, hW1, hWn⟩
      · obtain ⟨f, hf, hfc⟩ := finish_level hirr LV m hx1 (by
          have := dvd_add hxn hA; rwa [sub_add_sub_cancel] at this)
        exact ⟨g * f, InG_mul hg hf, fin f hfc⟩
      · obtain ⟨W', hW', rW, lW⟩ := inv_mod h e he hh hW (m + 2)
        have W'1 : cg (h ^ (m + 1)) W' 1 := by
          have := cg_mul_left W' hW1; rw [mul_one] at this
          exact cg_trans (cg_symm this) (cg_of_dvd (pow_dvd_pow h (by omega)) lW)
        have hx'1 : cg (h ^ (m + 1)) (g' * v * W') 1 := by
          have := cg_mul hx1 W'1; rwa [one_mul] at this
        have hn' : h ^ (m + 2) ∣ nrd (g' * v * W') - 1 := by
          have a1 := nrd_cg rW; rw [nrd_one, nrd_mul] at a1
          rw [nrd_mul]
          have a2 : h ^ (m + 2) ∣ nrd (g' * v) - nrd W := by
            have := dvd_sub hxn hWn; rwa [sub_sub_sub_cancel_right] at this
          have := dvd_add (Dvd.dvd.mul_right a2 (nrd W')) a1
          rwa [show (nrd (g' * v) - nrd W) * nrd W' + (nrd W * nrd W' - 1) =
            nrd (g' * v) * nrd W' - 1 by ring] at this
        obtain ⟨f, hf, hfc⟩ := finish_level hirr LV m hx'1 hn'
        refine ⟨g * (f * W), InG_mul hg (InG_mul hf hW), fin _ ?_⟩
        have := cg_mul_right W hfc
        rw [mul_assoc (g' * v)] at this
        have t2 := cg_mul_left (g' * v) lW; rw [mul_one] at t2
        exact cg_trans this t2


def two_P : (2 : P) = 0 := CharTwo.two_eq_zero

def one_add_pow_odd (Y : P) (c : ℕ) (hc : Odd c) : ∃ S, (1 + Y) ^ c = 1 + Y + Y ^ 2 * S := by
  have gen : ∀ c : ℕ, ∃ S, (1 + Y) ^ c = 1 + (c : P) * Y + Y ^ 2 * S := by
    intro c
    induction c with
    | zero => exact ⟨0, by simp⟩
    | succ c ih =>
      obtain ⟨S, hS⟩ := ih
      exact ⟨S + (c : P) + Y * S, by rw [pow_succ, hS]; push_cast; ring⟩
  obtain ⟨S, hS⟩ := gen c
  obtain ⟨j, rfl⟩ := hc
  refine ⟨S, ?_⟩
  rw [hS]; push_cast
  rw [show (2 * (j : P) + 1) = 2 * j + 1 from rfl, two_P]; ring

def frob_pow (Y : P) (a : ℕ) : (1 + Y) ^ (2 ^ a) = 1 + Y ^ (2 ^ a) := by
  rw [pow_frob, one_pow]

def cg_pow_two_pow {m : P} {W : H} (hW : cg m W 1) (a : ℕ) : cg (m ^ (2 ^ a)) (W ^ (2 ^ a)) 1 := by
  induction a with
  | zero => simpa using hW
  | succ a ih =>
    obtain ⟨Y, hY⟩ := ih
    have eW : W ^ (2 ^ a) = 1 + ((m ^ (2 ^ a) : P) : H) * Y := by rw [← hY]; abel
    refine ⟨Y * Y, ?_⟩
    rw [pow_succ, pow_mul, eW, sq]
    have h2 : (2 : H) = 0 := by
      rw [show (2 : H) = ((2 : P) : H) by rfl, two_P]; rfl
    have : (1 + ((m ^ (2 ^ a) : P) : H) * Y) * (1 + ((m ^ (2 ^ a) : P) : H) * Y) =
        1 + 2 * (((m ^ (2 ^ a) : P) : H) * Y) + ((m ^ (2 ^ a) * m ^ (2 ^ a) : P) : H) * (Y * Y) := by
      rw [← sc_mul]; noncomm_ring
    rw [this, h2, zero_mul, add_zero, add_sub_cancel_left, ← pow_add, ← two_mul, pow_mul,
      ← pow_mul, mul_comm]

def sq_dvd_deriv {h f : P} (hd : h ^ 2 ∣ f) : h ∣ derivative f := by
  obtain ⟨q, rfl⟩ := hd
  rw [derivative_mul, derivative_pow]
  exact dvd_add (by simp [Dvd.dvd.mul_left, dvd_mul_right, mul_assoc, Dvd.intro]) (by
    rw [sq, mul_assoc]; exact dvd_mul_right _ _)

def NT_of_data {h : P} (hirr : Irreducible h) (hdeg : h.natDegree = 4) (e : ℕ) (he : 0 < e)
    (hh : h ∣ (X + 1) ^ e - 1) (heo : Odd e) (hord : ∀ j, 0 < j → j < e → ¬ h ∣ (X + 1) ^ j - 1)
    (W0 : H) (hW0 : InG W0) (hW01 : cg h W0 1) (c : ℕ) (hc : Odd c)
    (hnW : nrd W0 = (X + 1) ^ (e * c)) :
    ∀ (m K : ℕ), h ^ (m + 1) ∣ (X + 1) ^ K - 1 → h ^ (m + 2) ∣ (X + 1) ^ K - 1 ∨
      ∃ W, InG W ∧ cg (h ^ (m + 1)) W 1 ∧ h ^ (m + 2) ∣ nrd W - (X + 1) ^ K := by
  intro m K hK
  have hprime : Prime h := hirr.prime
  have h1 : h ∣ (X + 1 : P) ^ K - 1 := dvd_trans (dvd_pow_self h (by omega)) hK
  have hpow : ∀ q, h ∣ ((X + 1 : P) ^ e) ^ q - 1 := fun q => by
    simpa using dvd_trans hh (sub_dvd_pow_sub_pow ((X + 1 : P) ^ e) 1 q)
  obtain ⟨q, rfl⟩ : e ∣ K := by
    have hm : h ∣ (X + 1 : P) ^ (K % e) - 1 := by
      have eq : (X + 1 : P) ^ K - 1 = (X + 1) ^ (K % e) * (((X + 1) ^ e) ^ (K / e) - 1) +
          ((X + 1) ^ (K % e) - 1) := by
        rw [← pow_mul]; conv_lhs => rw [← Nat.mod_add_div K e]
        rw [pow_add]; ring
      rw [eq] at h1
      exact (dvd_add_right (Dvd.dvd.mul_left (hpow _) _)).1 h1
    by_contra hne
    exact hord (K % e) (Nat.pos_of_ne_zero (fun h0 => hne (Nat.dvd_of_mod_eq_zero h0)))
      (Nat.mod_lt _ he) hm
  obtain ⟨t, ht⟩ := hh
  have hue : (X + 1 : P) ^ e = 1 + h * t := by rw [← ht]; ring
  have hnt : ¬ h ∣ t := by
    rintro ⟨t', rfl⟩
    have hd : h ∣ derivative ((X + 1 : P) ^ e - 1) := sq_dvd_deriv ⟨t', by rw [ht]; ring⟩
    obtain ⟨j, rfl⟩ := heo
    rw [derivative_sub, derivative_one, sub_zero, derivative_pow, derivative_add, derivative_X,
      derivative_one, add_zero, mul_one] at hd
    push_cast at hd
    have h2z : (2 : ZMod 2) = 0 := rfl
    simp only [h2z, zero_mul, zero_add, map_one, one_mul] at hd
    have := hprime.dvd_of_dvd_pow hd
    have hdeg2 := Polynomial.natDegree_le_of_dvd this (X_add_C_ne_zero 1)
    rw [hdeg] at hdeg2
    have : (X + 1 : P).natDegree = 1 := by
      simpa using natDegree_X_add_C (1 : ZMod 2)
    omega
  rcases Nat.eq_zero_or_pos q with hq | hq
  · left; subst hq; simp
  obtain ⟨a, c1, hc1, hq'⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have hD : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  obtain ⟨S, hS⟩ := one_add_pow_odd (h ^ (2 ^ a) * t ^ (2 ^ a)) c1 hc1
  have huK : (X + 1 : P) ^ (e * q) = 1 + h ^ (2 ^ a) * t ^ (2 ^ a) +
      (h ^ (2 ^ a) * t ^ (2 ^ a)) ^ 2 * S := by
    rw [pow_mul, hue, hq', pow_mul, frob_pow, mul_pow, hS]
  have hsq : ∀ (Z : P), h ^ (2 ^ a + 1) ∣ (h ^ (2 ^ a) * t ^ (2 ^ a)) ^ 2 * Z := by
    intro Z
    have e1 : (h ^ (2 ^ a) * t ^ (2 ^ a)) ^ 2 * Z = h ^ (2 ^ a * 2) * ((t ^ (2 ^ a)) ^ 2 * Z) := by
      rw [pow_mul]; ring
    rw [e1]
    exact dvd_trans (pow_dvd_pow h (by omega)) (dvd_mul_right _ _)
  rcases lt_trichotomy (2 ^ a) (m + 1) with hlt | heq | hgt
  · exfalso
    have hK' : h ^ (2 ^ a + 1) ∣ (X + 1 : P) ^ (e * q) - 1 :=
      dvd_trans (pow_dvd_pow h (by omega)) hK
    have eq : 1 + h ^ (2 ^ a) * t ^ (2 ^ a) + (h ^ (2 ^ a) * t ^ (2 ^ a)) ^ 2 * S - 1 =
        h ^ (2 ^ a) * t ^ (2 ^ a) + (h ^ (2 ^ a) * t ^ (2 ^ a)) ^ 2 * S := by ring
    rw [huK, eq] at hK'
    have := (dvd_add_left (hsq S)).1 hK'
    rw [pow_succ] at this
    have := (mul_dvd_mul_iff_left (pow_ne_zero _ hirr.ne_zero)).1 this
    exact hnt (hprime.dvd_of_dvd_pow this)
  · right
    refine ⟨W0 ^ (2 ^ a), InG_pow hW0 _, by rw [← heq]; exact cg_pow_two_pow hW01 a, ?_⟩
    obtain ⟨S', hS'⟩ := one_add_pow_odd (h ^ (2 ^ a) * t ^ (2 ^ a)) c hc
    have hnrd : ∀ n, nrd (W0 ^ n) = nrd W0 ^ n := by
      intro n; induction n with
      | zero => simp [nrd_one]
      | succ n ih => rw [pow_succ, nrd_mul, ih, pow_succ]
    have hW : ((X + 1 : P) ^ (e * c)) ^ (2 ^ a) = ((((X + 1 : P) ^ e) ^ (2 ^ a)) ^ c) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
    rw [hnrd, hnW, hW, hue, frob_pow, mul_pow, hS', huK, show m + 2 = 2 ^ a + 1 by omega]
    have eq : 1 + h ^ (2 ^ a) * t ^ (2 ^ a) + (h ^ (2 ^ a) * t ^ (2 ^ a)) ^ 2 * S' -
        (1 + h ^ (2 ^ a) * t ^ (2 ^ a) + (h ^ (2 ^ a) * t ^ (2 ^ a)) ^ 2 * S) =
        (h ^ (2 ^ a) * t ^ (2 ^ a)) ^ 2 * S' - (h ^ (2 ^ a) * t ^ (2 ^ a)) ^ 2 * S := by ring
    rw [eq]; exact dvd_sub (hsq S') (hsq S)
  · left
    have : h ^ (2 ^ a) ∣ (X + 1 : P) ^ (e * q) - 1 := by
      rw [huK]; exact ⟨t ^ (2 ^ a) + h ^ (2 ^ a) * (t ^ (2 ^ a)) ^ 2 * S, by ring⟩
    exact dvd_trans (pow_dvd_pow h (by omega)) this

end OMA.Aux296
end
namespace OMA.Aux296

section
variable {F : Type*} [Field F] [CharP F 2]

def l0_psi (w : F) {x : F} (q : ℍ[F,1,1,x]) : Matrix (Fin 2) (Fin 2) F :=
  !![q.re + q.imI*w, (q.imJ + q.imK*w)*x; q.imJ + q.imK*w^2, q.re + q.imI*w^2]

def l0_psi_mul (w x : F) (hw : w^2 + w + 1 = 0) (p q : ℍ[F,1,1,x]) :
    l0_psi w (p * q) = l0_psi w p * l0_psi w q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [l0_psi, Matrix.mul_apply, Fin.sum_univ_two] <;> grind

def l0_psi_inj (w x : F) (hw : w^2 + w + 1 = 0) (hx : x ≠ 0) (p q : ℍ[F,1,1,x])
    (h : l0_psi w p = l0_psi w q) : p = q := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [l0_psi] at e00 e01 e10 e11
  have e01' : p.imJ + p.imK * w = q.imJ + q.imK * w := e01.resolve_right hx
  have hb : p.imI = q.imI := by grind
  have hd : p.imK = q.imK := by grind
  ext
  · grind
  · exact hb
  · grind
  · exact hd

def l0_psi_det (w x : F) (hw : w^2 + w + 1 = 0) (q : ℍ[F,1,1,x]) :
    (l0_psi w q).det = (q * star q).re := by
  simp [l0_psi, Matrix.det_fin_two]
  grind

def l0_U (w x : F) (t : F) : ℍ[F,1,1,x] := ⟨1, 0, t * w^2 / x, t / x⟩
def l0_L (w x : F) (t : F) : ℍ[F,1,1,x] := ⟨1, 0, t * w, t⟩

def l0_psi_U (w x : F) (hw : w^2 + w + 1 = 0) (hx : x ≠ 0) (t : F) :
    l0_psi w (l0_U w x t) = !![1, t; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [l0_psi, l0_U] <;> field_simp <;> grind

def l0_psi_L (w x : F) (hw : w^2 + w + 1 = 0) (t : F) :
    l0_psi w (l0_L w x t) = !![1, 0; t, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [l0_psi, l0_L] <;> grind

def l0_U_add (w x : F) (hw : w^2 + w + 1 = 0) (hx : x ≠ 0) (s t : F) :
    l0_U w x s * l0_U w x t = l0_U w x (s + t) := by
  ext <;> simp [l0_U] <;> field_simp <;> grind

def l0_L_add (w x : F) (hw : w^2 + w + 1 = 0) (s t : F) :
    l0_L w x s * l0_L w x t = l0_L w x (s + t) := by
  ext <;> simp [l0_L] <;> grind

def l0_mat (M : Matrix (Fin 2) (Fin 2) F) (hM : M.det = 1) :
    ∃ t1 t2 t3 t4 : F, M = !![1, t1; 0, 1] * !![1, 0; t2, 1] * !![1, t3; 0, 1] * !![1, 0; t4, 1] := by
  rw [Matrix.det_fin_two] at hM
  by_cases hC : M 1 0 = 0
  · have hD : M 1 1 ≠ 0 := by intro h0; rw [h0, hC] at hM; simp at hM
    refine ⟨(M 0 0 + M 0 1 - 1) / M 1 1, M 1 1, (M 1 1 - 1) / M 1 1, 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> grind
  · refine ⟨(M 0 0 - 1) / M 1 0, M 1 0, (M 1 1 - 1) / M 1 0, 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> grind

end
end OMA.Aux296
namespace OMA.Aux296
noncomputable section
variable {F : Type*} [Field F] [CharP F 2] (φ : P →+* F)

def l0_pi (q : H) : ℍ[F,1,1,φ X] := ⟨φ q.re, φ q.imI, φ q.imJ, φ q.imK⟩

def l0_pi_mul (p q : H) : l0_pi φ (p*q) = l0_pi φ p * l0_pi φ q := by
  ext <;> simp [l0_pi]
def l0_pi_one : l0_pi φ 1 = 1 := by ext <;> simp [l0_pi]
def l0_pi_star (q : H) : l0_pi φ (star q) = star (l0_pi φ q) := by ext <;> simp [l0_pi]
def l0_pi_nrd (q : H) : nrd (l0_pi φ q) = φ (nrd q) := by
  simp [nrd, l0_pi]

def l0_Xdvd (f : P) : X ∣ f ↔ f.eval 0 = 0 := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]

def l0_nrd_mul {R : Type*} [CommRing R] {c₁ c₂ c₃ : R} (p q : ℍ[R,c₁,c₂,c₃]) :
    nrd (p * q) = nrd p * nrd q := by
  unfold nrd
  rw [star_mul, show p * q * (star q * star p) = p * (q * star q) * star p by noncomm_ring,
    QuaternionAlgebra.mul_star_eq_coe q, ← QuaternionAlgebra.coe_commutes, mul_assoc,
    QuaternionAlgebra.mul_star_eq_coe p, ← QuaternionAlgebra.coe_mul]
  simp [mul_comm]

def l0_InG_one : InG 1 := ⟨by simp, by simp, 0, by rw [nrd_eq]; simp⟩

def l0_InG_mul {p q : H} (hp : InG p) (hq : InG q) : InG (p * q) := by
  obtain ⟨p1, p2, ⟨r, hr⟩⟩ := hp
  obtain ⟨q1, q2, ⟨s, hs⟩⟩ := hq
  rw [l0_Xdvd] at p1 p2 q1 q2
  simp only [eval_sub, eval_one] at p1 q1
  refine ⟨?_, ?_, r + s, by rw [l0_nrd_mul, hr, hs, pow_add]⟩
  · rw [l0_Xdvd]; simp [eval_sub, p2, q2]; grind
  · rw [l0_Xdvd]; simp [p2, q2]

def l0_InG_pow {p : H} (hp : InG p) (n : ℕ) : InG (p ^ n) := by
  induction n with
  | zero => simpa using l0_InG_one
  | succ n ih => rw [pow_succ]; exact l0_InG_mul ih hp

def l0_z : H := ⟨1, 0, 1, 0⟩
def l0_nrd_z : nrd l0_z = X + 1 := by rw [nrd_eq]; simp [l0_z]; ring
def l0_InG_z : InG l0_z := ⟨by simp [l0_z], by simp [l0_z], 1, by rw [l0_nrd_z, pow_one]⟩

def l0_core (w : F) (hw : w^2 + w + 1 = 0) (hx : φ X ≠ 0)
    (hS1 : ∀ i < 4, ∃ g, InG g ∧ l0_pi φ g = l0_U w (φ X) ((φ X)^i))
    (hS2 : ∀ i < 4, ∃ g, InG g ∧ l0_pi φ g = l0_L w (φ X) ((φ X)^i))
    (hdec : ∀ t : F, ∃ e0 e1 e2 e3 : F, (e0 = 0 ∨ e0 = 1) ∧ (e1 = 0 ∨ e1 = 1) ∧
      (e2 = 0 ∨ e2 = 1) ∧ (e3 = 0 ∨ e3 = 1) ∧
      t = e0 * (φ X)^0 + e1 * (φ X)^1 + e2 * (φ X)^2 + e3 * (φ X)^3) :
    ∀ q : ℍ[F,1,1,φ X], nrd q = 1 → ∃ g, InG g ∧ l0_pi φ g = q := by
  set S : Set ℍ[F,1,1,φ X] := {q | ∃ g, InG g ∧ l0_pi φ g = q} with hSdef
  have Smul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro a b ⟨g, hg, rfl⟩ ⟨k, hk, rfl⟩
    exact ⟨g * k, l0_InG_mul hg hk, l0_pi_mul φ g k⟩
  have S1 : (1 : ℍ[F,1,1,φ X]) ∈ S := ⟨1, l0_InG_one, l0_pi_one φ⟩
  have U0 : l0_U w (φ X) 0 = 1 := by ext <;> simp [l0_U]
  have L0 : l0_L w (φ X) 0 = 1 := by ext <;> simp [l0_L]
  have SU1 : ∀ e : F, ∀ i < 4, (e = 0 ∨ e = 1) → l0_U w (φ X) (e * (φ X)^i) ∈ S := by
    intro e i hi he
    rcases he with rfl | rfl
    · simpa [U0] using S1
    · rw [one_mul]; exact hS1 i hi
  have SL1 : ∀ e : F, ∀ i < 4, (e = 0 ∨ e = 1) → l0_L w (φ X) (e * (φ X)^i) ∈ S := by
    intro e i hi he
    rcases he with rfl | rfl
    · simpa [L0] using S1
    · rw [one_mul]; exact hS2 i hi
  have SU : ∀ t, l0_U w (φ X) t ∈ S := by
    intro t
    obtain ⟨e0, e1, e2, e3, h0, h1, h2, h3, rfl⟩ := hdec t
    rw [← l0_U_add w _ hw hx, ← l0_U_add w _ hw hx, ← l0_U_add w _ hw hx]
    exact Smul _ _ (Smul _ _ (Smul _ _ (SU1 _ 0 (by norm_num) h0) (SU1 _ 1 (by norm_num) h1))
      (SU1 _ 2 (by norm_num) h2)) (SU1 _ 3 (by norm_num) h3)
  have SL : ∀ t, l0_L w (φ X) t ∈ S := by
    intro t
    obtain ⟨e0, e1, e2, e3, h0, h1, h2, h3, rfl⟩ := hdec t
    rw [← l0_L_add w _ hw, ← l0_L_add w _ hw, ← l0_L_add w _ hw]
    exact Smul _ _ (Smul _ _ (Smul _ _ (SL1 _ 0 (by norm_num) h0) (SL1 _ 1 (by norm_num) h1))
      (SL1 _ 2 (by norm_num) h2)) (SL1 _ 3 (by norm_num) h3)
  intro q hq
  have hdet : (l0_psi w q).det = 1 := by rw [l0_psi_det w _ hw]; exact hq
  obtain ⟨t1, t2, t3, t4, hM⟩ := l0_mat _ hdet
  have : q = l0_U w (φ X) t1 * l0_L w (φ X) t2 * l0_U w (φ X) t3 * l0_L w (φ X) t4 := by
    apply l0_psi_inj w _ hw hx
    rw [hM, l0_psi_mul w _ hw, l0_psi_mul w _ hw, l0_psi_mul w _ hw, l0_psi_U w _ hw hx,
      l0_psi_U w _ hw hx, l0_psi_L w _ hw, l0_psi_L w _ hw]
  rw [this]
  exact Smul _ _ (Smul _ _ (Smul _ _ (SU _) (SL _)) (SU _)) (SL _)

end
end OMA.Aux296
namespace OMA.Aux296
noncomputable section

def l0_nrd_one {R : Type*} [CommRing R] {c₁ c₂ c₃ : R} : nrd (1 : ℍ[R,c₁,c₂,c₃]) = 1 := by
  simp [nrd]

def l0_nrd_pow {R : Type*} [CommRing R] {c₁ c₂ c₃ : R} (q : ℍ[R,c₁,c₂,c₃]) (n : ℕ) :
    nrd (q ^ n) = nrd q ^ n := by
  induction n with
  | zero => simp [l0_nrd_one]
  | succ n ih => rw [pow_succ, l0_nrd_mul, ih, pow_succ]

def l0_nrd_coe {R : Type*} [CommRing R] {c₁ c₂ c₃ : R} (c : R) :
    nrd (c : ℍ[R,c₁,c₂,c₃]) = c ^ 2 := by
  simp [nrd, sq]

def l0_pi_pow {F : Type*} [Field F] [CharP F 2] (φ : P →+* F) (q : H) (n : ℕ) :
    l0_pi φ (q ^ n) = l0_pi φ q ^ n := by
  induction n with
  | zero => simp [l0_pi_one]
  | succ n ih => rw [pow_succ, l0_pi_mul, ih, pow_succ]

def l0_pi_cg {F : Type*} [Field F] [CharP F 2] (φ : P →+* F) (h : P) (hh : φ h = 0) (p q : H)
    (hc : cg h p q) : l0_pi φ p = l0_pi φ q := by
  obtain ⟨w, hw⟩ := hc
  have e1 := congrArg QuaternionAlgebra.re hw
  have e2 := congrArg QuaternionAlgebra.imI hw
  have e3 := congrArg QuaternionAlgebra.imJ hw
  have e4 := congrArg QuaternionAlgebra.imK hw
  simp [QuaternionAlgebra.coe_mul_eq_smul] at e1 e2 e3 e4
  ext <;> simp only [l0_pi] <;> rw [← sub_eq_zero, ← map_sub]
  · rw [e1, map_mul, hh, zero_mul]
  · rw [e2, map_mul, hh, zero_mul]
  · rw [e3, map_mul, hh, zero_mul]
  · rw [e4, map_mul, hh, zero_mul]

def l0_cg_of_pi {F : Type*} [Field F] [CharP F 2] (φ : P →+* F) (h : P) (hker : ∀ p, φ p = 0 → h ∣ p)
    (p q : H) (he : l0_pi φ p = l0_pi φ q) : cg h p q := by
  have e1 := congrArg QuaternionAlgebra.re he
  have e2 := congrArg QuaternionAlgebra.imI he
  have e3 := congrArg QuaternionAlgebra.imJ he
  have e4 := congrArg QuaternionAlgebra.imK he
  simp only [l0_pi] at e1 e2 e3 e4
  obtain ⟨a, ha⟩ := hker (p.re - q.re) (by rw [map_sub, e1, sub_self])
  obtain ⟨b, hb⟩ := hker (p.imI - q.imI) (by rw [map_sub, e2, sub_self])
  obtain ⟨c, hc⟩ := hker (p.imJ - q.imJ) (by rw [map_sub, e3, sub_self])
  obtain ⟨d, hd⟩ := hker (p.imK - q.imK) (by rw [map_sub, e4, sub_self])
  refine ⟨⟨a, b, c, d⟩, ?_⟩
  ext <;> simp [QuaternionAlgebra.coe_mul_eq_smul, ha, hb, hc, hd]

def l0_zmod2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

def level0 (h : P) (hirr : Irreducible h) (hdeg : h.natDegree = 4) (om xi : P)
    (hom : h ∣ om ^ 2 + om + 1) (hxi : h ∣ X * xi - 1)
    (hP : ∀ i < 4, ∃ g, InG g ∧ cg h g (1 + ⟨0, 0, X ^ i * om ^ 2 * xi, X ^ i * xi⟩))
    (hM : ∀ i < 4, ∃ g, InG g ∧ cg h g (1 + ⟨0, 0, X ^ i * om, X ^ i⟩)) :
    ∀ (v : H) (r : ℕ), h ∣ nrd v - (X + 1) ^ r → ∃ g, InG g ∧ cg h g v := by
  intro v r hv
  haveI : (Ideal.span {h}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  letI : Field (P ⧸ Ideal.span {h}) := Ideal.Quotient.field _
  haveI : CharP (P ⧸ Ideal.span {h}) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (P ⧸ Ideal.span {h})).injective 2
  set φ : P →+* (P ⧸ Ideal.span {h}) := Ideal.Quotient.mk (Ideal.span {h}) with hφ
  have hker : ∀ p, φ p = 0 ↔ h ∣ p := fun p => by
    rw [hφ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hh : φ h = 0 := (hker h).2 dvd_rfl
  have hdeg1 : ∀ p : P, p ≠ 0 → p.natDegree ≤ 1 → ¬ h ∣ p := by
    intro p hp hpd hd
    have := natDegree_le_of_dvd hd hp
    omega
  have hx : φ X ≠ 0 := by
    intro h0; exact hdeg1 X X_ne_zero (by simp) ((hker _).1 h0)
  have hu : φ (X + 1) ≠ 0 := by
    intro h0
    refine hdeg1 (X + 1) (X_add_C_ne_zero 1) ?_ ((hker _).1 h0)
    rw [show (X + 1 : P) = X + C 1 by simp, natDegree_X_add_C]
  set w := φ om with hwdef
  have hw : w ^ 2 + w + 1 = 0 := by
    have := (hker _).2 hom; simpa [map_add, map_pow] using this
  have hxinv : φ xi = (φ X)⁻¹ := by
    have := (hker _).2 hxi
    rw [map_sub, map_mul, map_one, sub_eq_zero] at this
    exact (eq_inv_of_mul_eq_one_right this)
  have hS1 : ∀ i < 4, ∃ g, InG g ∧ l0_pi φ g = l0_U w (φ X) ((φ X)^i) := by
    intro i hi
    obtain ⟨g, hg, hc⟩ := hP i hi
    refine ⟨g, hg, ?_⟩
    rw [l0_pi_cg φ h hh _ _ hc]
    ext <;> simp [l0_pi, l0_U, hxinv, div_eq_mul_inv, hwdef]
  have hS2 : ∀ i < 4, ∃ g, InG g ∧ l0_pi φ g = l0_L w (φ X) ((φ X)^i) := by
    intro i hi
    obtain ⟨g, hg, hc⟩ := hM i hi
    refine ⟨g, hg, ?_⟩
    rw [l0_pi_cg φ h hh _ _ hc]
    ext <;> simp [l0_pi, l0_L, hwdef]
  have hmon : h.Monic := by
    have hne : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hirr.ne_zero
    rcases l0_zmod2 h.leadingCoeff with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hdec : ∀ t : (P ⧸ Ideal.span {h}), ∃ e0 e1 e2 e3 : (P ⧸ Ideal.span {h}),
      (e0 = 0 ∨ e0 = 1) ∧ (e1 = 0 ∨ e1 = 1) ∧ (e2 = 0 ∨ e2 = 1) ∧ (e3 = 0 ∨ e3 = 1) ∧
      t = e0 * (φ X)^0 + e1 * (φ X)^1 + e2 * (φ X)^2 + e3 * (φ X)^3 := by
    intro t
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    set q := p %ₘ h with hq
    have hpq : φ p = φ q := by
      rw [← sub_eq_zero, ← map_sub, hker, hq, modByMonic_eq_sub_mul_div p (q := h)]
      exact ⟨p /ₘ h, by ring⟩
    have hqd : q.natDegree < 4 := by
      rw [← hdeg]; exact natDegree_modByMonic_lt p hmon (hirr.not_isUnit ∘ fun e => e ▸ isUnit_one)
    have hsum := as_sum_range' q 4 hqd
    have hc : ∀ c : ZMod 2, φ (C c) = 0 ∨ φ (C c) = 1 := by
      intro c; rcases l0_zmod2 c with rfl | rfl <;> simp
    refine ⟨φ (C (q.coeff 0)), φ (C (q.coeff 1)), φ (C (q.coeff 2)), φ (C (q.coeff 3)),
      hc _, hc _, hc _, hc _, ?_⟩
    change φ p = _
    rw [hpq, hsum]
    simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, map_mul]
  have core := l0_core φ w hw hx hS1 hS2 hdec
  set u := φ (X + 1) with hudef
  set Z := l0_pi φ l0_z with hZ
  set Zs := l0_pi φ (star l0_z) with hZs
  have hZZ : Zs * Z = (u : ℍ[_,1,1,φ X]) := by
    ext <;> simp [hZs, hZ, l0_pi, l0_z, hudef] <;> grind
  have hcomm : Commute Zs Z := by
    show Zs * Z = Z * Zs
    rw [hZZ]; ext <;> simp [hZs, hZ, l0_pi, l0_z, hudef] <;> grind
  have hnZs : nrd Zs = u := by
    rw [hZs, l0_pi_nrd, nrd_eq, hudef]
    simp [l0_z]; ring
  have hnv : nrd (l0_pi φ v) = u ^ r := by
    rw [l0_pi_nrd, hudef, ← map_pow]
    rw [← sub_eq_zero, ← map_sub]; exact (hker _).2 hv
  set v' := l0_pi φ v * Zs ^ r * ((u⁻¹ ^ r : _) : ℍ[_,1,1,φ X]) with hv'
  have hn' : nrd v' = 1 := by
    rw [hv', l0_nrd_mul, l0_nrd_mul, l0_nrd_pow, l0_nrd_coe, hnv, hnZs]
    have e : u^r * u^r * (u⁻¹^r)^2 = ((u * u⁻¹)^r)^2 := by ring
    rw [e, mul_inv_cancel₀ hu]; simp
  obtain ⟨g1, hg1, hpg1⟩ := core v' hn'
  refine ⟨g1 * l0_z ^ r, l0_InG_mul hg1 (l0_InG_pow l0_InG_z r), ?_⟩
  apply l0_cg_of_pi φ h (fun p hp => (hker p).1 hp)
  rw [l0_pi_mul, l0_pi_pow, hpg1, ← hZ, hv', mul_assoc, QuaternionAlgebra.coe_commutes,
    ← mul_assoc, mul_assoc (l0_pi φ v) (Zs ^ r) (Z ^ r), ← hcomm.mul_pow, hZZ,
    ← QuaternionAlgebra.coe_pow, mul_assoc, ← QuaternionAlgebra.coe_mul, ← mul_pow,
    mul_inv_cancel₀ hu, one_pow, QuaternionAlgebra.coe_one, mul_one]

end
end OMA.Aux296

noncomputable section
namespace OMA.Aux296
open Polynomial

def toP (n : ℕ) : P := ∑ i ∈ Finset.range n, if n.testBit i then (X : P) ^ i else 0

def ce_toP_coeff (n k : ℕ) : (toP n).coeff k = if n.testBit k then 1 else 0 := by
  unfold toP
  rw [finsetSum_coeff]
  by_cases hk : n.testBit k = true
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro b _ hb
      split_ifs <;> simp [coeff_X_pow, Ne.symm hb]
    · intro hkn
      exfalso; apply hkn
      have := Nat.ge_two_pow_of_testBit hk
      have := Nat.lt_two_pow_self (n := k)
      simp only [Finset.mem_range]; omega
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro b _
      split_ifs with hb
      · rw [coeff_X_pow]; split_ifs with hkb
        · subst hkb; exact absurd hb hk
        · rfl
      · simp

def ce_toP_ext {p : P} {n : ℕ} (h : ∀ k, p.coeff k = if n.testBit k then 1 else 0) : toP n = p := by
  ext k; rw [ce_toP_coeff, h]

def ce_b2 (a b : Bool) : ((if (a ^^ b) = true then (1 : ZMod 2) else 0)) =
    (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  cases a <;> cases b <;> decide

def toP_xor (a b : ℕ) : toP (a ^^^ b) = toP a + toP b := by
  ext k; simp only [ce_toP_coeff, coeff_add, Nat.testBit_xor]; exact ce_b2 _ _

def toP_shiftLeft (a s : ℕ) : toP (a <<< s) = X ^ s * toP a := by
  ext k; rw [ce_toP_coeff, coeff_X_pow_mul', ce_toP_coeff, Nat.testBit_shiftLeft]
  by_cases h : s ≤ k
  · simp [h]
  · simp [h]

def ce_toP_zero : toP 0 = 0 := by simp [toP]

def ce_toP_one : toP 1 = 1 := by
  apply ce_toP_ext; intro k; rcases k with _ | k <;> simp [coeff_one]
  rw [Nat.testBit_add_one]; simp

def ce_toP_split (b : ℕ) : toP b = toP (b % 2) + X * toP (b >>> 1) := by
  ext k; rw [coeff_add, ce_toP_coeff, ce_toP_coeff]
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, ce_toP_coeff, Nat.testBit_add_one, Nat.testBit_add_one, Nat.shiftRight_one]
    have : (b % 2 / 2) = 0 := by omega
    simp [this]

def ce_clmulF : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ ce_clmulF f (a <<< 1) (b >>> 1)

def ce_clmulF_sound (f : ℕ) : ∀ a b, b < 2 ^ f → toP (ce_clmulF f a b) = toP a * toP b := by
  induction f with
  | zero => intro a b hb; have : b = 0 := by omega
            subst this; simp [ce_clmulF, ce_toP_zero]
  | succ f ih =>
    intro a b hb
    have hb' : b >>> 1 < 2 ^ f := by rw [Nat.shiftRight_one]; rw [pow_succ] at hb; omega
    rw [ce_clmulF, toP_xor, ih _ _ hb', toP_shiftLeft, ce_toP_split b]
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · simp [h, ce_toP_zero]; ring
    · simp [h, ce_toP_one]; ring

def ce_clmul (a b : ℕ) : ℕ := ce_clmulF (Nat.log2 b + 1) a b

def ce_toP_clmul (a b : ℕ) : toP (ce_clmul a b) = toP a * toP b :=
  ce_clmulF_sound _ a b Nat.lt_log2_self

def ce_clmodF : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | f + 1, a, m => bif (a != 0 && Nat.ble m.log2 a.log2) then
      ce_clmodF f (a ^^^ (m <<< (a.log2 - m.log2))) m else a

def ce_clmodF_sound (m f : ℕ) : ∀ a, toP m ∣ toP a - toP (ce_clmodF f a m) := by
  induction f with
  | zero => intro a; simp [ce_clmodF]
  | succ f ih =>
    intro a
    simp only [ce_clmodF]
    cases (a != 0 && Nat.ble m.log2 a.log2)
    · simp
    · simp only [cond_true]
      have h1 := ih (a ^^^ (m <<< (a.log2 - m.log2)))
      rw [toP_xor, toP_shiftLeft] at h1
      have : toP a - toP (ce_clmodF f (a ^^^ (m <<< (a.log2 - m.log2))) m) =
        (toP a + X ^ (a.log2 - m.log2) * toP m - toP (ce_clmodF f (a ^^^ (m <<< (a.log2 - m.log2))) m))
          - X ^ (a.log2 - m.log2) * toP m := by ring
      rw [this]; exact dvd_sub h1 (dvd_mul_left _ _)

def ce_clmod (a m : ℕ) : ℕ := ce_clmodF (Nat.log2 a + 1) a m

def ce_clmod_sound (a m : ℕ) : toP m ∣ toP a - toP (ce_clmod a m) := ce_clmodF_sound _ _ _

end OMA.Aux296
end

noncomputable section
namespace OMA.Aux296
open Polynomial

abbrev N4 := ℕ × ℕ × ℕ × ℕ

def toQ (t : N4) : H := ⟨toP t.1, toP t.2.1, toP t.2.2.1, toP t.2.2.2⟩

def qaddN (a b : N4) : N4 := (a.1 ^^^ b.1, a.2.1 ^^^ b.2.1, a.2.2.1 ^^^ b.2.2.1, a.2.2.2 ^^^ b.2.2.2)

def qmulN (a b : N4) : N4 :=
  let M := ce_clmul
  let (a1, a2, a3, a4) := a
  let (b1, b2, b3, b4) := b
  (M a1 b1 ^^^ M a2 b2 ^^^ ((M a3 b3 ^^^ M a3 b4 ^^^ M a4 b4) <<< 1),
   M a1 b2 ^^^ M a2 b1 ^^^ M a2 b2 ^^^ ((M a3 b4 ^^^ M a4 b3) <<< 1),
   M a1 b3 ^^^ M a2 b4 ^^^ M a3 b1 ^^^ M a3 b2 ^^^ M a4 b2,
   M a1 b4 ^^^ M a2 b3 ^^^ M a2 b4 ^^^ M a3 b2 ^^^ M a4 b1)

def qmodN (t : N4) (m : ℕ) : N4 :=
  (ce_clmod t.1 m, ce_clmod t.2.1 m, ce_clmod t.2.2.1 m, ce_clmod t.2.2.2 m)

def toQ_qaddN (a b : N4) : toQ (qaddN a b) = toQ a + toQ b := by
  ext <;> simp [toQ, qaddN, toP_xor]

def ce_toP_X : toP 2 = X := by
  have := toP_shiftLeft 1 1
  rw [ce_toP_one] at this; simpa using this

def ce_mulform (a1 a2 a3 a4 b1 b2 b3 b4 : P) :
    (⟨a1 * b1 + a2 * b2 + X ^ 1 * (a3 * b3 + a3 * b4 + a4 * b4),
      a1 * b2 + a2 * b1 + a2 * b2 + X ^ 1 * (a3 * b4 + a4 * b3),
      a1 * b3 + a2 * b4 + a3 * b1 + a3 * b2 + a4 * b2,
      a1 * b4 + a2 * b3 + a2 * b4 + a3 * b2 + a4 * b1⟩ : H) =
    (⟨a1, a2, a3, a4⟩ : H) * ⟨b1, b2, b3, b4⟩ := by
  rw [QuaternionAlgebra.mk_mul_mk]
  have h2 : (2 : P) = 0 := CharTwo.two_eq_zero
  have hn : ∀ x : P, -x = x := fun x => CharTwo.neg_eq x
  simp only [QuaternionAlgebra.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sub_eq_add_neg, hn, one_mul, pow_one] <;> ring
  · simp only [sub_eq_add_neg, hn, one_mul, pow_one] <;> ring
  · simp only [sub_eq_add_neg, hn, one_mul, pow_one] <;> ring
  · simp only [sub_eq_add_neg, hn, one_mul, pow_one] <;> ring

def toQ_qmulN (a b : N4) : toQ (qmulN a b) = toQ a * toQ b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [toQ, qmulN, toP_xor, toP_shiftLeft, ce_toP_clmul]
  exact ce_mulform _ _ _ _ _ _ _ _

def ce_cg_of_dvd {m : P} {p q : H} (h1 : m ∣ p.re - q.re) (h2 : m ∣ p.imI - q.imI)
    (h3 : m ∣ p.imJ - q.imJ) (h4 : m ∣ p.imK - q.imK) : cg m p q := by
  obtain ⟨w1, hw1⟩ := h1; obtain ⟨w2, hw2⟩ := h2
  obtain ⟨w3, hw3⟩ := h3; obtain ⟨w4, hw4⟩ := h4
  refine ⟨⟨w1, w2, w3, w4⟩, ?_⟩
  rw [QuaternionAlgebra.coe_mul_eq_smul]
  ext <;> simp [hw1, hw2, hw3, hw4]

def ce_cg_refl (m : P) (p : H) : cg m p p := ⟨0, by simp⟩

def ce_cg_trans {m : P} {p q r : H} (h1 : cg m p q) (h2 : cg m q r) : cg m p r := by
  obtain ⟨w1, hw1⟩ := h1; obtain ⟨w2, hw2⟩ := h2
  exact ⟨w1 + w2, by rw [mul_add, ← hw1, ← hw2]; abel⟩

def ce_cg_mul_right {m : P} {p q : H} (r : H) (h1 : cg m p q) : cg m (p * r) (q * r) := by
  obtain ⟨w1, hw1⟩ := h1
  exact ⟨w1 * r, by rw [← mul_assoc, ← hw1, sub_mul]⟩

def qmodN_sound (t : N4) (m : ℕ) : cg (toP m) (toQ t) (toQ (qmodN t m)) :=
  ce_cg_of_dvd (ce_clmod_sound _ _) (ce_clmod_sound _ _) (ce_clmod_sound _ _) (ce_clmod_sound _ _)

def ce_genN : Fin 3 → N4
  | 0 => (1, 0, 1, 0)
  | 1 => (1, 0, 0, 1)
  | 2 => (1, 0, 1, 1)

def ce_toQ_genN (g : Fin 3) : toQ (ce_genN g) = gen g := by
  fin_cases g <;> simp [ce_genN, gen, toQ, ce_toP_one, ce_toP_zero]

def evalW (w : List (Fin 3)) (m : ℕ) : N4 :=
  w.foldl (fun acc g => qmodN (qmulN acc (ce_genN g)) m) (1, 0, 0, 0)

def ce_evalW_aux (m : ℕ) (w : List (Fin 3)) : ∀ (acc : N4) (A : H), cg (toP m) A (toQ acc) →
    cg (toP m) (A * (w.map gen).prod)
      (toQ (w.foldl (fun acc g => qmodN (qmulN acc (ce_genN g)) m) acc)) := by
  induction w with
  | nil => intro acc A h; simpa using h
  | cons g rest ih =>
    intro acc A h
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    rw [← mul_assoc]
    apply ih
    refine ce_cg_trans (ce_cg_mul_right (gen g) h) ?_
    rw [← ce_toQ_genN g, ← toQ_qmulN]
    exact qmodN_sound _ _

def evalW_sound (w : List (Fin 3)) (m : ℕ) : cg (toP m) (wordProd w) (toQ (evalW w m)) := by
  have h1 : toQ ((1, 0, 0, 0) : N4) = 1 := by
    simp only [toQ, ce_toP_one, ce_toP_zero]; rfl
  have := ce_evalW_aux m w (1, 0, 0, 0) 1 (by rw [h1]; exact ce_cg_refl _ _)
  simpa [wordProd, evalW] using this

def mulModN (a b m : ℕ) : ℕ := ce_clmod (ce_clmul a b) m

def mulModN_sound (a b m : ℕ) : toP m ∣ toP a * toP b - toP (mulModN a b m) := by
  have := ce_clmod_sound (ce_clmul a b) m
  rwa [ce_toP_clmul] at this

def powModN (a k m : ℕ) : ℕ := Nat.rec 1 (fun _ r => mulModN r a m) k

def powModN_sound (a m : ℕ) : ∀ k, toP m ∣ toP a ^ k - toP (powModN a k m) := by
  intro k
  induction k with
  | zero => simp [powModN, ce_toP_one]
  | succ k ih =>
    have h2 := mulModN_sound (powModN a k m) a m
    have : toP a ^ (k + 1) - toP (powModN a (k + 1) m) =
        (toP a ^ k - toP (powModN a k m)) * toP a +
        (toP (powModN a k m) * toP a - toP (mulModN (powModN a k m) a m)) := by
      simp only [powModN]; ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_left ih _) h2

def toP_not_dvd (n : ℕ) (hn0 : n ≠ 0) (hn : n < 16) (h : P) (hdeg : h.natDegree = 4) :
    ¬ h ∣ toP n := by
  intro hd
  have hne : toP n ≠ 0 := by
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hn0
    intro h0
    have := ce_toP_coeff n i
    rw [h0, hi] at this; simp at this
  have hdeg2 : (toP n).natDegree ≤ 3 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [ce_toP_coeff, Nat.testBit_eq_false_of_lt]
    · simp
    · calc n < 16 := hn
        _ = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by exact_mod_cast hN)
  have := Polynomial.natDegree_le_of_dvd hd hne
  omega

end OMA.Aux296
end

namespace OMA.Aux296

def checkAll (L : List (List (Fin 3) × N4)) (m : ℕ) : Bool := L.all (fun p => evalW p.1 m == p.2)

def checkAll_sound (L : List (List (Fin 3) × N4)) (m : ℕ) (hc : checkAll L m = true) :
    ∀ p ∈ L, cg (toP m) (wordProd p.1) (toQ p.2) := by
  intro p hp
  have := List.all_eq_true.mp hc p hp
  have he : evalW p.1 m = p.2 := by simpa using this
  rw [← he]; exact evalW_sound _ _

end OMA.Aux296

noncomputable section
namespace OMA.Aux296
open Polynomial

def toP_three : toP 3 = X + 1 := by
  rw [show (3 : ℕ) = 2 ^^^ 1 by rfl, toP_xor, ce_toP_X, ce_toP_one]

def toP_pow2 (i : ℕ) : toP (1 <<< i) = X ^ i := by
  rw [toP_shiftLeft, ce_toP_one, mul_one]

def span4 {h : P} (hdeg : h.natDegree = 4) (S : P → Prop) (h0 : S 0)
    (hadd : ∀ a b, S a → S b → S (a + b)) (hc : ∀ a b, S a → h ∣ a - b → S b)
    (hb : ∀ i < 4, S (X ^ i)) : ∀ p, S p := by
  have hne : h ≠ 0 := by rintro rfl; simp at hdeg
  have hmon : h.Monic := by
    have : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hne
    rcases l0_zmod2 h.leadingCoeff with h1 | h1
    · exact absurd h1 this
    · exact h1
  have hne1 : h ≠ 1 := by rintro rfl; simp at hdeg
  have hterm : ∀ (c : ZMod 2) (i : ℕ), i < 4 → S (monomial i c) := by
    intro c i hi
    rw [← C_mul_X_pow_eq_monomial]
    rcases l0_zmod2 c with rfl | rfl
    · simpa using h0
    · simpa using hb i hi
  intro p
  set r := p %ₘ h with hr
  have hlt : r.natDegree < 4 := hdeg ▸ natDegree_modByMonic_lt p hmon hne1
  have hsum := as_sum_range' r 4 hlt
  have Sr : S r := by
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact hadd _ _ (hadd _ _ (hadd _ _ (hterm _ 0 (by norm_num)) (hterm _ 1 (by norm_num)))
      (hterm _ 2 (by norm_num))) (hterm _ 3 (by norm_num))
  refine hc r p Sr ⟨-(p /ₘ h), ?_⟩
  have := modByMonic_add_div p h
  rw [hr]; linear_combination this

def Lv_mk_add {h : P} {a b c d a' b' c' d' : P} (l1 : Lv h 1 ⟨a, b, c, d⟩)
    (l2 : Lv h 1 ⟨a', b', c', d'⟩) : Lv h 1 ⟨a + a', b + b', c + c', d + d'⟩ := by
  have := Lv_add (m := 0) l1 l2
  exact this

def H1_of_basis {h : P} (hdeg : h.natDegree = 4)
    (B : ∀ i < 4, Lv h 1 ⟨X ^ i, 0, 0, 0⟩ ∧ Lv h 1 ⟨0, 0, X ^ i, 0⟩ ∧ Lv h 1 ⟨0, 0, 0, X ^ i⟩) :
    ∀ y : H, h ∣ y.imI → Lv h 1 y := by
  have L0 : Lv h 1 ⟨0, 0, 0, 0⟩ := Lv_zero h 1
  have S1 := span4 hdeg (fun p => Lv h 1 ⟨p, 0, 0, 0⟩) L0
    (fun a b la lb => by simpa using Lv_mk_add la lb)
    (fun a b la hd => Lv_congr la (cg_of_coords hd (by simp) (by simp) (by simp)))
    (fun i hi => (B i hi).1)
  have S3 := span4 hdeg (fun p => Lv h 1 ⟨0, 0, p, 0⟩) L0
    (fun a b la lb => by simpa using Lv_mk_add la lb)
    (fun a b la hd => Lv_congr la (cg_of_coords (by simp) (by simp) hd (by simp)))
    (fun i hi => (B i hi).2.1)
  have S4 := span4 hdeg (fun p => Lv h 1 ⟨0, 0, 0, p⟩) L0
    (fun a b la lb => by simpa using Lv_mk_add la lb)
    (fun a b la hd => Lv_congr la (cg_of_coords (by simp) (by simp) (by simp) hd))
    (fun i hi => (B i hi).2.2)
  intro y hy
  have := Lv_mk_add (Lv_mk_add (S1 y.re) (S3 y.imJ)) (S4 y.imK)
  refine Lv_congr this (cg_of_coords (by simp) ?_ (by simp) (by simp))
  simpa using (dvd_neg.2 hy)

def solve_h (h : P) (hirr : Irreducible h) (hdeg : h.natDegree = 4) (e : ℕ) (he : 0 < e)
    (heo : Odd e) (hh : h ∣ (X + 1) ^ e - 1) (hord : ∀ j, 0 < j → j < e → ¬ h ∣ (X + 1) ^ j - 1)
    (om xi : P) (hom : h ∣ om ^ 2 + om + 1) (hxi : h ∣ X * xi - 1)
    (hP : ∀ i < 4, ∃ g, InG g ∧ cg h g (1 + ⟨0, 0, X ^ i * om ^ 2 * xi, X ^ i * xi⟩))
    (hM : ∀ i < 4, ∃ g, InG g ∧ cg h g (1 + ⟨0, 0, X ^ i * om, X ^ i⟩))
    (B : ∀ i < 4, Lv h 1 ⟨X ^ i, 0, 0, 0⟩ ∧ Lv h 1 ⟨0, 0, X ^ i, 0⟩ ∧ Lv h 1 ⟨0, 0, 0, X ^ i⟩)
    (W0 y0 : H) (hW0 : InG W0) (hW0c : cg (h ^ 2) W0 (1 + (h : H) * y0)) (hs : ¬ h ∣ y0.imI)
    (c : ℕ) (hc : Odd c) (hnW : nrd W0 = (X + 1) ^ (e * c)) :
    ∀ (l : ℕ) (v : H) (r : ℕ), h ^ l ∣ nrd v - (X + 1) ^ r → ∃ g, InG g ∧ cg (h ^ l) g v := by
  have H1 := H1_of_basis hdeg B
  have Ly0 : Lv h 1 y0 := ⟨W0, hW0, by simpa using hW0c⟩
  have Hs : Lv h 1 ⟨0, y0.imI, 0, 0⟩ := by
    have := Lv_add (m := 0) Ly0 (H1 ⟨y0.re, 0, y0.imJ, y0.imK⟩ (by simp))
    refine Lv_congr this (cg_of_coords ?_ (by simp) ?_ ?_)
    · exact ⟨0, by simp; grind⟩
    · exact ⟨0, by simp; grind⟩
    · exact ⟨0, by simp; grind⟩
  have LV := LvAll hirr e he hh xi hxi y0.imI hs Hs H1
  have W01 : cg h W0 1 := by
    have a := cg_of_dvd (dvd_pow_self h two_ne_zero) hW0c
    exact cg_trans a (cg_add_zero (by simpa using cg_zero_of (m := h) 1 y0))
  have HNT := NT_of_data hirr hdeg e he hh heo hord W0 hW0 W01 c hc hnW
  have H0 := level0 h hirr hdeg om xi hom hxi hP hM
  exact claim hirr e he hh H0 LV HNT

end OMA.Aux296
end

noncomputable section
namespace OMA.Aux296
open Polynomial

def nrd_wordProd (w : List (Fin 3)) : nrd (wordProd w) = (X + 1) ^ w.length := by
  unfold wordProd
  induction w with
  | nil => simp [nrd_one]
  | cons a w ih =>
    have hg : nrd (gen a) = X + 1 := by
      fin_cases a <;> simp [gen, nrd_eq] <;> grind
    rw [List.map_cons, List.prod_cons, nrd_mul, ih, hg, List.length_cons, pow_succ, mul_comm]

def toQ_four (a b c d : ℕ) : toQ (a, b, c, d) = ⟨toP a, toP b, toP c, toP d⟩ := rfl

def chkL1 (hN : ℕ) (L : List (List (Fin 3) × N4)) : Bool :=
  L.all (fun p => evalW p.1 (ce_clmul hN hN) == qaddN (1, 0, 0, 0) (qmulN (hN, 0, 0, 0) p.2))

def L1_one (hN : ℕ) (w : List (Fin 3)) (y : N4)
    (hc : evalW w (ce_clmul hN hN) = qaddN (1, 0, 0, 0) (qmulN (hN, 0, 0, 0) y)) :
    cg (toP hN ^ 2) (wordProd w) (1 + ((toP hN : P) : H) * toQ y) := by
  have := evalW_sound w (ce_clmul hN hN)
  rw [hc, toQ_qaddN, toQ_qmulN, ce_toP_clmul, ← sq] at this
  convert this using 2
  · ext <;> simp [toQ, ce_toP_one, ce_toP_zero]
  · rw [QuaternionAlgebra.coe_mul_eq_smul]
    ext <;> simp [toQ, ce_toP_zero, ce_toP_X, QuaternionAlgebra.mk_mul_mk]

def L1_sound (hN : ℕ) (L : List (List (Fin 3) × N4)) (hc : chkL1 hN L = true) :
    ∀ p ∈ L, Lv (toP hN) 1 (toQ p.2) := by
  intro p hp
  have := List.all_eq_true.mp hc p hp
  have he := L1_one hN p.1 p.2 (by simpa using this)
  exact ⟨wordProd p.1, InG_wordProd _, by simpa using he⟩

def Lv_fold (hN : ℕ) (ys : List N4) (hall : ∀ y ∈ ys, Lv (toP hN) 1 (toQ y)) :
    ∀ acc : N4, Lv (toP hN) 1 (toQ acc) → Lv (toP hN) 1 (toQ (ys.foldl qaddN acc)) := by
  induction ys with
  | nil => intro acc h; simpa using h
  | cons y ys ih =>
    intro acc h
    rw [List.foldl_cons]
    refine ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) _ ?_
    rw [toQ_qaddN]
    exact Lv_add (m := 0) h (hall y List.mem_cons_self)

def chkComb (L : List (List (Fin 3) × N4)) (ys : List N4) (b : N4) : Bool :=
  ys.all (fun y => (L.map Prod.snd).elem y) && (ys.foldl qaddN (0, 0, 0, 0) == b)

def comb_sound (hN : ℕ) (L : List (List (Fin 3) × N4)) (hL : chkL1 hN L = true)
    (ys : List N4) (b : N4) (hc : chkComb L ys b = true) : Lv (toP hN) 1 (toQ b) := by
  simp only [chkComb, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [← h2]
  refine Lv_fold hN ys ?_ _ (by
    rw [show toQ (0, 0, 0, 0) = 0 from by ext <;> simp [toQ, ce_toP_zero]]; exact Lv_zero _ 1)
  intro y hy
  have := List.all_eq_true.mp h1 y hy
  simp only [List.elem_eq_mem, decide_eq_true_eq, List.mem_map] at this
  obtain ⟨p, hp, rfl⟩ := this
  exact L1_sound hN L hL p hp

def chkB (L : List (List (Fin 3) × N4)) (cs : List (List N4)) : Bool :=
  (List.range 4).all (fun i => chkComb L (cs.getD (3 * i) []) (1 <<< i, 0, 0, 0) &&
    chkComb L (cs.getD (3 * i + 1) []) (0, 0, 1 <<< i, 0) &&
    chkComb L (cs.getD (3 * i + 2) []) (0, 0, 0, 1 <<< i))

def B_sound (hN : ℕ) (L : List (List (Fin 3) × N4)) (hL : chkL1 hN L = true)
    (cs : List (List N4)) (hc : chkB L cs = true) :
    ∀ i < 4, Lv (toP hN) 1 ⟨X ^ i, 0, 0, 0⟩ ∧ Lv (toP hN) 1 ⟨0, 0, X ^ i, 0⟩ ∧
      Lv (toP hN) 1 ⟨0, 0, 0, X ^ i⟩ := by
  intro i hi
  have := List.all_eq_true.mp hc i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨a1, a2⟩, a3⟩ := this
  refine ⟨?_, ?_, ?_⟩
  · simpa [toQ_four, toP_pow2, ce_toP_zero] using comb_sound hN L hL _ _ a1
  · simpa [toQ_four, toP_pow2, ce_toP_zero] using comb_sound hN L hL _ _ a2
  · simpa [toQ_four, toP_pow2, ce_toP_zero] using comb_sound hN L hL _ _ a3

def chk0 (hN om xi : ℕ) (wP wM : List (List (Fin 3))) : Bool :=
  (List.range 4).all (fun i =>
    (evalW (wP.getD i []) hN == qmodN (1, 0, ce_clmul (ce_clmul (1 <<< i) (ce_clmul om om)) xi,
      ce_clmul (1 <<< i) xi) hN) &&
    (evalW (wM.getD i []) hN == qmodN (1, 0, ce_clmul (1 <<< i) om, 1 <<< i) hN))

def word_cg (hN : ℕ) (w : List (Fin 3)) (T : N4) (hc : evalW w hN = qmodN T hN) :
    ∃ g, InG g ∧ cg (toP hN) g (toQ T) :=
  ⟨wordProd w, InG_wordProd w, cg_trans (evalW_sound w hN) (hc ▸ cg_symm (qmodN_sound T hN))⟩

def chk0_sound (hN om xi : ℕ) (wP wM : List (List (Fin 3))) (hc : chk0 hN om xi wP wM = true) :
    (∀ i < 4, ∃ g, InG g ∧ cg (toP hN) g
      (1 + ⟨0, 0, X ^ i * toP om ^ 2 * toP xi, X ^ i * toP xi⟩)) ∧
    (∀ i < 4, ∃ g, InG g ∧ cg (toP hN) g (1 + ⟨0, 0, X ^ i * toP om, X ^ i⟩)) := by
  constructor
  · intro i hi
    have := List.all_eq_true.mp hc i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨g, hg, hgc⟩ := word_cg hN _ _ this.1
    refine ⟨g, hg, ?_⟩
    convert hgc using 1
    ext <;> simp [toQ_four, ce_toP_clmul, toP_pow2, ce_toP_one, ce_toP_zero] <;> ring
  · intro i hi
    have := List.all_eq_true.mp hc i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨g, hg, hgc⟩ := word_cg hN _ _ this.2
    refine ⟨g, hg, ?_⟩
    convert hgc using 1
    ext <;> simp [toQ_four, ce_toP_clmul, toP_pow2, ce_toP_one, ce_toP_zero]

def chkNT (hN e om xi : ℕ) : Bool :=
  (powModN 3 e hN == 1) && (e % 2 == 1) &&
  (List.range e).all (fun j => j == 0 || (powModN 3 j hN ^^^ 1 != 0 && powModN 3 j hN ^^^ 1 < 16)) &&
  (mulModN om om hN ^^^ om ^^^ 1 == 0) && (mulModN 2 xi hN == 1)

def chkW0 (hN e : ℕ) (w0 : List (Fin 3)) (y0 : N4) (c : ℕ) : Bool :=
  chkL1 hN [(w0, y0)] && (y0.2.1 != 0) && (y0.2.1 < 16) && (w0.length == e * c) && (c % 2 == 1)

def solve_cert (hN e om xi : ℕ) (wP wM : List (List (Fin 3))) (L : List (List (Fin 3) × N4))
    (cs : List (List N4)) (w0 : List (Fin 3)) (y0 : N4) (c : ℕ)
    (hirr : Irreducible (toP hN)) (hdeg : (toP hN).natDegree = 4)
    (hc : (chkNT hN e om xi && chk0 hN om xi wP wM && chkL1 hN L && chkB L cs &&
      chkW0 hN e w0 y0 c) = true) :
    ∀ (l : ℕ) (v : H) (r : ℕ), toP hN ^ l ∣ nrd v - (X + 1) ^ r →
      ∃ g, InG g ∧ cg (toP hN ^ l) g v := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hnt, h0⟩, hL⟩, hB⟩, hw⟩ := hc
  simp only [chkNT, Bool.and_eq_true, beq_iff_eq] at hnt
  obtain ⟨⟨⟨⟨hpe, heo⟩, hord⟩, hom⟩, hxi⟩ := hnt
  simp only [chkW0, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨hw1, hy1⟩, hy2⟩, hlen⟩, hco⟩ := hw
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp at heo
    · exact h
  have hh : toP hN ∣ (X + 1) ^ e - 1 := by
    have := powModN_sound 3 hN e; rwa [hpe, toP_three, ce_toP_one] at this
  have hordP : ∀ j, 0 < j → j < e → ¬ toP hN ∣ (X + 1) ^ j - 1 := by
    intro j hj hje hd
    have := List.all_eq_true.mp hord j (List.mem_range.2 hje)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at this
    rcases this with h0' | ⟨hne, hlt⟩
    · omega
    apply toP_not_dvd _ hne hlt _ hdeg
    have hs := powModN_sound 3 hN j
    rw [toP_three] at hs
    rw [toP_xor, ce_toP_one]
    have := dvd_sub hd hs
    rw [show (X + 1 : P) ^ j - 1 - ((X + 1) ^ j - toP (powModN 3 j hN)) =
      toP (powModN 3 j hN) - 1 by ring] at this
    rwa [CharTwo.sub_eq_add] at this
  have homP : toP hN ∣ toP om ^ 2 + toP om + 1 := by
    obtain ⟨k, hk⟩ := mulModN_sound om om hN
    have e0 := congrArg toP hom
    rw [toP_xor, toP_xor, ce_toP_one, ce_toP_zero] at e0
    exact ⟨k, by grind⟩
  have hxiP : toP hN ∣ X * toP xi - 1 := by
    have := mulModN_sound 2 xi hN; rwa [hxi, ce_toP_X, ce_toP_one] at this
  obtain ⟨hP, hM⟩ := chk0_sound hN om xi wP wM h0
  have hW := L1_one hN w0 y0 (by simpa [chkL1] using hw1)
  have hs : ¬ toP hN ∣ (toQ y0).imI := toP_not_dvd _ hy1 hy2 _ hdeg
  exact solve_h (toP hN) hirr hdeg e he (Nat.odd_iff.2 heo) hh hordP (toP om) (toP xi) homP hxiP
    hP hM (B_sound hN L hL cs hB) (wordProd w0) (toQ y0) (InG_wordProd w0) hW hs c
    (Nat.odd_iff.2 hco) (by rw [nrd_wordProd, hlen])

end OMA.Aux296
end

noncomputable section
namespace OMA.Aux296
open Polynomial

def sol_h19 (hirr : Irreducible (toP 19)) (hdeg : (toP 19).natDegree = 4) :
    ∀ (l : ℕ) (v : H) (r : ℕ), toP 19 ^ l ∣ nrd v - (X + 1) ^ r →
      ∃ g, InG g ∧ cg (toP 19 ^ l) g v :=
  solve_cert 19 15 6 9
    [[0, 0, 0, 1, 0, 1, 2, 1, 0, 1, 0, 2, 0, 1, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1], [0, 0, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1], [0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 2, 0, 1, 2, 0]]
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2], [0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 2, 0, 2], [0, 0, 0, 0, 0, 1, 2, 0, 1, 2, 1, 0, 2, 1, 0], [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0]]
    [([1, 2, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 1, 2], (4, 14, 8, 0)),
     ([2, 1, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 2, 1], (10, 14, 8, 0)),
     ([2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1], (0, 14, 14, 0)),
     ([1, 0, 1, 0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 0], (0, 14, 8, 2)),
     ([0, 2, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 2, 0, 2], (0, 14, 10, 2)),
     ([0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 2], (6, 14, 12, 2)),
     ([2, 0, 2, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 2, 0], (4, 14, 0, 8)),
     ([1, 0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 0, 1, 0], (0, 14, 2, 8)),
     ([0, 1, 0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 0, 1], (4, 14, 8, 8)),
     ([2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1], (6, 14, 2, 12)),
     ([0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 2, 0, 2, 1, 2, 1, 2, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2], (11, 0, 0, 0)),
     ([0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2], (2, 0, 1, 0)),
     ([0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 0, 1], (2, 0, 0, 1))]
    [[(4, 14, 8, 0), (10, 14, 8, 0), (0, 14, 8, 2), (0, 14, 10, 2), (4, 14, 0, 8), (0, 14, 2, 8), (11, 0, 0, 0)],
     [(4, 14, 8, 0), (0, 14, 14, 0), (0, 14, 10, 2), (6, 14, 12, 2), (2, 0, 1, 0)],
     [(4, 14, 8, 0), (0, 14, 14, 0), (0, 14, 10, 2), (6, 14, 12, 2), (2, 0, 0, 1)],
     [(4, 14, 8, 0), (0, 14, 14, 0), (0, 14, 10, 2), (6, 14, 12, 2)],
     [(0, 14, 8, 2), (0, 14, 10, 2)],
     [(4, 14, 8, 0), (0, 14, 10, 2), (4, 14, 0, 8), (0, 14, 2, 8)],
     [(0, 14, 8, 2), (0, 14, 10, 2), (4, 14, 0, 8), (0, 14, 2, 8)],
     [(4, 14, 8, 0), (0, 14, 14, 0), (4, 14, 0, 8), (0, 14, 2, 8)],
     [(4, 14, 8, 0), (0, 14, 14, 0), (0, 14, 8, 2), (6, 14, 12, 2), (4, 14, 0, 8), (6, 14, 2, 12)],
     [(10, 14, 8, 0), (0, 14, 14, 0), (0, 14, 8, 2), (6, 14, 12, 2), (4, 14, 0, 8), (0, 14, 2, 8)],
     [(4, 14, 0, 8), (4, 14, 8, 8)],
     [(4, 14, 8, 0), (4, 14, 8, 8)]]
    [1, 2, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 1, 2] (4, 14, 8, 0) 1 hirr hdeg (by decide +kernel)

def sol_h25 (hirr : Irreducible (toP 25)) (hdeg : (toP 25).natDegree = 4) :
    ∀ (l : ℕ) (v : H) (r : ℕ), toP 25 ^ l ∣ nrd v - (X + 1) ^ r →
      ∃ g, InG g ∧ cg (toP 25 ^ l) g v :=
  solve_cert 25 5 10 12
    [[0, 0, 0, 0, 1, 2, 0, 2, 1, 2, 1, 2, 0, 2, 1], [0, 0, 0, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1], [0, 0, 2, 0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 1, 2], [2, 1, 0, 1, 2]]
    [[0, 0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2], [0, 0, 1, 0, 2, 0, 1, 2, 0, 1, 0, 1, 0, 2, 1], [1, 2, 0, 2, 1], [0, 0, 0, 2, 1, 0, 1, 0, 1, 2, 1, 0, 2, 0, 2]]
    [([0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (2, 0, 0, 0)),
     ([2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1], (12, 2, 8, 0)),
     ([2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0], (8, 2, 12, 2)),
     ([0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1], (8, 2, 14, 2)),
     ([2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1], (0, 2, 8, 6)),
     ([2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1], (0, 2, 14, 6)),
     ([0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2], (12, 2, 0, 8)),
     ([0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2], (0, 2, 6, 8)),
     ([1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0], (12, 2, 8, 8)),
     ([0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1], (8, 2, 2, 14)),
     ([0, 1, 2, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 2, 1], (12, 0, 1, 0)),
     ([1, 0, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 0, 2, 0, 2, 1, 0, 2, 1], (1, 0, 8, 0)),
     ([0, 2, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 2, 0, 1], (12, 0, 0, 1))]
    [[(12, 2, 0, 8), (12, 2, 8, 8), (1, 0, 8, 0)],
     [(0, 2, 8, 6), (0, 2, 14, 6), (12, 2, 0, 8), (0, 2, 6, 8), (12, 0, 1, 0)],
     [(0, 2, 8, 6), (0, 2, 14, 6), (12, 2, 0, 8), (0, 2, 6, 8), (12, 0, 0, 1)],
     [(2, 0, 0, 0)],
     [(8, 2, 12, 2), (8, 2, 14, 2)],
     [(8, 2, 12, 2), (0, 2, 8, 6), (0, 2, 6, 8), (8, 2, 2, 14)],
     [(12, 2, 8, 0), (8, 2, 12, 2), (8, 2, 14, 2), (0, 2, 14, 6), (0, 2, 6, 8), (8, 2, 2, 14)],
     [(8, 2, 12, 2), (8, 2, 14, 2), (0, 2, 8, 6), (0, 2, 14, 6)],
     [(12, 2, 8, 0), (8, 2, 12, 2), (0, 2, 8, 6), (0, 2, 14, 6), (12, 2, 0, 8), (8, 2, 2, 14)],
     [(12, 2, 8, 0), (8, 2, 12, 2), (8, 2, 14, 2), (0, 2, 8, 6), (12, 2, 0, 8), (8, 2, 2, 14)],
     [(12, 2, 0, 8), (12, 2, 8, 8)],
     [(12, 2, 8, 0), (12, 2, 8, 8)]]
    [2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1] (12, 2, 8, 0) 3 hirr hdeg (by decide +kernel)

def sol_h31 (hirr : Irreducible (toP 31)) (hdeg : (toP 31).natDegree = 4) :
    ∀ (l : ℕ) (v : H) (r : ℕ), toP 31 ^ l ∣ nrd v - (X + 1) ^ r →
      ∃ g, InG g ∧ cg (toP 31 ^ l) g v :=
  solve_cert 31 15 12 15
    [[0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2, 1], [0, 0, 0, 2, 1, 0, 2, 0, 2, 1, 2, 1, 0, 1, 2], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 0, 1]]
    [[0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1, 2], [0, 0, 0, 1, 2, 0, 1, 0, 1, 2, 1, 2, 0, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1, 0, 2], [0, 0, 0, 0, 2, 1, 0, 2, 1, 2, 1, 2, 0, 1, 2]]
    [([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (2, 0, 0, 0)),
     ([0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 2, 1, 2, 0, 1], (9, 0, 0, 0)),
     ([0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2], (4, 0, 1, 0)),
     ([0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 2, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 2], (5, 0, 1, 0)),
     ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 1, 2, 1, 0, 2, 0, 1, 0, 1, 2, 0, 2, 0, 1, 2], (9, 0, 1, 0)),
     ([0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 0, 2], (1, 0, 2, 0)),
     ([0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 2, 1, 0, 1, 0, 2, 1, 2, 0, 1, 2, 0, 1, 2, 1, 2, 0, 1], (5, 0, 4, 0)),
     ([0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 1, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 2, 0, 2, 0, 2], (5, 0, 8, 0)),
     ([0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 2, 1], (2, 0, 0, 1)),
     ([0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1], (1, 0, 0, 2)),
     ([0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1, 0, 2, 0, 2, 0, 1, 0, 2, 1, 2, 1, 0, 1, 2, 1, 2, 0, 2, 1], (9, 0, 0, 4)),
     ([0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1, 0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 2, 1, 0], (2, 0, 0, 8)),
     ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0], (11, 2, 0, 0))]
    [[(4, 0, 1, 0), (5, 0, 1, 0)],
     [(9, 0, 0, 0), (9, 0, 1, 0)],
     [(2, 0, 0, 0), (2, 0, 0, 1)],
     [(2, 0, 0, 0)],
     [(4, 0, 1, 0), (5, 0, 1, 0), (1, 0, 2, 0)],
     [(4, 0, 1, 0), (5, 0, 1, 0), (1, 0, 0, 2)],
     [(9, 0, 0, 0), (4, 0, 1, 0), (9, 0, 1, 0)],
     [(9, 0, 0, 0), (5, 0, 1, 0), (9, 0, 1, 0), (5, 0, 4, 0)],
     [(9, 0, 0, 0), (9, 0, 0, 4)],
     [(9, 0, 0, 0), (4, 0, 1, 0), (5, 0, 1, 0)],
     [(9, 0, 0, 0), (5, 0, 1, 0), (9, 0, 1, 0), (5, 0, 8, 0)],
     [(2, 0, 0, 0), (2, 0, 0, 8)]]
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 2, 0, 2, 0, 1, 0] (11, 2, 0, 0) 3 hirr hdeg (by decide +kernel)

end OMA.Aux296
end

noncomputable section
namespace OMA.Aux296
open Polynomial

def nonunit_of_coeff (p : P) (k : ℕ) (hk : 1 ≤ k) (hc : p.coeff k ≠ 0) : ¬ IsUnit p := by
  rintro hu
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.1 hu
  exact hc (by rw [coeff_C]; simp; omega)

def red_of {h : P} (hirr : Irreducible h) (a b : P) (he : h = a * b) (ka kb : ℕ)
    (hka : 1 ≤ ka) (hkb : 1 ≤ kb) (ca : a.coeff ka ≠ 0) (cb : b.coeff kb ≠ 0) : False := by
  rcases hirr.isUnit_or_isUnit he with h1 | h1
  · exact nonunit_of_coeff a ka hka ca h1
  · exact nonunit_of_coeff b kb hkb cb h1

def enum_h (h : P) (hirr : Irreducible h) (hdeg : h.natDegree = 4) :
    h = toP 19 ∨ h = toP 25 ∨ h = toP 31 := by
  have hne : h ≠ 0 := by rintro rfl; simp at hdeg
  have h4 : h.coeff 4 = 1 := by
    have : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hne
    rw [leadingCoeff, hdeg] at this
    rcases l0_zmod2 (h.coeff 4) with h1 | h1
    · exact absurd h1 this
    · exact h1
  have hsum := as_sum_range_C_mul_X_pow' (p := h) (n := 5) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h4, map_one, one_mul,
    pow_zero, mul_one, pow_one] at hsum
  have t19 : toP 19 = X ^ 4 + X + 1 := by
    rw [show (19 : ℕ) = (1 <<< 4) ^^^ 3 by rfl, toP_xor, toP_pow2, toP_three, add_assoc]
  have t25 : toP 25 = X ^ 4 + X ^ 3 + 1 := by
    rw [show (25 : ℕ) = (1 <<< 4) ^^^ (1 <<< 3) ^^^ 1 by rfl, toP_xor, toP_xor, toP_pow2,
      toP_pow2, ce_toP_one]
  have t31 : toP 31 = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    rw [show (31 : ℕ) = (1 <<< 4) ^^^ (1 <<< 3) ^^^ (1 <<< 2) ^^^ 3 by rfl, toP_xor, toP_xor,
      toP_xor, toP_pow2, toP_pow2, toP_pow2, toP_three]; ring
  rw [t19, t25, t31]
  rcases l0_zmod2 (h.coeff 0) with c0 | c0 <;> rcases l0_zmod2 (h.coeff 1) with c1 | c1 <;>
    rcases l0_zmod2 (h.coeff 2) with c2 | c2 <;> rcases l0_zmod2 (h.coeff 3) with c3 | c3 <;>
    simp only [c0, c1, c2, c3, map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hsum
  -- c0 = 0 cases: divisible by X
  all_goals first
    | (left; rw [hsum]; ring1)
    | (right; left; rw [hsum]; ring1)
    | (right; right; rw [hsum]; ring1)
    | (exfalso; exact red_of hirr X (X ^ 3) (by rw [hsum]; ring1) 1 3 le_rfl (by norm_num)
        (by simp) (by simp))
    | (exfalso; exact red_of hirr X (X ^ 3 + X) (by rw [hsum]; ring1) 1 3 le_rfl (by norm_num)
        (by simp) (by simp [coeff_X]))
    | (exfalso; exact red_of hirr X (X ^ 3 + X ^ 2) (by rw [hsum]; ring1) 1 3 le_rfl (by norm_num)
        (by simp) (by simp [coeff_X_pow]))
    | (exfalso; exact red_of hirr X (X ^ 3 + X ^ 2 + X) (by rw [hsum]; ring1) 1 3 le_rfl
        (by norm_num) (by simp) (by simp [coeff_X_pow, coeff_X]))
    | (exfalso; exact red_of hirr X (X ^ 3 + 1) (by rw [hsum]; ring1) 1 3 le_rfl (by norm_num)
        (by simp) (by simp [coeff_one]))
    | (exfalso; exact red_of hirr X (X ^ 3 + X + 1) (by rw [hsum]; ring1) 1 3 le_rfl (by norm_num)
        (by simp) (by simp [coeff_X, coeff_one]))
    | (exfalso; exact red_of hirr X (X ^ 3 + X ^ 2 + 1) (by rw [hsum]; ring1) 1 3 le_rfl
        (by norm_num) (by simp) (by simp [coeff_X_pow, coeff_one]))
    | (exfalso; exact red_of hirr X (X ^ 3 + X ^ 2 + X + 1) (by rw [hsum]; ring1) 1 3 le_rfl
        (by norm_num) (by simp) (by simp [coeff_X_pow, coeff_X, coeff_one]))
    | (exfalso; exact red_of hirr (X + 1) (X ^ 3 + X ^ 2 + X + 1) (by rw [hsum]; grind) 1 3 le_rfl
        (by norm_num) (by simp [coeff_X, coeff_one]) (by simp [coeff_X_pow, coeff_X, coeff_one]))
    | (exfalso; exact red_of hirr (X + 1) (X ^ 3 + X ^ 2 + 1) (by rw [hsum]; grind) 1 3 le_rfl
        (by norm_num) (by simp [coeff_X, coeff_one]) (by simp [coeff_X_pow, coeff_one]))
    | (exfalso; exact red_of hirr (X + 1) (X ^ 3 + 1) (by rw [hsum]; grind) 1 3 le_rfl
        (by norm_num) (by simp [coeff_X, coeff_one]) (by simp [coeff_one]))
    | (exfalso; exact red_of hirr (X + 1) (X ^ 3 + X + 1) (by rw [hsum]; grind) 1 3 le_rfl
        (by norm_num) (by simp [coeff_X, coeff_one]) (by simp [coeff_X, coeff_one]))
    | (exfalso; exact red_of hirr (X ^ 2 + X + 1) (X ^ 2 + X + 1) (by rw [hsum]; grind) 1 1 le_rfl
        le_rfl (by simp [coeff_X_pow, coeff_X, coeff_one]) (by simp [coeff_X_pow, coeff_X, coeff_one]))

end OMA.Aux296
end

theorem OMA.solution : type_of% @OMA.S_mo_296160.main := by
  intro h hirr hdeg r l a b c d hd
  have key : ∀ (l : ℕ) (v : OMA.Aux296.H) (r : ℕ), h ^ l ∣ OMA.Aux296.nrd v - (Polynomial.X + 1) ^ r →
      ∃ g, OMA.Aux296.InG g ∧ OMA.Aux296.cg (h ^ l) g v := by
    rcases OMA.Aux296.enum_h h hirr hdeg with rfl | rfl | rfl
    · exact OMA.Aux296.sol_h19 hirr hdeg
    · exact OMA.Aux296.sol_h25 hirr hdeg
    · exact OMA.Aux296.sol_h31 hirr hdeg
  obtain ⟨g, ⟨hg1, hg2, k, hk⟩, hgc⟩ := key l ⟨a, b, c, d⟩ r (by rw [OMA.Aux296.nrd_eq]; exact hd)
  obtain ⟨c1, c2, c3, c4⟩ := OMA.Aux296.cg_coords hgc
  refine ⟨g.re, g.imI, g.imJ, g.imK, k, ?_, hg1, hg2, c1, c2, c3, c4⟩
  rw [← hk, OMA.Aux296.nrd_eq]; rfl
