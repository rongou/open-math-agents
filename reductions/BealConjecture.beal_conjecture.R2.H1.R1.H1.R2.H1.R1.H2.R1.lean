import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Cyclotomic Descent, Unconditional Power-of-2 Elimination on `r₀`,
Mod-16 / Mod-256 Locks, `q % 4 = 1` Prime-Support Law, and `GaussianInt` (`ℤ[i]`) Descent
of `BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H2`
(adjacent-powers 2-adic Pythagorean system `s^e ± 1 = 2^(e-3)*r₀^e`, `(s^2)^e + 2^(2e-6)*(r₀^2)^e ≠ v^e`,
`5 ≤ e` odd prime).

Proves unconditionally inside `Helpers`:
1. **Universal `GaussianInt` (`ℤ[i]`) `e`-th power descent & `2^(e-3)` imaginary lift:**
   * Factors `(s^e)^2 + (2^(e-3)*r₀^e)^2 = v^e` in UFD `GaussianInt`, yielding `A, B : ℤ` with
     `A^2 + B^2 = v`, `Odd A`, `(2 : ℤ) ^ (e - 3) ∣ B`, `B ≠ 0`, `4 ^ (e - 3) + 1 ≤ v`, `s ^ 2 < v`,
     and `(⟨A, B⟩ : GaussianInt) ^ e = ⟨s^e, 2^(e-3)*r₀^e⟩`.
   * Proves `∀ q, q.Prime → q ∣ v → q % 4 = 1`, `v % 16 = s ^ 2 % 16`, and
     `7 ≤ e → v ^ e % 256 = (s ^ 2) ^ e % 256`.
2. **Full Barlow-Abel cyclotomic descent on `s^e ± 1 = 2^(e-3)*r₀^e` & unconditional power-of-2 kill:**
   * Exact factorization in both signs (`+1`: alternating quotient `Q_alt`; `-1`: geometric sum `∑ s^k`)
     with `gcd ∣ e` and `e ∣ s ± 1 → ¬ e^2 ∣ Q` (via `ZMod (e ^ 2)` induction).
   * Proves `1 < b` unconditionally in all 4 branches (killing every power-of-2 `r₀`), forcing
     `∀ q, q.Prime → q ∣ b → q % (2 * e) = 1`, `2 * e + 1 ≤ b ≤ r₀`, and `2 ^ (e - 3) - 1 ≤ s`.
   * At `e = 5`, eliminates `a = 1` in both unramified signs (`3^5+1 = 4*61`, `5^5-1 = 4*781`),
     unconditionally forcing `127 ≤ s`, `11 ≤ r₀`, and `16130 ≤ v`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H2_R1

/-- `e = 5` branch of the 2-adic Pythagorean Catalan system: kills `a = 1` (`61` and `781` non-5th-powers)
and every power-of-2 `r₀`, proving `127 ≤ s`, `11 ≤ r₀`, `16130 ≤ v`, `v % 16 = s ^ 2 % 16`,
`∀ q ∣ v → q % 4 = 1`, `GaussianInt` 5th-power descent (`4 ∣ B`), and full cyclotomic factoring (`11 ≤ b`,
`q % 10 = 1`). -/
def H1 : Prop :=
  ∀ r₀ s v a b : ℕ, ∀ A B : ℤ,
    11 ≤ r₀ → 127 ≤ s → 16130 ≤ v → Odd s → Odd v → v % 8 = 1 → v % 16 = s ^ 2 % 16 →
    (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 4 = 1) →
    0 < a → 11 ≤ b → Odd b → ¬ 5 ∣ b → a.Coprime b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 10 = 1) →
    ((s ^ 5 + 1 = 4 * r₀ ^ 5 ∧
      ((a * b = r₀ ∧ s + 1 = 4 * a ^ 5 ∧ 1 + s * (s - 1) + s ^ 3 * (s - 1) = b ^ 5) ∨
       (5 * a * b = r₀ ∧ s + 1 = 2500 * a ^ 5 ∧ 1 + s * (s - 1) + s ^ 3 * (s - 1) = 5 * b ^ 5))) ∨
     (4 * r₀ ^ 5 + 1 = s ^ 5 ∧
      ((a * b = r₀ ∧ s - 1 = 4 * a ^ 5 ∧ (∑ k ∈ Finset.range 5, s ^ k) = b ^ 5) ∨
       (5 * a * b = r₀ ∧ s - 1 = 2500 * a ^ 5 ∧ (∑ k ∈ Finset.range 5, s ^ k) = 5 * b ^ 5)))) →
    Odd A → (4 : ℤ) ∣ B → B ≠ 0 → A ^ 2 + B ^ 2 = (v : ℤ) →
    (⟨A, B⟩ : GaussianInt) ^ 5 = ⟨(s : ℤ) ^ 5, 4 * (r₀ : ℤ) ^ 5⟩ →
    (s ^ 2) ^ 5 + 16 * (r₀ ^ 2) ^ 5 ≠ v ^ 5

/-- `7 ≤ e` plus-sign branch `s ^ e + 1 = 2 ^ (e - 3) * r₀ ^ e`: full alternating cyclotomic descent,
unconditional power-of-2 kill (`2 * e + 1 ≤ b ≤ r₀`), `2 ^ (e - 3) - 1 ≤ s`, `4 ^ (e - 3) + 1 ≤ v`,
`s ^ 2 < v`, mod-16 & mod-256 locks, `q % 4 = 1` on `v`, and `GaussianInt` descent (`2 ^ (e - 3) ∣ B`). -/
def H2 : Prop :=
  ∀ e r₀ s v a b : ℕ, ∀ A B : ℤ,
    e.Prime → Odd e → 7 ≤ e →
    2 * e + 1 ≤ r₀ → 2 ^ (e - 3) - 1 ≤ s → 4 ^ (e - 3) + 1 ≤ v → s ^ 2 < v →
    Odd s → Odd v → v % 8 = 1 → v % 16 = s ^ 2 % 16 → v ^ e % 256 = (s ^ 2) ^ e % 256 →
    (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 4 = 1) →
    0 < a → 2 * e + 1 ≤ b → Odd b → ¬ e ∣ b → a.Coprime b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % (2 * e) = 1) →
    s ^ e + 1 = 2 ^ (e - 3) * r₀ ^ e →
    ((a * b = r₀ ∧ s + 1 = 2 ^ (e - 3) * a ^ e ∧
      1 + (∑ k ∈ Finset.range ((e - 1) / 2), s ^ (2 * k + 1) * (s - 1)) = b ^ e) ∨
     (e * a * b = r₀ ∧ s + 1 = 2 ^ (e - 3) * e ^ (e - 1) * a ^ e ∧
      1 + (∑ k ∈ Finset.range ((e - 1) / 2), s ^ (2 * k + 1) * (s - 1)) = e * b ^ e)) →
    Odd A → (2 : ℤ) ^ (e - 3) ∣ B → B ≠ 0 → A ^ 2 + B ^ 2 = (v : ℤ) →
    (⟨A, B⟩ : GaussianInt) ^ e = ⟨(s : ℤ) ^ e, (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e⟩ →
    (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e ≠ v ^ e

/-- `7 ≤ e` minus-sign branch `2 ^ (e - 3) * r₀ ^ e + 1 = s ^ e`: full geometric cyclotomic descent,
unconditional power-of-2 kill (`2 * e + 1 ≤ b ≤ r₀`), `2 ^ (e - 3) + 1 ≤ s`, `4 ^ (e - 3) + 1 ≤ v`,
`s ^ 2 < v`, mod-16 & mod-256 locks, `q % 4 = 1` on `v`, and `GaussianInt` descent (`2 ^ (e - 3) ∣ B`). -/
def H3 : Prop :=
  ∀ e r₀ s v a b : ℕ, ∀ A B : ℤ,
    e.Prime → Odd e → 7 ≤ e →
    2 * e + 1 ≤ r₀ → 2 ^ (e - 3) + 1 ≤ s → 4 ^ (e - 3) + 1 ≤ v → s ^ 2 < v →
    Odd s → Odd v → v % 8 = 1 → v % 16 = s ^ 2 % 16 → v ^ e % 256 = (s ^ 2) ^ e % 256 →
    (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 4 = 1) →
    0 < a → 2 * e + 1 ≤ b → Odd b → ¬ e ∣ b → a.Coprime b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % (2 * e) = 1) →
    2 ^ (e - 3) * r₀ ^ e + 1 = s ^ e →
    ((a * b = r₀ ∧ s - 1 = 2 ^ (e - 3) * a ^ e ∧ (∑ k ∈ Finset.range e, s ^ k) = b ^ e) ∨
     (e * a * b = r₀ ∧ s - 1 = 2 ^ (e - 3) * e ^ (e - 1) * a ^ e ∧
      (∑ k ∈ Finset.range e, s ^ k) = e * b ^ e)) →
    Odd A → (2 : ℤ) ^ (e - 3) ∣ B → B ≠ 0 → A ^ 2 + B ^ 2 = (v : ℤ) →
    (⟨A, B⟩ : GaussianInt) ^ e = ⟨(s : ℤ) ^ e, (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e⟩ →
    (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e ≠ v ^ e

section Helpers

private theorem coprime_mul_eq_pow_both {a b c n : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ n) : ∃ u v : ℕ, a = u ^ n ∧ b = v ^ n := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem pow_eq_pow_imp_eq {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt hn).ne h)
  · exact heq
  · exact False.elim ((Nat.pow_lt_pow_left hgt hn).ne h.symm)

-- Gaussian integer descent helpers
private theorem z1_norm_pow (w : GaussianInt) : ∀ n : ℕ, (w ^ n).norm = w.norm ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

private theorem z1_odd_pow_cofactors {A B : ℤ} (hAO : Odd A) (hBE : Even B) :
    ∀ k : ℕ, ∃ R I : ℤ,
      ((⟨A, B⟩ : GaussianInt) ^ (2 * k + 1)).re = A * R ∧
      ((⟨A, B⟩ : GaussianInt) ^ (2 * k + 1)).im = B * I ∧
      Odd R ∧ Odd I := by
  intro k
  induction k with
  | zero => exact ⟨1, 1, by simp, by simp, odd_one, odd_one⟩
  | succ j ih =>
    obtain ⟨R, I, hre, him, hRO, hIO⟩ := ih
    have hpow : (⟨A, B⟩ : GaussianInt) ^ (2 * (j + 1) + 1) =
        (⟨A, B⟩ : GaussianInt) ^ (2 * j + 1) * ((⟨A, B⟩ : GaussianInt) * ⟨A, B⟩) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, sq]
    refine ⟨R * (A ^ 2 - B ^ 2) - 2 * B ^ 2 * I, 2 * A ^ 2 * R + I * (A ^ 2 - B ^ 2), ?_, ?_, ?_, ?_⟩
    · rw [hpow]; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; rw [hre, him]; ring
    · rw [hpow]; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; rw [hre, him]; ring
    · obtain ⟨a0, ha0⟩ := hAO; obtain ⟨b0, hb0⟩ := hBE
      obtain ⟨r0, hr0⟩ := hRO; obtain ⟨i0, hi0⟩ := hIO
      refine ⟨2 * r0 * (2 * a0 ^ 2 + 2 * a0 - 2 * b0 ^ 2) + (2 * a0 ^ 2 + 2 * a0 - 2 * b0 ^ 2) +
        r0 - 4 * b0 ^ 2 * (2 * i0 + 1), ?_⟩
      rw [ha0, hb0, hr0, hi0]; ring
    · obtain ⟨a0, ha0⟩ := hAO; obtain ⟨b0, hb0⟩ := hBE
      obtain ⟨r0, hr0⟩ := hRO; obtain ⟨i0, hi0⟩ := hIO
      refine ⟨(2 * a0 + 1) ^ 2 * (2 * r0 + 1) + 2 * i0 * (2 * a0 ^ 2 + 2 * a0 - 2 * b0 ^ 2) +
        (2 * a0 ^ 2 + 2 * a0 - 2 * b0 ^ 2) + i0, ?_⟩
      rw [ha0, hb0, hr0, hi0]; ring

private theorem z1_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by rw [Zsqrtd.norm_def] at h1; linarith
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
    by_contra h
    have : u.re ≤ -2 ∨ 2 ≤ u.re := by omega
    rcases this with h' | h' <;> nlinarith [sq_nonneg u.im]
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    by_contra h
    have : u.im ≤ -2 ∨ 2 ≤ u.im := by omega
    rcases this with h' | h' <;> nlinarith [sq_nonneg u.re]
  rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_neg, Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_neg, Zsqrtd.im_one, hi]; ring
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; right; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; left; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_one, hi]
  · rw [hr, hi] at hsq; norm_num at hsq

private theorem z1_unit_is_odd_pow {u : GaussianInt}
    (hu : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) {e : ℕ} (heO : Odd e) :
    ∃ u₀ : GaussianInt, u₀ ^ e = u := by
  have hi2 : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by
    apply Zsqrtd.ext <;> simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
      Zsqrtd.re_one, Zsqrtd.im_one] <;> ring
  have hmi2 : (⟨0, -1⟩ : GaussianInt) ^ 2 = -1 := by
    apply Zsqrtd.ext <;> simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
      Zsqrtd.re_one, Zsqrtd.im_one] <;> ring
  have hi4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi2]; ring
  have hmi4 : (⟨0, -1⟩ : GaussianInt) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hmi2]; ring
  have he4 : e % 4 = 1 ∨ e % 4 = 3 := by obtain ⟨k, rfl⟩ := heO; omega
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨1, one_pow e⟩
  · exact ⟨-1, by rw [heO.neg_pow, one_pow]⟩
  · rcases he4 with h1 | h3
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [show e = 4 * (e / 4) + 1 by omega, pow_succ, pow_mul, hi4, one_pow, one_mul]
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [show e = 4 * (e / 4) + 3 by omega, pow_add, pow_mul, hmi4, one_pow, one_mul,
        show (3 : ℕ) = 2 + 1 by decide, pow_add, hmi2, pow_one]
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
        Zsqrtd.re_one, Zsqrtd.im_one] <;> ring
  · rcases he4 with h1 | h3
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [show e = 4 * (e / 4) + 1 by omega, pow_succ, pow_mul, hmi4, one_pow, one_mul]
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [show e = 4 * (e / 4) + 3 by omega, pow_add, pow_mul, hi4, one_pow, one_mul,
        show (3 : ℕ) = 2 + 1 by decide, pow_add, hi2, pow_one]
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
        Zsqrtd.re_one, Zsqrtd.im_one] <;> ring

private theorem gaussian_descent {e r₀ s v : ℕ}
    (he : e.Prime) (heO : Odd e) (he5 : 5 ≤ e)
    (hr₀ : 0 < r₀) (hsO : Odd s) (hvO : Odd v) (hsv : s.Coprime v)
    (hpyth : (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e) :
    ∃ A B : ℤ, Odd A ∧ (2 : ℤ) ^ (e - 3) ∣ B ∧ B ≠ 0 ∧ A ^ 2 + B ^ 2 = (v : ℤ) ∧
      (⟨A, B⟩ : GaussianInt) ^ e = ⟨(s : ℤ) ^ e, (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e⟩ := by
  let α : GaussianInt := ⟨(s : ℤ) ^ e, (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e⟩
  have hnorm : α.norm = (v : ℤ) ^ e := by
    rw [Zsqrtd.norm_def]; dsimp only [α]
    have hZ : ((s : ℤ) ^ 2) ^ e + (2 : ℤ) ^ (2 * e - 6) * ((r₀ : ℤ) ^ 2) ^ e = (v : ℤ) ^ e := by
      exact_mod_cast hpyth
    have h2eq : ((2 : ℤ) ^ (e - 3)) ^ 2 = (2 : ℤ) ^ (2 * e - 6) := by
      rw [← pow_mul, show (e - 3) * 2 = 2 * e - 6 by omega]
    have hsq1 : ((s : ℤ) ^ e) ^ 2 = ((s : ℤ) ^ 2) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hsq2 : ((r₀ : ℤ) ^ e) ^ 2 = ((r₀ : ℤ) ^ 2) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hlhs : (s : ℤ) ^ e * (s : ℤ) ^ e - (-1) * ((2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e) *
        ((2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e) =
        ((s : ℤ) ^ e) ^ 2 + ((2 : ℤ) ^ (e - 3)) ^ 2 * ((r₀ : ℤ) ^ e) ^ 2 := by ring
    rw [hlhs, h2eq, hsq1, hsq2]; exact hZ
  have hprod : α * star α = (v : GaussianInt) ^ e := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm, Int.cast_pow, Int.cast_natCast]
  have hcop_α : IsCoprime α (star α) := by
    have hsum : α + star α = ((2 * (s : ℤ) ^ e : ℤ) : GaussianInt) := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_intCast, α]; ring
      · simp only [Zsqrtd.im_add, Zsqrtd.im_star, Zsqrtd.im_intCast, α]; ring
    have hcop_nat : (2 * s ^ e).Coprime (v ^ e) :=
      ((Nat.coprime_two_left.mpr hvO).mul_left (hsv.pow_left e)).pow_right e
    have hcop_int : IsCoprime (2 * (s : ℤ) ^ e) ((v : ℤ) ^ e) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        Nat.isCoprime_iff_coprime.mpr hcop_nat
    obtain ⟨c1, c2, hc⟩ := hcop_int
    have hcG : (c1 : GaussianInt) * ((2 * (s : ℤ) ^ e : ℤ) : GaussianInt) +
        (c2 : GaussianInt) * (v : GaussianInt) ^ e = 1 := by
      have h := congrArg (Int.cast (R := GaussianInt)) hc
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] using h
    rw [← hsum, ← hprod] at hcG
    exact ⟨(c1 : GaussianInt) + (c2 : GaussianInt) * star α, (c1 : GaussianInt),
      by linear_combination hcG⟩
  let _ := IsBezout.toGCDDomain GaussianInt
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hcop_α.isRelPrime) hprod
  obtain ⟨u₀, hu₀⟩ := z1_unit_is_odd_pow (z1_unit_cases u.isUnit) heO
  let w₁ : GaussianInt := w * u₀
  have hw₁_pow : w₁ ^ e = α := by dsimp only [w₁]; rw [mul_pow, hu₀]; exact hu
  set A : ℤ := w₁.re
  set B : ℤ := w₁.im
  have hw₁_eq : w₁ = ⟨A, B⟩ := by apply Zsqrtd.ext <;> rfl
  rw [hw₁_eq] at hw₁_pow
  have hsq : A ^ 2 + B ^ 2 = (v : ℤ) := by
    have hwnorm : (⟨A, B⟩ : GaussianInt).norm ^ e = (v : ℤ) ^ e := by
      rw [← z1_norm_pow, hw₁_pow, hnorm]
    have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) (⟨A, B⟩ : GaussianInt)
    have hnat : (⟨A, B⟩ : GaussianInt).norm.natAbs ^ e = v ^ e := by
      have h1 := congrArg Int.natAbs hwnorm
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
    have habs : (⟨A, B⟩ : GaussianInt).norm.natAbs = v := pow_eq_pow_imp_eq he.ne_zero hnat
    have h1 : (⟨A, B⟩ : GaussianInt).norm = (v : ℤ) := by rw [← Int.natAbs_of_nonneg hnn, habs]
    rw [Zsqrtd.norm_def] at h1; linear_combination h1
  have hAO : Odd A := by
    rcases Int.even_or_odd A with hAE | hAO'
    · exfalso
      obtain ⟨a0, ha0⟩ := hAE
      have hBO : Odd B := by
        rcases Int.even_or_odd B with ⟨b0, hb0⟩ | hBO'
        · exfalso
          have hv2 : (v : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hvO
          have h2 : (v : ℤ) = 2 * (2 * a0 ^ 2 + 2 * b0 ^ 2) := by rw [← hsq, ha0, hb0]; ring
          omega
        · exact hBO'
      obtain ⟨k, hk⟩ := heO
      have hmul : (⟨A, B⟩ : GaussianInt) = ⟨0, 1⟩ * ⟨B, -A⟩ := by
        apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
      have hA_dvd : (2 : ℤ) ∣ ((⟨A, B⟩ : GaussianInt) ^ (2 * k + 1)).re := by
        obtain ⟨R, I, hre, him, _, _⟩ := z1_odd_pow_cofactors hBO (⟨-a0, by omega⟩ : Even (-A)) k
        have hIpow_all : ∀ m : ℕ, ((⟨0, 1⟩ : GaussianInt) ^ (2 * m + 1)) = ⟨0, (-1) ^ m⟩ := by
          intro m
          induction m with
          | zero => apply Zsqrtd.ext <;> simp
          | succ j ih =>
            rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, ih, sq]
            apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
        have hIpow := hIpow_all k
        rw [hmul, mul_pow, hIpow, Zsqrtd.re_mul, hre, him]
        exact ⟨(-1) ^ k * a0 * I, by rw [ha0]; ring⟩
      rw [← hk, hw₁_pow] at hA_dvd
      have hse : ((s : ℤ) ^ e) % 2 = 1 := by
        have h1 : Odd (s ^ e) := Odd.pow hsO
        exact_mod_cast Nat.odd_iff.mp h1
      obtain ⟨q, hq⟩ := hA_dvd; dsimp only [α] at hq; omega
    · exact hAO'
  have hBE : Even B := by
    rcases Int.even_or_odd B with hBE' | ⟨b0, hb0⟩
    · exact hBE'
    · exfalso
      obtain ⟨a0, ha0⟩ := hAO
      have hv2 : (v : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hvO
      have h2 : (v : ℤ) = 2 * (2 * a0 ^ 2 + 2 * a0 + 2 * b0 ^ 2 + 2 * b0 + 1) := by
        rw [← hsq, ha0, hb0]; ring
      omega
  obtain ⟨k, hk⟩ := heO
  obtain ⟨_, I, _, him, _, hIO⟩ := z1_odd_pow_cofactors hAO hBE k
  rw [← hk, hw₁_pow] at him
  dsimp only [α] at him
  have h2_dvd_B : (2 : ℤ) ^ (e - 3) ∣ B := by
    have hnat : 2 ^ (e - 3) ∣ B.natAbs * I.natAbs := by
      rw [← Int.natAbs_mul, ← him]
      exact Int.natCast_dvd.mp (show ((2 ^ (e - 3) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e by
        push_cast; exact dvd_mul_right _ _)
    have hIO_nat : Odd I.natAbs := by
      obtain ⟨j, hj⟩ := hIO
      exact Nat.odd_iff.mpr (by omega)
    have hcop2I : (2 ^ (e - 3)).Coprime I.natAbs := (Nat.coprime_two_left.mpr hIO_nat).pow_left _
    have hBnat : 2 ^ (e - 3) ∣ B.natAbs := hcop2I.dvd_of_dvd_mul_right hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Int.natCast_dvd.mpr hBnat : ((2 ^ (e - 3) : ℕ) : ℤ) ∣ B)
  have hBne : B ≠ 0 := by
    intro h0; rw [h0, zero_mul] at him
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e :=
      mul_pos (pow_pos (by decide) _) (pow_pos (by exact_mod_cast hr₀) _)
    linarith
  exact ⟨A, B, hAO, h2_dvd_B, hBne, hsq, hw₁_pow⟩

private theorem prime_dvd_v_mod4 {e r₀ s v q : ℕ}
    (he5 : 5 ≤ e) (hvO : Odd v) (hsv : s.Coprime v)
    (hpyth : (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e)
    (hq : q.Prime) (hqv : q ∣ v) :
    q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqO : Odd q := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | hO
    · exfalso; have h2v : 2 ∣ v := dvd_trans ⟨k, by omega⟩ hqv
      obtain ⟨j, hj⟩ := hvO; obtain ⟨m, hm⟩ := h2v; omega
    · exact hO
  have hq_not_s : ¬ q ∣ s := by
    intro hqs; have hg := Nat.dvd_gcd hqs hqv; rw [hsv.gcd_eq_one] at hg; exact hq.not_dvd_one hg
  have hsz_ne : (s : ZMod q) ^ e ≠ 0 :=
    pow_ne_zero e (fun h0 => hq_not_s ((ZMod.natCast_eq_zero_iff s q).mp h0))
  have hsum0 : ((s : ZMod q) ^ e) ^ 2 + ((2 : ZMod q) ^ (e - 3) * (r₀ : ZMod q) ^ e) ^ 2 = 0 := by
    have hqv_e : q ∣ v ^ e := dvd_trans hqv (dvd_pow_self v (by omega))
    have hz : ((v ^ e : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqv_e
    have h1 := congrArg (Nat.cast (R := ZMod q)) hpyth
    push_cast at h1
    have hse_sq : ((s : ZMod q) ^ 2) ^ e = ((s : ZMod q) ^ e) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hre_sq : (2 : ZMod q) ^ (2 * e - 6) * ((r₀ : ZMod q) ^ 2) ^ e =
        ((2 : ZMod q) ^ (e - 3) * (r₀ : ZMod q) ^ e) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        show (e - 3) * 2 = 2 * e - 6 by omega, show e * 2 = 2 * e by omega]
    rw [hse_sq, hre_sq] at h1
    rw [h1, ← Nat.cast_pow]; exact hz
  set y : ZMod q := ((2 : ZMod q) ^ (e - 3) * (r₀ : ZMod q) ^ e) * ((s : ZMod q) ^ e)⁻¹
  have hy2 : y ^ 2 = -1 := by
    dsimp only [y]
    rw [mul_pow, inv_pow]
    have h1 : ((2 : ZMod q) ^ (e - 3) * (r₀ : ZMod q) ^ e) ^ 2 = -(((s : ZMod q) ^ e) ^ 2) := by
      linear_combination hsum0
    rw [h1, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hsz_ne)]
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hy2
    have h10 : (1 : ZMod q) = 0 := by linear_combination hy2
    exact one_ne_zero h10
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨k, hk⟩ := hqO; omega
  rcases hq4 with h1 | h3
  · exact h1
  · exfalso
    have hflt : y ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne
    have hq_eq : q - 1 = 2 * ((q - 1) / 2) := by omega
    have hhalf_odd : Odd ((q - 1) / 2) := ⟨(q - 3) / 4, by omega⟩
    rw [hq_eq, pow_mul, hy2, hhalf_odd.neg_pow, one_pow] at hflt
    have h20 : (2 : ZMod q) = 0 := by linear_combination -hflt
    have h2q : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide) h2q
    have := hq.two_le; omega

private theorem mod16_lock {e r₀ s v : ℕ} (heO : Odd e) (he5 : 5 ≤ e)
    (hsO : Odd s) (hv8 : v % 8 = 1)
    (hpyth : (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e) :
    v % 16 = s ^ 2 % 16 := by
  have h16 : 16 ∣ 2 ^ (2 * e - 6) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide]; exact pow_dvd_pow 2 (by omega)
  have hcong : (s ^ 2) ^ e % 16 = v ^ e % 16 := by
    obtain ⟨k, hk⟩ := h16
    have : v ^ e = (s ^ 2) ^ e + 16 * (k * (r₀ ^ 2) ^ e) := by rw [← hpyth, hk]; ring
    omega
  have hpow16 : ∀ x : ℕ, x % 8 = 1 → ∀ m : ℕ, x ^ (2 * m + 1) % 16 = x % 16 := by
    intro x hx m
    have hxsq : x ^ 2 % 16 = 1 := by
      have : x % 16 = 1 ∨ x % 16 = 9 := by omega
      rcases this with h | h <;> rw [Nat.pow_mod, h]
    induction m with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hxsq]
      simp
  have hs8 : s ^ 2 % 8 = 1 := by
    obtain ⟨k, rfl⟩ := hsO
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
    · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
      have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by rw [ht]; ring
      omega
    · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
      have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + 3 * t + 1) + 1 := by rw [ht]; ring
      omega
  obtain ⟨m, rfl⟩ := heO
  rw [← hpow16 v hv8 m, ← hpow16 (s ^ 2) hs8 m, hcong]

-- Cyclotomic quotient helpers (plus sign & minus sign)
private theorem geom_sum_mul_pred (s e : ℕ) (hs : 1 ≤ s) :
    (s - 1) * (∑ k ∈ Finset.range e, s ^ k) + 1 = s ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
    calc s ^ k + (s - 1) * s ^ k
        = ((s - 1) + 1) * s ^ k := by ring
      _ = s * s ^ k := by rw [Nat.sub_add_cancel hs]
      _ = s ^ k * s := mul_comm _ _

private theorem geom_sum_odd {s e : ℕ} (hsO : Odd s) (heO : Odd e) :
    Odd (∑ k ∈ Finset.range e, s ^ k) := by
  have hmod : (∑ k ∈ Finset.range e, s ^ k) % 2 = e % 2 := by
    have h1 : ∀ n : ℕ, (∑ k ∈ Finset.range n, s ^ k) % 2 = n % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have hsj : s ^ j % 2 = 1 := Nat.odd_iff.mp (Odd.pow hsO)
        omega
    exact h1 e
  exact Nat.odd_iff.mpr (by rw [hmod]; exact Nat.odd_iff.mp heO)

private theorem geom_sum_zmod_of_dvd {s e d : ℕ} (hs : 1 ≤ s) (hd : d ∣ s - 1) :
    ((∑ k ∈ Finset.range e, s ^ k : ℕ) : ZMod d) = (e : ZMod d) := by
  have hs1 : ((s - 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (s - 1) d).mpr hd
  have hsz : (s : ZMod d) = 1 := by
    have h := congrArg (Nat.cast (R := ZMod d)) (Nat.sub_add_cancel hs)
    push_cast at h; rw [hs1, zero_add] at h; exact h.symm
  induction e with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.cast_add, ih, Nat.cast_pow, hsz, one_pow]; push_cast; ring

private theorem geom_sum_zmod_e2 {s e : ℕ} (hs : 1 ≤ s) (heO : Odd e) (hd : e ∣ s - 1) :
    ((∑ k ∈ Finset.range e, s ^ k : ℕ) : ZMod (e ^ 2)) = (e : ZMod (e ^ 2)) := by
  obtain ⟨w, hw⟩ := hd
  set t : ZMod (e ^ 2) := ((s - 1 : ℕ) : ZMod (e ^ 2))
  have ht_eq : t = (e : ZMod (e ^ 2)) * (w : ZMod (e ^ 2)) := by
    have h := congrArg (Nat.cast (R := ZMod (e ^ 2))) hw
    dsimp only [t]; simpa only [Nat.cast_mul] using h
  have he2 : ((e : ZMod (e ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have ht2 : t ^ 2 = 0 := by rw [ht_eq, mul_pow, he2, zero_mul]
  have het : (e : ZMod (e ^ 2)) * t = 0 := by rw [ht_eq, ← mul_assoc, ← sq, he2, zero_mul]
  have hsz : (s : ZMod (e ^ 2)) = 1 + t := by
    have h := congrArg (Nat.cast (R := ZMod (e ^ 2))) (Nat.sub_add_cancel hs)
    rw [Nat.cast_add, Nat.cast_one] at h; dsimp only [t]; linear_combination -h
  have hpow : ∀ k : ℕ, (s : ZMod (e ^ 2)) ^ k = 1 + (k : ZMod (e ^ 2)) * t := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (s : ZMod (e ^ 2)) j, ih, hsz]; push_cast; linear_combination (j : ZMod (e ^ 2)) * ht2
  have hsum : ∀ n : ℕ, ((∑ k ∈ Finset.range n, s ^ k : ℕ) : ZMod (e ^ 2)) =
      (n : ZMod (e ^ 2)) + ((n * (n - 1) / 2 : ℕ) : ZMod (e ^ 2)) * t := by
    intro n
    induction n with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, ih, Nat.cast_pow, hpow j]
      have htri : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
        cases j with
        | zero => simp
        | succ m =>
          rw [Nat.add_sub_cancel]
          have hd1 : 2 ∣ (m + 1 + 1) * (m + 1) := by
            rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
            · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
          have hd2 : 2 ∣ (m + 1) * m := by
            rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · exact ⟨(2 * r + 1) * r, by ring⟩
            · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
          have h2 : 2 * ((m + 1 + 1) * (m + 1) / 2) = 2 * ((m + 1) * m / 2 + (m + 1)) := by
            rw [Nat.mul_div_cancel' hd1, mul_add 2, Nat.mul_div_cancel' hd2]; ring
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
      rw [Nat.add_sub_cancel, htri]; push_cast; ring
  rw [hsum e]
  obtain ⟨m, rfl⟩ := heO
  have hdiv : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
    have : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by rw [Nat.add_sub_cancel]; ring
    rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hdiv, Nat.cast_mul]; linear_combination (m : ZMod ((2 * m + 1) ^ 2)) * het

private theorem alt_sum_mul_succ (s m : ℕ) (hs : 1 ≤ s) :
    (s + 1) * (1 + ∑ k ∈ Finset.range m, s ^ (2 * k + 1) * (s - 1)) = s ^ (2 * m + 1) + 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    have h1 : (s + 1) * (s - 1) + 1 = s ^ 2 := by zify [hs]; ring
    have h2 : (s + 1) * (s ^ (2 * k + 1) * (s - 1)) + s ^ (2 * k + 1) = s ^ (2 * k + 1) * s ^ 2 := by
      calc (s + 1) * (s ^ (2 * k + 1) * (s - 1)) + s ^ (2 * k + 1)
          = s ^ (2 * k + 1) * ((s + 1) * (s - 1) + 1) := by ring
        _ = s ^ (2 * k + 1) * s ^ 2 := by rw [h1]
    have h3 : s ^ (2 * (k + 1) + 1) = s ^ (2 * k + 1) * s ^ 2 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    omega

private theorem alt_sum_odd (s m : ℕ) :
    Odd (1 + ∑ k ∈ Finset.range m, s ^ (2 * k + 1) * (s - 1)) := by
  have hev : Even (∑ k ∈ Finset.range m, s ^ (2 * k + 1) * (s - 1)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      apply Even.add ih
      rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact (Even.pow_of_ne_zero ⟨t, ht⟩ (by omega)).mul_right (s - 1)
      · have h2 : Even (s - 1) := ⟨t, by omega⟩
        exact h2.mul_left (s ^ (2 * k + 1))
  obtain ⟨r, hr⟩ := hev; exact ⟨r, by omega⟩

private theorem alt_sum_zmod_of_dvd {s m d : ℕ} (hs : 1 ≤ s) (hd : d ∣ s + 1) :
    ((1 + ∑ k ∈ Finset.range m, s ^ (2 * k + 1) * (s - 1) : ℕ) : ZMod d) = ((2 * m + 1 : ℕ) : ZMod d) := by
  have hs1 : ((s + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (s + 1) d).mpr hd
  have hsz : (s : ZMod d) = -1 := by push_cast at hs1; linear_combination hs1
  have hsm1 : ((s - 1 : ℕ) : ZMod d) = -2 := by
    have h := congrArg (Nat.cast (R := ZMod d)) (Nat.sub_add_cancel hs)
    push_cast at h; rw [hsz] at h; linear_combination h
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, Nat.cast_add, ih, Nat.cast_mul, Nat.cast_pow,
      hsz, hsm1, pow_add, pow_mul, show (-1 : ZMod d) ^ 2 = 1 by ring, one_pow, pow_one]
    push_cast; ring

private theorem alt_sum_zmod_e2 {s m e : ℕ} (hs : 1 ≤ s) (hme : 2 * m + 1 = e) (hd : e ∣ s + 1) :
    ((1 + ∑ k ∈ Finset.range m, s ^ (2 * k + 1) * (s - 1) : ℕ) : ZMod (e ^ 2)) =
      (e : ZMod (e ^ 2)) := by
  obtain ⟨w, hw⟩ := hd
  set t : ZMod (e ^ 2) := (s : ZMod (e ^ 2)) + 1
  have ht_eq : t = (e : ZMod (e ^ 2)) * (w : ZMod (e ^ 2)) := by
    have h := congrArg (Nat.cast (R := ZMod (e ^ 2))) hw
    dsimp only [t]; push_cast at h; exact h
  have he2 : ((e : ZMod (e ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have ht2 : t ^ 2 = 0 := by rw [ht_eq, mul_pow, he2, zero_mul]
  have het : (e : ZMod (e ^ 2)) * t = 0 := by rw [ht_eq, ← mul_assoc, ← sq, he2, zero_mul]
  have hsz : (s : ZMod (e ^ 2)) = t - 1 := by dsimp only [t]; ring
  have hsm1 : ((s - 1 : ℕ) : ZMod (e ^ 2)) = t - 2 := by
    have h := congrArg (Nat.cast (R := ZMod (e ^ 2))) (Nat.sub_add_cancel hs)
    push_cast at h; rw [hsz] at h; linear_combination h
  have hpow : ∀ k : ℕ, (s : ZMod (e ^ 2)) ^ (2 * k + 1) = ((2 * k + 1 : ℕ) : ZMod (e ^ 2)) * t - 1 := by
    intro k
    induction k with
    | zero => simp [hsz]
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, ih, hsz]
      push_cast
      linear_combination (2 * (j : ZMod (e ^ 2)) * t + t - 4 * (j : ZMod (e ^ 2)) - 3) * ht2
  have hsum : ∀ n : ℕ, ((∑ k ∈ Finset.range n, s ^ (2 * k + 1) * (s - 1) : ℕ) : ZMod (e ^ 2)) =
      2 * (n : ZMod (e ^ 2)) - (n : ZMod (e ^ 2)) * (2 * (n : ZMod (e ^ 2)) + 1) * t := by
    intro n
    induction n with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, ih, Nat.cast_mul, Nat.cast_pow, hpow j, hsm1]
      push_cast; linear_combination (2 * (j : ZMod (e ^ 2)) + 1) * ht2
  have hme_z : 2 * (m : ZMod (e ^ 2)) + 1 = (e : ZMod (e ^ 2)) := by
    have h := congrArg (Nat.cast (R := ZMod (e ^ 2))) hme
    push_cast at h; exact h
  rw [Nat.cast_add, Nat.cast_one, hsum m, hme_z]
  linear_combination hme_z - (m : ZMod (e ^ 2)) * het

private theorem prime_dvd_plus_mod_2e {s e b q : ℕ}
    (hs : 1 ≤ s) (he : e.Prime) (heO : Odd e) (hbO : Odd b) (hcop : (s + 1).Coprime b)
    (hQ : q ∣ 1 + ∑ k ∈ Finset.range ((e - 1) / 2), s ^ (2 * k + 1) * (s - 1))
    (hq : q.Prime) (hqb : q ∣ b) :
    q % (2 * e) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqs1 : ¬ q ∣ s + 1 := fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hqb)
  have hme : 2 * ((e - 1) / 2) + 1 = e := by obtain ⟨k, hk⟩ := heO; omega
  have hse : (-(s : ZMod q)) ^ e = 1 := by
    have h1 := alt_sum_mul_succ s ((e - 1) / 2) hs; rw [hme] at h1
    have h2 : q ∣ s ^ e + 1 := h1 ▸ dvd_mul_of_dvd_right hQ (s + 1)
    have hz0 : ((s ^ e + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr h2
    push_cast at hz0; rw [Odd.neg_pow heO]; linear_combination -hz0
  have hne1 : -(s : ZMod q) ≠ 1 := fun h1 => hqs1 <|
    (ZMod.natCast_eq_zero_iff (s + 1) q).mp (by push_cast; linear_combination -h1)
  have hne0 : -(s : ZMod q) ≠ 0 := fun h0 => zero_ne_one (by rw [h0, zero_pow he.ne_zero] at hse; exact hse)
  have hord : orderOf (-(s : ZMod q)) = e := by
    rcases (Nat.dvd_prime he).mp (orderOf_dvd_of_pow_eq_one hse) with h1 | heq
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact heq
  have he_dvd : e ∣ q - 1 := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne0)
  have hqO : Odd q := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | hO
    · exfalso; have h2b : 2 ∣ b := dvd_trans ⟨k, by omega⟩ hqb
      obtain ⟨j, hj⟩ := hbO; obtain ⟨t, ht⟩ := h2b; omega
    · exact hO
  have h2e_dvd : 2 * e ∣ q - 1 :=
    (Nat.coprime_two_left.mpr heO).mul_dvd_of_dvd_of_dvd (by obtain ⟨k, hk⟩ := hqO; exact ⟨k, by omega⟩) he_dvd
  obtain ⟨k, hk⟩ := h2e_dvd
  have hq2 := hq.two_le; have he2 := he.two_le
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk; omega
  rw [show q = 2 * e * k + 1 by omega, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem prime_dvd_minus_mod_2e {s e b q : ℕ}
    (hs : 1 ≤ s) (he : e.Prime) (heO : Odd e) (hbO : Odd b) (hcop : (s - 1).Coprime b)
    (hQ : q ∣ ∑ k ∈ Finset.range e, s ^ k)
    (hq : q.Prime) (hqb : q ∣ b) :
    q % (2 * e) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqs1 : ¬ q ∣ s - 1 := fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hqb)
  have hse : (s : ZMod q) ^ e = 1 := by
    have h1 := geom_sum_mul_pred s e hs
    have h2 : q ∣ (s - 1) * (∑ k ∈ Finset.range e, s ^ k) := dvd_mul_of_dvd_right hQ (s - 1)
    have hz0 : (((s - 1) * (∑ k ∈ Finset.range e, s ^ k) : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr h2
    have h3 := congrArg (Nat.cast (R := ZMod q)) h1
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hz0, zero_add] at h3
    exact h3.symm
  have hne1 : (s : ZMod q) ≠ 1 := by
    intro h1; apply hqs1; apply (ZMod.natCast_eq_zero_iff (s - 1) q).mp
    have hsub := congrArg (Nat.cast (R := ZMod q)) (Nat.sub_add_cancel hs)
    push_cast at hsub; rw [h1] at hsub; linear_combination hsub
  have hne0 : (s : ZMod q) ≠ 0 := fun h0 => zero_ne_one (by rw [h0, zero_pow he.ne_zero] at hse; exact hse)
  have hord : orderOf (s : ZMod q) = e := by
    rcases (Nat.dvd_prime he).mp (orderOf_dvd_of_pow_eq_one hse) with h1 | heq
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact heq
  have he_dvd : e ∣ q - 1 := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne0)
  have hqO : Odd q := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | hO
    · exfalso; have h2b : 2 ∣ b := dvd_trans ⟨k, by omega⟩ hqb
      obtain ⟨j, hj⟩ := hbO; obtain ⟨t, ht⟩ := h2b; omega
    · exact hO
  have h2e_dvd : 2 * e ∣ q - 1 :=
    (Nat.coprime_two_left.mpr heO).mul_dvd_of_dvd_of_dvd (by obtain ⟨k, hk⟩ := hqO; exact ⟨k, by omega⟩) he_dvd
  obtain ⟨k, hk⟩ := h2e_dvd
  have hq2 := hq.two_le; have he2 := he.two_le
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk; omega
  rw [show q = 2 * e * k + 1 by omega, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem plus_descent {e r₀ s : ℕ}
    (he : e.Prime) (heO : Odd e) (he5 : 5 ≤ e) (hr₀ : 0 < r₀) (hs : 0 < s)
    (heq : s ^ e + 1 = 2 ^ (e - 3) * r₀ ^ e) :
    ∃ a b : ℕ, 0 < a ∧ 2 * e + 1 ≤ b ∧ b ≤ r₀ ∧ 2 ^ (e - 3) - 1 ≤ s ∧
      Odd b ∧ ¬ e ∣ b ∧ a.Coprime b ∧
      (∀ q : ℕ, q.Prime → q ∣ b → q % (2 * e) = 1) ∧
      ((a * b = r₀ ∧ s + 1 = 2 ^ (e - 3) * a ^ e ∧
        1 + (∑ k ∈ Finset.range ((e - 1) / 2), s ^ (2 * k + 1) * (s - 1)) = b ^ e) ∨
       (e * a * b = r₀ ∧ s + 1 = 2 ^ (e - 3) * e ^ (e - 1) * a ^ e ∧
        1 + (∑ k ∈ Finset.range ((e - 1) / 2), s ^ (2 * k + 1) * (s - 1)) = e * b ^ e)) := by
  set m := (e - 1) / 2
  have hme : 2 * m + 1 = e := by obtain ⟨k, hk⟩ := heO; omega
  set Q := 1 + ∑ k ∈ Finset.range m, s ^ (2 * k + 1) * (s - 1)
  have hmul : (s + 1) * Q = 2 ^ (e - 3) * r₀ ^ e := by
    have h := alt_sum_mul_succ s m hs; rw [hme] at h; dsimp only [Q]; rw [h, heq]
  have hQO : Odd Q := alt_sum_odd s m
  have h2_dvd : 2 ^ (e - 3) ∣ s + 1 :=
    ((Nat.coprime_two_left.mpr hQO).pow_left (e - 3)).dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right _ _)
  obtain ⟨U, hU⟩ := h2_dvd
  have hUQ : U * Q = r₀ ^ e :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (e - 3)) (by rw [← mul_assoc, ← hU, hmul])
  have hgcd : Nat.gcd (s + 1) Q ∣ e := by
    set d := Nat.gcd (s + 1) Q
    have hQz : (Q : ZMod d) = (e : ZMod d) := by
      have := alt_sum_zmod_of_dvd (m := m) hs (Nat.gcd_dvd_left (s + 1) Q)
      rwa [hme] at this
    have hQ0 : (Q : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff Q d).mpr (Nat.gcd_dvd_right _ _)
    rw [hQ0] at hQz; exact (ZMod.natCast_eq_zero_iff e d).mp hQz.symm
  have hs_low : 2 ^ (e - 3) - 1 ≤ s := by
    have hUpos : 0 < U := by
      by_contra h0
      have hU0 : U = 0 := by omega
      rw [hU0, zero_mul] at hUQ
      have := pow_pos hr₀ e; omega
    have : 2 ^ (e - 3) ≤ 2 ^ (e - 3) * U := Nat.le_mul_of_pos_right _ hUpos
    omega
  have hQ_gt_s : s < Q := by
    have h2e4 : 4 ≤ 2 ^ (e - 3) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h0mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => s ^ (2 * k + 1) * (s - 1))
      (fun _ _ => Nat.zero_le _) h0mem
    simp only [mul_zero, zero_add, pow_one] at hle
    have : s ≤ s * (s - 1) := Nat.le_mul_of_pos_right s (by omega)
    omega
  by_cases hes : e ∣ s + 1
  · have heQ : e ∣ Q := by
      have hQz : (Q : ZMod e) = (e : ZMod e) := by
        have := alt_sum_zmod_of_dvd (m := m) hs hes; rwa [hme] at this
      apply (ZMod.natCast_eq_zero_iff Q e).mp
      rw [hQz]; exact (ZMod.natCast_eq_zero_iff e e).mpr (dvd_refl e)
    have hne2Q : ¬ e ^ 2 ∣ Q := by
      intro h2
      have hQz : (Q : ZMod (e ^ 2)) = (e : ZMod (e ^ 2)) := alt_sum_zmod_e2 hs hme hes
      have h0 : (Q : ZMod (e ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff Q (e ^ 2)).mpr h2
      rw [h0] at hQz
      have hle := Nat.le_of_dvd he.pos ((ZMod.natCast_eq_zero_iff e (e ^ 2)).mp hQz.symm)
      have := he.two_le; nlinarith
    obtain ⟨Q', hQ'⟩ := heQ
    have hneQ' : ¬ e ∣ Q' := fun h => hne2Q (by obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [hQ', hk]; ring⟩)
    have her : e ∣ r₀ := he.dvd_of_dvd_pow (hUQ ▸ dvd_mul_of_dvd_right (hQ' ▸ dvd_mul_right e Q') U)
    obtain ⟨r1, hr1⟩ := her
    have hUQ'_eq : U * Q' = e ^ (e - 1) * r1 ^ e := by
      have h1 : e * (U * Q') = e * (e ^ (e - 1) * r1 ^ e) := by
        calc e * (U * Q') = U * (e * Q') := by ring
          _ = r₀ ^ e := by rw [← hQ', hUQ]
          _ = e ^ e * r1 ^ e := by rw [hr1, mul_pow]
          _ = e * (e ^ (e - 1) * r1 ^ e) := by
              have he_pow : e ^ e = e * e ^ (e - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)]
              rw [he_pow]; ring
      exact Nat.eq_of_mul_eq_mul_left he.pos h1
    have he_dvd_U : e ^ (e - 1) ∣ U :=
      ((he.coprime_iff_not_dvd.mpr hneQ').pow_left (e - 1)).dvd_of_dvd_mul_right
        (hUQ'_eq ▸ dvd_mul_right _ _)
    obtain ⟨U', hU'⟩ := he_dvd_U
    have hU'Q' : U' * Q' = r1 ^ e :=
      Nat.eq_of_mul_eq_mul_left (pow_pos he.pos _) (by rw [← mul_assoc, ← hU', hUQ'_eq])
    have hcop_U'Q' : U'.Coprime Q' := by
      apply Nat.coprime_of_dvd
      intro q hq hqU hqQ'
      have hqd : q ∣ Nat.gcd (s + 1) Q :=
        Nat.dvd_gcd (hU ▸ dvd_mul_of_dvd_right (hU' ▸ dvd_mul_of_dvd_right hqU _) _)
          (hQ' ▸ dvd_mul_of_dvd_right hqQ' _)
      have hqe : q = e := (Nat.prime_dvd_prime_iff_eq hq he).mp (dvd_trans hqd hgcd)
      subst hqe; exact hneQ' hqQ'
    obtain ⟨a, b, hU'_a, hQ'_b⟩ := coprime_mul_eq_pow_both hcop_U'Q' hU'Q'
    have hs1_eq : s + 1 = 2 ^ (e - 3) * e ^ (e - 1) * a ^ e := by rw [hU, hU', hU'_a]; ring
    have hQ_eq : Q = e * b ^ e := by rw [hQ', hQ'_b]
    have hab_r : e * a * b = r₀ := by
      have hab : a * b = r1 := pow_eq_pow_imp_eq he.ne_zero (by rw [mul_pow, ← hU'_a, ← hQ'_b, hU'Q'])
      rw [hr1, ← hab]; ring
    have ha0 : 0 < a := by
      by_contra h0; have : a = 0 := by omega
      rw [this, zero_pow he.ne_zero, mul_zero] at hs1_eq; omega
    have hbO : Odd b := by
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | hO
      · exfalso; have h2Q : 2 ∣ Q := hQ_eq ▸ dvd_mul_of_dvd_right (dvd_pow ⟨k, by omega⟩ he.ne_zero) e
        obtain ⟨j, hj⟩ := hQO; obtain ⟨t, ht⟩ := h2Q; omega
      · exact hO
    have hneb : ¬ e ∣ b := fun h => hneQ' (hQ'_b ▸ dvd_pow h he.ne_zero)
    have hcop_ab : a.Coprime b := by
      apply Nat.coprime_of_dvd
      intro q hq hqa hqb
      have hg := Nat.dvd_gcd (hU'_a ▸ dvd_pow hqa he.ne_zero) (hQ'_b ▸ dvd_pow hqb he.ne_zero)
      rw [hcop_U'Q'.gcd_eq_one] at hg; exact hq.not_dvd_one hg
    have hcop_s1b : (s + 1).Coprime b := by
      rw [hs1_eq]
      exact (((Nat.coprime_two_left.mpr hbO).pow_left _).mul_left
        ((he.coprime_iff_not_dvd.mpr hneb).pow_left _)).mul_left (hcop_ab.pow_left _)
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % (2 * e) = 1 := fun q hq hqb =>
      prime_dvd_plus_mod_2e hs he heO hbO hcop_s1b
        (show q ∣ Q from hQ_eq ▸ dvd_mul_of_dvd_right (dvd_trans hqb (dvd_pow_self b he.ne_zero)) e) hq hqb
    have hb_gt1 : 1 < b := by
      by_contra hle
      have hb1 : b = 1 := by
        have : b ≠ 0 := fun h0 => by
          rw [h0, zero_pow he.ne_zero, mul_zero] at hQ_eq; obtain ⟨j, hj⟩ := hQO; omega
        omega
      rw [hb1, one_pow, mul_one] at hQ_eq
      have he_le : e ^ 2 ≤ e ^ (e - 1) := Nat.pow_le_pow_right he.one_le (by omega)
      have ha1 : 1 ≤ a ^ e := Nat.one_le_pow e a ha0
      have h2pos : 1 ≤ 2 ^ (e - 3) := Nat.one_le_pow _ _ (by decide)
      have hs_big : e ^ 2 ≤ s + 1 := by
        rw [hs1_eq]
        calc e ^ 2 ≤ e ^ (e - 1) := he_le
          _ = 1 * e ^ (e - 1) * 1 := by ring
          _ ≤ 2 ^ (e - 3) * e ^ (e - 1) * a ^ e := by gcongr
      nlinarith
    have hb_low : 2 * e + 1 ≤ b := by
      obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
      have hqm := hb_primes q hq hqb
      have hq_le : q ≤ b := Nat.le_of_dvd (by omega) hqb
      have hq2 := hq.two_le
      have hq_ge : 2 * e + 1 ≤ q := by
        by_contra hlt
        have hne : q ≠ 2 * e := fun h => by rw [h, Nat.mod_self] at hqm; omega
        have := Nat.mod_eq_of_lt (show q < 2 * e by omega); omega
      omega
    have hb_le_r : b ≤ r₀ := by
      have : 1 ≤ e * a := Nat.mul_pos he.pos ha0
      rw [← hab_r]; exact Nat.le_mul_of_pos_left b this
    exact ⟨a, b, ha0, hb_low, hb_le_r, hs_low, hbO, hneb, hcop_ab, hb_primes,
      Or.inr ⟨hab_r, hs1_eq, hQ_eq⟩⟩
  · have hcop_UQ : U.Coprime Q := by
      apply Nat.coprime_of_dvd
      intro q hq hqU hqQ
      have hqd : q ∣ Nat.gcd (s + 1) Q := Nat.dvd_gcd (hU ▸ dvd_mul_of_dvd_right hqU _) hqQ
      have hqe : q = e := (Nat.prime_dvd_prime_iff_eq hq he).mp (dvd_trans hqd hgcd)
      subst hqe; exact hes (hU ▸ dvd_mul_of_dvd_right hqU _)
    obtain ⟨a, b, hU_a, hQ_b⟩ := coprime_mul_eq_pow_both hcop_UQ hUQ
    have hs1_eq : s + 1 = 2 ^ (e - 3) * a ^ e := by rw [hU, hU_a]
    have hab_r : a * b = r₀ := pow_eq_pow_imp_eq he.ne_zero (by rw [mul_pow, ← hU_a, ← hQ_b, hUQ])
    have ha0 : 0 < a := by
      by_contra h0; have : a = 0 := by omega
      rw [this, zero_pow he.ne_zero, mul_zero] at hs1_eq; omega
    have hbO : Odd b := by
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | hO
      · exfalso; have h2Q : 2 ∣ Q := hQ_b ▸ dvd_pow ⟨k, by omega⟩ he.ne_zero
        obtain ⟨j, hj⟩ := hQO; obtain ⟨t, ht⟩ := h2Q; omega
      · exact hO
    have hneb : ¬ e ∣ b := by
      intro heb
      have heQ : e ∣ Q := hQ_b ▸ dvd_pow heb he.ne_zero
      have h1 := alt_sum_mul_succ s m hs; rw [hme] at h1
      have hese : e ∣ s ^ e + 1 := h1 ▸ dvd_mul_of_dvd_right heQ (s + 1)
      have : Fact e.Prime := ⟨he⟩
      have hse_z : ((s ^ e + 1 : ℕ) : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff _ e).mpr hese
      push_cast at hse_z
      rw [ZMod.pow_card] at hse_z
      exact hes ((ZMod.natCast_eq_zero_iff (s + 1) e).mp (by push_cast; exact hse_z))
    have hcop_ab : a.Coprime b := by
      apply Nat.coprime_of_dvd
      intro q hq hqa hqb
      have hg := Nat.dvd_gcd (hU_a ▸ dvd_pow hqa he.ne_zero) (hQ_b ▸ dvd_pow hqb he.ne_zero)
      rw [hcop_UQ.gcd_eq_one] at hg; exact hq.not_dvd_one hg
    have hcop_s1b : (s + 1).Coprime b := by
      rw [hs1_eq]
      exact ((Nat.coprime_two_left.mpr hbO).pow_left _).mul_left (hcop_ab.pow_left _)
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % (2 * e) = 1 := fun q hq hqb =>
      prime_dvd_plus_mod_2e hs he heO hbO hcop_s1b
        (show q ∣ Q from hQ_b ▸ dvd_trans hqb (dvd_pow_self b he.ne_zero)) hq hqb
    have hb_gt1 : 1 < b := by
      by_contra hle
      have hb1 : b = 1 := by
        have : b ≠ 0 := fun h0 => by
          rw [h0, zero_pow he.ne_zero] at hQ_b; obtain ⟨j, hj⟩ := hQO; omega
        omega
      rw [hb1, one_pow] at hQ_b; omega
    have hb_low : 2 * e + 1 ≤ b := by
      obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
      have hqm := hb_primes q hq hqb
      have hq_le : q ≤ b := Nat.le_of_dvd (by omega) hqb
      have hq2 := hq.two_le
      have hq_ge : 2 * e + 1 ≤ q := by
        by_contra hlt
        have hne : q ≠ 2 * e := fun h => by rw [h, Nat.mod_self] at hqm; omega
        have := Nat.mod_eq_of_lt (show q < 2 * e by omega); omega
      omega
    have hb_le_r : b ≤ r₀ := by rw [← hab_r]; exact Nat.le_mul_of_pos_left b ha0
    exact ⟨a, b, ha0, hb_low, hb_le_r, hs_low, hbO, hneb, hcop_ab, hb_primes,
      Or.inl ⟨hab_r, hs1_eq, hQ_b⟩⟩

private theorem minus_descent {e r₀ s : ℕ}
    (he : e.Prime) (heO : Odd e) (he5 : 5 ≤ e) (hr₀ : 0 < r₀) (hs : 0 < s) (hsO : Odd s)
    (heq : 2 ^ (e - 3) * r₀ ^ e + 1 = s ^ e) :
    ∃ a b : ℕ, 0 < a ∧ 2 * e + 1 ≤ b ∧ b ≤ r₀ ∧ 2 ^ (e - 3) + 1 ≤ s ∧
      Odd b ∧ ¬ e ∣ b ∧ a.Coprime b ∧
      (∀ q : ℕ, q.Prime → q ∣ b → q % (2 * e) = 1) ∧
      ((a * b = r₀ ∧ s - 1 = 2 ^ (e - 3) * a ^ e ∧ (∑ k ∈ Finset.range e, s ^ k) = b ^ e) ∨
       (e * a * b = r₀ ∧ s - 1 = 2 ^ (e - 3) * e ^ (e - 1) * a ^ e ∧
        (∑ k ∈ Finset.range e, s ^ k) = e * b ^ e)) := by
  set Q := ∑ k ∈ Finset.range e, s ^ k
  have hmul : (s - 1) * Q = 2 ^ (e - 3) * r₀ ^ e := by
    have h := geom_sum_mul_pred s e hs; dsimp only [Q]; omega
  have hQO : Odd Q := geom_sum_odd hsO heO
  have h2_dvd : 2 ^ (e - 3) ∣ s - 1 :=
    ((Nat.coprime_two_left.mpr hQO).pow_left (e - 3)).dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right _ _)
  obtain ⟨U, hU⟩ := h2_dvd
  have hUQ : U * Q = r₀ ^ e :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (e - 3)) (by rw [← mul_assoc, ← hU, hmul])
  have hgcd : Nat.gcd (s - 1) Q ∣ e := by
    set d := Nat.gcd (s - 1) Q
    have hQz : (Q : ZMod d) = (e : ZMod d) := geom_sum_zmod_of_dvd hs (Nat.gcd_dvd_left _ _)
    have hQ0 : (Q : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff Q d).mpr (Nat.gcd_dvd_right _ _)
    rw [hQ0] at hQz; exact (ZMod.natCast_eq_zero_iff e d).mp hQz.symm
  have hs_low : 2 ^ (e - 3) + 1 ≤ s := by
    have hUpos : 0 < U := by
      by_contra h0
      have hU0 : U = 0 := by omega
      rw [hU0, zero_mul] at hUQ
      have := pow_pos hr₀ e; omega
    have : 2 ^ (e - 3) ≤ 2 ^ (e - 3) * U := Nat.le_mul_of_pos_right _ hUpos
    omega
  have hQ_gt_s : s < Q := by
    have h01 : 1 + s ≤ Q := by
      have hsub : Finset.range 2 ⊆ Finset.range e := Finset.range_mono (by omega)
      have hle := Finset.sum_le_sum_of_subset (f := fun k => s ^ k) hsub
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hle
      exact hle
    omega
  by_cases hes : e ∣ s - 1
  · have heQ : e ∣ Q := by
      have hQz : (Q : ZMod e) = (e : ZMod e) := geom_sum_zmod_of_dvd hs hes
      apply (ZMod.natCast_eq_zero_iff Q e).mp
      rw [hQz]; exact (ZMod.natCast_eq_zero_iff e e).mpr (dvd_refl e)
    have hne2Q : ¬ e ^ 2 ∣ Q := by
      intro h2
      have hQz : (Q : ZMod (e ^ 2)) = (e : ZMod (e ^ 2)) := geom_sum_zmod_e2 hs heO hes
      have h0 : (Q : ZMod (e ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff Q (e ^ 2)).mpr h2
      rw [h0] at hQz
      have hle := Nat.le_of_dvd he.pos ((ZMod.natCast_eq_zero_iff e (e ^ 2)).mp hQz.symm)
      have := he.two_le; nlinarith
    obtain ⟨Q', hQ'⟩ := heQ
    have hneQ' : ¬ e ∣ Q' := fun h => hne2Q (by obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [hQ', hk]; ring⟩)
    have her : e ∣ r₀ := he.dvd_of_dvd_pow (hUQ ▸ dvd_mul_of_dvd_right (hQ' ▸ dvd_mul_right e Q') U)
    obtain ⟨r1, hr1⟩ := her
    have hUQ'_eq : U * Q' = e ^ (e - 1) * r1 ^ e := by
      have h1 : e * (U * Q') = e * (e ^ (e - 1) * r1 ^ e) := by
        calc e * (U * Q') = U * (e * Q') := by ring
          _ = r₀ ^ e := by rw [← hQ', hUQ]
          _ = e ^ e * r1 ^ e := by rw [hr1, mul_pow]
          _ = e * (e ^ (e - 1) * r1 ^ e) := by
              have he_pow : e ^ e = e * e ^ (e - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)]
              rw [he_pow]; ring
      exact Nat.eq_of_mul_eq_mul_left he.pos h1
    have he_dvd_U : e ^ (e - 1) ∣ U :=
      ((he.coprime_iff_not_dvd.mpr hneQ').pow_left (e - 1)).dvd_of_dvd_mul_right
        (hUQ'_eq ▸ dvd_mul_right _ _)
    obtain ⟨U', hU'⟩ := he_dvd_U
    have hU'Q' : U' * Q' = r1 ^ e :=
      Nat.eq_of_mul_eq_mul_left (pow_pos he.pos _) (by rw [← mul_assoc, ← hU', hUQ'_eq])
    have hcop_U'Q' : U'.Coprime Q' := by
      apply Nat.coprime_of_dvd
      intro q hq hqU hqQ'
      have hqd : q ∣ Nat.gcd (s - 1) Q :=
        Nat.dvd_gcd (hU ▸ dvd_mul_of_dvd_right (hU' ▸ dvd_mul_of_dvd_right hqU _) _)
          (hQ' ▸ dvd_mul_of_dvd_right hqQ' _)
      have hqe : q = e := (Nat.prime_dvd_prime_iff_eq hq he).mp (dvd_trans hqd hgcd)
      subst hqe; exact hneQ' hqQ'
    obtain ⟨a, b, hU'_a, hQ'_b⟩ := coprime_mul_eq_pow_both hcop_U'Q' hU'Q'
    have hs1_eq : s - 1 = 2 ^ (e - 3) * e ^ (e - 1) * a ^ e := by rw [hU, hU', hU'_a]; ring
    have hQ_eq : Q = e * b ^ e := by rw [hQ', hQ'_b]
    have hab_r : e * a * b = r₀ := by
      have hab : a * b = r1 := pow_eq_pow_imp_eq he.ne_zero (by rw [mul_pow, ← hU'_a, ← hQ'_b, hU'Q'])
      rw [hr1, ← hab]; ring
    have ha0 : 0 < a := by
      by_contra h0; have : a = 0 := by omega
      rw [this, zero_pow he.ne_zero, mul_zero] at hs1_eq
      have h4 : 4 ≤ 2 ^ (e - 3) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hbO : Odd b := by
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | hO
      · exfalso; have h2Q : 2 ∣ Q := hQ_eq ▸ dvd_mul_of_dvd_right (dvd_pow ⟨k, by omega⟩ he.ne_zero) e
        obtain ⟨j, hj⟩ := hQO; obtain ⟨t, ht⟩ := h2Q; omega
      · exact hO
    have hneb : ¬ e ∣ b := fun h => hneQ' (hQ'_b ▸ dvd_pow h he.ne_zero)
    have hcop_ab : a.Coprime b := by
      apply Nat.coprime_of_dvd
      intro q hq hqa hqb
      have hg := Nat.dvd_gcd (hU'_a ▸ dvd_pow hqa he.ne_zero) (hQ'_b ▸ dvd_pow hqb he.ne_zero)
      rw [hcop_U'Q'.gcd_eq_one] at hg; exact hq.not_dvd_one hg
    have hcop_s1b : (s - 1).Coprime b := by
      rw [hs1_eq]
      exact (((Nat.coprime_two_left.mpr hbO).pow_left _).mul_left
        ((he.coprime_iff_not_dvd.mpr hneb).pow_left _)).mul_left (hcop_ab.pow_left _)
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % (2 * e) = 1 := fun q hq hqb =>
      prime_dvd_minus_mod_2e hs he heO hbO hcop_s1b
        (show q ∣ Q from hQ_eq ▸ dvd_mul_of_dvd_right (dvd_trans hqb (dvd_pow_self b he.ne_zero)) e) hq hqb
    have hb_gt1 : 1 < b := by
      by_contra hle
      have hb1 : b = 1 := by
        have : b ≠ 0 := fun h0 => by
          rw [h0, zero_pow he.ne_zero, mul_zero] at hQ_eq; obtain ⟨j, hj⟩ := hQO; omega
        omega
      rw [hb1, one_pow, mul_one] at hQ_eq
      have he_le : e ^ 2 ≤ e ^ (e - 1) := Nat.pow_le_pow_right he.one_le (by omega)
      have ha1 : 1 ≤ a ^ e := Nat.one_le_pow e a ha0
      have h2pos : 1 ≤ 2 ^ (e - 3) := Nat.one_le_pow _ _ (by decide)
      have hs_big : e ^ 2 ≤ s - 1 := by
        rw [hs1_eq]
        calc e ^ 2 ≤ e ^ (e - 1) := he_le
          _ = 1 * e ^ (e - 1) * 1 := by ring
          _ ≤ 2 ^ (e - 3) * e ^ (e - 1) * a ^ e := by gcongr
      have hs_big' : e ^ 2 ≤ s := by omega
      nlinarith
    have hb_low : 2 * e + 1 ≤ b := by
      obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
      have hqm := hb_primes q hq hqb
      have hq_le : q ≤ b := Nat.le_of_dvd (by omega) hqb
      have hq2 := hq.two_le
      have hq_ge : 2 * e + 1 ≤ q := by
        by_contra hlt
        have hne : q ≠ 2 * e := fun h => by rw [h, Nat.mod_self] at hqm; omega
        have := Nat.mod_eq_of_lt (show q < 2 * e by omega); omega
      omega
    have hb_le_r : b ≤ r₀ := by
      have : 1 ≤ e * a := Nat.mul_pos he.pos ha0
      rw [← hab_r]; exact Nat.le_mul_of_pos_left b this
    exact ⟨a, b, ha0, hb_low, hb_le_r, hs_low, hbO, hneb, hcop_ab, hb_primes,
      Or.inr ⟨hab_r, hs1_eq, hQ_eq⟩⟩
  · have hcop_UQ : U.Coprime Q := by
      apply Nat.coprime_of_dvd
      intro q hq hqU hqQ
      have hqd : q ∣ Nat.gcd (s - 1) Q := Nat.dvd_gcd (hU ▸ dvd_mul_of_dvd_right hqU _) hqQ
      have hqe : q = e := (Nat.prime_dvd_prime_iff_eq hq he).mp (dvd_trans hqd hgcd)
      subst hqe; exact hes (hU ▸ dvd_mul_of_dvd_right hqU _)
    obtain ⟨a, b, hU_a, hQ_b⟩ := coprime_mul_eq_pow_both hcop_UQ hUQ
    have hs1_eq : s - 1 = 2 ^ (e - 3) * a ^ e := by rw [hU, hU_a]
    have hab_r : a * b = r₀ := pow_eq_pow_imp_eq he.ne_zero (by rw [mul_pow, ← hU_a, ← hQ_b, hUQ])
    have ha0 : 0 < a := by
      by_contra h0; have : a = 0 := by omega
      rw [this, zero_pow he.ne_zero, mul_zero] at hs1_eq
      have h4 : 4 ≤ 2 ^ (e - 3) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hbO : Odd b := by
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | hO
      · exfalso; have h2Q : 2 ∣ Q := hQ_b ▸ dvd_pow ⟨k, by omega⟩ he.ne_zero
        obtain ⟨j, hj⟩ := hQO; obtain ⟨t, ht⟩ := h2Q; omega
      · exact hO
    have hneb : ¬ e ∣ b := by
      intro heb
      have heQ : e ∣ Q := hQ_b ▸ dvd_pow heb he.ne_zero
      have h1 := geom_sum_mul_pred s e hs
      have h2 : e ∣ (s - 1) * Q := dvd_mul_of_dvd_right heQ (s - 1)
      have : Fact e.Prime := ⟨he⟩
      have hz0 : (((s - 1) * Q : ℕ) : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff _ e).mpr h2
      have h3 := congrArg (Nat.cast (R := ZMod e)) h1
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hz0, zero_add, ZMod.pow_card] at h3
      have hsub := congrArg (Nat.cast (R := ZMod e)) (Nat.sub_add_cancel hs)
      push_cast at hsub; rw [← h3] at hsub
      exact hes ((ZMod.natCast_eq_zero_iff (s - 1) e).mp (by linear_combination hsub))
    have hcop_ab : a.Coprime b := by
      apply Nat.coprime_of_dvd
      intro q hq hqa hqb
      have hg := Nat.dvd_gcd (hU_a ▸ dvd_pow hqa he.ne_zero) (hQ_b ▸ dvd_pow hqb he.ne_zero)
      rw [hcop_UQ.gcd_eq_one] at hg; exact hq.not_dvd_one hg
    have hcop_s1b : (s - 1).Coprime b := by
      rw [hs1_eq]
      exact ((Nat.coprime_two_left.mpr hbO).pow_left _).mul_left (hcop_ab.pow_left _)
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → q % (2 * e) = 1 := fun q hq hqb =>
      prime_dvd_minus_mod_2e hs he heO hbO hcop_s1b
        (show q ∣ Q from hQ_b ▸ dvd_trans hqb (dvd_pow_self b he.ne_zero)) hq hqb
    have hb_gt1 : 1 < b := by
      by_contra hle
      have hb1 : b = 1 := by
        have : b ≠ 0 := fun h0 => by
          rw [h0, zero_pow he.ne_zero] at hQ_b; obtain ⟨j, hj⟩ := hQO; omega
        omega
      rw [hb1, one_pow] at hQ_b; omega
    have hb_low : 2 * e + 1 ≤ b := by
      obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
      have hqm := hb_primes q hq hqb
      have hq_le : q ≤ b := Nat.le_of_dvd (by omega) hqb
      have hq2 := hq.two_le
      have hq_ge : 2 * e + 1 ≤ q := by
        by_contra hlt
        have hne : q ≠ 2 * e := fun h => by rw [h, Nat.mod_self] at hqm; omega
        have := Nat.mod_eq_of_lt (show q < 2 * e by omega); omega
      omega
    have hb_le_r : b ≤ r₀ := by rw [← hab_r]; exact Nat.le_mul_of_pos_left b ha0
    exact ⟨a, b, ha0, hb_low, hb_le_r, hs_low, hbO, hneb, hcop_ab, hb_primes,
      Or.inl ⟨hab_r, hs1_eq, hQ_b⟩⟩

private theorem branch_e5 (hH1 : H1)
    {r₀ s v : ℕ} (hr₀ : 0 < r₀) (hs : 0 < s) (hsO : Odd s) (hvO : Odd v) (hv8 : v % 8 = 1)
    (h2rs : (2 * r₀).Coprime s) (hsv : s.Coprime v) (hrv : r₀.Coprime v)
    (hadj : s ^ 5 + 1 = 4 * r₀ ^ 5 ∨ 4 * r₀ ^ 5 + 1 = s ^ 5)
    (hpyth : (s ^ 2) ^ 5 + 16 * (r₀ ^ 2) ^ 5 = v ^ 5) :
    False := by
  have he5 : Nat.Prime 5 := by decide
  have he5O : Odd 5 := ⟨2, rfl⟩
  have hpyth' : (s ^ 2) ^ 5 + 2 ^ (2 * 5 - 6) * (r₀ ^ 2) ^ 5 = v ^ 5 := by
    rw [show 2 ^ (2 * 5 - 6) = 16 by decide]; exact hpyth
  have hv_mod16 : v % 16 = s ^ 2 % 16 := mod16_lock he5O (by omega) hsO hv8 hpyth'
  have hv_primes : ∀ q : ℕ, q.Prime → q ∣ v → q % 4 = 1 := fun q hq hqv =>
    prime_dvd_v_mod4 (e := 5) (by omega) hvO hsv hpyth' hq hqv
  obtain ⟨A, B, hAO, h4B, hBne, hABv, hGpow⟩ :=
    gaussian_descent he5 he5O (by omega) hr₀ hsO hvO hsv hpyth'
  rw [show (2 : ℤ) ^ (5 - 3) = 4 by decide] at h4B hGpow
  have hs2_lt_v : s ^ 2 < v := by
    by_contra hge
    have hle : v ^ 5 ≤ (s ^ 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have hpos : 0 < 16 * (r₀ ^ 2) ^ 5 := by positivity
    omega
  rcases hadj with hplus | hminus
  · have hplus' : s ^ 5 + 1 = 2 ^ (5 - 3) * r₀ ^ 5 := by
      rw [show 2 ^ (5 - 3) = 4 by decide]; exact hplus
    obtain ⟨a, b, ha0, hb11, hb_le_r, _, hbO, hneb, hcop_ab, hb_primes, hfac⟩ :=
      plus_descent he5 he5O (by omega) hr₀ hs hplus'
    have hsum2 : 1 + ∑ k ∈ Finset.range ((5 - 1) / 2), s ^ (2 * k + 1) * (s - 1) =
        1 + s * (s - 1) + s ^ 3 * (s - 1) := by
      rw [show (5 - 1) / 2 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, show 2 * 0 + 1 = 1 by decide, show 2 * 1 + 1 = 3 by decide,
        pow_one, zero_add, ← add_assoc]
    have hs127 : 127 ≤ s := by
      rcases hfac with ⟨_, hs1, hQb⟩ | ⟨_, hs1, _⟩
      · rw [show 2 ^ (5 - 3) = 4 by decide] at hs1
        have ha2 : 2 ≤ a := by
          by_contra hlt
          have ha1 : a = 1 := by omega
          rw [ha1, one_pow, mul_one] at hs1
          have hs3 : s = 3 := by omega
          rw [hsum2, hs3] at hQb
          have hb61 : b ^ 5 = 61 := by norm_num at hQb; exact hQb.symm
          have h1 : b ≤ 2 := by
            by_contra h3
            have h243 : 243 ≤ b ^ 5 := by
              rw [show (243 : ℕ) = 3 ^ 5 by decide]; exact Nat.pow_le_pow_left (by omega) 5
            omega
          have h32 : b ^ 5 ≤ 32 := by
            rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact Nat.pow_le_pow_left h1 5
          omega
        have h32 : 32 ≤ a ^ 5 := by
          rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact Nat.pow_le_pow_left ha2 5
        omega
      · have ha1 : 1 ≤ a ^ 5 := Nat.one_le_pow 5 a ha0
        rw [show 2 ^ (5 - 3) * 5 ^ (5 - 1) = 2500 by decide] at hs1
        omega
    have hv_big : 16130 ≤ v := by nlinarith
    have hfac' : (a * b = r₀ ∧ s + 1 = 4 * a ^ 5 ∧ 1 + s * (s - 1) + s ^ 3 * (s - 1) = b ^ 5) ∨
        (5 * a * b = r₀ ∧ s + 1 = 2500 * a ^ 5 ∧ 1 + s * (s - 1) + s ^ 3 * (s - 1) = 5 * b ^ 5) := by
      rcases hfac with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, by rw [show 2 ^ (5 - 3) = 4 by decide] at h2; exact h2, by rw [← hsum2]; exact h3⟩
      · exact Or.inr ⟨h1, by rw [show 2 ^ (5 - 3) * 5 ^ (5 - 1) = 2500 by decide] at h2; exact h2,
          by rw [← hsum2]; exact h3⟩
    exact hH1 r₀ s v a b A B (by omega) hs127 hv_big hsO hvO hv8 hv_mod16 h2rs hsv hrv hv_primes
      ha0 hb11 hbO hneb hcop_ab hb_primes (Or.inl ⟨hplus, hfac'⟩) hAO h4B hBne hABv hGpow hpyth
  · have hminus' : 2 ^ (5 - 3) * r₀ ^ 5 + 1 = s ^ 5 := by
      rw [show 2 ^ (5 - 3) = 4 by decide]; exact hminus
    obtain ⟨a, b, ha0, hb11, hb_le_r, _, hbO, hneb, hcop_ab, hb_primes, hfac⟩ :=
      minus_descent he5 he5O (by omega) hr₀ hs hsO hminus'
    have hs127 : 127 ≤ s := by
      rcases hfac with ⟨_, hs1, hQb⟩ | ⟨_, hs1, _⟩
      · rw [show 2 ^ (5 - 3) = 4 by decide] at hs1
        have ha2 : 2 ≤ a := by
          by_contra hlt
          have ha1 : a = 1 := by omega
          rw [ha1, one_pow, mul_one] at hs1
          have hs5 : s = 5 := by omega
          rw [hs5] at hQb
          have hsum5 : ∑ k ∈ Finset.range 5, 5 ^ k = 781 := by decide
          rw [hsum5] at hQb
          have h1 : b ≤ 3 := by
            by_contra h4
            have h1024 : 1024 ≤ b ^ 5 := by
              rw [show (1024 : ℕ) = 4 ^ 5 by decide]; exact Nat.pow_le_pow_left (by omega) 5
            omega
          have h243 : b ^ 5 ≤ 243 := by
            rw [show (243 : ℕ) = 3 ^ 5 by decide]; exact Nat.pow_le_pow_left h1 5
          omega
        have h32 : 32 ≤ a ^ 5 := by
          rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact Nat.pow_le_pow_left ha2 5
        omega
      · have ha1 : 1 ≤ a ^ 5 := Nat.one_le_pow 5 a ha0
        rw [show 2 ^ (5 - 3) * 5 ^ (5 - 1) = 2500 by decide] at hs1
        omega
    have hv_big : 16130 ≤ v := by nlinarith
    have hfac' : (a * b = r₀ ∧ s - 1 = 4 * a ^ 5 ∧ (∑ k ∈ Finset.range 5, s ^ k) = b ^ 5) ∨
        (5 * a * b = r₀ ∧ s - 1 = 2500 * a ^ 5 ∧ (∑ k ∈ Finset.range 5, s ^ k) = 5 * b ^ 5) := by
      rcases hfac with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, by rw [show 2 ^ (5 - 3) = 4 by decide] at h2; exact h2, h3⟩
      · exact Or.inr ⟨h1, by rw [show 2 ^ (5 - 3) * 5 ^ (5 - 1) = 2500 by decide] at h2; exact h2, h3⟩
    exact hH1 r₀ s v a b A B (by omega) hs127 hv_big hsO hvO hv8 hv_mod16 h2rs hsv hrv hv_primes
      ha0 hb11 hbO hneb hcop_ab hb_primes (Or.inr ⟨hminus, hfac'⟩) hAO h4B hBne hABv hGpow hpyth

private theorem branch_ge7 (hH2 : H2) (hH3 : H3)
    {e r₀ s v : ℕ} (he : e.Prime) (heO : Odd e) (he7 : 7 ≤ e)
    (hr₀ : 0 < r₀) (hs : 0 < s) (hsO : Odd s) (hvO : Odd v) (hv8 : v % 8 = 1)
    (h2rs : (2 * r₀).Coprime s) (hsv : s.Coprime v) (hrv : r₀.Coprime v)
    (hadj : s ^ e + 1 = 2 ^ (e - 3) * r₀ ^ e ∨ 2 ^ (e - 3) * r₀ ^ e + 1 = s ^ e)
    (hpyth : (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e) :
    False := by
  have hv_mod16 : v % 16 = s ^ 2 % 16 := mod16_lock heO (by omega) hsO hv8 hpyth
  have hv_mod256 : v ^ e % 256 = (s ^ 2) ^ e % 256 := by
    have h256 : 256 ∣ 2 ^ (2 * e - 6) := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide]; exact pow_dvd_pow 2 (by omega)
    obtain ⟨k, hk⟩ := h256
    have : v ^ e = (s ^ 2) ^ e + 256 * (k * (r₀ ^ 2) ^ e) := by rw [← hpyth, hk]; ring
    omega
  have hv_primes : ∀ q : ℕ, q.Prime → q ∣ v → q % 4 = 1 := fun q hq hqv =>
    prime_dvd_v_mod4 (by omega) hvO hsv hpyth hq hqv
  obtain ⟨A, B, hAO, h2B, hBne, hABv, hGpow⟩ :=
    gaussian_descent he heO (by omega) hr₀ hsO hvO hsv hpyth
  have hv_4pow : 4 ^ (e - 3) + 1 ≤ v := by
    have hA1 : (1 : ℤ) ≤ A ^ 2 := by
      obtain ⟨k, hk⟩ := hAO
      have hne : A ≠ 0 := by omega
      have : 1 ≤ A.natAbs := Int.natAbs_pos.mpr hne
      have h1 : (1 : ℤ) ≤ (A.natAbs : ℤ) ^ 2 := by
        have : 1 ≤ A.natAbs ^ 2 := by nlinarith
        exact_mod_cast this
      rwa [Int.natAbs_sq] at h1
    obtain ⟨k, hk⟩ := h2B
    have hk_ne : k ≠ 0 := fun h0 => hBne (by rw [hk, h0, mul_zero])
    have hk2 : (1 : ℤ) ≤ k ^ 2 := by
      have : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
      have h1 : (1 : ℤ) ≤ (k.natAbs : ℤ) ^ 2 := by
        have : 1 ≤ k.natAbs ^ 2 := by nlinarith
        exact_mod_cast this
      rwa [Int.natAbs_sq] at h1
    have hB2 : ((4 ^ (e - 3) : ℕ) : ℤ) ≤ B ^ 2 := by
      rw [hk, mul_pow]
      have h4eq : ((4 ^ (e - 3) : ℕ) : ℤ) = ((2 : ℤ) ^ (e - 3)) ^ 2 := by
        push_cast; rw [← pow_mul, mul_comm (e - 3) 2, pow_mul]; norm_num
      rw [h4eq]
      nlinarith [pow_pos (by decide : (0 : ℤ) < 2) (e - 3), sq_nonneg ((2 : ℤ) ^ (e - 3))]
    have hZ : ((4 ^ (e - 3) + 1 : ℕ) : ℤ) ≤ (v : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith only [hA1, hB2, hABv]
    exact_mod_cast hZ
  have hs2_lt_v : s ^ 2 < v := by
    by_contra hge
    have hle : v ^ e ≤ (s ^ 2) ^ e := Nat.pow_le_pow_left (by omega) e
    have hpos : 0 < 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e := by positivity
    omega
  rcases hadj with hplus | hminus
  · obtain ⟨a, b, ha0, hb_low, hb_le_r, hs_low, hbO, hneb, hcop_ab, hb_primes, hfac⟩ :=
      plus_descent he heO (by omega) hr₀ hs hplus
    exact hH2 e r₀ s v a b A B he heO he7 (by omega) hs_low hv_4pow hs2_lt_v hsO hvO hv8
      hv_mod16 hv_mod256 h2rs hsv hrv hv_primes ha0 hb_low hbO hneb hcop_ab hb_primes hplus hfac
      hAO h2B hBne hABv hGpow hpyth
  · obtain ⟨a, b, ha0, hb_low, hb_le_r, hs_low, hbO, hneb, hcop_ab, hb_primes, hfac⟩ :=
      minus_descent he heO (by omega) hr₀ hs hsO hminus
    exact hH3 e r₀ s v a b A B he heO he7 (by omega) hs_low hv_4pow hs2_lt_v hsO hvO hv8
      hv_mod16 hv_mod256 h2rs hsv hrv hv_primes ha0 hb_low hbO hneb hcop_ab hb_primes hminus hfac
      hAO h2B hBne hABv hGpow hpyth

private theorem dispatch_H2 (hH1 : H1) (hH2 : H2) (hH3 : H3)
    {e r₀ s v : ℕ} (he : e.Prime) (heO : Odd e) (he5 : 5 ≤ e)
    (hr₀ : 0 < r₀) (hs : 0 < s) (hsO : Odd s) (hvO : Odd v) (hv8 : v % 8 = 1)
    (h2rs : (2 * r₀).Coprime s) (hsv : s.Coprime v) (hrv : r₀.Coprime v)
    (hadj : s ^ e + 1 = 2 ^ (e - 3) * r₀ ^ e ∨ 2 ^ (e - 3) * r₀ ^ e + 1 = s ^ e)
    (hpyth : (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e) :
    False := by
  by_cases he_eq5 : e = 5
  · subst he_eq5
    rw [show 2 ^ (5 - 3) = 4 by decide] at hadj
    rw [show 2 ^ (2 * 5 - 6) = 16 by decide] at hpyth
    exact branch_e5 hH1 hr₀ hs hsO hvO hv8 h2rs hsv hrv hadj hpyth
  · have he7 : 7 ≤ e := by obtain ⟨k, hk⟩ := heO; omega
    exact branch_ge7 hH2 hH3 he heO he7 hr₀ hs hsO hvO hv8 h2rs hsv hrv hadj hpyth

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1.H2 := by
  intro hH1 hH2 hH3 e r₀ s v he heO he5 hr₀ hs _hv hsO hvO hv8 h2rs hsv hrv hadj hpyth
  exact dispatch_H2 hH1 hH2 hH3 he heO he5 hr₀ hs hsO hvO hv8 h2rs hsv hrv hadj hpyth

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H2_R1
