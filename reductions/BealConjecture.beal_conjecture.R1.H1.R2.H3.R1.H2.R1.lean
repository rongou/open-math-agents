import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Ramified `(3, 3, p)` Eisenstein `ℤ[ω]` `p`-th Power Descent Reduction of
`BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H2`

Proves unconditionally in `main`:
1. Constructs a clean-room norm-Euclidean Eisenstein integer ring `ℤ[ω]` (`ω^2 + ω + 1 = 0`,
   norm `u^2 - u*v + v^2`) with integer nearest-rounding bound `8*N + 4*(r0+r1)^2 ≤ 6*m^2 < 8*m^2`
   and exact 6-unit absorption (`u^6 = 1`, so every unit is a `p`-th power for prime `p ≥ 5`).
2. Factors `4 * b^p = 3^(2*p - 3) * a^(2*p) + t^2` uniformly across both `Odd a` and `Even a`
   as `α * conj α = b^p` with `α = ⟨(t + 3^(p-2)*a^p)/2, 3^(p-2)*a^p⟩`, establishes Bézout
   coprimality `IsCoprime α (conj α)` via `⟨-1, -2⟩ * α + ⟨1, 2⟩ * conj α = 3^(p-1) * a^p`,
   and descends unconditionally to `α = ⟨u, v⟩^p` with `IsCoprime u v` and `u^2 - u*v + v^2 = b`.
3. Proves unconditional `3^(p - 2) ∣ v` lifting (`v = 3^(p - 2) * w`, `w ≠ 0`, `w ∣ a^p`) for
   every prime `p ≥ 5` via `eis_pow_mod3` + `eis_pow_div_v`.
4. Preserves all upstream invariants (`t ≠ 3^(p - 1) * a^p`, `t.Coprime b`, `¬ 3 ∣ t`,
   `b % 6 = 1`, `Odd b`, sharp 2-adic dichotomy) and splits cleanly into:
   * `H1` (`p = 5`): explicit pure-`ℤ` ramified `(3, 3, 5)` quintic identity with `v = 27 * w`
     (`a^5 ≠ w * (5*u^4 - 270*u^3*w + 98415*u*w^3 - 531441*w^4)`) and exact cofactor
     common-prime bound `q = 5`.
   * `H2` (`7 ≤ p`, prime): exact Eisenstein `p`-th power equation in standard Mathlib
     `Zsqrtd (-3)` with `v = 3^(p - 2) * w`, `w ∣ a^p`, and
     `⟨2*u - 3^(p-2)*w, 3^(p-2)*w⟩^p ≠ ⟨2^(p-1)*t, 2^(p-1)*(3^(p-2)*a^p)⟩`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1

/-- Ramified `(3, 3, 5)` Eisenstein quintic descent (`v = 27 * w`): after `ℤ[ω]` 5th-power
descent and unconditional `27 ∣ v` lifting on `4 * b^5 = 3^7 * a^10 + t^2`, preserving
`t ≠ 81 * a^5`, `t.Coprime b`, `¬ 3 ∣ t`, `b % 6 = 1`, `Odd b`, and the sharp 2-adic dichotomy,
excludes `a^5 = w * (5*u^4 - 270*u^3*w + 98415*u*w^3 - 531441*w^4)` with
`b = u^2 - 27*u*w + 729*w^2`, `IsCoprime u w`, `¬ 3 ∣ u`, `w ≠ 0`, and cofactor bound `q = 5`. -/
def H1 : Prop :=
  ∀ a b t : ℕ, ∀ u w : ℤ,
    0 < a → 7 ≤ b → 0 < t → t ≠ 81 * a ^ 5 →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    ((Even a ∧ t % 4 = 2 ∧ 32 ∣ a ^ 5) ∨ (Odd a ∧ Odd t)) →
    IsCoprime u w → ¬ (3 : ℤ) ∣ u → w ≠ 0 →
    (b : ℤ) = u ^ 2 - 27 * u * w + 729 * w ^ 2 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ w →
      (q : ℤ) ∣ 5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4 → q = 5) →
    (t : ℤ) = (2 * u - 27 * w) * (u ^ 4 - 54 * u ^ 3 * w - 4374 * u ^ 2 * w ^ 2 +
      137781 * u * w ^ 3 + 531441 * w ^ 4) →
    (a : ℤ) ^ 5 ≠ w * (5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4)

/-- Ramified prime `(3, 3, p)` (`7 ≤ p`) Eisenstein `p`-th power descent (`v = 3^(p - 2) * w`):
after `ℤ[ω]` `p`-th power descent and unconditional `3^(p - 2) ∣ v` lifting on
`4 * b^p = 3^(2*p - 3) * a^(2*p) + t^2`, preserving `t ≠ 3^(p - 1) * a^p`, `t.Coprime b`,
`¬ 3 ∣ t`, `b % 6 = 1`, `Odd b`, and the sharp 2-adic dichotomy, excludes
`⟨2*u - 3^(p-2)*w, 3^(p-2)*w⟩^p = ⟨2^(p-1)*t, 2^(p-1)*(3^(p-2)*a^p)⟩` with
`b = u^2 - 3^(p-2)*u*w + 3^(2*p-4)*w^2`, `IsCoprime u w`, `¬ 3 ∣ u`, `w ≠ 0`, and `w ∣ a^p`. -/
def H2 : Prop :=
  ∀ p a b t : ℕ, ∀ u w : ℤ,
    p.Prime → 7 ≤ p → 0 < a → 7 ≤ b → 0 < t → t ≠ 3 ^ (p - 1) * a ^ p →
    a.Coprime b → t.Coprime b → ¬ 3 ∣ b → ¬ 3 ∣ t → b % 6 = 1 → Odd b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    ((Even a ∧ t % 4 = 2 ∧ 2 ^ p ∣ a ^ p ∧ 32 ∣ a ^ p) ∨ (Odd a ∧ Odd t)) →
    IsCoprime u w → ¬ (3 : ℤ) ∣ u → w ≠ 0 → w ∣ (a : ℤ) ^ p →
    (b : ℤ) = u ^ 2 - 3 ^ (p - 2) * u * w + 3 ^ (2 * p - 4) * w ^ 2 →
    (⟨2 * u - 3 ^ (p - 2) * w, 3 ^ (p - 2) * w⟩ : Zsqrtd (-3)) ^ p ≠
      ⟨2 ^ (p - 1) * (t : ℤ), 2 ^ (p - 1) * (3 ^ (p - 2) * (a : ℤ) ^ p)⟩

section Helpers

private structure Eis where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private theorem eis_ext {x y : Eis} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

private instance : Zero Eis := ⟨⟨0, 0⟩⟩
private instance : One Eis := ⟨⟨1, 0⟩⟩
private instance : Add Eis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg Eis := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Mul Eis :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

private theorem eis_0 : (0 : Eis) = ⟨0, 0⟩ := rfl
private theorem eis_1 : (1 : Eis) = ⟨1, 0⟩ := rfl
private theorem eis_add (x y : Eis) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
private theorem eis_neg (x : Eis) : -x = ⟨-x.a, -x.b⟩ := rfl
private theorem eis_mul (x y : Eis) :
    x * y = ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩ := rfl

private instance : CommRing Eis where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := eis_ext (by simp only [eis_add]; ring) (by simp only [eis_add]; ring)
  zero_add _ := eis_ext (by simp only [eis_add, eis_0]; ring) (by simp only [eis_add, eis_0]; ring)
  add_zero _ := eis_ext (by simp only [eis_add, eis_0]; ring) (by simp only [eis_add, eis_0]; ring)
  neg_add_cancel _ := eis_ext (by simp only [eis_add, eis_neg, eis_0]; ring) (by simp only [eis_add, eis_neg, eis_0]; ring)
  add_comm _ _ := eis_ext (by simp only [eis_add]; ring) (by simp only [eis_add]; ring)
  left_distrib _ _ _ := eis_ext (by simp only [eis_mul, eis_add]; ring) (by simp only [eis_mul, eis_add]; ring)
  right_distrib _ _ _ := eis_ext (by simp only [eis_mul, eis_add]; ring) (by simp only [eis_mul, eis_add]; ring)
  zero_mul _ := eis_ext (by simp only [eis_mul, eis_0]; ring) (by simp only [eis_mul, eis_0]; ring)
  mul_zero _ := eis_ext (by simp only [eis_mul, eis_0]; ring) (by simp only [eis_mul, eis_0]; ring)
  mul_assoc _ _ _ := eis_ext (by simp only [eis_mul]; ring) (by simp only [eis_mul]; ring)
  one_mul _ := eis_ext (by simp only [eis_mul, eis_1]; ring) (by simp only [eis_mul, eis_1]; ring)
  mul_one _ := eis_ext (by simp only [eis_mul, eis_1]; ring) (by simp only [eis_mul, eis_1]; ring)
  mul_comm _ _ := eis_ext (by simp only [eis_mul]; ring) (by simp only [eis_mul]; ring)

private instance : Nontrivial Eis := ⟨⟨0, 1, by decide⟩⟩

private theorem eis_sub (x y : Eis) : x - y = ⟨x.a - y.a, x.b - y.b⟩ := by
  rw [sub_eq_add_neg]
  exact eis_ext (by simp only [eis_add, eis_neg]; ring) (by simp only [eis_add, eis_neg]; ring)

private theorem eis_int (n : ℤ) : (n : Eis) = ⟨n, 0⟩ := by
  refine Int.induction_on n rfl (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_add, Int.cast_one, ih, eis_add, eis_1]; exact eis_ext rfl (by ring)
  · rw [Int.cast_sub, Int.cast_one, ih, eis_sub, eis_1]; exact eis_ext rfl (by ring)

private def Eis.N (x : Eis) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2
private def Eis.conj (x : Eis) : Eis := ⟨x.a - x.b, -x.b⟩

private theorem eis_N_mul (x y : Eis) : (x * y).N = x.N * y.N := by
  simp only [Eis.N, eis_mul]; ring

private theorem eis_N_conj (x : Eis) : x.conj.N = x.N := by
  simp only [Eis.N, Eis.conj]; ring

private theorem eis_mul_conj (x : Eis) : x * x.conj = (x.N : Eis) := by
  rw [eis_int, eis_mul]
  exact eis_ext (by simp only [Eis.N, Eis.conj]; ring) (by simp only [Eis.conj]; ring)

private theorem eis_N_nonneg (x : Eis) : 0 ≤ x.N := by
  have h : 4 * x.N = (2 * x.a - x.b) ^ 2 + 3 * x.b ^ 2 := by simp only [Eis.N]; ring
  nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]

private theorem eis_N_eq_zero {x : Eis} (h : x.N = 0) : x = 0 := by
  have h4 : (2 * x.a - x.b) ^ 2 + 3 * x.b ^ 2 = 0 := by
    simp only [Eis.N] at h; linear_combination 4 * h
  have hb2 : x.b ^ 2 = 0 := by linarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]
  have hb0 : x.b = 0 := sq_eq_zero_iff.mp hb2
  have ha2 : (2 * x.a) ^ 2 = 0 := by rw [hb0] at h4; linarith [sq_nonneg (2 * x.a)]
  have ha0 : x.a = 0 := by have := sq_eq_zero_iff.mp ha2; omega
  exact eis_ext ha0 hb0

private theorem eis_div (x y : Eis) (hy : y ≠ 0) :
    ∃ q : Eis, (x - y * q).N.natAbs < y.N.natAbs := by
  set m : ℕ := y.N.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr fun h => hy (eis_N_eq_zero h)
  have hyN_eq : y.N = (m : ℤ) := (Int.natAbs_of_nonneg (eis_N_nonneg y)).symm
  let e : Eis := x * y.conj
  let q : Eis := ⟨e.a.bdiv m, e.b.bdiv m⟩
  set r0 : ℤ := e.a - m * e.a.bdiv m
  set r1 : ℤ := e.b - m * e.b.bdiv m
  have hb : ∀ z : ℤ, -(m : ℤ) ≤ 2 * (z - m * z.bdiv m) ∧ 2 * (z - m * z.bdiv m) ≤ m := fun z => by
    rw [← Int.bmod_eq_self_sub_mul_bdiv]
    have := Int.le_bmod (x := z) hm_pos
    have := Int.bmod_le (x := z) hm_pos
    omega
  have h0 := hb e.a
  have h1 := hb e.b
  have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
  have hlt_N : (⟨r0, r1⟩ : Eis).N < (m : ℤ) ^ 2 := by
    have hs0 : 4 * r0 ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
    have hs1 : 4 * r1 ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
    have h8 : 8 * (⟨r0, r1⟩ : Eis).N + 4 * (r0 + r1) ^ 2 = 3 * (4 * r0 ^ 2 + 4 * r1 ^ 2) := by
      simp only [Eis.N]; ring
    nlinarith [sq_nonneg (r0 + r1), sq_pos_of_pos hmZ]
  have hf : (x - y * q) * y.conj = e - (y.N : Eis) * q := by
    dsimp [e]; rw [← eis_mul_conj y]; ring
  have hr : e - (y.N : Eis) * q = ⟨r0, r1⟩ := eis_ext
    (by simp only [eis_sub, eis_mul, eis_int, q]; dsimp [r0]; rw [hyN_eq]; ring)
    (by simp only [eis_sub, eis_mul, eis_int, q]; dsimp [r1]; rw [hyN_eq]; ring)
  have hmul : (x - y * q).N.natAbs * m = (⟨r0, r1⟩ : Eis).N.natAbs := by
    have h := congrArg (fun z : Eis => z.N.natAbs) (hf.trans hr)
    rwa [eis_N_mul, eis_N_conj, Int.natAbs_mul] at h
  have hlt_nat : (⟨r0, r1⟩ : Eis).N.natAbs < m * m := Int.ofNat_lt.mp (by
    rw [Int.natAbs_of_nonneg (eis_N_nonneg _)]; push_cast; rw [← sq]; exact hlt_N)
  exact ⟨q, Nat.lt_of_mul_lt_mul_right (hmul.symm ▸ hlt_nat)⟩

private theorem eis_unit_pow6 {w : Eis} (hN : w.N = 1) : w ^ 6 = 1 := by
  have h4 : (2 * w.a - w.b) ^ 2 + 3 * w.b ^ 2 = 4 := by
    simp only [Eis.N] at hN; linear_combination 4 * hN
  have hb_le : w.b ≤ 1 := by
    by_contra h; have : 2 ≤ w.b := by omega
    nlinarith [sq_nonneg (2 * w.a - w.b)]
  have hb_ge : -1 ≤ w.b := by
    by_contra h; have : w.b ≤ -2 := by omega
    nlinarith [sq_nonneg (2 * w.a - w.b)]
  have h2ab_le : 2 * w.a - w.b ≤ 2 := by
    by_contra h; have : 3 ≤ 2 * w.a - w.b := by omega
    nlinarith [sq_nonneg w.b]
  have h2ab_ge : -2 ≤ 2 * w.a - w.b := by
    by_contra h; have : 2 * w.a - w.b ≤ -3 := by omega
    nlinarith [sq_nonneg w.b]
  have hpow6 : ∀ x : Eis,
      (x = ⟨1, 0⟩ ∨ x = ⟨-1, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ ∨ x = ⟨1, 1⟩ ∨ x = ⟨-1, -1⟩) →
      x ^ 6 = 1 := fun x hx => by
    rw [show x ^ 6 = (x * x * x) * (x * x * x) by ring]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases (by omega : w.b = -1 ∨ w.b = 0 ∨ w.b = 1) with hb | hb | hb <;>
    rcases (by omega : w.a = -1 ∨ w.a = 0 ∨ w.a = 1) with ha | ha | ha
  · exact hpow6 w (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eis_ext ha hb))))))
  · exact hpow6 w (Or.inr (Or.inr (Or.inr (Or.inl (eis_ext ha hb)))))
  · rw [ha, hb] at h4; norm_num at h4
  · exact hpow6 w (Or.inr (Or.inl (eis_ext ha hb)))
  · rw [ha, hb] at h4; norm_num at h4
  · exact hpow6 w (Or.inl (eis_ext ha hb))
  · rw [ha, hb] at h4; norm_num at h4
  · exact hpow6 w (Or.inr (Or.inr (Or.inl (eis_ext ha hb))))
  · exact hpow6 w (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eis_ext ha hb))))))

private theorem eis_unit_abs {w : Eis} {r : ℕ} (hN : w.N = 1) (hr : r % 6 = 1 ∨ r % 6 = 5) :
    ∃ u : Eis, w = u ^ r := by
  have h6 := eis_unit_pow6 hN
  rcases hr with h1 | h5
  · refine ⟨w, ?_⟩
    have hr_eq : r = 6 * (r / 6) + 1 := by omega
    rw [show w ^ r = w ^ (6 * (r / 6) + 1) by rw [← hr_eq], pow_add, pow_mul, h6, one_pow,
      one_mul, pow_one]
  · refine ⟨w ^ 5, ?_⟩
    have h5r : 5 * r = 6 * (5 * (r / 6) + 4) + 1 := by omega
    rw [← pow_mul, h5r, pow_add, pow_mul, h6, one_pow, one_mul, pow_one]

private theorem isCoprime_of_natAbs {u v : ℤ} (h : u.natAbs.Coprime v.natAbs) : IsCoprime u v := by
  obtain ⟨c1, c2, hc⟩ := Nat.isCoprime_iff_coprime.mpr h
  rcases Int.natAbs_eq u with hu | hu <;> rcases Int.natAbs_eq v with hv | hv
  · exact ⟨c1, c2, by rw [hu, hv]; linear_combination hc⟩
  · exact ⟨c1, -c2, by rw [hu, hv]; linear_combination hc⟩
  · exact ⟨-c1, c2, by rw [hu, hv]; linear_combination hc⟩
  · exact ⟨-c1, -c2, by rw [hu, hv]; linear_combination hc⟩

private theorem eis_ramified_descent {r a b t : ℕ} (hrp : r.Prime) (hr5 : 5 ≤ r)
    (hab : a.Coprime b) (hb3 : ¬ 3 ∣ b)
    (heq : 4 * b ^ r = 3 ^ (2 * r - 3) * a ^ (2 * r) + t ^ 2) :
    ∃ u v : ℤ, IsCoprime u v ∧ u ^ 2 - u * v + v ^ 2 = (b : ℤ) ∧
      2 * ((⟨u, v⟩ : Eis) ^ r).a - ((⟨u, v⟩ : Eis) ^ r).b = (t : ℤ) ∧
      ((⟨u, v⟩ : Eis) ^ r).b = 3 ^ (r - 2) * (a : ℤ) ^ r := by
  have hr_mod6 : r % 6 = 1 ∨ r % 6 = 5 := by
    have h2 : ¬ 2 ∣ r := fun h => by rcases (Nat.dvd_prime hrp).mp h with h1 | h1 <;> omega
    have h3 : ¬ 3 ∣ r := fun h => by rcases (Nat.dvd_prime hrp).mp h with h1 | h1 <;> omega
    omega
  set Y : ℕ := 3 ^ (r - 2) * a ^ r
  have h3Y2 : 3 * Y ^ 2 = 3 ^ (2 * r - 3) * a ^ (2 * r) := by
    dsimp [Y]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ']
    rw [show (r - 2) * 2 + 1 = 2 * r - 3 by omega, show r * 2 = 2 * r by omega]
  have h4br : 4 * b ^ r = 3 * Y ^ 2 + t ^ 2 := by rw [h3Y2]; exact heq
  have hpar : (t + Y) % 2 = 0 := by
    have h1 : (3 * Y ^ 2 + t ^ 2) % 2 = 0 := by omega
    have hY2 : Y ^ 2 % 2 = Y % 2 := by
      rw [Nat.pow_mod]; rcases (by omega : Y % 2 = 0 ∨ Y % 2 = 1) with h | h <;> rw [h]
    have ht2 : t ^ 2 % 2 = t % 2 := by
      rw [Nat.pow_mod]; rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h <;> rw [h]
    omega
  set X : ℕ := (t + Y) / 2
  have h2X : 2 * X = t + Y := by omega
  set α : Eis := ⟨(X : ℤ), (Y : ℤ)⟩
  have h2XY : 2 * (X : ℤ) - (Y : ℤ) = (t : ℤ) := by
    have h : 2 * (X : ℤ) = (t : ℤ) + (Y : ℤ) := by exact_mod_cast h2X
    linarith
  have hαN : α.N = (b : ℤ) ^ r := by
    have h4 : 4 * α.N = 4 * (b : ℤ) ^ r := by
      have hZ : 4 * (b : ℤ) ^ r = 3 * (Y : ℤ) ^ 2 + (t : ℤ) ^ 2 := by exact_mod_cast h4br
      simp only [Eis.N, α]
      linear_combination -hZ + (2 * (X : ℤ) - (Y : ℤ) + (t : ℤ)) * h2XY
    linarith
  have hprod : α * α.conj = (b : Eis) ^ r := by
    rw [eis_mul_conj, hαN, Int.cast_pow, Int.cast_natCast]
  have hbez : (⟨-1, -2⟩ : Eis) * α + (⟨1, 2⟩ : Eis) * α.conj = ((3 * (Y : ℤ) : ℤ) : Eis) := by
    rw [eis_int, eis_add, eis_mul, eis_mul]
    exact eis_ext (by simp only [Eis.conj, α]; ring) (by simp only [Eis.conj, α]; ring)
  have h3Y_cop : b.Coprime (3 * Y) := by
    have h3b : b.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hb3).symm
    dsimp [Y]
    exact h3b.mul_right ((h3b.pow_right (r - 2)).mul_right (hab.symm.pow_right r))
  have hcz : IsCoprime ((b : ℤ) ^ r) (3 * (Y : ℤ)) := by
    have h1 := Nat.isCoprime_iff_coprime.mpr (h3Y_cop.pow_left r)
    push_cast at h1; exact h1
  obtain ⟨s1, s2, hs⟩ := hcz
  have hcopE : IsCoprime α α.conj :=
    ⟨(s1 : Eis) * α.conj + (s2 : Eis) * ⟨-1, -2⟩, (s2 : Eis) * ⟨1, 2⟩, by
      have h1 : (s1 : Eis) * (b : Eis) ^ r + (s2 : Eis) * ((3 * (Y : ℤ) : ℤ) : Eis) = 1 := by
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] using
          congrArg (Int.cast (R := Eis)) hs
      rw [← hprod, ← hbez] at h1; linear_combination h1⟩
  let _ : EuclideanDomain Eis := by
    let q (x y : Eis) : Eis := if h : y = 0 then 0 else (eis_div x y h).choose
    exact {
      quotient := q, quotient_zero := fun _ => dif_pos rfl
      remainder := fun x y => x - y * q x y, quotient_mul_add_remainder_eq := fun _ _ => by ring
      r := fun x y => x.N.natAbs < y.N.natAbs
      r_wellFounded := (measure fun x : Eis => x.N.natAbs).wf
      remainder_lt := fun x y hy => by simp only [q, dif_neg hy]; exact (eis_div x y hy).choose_spec
      mul_left_not_lt := fun x y hy => by
        rw [eis_N_mul, Int.natAbs_mul]
        have hy1 : 1 ≤ y.N.natAbs := Int.natAbs_pos.mpr fun h => hy (eis_N_eq_zero h)
        exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.N.natAbs hy1)
    }
  let _ := IsBezout.toGCDDomain Eis
  obtain ⟨β, wu, hwu⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hcopE.isRelPrime) hprod
  have hwuN : (wu : Eis).N = 1 := by
    have hm : (wu.val * wu.inv).N = 1 := by rw [wu.val_inv]; rfl
    rw [eis_N_mul] at hm
    have hmul : wu.val.N.natAbs * wu.inv.N.natAbs = 1 := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hm
    have h1 : wu.val.N.natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, hmul.symm⟩
    have hnn := eis_N_nonneg wu.val
    change wu.val.N = 1
    omega
  obtain ⟨u0, hu0⟩ := eis_unit_abs hwuN hr_mod6
  set γ : Eis := β * u0
  have hγr : γ ^ r = α := by
    dsimp [γ]; rw [mul_pow, ← hu0]; exact hwu
  have hγN_pow : ∀ n : ℕ, (γ ^ n).N = γ.N ^ n := fun n => by
    induction n with
    | zero => simp [Eis.N, eis_1]
    | succ k ih => rw [pow_succ, eis_N_mul, ih, pow_succ]
  have hγN : γ.N = (b : ℤ) := by
    have hpow : γ.N ^ r = (b : ℤ) ^ r := by rw [← hγN_pow, hγr, hαN]
    have hnat : γ.N.natAbs ^ r = b ^ r := by
      have h := congrArg Int.natAbs hpow
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h
    have habs : γ.N.natAbs = b := (Nat.pow_left_inj hrp.ne_zero).mp hnat
    have hnn := eis_N_nonneg γ
    omega
  have hcop_uv : IsCoprime γ.a γ.b := isCoprime_of_natAbs (Nat.coprime_of_dvd fun p hp hpa hpb => by
    obtain ⟨ka, hka⟩ := Int.natCast_dvd.mpr hpa
    obtain ⟨kb, hkb⟩ := Int.natCast_dvd.mpr hpb
    have hpb_dvd : p ∣ b := Int.natCast_dvd_natCast.mp (by
      rw [← hγN]; exact ⟨(p : ℤ) * (ka ^ 2 - ka * kb + kb ^ 2), by simp only [Eis.N, hka, hkb]; ring⟩)
    have hγ_fac : γ = ((p : ℤ) : Eis) * ⟨ka, kb⟩ := by
      rw [eis_int, eis_mul]; exact eis_ext (by rw [hka]; ring) (by rw [hkb]; ring)
    have hα_fac : α = (((p : ℤ) ^ r : ℤ) : Eis) * ⟨ka, kb⟩ ^ r := by
      rw [← hγr, hγ_fac, mul_pow, Int.cast_pow]
    have hpY_dvd : p ∣ Y := Int.natCast_dvd_natCast.mp (by
      have h := congrArg Eis.b hα_fac
      rw [eis_int, eis_mul] at h
      have hp_dvd_pr : (p : ℤ) ∣ (p : ℤ) ^ r := dvd_pow_self (p : ℤ) hrp.ne_zero
      obtain ⟨c, hc⟩ := hp_dvd_pr
      exact ⟨c * ((⟨ka, kb⟩ : Eis) ^ r).b, by dsimp [α] at h; rw [h, hc]; ring⟩)
    have hg : p ∣ b.gcd (3 * Y) := Nat.dvd_gcd hpb_dvd (dvd_mul_of_dvd_right hpY_dvd 3)
    rw [h3Y_cop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg))
  have hγ_eq : (⟨γ.a, γ.b⟩ : Eis) = γ := eis_ext rfl rfl
  refine ⟨γ.a, γ.b, hcop_uv, hγN, ?_, ?_⟩
  · rw [hγ_eq, hγr]; exact h2XY
  · rw [hγ_eq, hγr]; dsimp [α, Y]

private theorem eis_pow_mod3 (u v : ℤ) : ∀ k : ℕ,
    (3 : ℤ) ∣ ((⟨u, v⟩ : Eis) ^ (k + 1)).a - ((u + v) ^ (k + 1) - (k + 1 : ℤ) * (u + v) ^ k * v) ∧
    (3 : ℤ) ∣ ((⟨u, v⟩ : Eis) ^ (k + 1)).b - (k + 1 : ℤ) * (u + v) ^ k * v := by
  intro k
  induction k with
  | zero =>
    refine ⟨⟨0, by simp only [zero_add, pow_one, pow_zero, Nat.cast_zero]; ring⟩,
      ⟨0, by simp only [zero_add, pow_one, pow_zero, Nat.cast_zero]; ring⟩⟩
  | succ m ih =>
    obtain ⟨⟨ca, hca⟩, ⟨cb, hcb⟩⟩ := ih
    have hs1 : (u + v) ^ (m + 1) = (u + v) ^ m * (u + v) := pow_succ (u + v) m
    have hs2 : (u + v) ^ (m + 1 + 1) = (u + v) ^ m * (u + v) * (u + v) := by
      rw [pow_succ, hs1]
    rw [hs1] at hca
    refine ⟨⟨ca * u - cb * v, ?_⟩,
      ⟨ca * v + cb * (u - v) - (m + 1 : ℤ) * (u + v) ^ m * v ^ 2, ?_⟩⟩
    · rw [pow_succ, eis_mul, hs2, hs1]; push_cast; linear_combination u * hca - v * hcb
    · rw [pow_succ, eis_mul, hs1]; push_cast; linear_combination v * hca + (u - v) * hcb

private theorem eis_pow_div_v (u v : ℤ) : ∀ k : ℕ,
    ∃ q : ℤ, v ∣ ((⟨u, v⟩ : Eis) ^ (k + 1)).a - u ^ (k + 1) ∧
      ((⟨u, v⟩ : Eis) ^ (k + 1)).b = v * q ∧
      v ∣ q - (k + 1 : ℤ) * u ^ k := by
  intro k
  induction k with
  | zero =>
    exact ⟨1, ⟨0, by simp only [zero_add, pow_one]; ring⟩,
      by simp only [zero_add, pow_one]; ring,
      ⟨0, by simp only [Nat.cast_zero, pow_zero]; ring⟩⟩
  | succ m ih =>
    obtain ⟨q, ⟨ca, hca⟩, hbq, ⟨cq, hcq⟩⟩ := ih
    have hu1 : u ^ (m + 1) = u ^ m * u := pow_succ u m
    have hu2 : u ^ (m + 1 + 1) = u ^ m * u * u := by rw [pow_succ, hu1]
    rw [hu1] at hca
    refine ⟨((⟨u, v⟩ : Eis) ^ (m + 1)).a + q * (u - v), ⟨ca * u - q * v, ?_⟩, ?_,
      ⟨ca + cq * u - q, ?_⟩⟩
    · rw [pow_succ, eis_mul, hu2]; linear_combination u * hca - v * hbq
    · rw [pow_succ, eis_mul]; linear_combination (u - v) * hbq
    · rw [hu1]; push_cast; linear_combination hca + u * hcq

private theorem three_pow_dvd_v {r a b : ℕ} {u v : ℤ} (hrp : r.Prime) (hr5 : 5 ≤ r)
    (ha : 0 < a) (hb3 : ¬ 3 ∣ b) (hN : u ^ 2 - u * v + v ^ 2 = (b : ℤ))
    (hIm : ((⟨u, v⟩ : Eis) ^ r).b = 3 ^ (r - 2) * (a : ℤ) ^ r) :
    ¬ (3 : ℤ) ∣ u ∧ ∃ w : ℤ, v = 3 ^ (r - 2) * w ∧ w ≠ 0 ∧ w ∣ (a : ℤ) ^ r := by
  have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  have h3nr : ¬ (3 : ℤ) ∣ (r : ℤ) := fun h => by
    have hnat : 3 ∣ r := Int.natCast_dvd_natCast.mp h
    rcases (Nat.dvd_prime hrp).mp hnat with h1 | h1 <;> omega
  have h3nuv : ¬ (3 : ℤ) ∣ u + v := fun ⟨k, hk⟩ => hb3 (Int.natCast_dvd_natCast.mp (by
    rw [← hN]
    exact ⟨3 * k ^ 2 - u * v, by linear_combination (u + v + 3 * k) * hk⟩))
  have hr_eq : r = (r - 1) + 1 := by omega
  have hmod3 := (eis_pow_mod3 u v (r - 1)).2
  rw [← hr_eq, hIm] at hmod3
  have h3_dvd_Im : (3 : ℤ) ∣ 3 ^ (r - 2) * (a : ℤ) ^ r := by
    have h1 : (3 : ℤ) ∣ (3 : ℤ) ^ (r - 2) := dvd_pow_self (3 : ℤ) (by omega)
    exact dvd_mul_of_dvd_left h1 _
  have h3_dvd_prod : (3 : ℤ) ∣ (r : ℤ) * (u + v) ^ (r - 1) * v := by
    obtain ⟨c1, hc1⟩ := h3_dvd_Im
    obtain ⟨c2, hc2⟩ := hmod3
    have hcast : (((r - 1 : ℕ) : ℤ) + 1) = (r : ℤ) := by omega
    rw [hcast] at hc2
    exact ⟨c1 - c2, by linear_combination hc1 - hc2⟩
  have h3v : (3 : ℤ) ∣ v := by
    rcases hp3.dvd_or_dvd h3_dvd_prod with h1 | h2
    · exfalso
      rcases hp3.dvd_or_dvd h1 with hr3 | huv3
      · exact h3nr hr3
      · exact h3nuv (hp3.dvd_of_dvd_pow huv3)
    · exact h2
  have h3nu : ¬ (3 : ℤ) ∣ u := fun h3u => h3nuv (dvd_add h3u h3v)
  obtain ⟨q, _, hbq, ⟨cq, hcq⟩⟩ := eis_pow_div_v u v (r - 1)
  rw [← hr_eq, hIm] at hbq
  have h3nq : ¬ (3 : ℤ) ∣ q := fun h3q => by
    have hcast : (((r - 1 : ℕ) : ℤ) + 1) = (r : ℤ) := by omega
    rw [hcast] at hcq
    obtain ⟨cv, hcv⟩ := h3v
    obtain ⟨c3, hc3⟩ := h3q
    have h3ru : (3 : ℤ) ∣ (r : ℤ) * u ^ (r - 1) :=
      ⟨c3 - cv * cq, by linear_combination hc3 - hcq - cq * hcv⟩
    rcases hp3.dvd_or_dvd h3ru with hr3 | hu3
    · exact h3nr hr3
    · exact h3nu (hp3.dvd_of_dvd_pow hu3)
  have hcop3q : IsCoprime ((3 : ℤ) ^ (r - 2)) q :=
    (isCoprime_of_natAbs (u := (3 : ℤ)) (v := q)
      (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => h3nq (Int.natCast_dvd.mpr h))).pow_left
  have h3pow_v : (3 : ℤ) ^ (r - 2) ∣ v :=
    hcop3q.dvd_of_dvd_mul_right ⟨(a : ℤ) ^ r, hbq.symm⟩
  obtain ⟨w, hw⟩ := h3pow_v
  have hw_ne0 : w ≠ 0 := fun hw0 => by
    rw [hw0, mul_zero] at hw
    rw [hw, zero_mul] at hbq
    have hpos : (0 : ℤ) < 3 ^ (r - 2) * (a : ℤ) ^ r :=
      mul_pos (pow_pos (by decide) _) (pow_pos (Int.natCast_pos.mpr ha) _)
    linarith
  have hw_dvd : w ∣ (a : ℤ) ^ r := by
    refine ⟨q, ?_⟩
    have h3pos : (0 : ℤ) < 3 ^ (r - 2) := pow_pos (by decide) _
    have hmul : 3 ^ (r - 2) * (a : ℤ) ^ r = 3 ^ (r - 2) * (w * q) := by
      rw [hbq, hw]; ring
    exact mul_left_cancel₀ h3pos.ne' hmul
  exact ⟨h3nu, w, hw, hw_ne0, hw_dvd⟩

private theorem ramified_quintic_cofactor_prime {u w : ℤ} {q : ℕ}
    (hq : q.Prime) (huw : IsCoprime u w) (hqw : (q : ℤ) ∣ w)
    (hqQ : (q : ℤ) ∣ 5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4) :
    q = 5 := by
  have hq5u : (q : ℤ) ∣ 5 * u ^ 4 := by
    obtain ⟨k, hk⟩ := hqw
    obtain ⟨m, hm⟩ := hqQ
    exact ⟨m + k * (270 * u ^ 3 - 98415 * u * w ^ 2 + 531441 * w ^ 3), by
      linear_combination hm + (270 * u ^ 3 - 98415 * u * w ^ 2 + 531441 * w ^ 3) * hk⟩
  have hq_not_u : ¬ (q : ℤ) ∣ u := fun hqu => by
    have hqg : q ∣ Int.gcd u w := Int.dvd_gcd hqu hqw
    rw [Int.isCoprime_iff_gcd_eq_one.mp huw] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  rcases hq_int.dvd_mul.mp hq5u with h5 | hu4
  · exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
      (Int.natCast_dvd_natCast.mp h5)
  · exact absurd (hq_int.dvd_of_dvd_pow hu4) hq_not_u

private theorem eis_pow5 (u v : ℤ) :
    (⟨u, v⟩ : Eis) ^ 5 =
      ⟨u ^ 5 - 10 * u ^ 3 * v ^ 2 + 10 * u ^ 2 * v ^ 3 - v ^ 5,
       5 * u ^ 4 * v - 10 * u ^ 3 * v ^ 2 + 5 * u * v ^ 4 - v ^ 5⟩ := by
  rw [show (5 : ℕ) = 2 + 2 + 1 by rfl, pow_add, pow_add, pow_two, pow_one]
  exact eis_ext (by simp only [eis_mul]; ring) (by simp only [eis_mul]; ring)

private def toZ3 (z : Eis) : Zsqrtd (-3) := ⟨2 * z.a - z.b, z.b⟩

private theorem toZ3_pow (z : Eis) : ∀ n : ℕ, 1 ≤ n →
    toZ3 z ^ n = ⟨2 ^ (n - 1) * (2 * (z ^ n).a - (z ^ n).b), 2 ^ (n - 1) * (z ^ n).b⟩ := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      simp only [zero_add, pow_one, Nat.sub_self, pow_zero, one_mul, toZ3]
    | succ m =>
      have hk := ih (by omega)
      have h2m : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
      rw [pow_succ, hk]
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, toZ3, Nat.add_sub_cancel]
        rw [pow_succ z (m + 1), eis_mul, h2m]; ring
      · simp only [Zsqrtd.im_mul, toZ3, Nat.add_sub_cancel]
        rw [pow_succ z (m + 1), eis_mul, h2m]; ring

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1.H2 := by
  intro h1 h2 p a b t hp hp5 ha hb7 ht ht3a hab htb hb3 ht3 hb6 hbo hsupp h2adic heq
  obtain ⟨u, v, huv, hN, hRe, hIm⟩ := eis_ramified_descent hp hp5 hab hb3 heq
  obtain ⟨h3nu, w, hv_eq, hw_ne0, hw_dvd⟩ := three_pow_dvd_v hp hp5 ha hb3 hN hIm
  have huw : IsCoprime u w := by
    obtain ⟨c1, c2, hc⟩ := huv
    exact ⟨c1, c2 * 3 ^ (p - 2), by rw [hv_eq] at hc; linear_combination hc⟩
  have hb_form : (b : ℤ) = u ^ 2 - 3 ^ (p - 2) * u * w + 3 ^ (2 * p - 4) * w ^ 2 := by
    rw [← hN, hv_eq, mul_pow, ← pow_mul, show (p - 2) * 2 = 2 * p - 4 by omega]
    ring
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    rw [show 3 ^ (5 - 1) = 81 by decide] at ht3a
    have h2adic5 : (Even a ∧ t % 4 = 2 ∧ 32 ∣ a ^ 5) ∨ (Odd a ∧ Odd t) :=
      h2adic.imp (fun h => ⟨h.1, h.2.1, h.2.2.2⟩) id
    rw [show (5 - 2 : ℕ) = 3 by rfl] at hv_eq hIm hb_form
    rw [show (2 * 5 - 4 : ℕ) = 6 by rfl] at hb_form
    have hpow5 := eis_pow5 u v
    rw [hpow5] at hRe hIm
    have hb5 : (b : ℤ) = u ^ 2 - 27 * u * w + 729 * w ^ 2 := by
      linear_combination hb_form
    have ht5 : (t : ℤ) = (2 * u - 27 * w) * (u ^ 4 - 54 * u ^ 3 * w - 4374 * u ^ 2 * w ^ 2 +
        137781 * u * w ^ 3 + 531441 * w ^ 4) := by
      rw [hv_eq] at hRe
      linear_combination -hRe
    have ha5 : (a : ℤ) ^ 5 =
        w * (5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4) := by
      rw [hv_eq] at hIm
      have h27 : 27 * (a : ℤ) ^ 5 =
          27 * (w * (5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4)) := by
        linear_combination -hIm
      linarith
    have hgcd5 : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ w →
        (q : ℤ) ∣ 5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4 → q = 5 :=
      fun _ hq hqw hqQ => ramified_quintic_cofactor_prime hq huw hqw hqQ
    exact h1 a b t u w ha hb7 ht ht3a hab htb hb3 ht3 hb6 hbo hsupp h2adic5
      huw h3nu hw_ne0 hb5 hgcd5 ht5 ha5
  · have hp7 : 7 ≤ p := by
      have hne6 : p ≠ 6 := by rintro rfl; exact absurd hp (by decide)
      omega
    have hZ3 := toZ3_pow ⟨u, v⟩ p (by omega)
    dsimp only [toZ3] at hZ3
    rw [hRe, hIm, hv_eq] at hZ3
    exact h2 p a b t u w hp hp7 ha hb7 ht ht3a hab htb hb3 ht3 hb6 hbo hsupp h2adic
      huw h3nu hw_ne0 hw_dvd hb_form hZ3

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1
