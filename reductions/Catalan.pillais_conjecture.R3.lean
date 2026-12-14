import FormalConjectures.Wikipedia.Catalan

-- Reduction of Catalan.pillais_conjecture
-- Credit: @jsbls
-- SPDX-License-Identifier: Apache-2.0

/-
# Weighted Pillai via a one-variable radical estimate

For each fixed d > 0, H1 only concerns coprime u and d with unusually small
radical of u·d·(u+d). It asks for no constant uniform in d, no explicit rate,
and no bound at all on other triples. The classical abc argument is conditional.
The lemma fixed_gap_of_abc derives H1 from the uniform inequality at exponent 7/6
(n = 5 in https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#f4).

H2 is the elementary normalization and radical estimate for the weighted
powers. Keeping d = c/g in the estimate saves a factor of c^36 in the height
bound. The accompanying proof of H2 also gives the full implication from abc.
-/

namespace OMA.R_Catalan_pillais_conjecture_R3

open UniqueFactorizationMonoid

/-- For a fixed positive shift, the sixth power of the radical eventually
exceeds every fixed multiple of the fifth power of the larger endpoint. -/
def H1 : Prop :=
  ∀ d D : ℕ, 0 < d →
    {u : ℕ | 0 < u ∧ u.Coprime d ∧
      radical (u * d * (u + d)) ^ 6 ≤ D ^ 6 * (u + d) ^ 5}.Finite

/-- Remove the common factor and control the radical on the resulting triple. -/
def H2 : Prop :=
  ∀ a b c x y m n : ℕ, 0 < a → 0 < b → 0 < c → 1 < x → 1 < y → 1 < m → 1 < n →
    (m, n) ≠ (2, 2) → a * x ^ n = b * y ^ m + c →
    ∃ g u v : ℕ, 0 < g ∧ 0 < u ∧ 0 < v ∧ u.Coprime v ∧
      g * u = b * y ^ m ∧ g * v = c ∧ g * (u + v) = a * x ^ n ∧
      (g * radical (u * v * (u + v))) ^ 6 ≤ (a * b * c) ^ 6 * (a * x ^ n) ^ 5

/-- Clear the denominator of 7/6 without changing the natural constant. -/
theorem sixth_of_real {w C r : ℕ} (hw : (w : ℝ) ≤ (C : ℝ) * (r : ℝ) ^ (7 / 6 : ℝ)) :
    w ^ 6 ≤ C ^ 6 * r ^ 7 := by
  have h6 := pow_le_pow_left₀ (by positivity) hw 6
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (7 / 6 : ℝ) * (↑(6 : ℕ) : ℝ) = (↑(7 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h6
  exact_mod_cast h6

/-- Round the uniform constant up once. All subsequent arithmetic is in ℕ. -/
theorem abc_sixth (h : ∃ K : ℝ, ∀ u v w : ℕ, 0 < u → 0 < v → u.Coprime v → u + v = w →
    (w : ℝ) ≤ K * ((radical (u * v * w) : ℕ) : ℝ) ^ (7 / 6 : ℝ)) :
    ∃ C : ℕ, ∀ u v w : ℕ, 0 < u → 0 < v → u.Coprime v → u + v = w →
      w ^ 6 ≤ C ^ 6 * radical (u * v * w) ^ 7 := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨C, hC⟩ := exists_nat_gt K
  refine ⟨C, ?_⟩
  intro u v w hu hv hcop hsum
  have hw : (w : ℝ) ≤ (C : ℝ) * ((radical (u * v * w) : ℕ) : ℝ) ^ (7 / 6 : ℝ) :=
    (hK u v w hu hv hcop hsum).trans (mul_le_mul_of_nonneg_right hC.le (by positivity))
  exact sixth_of_real hw

/-- The strict gap 6·6 − 5·7 = 1 leaves one power of the positive height. -/
theorem cancel_height {X R C D : ℕ} (hX : 0 < X)
    (h₁ : X ^ 6 ≤ C ^ 6 * R ^ 7) (h₂ : R ^ 6 ≤ D ^ 6 * X ^ 5) :
    X ≤ C ^ 36 * D ^ 42 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hX 35)
  calc
    X * X ^ 35 = (X ^ 6) ^ 6 := by rw [← pow_mul, ← pow_succ']
    _ ≤ (C ^ 6 * R ^ 7) ^ 6 := Nat.pow_le_pow_left h₁ 6
    _ = C ^ 36 * (R ^ 6) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    _ ≤ C ^ 36 * (D ^ 6 * X ^ 5) ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 7)
    _ = C ^ 36 * D ^ 42 * X ^ 35 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc]

/-- Rational abc at exponent 7/6 implies the fixed-shift statement. -/
theorem fixed_gap_of_abc
    (habc : ∃ K : ℝ, ∀ u v w : ℕ, 0 < u → 0 < v → u.Coprime v → u + v = w →
      (w : ℝ) ≤ K * ((radical (u * v * w) : ℕ) : ℝ) ^ (7 / 6 : ℝ)) : H1 := by
  obtain ⟨C, hC⟩ := abc_sixth habc
  intro d D hd
  apply (Set.finite_Iic (C ^ 36 * D ^ 42)).subset
  rintro u ⟨hu, hcop, hr⟩
  exact (Nat.le_add_right u d).trans
    (cancel_height (by omega) (hC u d (u + d) hu hd hcop rfl) hr)

/-- Cancel the fifth power of the common factor g. -/
theorem remove_scale {g r D w : ℕ} (hg : 0 < g)
    (h : (g * r) ^ 6 ≤ D ^ 6 * (g * w) ^ 5) : r ^ 6 ≤ D ^ 6 * w ^ 5 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hg 5)
  calc
    g ^ 5 * r ^ 6 ≤ g ^ 6 * r ^ 6 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg (by decide))
    _ = (g * r) ^ 6 := (mul_pow _ _ _).symm
    _ ≤ D ^ 6 * (g * w) ^ 5 := h
    _ = g ^ 5 * (D ^ 6 * w ^ 5) := by rw [mul_pow, mul_left_comm]

theorem main : H1 → H2 → type_of% @Catalan.pillais_conjecture := by
  intro gaps normalize a b c ha hb hc
  let D := a * b * c
  let exceptional (v : ℕ) := {u : ℕ | 0 < u ∧ u.Coprime v ∧
    radical (u * v * (u + v)) ^ 6 ≤ D ^ 6 * (u + v) ^ 5}
  have hfin : (⋃ v ∈ Set.Icc 1 c, exceptional v).Finite :=
    (Set.finite_Icc 1 c).biUnion fun v hv => gaps v D hv.1
  obtain ⟨M, hM⟩ := hfin.bddAbove
  let B := c * (M + c)
  have hf := Set.finite_Iic B
  apply (hf.prod (hf.prod (hf.prod hf))).subset
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hpair, heq⟩
  -- Positivity of c rules out truncation of subtraction on ℕ.
  have hadd : a * x ^ n = b * y ^ m + c := by omega
  obtain ⟨g, u, v, hg, hu, hv, hcop, _, hgv, hgw, hr⟩ :=
    normalize a b c x y m n ha hb hc hx hy hm hn hpair hadd
  have hgc : g ≤ c := (Nat.le_mul_of_pos_right _ hv).trans_eq hgv
  have hvc : v ≤ c := (Nat.le_mul_of_pos_left _ hg).trans_eq hgv
  rw [← hgw] at hr
  have hex : u ∈ exceptional v := ⟨hu, hcop, remove_scale hg hr⟩
  have huM : u ≤ M :=
    hM (Set.mem_iUnion₂.mpr ⟨v, (show v ∈ Set.Icc 1 c from ⟨hv, hvc⟩), hex⟩)
  have hX : a * x ^ n ≤ B := hgw ▸ Nat.mul_le_mul hgc (Nat.add_le_add huM hvc)
  have hY : b * y ^ m ≤ B := by omega
  have hxn : x ^ n ≤ B := (Nat.le_mul_of_pos_left _ ha).trans hX
  have hym : y ^ m ≤ B := (Nat.le_mul_of_pos_left _ hb).trans hY
  change x ≤ B ∧ y ≤ B ∧ m ≤ B ∧ n ≤ B
  exact ⟨(Nat.le_pow (by omega : 0 < n)).trans hxn, (Nat.le_pow (by omega : 0 < m)).trans hym,
    (Nat.lt_pow_self hy).le.trans hym, (Nat.lt_pow_self hx).le.trans hxn⟩

end OMA.R_Catalan_pillais_conjecture_R3
