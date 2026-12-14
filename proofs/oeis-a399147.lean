/-
SPDX-License-Identifier: Apache-2.0
Formal statement by olenzma (upstream commit dbbeffa9f34d9e697380090ad7341a9114b028d0).
Proof from @alinamuliak (PR #253736, commit 3855c07798c69c61524ade0fbe2f399891fe7ca9).
Source: https://github.com/lefttosolve2/open-math-agents/blob/3855c07798c69c61524ade0fbe2f399891fe7ca9/proofs/oeis-a399147.lean
Changes: added source attribution and normalized line endings; removed unreachable/unused tactics flagged by linters and replaced deprecated push_neg with push Not.
-/

import OMAStatements.S_oeis_a399147

-- Problem: A399147: Number of distinct proper side-crossing points among regular polygons inscribed in a common circle and aligned by their side midpo
-- Upstream: formal-conjectures statements/oeis-a399147.lean:0 (declaration OMA.S_oeis_a399147.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)

namespace OMA399147

open Real

/-- Conjugation of a vanishing integer combination of roots of unity. -/
theorem gal_sum {ι : Type*} (s : Finset ι) (c : ι → ℤ) (k : ι → ℤ) (N t : ℕ) (hN : 0 < N)
    (ht : Nat.Coprime t N)
    (h : ∑ l ∈ s, (c l : ℂ) * (Complex.exp (2 * π * Complex.I / N)) ^ (k l) = 0) :
    ∑ l ∈ s, (c l : ℂ) * (Complex.exp (2 * π * Complex.I / N)) ^ ((t : ℤ) * k l) = 0 := by
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / N) with hζdef
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hζ1 : ζ ^ N = 1 := hζ.pow_eq_one
  have hz0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have key : ∀ (w : ℂ), w ^ N = 1 → w ≠ 0 → ∀ l, w ^ (k l) = w ^ ((k l % (N : ℤ)).toNat) := by
    intro w hw hw0 l
    have h1 : ((k l % (N : ℤ)).toNat : ℤ) = k l % N := Int.toNat_of_nonneg (Int.emod_nonneg _ hN0)
    have h2 : k l = (N : ℤ) * (k l / N) + ((k l % (N : ℤ)).toNat : ℤ) := by
      rw [h1]; exact (Int.mul_ediv_add_emod _ _).symm
    conv_lhs => rw [h2]
    rw [zpow_add₀ hw0, zpow_mul, zpow_natCast, hw, one_zpow, one_mul, zpow_natCast]
  let F : Polynomial ℚ := ∑ l ∈ s, Polynomial.C (c l : ℚ) * Polynomial.X ^ ((k l % (N : ℤ)).toNat)
  have hF : ∀ w : ℂ, Polynomial.aeval w F = ∑ l ∈ s, (c l : ℂ) * w ^ ((k l % (N : ℤ)).toNat) := by
    intro w
    simp [F, map_sum]
  have h0 : Polynomial.aeval ζ F = 0 := by
    rw [hF, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [key ζ hζ1 hz0]
  have hdvd : Polynomial.cyclotomic N ℚ ∣ F := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hN]
    exact minpoly.dvd ℚ ζ h0
  have hζt : IsPrimitiveRoot (ζ ^ t) N := hζ.pow_of_coprime t ht
  have hroot : Polynomial.aeval (ζ ^ t) (Polynomial.cyclotomic N ℚ) = 0 := by
    have : NeZero (N : ℂ) := ⟨by exact_mod_cast hN.ne'⟩
    have h3 : (Polynomial.cyclotomic N ℂ).IsRoot (ζ ^ t) := Polynomial.isRoot_cyclotomic_iff.mpr hζt
    rw [← Polynomial.map_cyclotomic N (algebraMap ℚ ℂ)] at h3
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact h3
  have h1 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hroot
  rw [hF] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h4 : ζ ^ ((t : ℤ) * k l) = (ζ ^ t) ^ (k l) := by rw [zpow_mul, zpow_natCast]
  have h5 : (ζ ^ t) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ1, one_pow]
  rw [h4, key (ζ ^ t) h5 (pow_ne_zero _ hz0)]

theorem zeta_zpow (N : ℕ) (k : ℤ) :
    (Complex.exp (2 * π * Complex.I / N)) ^ k
      = Complex.exp (((2 * π * k / N : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem zeta_sub (N : ℕ) (k : ℤ) :
    (Complex.exp (2 * π * Complex.I / N)) ^ k - (Complex.exp (2 * π * Complex.I / N)) ^ (-k)
      = 2 * Complex.I * ((Real.sin (2 * π * k / N) : ℝ) : ℂ) := by
  rw [zeta_zpow, zeta_zpow, Complex.exp_mul_I, Complex.exp_mul_I]
  have h : ((2 * π * ((-k : ℤ) : ℝ) / N : ℝ) : ℂ) = -((2 * π * (k : ℝ) / N : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

/-- Conjugation of a vanishing integer combination of sines of rational angles. -/
theorem gal_sin {ι : Type*} (s : Finset ι) (c : ι → ℤ) (k : ι → ℤ) (N t : ℕ) (hN : 0 < N)
    (ht : Nat.Coprime t N)
    (h : ∑ l ∈ s, (c l : ℝ) * Real.sin (2 * π * (k l : ℝ) / N) = 0) :
    ∑ l ∈ s, (c l : ℝ) * Real.sin (2 * π * (((t : ℤ) * k l : ℤ) : ℝ) / N) = 0 := by
  have conv : ∀ kk : ι → ℤ,
      ∑ x ∈ s ×ˢ (Finset.univ : Finset Bool),
        (((if x.2 then c x.1 else - c x.1 : ℤ)) : ℂ) *
          (Complex.exp (2 * π * Complex.I / N)) ^ (if x.2 then kk x.1 else - kk x.1)
      = 2 * Complex.I * ((∑ l ∈ s, (c l : ℝ) * Real.sin (2 * π * (kk l : ℝ) / N) : ℝ) : ℂ) := by
    intro kk
    rw [Finset.sum_product]
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := zeta_sub N (kk l)
    push_cast at this
    linear_combination (c l : ℂ) * this
  have h1 : ∑ x ∈ s ×ˢ (Finset.univ : Finset Bool),
        (((if x.2 then c x.1 else - c x.1 : ℤ)) : ℂ) *
          (Complex.exp (2 * π * Complex.I / N)) ^ (if x.2 then k x.1 else - k x.1) = 0 := by
    rw [conv k, h]; simp
  have h2 := gal_sum _ _ _ N t hN ht h1
  have h3 : ∀ x : ι × Bool, (t : ℤ) * (if x.2 then k x.1 else - k x.1)
      = (if x.2 then (t : ℤ) * k x.1 else - ((t : ℤ) * k x.1)) := by
    intro x; split_ifs <;> ring
  simp only [h3] at h2
  rw [conv (fun l => (t : ℤ) * k l)] at h2
  have h4 : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have h5 := (mul_eq_zero.mp h2).resolve_left h4
  exact_mod_cast h5



/-- Conjugation for a three term relation between cosines and sines of rational angles. -/
theorem gal_cs (N t : ℕ) (hN : 0 < N) (ht : Nat.Coprime t N) (α1 α2 α3 β1 β2 β3 : ℝ)
    (a1 a2 a3 b1 b2 b3 : ℤ)
    (h1 : α1 = 2 * π * (a1 : ℝ) / N) (h2 : α2 = 2 * π * (a2 : ℝ) / N)
    (h3 : α3 = 2 * π * (a3 : ℝ) / N) (g1 : β1 = 2 * π * (b1 : ℝ) / N)
    (g2 : β2 = 2 * π * (b2 : ℝ) / N) (g3 : β3 = 2 * π * (b3 : ℝ) / N)
    (h : cos α1 * sin β1 + cos α2 * sin β2 + cos α3 * sin β3 = 0) :
    cos (t * α1) * sin (t * β1) + cos (t * α2) * sin (t * β2) + cos (t * α3) * sin (t * β3)
      = 0 := by
  have ps : ∀ A B : ℝ, cos A * sin B = (sin (B + A) + sin (B - A)) / 2 := by
    intro A B; rw [sin_add, sin_sub]; ring
  have key := gal_sin (Finset.univ : Finset (Fin 6)) (fun _ => 1)
    ![b1 + a1, b1 - a1, b2 + a2, b2 - a2, b3 + a3, b3 - a3] N t hN ht ?_
  · simp [Fin.sum_univ_succ] at key
    have e : ∀ (x y : ℤ), (t : ℝ) * (2 * π * (y : ℝ) / N) + (t : ℝ) * (2 * π * (x : ℝ) / N)
        = 2 * π * ((t : ℝ) * ((y : ℝ) + (x : ℝ))) / N := by intros; ring
    have e' : ∀ (x y : ℤ), (t : ℝ) * (2 * π * (y : ℝ) / N) - (t : ℝ) * (2 * π * (x : ℝ) / N)
        = 2 * π * ((t : ℝ) * ((y : ℝ) - (x : ℝ))) / N := by intros; ring
    rw [ps, ps, ps, h1, h2, h3, g1, g2, g3, e, e, e, e', e', e']
    linarith
  · simp [Fin.sum_univ_succ]
    have e : ∀ (x y : ℤ), 2 * π * ((y : ℝ) + (x : ℝ)) / N
        = 2 * π * (y : ℝ) / N + 2 * π * (x : ℝ) / N := by intros; ring
    have e' : ∀ (x y : ℤ), 2 * π * ((y : ℝ) - (x : ℝ)) / N
        = 2 * π * (y : ℝ) / N - 2 * π * (x : ℝ) / N := by intros; ring
    rw [ps, ps, ps, h1, h2, h3, g1, g2, g3] at h
    rw [e, e, e, e', e', e']
    linarith

/-- A side of the polygon lies on a line at distance cos (π/m) from the centre, inside the disc. -/
theorem side_eq (m j : ℕ) (hm : 3 ≤ m) (p : ℝ × ℝ)
    (hp : p ∈ openSegment ℝ (OMA.S_oeis_a399147.vertex m j) (OMA.S_oeis_a399147.vertex m (j + 1))) :
    p.1 * cos (2 * π * ((j : ℝ) + 1) / m) + p.2 * sin (2 * π * ((j : ℝ) + 1) / m) = cos (π / m)
      ∧ p.1 ^ 2 + p.2 ^ 2 < 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set f : ℝ := 2 * π * ((j : ℝ) + 1) / m with hf
  set δ : ℝ := π / m with hδ
  have e1 : (2 * (j : ℝ) + 1) * π / m = f - δ := by rw [hf, hδ]; ring
  have e2 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * π / m = f + δ := by rw [hf, hδ]; push_cast; ring
  have hδpos : 0 < δ := by positivity
  have hδlt : δ < π := by
    rw [hδ, div_lt_iff₀ hm0]
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hsin : 0 < sin δ := Real.sin_pos_of_pos_of_lt_pi hδpos hδlt
  simp only [OMA.S_oeis_a399147.vertex, e1, e2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have c1 := cos_sq_add_sin_sq f
  constructor
  · rw [cos_sub, cos_add, sin_sub, sin_add]
    linear_combination ((a + b) * cos δ) * c1 + cos δ * hab
  · have k1 := cos_sq_add_sin_sq (f - δ)
    have k2 := cos_sq_add_sin_sq (f + δ)
    have k3 : cos (f - δ) * cos (f + δ) + sin (f - δ) * sin (f + δ) = 1 - 2 * sin δ ^ 2 := by
      have e : f - δ - (f + δ) = -(2 * δ) := by ring
      rw [← cos_sub, e, cos_neg, cos_two_mul]
      linarith [sin_sq_add_cos_sq δ]
    have : (a * cos (f - δ) + b * cos (f + δ)) ^ 2 + (a * sin (f - δ) + b * sin (f + δ)) ^ 2
        = 1 - 4 * a * b * sin δ ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      linear_combination (a ^ 2) * k1 + ((1 - a) ^ 2) * k2 + (2 * a * (1 - a)) * k3
    rw [this]
    have : 0 < a * b * sin δ ^ 2 := by positivity
    linarith

theorem cyc_zero (x y f1 f2 f3 : ℝ) :
    (x * cos f1 + y * sin f1) * sin (f2 - f3) + (x * cos f2 + y * sin f2) * sin (f3 - f1)
      + (x * cos f3 + y * sin f3) * sin (f1 - f2) = 0 := by
  simp only [sin_sub]; ring

/-- Two lines through a common point with parallel normals and positive offsets coincide. -/
theorem par (x y f g c d : ℝ) (h1 : x * cos f + y * sin f = c) (h2 : x * cos g + y * sin g = d)
    (hc : 0 < c) (hd : 0 < d) (hs : sin (f - g) = 0) : c = d := by
  have e1 : cos f = cos g * cos (f - g) - sin g * sin (f - g) := by
    rw [← cos_add]; congr 1; ring
  have e2 : sin f = sin g * cos (f - g) + cos g * sin (f - g) := by
    rw [← sin_add]; congr 1; ring
  have e3 : c = cos (f - g) * d := by
    rw [← h1, ← h2, e1, e2, hs]; ring
  have e4 : cos (f - g) ^ 2 = 1 := by
    have := sin_sq_add_cos_sq (f - g)
    rw [hs] at this
    linarith
  have e5 : (cos (f - g) - 1) * (cos (f - g) + 1) = 0 := by linear_combination e4
  rcases mul_eq_zero.mp e5 with h | h
  · have h : cos (f - g) = 1 := by linarith
    rw [e3, h, one_mul]
  · have h : cos (f - g) = -1 := by linarith
    rw [e3, h] at hc
    linarith

theorem pm_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem pm_pow (n : ℕ) : ((-1 : ℝ)) ^ n = 1 ∨ ((-1 : ℝ)) ^ n = -1 := neg_one_pow_eq_or ℝ n

theorem cos_shift (m d K u : ℕ) (hm : 0 < m) (h : 2 * K = m * d) (hd : Odd d) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      cos (((u + K : ℕ) : ℝ) * (π / m)) = ε * sin ((u : ℝ) * (π / m)) := by
  obtain ⟨e, rfl⟩ := hd
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hK : (K : ℝ) * (π / m) = π / 2 + e * π := by
    have : (2 : ℝ) * K = m * (2 * e + 1) := by exact_mod_cast h
    rw [mul_div_assoc', div_eq_iff hm0]
    linear_combination (π / 2) * this
  refine ⟨-(-1) ^ e, ?_, ?_⟩
  · rcases neg_one_pow_eq_or ℝ e with h | h <;> simp [h]
  · have : ((u + K : ℕ) : ℝ) * (π / m) = (u * (π / m) + π / 2) + e * π := by
      push_cast; linear_combination hK
    rw [this, cos_add_nat_mul_pi, cos_add_pi_div_two]; ring

theorem sin_shift (x : ℝ) (a b : ℕ) :
    sin (x + a * π - b * π) = (-1) ^ a * (-1) ^ b * sin x := by
  rw [sin_sub_nat_mul_pi, sin_add_nat_mul_pi]; ring

theorem conjT (m1 m2 m3 k1 k2 k3 t : ℕ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3)
    (ht : Nat.Coprime t (2 * m1 * m2 * m3)) (g1 g2 g3 f1 f2 f3 : ℝ)
    (hg1 : g1 = π / m1) (hg2 : g2 = π / m2) (hg3 : g3 = π / m3)
    (hf1 : f1 = 2 * π * k1 / m1) (hf2 : f2 = 2 * π * k2 / m2) (hf3 : f3 = 2 * π * k3 / m3)
    (h : cos g1 * sin (f2 - f3) + cos g2 * sin (f3 - f1) + cos g3 * sin (f1 - f2) = 0) :
    cos (t * g1) * sin (t * (f2 - f3)) + cos (t * g2) * sin (t * (f3 - f1))
      + cos (t * g3) * sin (t * (f1 - f2)) = 0 := by
  have e1 : (m1 : ℝ) ≠ 0 := by positivity
  have e2 : (m2 : ℝ) ≠ 0 := by positivity
  have e3 : (m3 : ℝ) ≠ 0 := by positivity
  refine gal_cs (2 * m1 * m2 * m3) t (by positivity) ht g1 g2 g3 (f2 - f3) (f3 - f1) (f1 - f2)
    (m2 * m3) (m1 * m3) (m1 * m2)
    (k2 * (2 * m1 * m3) - k3 * (2 * m1 * m2)) (k3 * (2 * m1 * m2) - k1 * (2 * m2 * m3))
    (k1 * (2 * m2 * m3) - k2 * (2 * m1 * m3)) ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals (simp only [hg1, hg2, hg3, hf1, hf2, hf3]; push_cast; field_simp; try ring)

theorem caseK (m1 m2 m3 k1 k2 k3 d1 d2 d3 K u : ℕ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3)
    (hK1 : 2 * K = m1 * d1) (hK2 : 2 * K = m2 * d2) (hK3 : 2 * K = m3 * d3)
    (hd1 : Odd d1) (hd2 : Odd d2) (hd3 : Odd d3)
    (ht : Nat.Coprime (u + K) (2 * m1 * m2 * m3)) (g1 g2 g3 f1 f2 f3 : ℝ)
    (hg1 : g1 = π / m1) (hg2 : g2 = π / m2) (hg3 : g3 = π / m3)
    (hf1 : f1 = 2 * π * k1 / m1) (hf2 : f2 = 2 * π * k2 / m2) (hf3 : f3 = 2 * π * k3 / m3)
    (h : cos g1 * sin (f2 - f3) + cos g2 * sin (f3 - f1) + cos g3 * sin (f1 - f2) = 0) :
    ∃ η1 η2 η3 : ℝ, (η1 = 1 ∨ η1 = -1) ∧ (η2 = 1 ∨ η2 = -1) ∧ (η3 = 1 ∨ η3 = -1) ∧
      η1 * sin (u * g1) * sin (u * (f2 - f3)) + η2 * sin (u * g2) * sin (u * (f3 - f1))
        + η3 * sin (u * g3) * sin (u * (f1 - f2)) = 0 := by
  have key := conjT m1 m2 m3 k1 k2 k3 (u + K) h1 h2 h3 ht g1 g2 g3 f1 f2 f3
    hg1 hg2 hg3 hf1 hf2 hf3 h
  obtain ⟨ε1, he1, hc1⟩ := cos_shift m1 d1 K u h1 hK1 hd1
  obtain ⟨ε2, he2, hc2⟩ := cos_shift m2 d2 K u h2 hK2 hd2
  obtain ⟨ε3, he3, hc3⟩ := cos_shift m3 d3 K u h3 hK3 hd3
  rw [← hg1] at hc1
  rw [← hg2] at hc2
  rw [← hg3] at hc3
  have e1 : (m1 : ℝ) ≠ 0 := by positivity
  have e2 : (m2 : ℝ) ≠ 0 := by positivity
  have e3 : (m3 : ℝ) ≠ 0 := by positivity
  have hs : ∀ (fa fb : ℝ) (na nb : ℕ), (K : ℝ) * fa = na * π → (K : ℝ) * fb = nb * π →
      sin (((u + K : ℕ) : ℝ) * (fa - fb)) = (-1) ^ na * (-1) ^ nb * sin (u * (fa - fb)) := by
    intro fa fb na nb ha hb
    have : ((u + K : ℕ) : ℝ) * (fa - fb) = u * (fa - fb) + na * π - nb * π := by
      push_cast; linear_combination ha - hb
    rw [this, sin_shift]
  have q1 : (K : ℝ) * f1 = ((k1 * d1 : ℕ) : ℝ) * π := by
    have : (2 : ℝ) * K = m1 * d1 := by exact_mod_cast hK1
    rw [hf1]; push_cast; rw [mul_div_assoc', div_eq_iff e1]; linear_combination (π * k1) * this
  have q2 : (K : ℝ) * f2 = ((k2 * d2 : ℕ) : ℝ) * π := by
    have : (2 : ℝ) * K = m2 * d2 := by exact_mod_cast hK2
    rw [hf2]; push_cast; rw [mul_div_assoc', div_eq_iff e2]; linear_combination (π * k2) * this
  have q3 : (K : ℝ) * f3 = ((k3 * d3 : ℕ) : ℝ) * π := by
    have : (2 : ℝ) * K = m3 * d3 := by exact_mod_cast hK3
    rw [hf3]; push_cast; rw [mul_div_assoc', div_eq_iff e3]; linear_combination (π * k3) * this
  rw [hc1, hc2, hc3, hs f2 f3 _ _ q2 q3, hs f3 f1 _ _ q3 q1, hs f1 f2 _ _ q1 q2] at key
  refine ⟨ε1 * ((-1) ^ (k2 * d2) * (-1) ^ (k3 * d3)), ε2 * ((-1) ^ (k3 * d3) * (-1) ^ (k1 * d1)),
    ε3 * ((-1) ^ (k1 * d1) * (-1) ^ (k2 * d2)), pm_mul he1 (pm_mul (pm_pow _) (pm_pow _)),
    pm_mul he2 (pm_mul (pm_pow _) (pm_pow _)), pm_mul he3 (pm_mul (pm_pow _) (pm_pow _)), ?_⟩
  linear_combination key

theorem caseA (m1 m2 m3 k1 k2 k3 d1 d2 d3 L : ℕ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3)
    (hL1 : L = m1 * d1) (hL2 : L = m2 * d2) (hL3 : L = m3 * d3)
    (ht : Nat.Coprime (1 + L) (2 * m1 * m2 * m3)) (g1 g2 g3 f1 f2 f3 : ℝ)
    (hg1 : g1 = π / m1) (hg2 : g2 = π / m2) (hg3 : g3 = π / m3)
    (hf1 : f1 = 2 * π * k1 / m1) (hf2 : f2 = 2 * π * k2 / m2) (hf3 : f3 = 2 * π * k3 / m3)
    (h : cos g1 * sin (f2 - f3) + cos g2 * sin (f3 - f1) + cos g3 * sin (f1 - f2) = 0) :
    (-1) ^ d1 * (cos g1 * sin (f2 - f3)) + (-1) ^ d2 * (cos g2 * sin (f3 - f1))
      + (-1) ^ d3 * (cos g3 * sin (f1 - f2)) = 0 := by
  have key := conjT m1 m2 m3 k1 k2 k3 (1 + L) h1 h2 h3 ht g1 g2 g3 f1 f2 f3
    hg1 hg2 hg3 hf1 hf2 hf3 h
  have e1 : (m1 : ℝ) ≠ 0 := by positivity
  have e2 : (m2 : ℝ) ≠ 0 := by positivity
  have e3 : (m3 : ℝ) ≠ 0 := by positivity
  have hc : ∀ (g : ℝ) (m d : ℕ), (m : ℝ) ≠ 0 → g = π / m → L = m * d →
      cos (((1 + L : ℕ) : ℝ) * g) = (-1) ^ d * cos g := by
    intro g m d hm hg hL
    have : ((1 + L : ℕ) : ℝ) * g = g + d * π := by
      rw [hL, hg]; push_cast; field_simp
    rw [this, cos_add_nat_mul_pi]
  have hs : ∀ (fa fb : ℝ) (na nb : ℕ), (L : ℝ) * fa = ((2 * na : ℕ) : ℝ) * π →
      (L : ℝ) * fb = ((2 * nb : ℕ) : ℝ) * π →
      sin (((1 + L : ℕ) : ℝ) * (fa - fb)) = sin (fa - fb) := by
    intro fa fb na nb ha hb
    have : ((1 + L : ℕ) : ℝ) * (fa - fb)
        = (fa - fb) + ((2 * na : ℕ) : ℝ) * π - ((2 * nb : ℕ) : ℝ) * π := by
      push_cast; push_cast at ha hb; linear_combination ha - hb
    rw [this, sin_shift, (even_two_mul na).neg_one_pow, (even_two_mul nb).neg_one_pow]; ring
  have q1 : (L : ℝ) * f1 = ((2 * (k1 * d1) : ℕ) : ℝ) * π := by
    rw [hf1, hL1]; push_cast; field_simp
  have q2 : (L : ℝ) * f2 = ((2 * (k2 * d2) : ℕ) : ℝ) * π := by
    rw [hf2, hL2]; push_cast; field_simp
  have q3 : (L : ℝ) * f3 = ((2 * (k3 * d3) : ℕ) : ℝ) * π := by
    rw [hf3, hL3]; push_cast; field_simp
  rw [hc g1 m1 d1 e1 hg1 hL1, hc g2 m2 d2 e2 hg2 hL2, hc g3 m3 d3 e3 hg3 hL3,
    hs f2 f3 _ _ q2 q3, hs f3 f1 _ _ q3 q1, hs f1 f2 _ _ q1 q2] at key
  linear_combination key



theorem signA (a b c e1 e2 e3 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (he3 : e3 = 1 ∨ e3 = -1) (h0 : a + b + c = 0) (h1 : e1 * a + e2 * b + e3 * c = 0)
    (hne : ¬(e1 = e2 ∧ e2 = e3)) : a = 0 ∨ b = 0 ∨ c = 0 := by
  rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> rcases he3 with rfl | rfl <;>
    first
    | exact absurd ⟨rfl, rfl⟩ hne
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; linarith)

theorem sin3 (A B : ℝ) : sin (2 * A) + sin (2 * B) - sin (2 * A + 2 * B)
    = 4 * sin A * sin B * sin (A + B) := by
  rw [sin_add (2 * A), sin_add A, sin_two_mul, sin_two_mul, cos_two_mul, cos_two_mul]
  linear_combination (-4 * sin A * cos A) * cos_sq_add_sin_sq B
    + (-4 * sin B * cos B) * cos_sq_add_sin_sq A

theorem realB0 (x y f1 f2 f3 c1 c2 c3 : ℝ) (l1 : x * cos f1 + y * sin f1 = c1)
    (l2 : x * cos f2 + y * sin f2 = c2) (l3 : x * cos f3 + y * sin f3 = c3)
    (hQ : x ^ 2 + y ^ 2 < 1)
    (n1 : sin (f2 - f3) ≠ 0) (n2 : sin (f3 - f1) ≠ 0) (n3 : sin (f1 - f2) ≠ 0)
    (h : (2 * c1 ^ 2 - 1) * sin (2 * f2 - 2 * f3) + (2 * c2 ^ 2 - 1) * sin (2 * f3 - 2 * f1)
      + (2 * c3 ^ 2 - 1) * sin (2 * f1 - 2 * f2) = 0) : False := by
  have e : ∀ f c : ℝ, x * cos f + y * sin f = c →
      2 * c ^ 2 - 1 = (x ^ 2 - y ^ 2) * cos (2 * f) + (2 * x * y) * sin (2 * f)
        - (1 - x ^ 2 - y ^ 2) := by
    intro f c l
    rw [← l, cos_two_mul, sin_two_mul]
    linear_combination (2 * y ^ 2) * cos_sq_add_sin_sq f
  have z := cyc_zero (x ^ 2 - y ^ 2) (2 * x * y) (2 * f1) (2 * f2) (2 * f3)
  rw [e f1 c1 l1, e f2 c2 l2, e f3 c3 l3] at h
  have s3 := sin3 (f2 - f3) (f3 - f1)
  have a1 : 2 * (f2 - f3) = 2 * f2 - 2 * f3 := by ring
  have a2 : 2 * (f3 - f1) = 2 * f3 - 2 * f1 := by ring
  have a3 : 2 * f2 - 2 * f3 + (2 * f3 - 2 * f1) = -(2 * f1 - 2 * f2) := by ring
  have a4 : f2 - f3 + (f3 - f1) = -(f1 - f2) := by ring
  rw [a1, a2, a3, a4, sin_neg, sin_neg] at s3
  have hprod : sin (f2 - f3) * sin (f3 - f1) * sin (f1 - f2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero n1 n2) n3
  have : (1 - x ^ 2 - y ^ 2) * (sin (f2 - f3) * sin (f3 - f1) * sin (f1 - f2)) = 0 := by
    linear_combination ((1 - x ^ 2 - y ^ 2) / 4) * s3 - (1 / 4 : ℝ) * (z - h)
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact hprod h'

theorem quad3 (A B D C1 S1 C2 S2 C3 S3 : ℝ)
    (E1 : A * C1 ^ 2 + 2 * B * (C1 * S1) + D * S1 ^ 2 = 0)
    (E2 : A * C2 ^ 2 + 2 * B * (C2 * S2) + D * S2 ^ 2 = 0)
    (E3 : A * C3 ^ 2 + 2 * B * (C3 * S3) + D * S3 ^ 2 = 0)
    (n12 : S1 * C2 - C1 * S2 ≠ 0) (n23 : S2 * C3 - C2 * S3 ≠ 0) (n31 : S3 * C1 - C3 * S1 ≠ 0) :
    A = 0 ∧ B = 0 ∧ D = 0 := by
  have hV : (S1 * C2 - C1 * S2) * (S2 * C3 - C2 * S3) * (S3 * C1 - C3 * S1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero n12 n23) n31
  have hA : A * ((S1 * C2 - C1 * S2) * (S2 * C3 - C2 * S3) * (S3 * C1 - C3 * S1)) = 0 := by
    linear_combination (C2 * S2 * S3 ^ 2 - C3 * S3 * S2 ^ 2) * E1
      - (C1 * S1 * S3 ^ 2 - C3 * S3 * S1 ^ 2) * E2 + (C1 * S1 * S2 ^ 2 - C2 * S2 * S1 ^ 2) * E3
  have hB : 2 * B * ((S1 * C2 - C1 * S2) * (S2 * C3 - C2 * S3) * (S3 * C1 - C3 * S1)) = 0 := by
    linear_combination -(C2 ^ 2 * S3 ^ 2 - C3 ^ 2 * S2 ^ 2) * E1
      + (C1 ^ 2 * S3 ^ 2 - C3 ^ 2 * S1 ^ 2) * E2 - (C1 ^ 2 * S2 ^ 2 - C2 ^ 2 * S1 ^ 2) * E3
  have hD : D * ((S1 * C2 - C1 * S2) * (S2 * C3 - C2 * S3) * (S3 * C1 - C3 * S1)) = 0 := by
    linear_combination (C2 ^ 2 * C3 * S3 - C3 ^ 2 * C2 * S2) * E1
      - (C1 ^ 2 * C3 * S3 - C3 ^ 2 * C1 * S1) * E2 + (C1 ^ 2 * C2 * S2 - C2 ^ 2 * C1 * S1) * E3
  refine ⟨(mul_eq_zero.mp hA).resolve_right hV, ?_, (mul_eq_zero.mp hD).resolve_right hV⟩
  have := (mul_eq_zero.mp hB).resolve_right hV
  linarith

theorem realB2 (x y C1 S1 C2 S2 C3 S3 c1 c2 c3 e1 e2 e3 : ℝ)
    (u1 : C1 ^ 2 + S1 ^ 2 = 1) (u2 : C2 ^ 2 + S2 ^ 2 = 1) (u3 : C3 ^ 2 + S3 ^ 2 = 1)
    (l1 : x * C1 + y * S1 = c1) (l2 : x * C2 + y * S2 = c2) (l3 : x * C3 + y * S3 = c3)
    (p1 : c1 ^ 2 + e1 ^ 2 = 1) (p2 : c2 ^ 2 + e2 ^ 2 = 1) (p3 : c3 ^ 2 + e3 ^ 2 = 1)
    (hQ : x ^ 2 + y ^ 2 < 1)
    (n12 : S1 * C2 - C1 * S2 ≠ 0) (n23 : S2 * C3 - C2 * S3 ≠ 0) (n31 : S3 * C1 - C3 * S1 ≠ 0)
    (h : e1 * (S2 * C3 - C2 * S3) + e2 * (S3 * C1 - C3 * S1) + e3 * (S1 * C2 - C1 * S2) = 0) :
    False := by
  obtain ⟨x', y', q1, q2, q3⟩ : ∃ x' y' : ℝ, x' * C1 + y' * S1 = e1 ∧ x' * C2 + y' * S2 = e2
      ∧ x' * C3 + y' * S3 = e3 := by
    refine ⟨(e2 * S1 - e1 * S2) / (S1 * C2 - C1 * S2),
      (C2 * e1 - C1 * e2) / (S1 * C2 - C1 * S2), ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff n12]; ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff n12]; ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff n12]
      linear_combination (-1 : ℝ) * h
  have E : ∀ C S c e : ℝ, C ^ 2 + S ^ 2 = 1 → x * C + y * S = c → x' * C + y' * S = e →
      c ^ 2 + e ^ 2 = 1 →
      (x ^ 2 + x' ^ 2 - 1) * C ^ 2 + 2 * (x * y + x' * y') * (C * S)
        + (y ^ 2 + y' ^ 2 - 1) * S ^ 2 = 0 := by
    intro C S c e u l q p
    rw [← l, ← q] at p
    linear_combination p - u
  obtain ⟨ha, hb, hd⟩ := quad3 _ _ _ C1 S1 C2 S2 C3 S3 (E _ _ _ _ u1 l1 q1 p1)
    (E _ _ _ _ u2 l2 q2 p2) (E _ _ _ _ u3 l3 q3 p3) n12 n23 n31
  have : x ^ 2 + y ^ 2 = 1 := by
    linear_combination (x * y - x' * y') * hb + y' ^ 2 * ha + (1 - x ^ 2) * hd
  linarith


theorem wprod (κ p t : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hp : 0 < p) (ht : 0 < t)
    (wp : 3 * (p ^ 2 + κ) ^ 2 ≤ ((1 - κ) * p) ^ 2)
    (wt : 3 * (t ^ 2 + κ) ^ 2 ≤ ((1 - κ) * t) ^ 2) :
    p ^ 2 * t ^ 2 + κ ^ 2 ≤ p * t * ((1 - κ) ^ 2 - 6 * κ) / 3 := by
  have h := mul_le_mul wp wt (by positivity) (by positivity)
  have hsq : (3 * ((p ^ 2 + κ) * (t ^ 2 + κ))) ^ 2 ≤ ((1 - κ) ^ 2 * (p * t)) ^ 2 := by
    calc (3 * ((p ^ 2 + κ) * (t ^ 2 + κ))) ^ 2
        = 3 * (p ^ 2 + κ) ^ 2 * (3 * (t ^ 2 + κ) ^ 2) := by ring
      _ ≤ ((1 - κ) * p) ^ 2 * ((1 - κ) * t) ^ 2 := h
      _ = ((1 - κ) ^ 2 * (p * t)) ^ 2 := by ring
  have h1 : 0 ≤ 3 * ((p ^ 2 + κ) * (t ^ 2 + κ)) := by positivity
  have h2 : 0 ≤ (1 - κ) ^ 2 * (p * t) := by positivity
  have h3 := sq_le_sq.mp hsq
  rw [abs_of_nonneg h1, abs_of_nonneg h2] at h3
  have h4 := mul_nonneg hκ0.le (sq_nonneg (p - t))
  nlinarith

theorem Wpos (κ p q t : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hp : 0 < p) (hq : 0 < q) (ht : 0 < t)
    (wp : 3 * (p ^ 2 + κ) ^ 2 ≤ ((1 - κ) * p) ^ 2)
    (wq : 3 * (q ^ 2 + κ) ^ 2 ≤ ((1 - κ) * q) ^ 2)
    (wt : 3 * (t ^ 2 + κ) ^ 2 ≤ ((1 - κ) * t) ^ 2) :
    q * (p ^ 2 * t ^ 2 + κ ^ 2) + p * (q ^ 2 * t ^ 2 + κ ^ 2)
      < p ^ 2 * q ^ 2 * t + κ ^ 2 * t + (1 + 4 * κ + κ ^ 2) * (p * q * t) := by
  have A1 := mul_le_mul_of_nonneg_left (wprod κ p t hκ0 hκ1 hp ht wp wt) hq.le
  have A2 := mul_le_mul_of_nonneg_left (wprod κ q t hκ0 hκ1 hq ht wq wt) hp.le
  have P1 : 0 < p ^ 2 * q ^ 2 * t := by positivity
  have P2 : 0 < κ ^ 2 * t := by positivity
  have P3 : 0 < p * q * t * (1 + 28 * κ + κ ^ 2) / 3 := by positivity
  nlinarith

theorem wneg (κ T : ℝ) (w : 3 * (T ^ 2 + κ) ^ 2 ≤ ((1 - κ) * T) ^ 2) :
    3 * ((-T) ^ 2 + κ) ^ 2 ≤ ((1 - κ) * (-T)) ^ 2 := by
  rw [neg_sq, mul_neg, neg_sq]; exact w

theorem Wne (κ T1 T2 T3 : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (w1 : 3 * (T1 ^ 2 + κ) ^ 2 ≤ ((1 - κ) * T1) ^ 2)
    (w2 : 3 * (T2 ^ 2 + κ) ^ 2 ≤ ((1 - κ) * T2) ^ 2)
    (w3 : 3 * (T3 ^ 2 + κ) ^ 2 ≤ ((1 - κ) * T3) ^ 2) :
    (T1 * T2 + T1 * T3 + T2 * T3) * (T1 * T2 * T3) + (1 + 4 * κ + κ ^ 2) * (T1 * T2 * T3)
      + κ ^ 2 * (T1 + T2 + T3) ≠ 0 := by
  have nz : ∀ T : ℝ, 3 * (T ^ 2 + κ) ^ 2 ≤ ((1 - κ) * T) ^ 2 → T ≠ 0 := by
    intro T w h
    rw [h] at w
    have : 0 < κ ^ 2 := by positivity
    nlinarith
  rcases lt_or_gt_of_ne (nz T1 w1) with a1 | a1 <;>
  rcases lt_or_gt_of_ne (nz T2 w2) with a2 | a2 <;>
  rcases lt_or_gt_of_ne (nz T3 w3) with a3 | a3
  · have b1 := neg_pos.mpr a1
    have b2 := neg_pos.mpr a2
    have b3 := neg_pos.mpr a3
    have : 0 < ((-T1) * (-T2) + (-T1) * (-T3) + (-T2) * (-T3)) * ((-T1) * (-T2) * (-T3))
        + (1 + 4 * κ + κ ^ 2) * ((-T1) * (-T2) * (-T3)) + κ ^ 2 * ((-T1) + (-T2) + (-T3)) := by
      positivity
    apply ne_of_lt
    linarith
  · have := Wpos κ (-T1) (-T2) T3 hκ0 hκ1 (neg_pos.mpr a1) (neg_pos.mpr a2) a3
      (wneg κ T1 w1) (wneg κ T2 w2) w3
    apply ne_of_gt
    linarith
  · have := Wpos κ (-T1) (-T3) T2 hκ0 hκ1 (neg_pos.mpr a1) (neg_pos.mpr a3) a2
      (wneg κ T1 w1) (wneg κ T3 w3) w2
    apply ne_of_gt
    linarith
  · have := Wpos κ T2 T3 (-T1) hκ0 hκ1 a2 a3 (neg_pos.mpr a1) w2 w3 (wneg κ T1 w1)
    apply ne_of_lt
    linarith
  · have := Wpos κ (-T2) (-T3) T1 hκ0 hκ1 (neg_pos.mpr a2) (neg_pos.mpr a3) a1
      (wneg κ T2 w2) (wneg κ T3 w3) w1
    apply ne_of_gt
    linarith
  · have := Wpos κ T1 T3 (-T2) hκ0 hκ1 a1 a3 (neg_pos.mpr a2) w1 w3 (wneg κ T2 w2)
    apply ne_of_lt
    linarith
  · have := Wpos κ T1 T2 (-T3) hκ0 hκ1 a1 a2 (neg_pos.mpr a3) w1 w2 (wneg κ T3 w3)
    apply ne_of_lt
    linarith
  · apply ne_of_gt
    positivity

theorem bridge_alg (r κ C S cψ sψ cg sg : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hr0 : 0 < r)
    (hr1 : r < 1) (hrκ : r * (1 + κ) = 1 - κ) (u : C ^ 2 + S ^ 2 = 1)
    (F1 : C * cψ + S * sψ = cg) (F2 : sψ * C - cψ * S = sg) (l : r * cψ = cg) (hcg : 0 < cg)
    (hw : 3 * sg ^ 2 ≤ cg ^ 2) :
    ∃ T ν : ℝ, ν ≠ 0 ∧ 3 * (T ^ 2 + κ) ^ 2 ≤ ((1 - κ) * T) ^ 2 ∧ cψ = ν * ((1 + κ) * T) ∧
      sψ = ν * (T ^ 2 - κ) ∧ 2 * sg * cg = -(ν ^ 2 * (2 * (1 - κ) * T * (T ^ 2 + κ))) := by
  have e1 : (C - r) * cψ + S * sψ = 0 := by linear_combination F1 - l
  have hcψ0 : cψ ≠ 0 := by
    intro h; rw [h, mul_zero] at l; linarith
  have hS : S ≠ 0 := by
    intro h
    rw [h] at e1 u
    rcases mul_eq_zero.mp (by linarith : (C - r) * cψ = 0) with h' | h'
    · have : C = r := by linarith
      rw [this] at u
      nlinarith
    · exact hcψ0 h'
  have h1C : 1 + C ≠ 0 := by
    intro h
    have hC : C = -1 := by linarith
    rw [hC] at u
    have : S ^ 2 = 0 := by linarith
    exact hS ((pow_eq_zero_iff (two_ne_zero)).mp this)
  obtain ⟨T, hT⟩ : ∃ T, T = S / (1 + C) := ⟨_, rfl⟩
  have hTS : T * (1 + C) = S := by rw [hT]; exact div_mul_cancel₀ S h1C
  have h2 : (1 - C - T ^ 2 * (1 + C)) * (1 + C) = 0 := by
    linear_combination (-1 : ℝ) * u - (T * (1 + C) + S) * hTS
  have hC : 1 - C = T ^ 2 * (1 + C) := by
    have := (mul_eq_zero.mp h2).resolve_right h1C
    linarith
  have hT0 : T ≠ 0 := by
    intro h; rw [h, zero_mul] at hTS; exact hS hTS.symm
  have h3 : (1 + C) * ((κ - T ^ 2) * cψ + (1 + κ) * T * sψ) = 0 := by
    linear_combination (1 + κ) * e1 + cψ * hC + cψ * hrκ + (1 + κ) * sψ * hTS
  have h4 := (mul_eq_zero.mp h3).resolve_left h1C
  have hne : (1 + κ) * T ≠ 0 := mul_ne_zero (by linarith) hT0
  obtain ⟨ν, hν⟩ : ∃ ν, ν = cψ / ((1 + κ) * T) := ⟨_, rfl⟩
  have hcψ : cψ = ν * ((1 + κ) * T) := by rw [hν, div_mul_cancel₀ _ hne]
  have hν0 : ν ≠ 0 := by rw [hν]; exact div_ne_zero hcψ0 hne
  have hsψ : sψ = ν * (T ^ 2 - κ) := by
    rw [hν, div_mul_eq_mul_div, eq_div_iff hne]; linear_combination h4
  have F2' := F2
  rw [hsψ, hcψ, ← hTS] at F2'
  have hsg : sg = -(ν * (T ^ 2 + κ)) := by linear_combination (-1 : ℝ) * F2' + ν * κ * hC
  have hcg' : cg = ν * ((1 - κ) * T) := by
    rw [hcψ] at l
    linear_combination (-1 : ℝ) * l + ν * T * hrκ
  refine ⟨T, ν, hν0, ?_, hcψ, hsψ, ?_⟩
  · have hw' : ν ^ 2 * (3 * (T ^ 2 + κ) ^ 2) ≤ ν ^ 2 * ((1 - κ) * T) ^ 2 := by
      have := hw
      rw [hsg, hcg'] at this
      linarith
    exact le_of_mul_le_mul_left hw' (by positivity)
  · rw [hsg, hcg']; ring

theorem bridge (r κ ψ γ η : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hr0 : 0 < r)
    (hr1 : r < 1) (hrκ : r * (1 + κ) = 1 - κ) (hγ0 : 0 < γ) (hγ1 : γ ≤ π / 6)
    (hη : η = 1 ∨ η = -1) (l : r * cos ψ = cos γ) :
    ∃ T ν : ℝ, ν ≠ 0 ∧ 3 * (T ^ 2 + κ) ^ 2 ≤ ((1 - κ) * T) ^ 2 ∧ cos ψ = ν * ((1 + κ) * T) ∧
      sin ψ = ν * (T ^ 2 - κ) ∧
      η * sin (2 * γ) = -(ν ^ 2 * (2 * (1 - κ) * T * (T ^ 2 + κ))) := by
  have cg : cos (η * γ) = cos γ := by rcases hη with rfl | rfl <;> simp
  have sg : sin (η * γ) = η * sin γ := by rcases hη with rfl | rfl <;> simp
  have ea : ψ - (ψ - η * γ) = η * γ := by ring
  have F1 := cos_sub ψ (ψ - η * γ)
  have F2 := sin_sub ψ (ψ - η * γ)
  rw [ea, cg] at F1
  rw [ea, sg] at F2
  have hcpos : 0 < cos γ :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hw : 3 * (η * sin γ) ^ 2 ≤ cos γ ^ 2 := by
    have hs1 : sin γ ≤ 1 / 2 := by
      have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hγ1
      rwa [sin_pi_div_six] at this
    have hs0 : 0 ≤ sin γ := (sin_pos_of_pos_of_lt_pi hγ0 (by linarith [pi_pos])).le
    have hη2 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
    have hp := sin_sq_add_cos_sq γ
    have : sin γ ^ 2 ≤ 1 / 4 := by nlinarith
    rw [mul_pow, hη2]; nlinarith
  obtain ⟨T, ν, h1, h2, h3, h4, h5⟩ := bridge_alg r κ (cos (ψ - η * γ)) (sin (ψ - η * γ))
    (cos ψ) (sin ψ) (cos γ) (η * sin γ) hκ0 hκ1 hr0 hr1 hrκ (cos_sq_add_sin_sq _)
    (by linarith [F1]) (by linarith [F2]) l hcpos hw
  refine ⟨T, ν, h1, h2, h3, h4, ?_⟩
  rw [sin_two_mul, ← h5]; ring

set_option maxHeartbeats 1600000 in
theorem realB1 (r ψ1 ψ2 ψ3 γ1 γ2 γ3 η1 η2 η3 : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (a1 : 0 < γ1) (b1 : γ1 ≤ π / 6) (a2 : 0 < γ2) (b2 : γ2 ≤ π / 6) (a3 : 0 < γ3)
    (b3 : γ3 ≤ π / 6) (hη1 : η1 = 1 ∨ η1 = -1) (hη2 : η2 = 1 ∨ η2 = -1)
    (hη3 : η3 = 1 ∨ η3 = -1) (l1 : r * cos ψ1 = cos γ1) (l2 : r * cos ψ2 = cos γ2)
    (l3 : r * cos ψ3 = cos γ3)
    (n12 : sin (ψ1 - ψ2) ≠ 0) (n23 : sin (ψ2 - ψ3) ≠ 0) (n31 : sin (ψ3 - ψ1) ≠ 0)
    (h : η1 * sin (2 * γ1) * sin (2 * ψ2 - 2 * ψ3) + η2 * sin (2 * γ2) * sin (2 * ψ3 - 2 * ψ1)
      + η3 * sin (2 * γ3) * sin (2 * ψ1 - 2 * ψ2) = 0) : False := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - r) / (1 + r) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; apply div_pos <;> linarith
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one (by linarith)]; linarith
  have hrκ : r * (1 + κ) = 1 - κ := by
    have h1r : 1 + r ≠ 0 := by linarith
    rw [hκ]; field_simp; ring
  obtain ⟨T1, ν1, hν1, w1, c1, s1, z1⟩ := bridge r κ ψ1 γ1 η1 hκ0 hκ1 hr0 hr1 hrκ a1 b1 hη1 l1
  obtain ⟨T2, ν2, hν2, w2, c2, s2, z2⟩ := bridge r κ ψ2 γ2 η2 hκ0 hκ1 hr0 hr1 hrκ a2 b2 hη2 l2
  obtain ⟨T3, ν3, hν3, w3, c3, s3, z3⟩ := bridge r κ ψ3 γ3 η3 hκ0 hκ1 hr0 hr1 hrκ a3 b3 hη3 l3
  have d12 : T1 ≠ T2 := by
    intro e; apply n12; rw [sin_sub, c1, s1, c2, s2, e]; ring
  have d23 : T2 ≠ T3 := by
    intro e; apply n23; rw [sin_sub, c2, s2, c3, s3, e]; ring
  have d31 : T3 ≠ T1 := by
    intro e; apply n31; rw [sin_sub, c3, s3, c1, s1, e]; ring
  have hW := Wne κ T1 T2 T3 hκ0 hκ1 w1 w2 w3
  have X : ∀ ψ T ν : ℝ, cos ψ = ν * ((1 + κ) * T) → sin ψ = ν * (T ^ 2 - κ) →
      sin (2 * ψ) = ν ^ 2 * (2 * (1 + κ) * T * (T ^ 2 - κ)) ∧
      cos (2 * ψ) = ν ^ 2 * (-T ^ 4 + (1 + 4 * κ + κ ^ 2) * T ^ 2 - κ ^ 2) := by
    intro ψ T ν hc hs
    have py : (ν * ((1 + κ) * T)) ^ 2 + (ν * (T ^ 2 - κ)) ^ 2 = 1 := by
      rw [← hc, ← hs]; exact cos_sq_add_sin_sq ψ
    constructor
    · rw [sin_two_mul, hc, hs]; ring
    · rw [cos_two_mul, hc]; linear_combination py
  rw [sin_sub, sin_sub, sin_sub, (X ψ1 T1 ν1 c1 s1).1, (X ψ1 T1 ν1 c1 s1).2,
    (X ψ2 T2 ν2 c2 s2).1, (X ψ2 T2 ν2 c2 s2).2, (X ψ3 T3 ν3 c3 s3).1, (X ψ3 T3 ν3 c3 s3).2,
    z1, z2, z3] at h
  have key : (ν1 * ν2 * ν3) ^ 2 * (8 * κ * (1 - κ ^ 2) * ((T2 - T1) * (T3 - T1) * (T3 - T2))
      * ((T1 * T2 + T1 * T3 + T2 * T3) * (T1 * T2 * T3) + (1 + 4 * κ + κ ^ 2) * (T1 * T2 * T3)
      + κ ^ 2 * (T1 + T2 + T3))) = 0 := by
    linear_combination h
  have hk : (1 : ℝ) - κ ^ 2 ≠ 0 := by
    have := mul_pos (sub_pos.mpr hκ1) (by linarith : (0 : ℝ) < 1 + κ)
    apply ne_of_gt
    linarith
  exact absurd key (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hν1 hν2) hν3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hκ0.ne') hk)
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr d12.symm) (sub_ne_zero.mpr d31))
        (sub_ne_zero.mpr d23.symm))) hW))


theorem cos_inj_nat (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (h : cos (π / m) = cos (π / n)) :
    m = n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have i1 : π / m ∈ Set.Icc 0 π :=
    ⟨by positivity, div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m))⟩
  have i2 : π / n ∈ Set.Icc 0 π :=
    ⟨by positivity, div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))⟩
  have := injOn_cos i1 i2 h
  rw [div_eq_div_iff hm0.ne' hn0.ne'] at this
  have := mul_left_cancel₀ pi_ne_zero this
  exact_mod_cast this.symm

theorem par_pow (a b : ℕ) (h : (-1 : ℝ) ^ a = (-1) ^ b) : (Even a ↔ Even b) := by
  rcases Nat.even_or_odd a with p | p <;> rcases Nat.even_or_odd b with q | q
  · exact ⟨fun _ => q, fun _ => p⟩
  · rw [p.neg_one_pow, q.neg_one_pow] at h; norm_num at h
  · rw [p.neg_one_pow, q.neg_one_pow] at h; norm_num at h
  · exact ⟨fun e => absurd e (Nat.not_even_iff_odd.mpr p),
      fun e => absurd e (Nat.not_even_iff_odd.mpr q)⟩

set_option maxHeartbeats 1600000 in
theorem triple_false (m1 m2 m3 k1 k2 k3 : ℕ) (hm1 : 3 ≤ m1) (hm2 : 3 ≤ m2) (hm3 : 3 ≤ m3)
    (h12 : m1 ≠ m2) (h23 : m2 ≠ m3) (h31 : m3 ≠ m1) (x y : ℝ)
    (l1 : x * cos (2 * π * k1 / m1) + y * sin (2 * π * k1 / m1) = cos (π / m1))
    (l2 : x * cos (2 * π * k2 / m2) + y * sin (2 * π * k2 / m2) = cos (π / m2))
    (l3 : x * cos (2 * π * k3 / m3) + y * sin (2 * π * k3 / m3) = cos (π / m3))
    (hQ : x ^ 2 + y ^ 2 < 1) : False := by
  obtain ⟨g1, hg1⟩ : ∃ g, g = π / (m1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g, g = π / (m2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g, g = π / (m3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f, f = 2 * π * (k1 : ℝ) / m1 := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f, f = 2 * π * (k2 : ℝ) / m2 := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ f, f = 2 * π * (k3 : ℝ) / m3 := ⟨_, rfl⟩
  rw [← hg1, ← hf1] at l1
  rw [← hg2, ← hf2] at l2
  rw [← hg3, ← hf3] at l3
  have p1 : 0 < m1 := by omega
  have p2 : 0 < m2 := by omega
  have p3 : 0 < m3 := by omega
  have gb : ∀ (m : ℕ) (g : ℝ), 3 ≤ m → g = π / m → 0 < g ∧ g ≤ π / 3 := by
    intro m g hm hg
    have hm0 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hg]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [pi_pos]
  have cpos : ∀ g : ℝ, 0 < g → g ≤ π / 3 → 0 < cos g := fun g a b =>
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  obtain ⟨ga1, gb1⟩ := gb m1 g1 hm1 hg1
  obtain ⟨ga2, gb2⟩ := gb m2 g2 hm2 hg2
  obtain ⟨ga3, gb3⟩ := gb m3 g3 hm3 hg3
  have c1 := cpos g1 ga1 gb1
  have c2 := cpos g2 ga2 gb2
  have c3 := cpos g3 ga3 gb3
  have n12 : sin (f1 - f2) ≠ 0 := by
    intro hs
    have := par x y f1 f2 (cos g1) (cos g2) l1 l2 c1 c2 hs
    rw [hg1, hg2] at this
    exact h12 (cos_inj_nat m1 m2 hm1 hm2 this)
  have n23 : sin (f2 - f3) ≠ 0 := by
    intro hs
    have := par x y f2 f3 (cos g2) (cos g3) l2 l3 c2 c3 hs
    rw [hg2, hg3] at this
    exact h23 (cos_inj_nat m2 m3 hm2 hm3 this)
  have n31 : sin (f3 - f1) ≠ 0 := by
    intro hs
    have := par x y f3 f1 (cos g3) (cos g1) l3 l1 c3 c1 hs
    rw [hg3, hg1] at this
    exact h31 (cos_inj_nat m3 m1 hm3 hm1 this)
  have D1 : cos g1 * sin (f2 - f3) + cos g2 * sin (f3 - f1) + cos g3 * sin (f1 - f2) = 0 := by
    have := cyc_zero x y f1 f2 f3
    rwa [l1, l2, l3] at this
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.lcm m1 (Nat.lcm m2 m3) := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; exact Nat.lcm_pos p1 (Nat.lcm_pos p2 p3)
  obtain ⟨d1, hd1⟩ : m1 ∣ L := by rw [hL]; exact Nat.dvd_lcm_left _ _
  obtain ⟨d2, hd2⟩ : m2 ∣ L := by
    rw [hL]; exact (Nat.dvd_lcm_left m2 m3).trans (Nat.dvd_lcm_right m1 _)
  obtain ⟨d3, hd3⟩ : m3 ∣ L := by
    rw [hL]; exact (Nat.dvd_lcm_right m2 m3).trans (Nat.dvd_lcm_right m1 _)
  have hmin : ∀ c, m1 ∣ c → m2 ∣ c → m3 ∣ c → L ∣ c := by
    intro c a b d; rw [hL]; exact Nat.lcm_dvd a (Nat.lcm_dvd b d)
  have cop : ∀ t : ℕ, Nat.Coprime t 2 → Nat.Coprime t L →
      Nat.Coprime t (2 * m1 * m2 * m3) := by
    intro t a b
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right a
      (b.coprime_dvd_right ⟨d1, hd1⟩)) (b.coprime_dvd_right ⟨d2, hd2⟩))
      (b.coprime_dvd_right ⟨d3, hd3⟩)
  by_cases hE : Even d1 ∨ Even d2 ∨ Even d3
  · by_cases hO : Odd d1 ∨ Odd d2 ∨ Odd d3
    · have hLe : Even L := by
        rcases hE with e | e | e
        · rw [hd1]; exact e.mul_left _
        · rw [hd2]; exact e.mul_left _
        · rw [hd3]; exact e.mul_left _
      have ht : Nat.Coprime (1 + L) (2 * m1 * m2 * m3) := by
        apply cop
        · rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Odd.add_even odd_one hLe
        · simp
      have hA := caseA m1 m2 m3 k1 k2 k3 d1 d2 d3 L p1 p2 p3 hd1 hd2 hd3 ht g1 g2 g3 f1 f2 f3
        hg1 hg2 hg3 hf1 hf2 hf3 D1
      have hne : ¬((-1 : ℝ) ^ d1 = (-1) ^ d2 ∧ (-1 : ℝ) ^ d2 = (-1) ^ d3) := by
        rintro ⟨q1, q2⟩
        have i1 := par_pow _ _ q1
        have i2 := par_pow _ _ q2
        simp only [← Nat.not_even_iff_odd] at hO
        tauto
      rcases signA _ _ _ _ _ _ (pm_pow d1) (pm_pow d2) (pm_pow d3) D1 hA hne with z | z | z
      · rcases mul_eq_zero.mp z with z' | z'
        · exact c1.ne' z'
        · exact n23 z'
      · rcases mul_eq_zero.mp z with z' | z'
        · exact c2.ne' z'
        · exact n31 z'
      · rcases mul_eq_zero.mp z with z' | z'
        · exact c3.ne' z'
        · exact n12 z'
    · have e1 : Even d1 := by
        by_contra hh; exact hO (Or.inl (Nat.not_even_iff_odd.mp hh))
      have e2 : Even d2 := by
        by_contra hh; exact hO (Or.inr (Or.inl (Nat.not_even_iff_odd.mp hh)))
      have e3 : Even d3 := by
        by_contra hh; exact hO (Or.inr (Or.inr (Nat.not_even_iff_odd.mp hh)))
      obtain ⟨a1, ha1⟩ := e1
      obtain ⟨a2, ha2⟩ := e2
      obtain ⟨a3, ha3⟩ := e3
      have t1 : L = 2 * (m1 * a1) := by rw [hd1, ha1]; ring
      have t2 : L = 2 * (m2 * a2) := by rw [hd2, ha2]; ring
      have t3 : L = 2 * (m3 * a3) := by rw [hd3, ha3]; ring
      have hdv : L ∣ L / 2 := by
        apply hmin
        · exact ⟨a1, by omega⟩
        · exact ⟨a2, by omega⟩
        · exact ⟨a3, by omega⟩
      have h1 := Nat.le_of_dvd (by omega) hdv
      omega
  · have o1 : Odd d1 := by
      by_contra hh; exact hE (Or.inl (Nat.not_odd_iff_even.mp hh))
    have o2 : Odd d2 := by
      by_contra hh; exact hE (Or.inr (Or.inl (Nat.not_odd_iff_even.mp hh)))
    have o3 : Odd d3 := by
      by_contra hh; exact hE (Or.inr (Or.inr (Nat.not_odd_iff_even.mp hh)))
    by_cases hLe : Even L
    · obtain ⟨K, hK⟩ := hLe
      have hK1 : 2 * K = m1 * d1 := by rw [← hd1, hK]; ring
      have hK2 : 2 * K = m2 * d2 := by rw [← hd2, hK]; ring
      have hK3 : 2 * K = m3 * d3 := by rw [← hd3, hK]; ring
      by_cases hKe : Even K
      · have ht : Nat.Coprime (1 + K) (2 * m1 * m2 * m3) := by
          have c2 : Nat.Coprime (1 + K) 2 := by
            rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Odd.add_even odd_one hKe
          apply cop _ c2
          rw [hK, ← two_mul]
          exact Nat.Coprime.mul_right c2 (by simp)
        obtain ⟨η1, η2, η3, he1, he2, he3, hrel⟩ := caseK m1 m2 m3 k1 k2 k3 d1 d2 d3 K 1
          p1 p2 p3 hK1 hK2 hK3 o1 o2 o3 ht g1 g2 g3 f1 f2 f3 hg1 hg2 hg3 hf1 hf2 hf3 D1
        simp only [Nat.cast_one, one_mul] at hrel
        have pp : ∀ η g : ℝ, (η = 1 ∨ η = -1) → cos g ^ 2 + (η * sin g) ^ 2 = 1 := by
          intro η g h
          have : η ^ 2 = 1 := by rcases h with rfl | rfl <;> norm_num
          rw [mul_pow, this, one_mul]; exact cos_sq_add_sin_sq g
        refine realB2 x y (cos f1) (sin f1) (cos f2) (sin f2) (cos f3) (sin f3) (cos g1)
          (cos g2) (cos g3) (η1 * sin g1) (η2 * sin g2) (η3 * sin g3) (cos_sq_add_sin_sq _)
          (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) l1 l2 l3 (pp _ _ he1) (pp _ _ he2)
          (pp _ _ he3) hQ ?_ ?_ ?_ ?_
        · rw [← sin_sub]; exact n12
        · rw [← sin_sub]; exact n23
        · rw [← sin_sub]; exact n31
        · rw [← sin_sub, ← sin_sub, ← sin_sub]; exact hrel
      · have oK : Odd K := Nat.not_even_iff_odd.mp hKe
        have m6 : ∀ m d, 3 ≤ m → 2 * K = m * d → Odd d → 6 ≤ m := by
          intro m d hm h o
          have hmd : Even (m * d) := by rw [← h]; exact even_two_mul K
          have hme : Even m := by
            rcases Nat.even_mul.mp hmd with e | e
            · exact e
            · exact absurd e (Nat.not_even_iff_odd.mpr o)
          obtain ⟨c, hc⟩ := hme
          have : m ≠ 4 := by
            intro h4; rw [h4] at h; exact hKe ⟨d, by omega⟩
          omega
        have ht : Nat.Coprime (2 + K) (2 * m1 * m2 * m3) := by
          have c2 : Nat.Coprime (2 + K) 2 := by
            rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Even.add_odd even_two oK
          apply cop _ c2
          rw [hK, ← two_mul]
          exact Nat.Coprime.mul_right c2 (by simp [Nat.coprime_two_left, oK])
        obtain ⟨η1, η2, η3, he1, he2, he3, hrel⟩ := caseK m1 m2 m3 k1 k2 k3 d1 d2 d3 K 2
          p1 p2 p3 hK1 hK2 hK3 o1 o2 o3 ht g1 g2 g3 f1 f2 f3 hg1 hg2 hg3 hf1 hf2 hf3 D1
        simp only [Nat.cast_ofNat] at hrel
        obtain ⟨r, φ, hr0, hr2, hx, hy⟩ : ∃ r φ : ℝ, 0 ≤ r ∧ r ^ 2 = x ^ 2 + y ^ 2 ∧
            r * cos φ = x ∧ r * sin φ = y := by
          refine ⟨‖(⟨x, y⟩ : ℂ)‖, (⟨x, y⟩ : ℂ).arg, norm_nonneg _, ?_,
            Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩
          rw [Complex.sq_norm, Complex.normSq_mk]; ring
        have hr1 : r < 1 := by nlinarith
        have hrpos : 0 < r := by
          rcases hr0.lt_or_eq with h | h
          · exact h
          · exfalso
            rw [← h, zero_mul] at hx
            rw [← h, zero_mul] at hy
            rw [← hx, ← hy] at l1
            simp at l1
            linarith
        have ll : ∀ f g : ℝ, x * cos f + y * sin f = cos g → r * cos (f - φ) = cos g := by
          intro f g l
          rw [cos_sub]; linear_combination l + cos f * hx + sin f * hy
        have g6 : ∀ (m : ℕ) (g : ℝ), 6 ≤ m → g = π / m → g ≤ π / 6 := by
          intro m g hm hg
          have hm0 : (6 : ℝ) ≤ m := by exact_mod_cast hm
          rw [hg, div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith [pi_pos]
        refine realB1 r (f1 - φ) (f2 - φ) (f3 - φ) g1 g2 g3 η1 η2 η3 hrpos hr1
          ga1 (g6 m1 g1 (m6 m1 d1 hm1 hK1 o1) hg1) ga2 (g6 m2 g2 (m6 m2 d2 hm2 hK2 o2) hg2)
          ga3 (g6 m3 g3 (m6 m3 d3 hm3 hK3 o3) hg3) he1 he2 he3 (ll _ _ l1) (ll _ _ l2)
          (ll _ _ l3) ?_ ?_ ?_ ?_
        · rw [show f1 - φ - (f2 - φ) = f1 - f2 by ring]; exact n12
        · rw [show f2 - φ - (f3 - φ) = f2 - f3 by ring]; exact n23
        · rw [show f3 - φ - (f1 - φ) = f3 - f1 by ring]; exact n31
        · rw [show 2 * (f2 - φ) - 2 * (f3 - φ) = 2 * (f2 - f3) by ring,
            show 2 * (f3 - φ) - 2 * (f1 - φ) = 2 * (f3 - f1) by ring,
            show 2 * (f1 - φ) - 2 * (f2 - φ) = 2 * (f1 - f2) by ring]
          exact hrel
    · have oL : Odd L := Nat.not_even_iff_odd.mp hLe
      have om : ∀ m d, L = m * d → Odd m := by
        intro m d h; rw [h] at oL; exact (Nat.odd_mul.mp oL).1
      obtain ⟨a1, ha1⟩ := om m1 d1 hd1
      obtain ⟨a2, ha2⟩ := om m2 d2 hd2
      obtain ⟨a3, ha3⟩ := om m3 d3 hd3
      have r1 : (m1 : ℝ) = 2 * a1 + 1 := by exact_mod_cast ha1
      have r2 : (m2 : ℝ) = 2 * a2 + 1 := by exact_mod_cast ha2
      have r3 : (m3 : ℝ) = 2 * a3 + 1 := by exact_mod_cast ha3
      have q1 : (m1 : ℝ) ≠ 0 := by positivity
      have q2 : (m2 : ℝ) ≠ 0 := by positivity
      have q3 : (m3 : ℝ) ≠ 0 := by positivity
      have hN : Nat.Coprime 2 (m1 * m2 * m3) := by
        rw [Nat.coprime_two_left]
        exact ((om m1 d1 hd1).mul (om m2 d2 hd2)).mul (om m3 d3 hd3)
      have key := gal_cs (m1 * m2 * m3) 2 (Nat.mul_pos (Nat.mul_pos p1 p2) p3) hN
        (π - g1) (π - g2) (π - g3) (f2 - f3) (f3 - f1) (f1 - f2)
        ((a1 : ℤ) * m2 * m3) ((a2 : ℤ) * m1 * m3) ((a3 : ℤ) * m1 * m2)
        ((k2 : ℤ) * (m1 * m3) - k3 * (m1 * m2)) ((k3 : ℤ) * (m1 * m2) - k1 * (m2 * m3))
        ((k1 : ℤ) * (m2 * m3) - k2 * (m1 * m3))
        (by rw [hg1]; push_cast; field_simp; rw [r1]; ring)
        (by rw [hg2]; push_cast; field_simp; rw [r2]; ring)
        (by rw [hg3]; push_cast; field_simp; rw [r3]; ring)
        (by rw [hf2, hf3]; push_cast; field_simp)
        (by rw [hf3, hf1]; push_cast; field_simp)
        (by rw [hf1, hf2]; push_cast; field_simp)
        (by rw [cos_pi_sub, cos_pi_sub, cos_pi_sub]; linarith [D1])
      simp only [Nat.cast_ofNat] at key
      have cc : ∀ g : ℝ, cos (2 * (π - g)) = 2 * cos g ^ 2 - 1 := by
        intro g
        rw [show 2 * (π - g) = 2 * π - 2 * g by ring, cos_two_pi_sub, cos_two_mul]
      rw [cc, cc, cc] at key
      refine realB0 x y f1 f2 f3 (cos g1) (cos g2) (cos g3) l1 l2 l3 hQ n23 n31 n12 ?_
      rw [show 2 * f2 - 2 * f3 = 2 * (f2 - f3) by ring,
        show 2 * f3 - 2 * f1 = 2 * (f3 - f1) by ring,
        show 2 * f1 - 2 * f2 = 2 * (f1 - f2) by ring]
      exact key

theorem conjA (n : ℕ) (p : ℝ × ℝ) : (OMA.S_oeis_a399147.incidentOrders n p).encard ≤ 2 := by
  by_contra h
  rw [not_le] at h
  have h3 : (3 : ℕ∞) ≤ (OMA.S_oeis_a399147.incidentOrders n p).encard := by
    have := Order.add_one_le_of_lt h
    have e : (2 : ℕ∞) + 1 = 3 := by norm_num
    rwa [e] at this
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.encard_eq_three.mp ht
  obtain ⟨ha3, -, i, hi⟩ := hts (show a ∈ ({a, b, c} : Set ℕ) by simp)
  obtain ⟨hb3, -, j, hj⟩ := hts (show b ∈ ({a, b, c} : Set ℕ) by simp)
  obtain ⟨hc3, -, k, hk⟩ := hts (show c ∈ ({a, b, c} : Set ℕ) by simp)
  obtain ⟨la, hQ⟩ := side_eq a i.val ha3 p hi
  obtain ⟨lb, -⟩ := side_eq b j.val hb3 p hj
  obtain ⟨lc, -⟩ := side_eq c k.val hc3 p hk
  rw [← Nat.cast_succ] at la lb lc
  exact triple_false a b c (i.val + 1) (j.val + 1) (k.val + 1) ha3 hb3 hc3 hab hbc
    (Ne.symm hac) p.1 p.2 la lb lc hQ


-- Source: submitted/cb3dc5588c6162103d58.lean (via LTS Wiki)
-- Pair count for two aligned polygons, written by another agent; compiled here before use.
namespace AlignedPolygons
open OMA.S_oeis_a399147
open scoped ComplexConjugate BigOperators

noncomputable def coord (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

theorem unitVertex (m i : ℕ) :
    coord (vertex m i) * conj (coord (vertex m i)) = 1 := by
  apply Complex.ext <;> simp [coord, vertex, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sin_sq_add_cos_sq (((2 : ℝ) * i + 1) * Real.pi / m)]

theorem coord_comb (a b : ℝ) (u v : ℝ × ℝ) :
    coord (a • u + b • v) = (a : ℂ) * coord u + (b : ℂ) * coord v := by
  apply Complex.ext <;> simp [coord, Complex.mul_re, Complex.mul_im]

theorem sideEquation {m i : ℕ} {p : ℝ × ℝ}
    (h : p ∈ openSegment ℝ (vertex m i) (vertex m (i+1))) :
    coord p + (coord (vertex m i) * coord (vertex m (i+1))) * conj (coord p)
      = coord (vertex m i) + coord (vertex m (i+1)) := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := h
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  rw [coord_comb, map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  linear_combination
    (a : ℂ) * coord (vertex m (i+1)) * unitVertex m i +
    (b : ℂ) * coord (vertex m i) * unitVertex m (i+1) +
    (coord (vertex m i) + coord (vertex m (i+1))) * hab'

noncomputable def sqDist (u v : ℂ) : ℝ :=
  (u.re - v.re)^2 + (u.im - v.im)^2

theorem chordLength (m i : ℕ) :
    sqDist (coord (vertex m i)) (coord (vertex m (i+1))) =
    2 - 2 * Real.cos (2 * Real.pi / m) := by
  let a := (2 * (i : ℝ) + 1) * Real.pi / m
  let b := (2 * ((i : ℝ) + 1) + 1) * Real.pi / m
  have hab : b - a = 2 * Real.pi / m := by dsimp [a,b]; ring
  rw [← hab, Real.cos_sub]
  simp only [sqDist, coord, vertex, Nat.cast_add, Nat.cast_one]
  change (Real.cos a - Real.cos b)^2 + (Real.sin a - Real.sin b)^2 = _
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem length_separates {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) :
    2 - 2 * Real.cos (2 * Real.pi / k) < 2 - 2 * Real.cos (2 * Real.pi / m) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hp : 0 < (m : ℝ) := by linarith
  have hk : 0 < (k : ℝ) := hp.trans hmk'
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2 * Real.pi / k by positivity)
    (show 2 * Real.pi / m ≤ Real.pi by
      apply (div_le_iff₀ hp).2
      nlinarith [Real.pi_pos, mul_nonneg (show (0:ℝ) ≤ m - 2 by linarith) Real.pi_pos.le])
    (div_lt_div_of_pos_left (by positivity : 0 < 2 * Real.pi) hp hmk')
  linarith

theorem samePair {u v x y : ℂ} (hs : u+v=x+y) (hp : u*v=x*y) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  have hh : (u-x)*(u-y)=0 := by linear_combination u * hs - hp
  rcases mul_eq_zero.mp hh with h|h
  · left; exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩
  · right; exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩

theorem differentProducts {m k i j : ℕ} (hm : 3 ≤ m) (hmk : m < k) {p : ℝ × ℝ}
    (h : p ∈ openSegment ℝ (vertex m i) (vertex m (i+1)))
    (h' : p ∈ openSegment ℝ (vertex k j) (vertex k (j+1))) :
    coord (vertex m i) * coord (vertex m (i+1)) ≠
      coord (vertex k j) * coord (vertex k (j+1)) := by
  intro he
  have h₁ := sideEquation h
  rw [he] at h₁
  have hh := samePair (h₁.symm.trans (sideEquation h')) he
  have hlen := length_separates hm hmk
  rw [← chordLength m i, ← chordLength k j] at hlen
  rcases hh with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at hlen; exact (lt_irrefl _ hlen)
  · rw [a,b] at hlen
    unfold sqDist at hlen
    nlinarith

theorem intersectionSubsingleton {m k i j : ℕ} (hm : 3 ≤ m) (hmk : m < k) :
    (openSegment ℝ (vertex m i) (vertex m (i+1)) ∩
     openSegment ℝ (vertex k j) (vertex k (j+1))).Subsingleton := by
  intro p hp r hr
  obtain ⟨hp₁, hp₂⟩ := hp
  obtain ⟨hr₁, hr₂⟩ := hr
  let u := coord (vertex m i) * coord (vertex m (i+1))
  let v := coord (vertex k j) * coord (vertex k (j+1))
  have huv : u ≠ v := differentProducts hm hmk hp₁ hp₂
  have hm' : coord p + u * conj (coord p) = coord r + u * conj (coord r) :=
    (sideEquation hp₁).trans (sideEquation hr₁).symm
  have hk' : coord p + v * conj (coord p) = coord r + v * conj (coord r) :=
    (sideEquation hp₂).trans (sideEquation hr₂).symm
  have hz : (u-v)*(conj (coord p)-conj (coord r)) = 0 := by linear_combination hm' - hk'
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr huv))
  have hh : coord p = coord r := by simpa using congrArg (fun z : ℂ => conj z) hc
  exact Prod.ext (congrArg Complex.re hh) (congrArg Complex.im hh)

def turn (a b c : ℝ × ℝ) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem crossingOfSigns {a b c d : ℝ × ℝ}
    (ha : 0 < turn c d a) (hb : turn c d b < 0)
    (hc : turn a b c < 0) (hd : 0 < turn a b d) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := by
  let D := turn c d a - turn c d b
  have hD : 0 < D := sub_pos.mpr (hb.trans ha)
  have D' : D = turn a b d - turn a b c := by unfold D turn; ring
  let p := (-turn c d b / D) • a + (turn c d a / D) • b
  refine ⟨p, ⟨_,_, div_pos (neg_pos.mpr hb) hD, div_pos ha hD, ?_, rfl⟩,
    ⟨_,_, div_pos hd hD, div_pos (neg_pos.mpr hc) hD, ?_, ?_⟩⟩
  · rw [← add_div, div_eq_one_iff_eq hD.ne']; dsimp [D]; ring
  · rw [← add_div, div_eq_one_iff_eq hD.ne', D']; ring
  · ext <;> simp only [p, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp [hD.ne'] <;> unfold turn <;> ring

theorem turnCircle (a b c : ℝ) :
    turn (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) (Real.cos c, Real.sin c) =
      4 * Real.sin ((b-a)/2) * Real.sin ((c-a)/2) * Real.sin ((c-b)/2) := by
  unfold turn
  simp only
  rw [Real.cos_sub_cos, Real.sin_sub_sin, Real.cos_sub_cos, Real.sin_sub_sin]
  have H : (c-b)/2 = (c+a)/2 - (b+a)/2 := by ring
  rw [H, Real.sin_sub]
  ring

theorem positiveTurnCircle {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hca : c < a + 2*Real.pi) :
    0 < turn (Real.cos a,Real.sin a) (Real.cos b,Real.sin b) (Real.cos c,Real.sin c) := by
  rw [turnCircle]
  have h₁ := Real.sin_pos_of_pos_of_lt_pi (show 0 < (b-a)/2 by linarith) (by linarith : (b-a)/2 < Real.pi)
  have h₂ := Real.sin_pos_of_pos_of_lt_pi (show 0 < (c-a)/2 by linarith) (by linarith : (c-a)/2 < Real.pi)
  have h₃ := Real.sin_pos_of_pos_of_lt_pi (show 0 < (c-b)/2 by linarith) (by linarith : (c-b)/2 < Real.pi)
  positivity

theorem turnCyclic (a b c : ℝ × ℝ) : turn a b c = turn b c a := by
  unfold turn; ring

theorem turnFlip (a b c : ℝ × ℝ) : turn a b c = -turn a c b := by
  unfold turn; ring

theorem turnCombo (a b x y : ℝ × ℝ) {s t : ℝ} (h : s+t=1) :
    turn a b (s • x + t • y) = s * turn a b x + t * turn a b y := by
  unfold turn
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (a.2*b.1-a.1*b.2) * h

theorem separateBySide {a b c d : ℝ × ℝ} (hc : 0 ≤ turn a b c) (hd : 0 ≤ turn a b d)
    (hs : 0 < turn a b c ∨ 0 < turn a b d) : Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro p hp hp'
  obtain ⟨r,s,_,_,hrs,hp⟩ := hp
  obtain ⟨t,u,ht,hu,htu,hp'⟩ := hp'
  have hab : turn a b p = 0 := by
    rw [← hp, turnCombo _ _ _ _ hrs]; unfold turn; ring
  rw [← hp', turnCombo _ _ _ _ htu] at hab
  rcases hs with h|h
  · linarith [mul_pos ht h, mul_nonneg hu.le hd]
  · linarith [mul_nonneg ht.le hc, mul_pos hu h]

noncomputable def circlePoint (a : ℝ) : ℝ × ℝ := (Real.cos a, Real.sin a)

theorem alternatingCross {a b c d : ℝ} (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hd' : d<a+2*Real.pi) :
    (openSegment ℝ (circlePoint a) (circlePoint c) ∩
      openSegment ℝ (circlePoint b) (circlePoint d)).Nonempty := by
  apply crossingOfSigns
  · rw [← turnCyclic]; exact positiveTurnCircle hab (hbc.trans hcd) hd'
  · rw [turnFlip]; exact neg_neg_of_pos (positiveTurnCircle hbc hcd (by linarith))
  · rw [turnFlip]; exact neg_neg_of_pos (positiveTurnCircle hab hbc (by linarith))
  · exact positiveTurnCircle (hab.trans hbc) hcd hd'

def gridPoint (spacing i : ℤ) : ℤ := (2*i+1)*spacing

noncomputable def gridAngle (m k x : ℤ) : ℝ := (x : ℝ) * (Real.pi / ((m:ℝ)*k))

def allSides (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ i : Fin m, p ∈ openSegment ℝ (vertex m i.val) (vertex m (i.val+1))}

noncomputable def onGrid (m k x : ℤ) := circlePoint (gridAngle m k x)

theorem wrap (m k x start : ℤ) (hm : 0 < m) (hk : 0 < k) :
    onGrid m k x = onGrid m k (start + (x - start) % (2*m*k)) := by
  let N := 2*m*k
  let q := (x-start)/N
  let r := (x-start)%N
  have he : x = (start+r)+q*N := by
    have := Int.emod_add_ediv_mul (x-start) N
    dsimp [r,q]
    omega
  have ha : gridAngle m k x = gridAngle m k (start+r) + (q:ℝ)*(2*Real.pi) := by
    calc
      _ = gridAngle m k ((start+r)+q*N) := congrArg (gridAngle m k) he
      _ = _ := by unfold gridAngle N; push_cast; field_simp
  unfold onGrid circlePoint
  rw [ha, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem residueSign {m k : ℤ} (hm : 0 < m) (hk : 1 < k) (start x : ℤ) :
    let N := 2*m*k
    let r := (x-start)%N
    let A := onGrid m k start
    let B := onGrid m k (start+2*m)
    let h := turn A B (onGrid m k x)
    (0 < r ∧ r < 2*m → h < 0) ∧ (2*m < r → 0 < h) ∧
    (r = 0 ∨ r = 2*m → h = 0) := by
  dsimp only
  have hk' : 0 < k := by omega
  have hN : 0 < 2*m*k := by positivity
  have hw : 2*m < 2*m*k := by nlinarith [mul_pos hm (show 0 < k-1 by omega)]
  have hR := Int.emod_lt_of_pos (x-start) hN
  have hf : StrictMono (gridAngle m k) := by
    intro a b hab
    unfold gridAngle
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) (by positivity)
  have ht : gridAngle m k (start+2*m*k) = gridAngle m k start + 2*Real.pi := by
    unfold gridAngle; push_cast; field_simp
  rw [wrap m k x start hm hk']
  change (_ → turn (circlePoint _) (circlePoint _) (circlePoint _) < 0) ∧ _
  refine ⟨?_,?_,?_⟩
  · rintro ⟨r₁,r₂⟩
    have pos := positiveTurnCircle
      (hf (show start < start+(x-start)%(2*m*k) by omega))
      (hf (show start+(x-start)%(2*m*k) < start+2*m by omega))
      (ht ▸ hf (show start+2*m < start+2*m*k by omega))
    unfold turn circlePoint at *
    linarith only [pos, show turn (onGrid m k start) (onGrid m k (start+2*m))
      (onGrid m k (start+(x-start)%(2*m*k))) = -turn (onGrid m k start)
      (onGrid m k (start+(x-start)%(2*m*k))) (onGrid m k (start+2*m)) by unfold turn; ring]
  · intro hr
    exact positiveTurnCircle (hf (by omega)) (hf (by omega)) (ht ▸ hf (by omega))
  · rintro (h|h) <;> rw [h]
    all_goals simp [turn, onGrid]
    all_goals ring

def insideCell (m k start x : ℤ) : Prop :=
  0 < (x-start)%(2*m*k) ∧ (x-start)%(2*m*k) < 2*m

theorem endpointInsideOfCross {m k : ℤ} (hm : 3 ≤ m) (hk : m < k) (b x : ℤ)
    (meet : (openSegment ℝ (onGrid m k b) (onGrid m k (b+2*m)) ∩
      openSegment ℝ (onGrid m k x) (onGrid m k (x+2*k))).Nonempty) :
    insideCell m k b x ∨ insideCell m k b (x+2*k) := by
  by_contra hn
  obtain ⟨hx,hy⟩ := not_or.mp hn
  have mp : 0 < m := by omega
  have kp : 1 < k := by omega
  let N := 2*m*k
  have hnpos : 0 < N := by dsimp [N]; positivity
  have hsum : 2*m+2*k < N := by dsimp [N]; nlinarith [mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ k-1 by omega)]
  let r := (x-b)%N
  let t := (x+2*k-b)%N
  have hr : 0 ≤ r := Int.emod_nonneg _ hnpos.ne'
  have ht : 0 ≤ t := Int.emod_nonneg _ hnpos.ne'
  have ht' : t = (r+2*k)%N := by
    dsimp [t,r]
    rw [Int.emod_add_emod, show x+2*k-b = (x-b)+2*k by ring]
  change ¬ (0 < r ∧ r < 2*m) at hx
  change ¬ (0 < t ∧ t < 2*m) at hy
  have atEndOrBeyond (a : ℤ) (h₀ : 0 ≤ a) (hi : ¬ (0<a ∧ a<2*m)) :
      (a=0 ∨ a=2*m) ∨ 2*m<a := by omega
  have h₁ := residueSign mp kp b x
  have h₂ := residueSign mp kp b (x+2*k)
  obtain ⟨_,pos₁,zero₁⟩ := h₁
  obtain ⟨_,pos₂,zero₂⟩ := h₂
  let A := onGrid m k b
  let B := onGrid m k (b+2*m)
  let X := onGrid m k x
  let Y := onGrid m k (x+2*k)
  have signs : 0 ≤ turn A B X ∧ 0 ≤ turn A B Y ∧ (0 < turn A B X ∨ 0 < turn A B Y) := by
    rcases atEndOrBeyond r hr hx with hr'|hr'
    · have hu : 2*m < t := by
        rw [ht', Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      exact ⟨(zero₁ hr').ge,(pos₂ hu).le,Or.inr (pos₂ hu)⟩
    · have hY : 0 ≤ turn A B Y := by
        rcases atEndOrBeyond t ht hy with ht''|ht''
        · exact (zero₂ ht'').ge
        · exact (pos₂ ht'').le
      exact ⟨(pos₁ hr').le,hY,Or.inl (pos₁ hr')⟩
  obtain ⟨p,hp,hp'⟩ := meet
  exact Set.disjoint_left.mp (separateBySide signs.1 signs.2.1 signs.2.2) hp hp'

theorem crossIffEndpointInside {m k : ℤ} (hm : 3 ≤ m) (hk : m < k) (b x : ℤ) :
    (openSegment ℝ (onGrid m k b) (onGrid m k (b+2*m)) ∩
      openSegment ℝ (onGrid m k x) (onGrid m k (x+2*k))).Nonempty ↔
    insideCell m k b x ∨ insideCell m k b (x+2*k) := by
  refine ⟨endpointInsideOfCross hm hk b x, ?_⟩
  let N := 2*m*k
  let f := gridAngle m k
  have hp : 0 < m := by omega
  have kp : 0 < k := by omega
  have hf : StrictMono f := by
    intro a b hab
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) (by positivity)
  have hsum : 2*m+2*k < N := by dsimp [N]; nlinarith [mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ k-1 by omega)]
  have per (a : ℤ) : f (a+N) = f a + 2*Real.pi := by
    dsimp [f,N,gridAngle]; push_cast; field_simp
  rintro (hh|hh)
  · let r := (x-b)%N
    change 0 < r ∧ r < 2*m at hh
    have hX : onGrid m k x = onGrid m k (b+r) := wrap m k x b hp kp
    have hY : onGrid m k (x+2*k) = onGrid m k (b+r+2*k) := by
      rw [wrap m k (x+2*k) (b+2*k) hp kp, show x+2*k-(b+2*k) = x-b by ring]
      congr 1; change b+2*k+r=b+r+2*k; ring
    rw [hX,hY]
    exact alternatingCross (hf (by omega)) (hf (by omega)) (hf (by omega))
      ((per b) ▸ hf (by omega))
  · let r := (x+2*k-b)%N
    change 0 < r ∧ r < 2*m at hh
    have hY : onGrid m k (x+2*k) = onGrid m k (b+r) := wrap m k (x+2*k) b hp kp
    have hX : onGrid m k x = onGrid m k (b+r-2*k) := by
      rw [wrap m k x (b-2*k) hp kp, show x-(b-2*k) = x+2*k-b by ring]
      congr 1; change b-2*k+r=b+r-2*k; ring
    rw [hX,hY,Set.inter_comm]
    exact alternatingCross (hf (by omega)) (hf (by omega)) (hf (by omega))
      ((per (b+r-2*k)) ▸ hf (by omega))

theorem nonnegativeAfter {a b c : ℝ} (ha : a < b) (hb : b ≤ c)
    (hc : c ≤ a+2*Real.pi) : 0 ≤ turn (circlePoint a) (circlePoint b) (circlePoint c) := by
  rcases eq_or_lt_of_le hb with rfl|hb
  · unfold turn; ring_nf; positivity
  rcases eq_or_lt_of_le hc with rfl|hc
  · simp [circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi, turn]
  exact (positiveTurnCircle ha hb hc).le

noncomputable def indexedAngle (m : ℕ) (i : ℕ) := (2*(i:ℝ)+1)*Real.pi/m

theorem angleMono {m : ℕ} (hm : 0 < m) : StrictMono (indexedAngle m) := by
  intro i j hij
  unfold indexedAngle
  have h : (i:ℝ) < j := by exact_mod_cast hij
  gcongr

theorem fullTurn {m i : ℕ} (hm : 0 < m) :
    indexedAngle m (i+m) = indexedAngle m i + 2*Real.pi := by
  unfold indexedAngle
  push_cast
  field_simp
  ring

theorem differentSides {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) (hij : i ≠ j) :
    Disjoint (openSegment ℝ (vertex m i.val) (vertex m (i.val+1)))
      (openSegment ℝ (vertex m j.val) (vertex m (j.val+1))) := by
  have ordered (i j : Fin m) (hij : i < j) :
      Disjoint (openSegment ℝ (vertex m i.val) (vertex m (i.val+1)))
        (openSegment ℝ (vertex m j.val) (vertex m (j.val+1))) := by
    have hp : 0 < m := by omega
    have hf := angleMono hp
    have ht := fullTurn (i:=i.val) hp
    let A := indexedAngle m
    change Disjoint (openSegment ℝ (circlePoint (A i.val)) (circlePoint (A (i.val+1))))
      (openSegment ℝ (circlePoint (A j.val)) (circlePoint (A (j.val+1))))
    apply separateBySide
    · exact nonnegativeAfter (hf (by omega)) (hf.monotone (by omega)) (ht ▸ hf.monotone (by omega))
    · exact nonnegativeAfter (hf (by omega)) (hf.monotone (by omega)) (ht ▸ hf.monotone (by omega))
    · by_cases h : i.val+1 < j.val
      · left
        exact positiveTurnCircle (hf (by omega)) (hf h) (ht ▸ hf (by omega))
      · right
        exact positiveTurnCircle (hf (by omega)) (hf (by omega)) (ht ▸ hf (by omega))
  rcases lt_or_gt_of_ne hij with h|h
  · exact ordered i j h
  · exact (ordered j i h).symm

def edge (m : ℕ) (i : Fin m) : Set (ℝ × ℝ) :=
  openSegment ℝ (vertex m i.val) (vertex m (i.val+1))

open Classical in
theorem pairCountSum {m k : ℕ} (hm : 3 ≤ m) (hk : m < k) :
    (allSides m ∩ allSides k).encard =
      ∑ i : Fin m, ∑ j : Fin k,
        (if (edge m i ∩ edge k j).Nonempty then (1:ℕ∞) else 0) := by
  classical
  let slice := fun i : Fin m => ⋃ j : Fin k, edge m i ∩ edge k j
  have hu : allSides m ∩ allSides k = ⋃ i, slice i := by
    ext p
    simp only [slice, allSides, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, edge]
    aesop
  have hs (i : Fin m) : slice i ⊆ edge m i := by
    intro p hp
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
    exact hj.1
  rw [hu, Set.encard_iUnion_of_finite (fun i j h => (differentSides hm i j h).mono (hs i) (hs j))]
  rw [finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hd (a b : Fin k) (hab : a ≠ b) : Disjoint (edge m i ∩ edge k a) (edge m i ∩ edge k b) :=
    (differentSides (by omega) a b hab).mono Set.inter_subset_right Set.inter_subset_right
  change (⋃ j, edge m i ∩ edge k j).encard = _
  rw [Set.encard_iUnion_of_finite hd, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hh
  · obtain ⟨p,hp⟩ := hh
    have hs₀ : (edge m i ∩ edge k j).Subsingleton := intersectionSubsingleton hm hk
    rw [hs₀.eq_singleton_of_mem hp, Set.encard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hh, Set.encard_empty]

def containingIndex (m k x : ℤ) : ℤ := ((x-m)/(2*m))%k

theorem cellOfVertex {m k : ℤ} (hm : 0 < m) (hk : 0 < k) (j x : ℤ) (hj : 0 ≤ j) (hj' : j < k) :
    insideCell m k (gridPoint m j) x ↔
      0 < (x-m)%(2*m) ∧ containingIndex m k x = j := by
  let s := 2*m
  let q := (x-m)/s
  let r := (x-m)%s
  let u := (q-j)%k
  let v := (q-j)/k
  have hs : 0 < s := by dsimp [s]; omega
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hs.ne'
  have hr₁ : r < s := Int.emod_lt_of_pos _ hs
  have hu₀ : 0 ≤ u := Int.emod_nonneg _ hk.ne'
  have hu₁ : u < k := Int.emod_lt_of_pos _ hk
  have eq₁ : r + q*s = x-m := Int.emod_add_ediv_mul _ _
  have eq₂ : u + v*k = q-j := Int.emod_add_ediv_mul _ _
  have hcoord : x-gridPoint m j = r+u*s+v*(s*k) := by
    change x-(2*j+1)*m = _
    dsimp only [s] at eq₁ ⊢
    linear_combination -eq₁ - (2*m)*eq₂
  have hlo : 0 ≤ r+u*s := add_nonneg hr₀ (mul_nonneg hu₀ hs.le)
  have hhi : r+u*s < s*k := by nlinarith [mul_nonneg (show 0 ≤ k-u-1 by omega) hs.le]
  have residue : (x-gridPoint m j)%(2*m*k) = r+u*s := by
    change (x-gridPoint m j)%(s*k) = _
    rw [hcoord, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hlo hhi]
  have eqmod : u=0 ↔ containingIndex m k x = j := by
    change (q-j)%k=0 ↔ q%k=j
    have he : ((q-j)%k=0) ↔ j ≡ q [ZMOD k] := by
      rw [Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
    rw [he]
    change j % k = q % k ↔ _
    rw [Int.emod_eq_of_lt hj hj']
    exact eq_comm
  change (0 < _ ∧ _ < s) ↔ (0 < r ∧ _)
  rw [residue, ← eqmod]
  constructor
  · rintro ⟨a,b⟩
    have hz : u=0 := by
      by_contra h
      nlinarith [mul_nonneg (show 0 ≤ u-1 by omega) hs.le]
    exact ⟨by simpa [hz] using a,hz⟩
  · rintro ⟨a,hz⟩; simpa [hz] using And.intro a hr₁

theorem endpointsExclusive {m k : ℤ} (hm : 3 ≤ m) (hk : m < k) (b x : ℤ) :
    ¬ (insideCell m k b x ∧ insideCell m k b (x+2*k)) := by
  rintro ⟨⟨h₀,h₁⟩,⟨_,h₂⟩⟩
  have hs : 2*m+2*k < 2*m*k := by nlinarith [mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ k-1 by omega)]
  rw [show x+2*k-b = (x-b)+2*k by ring, ← Int.emod_add_emod (x-b) (2*m*k) (2*k),
      Int.emod_eq_of_lt (by omega) (by omega)] at h₂
  omega

def activeVertex (m k i : ℕ) : ℕ := if 0 < (gridPoint k i - (m:ℤ))%(2*m) then 1 else 0

open Classical in
theorem countOneCell {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (x : ℤ) :
    (∑ j : Fin k, if insideCell m k (gridPoint m j.val) x then 1 else 0 : ℕ) =
      if 0 < (x-m)%(2*m) then 1 else 0 := by
  classical
  have key : ∀ j : Fin k, insideCell m k (gridPoint m j.val) x ↔
      0 < (x-m)%(2*m) ∧ containingIndex m k x = j.val := fun j =>
    cellOfVertex (by exact_mod_cast hm) (by exact_mod_cast hk) j.val x
      (by positivity) (by exact_mod_cast j.isLt)
  simp_rw [key]
  by_cases h : 0 < (x-m)%(2*m)
  · have hK : 0 < (k:ℤ) := by exact_mod_cast hk
    have low : 0 ≤ containingIndex m k x := Int.emod_nonneg _ hK.ne'
    have high : containingIndex m k x < k := Int.emod_lt_of_pos _ hK
    let jj : Fin k := ⟨(containingIndex m k x).toNat, by omega⟩
    have he (j : Fin k) : containingIndex m k x = j.val ↔ jj = j := by
      rw [Fin.ext_iff]
      change _ ↔ (containingIndex m k x).toNat = _
      omega
    simp [h,he]
  · simp [h]

open Classical in
theorem rowCount {m k : ℕ} (hm : 3 ≤ m) (hk : m < k) (i : ℕ) :
    (∑ j : Fin k, if insideCell m k (gridPoint m j.val) (gridPoint k i) ∨
       insideCell m k (gridPoint m j.val) (gridPoint k (i+1 : ℕ)) then 1 else 0 : ℕ) =
      activeVertex m k i + activeVertex m k (i+1) := by
  classical
  have hsep (j : Fin k) := endpointsExclusive (m:=(m:ℤ)) (k:=(k:ℤ)) (by exact_mod_cast hm) (by exact_mod_cast hk)
    (gridPoint m j.val) (gridPoint k i)
  have hg : gridPoint k (i+1 : ℕ) = gridPoint k i + 2*k := by unfold gridPoint; push_cast; ring
  have hcount (j : Fin k) :
      (if insideCell m k (gridPoint m j.val) (gridPoint k i) ∨
        insideCell m k (gridPoint m j.val) (gridPoint k (i+1 : ℕ)) then 1 else 0 : ℕ) =
        (if insideCell m k (gridPoint m j.val) (gridPoint k i) then 1 else 0) +
        (if insideCell m k (gridPoint m j.val) (gridPoint k (i+1 : ℕ)) then 1 else 0) := by
    rw [hg]
    split_ifs <;> simp_all
  simp_rw [hcount]
  rw [Finset.sum_add_distrib, countOneCell (by omega : 0 < m) (by omega : 0 < k),
    countOneCell (by omega : 0 < m) (by omega : 0 < k)]
  rfl

theorem shiftedSum (m : ℕ) (f : ℕ → ℕ) (h : f m = f 0) :
    ∑ i ∈ Finset.range m, f (i+1) = ∑ i ∈ Finset.range m, f i := by
  have a := Finset.sum_range_succ' f m
  have b := Finset.sum_range_succ f m
  omega

theorem activeEnd (m k : ℕ) : activeVertex m k m = activeVertex m k 0 := by
  have h : gridPoint k m - (m:ℤ) = (gridPoint k 0 - m) + (2*m)*k := by unfold gridPoint; push_cast; ring
  simp only [activeVertex,Nat.cast_zero,h,Int.add_mul_emod_self_left]

lemma vertex_eq_grid {m k : ℕ} (i : Fin m) (j : Fin k) :
    vertex m i.val = vertex k j.val ↔ (2*i.val+1)*k = (2*j.val+1)*m := by
  let ang (r t : ℕ) := (2*(t : ℝ)+1)*Real.pi / r
  have bound {r : ℕ} (t : Fin r) : ang r t.val ∈ Set.Ico 0 (0+2*Real.pi) := by
    have hr : 0 < (r : ℝ) := by exact_mod_cast t.pos
    have ht : (2*(t.val : ℝ)+1) < 2*(r : ℝ) := by
      exact_mod_cast (show 2*t.val+1 < 2*r by omega)
    refine ⟨by dsimp [ang]; positivity, ?_⟩
    rw [zero_add]
    apply (div_lt_iff₀ hr).mpr
    calc (2*(t.val : ℝ)+1)*Real.pi < (2*(r : ℝ))*Real.pi :=
           mul_lt_mul_of_pos_right ht Real.pi_pos
         _ = _ := by ring
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
  have linear : ang m i.val = ang k j.val ↔ (2*i.val+1)*k = (2*j.val+1)*m := by
    dsimp [ang]
    rw [div_eq_div_iff hm hk]
    calc _ ↔ ((2*(i.val : ℝ)+1)*k)*Real.pi = ((2*(j.val : ℝ)+1)*m)*Real.pi := by ring_nf
         _ ↔ _ := by rw [mul_left_inj' Real.pi_ne_zero]; norm_cast
  constructor
  · intro h
    apply linear.mp
    let : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
    have hangle := Real.Angle.cos_sin_inj (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (bound i) (bound j)).mp hangle
  · intro h
    change (Real.cos (ang m i.val),Real.sin (ang m i.val)) =
      (Real.cos (ang k j.val),Real.sin (ang k j.val))
    rw [linear.mpr h]

theorem sharedIffZero {m k : ℕ} (hm : 3 ≤ m) (hk : m < k) (i : Fin m) :
    (∃ j : Fin k, vertex m i.val = vertex k j.val) ↔ (gridPoint k i.val-m)%(2*m)=0 := by
  have hp : 0 < (m:ℤ) := by exact_mod_cast (show 0 < m by omega)
  have hkp : (m:ℤ) < k := by exact_mod_cast hk
  have hib : (i.val:ℤ) < m := by exact_mod_cast i.isLt
  let x := gridPoint k i.val
  have xlo : (m:ℤ) ≤ x := by
    dsimp [x,gridPoint]; nlinarith [mul_nonneg (show (0:ℤ) ≤ i.val by positivity) (hp.trans hkp).le,
      mul_nonneg (show (0:ℤ) ≤ i.val by positivity) hp.le]
  have xhi : x < 2*(m:ℤ)*k := by
    dsimp [x,gridPoint]; nlinarith [mul_pos (show (0:ℤ) < 2*m-(2*i.val+1:ℤ) by omega)
      (show (0:ℤ) < k by omega)]
  have exactEq (j : Fin k) : vertex m i.val = vertex k j.val ↔ x = gridPoint m j.val := by
    rw [vertex_eq_grid]
    dsimp [x,gridPoint]
    norm_cast
  constructor
  · rintro ⟨j,hj⟩
    have he := (exactEq j).mp hj
    change (x-m)%(2*m) = 0
    rw [he, show gridPoint m j.val - m = (2*(m:ℤ))*j.val by unfold gridPoint; ring]
    simp
  · intro hz
    let q := (x-m)/(2*m)
    have hq : 0 ≤ q := Int.ediv_nonneg (sub_nonneg.mpr xlo) (by omega)
    have hq' : q < (k:ℤ) := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
    let j : Fin k := ⟨q.toNat,by omega⟩
    refine ⟨j,(exactEq j).mpr ?_⟩
    change x = (2*(q.toNat:ℤ)+1)*m
    rw [Int.toNat_of_nonneg hq]
    have he := Int.emod_add_ediv_mul (x-m) (2*m)
    change (x-m)%(2*m)=0 at hz
    rw [hz,zero_add] at he
    change q*(2*m)=x-m at he
    linear_combination -he

theorem edgeIff {m k : ℕ} (hm : 3 ≤ m) (hk : m < k) (i : Fin m) (j : Fin k) :
    (edge m i ∩ edge k j).Nonempty ↔
    insideCell m k (gridPoint m j.val) (gridPoint k i.val) ∨
      insideCell m k (gridPoint m j.val) (gridPoint k (i.val+1 : ℕ)) := by
  have hmp : 0 < m := by omega
  have hkp : 0 < k := by omega
  have A (x : ℕ) : onGrid m k (gridPoint k x) = vertex m x := by
    unfold onGrid circlePoint gridAngle gridPoint vertex
    push_cast; congr 2 <;> field_simp
  have B (x : ℕ) : onGrid m k (gridPoint m x) = vertex k x := by
    unfold onGrid circlePoint gridAngle gridPoint vertex
    push_cast; congr 2 <;> field_simp
  have step (d x : ℕ) : gridPoint d x + 2*(d:ℤ) = gridPoint d (x+1:ℕ) := by
    unfold gridPoint; push_cast; ring
  have h := crossIffEndpointInside (m:=(m:ℤ)) (k:=(k:ℤ)) (by exact_mod_cast hm)
    (by exact_mod_cast hk) (gridPoint m j.val) (gridPoint k i.val)
  rw [step,step,B,B,A,A,Set.inter_comm] at h
  exact h

open Classical in
theorem countActive (m k : ℕ) (hm : 3 ≤ m) (hk : m < k) :
    ∑ i ∈ Finset.range m, activeVertex m k i =
      m - ((Finset.range m).filter fun i => ∃ j : Fin k, vertex m i = vertex k j.val).card := by
  classical
  let P := fun i => ∃ j : Fin k, vertex m i = vertex k j.val
  have he (i : ℕ) (hi : i ∈ Finset.range m) :
      activeVertex m k i = if ¬ P i then 1 else 0 := by
    have hh := sharedIffZero hm hk (⟨i,Finset.mem_range.mp hi⟩ : Fin m)
    change P i ↔ (gridPoint k i-m)%(2*m)=0 at hh
    have hn : 0 ≤ (gridPoint k i-m)%(2*m) := Int.emod_nonneg _ (by positivity)
    unfold activeVertex
    split_ifs <;> simp_all <;> omega
  rw [Finset.sum_congr rfl he,Finset.sum_boole]
  have htotal := Finset.card_filter_add_card_filter_not (s:=Finset.range m) P
  simp only [Finset.card_range] at htotal
  change ((Finset.range m).filter (fun i => ¬ P i)).card = m-((Finset.range m).filter P).card
  omega

open Classical in
theorem exactPairCount : ∀ m k : ℕ, 3 ≤ m → m < k →
    (allSides m ∩ allSides k).encard =
      ((2 * (m - ((Finset.range m).filter fun i => ∃ j : Fin k, vertex m i = vertex k j.val).card) : ℕ) : ℕ∞) := by
  classical
  intro m k hm hk
  rw [pairCountSum hm hk]
  let indicator := fun (i : Fin m) (j : Fin k) =>
    if (edge m i ∩ edge k j).Nonempty then (1:ℕ) else 0
  have asNat :
      (∑ i : Fin m, ∑ j : Fin k,
        if (edge m i ∩ edge k j).Nonempty then (1:ℕ∞) else 0) =
        ((∑ i : Fin m, ∑ j : Fin k, indicator i j : ℕ) : ℕ∞) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [indicator]
    split_ifs <;> rfl
  rw [asNat]
  congr 1
  have row (i : Fin m) : ∑ j, indicator i j = activeVertex m k i.val + activeVertex m k (i.val+1) := by
    dsimp [indicator]
    simp_rw [edgeIff hm hk]
    exact rowCount hm hk i.val
  simp_rw [row]
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range (fun i => activeVertex m k (i+1)),
    shiftedSum m (activeVertex m k) (activeEnd m k), countActive m k hm hk]
  omega

end AlignedPolygons


theorem three_not_le_two : ¬ ((3 : ℕ∞) ≤ 2) := by
  intro h
  have : (3 : ℕ) ≤ 2 := by exact_mod_cast h
  omega

theorem encard_biUnion_fin {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ s, f i).encard = ∑ i ∈ s, (f i).encard := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih h
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact h a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun e => ha (e ▸ hi))
    have ih' := ih (fun i hi j hj hij =>
      h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    rw [Finset.set_biUnion_insert, Set.encard_union_eq hd, Finset.sum_insert ha, ih']

theorem v2_iff (m k m' k' g : ℕ) (hg : 0 < g) (hm' : 0 < m') (hk' : 0 < k')
    (hm : m = m' * g) (hk : k = k' * g) (cop : Nat.Coprime m' k') :
    m.factorization 2 = k.factorization 2 ↔ (Odd m' ∧ Odd k') := by
  have e1 : m.factorization 2 = m'.factorization 2 + g.factorization 2 := by
    rw [hm, Nat.factorization_mul hm'.ne' hg.ne', Finsupp.add_apply]
  have e2 : k.factorization 2 = k'.factorization 2 + g.factorization 2 := by
    rw [hk, Nat.factorization_mul hk'.ne' hg.ne', Finsupp.add_apply]
  rw [e1, e2, add_left_inj]
  constructor
  · intro h
    have key : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
        a.factorization 2 = b.factorization 2 → Odd a := by
      intro a b ha hb hc hab
      by_contra hodd
      have h2 : 2 ∣ a := (Nat.not_odd_iff_even.mp hodd).two_dvd
      have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two ha.ne' h2
      have h2b : 2 ∣ b := Nat.dvd_of_factorization_pos (by omega)
      have := Nat.dvd_gcd h2 h2b
      rw [hc.gcd_eq_one] at this
      omega
    exact ⟨key m' k' hm' hk' cop h, key k' m' hk' hm' cop.symm h.symm⟩
  · rintro ⟨o1, o2⟩
    rw [Nat.factorization_eq_zero_of_not_dvd o1.not_two_dvd_nat,
      Nat.factorization_eq_zero_of_not_dvd o2.not_two_dvd_nat]

theorem odd_of_eq (a b x y : ℕ) (cop : Nat.Coprime a b)
    (h : (2 * x + 1) * b = (2 * y + 1) * a) : Odd a := by
  by_contra hne
  obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp hne
  have hb2 : Even b := by
    have : Even ((2 * x + 1) * b) := by rw [h, hc]; exact ⟨(2 * y + 1) * c, by ring⟩
    rcases Nat.even_mul.mp this with h' | h'
    · exact absurd h' (Nat.not_even_iff_odd.mpr ⟨x, rfl⟩)
    · exact h'
  have := Nat.dvd_gcd (show 2 ∣ a from ⟨c, by omega⟩) hb2.two_dvd
  rw [cop.gcd_eq_one] at this
  omega

theorem shared_arith (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (S : Finset ℕ)
    (hS : ∀ i, i ∈ S ↔ i < m ∧ ∃ j, (2 * i + 1) * k = (2 * j + 1) * m) :
    S.card = if m.factorization 2 = k.factorization 2 then m.gcd k else 0 := by
  obtain ⟨m', k', cop, hm', hk'⟩ := Nat.exists_coprime m k
  obtain ⟨g, hg⟩ : ∃ g, g = m.gcd k := ⟨_, rfl⟩
  rw [← hg] at hm' hk'
  rw [← hg]
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hm
  have hm'pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h, zero_mul] at hm'; omega
    · exact h
  have hk'pos : 0 < k' := by
    rcases Nat.eq_zero_or_pos k' with h | h
    · rw [h, zero_mul] at hk'; omega
    · exact h
  have red : ∀ i j, (2 * i + 1) * k = (2 * j + 1) * m →
      (2 * i + 1) * k' = (2 * j + 1) * m' := by
    intro i j h
    apply Nat.eq_of_mul_eq_mul_right hgpos
    rw [mul_assoc, mul_assoc, ← hk', ← hm']; exact h
  have hv := v2_iff m k m' k' g hgpos hm'pos hk'pos hm' hk' cop
  by_cases hodd : Odd m' ∧ Odd k'
  · rw [if_pos (hv.mpr hodd)]
    obtain ⟨⟨h, hh⟩, ⟨l, hl⟩⟩ := hodd
    have hSe : S = (Finset.range g).image (fun e => m' * e + h) := by
      ext i
      rw [hS, Finset.mem_image]
      constructor
      · rintro ⟨hi, j, hj⟩
        have hj' := red i j hj
        have hdvd : m' ∣ 2 * i + 1 := by
          have : m' ∣ (2 * i + 1) * k' := ⟨2 * j + 1, by rw [hj']; ring⟩
          exact cop.dvd_of_dvd_mul_right this
        obtain ⟨c, hc⟩ := hdvd
        have hcodd : Odd c := by
          by_contra hce
          obtain ⟨c', hc'⟩ := Nat.not_odd_iff_even.mp hce
          have : 2 * i + 1 = 2 * (m' * c') := by rw [hc, hc']; ring
          omega
        obtain ⟨e, he⟩ := hcodd
        have hi2 : i = m' * e + h := by
          have : 2 * i + 1 = 2 * (m' * e + h) + 1 := by rw [hc, he, hh]; ring
          omega
        refine ⟨e, ?_, hi2.symm⟩
        rw [Finset.mem_range]
        by_contra hge
        push Not at hge
        have h1 : m' * g ≤ m' * e := Nat.mul_le_mul_left _ hge
        rw [← hm'] at h1
        omega
      · rintro ⟨e, he, rfl⟩
        rw [Finset.mem_range] at he
        constructor
        · have h1 : m' * (e + 1) ≤ m' * g := Nat.mul_le_mul_left _ (by omega)
          have h2 : m' * (e + 1) = m' * e + m' := by ring
          rw [hm']
          omega
        · refine ⟨2 * e * l + e + l, ?_⟩
          rw [hk', hm', hh, hl]; ring
    rw [hSe, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    have hab' : m' * a + h = m' * b + h := hab
    exact Nat.eq_of_mul_eq_mul_left hm'pos (by omega)
  · rw [if_neg (fun hc => hodd (hv.mp hc)), Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    rw [hS] at hi
    obtain ⟨_, j, hj⟩ := hi
    have hj' := red i j hj
    exact hodd ⟨odd_of_eq m' k' i j cop hj', odd_of_eq k' m' j i cop.symm hj'.symm⟩

open Classical in
theorem shared_count (m k : ℕ) (hm : 3 ≤ m) (hk : m < k) :
    ((Finset.range m).filter fun i => ∃ j : Fin k,
      OMA.S_oeis_a399147.vertex m i = OMA.S_oeis_a399147.vertex k j.val).card
      = if m.factorization 2 = k.factorization 2 then m.gcd k else 0 := by
  apply shared_arith m k (by omega) (by omega)
  intro i
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, j, hj⟩
    exact ⟨hi, j.val, (AlignedPolygons.vertex_eq_grid (⟨i, hi⟩ : Fin m) j).mp hj⟩
  · rintro ⟨hi, j, hj⟩
    have hjk : j < k := by
      by_contra hge
      push Not at hge
      have h1 : (2 * i + 1) * k < (2 * m) * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h2 : (2 * k + 1) * m ≤ (2 * j + 1) * m := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact ⟨hi, ⟨j, hjk⟩, (AlignedPolygons.vertex_eq_grid (⟨i, hi⟩ : Fin m) ⟨j, hjk⟩).mpr hj⟩

theorem conjB (n : ℕ)
    (hA : ∀ p : ℝ × ℝ, (OMA.S_oeis_a399147.incidentOrders n p).encard ≤ 2) :
    (OMA.S_oeis_a399147.crossingPoints n).encard
      = (OMA.S_oeis_a399147.conjecturedCount n : ℕ∞) := by
  have mem : ∀ (p : ℝ × ℝ) (m : ℕ), 3 ≤ m → m ≤ n → p ∈ AlignedPolygons.allSides m →
      m ∈ OMA.S_oeis_a399147.incidentOrders n p := by
    intro p m h3 hn hp
    exact ⟨h3, hn, hp⟩
  have hU : OMA.S_oeis_a399147.crossingPoints n
      = ⋃ q ∈ (Finset.Icc 3 n).sigma (fun k => Finset.Ico 3 k),
        (AlignedPolygons.allSides q.2 ∩ AlignedPolygons.allSides q.1) := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico, exists_prop,
      Set.mem_inter_iff]
    constructor
    · intro hp
      have hp2 : (2 : ℕ∞) ≤ (OMA.S_oeis_a399147.incidentOrders n p).encard := hp
      have h1 : 1 < (OMA.S_oeis_a399147.incidentOrders n p).encard :=
        lt_of_lt_of_le (by norm_num) hp2
      obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp h1
      obtain ⟨ha3, han, hai⟩ := ha
      obtain ⟨hb3, hbn, hbi⟩ := hb
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨⟨b, a⟩, ⟨⟨hb3, hbn⟩, ha3, h⟩, hai, hbi⟩
      · exact ⟨⟨a, b⟩, ⟨⟨ha3, han⟩, hb3, h⟩, hbi, hai⟩
    · rintro ⟨⟨k, m⟩, ⟨⟨hk3, hkn⟩, hm3, hmk⟩, hpm, hpk⟩
      dsimp only at hk3 hkn hm3 hmk hpm hpk
      have h1 : 1 < (OMA.S_oeis_a399147.incidentOrders n p).encard :=
        Set.one_lt_encard_iff.mpr ⟨m, k, mem p m hm3 (by omega) hpm, mem p k hk3 hkn hpk,
          by omega⟩
      have h2 := Order.add_one_le_of_lt h1
      have e : (1 : ℕ∞) + 1 = 2 := by norm_num
      rw [e] at h2
      exact h2
  have disj : ∀ q ∈ (Finset.Icc 3 n).sigma (fun k => Finset.Ico 3 k),
      ∀ q' ∈ (Finset.Icc 3 n).sigma (fun k => Finset.Ico 3 k), q ≠ q' →
      Disjoint (AlignedPolygons.allSides q.2 ∩ AlignedPolygons.allSides q.1)
        (AlignedPolygons.allSides q'.2 ∩ AlignedPolygons.allSides q'.1) := by
    rintro ⟨k, m⟩ hq ⟨k', m'⟩ hq' hne
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hq hq'
    obtain ⟨⟨hk3, hkn⟩, hm3, hmk⟩ := hq
    obtain ⟨⟨hk3', hkn'⟩, hm3', hmk'⟩ := hq'
    rw [Set.disjoint_left]
    rintro p ⟨hpm, hpk⟩ ⟨hpm', hpk'⟩
    have i1 := mem p m hm3 (by omega) hpm
    have i2 := mem p k hk3 hkn hpk
    have i3 := mem p m' hm3' (by omega) hpm'
    have i4 := mem p k' hk3' hkn' hpk'
    have three : ∀ a b c : ℕ, a ∈ OMA.S_oeis_a399147.incidentOrders n p →
        b ∈ OMA.S_oeis_a399147.incidentOrders n p →
        c ∈ OMA.S_oeis_a399147.incidentOrders n p → a ≠ b → a ≠ c → b ≠ c → False := by
      intro a b c ha hb hc hab hac hbc
      have h3 : ({a, b, c} : Set ℕ).encard = 3 :=
        Set.encard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
      have sub : ({a, b, c} : Set ℕ) ⊆ OMA.S_oeis_a399147.incidentOrders n p := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      have h4 := le_trans (Set.encard_le_encard sub) (hA p)
      rw [h3] at h4
      exact three_not_le_two h4
    by_cases c1 : m' = m ∨ m' = k
    · by_cases c2 : k' = m ∨ k' = k
      · apply hne
        have h5 : m' = m ∧ k' = k := by omega
        obtain ⟨rfl, rfl⟩ := h5
        rfl
      · push Not at c2
        exact three m k k' i1 i2 i4 (by omega) (Ne.symm c2.1) (Ne.symm c2.2)
    · push Not at c1
      exact three m k m' i1 i2 i3 (by omega) (Ne.symm c1.1) (Ne.symm c1.2)
  have key : ∀ k ∈ Finset.Icc 3 n, ∀ m ∈ Finset.Ico 3 k,
      (AlignedPolygons.allSides m ∩ AlignedPolygons.allSides k).encard
        = ((2 * (m - if m.factorization 2 = k.factorization 2 then m.gcd k else 0) : ℕ) : ℕ∞) := by
    intro k _ m hm
    rw [Finset.mem_Ico] at hm
    rw [AlignedPolygons.exactPairCount m k hm.1 hm.2, shared_count m k hm.1 hm.2]
  rw [hU, encard_biUnion_fin _ _ disj, Finset.sum_sigma]
  refine (Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl
    (fun m hm => key k hk m hm))).trans ?_
  unfold OMA.S_oeis_a399147.conjecturedCount
  simp only [Finset.mul_sum, Nat.cast_sum]

end OMA399147

theorem OMA.solution : type_of% @OMA.S_oeis_a399147.main := by
  intro n _
  exact ⟨OMA399147.conjA n, OMA399147.conjB n (OMA399147.conjA n)⟩

