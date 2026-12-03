import OMAReductions.R_oeis_a273110_R1
import Mathlib

/-!
# Ordered four-square representations for A273110

Sun's Theorem 1.4(iv) in *Refining Lagrange's four-square theorem*
(https://arxiv.org/abs/1604.06723) uses the two branches x=0 and x=y+z.
Its statement does not impose z≤w. Here the identity for tripling a sum of three squares supplies an ordered
representation throughout the exceptional class 15 modulo 24.
Every squarefree core below 4096 is covered. In the two remaining residue
classes, an integer point on the sphere of squared radius 3n with one
coordinate at least twice the other two in absolute value also suffices.
Only indices missing that cap need the Eisenstein norm windows below.
Duke's sphere equidistribution theorem implies eventual cap occupancy for
these squarefree radii in ordinary mathematics. No cutoff is assumed here.
-/

namespace OMA.R_oeis_a273110_R1_H2_R1

-- The permitted imports exclude other proof files. The following Legendre core comes
-- from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean, commit
-- 4fe10d065efe9e15b5b08dc35eaecaff3135555e. Original attribution follows.
-- Credit: @R0kett (Antigravity Neon 5-Agent Team).
-- Reuses Ankeny's squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- community proof proofs/OeisA241898.conjecture_2.lean by @amurthy04 (PR 1166) and
-- proofs/oeis-a377224.R1.H1.lean by @JamesSlash, adding the strong-induction 4^a reduction
-- and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace ThreeSquares

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2 = m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2 = k) := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩



lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x^2+y^2+z^2 = m) := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x^2+y^2+z^2 = m) := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb

theorem primitive {n : ℕ} (h4 : ¬ 4 ∣ n) (h7 : n % 8 ≠ 7) :
    ∃ x y z : ℕ, n = x^2+y^2+z^2 := by
  obtain ⟨x,y,z,h⟩ := three_squares_of_squarefree three_squares_squarefree n (by omega)
  exact ⟨x,y,z,h.symm⟩

end ThreeSquares


private lemma sort_squares (a b c : ℕ) : ∃ u v t : ℕ, u ≤ v ∧ v ≤ t ∧
    a^2+b^2+c^2 = u^2+v^2+t^2 := by
  let x := min a b
  let y := max a b
  have hxy : x ≤ y := (min_le_left _ _).trans (le_max_left _ _)
  have eq : a^2+b^2 = x^2+y^2 := by
    rcases le_total a b with h|h
    · simp [x,y,min_eq_left h,max_eq_right h]
    · simp [x,y,min_eq_right h,max_eq_left h,add_comm]
  rcases le_total c x with h|h
  · exact ⟨c,x,y,h,hxy,by omega⟩
  rcases le_total c y with h'|h'
  · exact ⟨x,c,y,h,h',by omega⟩
  · exact ⟨x,y,c,hxy,h',by omega⟩

private lemma three {n a b c : ℕ} (pos : 0 < n) (eq : n = a^2+b^2+c^2) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  obtain ⟨z,w,y,zw,wy,hs⟩ := sort_squares a b c
  have yp : 0 < y := by
    by_contra! h
    obtain rfl : y = 0 := by omega
    obtain rfl : w = 0 := by omega
    obtain rfl : z = 0 := by omega
    have hn : n = 0 := eq.trans hs
    omega
  exact ⟨0,y,z,w,yp,zw.trans wy,zw,by simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] using (show n = y^2+z^2+w^2 by omega),⟨5*(y+z), by ring⟩⟩

private lemma hex {n y z w : ℕ} (pos : 0 < y) (zy : z ≤ y) (zw : z ≤ w)
    (eq : n = w^2 + 2*(y^2+y*z+z^2)) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  exact ⟨y+z,y,z,w,pos,zy,zw,by rw [eq]; ring,⟨13*(y+z),by ring⟩⟩

private lemma hex_unsorted {n a b w : ℕ} (pos : 0 < a+b) (small : min a b ≤ w)
    (eq : n = w^2+2*(a^2+a*b+b^2)) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  rcases le_total a b with h|h
  · exact hex (y := b) (z := a) (w := w) (by omega) h (by simpa [min_eq_left h] using small)
      (by rw [eq]; ring)
  · exact hex (by omega : 0 < a) h (by simpa [min_eq_right h] using small) eq

private lemma nonsquare {n y z w : ℕ} (res : n % 8 = 7)
    (eq : n = w^2 + 2*(y^2+y*z+z^2)) : 0 < y+z := by
  by_contra! h
  obtain rfl : y = 0 := by omega
  obtain rfl : z = 0 := by omega
  simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero,
    add_zero] at eq
  rw [eq, Nat.pow_mod] at res
  have hw := Nat.mod_lt w (by decide : 0 < 8)
  interval_cases q : w % 8 <;> simp_all

/-- Tripling a sum of three squares gives a free coordinate equal to their
sum. The two adjacent gaps among the three coordinates are both at most it. -/
private lemma triple_three {n a b c : ℕ} (res : n % 8 = 7)
    (eq : n = 3*(a^2+b^2+c^2)) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  have sorted (u v t : ℕ) (uv : u ≤ v) (vt : v ≤ t) (hn : n = 3*(u^2+v^2+t^2)) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le uv
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le vt
    let w := 3*u+2*d+e
    have norm : n = w^2+2*(d^2+d*e+e^2) := by rw [hn]; dsimp [w]; ring
    exact hex_unsorted (nonsquare res norm) (by dsimp [w]; omega) norm
  obtain ⟨u,v,t,uv,vt,hs⟩ := sort_squares a b c
  exact sorted u v t uv vt (by rw [eq,hs])

private lemma square_scale {m k : ℕ} (pk : 0 < k) (h : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ m = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2))) :
    (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ k^2*m = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  obtain ⟨x,y,z,w,yp,zy,zw,eq,r,hr⟩ := h
  refine ⟨k*x,k*y,k*z,k*w,Nat.mul_pos pk yp,Nat.mul_le_mul_left _ zy,
    Nat.mul_le_mul_left _ zw,by rw [eq]; ring,k*r,?_⟩
  linear_combination k^2*hr

private lemma known_primitive {n : ℕ} (pos : 0 < n) (h4 : ¬ 4 ∣ n)
    (h7 : n % 24 ≠ 7) (h23 : n % 24 ≠ 23) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  by_cases res : n % 8 = 7
  · have d : 3 ∣ n := by omega
    obtain ⟨m,hm⟩ := d
    obtain ⟨a,b,c,eq⟩ := ThreeSquares.primitive (n:=m) (by omega) (by omega)
    exact triple_three res (by rw [hm,eq])
  · obtain ⟨a,b,c,eq⟩ := ThreeSquares.primitive h4 res
    exact three pos eq

/-- All positive square multiples of the covered classes admit ordered witnesses. -/
theorem covered_classes (k m : ℕ) (pk : 0 < k) (pos : 0 < m) (h4 : ¬ 4 ∣ m)
    (h7 : m % 24 ≠ 7) (h23 : m % 24 ≠ 23) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ k^2*m = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) :=
  square_scale pk (known_primitive pos h4 h7 h23)

private lemma window {n a b w : ℕ} (res : n % 8 = 7)
    (eq : n = w^2+2*(a^2+a*b+b^2)) (win : n ≤ 7*w^2) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  have small : min a b ≤ w := by
    by_contra! h
    have ha : w < a := lt_of_lt_of_le h (min_le_left _ _)
    have hb : w < b := lt_of_lt_of_le h (min_le_right _ _)
    nlinarith [Nat.mul_self_lt_mul_self ha, Nat.mul_self_lt_mul_self hb,
      Nat.mul_le_mul ha.le hb.le]
  exact hex_unsorted (nonsquare res eq) small eq

private lemma ramified {n u v w : ℕ} (res : n % 8 = 7)
    (eq : n = w^2+6*(u^2+u*v+v^2)) (win : n ≤ 7*w^2) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  have lift (a b : ℕ) (h : b ≤ a) (he : n = w^2+6*(a^2+a*b+b^2)) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    exact window (a:=r) (b:=3*b+r) res (by rw [he]; ring) win
  rcases le_total v u with h|h
  · exact lift u v h eq
  · exact lift v u h (by rw [eq]; ring)

/- Finite certificate for 7 mod 8 below 4096. The three base-64 digits
encode w, y and z, with x=y+z. The kernel checks every encoded witness. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma small {n : ℕ} (res : n % 8 = 7) (hn : n < 4096) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  let codes : List ℕ := [4161, 12353, 12417, 20545, 20609, 12482, 28737, 28801, 12609, 20675, 36929, 36993, 28867, 28993,
    37058, 45121, 45185, 37185, 20867, 45250, 37249, 53313, 53377, 12865, 45378, 53442, 37314, 53443,
    61505, 61569, 53570, 53633, 61634, 45381, 61635, 61761, 69697, 69761, 61825, 53573, 69826, 37318,
    69827, 69953, 61890, 77889, 77953, 61891, 53889, 78018, 62017, 78019, 78145, 62018, 78146, 86081,
    86145, 53954, 70209, 86210, 78211, 86211, 86337, 78149, 86338, 86401, 94273, 94337, 62147, 45703,
    94402, 86466, 94403, 94529, 86467, 94530, 94593, 86593, 102465, 102529, 86594, 94595, 102594, 62150,
    102595, 102721, 86470, 102722, 102785, 86659, 78657, 110657, 110721, 102787, 102850, 110786, 102725, 110787,
    110913, 78471, 110914, 110977, 94914, 102978, 86850, 118849, 118913, 111042, 94790, 118978, 111043, 118979,
    119105, 111169, 119106, 119169, 111170, 78725, 111233, 86978, 127041, 127105, 111046, 119109, 127170, 111235,
    127171, 127297, 111173, 127298, 127361, 111299, 119425, 111174, 111237, 127363, 135233, 135297, 127301, 127427,
    135362, 119490, 135363, 135489, 78917, 135490, 135553, 127617, 119429, 86983, 119617, 135555, 135618, 143425,
    143489, 135619, 127682, 143554, 135745, 143555, 143681, 135746, 143682, 143745, 87173, 127809, 119683, 135622,
    143747, 143810, 135811, 151617, 151681, 135749, 127623, 151746, 135875, 151747, 151873, 135813, 151874, 151937,
    111433, 95115, 143814, 136002, 151939, 152002, 136065, 151877, 159809, 159873, 127877, 152129, 159938, 143942,
    159939, 160065, 152193, 160066, 160129, 128066, 152006, 135817, 119877, 160131, 160194, 152258, 160069, 160195,
    168001, 168065, 160321, 152134, 168130, 160322, 168131, 168257, 135882, 168258, 168321, 160198, 144323, 152449,
    160387, 168323, 168386, 160325, 168261, 168387, 160451, 176193, 176257, 160389, 144450, 176322, 136386, 176323,
    176449, 160578, 176450, 176513, 160641, 152453, 168579, 160454, 176515, 176578, 111566, 176453, 176579, 160643,
    168518, 184385, 184449, 168769, 176706, 184514, 176769, 184515, 184641, 152267, 184642, 184705, 168583, 176771,
    160833, 176834, 184707, 184770, 168521, 184645, 184771, 176710, 176773, 184897, 192577, 192641, 184898, 168899,
    192706, 160585, 192707, 192833, 184774, 192834, 192897, 184963, 152459, 185026, 184901, 192899, 192962, 185027,
    192837, 192963, 184965, 168902, 193089, 160901, 200769, 200833, 185154, 193153, 200898, 185217, 200899, 201025,
    185030, 201026, 201089, 161090, 193218, 193093, 185219, 201091, 201154, 185282, 201029, 201155, 184969, 193345,
    201281, 185158, 144775, 208961, 209025, 201345, 193409, 209090, 193159, 209091, 209217, 153153, 209218, 209281,
    201410, 201285, 185473, 152527, 209283, 209346, 201286, 209221, 209347, 201537, 193350, 209473, 193413, 201538,
    209474, 217153, 217217, 185538, 201351, 217282, 209350, 217283, 217409, 209539, 217410, 217473, 209477, 193478,
    201666, 209603, 217475, 217538, 209541, 217413, 217539, 185290, 201605, 217665, 209730, 193605, 217666, 209793,
    225345, 225409, 209606, 201794, 225474, 185417, 225475, 225601, 209795, 225602, 225665, 209858, 201419, 217795,
    209545, 225667, 225730, 209734, 225605, 225731, 137030, 201797, 225857, 209985, 193921, 225858, 185795, 225921,
    233537, 233601, 177481, 225734, 233666, 217673, 233667, 233793, 225986, 233794, 233857, 201611, 225987, 209863,
    225862, 233859, 233922, 226113, 233797, 233923, 202113, 226114, 234049, 121026, 226177, 234050, 225927, 234113,
    210053, 241729, 241793, 233926, 225865, 241858, 234115, 241859, 241985, 234053, 241986, 242049, 234179, 226243,
    234054, 234117, 242051, 242114, 210118, 241989, 242115, 234306, 193614, 242241, 234369, 226370, 242242, 234182,
    242305, 226433, 210307, 249921, 249985, 234371, 225995, 250050, 234434, 250051, 250177, 234121, 250178, 250241,
    234310, 242246, 242309, 210309, 250243, 250306, 234561, 250181, 250307, 210059, 218311, 250433, 234186, 242311,
    250434, 234625, 250497, 234438, 210498, 242249, 258113, 258177, 120719, 250499, 258242, 250562, 258243, 258369,
    242627, 258370, 258433, 250438, 250501, 210375, 250689, 258435]
  let word (k : Fin 512) := codes[k.val]?.getD 0
  let a (k : Fin 512) := word k / 64 % 64
  let b (k : Fin 512) := word k % 64
  let w (k : Fin 512) := word k / 4096
  have cert : ∀ k : Fin 512, 0 < a k ∧ b k ≤ a k ∧ b k ≤ w k ∧
      8*k.val+7 = (w k)^2+2*((a k)^2+(a k)*(b k)+(b k)^2) := by decide
  let k : Fin 512 := ⟨n/8,by omega⟩
  obtain ⟨hp,hy,hw,he⟩ := cert k
  have ix : n = 8*k.val+7 := by dsimp [k]; omega
  exact hex hp hy hw (ix.trans he)

/-- Every positive square multiple of a squarefree core below 4096
satisfies the full ordered four-square conclusion. -/
theorem covered_small_cores (k m : ℕ) (pk : 0 < k) (pos : 0 < m)
    (sf : Squarefree m) (hm : m < 4096) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ k^2*m = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  apply square_scale pk
  by_cases res : m % 8 = 7
  · exact small res hm
  have h4 : ¬ 4 ∣ m := Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two
  exact known_primitive pos h4 (by omega) (by omega)

/-- In the cap, align all three residues modulo three and sort their signed
coordinates. The two gaps and the sum are divisible by three. Dividing them
by three gives the Eisenstein coordinates and the free coordinate. -/
private lemma signed_cap {n : ℕ} (res : n % 8 = 7) (a b c : ℤ)
    (sph : 3*(n:ℤ) = a^2+b^2+c^2) (bc : b ≤ c)
    (ac : c ≤ a) (ab : -a ≤ 2*b) (rb : (b : ZMod 3) = (a : ZMod 3))
    (rc : (c : ZMod 3) = (a : ZMod 3)) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  obtain ⟨i,hi⟩ : (3:ℤ) ∣ c-b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; rw [rb,rc]; ring)
  obtain ⟨j,hj⟩ : (3:ℤ) ∣ a-c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; rw [rc]; ring)
  let u := i.toNat
  let v := j.toNat
  let w := (b+2*i+j).toNat
  have ui : (u:ℤ) = i := Int.toNat_of_nonneg (by omega)
  have vj : (v:ℤ) = j := Int.toNat_of_nonneg (by omega)
  have wi : (w:ℤ) = b+2*i+j := Int.toNat_of_nonneg (by omega)
  have uw : u ≤ w := by omega
  have ce : c = b+3*i := by omega
  have ae : a = b+3*i+3*j := by omega
  have e : (n:ℤ) = (w:ℤ)^2+2*((u:ℤ)^2+u*v+(v:ℤ)^2) := by
    rw [ce,ae] at sph
    rw [ui,vj,wi]
    nlinarith only [sph]
  have norm : n = w^2+2*(u^2+u*v+v^2) := by exact_mod_cast e
  exact hex_unsorted (nonsquare res norm) ((min_le_left _ _).trans uw) norm

theorem cap_witness {n a b c : ℕ} (res : n % 8 = 7) (sph : 3*n = a^2+b^2+c^2)
    (ab : 2*b ≤ a) (ac : 2*c ≤ a) : (∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧
      IsSquare ((x+4*y+4*z)^2+(9*x+3*y+3*z)^2)) := by
  have table : ∀ A B C : ZMod 3, A^2+B^2+C^2=0 →
      (B=A ∨ -B=A) ∧ (C=A ∨ -C=A) := by decide
  have mod : (a:ZMod 3)^2+(b:ZMod 3)^2+(c:ZMod 3)^2 = 0 := by
    have h := congrArg (fun x : ℕ => (x : ZMod 3)) sph
    push_cast at h
    have h3 : (3 : ZMod 3) = 0 := by decide
    simpa [h3] using h.symm
  obtain ⟨hb,hc⟩ := table _ _ _ mod
  have sign (x : ℕ) (h : (x:ZMod 3)=(a:ZMod 3) ∨ -(x:ZMod 3)=(a:ZMod 3)) :
      ∃ q : ℤ, (q=(x:ℤ) ∨ q= -(x:ℤ)) ∧ (q:ZMod 3)=(a:ZMod 3) := by
    rcases h with h|h
    · exact ⟨x,Or.inl rfl,by simpa using h⟩
    · exact ⟨-(x:ℤ),Or.inr rfl,by simpa using h⟩
  obtain ⟨B,sB,rB⟩ := sign b hb
  obtain ⟨C,sC,rC⟩ := sign c hc
  have sp : 3*(n:ℤ) = (a:ℤ)^2+B^2+C^2 := by
    have h : 3*(n:ℤ) = (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2 := by exact_mod_cast sph
    rcases sB with hB|hB <;> rcases sC with hC|hC <;> rw [hB,hC] <;> simpa using h
  have ba : B ≤ a ∧ -(a:ℤ) ≤ 2*B := by rcases sB with h|h <;> omega
  have ca : C ≤ a ∧ -(a:ℤ) ≤ 2*C := by rcases sC with h|h <;> omega
  rcases le_total B C with h|h
  · exact signed_cap res a B C sp h ca.1 ba.2 (by simpa using rB) (by simpa using rC)
  · exact signed_cap res a C B (by rw [sp]; ring) h ba.1 ca.2 (by simpa using rC) (by simpa using rB)

/-- On the class 7 modulo 24, require a large coordinate in
w²+6(u²+uv+v²). Multiplication by the Eisenstein prime above 3
turns the binary term into twice another Eisenstein norm. -/
def H1 : Prop := ∀ n : ℕ, Squarefree n → 4096 ≤ n → n % 24 = 7 →
  (∀ a b c : ℕ, 3*n = a^2+b^2+c^2 → 2*b ≤ a → 2*c ≤ a → False) →
  ∃ u v w : ℕ, n = w^2+6*(u^2+u*v+v^2) ∧ n ≤ 7*w^2

/-- On the class 23 modulo 24 the free coordinate is a multiple of 3. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → 4096 ≤ n → n % 24 = 23 →
  (∀ a b c : ℕ, 3*n = a^2+b^2+c^2 → 2*b ≤ a → 2*c ≤ a → False) →
  ∃ u v t : ℕ, n = 9*t^2+2*(u^2+u*v+v^2) ∧ n ≤ 63*t^2

theorem main : H1 → H2 → OMA.R_oeis_a273110_R1.H2 := by
  intro h1 h2 n _ pos
  obtain ⟨m,k,hkm,sf⟩ := Nat.sq_mul_squarefree n
  have pprod : 0 < k^2*m := by rwa [hkm]
  have pk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at pprod
  have pm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    simp [hz] at pprod
  rw [← hkm]
  by_cases hm : m < 4096
  · exact covered_small_cores k m pk pm sf hm
  apply square_scale pk
  by_cases hcap : ∃ a b c : ℕ, 3*m = a^2+b^2+c^2 ∧ 2*b ≤ a ∧ 2*c ≤ a
  · obtain ⟨a,b,c,eq,ab,ac⟩ := hcap
    by_cases res : m % 8 = 7
    · exact cap_witness res eq ab ac
    have h4 : ¬ 4 ∣ m := Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two
    exact known_primitive pm h4 (by omega) (by omega)
  have emptyCap : ∀ a b c : ℕ, 3*m = a^2+b^2+c^2 → 2*b ≤ a → 2*c ≤ a → False :=
    fun a b c eq ab ac => hcap ⟨a,b,c,eq,ab,ac⟩
  by_cases h7 : m % 24 = 7
  · obtain ⟨u,v,w,eq,win⟩ := h1 m sf (by omega) h7 emptyCap
    exact ramified (by omega) eq win
  by_cases h23 : m % 24 = 23
  · obtain ⟨u,v,t,eq,win⟩ := h2 m sf (by omega) h23 emptyCap
    exact window (a:=u) (b:=v) (w:=3*t) (by omega) (by rw [eq]; ring) (by nlinarith)
  have h4 : ¬ 4 ∣ m := Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two
  exact known_primitive pm h4 h7 h23

end OMA.R_oeis_a273110_R1_H2_R1
