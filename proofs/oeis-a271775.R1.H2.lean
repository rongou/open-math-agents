import OMAReductions.R_oeis_a271775_R1

-- Step oeis-a271775.R1.H2 of reduction oeis-a271775.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a271775.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a271775) and its final theorem is renamed
-- (OMA.solution -> oma_root_main_oeis_a271775); all credit for that proof goes to its author(s).
-- The step is derived from the root theorem in the tail after it.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).


/-!
# Positivity of Zhi-Wei Sun's A271775

Every natural number is x²+y²+z²+w² with y≤x, z≤y, z≤w, and square difference x-y.
Credit: @PianothShaveck. Problem by Zhi-Wei Sun. OMA statement by
@Interne52105110. The formal three-square theorem below is from @R0kett's
proof of Erdos1107.erdos_1107.variants.two.R2.H1, building on @amurthy04
and @JamesSlash. The finite-prefix reduction R1 is by @gblacher2 (PR #120703).
Our proof establishes the original statement for all n.

For odd n, rotate a three-square representation of 2n-d^4 using integral
quaternion matrices of scale 231 (or scale 9 on the sphere of 1/81 the
squared radius). A common pair of linear inequalities on each closed triangle
gives an ordered witness with gap d² once n≥38d^4. A separate bitset certificate
checks the exact finite complement. All computations are reduced by the kernel.
-/

-- Extracted from OMA at 4bba6fc08239377ee713bbaa13cf9d9b544fe532.
-- Removed the reduction import and the OMA.solution wrapper. See README.md and LICENSE.

-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Credit: @R0kett (Antigravity Neon 5-Agent Team).
-- Reuses Ankeny's squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- community proof proofs/OeisA241898.conjecture_2.lean by @amurthy04 (PR 1166) and
-- proofs/oeis-a377224.R1.H1.lean by @JamesSlash, adding the strong-induction 4^a reduction
-- and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMA1107R2H1Legendre

/-- `k` is a sum of three natural squares. -/
def S3 (k : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → S3 m) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → S3 k := by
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
    (hb : (Q : ℤ) * h = b ^ 2 + m) : S3 m := by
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
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : S3 m := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb



/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → S3 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMA1107R2H1Legendre

namespace A271775

/-- The witness predicate of OMA's A271775 statement. -/
def Good (n : ℕ) : Prop :=
  ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ y ≤ x ∧ z ≤ y ∧ z ≤ w ∧ IsSquare (x - y)

def ThreeSquaresSuffices : Prop :=
  ∀ n : ℕ, (∀ j u : ℕ, n ≠ 4 ^ j * (8 * u + 7)) →
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n

private theorem ordered_three {n : ℕ} (h : ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n ∧ c ≤ b ∧ b ≤ a := by
  obtain ⟨a, b, c, h⟩ := h
  rcases le_total a b with hab | hba <;>
    rcases le_total a c with hac | hca <;>
    rcases le_total b c with hbc | hcb
  all_goals
    first
    | exact ⟨a, b, c, h, by omega, by omega⟩
    | exact ⟨a, c, b, by linarith, by omega, by omega⟩
    | exact ⟨b, a, c, by linarith, by omega, by omega⟩
    | exact ⟨b, c, a, by linarith, by omega, by omega⟩
    | exact ⟨c, a, b, by linarith, by omega, by omega⟩
    | exact ⟨c, b, a, by linarith, by omega, by omega⟩

theorem good_sixteen_mul {n : ℕ} (h : Good n) : Good (16 * n) := by
  obtain ⟨x, y, z, w, hn, hyx, hzy, hzw, r, hr⟩ := h
  refine ⟨4*x, 4*y, 4*z, 4*w, ?_, by omega, by omega, by omega, 2*r, ?_⟩
  · rw [hn]
    ring
  · have hs : 4*x - 4*y = 4*(x-y) := by omega
    rw [hs, hr]
    ring

private theorem good_double {m : ℕ}
    (h : ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = m) : Good (2*m) := by
  obtain ⟨a, b, c, hsum, hcb, hba⟩ := ordered_three h
  refine ⟨a, a, b-c, b+c, ?_, le_rfl, by omega, by omega, 0, by simp⟩
  have hb : b = (b-c) + c := by omega
  calc
    2*m = 2*a^2 + 2*b^2 + 2*c^2 := by linarith
    _ = a^2 + a^2 + (b-c)^2 + (b+c)^2 := by
      conv_lhs => rw [hb]
      conv_rhs => rw [show b+c = (b-c)+2*c by omega]
      ring

private theorem not_exception {n : ℕ} (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∀ j u : ℕ, n ≠ 4 ^ j * (8*u+7) := by
  intro j u heq
  cases j with
  | zero =>
    simp at heq
    omega
  | succ j =>
    rw [pow_succ, mul_assoc, mul_comm 4, ← mul_assoc, mul_comm _ 4] at heq
    omega

private theorem sq_residue (a : ℕ) :
    a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4 ∨ (a ^ 2 % 8 = 1 ∧ a % 2 = 1) := by
  have h : a % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : a % 2 = a % 8 % 2 := by omega
  rw [Nat.pow_mod a 2 8, he]
  generalize a % 8 = r at *
  interval_cases r <;> decide

private theorem order_residue3 {a b c u : ℕ} (h : a^2 + b^2 + c^2 = 32*u+27) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
  have hmod : (a^2 % 8 + b^2 % 8 + c^2 % 8) % 8 = 3 := by omega
  rcases sq_residue a with ha | ha | ha <;>
    rcases sq_residue b with hb | hb | hb <;>
    rcases sq_residue c with hc | hc | hc <;> omega

private theorem positive_residue6 {a b c u : ℕ} (h : a^2 + b^2 + c^2 = 8*u+6) : 0 < c := by
  by_contra hc
  have hc0 : c = 0 := by omega
  simp [hc0] at h
  have hmod : (a^2 % 8 + b^2 % 8) % 8 = 6 := by omega
  rcases sq_residue a with ha | ha | ha <;>
    rcases sq_residue b with hb | hb | hb <;> omega

private theorem good_exception_even_base (legendre : ThreeSquaresSuffices) (u : ℕ) :
    Good (2 * (8*u+7)) := by
  obtain ⟨a, b, c, hsum, hcb, hba⟩ :=
    ordered_three (legendre (32*u+27) (not_exception (by omega) (by omega)))
  obtain ⟨ha, hb, hc⟩ := order_residue3 hsum
  let x := (a+1)/2
  let y := (a-1)/2
  let z := (b-c)/2
  let w := (b+c)/2
  have hgap : x - y = 1 := by dsimp [x, y]; omega
  have hyx : y ≤ x := by dsimp [x, y]; omega
  have hzy : z ≤ y := by dsimp [z, y]; omega
  have hzw : z ≤ w := by dsimp [z, w]; omega
  have hsa : a = x + y := by dsimp [x, y]; omega
  have hsb : b = w + z := by dsimp [w, z]; omega
  have hsc : w = c + z := by dsimp [w, z]; omega
  have hxy : x = y + 1 := by omega
  refine ⟨x, y, z, w, ?_, hyx, hzy, hzw, 1, by simpa using hgap⟩
  rw [hsa, hsb, hsc, hxy] at hsum
  rw [hxy, hsc]
  linarith only [hsum]

private theorem good_exception_odd_base (legendre : ThreeSquaresSuffices) (u : ℕ) :
    Good (2 * (4 * (8*u+7))) := by
  obtain ⟨a, b, c, hsum, hcb, hba⟩ :=
    ordered_three (legendre (8*u+6) (not_exception (by omega) (by omega)))
  have hc := positive_residue6 hsum
  let y := a-1
  let z := b-c
  have hay : a = y+1 := by dsimp [y]; omega
  have hbz : b = z+c := by dsimp [z]; omega
  refine ⟨2*(a+1), 2*y, 2*z, 2*(b+c), ?_, by omega, ?_, ?_, 2, ?_⟩
  · rw [hay, hbz] at hsum ⊢
    linarith only [hsum]
  · dsimp [y, z]
    omega
  · dsimp [z]
    omega
  · norm_num
    omega

private theorem good_exception (legendre : ThreeSquaresSuffices) (j u : ℕ) :
    Good (2 * (4^j * (8*u+7))) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simpa using good_exception_even_base legendre u
    | 1 => simpa using good_exception_odd_base legendre u
    | k+2 =>
      convert good_sixteen_mul (ih k (by omega)) using 1
      rw [pow_add]
      ring

theorem good_even_of_three_squares (legendre : ThreeSquaresSuffices) (n : ℕ)
    (hn : Even n) : Good n := by
  obtain ⟨m, hm⟩ := hn
  rw [show n = 2*m by omega]
  by_cases h : ∃ j u : ℕ, m = 4^j * (8*u+7)
  · obtain ⟨j, u, rfl⟩ := h
    exact good_exception legendre j u
  · exact good_double (legendre m (fun j u hm => h ⟨j, u, hm⟩))

theorem good_even (n : ℕ) (hn : Even n) : Good n :=
  good_even_of_three_squares OMA1107R2H1Legendre.legendre_three_squares n hn

end A271775

namespace A271775

/-- OMA witness with a prescribed difference. -/
def GoodWithGap (n d : ℕ) : Prop :=
  ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ y ≤ x ∧ z ≤ y ∧ z ≤ w ∧ x - y = d

theorem GoodWithGap.good {n d : ℕ} (h : GoodWithGap n d) (hd : IsSquare d) : Good n := by
  obtain ⟨x, y, z, w, hn, hyx, hzy, hzw, hgap⟩ := h
  exact ⟨x, y, z, w, hn, hyx, hzy, hzw, hgap ▸ hd⟩


end A271775

namespace A271775

/-- Absolute difference in natural numbers. -/
def dist (a b : ℕ) : ℕ := a - b + (b - a)

theorem goodWithGap_of_margin {n a b c g : ℕ}
    (hs : a^2+b^2+c^2+g^2 = 2*n)
    (ha : a % 2 = g % 2) (hbc : b % 2 = c % 2)
    (hm : g + dist b c ≤ a) : GoodWithGap n g := by
  wlog hcb : c ≤ b generalizing b c
  · exact this (by linarith only [hs]) hbc.symm (by simpa [dist, add_comm] using hm) (by omega)
  let x := (a+g)/2
  let y := (a-g)/2
  let z := (b-c)/2
  let w := (b+c)/2
  have hm' : g + (b-c) ≤ a := by unfold dist at hm; omega
  have hxy : x = y+g := by dsimp [x, y]; omega
  have hsa : a = x+y := by dsimp [x, y]; omega
  have hsb : b = w+z := by dsimp [w, z]; omega
  have hsc : w = c+z := by dsimp [w, z]; omega
  have hzy : z ≤ y := by dsimp [z, y]; omega
  have hzw : z ≤ w := by dsimp [z, w]; omega
  refine ⟨x, y, z, w, ?_, by omega, hzy, hzw, by omega⟩
  rw [hsa, hsb, hsc, hxy] at hs
  rw [hxy, hsc]
  linarith only [hs]

theorem fourth_mod_eight (a : ℕ) : a^4 % 8 = a % 2 := by
  have h : a % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : a % 2 = a % 8 % 2 := by omega
  rw [Nat.pow_mod a 4 8, he]
  generalize a % 8 = r at *
  interval_cases r <;> decide

theorem sq_mod_four (a : ℕ) : a^2 % 4 = a % 2 := by
  have h : a % 4 < 4 := Nat.mod_lt _ (by decide)
  have he : a % 2 = a % 4 % 2 := by omega
  rw [Nat.pow_mod a 2 4, he]
  generalize a % 4 = r at *
  interval_cases r <;> decide

theorem admissible {L : ℕ} (h4 : L % 4 ≠ 0) (h8 : L % 8 ≠ 7) :
    ∀ j u : ℕ, L ≠ 4^j*(8*u+7) := by
  intro j u heq
  cases j with
  | zero =>
    simp at heq
    omega
  | succ j =>
    rw [pow_succ, mul_assoc, mul_comm 4, ← mul_assoc, mul_comm _ 4] at heq
    omega

theorem parity_order {L d : ℕ} (hL : (L%4+d%2)%4 = 2)
    (h : ∃ a b c : ℕ, a^2+b^2+c^2 = L) :
    ∃ a b c : ℕ, a^2+b^2+c^2 = L ∧ a%2 = d%2 ∧ b%2 = c%2 ∧ c ≤ b := by
  obtain ⟨a, b, c, hs⟩ := h
  have hm : (a^2%4+b^2%4+c^2%4+d%2)%4 = 2 := by omega
  simp only [sq_mod_four] at hm
  have hp : (a%2 = d%2 ∧ b%2 = c%2) ∨ (b%2 = d%2 ∧ a%2 = c%2) ∨
      (c%2 = d%2 ∧ a%2 = b%2) := by omega
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_total c b with hcb | hbc
    · exact ⟨a, b, c, hs, h1, h2, hcb⟩
    · exact ⟨a, c, b, by linarith only [hs], h1, h2.symm, hbc⟩
  · rcases le_total c a with hca | hac
    · exact ⟨b, a, c, by linarith only [hs], h1, h2, hca⟩
    · exact ⟨b, c, a, by linarith only [hs], h1, h2.symm, hac⟩
  · rcases le_total b a with hba | hab
    · exact ⟨c, a, b, by linarith only [hs], h1, h2, hba⟩
    · exact ⟨c, b, a, by linarith only [hs], h1, h2.symm, hab⟩


end A271775

namespace A271775

def SplitAt (p M : ℕ) : Prop :=
  ∃ r : Fin p, 0 < r.val ∧ (r.val^2 + M) % p = 0

theorem splitAt_iff {p M : ℕ} :
    SplitAt p M ↔ ∃ r : ℕ, 0 < r ∧ r < p ∧ (r^2 + M) % p = 0 := by
  constructor
  · rintro ⟨r, hr, hz⟩
    exact ⟨r.val, hr, r.isLt, hz⟩
  · rintro ⟨r, hr, hp, hz⟩
    exact ⟨⟨r, hp⟩, hr, hz⟩

def ModularTest (M : ℕ) : Prop :=
  SplitAt 3 M ∧ SplitAt 7 M ∧ SplitAt 11 M

instance (p M : ℕ) : Decidable (SplitAt p M) :=
  inferInstanceAs (Decidable (∃ r : Fin p, 0 < r.val ∧ (r.val^2 + M) % p = 0))

instance (M : ℕ) : Decidable (ModularTest M) :=
  inferInstanceAs (Decidable (SplitAt 3 M ∧ SplitAt 7 M ∧ SplitAt 11 M))

def PreservesParity (a b c A B C : ℕ) : Prop :=
  A % 2 = a % 2 ∧ B % 2 = b % 2 ∧ C % 2 = c % 2

def ModularGeometry : Prop :=
  ∀ a b c : ℕ, c ≤ b → ModularTest (a^2 + b^2 + c^2) →
    ∃ A B C : ℕ, A^2 + B^2 + C^2 = a^2 + b^2 + c^2 ∧
      PreservesParity a b c A B C ∧ max a b ≤ 5 * (A - dist B C)

def ScaledGeometry : Prop :=
  ∀ a b c : ℕ, c ≤ b →
    ∃ A B C : ℕ, A^2 + B^2 + C^2 = 81 * (a^2 + b^2 + c^2) ∧
      PreservesParity a b c A B C ∧ 9 * max a b ≤ 5 * (A - dist B C)

private theorem initialTriple {n d k L : ℕ} (hn : Odd n)
    (hk : k % 8 = 1) (hs : k * L + d^4 = 2*n) :
    ∃ a b c : ℕ, a^2 + b^2 + c^2 = L ∧ a%2 = d%2 ∧ b%2 = c%2 ∧ c ≤ b := by
  have hr : (2*n)%8 = (L%8 + d%2)%8 := by
    rw [← hs, Nat.add_mod, Nat.mul_mod, hk, fourth_mod_eight]
    simp
  obtain ⟨t, ht⟩ := hn
  have hodd : (2*n)%8 = 2 ∨ (2*n)%8 = 6 := by omega
  have hparity : (L%4+d%2)%4 = 2 := by omega
  have h4 : L%4 ≠ 0 := by omega
  have h8 : L%8 ≠ 7 := by omega
  exact parity_order hparity
    (OMA1107R2H1Legendre.legendre_three_squares L (admissible h4 h8))

private theorem norm_le_max {a b c : ℕ} (hc : c ≤ b) :
    a^2 + b^2 + c^2 ≤ 3 * (max a b)^2 := by
  have ha := Nat.pow_le_pow_left (le_max_left a b) 2
  have hb := Nat.pow_le_pow_left (le_max_right a b) 2
  have hcc := Nat.pow_le_pow_left (hc.trans (le_max_right a b)) 2
  omega

private theorem goodWithGap_of_geometry {n d k a b c A B C : ℕ}
    (hn : Odd n) (hsize : 38*d^4 ≤ n) (hc : c ≤ b)
    (hs : k^2 * (a^2+b^2+c^2) + d^4 = 2*n)
    (hs' : A^2+B^2+C^2 = k^2 * (a^2+b^2+c^2))
    (ha : a%2 = d%2) (hb : b%2 = c%2)
    (hp : PreservesParity a b c A B C) (hm : k * max a b ≤ 5 * (A-dist B C)) :
    GoodWithGap n (d^2) := by
  have hnorm := Nat.mul_le_mul_left (k^2) (norm_le_max (a := a) hc)
  have hscaled : k^2*(a^2+b^2+c^2) ≤ 3*(k*max a b)^2 :=
    hnorm.trans_eq (by ring)
  have hmass : 75*d^4 ≤ k^2*(a^2+b^2+c^2) := by omega
  have hmpos : 0 < k*max a b := by
    by_contra! h
    have hz : k*max a b = 0 := by omega
    rw [hz] at hscaled
    have : 0 < n := hn.pos
    change k^2*(a^2+b^2+c^2) ≤ 0 at hscaled
    omega
  have hdist : dist B C ≤ A := by omega
  have hsquare : k^2*(a^2+b^2+c^2) ≤ 75*(A-dist B C)^2 := by
    calc
      _ ≤ 3*(k*max a b)^2 := hscaled
      _ ≤ 3*(5*(A-dist B C))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
      _ = _ := by ring
  have hgap : d^2 ≤ A-dist B C := by
    by_contra! he
    have ht := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
    rw [← pow_mul] at ht
    change (A-dist B C)^2 < d^4 at ht
    omega
  obtain ⟨hpA, hpB, hpC⟩ := hp
  have hd := sq_mod_four d
  apply goodWithGap_of_margin (a := A) (b := B) (c := C)
  · rw [← pow_mul, hs']
    exact hs
  · omega
  · omega
  · omega

theorem goodWithGap_of_modular_residual (geom : ModularGeometry) {n d : ℕ}
    (hn : Odd n) (hsize : 38*d^4 ≤ n) (hM : ModularTest (2*n-d^4)) :
    GoodWithGap n (d^2) := by
  let M := 2*n-d^4
  have hs : M + d^4 = 2*n := by dsimp [M]; omega
  obtain ⟨a,b,c,hL,ha,hb,hc⟩ := initialTriple hn (k := 1) (by decide)
    (by simpa only [one_mul] using hs)
  obtain ⟨A,B,C,hs',hp,hm⟩ := geom a b c hc (by simpa only [hL] using hM)
  exact goodWithGap_of_geometry (k := 1) hn hsize hc
    (by simpa only [one_pow, one_mul, hL] using hs)
    (by simpa only [one_pow, one_mul] using hs') ha hb hp (by simpa only [one_mul] using hm)

theorem goodWithGap_of_residual_dvd_81 (geom : ScaledGeometry) {n d : ℕ}
    (hn : Odd n) (hsize : 38*d^4 ≤ n) (hM : 81 ∣ 2*n-d^4) :
    GoodWithGap n (d^2) := by
  obtain ⟨L,hL⟩ := hM
  have hs : 81*L + d^4 = 2*n := by omega
  obtain ⟨a,b,c,hL',ha,hb,hc⟩ := initialTriple hn (by decide : 81 % 8 = 1) hs
  obtain ⟨A,B,C,hs',hp,hm⟩ := geom a b c hc
  exact goodWithGap_of_geometry (k := 9) hn hsize hc
    (by simpa only [hL', show (9 : ℕ)^2 = 81 by decide] using hs) hs' ha hb hp hm

theorem good_odd_of_residual (modular : ModularGeometry) (scaled : ScaledGeometry)
    {n d : ℕ} (hn : Odd n) (hsize : 38*d^4 ≤ n)
    (hM : ModularTest (2*n-d^4) ∨ 81 ∣ 2*n-d^4) : Good n := by
  have hg : GoodWithGap n (d^2) := hM.elim
    (goodWithGap_of_modular_residual modular hn hsize)
    (goodWithGap_of_residual_dvd_81 scaled hn hsize)
  exact hg.good ⟨d, by ring⟩


end A271775

namespace A271775

def residue231 (r d : ℕ) : ℕ :=
  (2*r + 231 - d^4 % 231) % 231

/-- Candidate gaps by residue. The following tables verify the required modular conditions. -/
private def residueGaps231 : List Nat := [
  1, 18, 0, 8, 12, 0, 2, 3, 0, 1, 15, 0, 4, 9, 0, 10, 15, 0, 19, 18, 0, 1, 3, 0, 13, 30, 0, 7, 3, 0,
  29, 0, 0, 4, 0, 0, 11, 6, 0, 2, 3, 0, 1, 18, 0, 7, 9, 0, 5, 3, 0, 1, 6, 0, 4, 9, 0, 17, 6, 0,
  19, 3, 0, 4, 24, 0, 1, 9, 0, 5, 6, 0, 8, 21, 0, 10, 12, 0, 4, 6, 0, 5, 0, 0, 1, 18, 0, 1, 9, 0,
  2, 3, 0, 8, 36, 0, 4, 0, 0, 4, 15, 0, 5, 0, 0, 2, 3, 0, 1, 12, 0, 2, 6, 0, 1, 0, 0, 10, 51, 0,
  4, 6, 0, 2, 0, 0, 4, 3, 0, 7, 9, 0, 2, 9, 0, 8, 0, 0, 14, 12, 0, 10, 15, 0, 2, 24, 0, 1, 3, 0,
  1, 51, 0, 7, 3, 0, 13, 0, 0, 4, 9, 0, 4, 57, 0, 2, 0, 0, 5, 39, 0, 8, 12, 0, 2, 12, 0, 13, 6, 0,
  10, 0, 0, 10, 6, 0, 23, 3, 0, 2, 3, 0, 7, 9, 0, 5, 9, 0, 1, 0, 0, 11, 0, 0, 25, 36, 0, 2, 18, 0,
  2, 24, 0, 1, 30, 0, 14, 6, 0, 1, 6, 0, 17, 0, 0, 4, 36, 0, 5, 0, 0]

def gap231 (r : ℕ) : ℕ := (residueGaps231).getD r 0

private def residueGaps81 : List Nat := [
  0, 0, 22, 0, 0, 17, 0, 0, 2, 0, 0, 14, 0, 0, 28, 0, 0, 38, 0, 0, 31, 0, 0, 8, 0, 0, 7, 0, 0, 5,
  0, 0, 37, 0, 0, 29, 0, 0, 40, 0, 0, 1, 0, 0, 16, 0, 0, 4, 0, 0, 35, 0, 0, 20, 0, 0, 32, 0, 0, 10,
  0, 0, 25, 0, 0, 13, 0, 0, 26, 0, 0, 11, 0, 0, 23, 0, 0, 19, 0, 0, 34]

def gap81 (r : ℕ) : ℕ := (residueGaps81).getD r 0

def chosenGap (n : ℕ) : ℕ :=
  if n % 3 = 2 then gap81 (n % 81) else gap231 (n % 231)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem table231 :
    ∀ r : Fin 231, r.val % 3 ≠ 2 →
      gap231 r.val ≤ 57 ∧ ModularTest (residue231 r.val (gap231 r.val)) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem table81 :
    ∀ r : Fin 81, r.val % 3 = 2 →
      gap81 r.val ≤ 40 ∧ (gap81 r.val)^4 % 81 = (2*r.val) % 81 := by
  decide +kernel

private theorem twice_mod (n m : ℕ) : (2*n) % m = (2*(n % m)) % m := by
  conv_lhs => rw [Nat.mul_mod]
  conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]

private theorem residue231_eq {n d : ℕ} (h : d^4 ≤ 2*n) :
    (2*n-d^4) % 231 = residue231 (n%231) d := by
  let r := n % 231
  let v := d^4 % 231
  have hv : v < 231 := Nat.mod_lt _ (by decide)
  have hl : v ≤ 2*r + 231 := by omega
  have h1 := congrArg (· % 231) (Nat.sub_add_cancel h)
  have h2 := congrArg (· % 231) (Nat.sub_add_cancel hl)
  rw [Nat.add_mod (2*n-d^4), twice_mod] at h1
  rw [Nat.add_mod (2*r+231-v), Nat.mod_mod] at h2
  change ((2*n-d^4)%231 + v)%231 = (2*r)%231 at h1
  have h2' : ((2*r+231-v)%231 + v)%231 = (2*r)%231 := by omega
  unfold residue231
  change (2*n-d^4)%231 = (2*r+231-v)%231
  omega

private theorem splitAt_of_residue {M R p : ℕ} (hp : p ∣ 231) (he : M%231 = R)
    (h : SplitAt p R) : SplitAt p M := by
  obtain ⟨r, hr, hz⟩ := h
  have he' : M%p = R%p := by
    rw [← Nat.mod_mod_of_dvd M hp, he]
  refine ⟨r, hr, ?_⟩
  rw [Nat.add_mod _ M, he', ← Nat.add_mod]
  exact hz

theorem chosenGap_le (n : ℕ) : chosenGap n ≤ 57 := by
  by_cases h : n%3 = 2
  · have h' : (n%81)%3 = 2 := by omega
    simp only [chosenGap, if_pos h]
    exact (table81 ⟨n%81, Nat.mod_lt _ (by decide)⟩ h').1.trans (by decide : 40 ≤ 57)
  · have h' : (n%231)%3 ≠ 2 := by omega
    exact (by simpa only [chosenGap, if_neg h] using
      (table231 ⟨n%231, Nat.mod_lt _ (by decide)⟩ h').1)

theorem chosenGap_test {n : ℕ} (hn : 38*(chosenGap n)^4 ≤ n) :
    ModularTest (2*n-(chosenGap n)^4) ∨ 81 ∣ 2*n-(chosenGap n)^4 := by
  have hb : (chosenGap n)^4 ≤ 2*n := by omega
  by_cases h : n%3 = 2
  · let r := n%81
    have hr : r%3 = 2 := by dsimp [r]; omega
    have he := (table81 ⟨r, Nat.mod_lt _ (by decide)⟩ hr).2
    have he' : (chosenGap n)^4 % 81 = (2*n)%81 := by
      rw [chosenGap, if_pos h, twice_mod]
      exact he
    have hsum := congrArg (· % 81) (Nat.sub_add_cancel hb)
    rw [Nat.add_mod (2*n-(chosenGap n)^4), he'] at hsum
    exact Or.inr (Nat.dvd_of_mod_eq_zero (by omega))
  · have h' : (n%231)%3 ≠ 2 := by omega
    obtain ⟨h3,h7,h11⟩ := (table231 ⟨n%231, Nat.mod_lt _ (by decide)⟩ h').2
    have he := residue231_eq hb
    rw [chosenGap, if_neg h] at he ⊢
    exact Or.inl ⟨splitAt_of_residue (by decide) he h3, splitAt_of_residue (by decide) he h7,
      splitAt_of_residue (by decide) he h11⟩

/-- The precise finite complement of the two gap constructions. -/
def SmallOddCertificate : Prop :=
  ∀ n : ℕ, Odd n → n < 38 * (chosenGap n)^4 → Good n

theorem cutoff (n : ℕ) : 38*(chosenGap n)^4 ≤ 401128038 := by
  calc
    _ ≤ 38 * 57^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (chosenGap_le n) _)
    _ = _ := by decide

theorem good_of_certificates (modular : ModularGeometry) (scaled : ScaledGeometry)
    (small : SmallOddCertificate) (n : ℕ) : Good n := by
  rcases Nat.even_or_odd n with he | ho
  · exact good_even n he
  · by_cases h : 38 * (chosenGap n)^4 ≤ n
    · exact good_odd_of_residual modular scaled ho h (chosenGap_test h)
    · exact small n ho (Nat.lt_of_not_ge h)


end A271775

namespace A271775.Geometry

abbrev Vec := ℤ × ℤ × ℤ
abbrev Mat := Vec × Vec × Vec
abbrev Tri := Vec × Vec × Vec
def dot (u v : Vec) : ℤ := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def norm (v : Vec) : ℤ := dot v v
def act (m : Mat) (v : Vec) : Vec := (dot m.1 v, dot m.2.1 v, dot m.2.2 v)
def margin (v : Vec) : ℤ := |v.1| - abs (|v.2.1| - |v.2.2|)
def height (v : Vec) : ℤ := max v.1 v.2.1
def col1 (m : Mat) : Vec := (m.1.1,m.2.1.1,m.2.2.1)
def col2 (m : Mat) : Vec := (m.1.2.1,m.2.1.2.1,m.2.2.2.1)
def col3 (m : Mat) : Vec := (m.1.2.2,m.2.1.2.2,m.2.2.2.2)
def regular (q : ℤ) (m : Mat) : Prop :=
  norm (col1 m)=q^2 ∧ norm (col2 m)=q^2 ∧ norm (col3 m)=q^2 ∧
  dot (col1 m) (col2 m)=0 ∧ dot (col1 m) (col3 m)=0 ∧ dot (col2 m) (col3 m)=0 ∧
  m.1.1%2=1 ∧ m.1.2.1%2=0 ∧ m.1.2.2%2=0 ∧
  m.2.1.1%2=0 ∧ m.2.1.2.1%2=1 ∧ m.2.1.2.2%2=0 ∧
  m.2.2.1%2=0 ∧ m.2.2.2.1%2=0 ∧ m.2.2.2.2%2=1
instance (q) (m) : Decidable (regular q m) := by unfold regular; infer_instance
def legal (p : ℤ) (m : Mat) (v : Vec) : Prop :=
  (act m v).1 % p=0 ∧ (act m v).2.1 % p=0 ∧ (act m v).2.2 % p=0
instance (p m v) : Decidable (legal p m v) := by unfold legal; infer_instance
theorem regular_norm {q m} (h : regular q m) (v : Vec) : norm (act m v) = q^2 * norm v := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,_⟩
  calc
    norm (act m v) = norm (col1 m)*v.1^2 + norm (col2 m)*v.2.1^2 + norm (col3 m)*v.2.2^2
        + 2*dot (col1 m) (col2 m)*v.1*v.2.1 + 2*dot (col1 m) (col3 m)*v.1*v.2.2
        + 2*dot (col2 m) (col3 m)*v.2.1*v.2.2 := by simp [col1,col2,col3,act,norm,dot]; ring
    _ = _ := by rw [h1,h2,h3,h4,h5,h6]; unfold norm dot; ring

private theorem dot_mod (r v : Vec) (p : ℤ) :
    dot r v % p = (r.1%p*(v.1%p)+r.2.1%p*(v.2.1%p)+r.2.2%p*(v.2.2%p))%p := by
  have this (x : ℤ) : x ≡ x%p [ZMOD p] := (Int.mod_modEq _ _).symm
  exact (((this _).mul (this _)).add ((this _).mul (this _))).add ((this _).mul (this _))

theorem regular_parity {q m} (h : regular q m) (v : Vec) :
    (act m v).1%2=v.1%2 ∧ (act m v).2.1%2=v.2.1%2 ∧ (act m v).2.2%2=v.2.2%2 := by
  rcases h with ⟨_,_,_,_,_,_,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  simp [act,dot_mod _ _ 2,h1,h2,h3,h4,h5,h6,h7,h8,h9]

def red (p : ℤ) (v : Vec) : Vec := (v.1%p,v.2.1%p,v.2.2%p)
theorem legal_red {p m v} : legal p m (red p v) ↔ legal p m v := by
  have eqr (r : Vec) : dot r (red p v)%p = dot r v%p := by
    rw [dot_mod r (red p v), dot_mod r v]
    simp only [red, Int.emod_emod]
  simp only [legal,act,eqr]

theorem norm_red (p : ℤ) (v : Vec) : norm (red p v)%p = norm v%p := by
  rw [norm, dot_mod, show norm v = dot v v from rfl, dot_mod v v]
  simp only [red, Int.emod_emod]

def mix (x y z : ℤ) (t : Tri) : Vec :=
  (x*t.1.1+y*t.2.1.1+z*t.2.2.1,x*t.1.2.1+y*t.2.1.2.1+z*t.2.2.2.1,
   x*t.1.2.2+y*t.2.1.2.2+z*t.2.2.2.2)
def scale (k : ℤ) (v : Vec) : Vec := (k*v.1,k*v.2.1,k*v.2.2)
def Cone (t : Tri) (v : Vec) : Prop := ∃ x y z k : ℤ,
  0≤x ∧ 0≤y ∧ 0≤z ∧ 0<k ∧ scale k v = mix x y z t

theorem cone_nonneg {t v} (h : Cone t v) (r : Vec)
    (h1 : 0≤dot r t.1) (h2 : 0≤dot r t.2.1) (h3 : 0≤dot r t.2.2) : 0≤dot r v := by
  obtain ⟨x,y,z,k,hx,hy,hz,hk,eqn⟩ := h
  have hh : k*dot r v = x*dot r t.1+y*dot r t.2.1+z*dot r t.2.2 := by
    calc
      k*dot r v = dot r (scale k v) := by dsimp [dot,scale]; ring
      _ = dot r (mix x y z t) := by rw [eqn]
      _ = _ := by dsimp [dot,mix]; ring
  by_contra! hneg
  have := mul_neg_of_pos_of_neg hk hneg
  linarith only [this,hh,mul_nonneg hx h1,mul_nonneg hy h2,mul_nonneg hz h3]

def Three (r : Vec) (t : Tri) : Prop := 0 ≤ dot r t.1 ∧ 0 ≤ dot r t.2.1 ∧ 0 ≤ dot r t.2.2
instance (r t) : Decidable (Three r t) := by unfold Three; infer_instance
def lin (q : ℤ) (m : Mat) (s u e : ℤ) (first : Bool) : Vec :=
  (5*(s*m.1.1+e*(m.2.1.1+u*m.2.2.1))-(if first then q else 0),
   5*(s*m.1.2.1+e*(m.2.1.2.1+u*m.2.2.2.1))-(if first then 0 else q),
   5*(s*m.1.2.2+e*(m.2.1.2.2+u*m.2.2.2.2)))
def Signed (q : ℤ) (m : Mat) (t : Tri) (s u : ℤ) : Prop :=
  Three (lin q m s u 1 true) t ∧ Three (lin q m s u (-1) true) t ∧
  Three (lin q m s u 1 false) t ∧ Three (lin q m s u (-1) false) t
instance (q m t s u) : Decidable (Signed q m t s u) := by unfold Signed; infer_instance
def covers (q : ℤ) (m : Mat) (t : Tri) : Prop :=
  Signed q m t 1 1 ∨ Signed q m t 1 (-1) ∨ Signed q m t (-1) 1 ∨ Signed q m t (-1) (-1)
instance (q m t) : Decidable (covers q m t) := by unfold covers; infer_instance

private theorem sign_lower {x y z big : ℤ}
    (s u : ℤ) (hs : s=1 ∨ s= -1) (hu : u=1 ∨ u= -1)
    (hp : big ≤ 5*(s*x+(y+u*z))) (hm : big ≤ 5*(s*x-(y+u*z))) :
    big ≤ 5*(|x|-abs (|y|-|z|)) := by
  rcases le_total 0 (|y|-|z|) with hdiff|hdiff <;>
    first | rw [abs_of_nonneg hdiff] | rw [abs_of_nonpos hdiff]
  all_goals rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;>
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    rcases le_total 0 z with hz|hz <;> simp_all [abs_of_nonneg,abs_of_nonpos] <;> omega

theorem covers_sound {q m t v} (ht : Cone t v) (h : covers q m t) :
    q*height v ≤ 5*margin (act m v) := by
  have get {r : Vec} (good : Three r t) := cone_nonneg ht r good.1 good.2.1 good.2.2
  obtain ⟨s,u,hs,hu,cert⟩ : ∃ s u : ℤ, (s=1 ∨ s= -1) ∧ (u=1 ∨ u= -1) ∧ Signed q m t s u := by
    rcases h with h|h|h|h
    · exact ⟨1,1,by decide,by decide,h⟩
    · exact ⟨1,-1,by decide,by decide,h⟩
    · exact ⟨-1,1,by decide,by decide,h⟩
    · exact ⟨-1,-1,by decide,by decide,h⟩
  obtain ⟨h1,h2,h3,h4⟩ := cert
  have h1' := get h1
  have h2' := get h2
  have h3' := get h3
  have h4' := get h4
  apply sign_lower (x := (act m v).1) (y := (act m v).2.1) (z := (act m v).2.2) s u hs hu
  all_goals
    dsimp [dot,lin] at h1' h2' h3' h4'
    dsimp [height,act,dot]
    rcases le_total v.1 v.2.1 with h|h
    · rw [max_eq_right h]; linarith only [h3',h4']
    · rw [max_eq_left h]; linarith only [h1',h2']

end A271775.Geometry

namespace A271775.Geometry

def bits {α : Type} : List α → (α → Bool) → Nat
  | [], _ => 0
  | x :: xs, f => Nat.bit (f x) (bits xs f)

theorem bits_sound {α : Type} {xs : List α} {f : α → Bool} {i : Nat}
    (h : (bits xs f).testBit i = true) : ∃ x, xs[i]? = some x ∧ f x := by
  induction xs generalizing i with
  | nil => simp only [bits, Nat.zero_testBit, Bool.false_eq_true] at h
  | cons x xs ih =>
    cases i with
    | zero =>
      exact ⟨x, rfl, by simpa only [bits, Nat.testBit_bit_zero] using h⟩
    | succ i =>
      have hh := Nat.testBit_shiftRight (Nat.bit (f x) (bits xs f)) (i := 1) (j := i)
      rw [Nat.bit_shiftRight_one, Nat.add_comm] at hh
      have ht : (bits xs f).testBit i = true := hh.trans h
      obtain ⟨y, hy, hfy⟩ := ih ht
      exact ⟨y, hy, hfy⟩

def localBits (ms : List Mat) (p : ℤ) (v : Vec) : Nat := bits ms (fun m => decide (legal p m v))
def splitAt (p : ℕ) (n : ℤ) : Bool :=
  (List.range p).any fun x => x != 0 && (n+(x:ℤ)^2) % (p:ℤ) == 0
def dirOK (ms : List Mat) (q : ℤ) (tri : Tri) (mask : ℕ) : Bool :=
  match ms with
  | [] => mask == 0
  | m :: rest =>
    (!mask.testBit 0 || decide (covers q m tri)) && dirOK rest q tri (mask >>> 1)

theorem dirOK_sound {ms q tri mask i} (h : dirOK ms q tri mask = true)
    (hi : mask.testBit i = true) : ∃ m, ms[i]? = some m ∧ covers q m tri := by
  induction ms generalizing mask i with
  | nil =>
    change (mask == 0) = true at h
    have hz : mask = 0 := beq_iff_eq.mp h
    rw [hz, Nat.zero_testBit] at hi
    contradiction
  | cons m ms ih =>
    change ((!mask.testBit 0 || decide (covers q m tri)) &&
      dirOK ms q tri (mask >>> 1)) = true at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      have hm := h.1
      rw [hi, Bool.not_true, Bool.false_or] at hm
      exact ⟨m, rfl, of_decide_eq_true hm⟩
    | succ i =>
      have hm := Nat.testBit_shiftRight mask (i := 1) (j := i)
      rw [Nat.add_comm 1 i] at hm
      obtain ⟨m', he, hc⟩ := ih h.2 (hm.trans hi)
      exact ⟨m', he, hc⟩

private def commonMask : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl (· &&& ·) x

private theorem foldAnd_sound (xs : List Nat) (seed i : Nat)
    (h : (xs.foldl (· &&& ·) seed).testBit i = true) :
    seed.testBit i = true ∧ ∀ x ∈ xs, x.testBit i = true := by
  induction xs generalizing seed with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    obtain ⟨hseed, hxs⟩ := ih (seed &&& x) h
    rw [Nat.testBit_and, Bool.and_eq_true] at hseed
    refine ⟨hseed.1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hseed.2
    · exact hxs y hy

private theorem commonMask_sound {xs : List Nat} {i x : Nat}
    (hi : (commonMask xs).testBit i = true) (hx : x ∈ xs) :
    x.testBit i = true := by
  cases xs with
  | nil => simp at hx
  | cons y ys =>
    obtain ⟨hy, hys⟩ := foldAnd_sound ys y i hi
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hys x hx

def cross (ma mb mc : List Nat) (common ang : Nat) : Bool :=
  ma.all fun x => mb.all fun y =>
    let base := x &&& y &&& ang
    (base &&& common != 0) || mc.all (fun z => base &&& z != 0)

theorem cross_sound {ma mb mc common ang x y z} (h : cross ma mb mc common ang = true)
    (hc : common = commonMask mc)
    (hx : x ∈ ma) (hy : y ∈ mb) (hz : z ∈ mc) :
    ∃ i, (x.testBit i ∧ y.testBit i ∧ z.testBit i ∧ ang.testBit i) := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy
  rw [Bool.or_eq_true] at hh
  have pick (w : Nat) (hw : x &&& y &&& ang &&& w ≠ 0) :
      ∃ i, x.testBit i ∧ y.testBit i ∧ ang.testBit i ∧ w.testBit i := by
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hw
    exact ⟨i, by simpa only [Nat.testBit_and, Bool.and_eq_true, and_assoc] using hi⟩
  rcases hh with hh | hh
  · obtain ⟨i, hx', hy', ha', hcommon⟩ := pick common (by simpa using hh)
    exact ⟨i, hx', hy', commonMask_sound (hc ▸ hcommon) hz, ha'⟩
  · obtain ⟨i, hx', hy', ha', hz'⟩ := pick z (by simpa using List.all_eq_true.mp hh z hz)
    exact ⟨i, hx', hy', hz', ha'⟩

theorem split_red (p : ℕ) (v : Vec) :
    splitAt p (norm (red p v)) = splitAt p (norm v) := by
  unfold splitAt
  congr 1
  funext x
  have h : (norm (red p v)+(x:ℤ)^2) % p = (norm v+(x:ℤ)^2) % p :=
    (show norm (red p v) ≡ norm v [ZMOD (p:ℤ)] from norm_red _ _).add_right _
  simp only [h]

end A271775.Geometry

namespace A271775.Geometry

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def matrices : List Mat := [
  ((7,-224,-56),(224,-7,56),(56,56,-217)),
  ((7,-224,56),(224,-7,-56),(56,56,217)),
  ((7,-56,-224),(56,-217,56),(224,56,-7)),
  ((7,224,-56),(224,7,56),(56,-56,-217)),
  ((9,-228,-36),(204,-9,108),(108,36,-201)),
  ((9,-204,-108),(228,-9,36),(36,108,-201)),
  ((9,-204,108),(228,-9,-36),(36,108,201)),
  ((9,-36,-228),(108,-201,36),(204,108,-9)),
  ((9,108,204),(36,201,-108),(228,-36,9)),
  ((9,204,108),(228,9,-36),(36,-108,201)),
  ((9,228,36),(204,9,-108),(108,-36,201)),
  ((13,86,214),(46,-211,82),(226,38,-29)),
  ((13,214,-86),(226,-29,-38),(46,82,211)),
  ((13,214,86),(226,-29,38),(46,82,-211)),
  ((13,226,-46),(214,-29,-82),(86,38,211)),
  ((15,-144,-180),(144,-135,120),(180,120,-81)),
  ((15,180,-144),(180,81,120),(144,-120,-135)),
  ((15,180,144),(180,81,-120),(144,-120,135)),
  ((19,-230,-10),(130,19,-190),(190,10,131)),
  ((19,-230,10),(130,19,190),(190,10,-131)),
  ((19,-190,-130),(10,131,-190),(230,10,19)),
  ((19,-190,130),(10,131,190),(230,10,-19)),
  ((19,-178,-146),(218,61,-46),(74,-134,173)),
  ((19,-10,-230),(190,131,10),(130,-190,19)),
  ((19,178,146),(218,-61,46),(74,134,-173)),
  ((19,190,-130),(10,-131,-190),(230,-10,19)),
  ((19,190,130),(10,-131,190),(230,-10,-19)),
  ((29,-226,-38),(214,13,86),(82,46,-211)),
  ((29,-214,-82),(226,13,46),(38,86,-211)),
  ((29,-214,82),(226,13,-46),(38,86,211)),
  ((29,122,194),(158,131,-106),(166,-146,67)),
  ((29,166,158),(194,67,-106),(122,-146,131)),
  ((39,216,-72),(72,-81,-204),(216,-12,81)),
  ((39,216,72),(72,-81,204),(216,-12,-81)),
  ((49,-224,-28),(112,49,-196),(196,28,119)),
  ((49,-224,28),(112,49,196),(196,28,-119)),
  ((49,-28,-224),(196,119,28),(112,-196,49)),
  ((49,28,224),(196,-119,-28),(112,196,-49)),
  ((49,112,196),(224,-49,-28),(28,196,-119)),
  ((49,196,112),(28,-119,196),(224,-28,-49)),
  ((49,224,-28),(112,-49,-196),(196,-28,119)),
  ((49,224,28),(112,-49,196),(196,-28,-119)),
  ((55,-220,-44),(44,55,-220),(220,44,55)),
  ((55,-44,-220),(220,55,44),(44,-220,55)),
  ((55,220,-44),(44,-55,-220),(220,-44,55)),
  ((55,220,44),(44,-55,220),(220,-44,-55)),
  ((61,-202,94),(62,109,194),(214,26,-83)),
  ((61,-178,-134),(218,19,74),(46,146,-173)),
  ((61,46,218),(134,173,-74),(178,-146,-19)),
  ((61,214,62),(94,-83,194),(202,-26,-109)),
  ((67,-146,-166),(106,-131,158),(194,122,-29)),
  ((67,146,166),(106,131,-158),(194,-122,29)),
  ((67,166,-146),(194,29,122),(106,-158,-131)),
  ((67,166,146),(194,29,-122),(106,-158,131)),
  ((67,194,106),(166,29,-158),(146,-122,131)),
  ((77,-154,-154),(154,-77,154),(154,154,-77)),
  ((77,154,-154),(154,77,154),(154,-154,-77)),
  ((77,154,154),(154,77,-154),(154,-154,77)),
  ((81,-216,-12),(72,39,-216),(204,72,81)),
  ((81,-204,-72),(12,81,-216),(216,72,39)),
  ((81,72,204),(216,-39,-72),(12,216,-81)),
  ((81,180,120),(180,15,-144),(120,-144,135)),
  ((81,204,72),(12,-81,216),(216,-72,-39)),
  ((81,216,-12),(72,-39,-216),(204,-72,81)),
  ((81,216,12),(72,-39,216),(204,-72,-81)),
  ((83,194,94),(26,-109,202),(214,-62,-61)),
  ((83,214,-26),(94,-61,-202),(194,-62,109)),
  ((83,214,26),(94,-61,202),(194,-62,-109)),
  ((99,-198,-66),(66,99,-198),(198,66,99)),
  ((99,-198,66),(66,99,198),(198,66,-99)),
  ((99,66,198),(198,-99,-66),(66,198,-99)),
  ((99,198,-66),(66,-99,-198),(198,-66,99)),
  ((99,198,66),(66,-99,198),(198,-66,-99)),
  ((109,146,142),(166,-157,34),(118,86,-179)),
  ((109,166,118),(146,-157,86),(142,34,-179)),
  ((109,202,-26),(62,-61,-214),(194,-94,83)),
  ((109,202,26),(62,-61,214),(194,-94,-83)),
  ((115,-194,-50),(170,125,-94),(106,10,205)),
  ((119,-196,28),(28,49,224),(196,112,-49)),
  ((119,140,-140),(140,-175,-56),(140,56,175)),
  ((119,140,140),(140,-175,56),(140,56,-175)),
  ((119,196,-28),(28,-49,-224),(196,-112,49)),
  ((119,196,28),(28,-49,224),(196,-112,-49)),
  ((121,-176,-88),(176,143,-44),(88,-44,209)),
  ((121,-88,-176),(88,209,-44),(176,-44,143)),
  ((121,88,176),(88,-209,44),(176,44,-143)),
  ((121,176,-88),(176,-143,-44),(88,44,209)),
  ((121,176,88),(176,-143,44),(88,44,-209)),
  ((125,170,94),(194,-115,-50),(10,106,-205)),
  ((131,158,106),(122,29,-194),(146,-166,67)),
  ((135,120,144),(120,81,-180),(144,-180,15)),
  ((143,-44,176),(44,-209,-88),(176,88,-121)),
  ((143,176,-44),(176,-121,88),(44,-88,-209)),
  ((143,176,44),(176,-121,-88),(44,-88,209)),
  ((147,-126,-126),(126,189,-42),(126,-42,189)),
  ((147,126,-126),(126,-189,-42),(126,42,189)),
  ((147,126,126),(126,-189,42),(126,42,-189)),
  ((153,144,-96),(144,-177,-36),(96,36,207)),
  ((153,144,96),(144,-177,36),(96,36,-207)),
  ((173,134,-74),(46,61,218),(146,-178,19)),
  ((173,134,74),(46,61,-218),(146,-178,-19)),
  ((173,146,-46),(74,-19,218),(134,-178,-61)),
  ((173,146,46),(74,-19,-218),(134,-178,61)),
  ((175,140,-56),(140,-119,140),(56,-140,-175)),
  ((175,140,56),(140,-119,-140),(56,-140,175)),
  ((179,-58,134),(2,-211,-94),(146,74,-163)),
  ((179,86,118),(34,157,-166),(142,-146,-109)),
  ((189,42,126),(42,189,-126),(126,-126,-147)),
  ((189,126,-42),(126,-147,126),(42,-126,-189)),
  ((189,126,42),(126,-147,-126),(42,-126,189)),
  ((201,36,-108),(108,9,204),(36,-228,-9)),
  ((201,36,108),(108,9,-204),(36,-228,9)),
  ((209,44,-88),(44,143,176),(88,-176,121)),
  ((209,44,88),(44,143,-176),(88,-176,-121)),
  ((209,88,-44),(88,-121,176),(44,-176,-143)),
  ((209,88,44),(88,-121,-176),(44,-176,143)),
  ((211,46,-82),(86,-13,214),(38,-226,-29)),
  ((211,46,82),(86,-13,-214),(38,-226,29)),
  ((211,94,2),(74,-163,-146),(58,-134,179)),
  ((217,56,-56),(56,7,224),(56,-224,-7)),
  ((231,0,0),(0,231,0),(0,0,231))]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def angles : List (Tri × Nat) := [
  (((2,0,0),(2,1,0),(2,1,1)),1329227995784915872903807060280344576),
  (((4,4,0),(4,4,1),(4,3,0)),1329065711983843706055686099814318336),
  (((4,4,2),(4,3,1),(4,4,1)),1329227995784915872903807060280344576),
  (((4,2,0),(4,3,0),(4,3,1)),1329227995784915872903807060280344576),
  (((4,3,1),(4,3,0),(4,4,1)),1329227995784915872903807060280344576),
  (((2,2,2),(2,1,1),(2,2,1)),1329227995784915872903807060280344576),
  (((2,2,1),(2,1,1),(2,1,0)),1329227995784915872903807060280344576),
  (((0,4,0),(1,4,0),(1,4,1)),7969209665402071429219),
  (((2,4,0),(2,4,1),(1,4,0)),7969209665401568112739),
  (((2,4,2),(1,4,1),(2,4,1)),42349800157367941893063939327541803),
  (((2,4,1),(1,4,1),(1,4,0)),7969209665402071429219),
  (((4,4,0),(4,4,1),(3,4,0)),743472616975269496061340097220706403),
  (((4,4,2),(3,4,1),(4,4,1)),54681789919376541509996631743270944),
  (((2,4,0),(3,4,0),(3,4,1)),41873118962620658943966004422115433),
  (((3,4,1),(3,4,0),(4,4,1)),41873435875270718302656063028068449),
  (((2,2,2),(1,2,1),(2,2,1)),52735626861932814864758653738549768),
  (((4,4,2),(3,4,2),(3,4,1)),52085641490109127695731383578792032),
  (((2,4,2),(2,4,1),(3,4,2)),52085322101597879232212803476521773),
  (((2,4,0),(3,4,1),(2,4,1)),41873118962620658943966004422115433),
  (((2,4,1),(3,4,1),(3,4,2)),52409840655237416493064489506177385),
  (((0,4,0),(0,4,1),(1,4,1)),159084937117231792005155),
  (((0,8,4),(1,8,4),(0,8,3)),164721161196903293618553880),
  (((2,8,4),(1,8,3),(1,8,4)),252201579132747776),
  (((0,8,2),(0,8,3),(1,8,3)),252201579132747776),
  (((1,8,3),(0,8,3),(1,8,4)),252201579132747776),
  (((4,8,4),(3,8,3),(3,8,4)),42349800154156732682465453822574639),
  (((2,8,2),(2,8,3),(3,8,3)),9903546582662828722212839587),
  (((2,8,4),(3,8,4),(2,8,3)),203099538452051569919789080),
  (((2,8,3),(3,8,4),(3,8,3)),42349800154808419256538256002646571),
  (((1,4,2),(1,4,1),(0,4,1)),9903846497033739061171102753),
  (((0,2,2),(1,2,2),(0,2,1)),99509106823560639537542728720),
  (((2,2,2),(1,2,1),(1,2,2)),783467753295811300892477704),
  (((2,4,4),(2,4,3),(1,4,3)),222442350989284131752378368),
  (((2,4,2),(1,4,2),(2,4,3)),203099537875590817616365848),
  (((0,4,2),(1,4,3),(1,4,2)),79702066162715004681003863064),
  (((1,4,2),(1,4,3),(2,4,3)),203099537875450080136399128)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def free9 : List (Tri × Mat) := [
  (((1,0,0),(1,1,0),(1,1,1)),((-7,-4,-4),(-4,-1,8),(-4,8,-1))),
  (((0,2,0),(1,2,0),(1,2,1)),((-1,-8,-4),(-8,-1,4),(-4,4,-7))),
  (((2,2,0),(2,2,1),(1,2,0)),((-7,-4,-4),(-4,-1,8),(-4,8,-1))),
  (((2,2,2),(1,2,1),(2,2,1)),((-7,-4,-4),(-4,-1,8),(-4,8,-1))),
  (((2,2,1),(1,2,1),(1,2,0)),((-7,-4,-4),(-4,-1,8),(-4,8,-1))),
  (((0,1,0),(0,1,1),(1,1,1)),((-1,-8,-4),(-8,-1,4),(-4,4,-7)))]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem all_regular : matrices.all (fun m => decide (regular 231 m)) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem all_free : free9.all (fun tm => decide (regular 9 tm.2 ∧ covers 9 tm.2 tm.1)) = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def classes3 : List Nat := [
  1526438292556374514081706951898273781,
  1780903300944306197819285635874678770,
  1931504005025950530008865042468960247,
  2061210635166711413992010025645871096,
  2211811339248355746181589432240152573,
  2466276347636287429919168116216557562]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def classes7 : List Nat := [
  1995008370926930107293829358248002575,
  2000200673008069600716595623536771343,
  2000200673046752907555543968133563663,
  2005392975147221047570291122149328927,
  2005392975185904354409239466746121247,
  2010585277267043847832005732034890015,
  2037846246087770032600674634169589967,
  2037846246126453339439622978766382287,
  2043038548207592832862389244055151055,
  2048230850346744279716084742667708639,
  2078087657318682321952672188642361359,
  2078087657357365628791620533239153679,
  2083279959438505122214386798527922447,
  2088472261577656569068082297140480031,
  2120925532518205554098465809160741071,
  2161248073155423412826799007619613199,
  2161248073194106719665747352216405519,
  2166440375275246213088513617505174287,
  2171632677414397659942209116117731871,
  2204085948354946644972592628137992911,
  2244327359585858934324590182610764303,
  2350722221255187691377088273672867887,
  2350722221293870998216036618269660207,
  2355914523375010491638802883558428975,
  2361106825514161938492498382170986559,
  2393560096454710923522881894191247599,
  2433801507685623212874879448664018991,
  2516961923522364303749006267641270831]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def classes11 : List Nat := [
  1407112526025812975414827990592520208,
  1407112565330409223301830445942177792,
  1407112585445650372223438735783493648,
  1407117873617316660136203395369533448,
  1407117893732557809057811685210849304,
  1407117933037154056944814140560506888,
  1407214531975565080927854787769417760,
  1407214552090806229849463077610733616,
  1407214591395402477736465532960391200,
  1407219899682309914570838482387746856,
  1407318003956111098404978036725516288,
  1407318024071352247326586326566832144,
  1407318063375948495213588781916489728,
  1407323371662855932047961731343845384,
  1407420030021104352839613123743729696,
  1407437004655914579920781013395182080,
  1407437024771155728842389303236497936,
  1407437064075751976729391758586155520,
  1407442372362659413563764708013511176,
  1407539030720907834355416100413395488,
  1407642502701453851832539349369494016,
  1407761523209563561915724348281626624,
  1407761543324804710837332638122942480,
  1407761582629400958724335093472600064,
  1407766890916308395558708042899955720,
  1407863549274556816350359435299840032,
  1407967021255102833827482684255938560,
  1408086021954906315343285660925604352,
  1492785384270489215980021746863833089,
  1492785404385730364901630036705148945,
  1492785443690326612788632492054806529,
  1492790751977234049623005441482162185,
  1492887410335482470414656833882046497,
  1492990882316028487891780082838145025,
  1493109883015831969407583059507810817,
  1493434401569480951402526394394255361,
  1574564059794830605358176176856957186,
  1574564079910071754279784466698273042,
  1574564119214668002166786922047930626,
  1574569427501575439001159871475286282,
  1574666085859823859792811263875170594,
  1574769557840369877269934512831269122,
  1574888558540173358785737489500934914,
  1575213077093822340780680824387379458,
  1660236938154747994844978222969585923,
  1739430893904028883374860587950669892,
  1739430914019270032296468877791985748,
  1739430953323866280183471333141643332,
  1739436261610773717017844282568998988,
  1739532919969022137809495674968883300,
  1739636391949568155286618923924981828,
  1739755392649371636802421900594647620,
  1740079911203020618797365235481092164,
  1825103772263946272861662634063298629,
  1906882447788287662239817064056422726,
  2071726485852256945682676589076939904,
  2071726505967498094604284878918255760,
  2071726545272094342491287334267913344,
  2071731853559001779325660283695269000,
  2071828511917250200117311676095153312,
  2071931983897796217594434925051251840,
  2072050984597599699110237901720917632,
  2072375503151248681105181236607362176,
  2157399364212174335169478635189568641,
  2239178039736515724547633065182692738,
  2404044873845714002564317476276405444]

private def common11 : Nat := 1407112466293921590428844498901532672

private theorem common11_eq : common11 = commonMask classes11 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem all_dirs : angles.all (fun tm => dirOK matrices 231 tm.1 tm.2) = true := by decide +kernel
end A271775.Geometry

namespace A271775.Geometry
private theorem cast_emod_zero {p : ℕ} (a : ℤ) :
    a % (p : ℤ) = 0 ↔ (a : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

private theorem splitAt_iff {p : ℕ} [Fact p.Prime] (n : ℤ) :
    splitAt p n = true ↔ ∃ z : ZMod p, z ≠ 0 ∧ (n : ZMod p) + z ^ 2 = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [splitAt, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    cast_emod_zero, Int.cast_add, Int.cast_pow, Int.cast_natCast]
  constructor
  · rintro ⟨x, hxp, hx, hz⟩
    refine ⟨x, ?_, hz⟩
    intro h
    apply hx
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hxp] using congrArg ZMod.val h
  · rintro ⟨x, hx, hz⟩
    refine ⟨x.val, ZMod.val_lt x, ?_, ?_⟩
    · intro h
      apply hx
      simpa [h] using (ZMod.natCast_zmod_val x).symm
    · simpa only [ZMod.natCast_zmod_val] using hz

private theorem localBits_red {p : ℤ} (v : Vec) :
    localBits matrices p (red p v) = localBits matrices p v := by
  unfold localBits
  congr 1
  funext m
  exact decide_eq_decide.mpr legal_red

private theorem localBits_scale {p : ℕ} [Fact p.Prime] {k : ℤ} (hk : (k : ZMod p) ≠ 0)
    (v : Vec) : localBits matrices p (scale k v) = localBits matrices p v := by
  have hdot (r : Vec) : dot r (scale k v) = k * dot r v := by
    simp only [dot, scale]
    ring
  have hz (x : ℤ) : (k * x) % (p : ℤ) = 0 ↔ x % (p : ℤ) = 0 := by
    rw [cast_emod_zero, cast_emod_zero, Int.cast_mul, mul_eq_zero]
    simp [hk]
  unfold localBits
  congr 1
  funext m
  apply decide_eq_decide.mpr
  simp only [legal, act, hdot, hz]

private theorem splitAt_scale {p : ℕ} [Fact p.Prime] {k : ℤ} (hk : (k : ZMod p) ≠ 0)
    (v : Vec) (h : splitAt p (norm v) = true) : splitAt p (norm (scale k v)) = true := by
  have hnorm : norm (scale k v) = k ^ 2 * norm v := by
    simp only [norm, dot, scale]
    ring
  obtain ⟨z, hz, he⟩ := (splitAt_iff _).mp h
  apply (splitAt_iff _).mpr
  refine ⟨(k : ZMod p) * z, mul_ne_zero hk hz, ?_⟩
  rw [hnorm]
  push_cast
  linear_combination ((k : ZMod p) ^ 2) * he

private def CheckResidue (p : ℕ) (classes : List ℕ) (v : Vec) : Prop :=
  splitAt p (norm v) = true → (classes.contains (localBits matrices p v)) = true

private instance (p classes v) : Decidable (CheckResidue p classes v) := by
  unfold CheckResidue
  infer_instance

private theorem local_of_projective {p : ℕ} [Fact p.Prime] {classes : List ℕ}
    (h₁ : ∀ b c : Fin p, CheckResidue p classes (1, (b.val : ℤ), (c.val : ℤ)))
    (h₂ : ∀ c : Fin p, CheckResidue p classes (0, 1, (c.val : ℤ)))
    (h₃ : CheckResidue p classes (0, 0, 1))
    (h₀ : CheckResidue p classes (0, 0, 0))
    (v : Vec) (hs : splitAt p (norm v) = true) :
    localBits matrices p (red p v) ∈ classes := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let f (z : ZMod p) : Fin p := ⟨z.val, ZMod.val_lt z⟩
  have transfer (u : ZMod p) (hu : u ≠ 0) (h : CheckResidue p classes
      (red (p : ℤ) (scale (u.val : ℤ) v))) : localBits matrices p (red p v) ∈ classes := by
    have hu' : ((u.val : ℤ) : ZMod p) ≠ 0 := by simpa using hu
    have hsplit := splitAt_scale hu' v hs
    rw [← split_red] at hsplit
    have hc := List.contains_iff_mem.mp (h hsplit)
    rwa [localBits_red, localBits_scale hu', ← localBits_red v] at hc
  have res (u : ZMod p) (x : ℤ) : (u.val * x : ℤ) % (p : ℤ) =
      ((u * (x : ZMod p)).val : ℤ) := by
    simp only [← ZMod.val_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have val_one : ((1 : ZMod p).val : ℤ) = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt]
    rfl
  by_cases ha : (v.1 : ZMod p) = 0
  · by_cases hb : (v.2.1 : ZMod p) = 0
    · by_cases hc : (v.2.2 : ZMod p) = 0
      · apply transfer 1 one_ne_zero
        simpa only [red, scale, res, ha, hb, hc, mul_zero, ZMod.val_zero, Nat.cast_zero] using h₀
      · apply transfer (v.2.2 : ZMod p)⁻¹ (inv_ne_zero hc)
        simpa only [red, scale, res, ha, hb, mul_zero, ZMod.val_zero, Nat.cast_zero,
          inv_mul_cancel₀ hc, val_one] using h₃
    · apply transfer (v.2.1 : ZMod p)⁻¹ (inv_ne_zero hb)
      simpa only [red, scale, res, ha, mul_zero, ZMod.val_zero, Nat.cast_zero,
        inv_mul_cancel₀ hb, val_one, f] using
        h₂ (f ((v.2.1 : ZMod p)⁻¹ * (v.2.2 : ZMod p)))
  · apply transfer (v.1 : ZMod p)⁻¹ (inv_ne_zero ha)
    simpa only [red, scale, res, inv_mul_cancel₀ ha, val_one, f] using
      h₁ (f ((v.1 : ZMod p)⁻¹ * (v.2.1 : ZMod p)))
        (f ((v.1 : ZMod p)⁻¹ * (v.2.2 : ZMod p)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem local3 (v : Vec) (hs : splitAt 3 (norm v) = true) :
    localBits matrices 3 (red 3 v) ∈ classes3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply local_of_projective (p := 3) _ _ _ _ v hs
  · exact (by decide +kernel : ∀ b c : Fin 3, CheckResidue 3 classes3
      (1, (b.val : ℤ), (c.val : ℤ)))
  · exact (by decide +kernel : ∀ c : Fin 3, CheckResidue 3 classes3 (0, 1, (c.val : ℤ)))
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem local7 (v : Vec) (hs : splitAt 7 (norm v) = true) :
    localBits matrices 7 (red 7 v) ∈ classes7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply local_of_projective (p := 7) _ _ _ _ v hs
  · exact (by decide +kernel : ∀ b c : Fin 7, CheckResidue 7 classes7
      (1, (b.val : ℤ), (c.val : ℤ)))
  · exact (by decide +kernel : ∀ c : Fin 7, CheckResidue 7 classes7 (0, 1, (c.val : ℤ)))
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem local11 (v : Vec) (hs : splitAt 11 (norm v) = true) :
    localBits matrices 11 (red 11 v) ∈ classes11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply local_of_projective (p := 11) _ _ _ _ v hs
  · exact (by decide +kernel : ∀ b c : Fin 11, CheckResidue 11 classes11
      (1, (b.val : ℤ), (c.val : ℤ)))
  · exact (by decide +kernel : ∀ c : Fin 11, CheckResidue 11 classes11 (0, 1, (c.val : ℤ)))
  · decide +kernel
  · decide +kernel

end A271775.Geometry

namespace A271775.Geometry
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross0 : cross classes3 classes7 classes11 common11 252201579132747776 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross1 : cross classes3 classes7 classes11 common11 7969209665401568112739 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross2 : cross classes3 classes7 classes11 common11 7969209665402071429219 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross3 : cross classes3 classes7 classes11 common11 159084937117231792005155 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross4 : cross classes3 classes7 classes11 common11 164721161196903293618553880 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross5 : cross classes3 classes7 classes11 common11 203099537875450080136399128 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross6 : cross classes3 classes7 classes11 common11 203099537875590817616365848 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross7 : cross classes3 classes7 classes11 common11 203099538452051569919789080 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross8 : cross classes3 classes7 classes11 common11 222442350989284131752378368 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross9 : cross classes3 classes7 classes11 common11 783467753295811300892477704 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross10 : cross classes3 classes7 classes11 common11 9903546582662828722212839587 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross11 : cross classes3 classes7 classes11 common11 9903846497033739061171102753 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross12 : cross classes3 classes7 classes11 common11 79702066162715004681003863064 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross13 : cross classes3 classes7 classes11 common11 99509106823560639537542728720 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross14 : cross classes3 classes7 classes11 common11 41873118962620658943966004422115433 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross15 : cross classes3 classes7 classes11 common11 41873435875270718302656063028068449 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross16 : cross classes3 classes7 classes11 common11 42349800154156732682465453822574639 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross17 : cross classes3 classes7 classes11 common11 42349800154808419256538256002646571 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross18 : cross classes3 classes7 classes11 common11 42349800157367941893063939327541803 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross19 : cross classes3 classes7 classes11 common11 52085322101597879232212803476521773 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross20 : cross classes3 classes7 classes11 common11 52085641490109127695731383578792032 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross21 : cross classes3 classes7 classes11 common11 52409840655237416493064489506177385 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross22 : cross classes3 classes7 classes11 common11 52735626861932814864758653738549768 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross23 : cross classes3 classes7 classes11 common11 54681789919376541509996631743270944 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross24 : cross classes3 classes7 classes11 common11 743472616975269496061340097220706403 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross25 : cross classes3 classes7 classes11 common11 1329065711983843706055686099814318336 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem cross26 : cross classes3 classes7 classes11 common11 1329227995784915872903807060280344576 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem all_cross : angles.all (fun tm => cross classes3 classes7 classes11 common11 tm.2) = true := by
  simp only [angles,List.all_cons,List.all_nil,cross0,cross1,cross2,cross3,cross4,cross5,cross6,cross7,cross8,cross9,cross10,cross11,cross12,cross13,cross14,cross15,cross16,cross17,cross18,cross19,cross20,cross21,cross22,cross23,cross24,cross25,cross26,Bool.and_self]
end A271775.Geometry

namespace A271775.Geometry

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cone_angles (a b c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hcb : c ≤ b) :
    ∃ tm ∈ angles, Cone tm.1 (a,b,c) := by
  by_cases hab : b ≤ a
  ·
    by_cases hh0_0 : 0 ≤ ((1)*a+(-2)*b)
    ·
      refine ⟨(((2,0,0),(2,1,0),(2,1,1)),1329227995784915872903807060280344576), by exact List.mem_of_getElem? (i := 0) rfl, ((1)*a+(-2)*b),((2)*b+(-2)*c),((2)*c), 2, by omega, by omega, by omega, by decide, ?_⟩
      ext <;> dsimp [scale,mix] <;> ring
    by_cases hh0_1 : 0 ≤ ((-1)*a+(2)*b+(-2)*c)
    ·
      by_cases hh1_0 : 0 ≤ ((-3)*a+(4)*b+(-4)*c)
      ·
        refine ⟨(((4,4,0),(4,4,1),(4,3,0)),1329065711983843706055686099814318336), by exact List.mem_of_getElem? (i := 1) rfl, ((-3)*a+(4)*b+(-4)*c),((4)*c),((4)*a+(-4)*b), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh1_1 : 0 ≤ ((-1)*a+(4)*c)
      ·
        refine ⟨(((4,4,2),(4,3,1),(4,4,1)),1329227995784915872903807060280344576), by exact List.mem_of_getElem? (i := 2) rfl, ((-1)*a+(4)*c),((4)*a+(-4)*b),((-2)*a+(4)*b+(-4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh1_2 : 0 ≤ ((3)*a+(-4)*b)
      ·
        refine ⟨(((4,2,0),(4,3,0),(4,3,1)),1329227995784915872903807060280344576), by exact List.mem_of_getElem? (i := 3) rfl, ((3)*a+(-4)*b),((-2)*a+(4)*b+(-4)*c),((4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      refine ⟨(((4,3,1),(4,3,0),(4,4,1)),1329227995784915872903807060280344576), by exact List.mem_of_getElem? (i := 4) rfl, ((3)*a+(-4)*b+(4)*c),((1)*a+(-4)*c),((-3)*a+(4)*b), 4, by omega, by omega, by omega, by decide, ?_⟩
      ext <;> dsimp [scale,mix] <;> ring
    by_cases hh0_2 : 0 ≤ ((-1)*a+(2)*c)
    ·
      refine ⟨(((2,2,2),(2,1,1),(2,2,1)),1329227995784915872903807060280344576), by exact List.mem_of_getElem? (i := 5) rfl, ((-1)*a+(2)*c),((2)*a+(-2)*b),((2)*b+(-2)*c), 2, by omega, by omega, by omega, by decide, ?_⟩
      ext <;> dsimp [scale,mix] <;> ring
    refine ⟨(((2,2,1),(2,1,1),(2,1,0)),1329227995784915872903807060280344576), by exact List.mem_of_getElem? (i := 6) rfl, ((-1)*a+(2)*b),((1)*a+(-2)*b+(2)*c),((1)*a+(-2)*c), 2, by omega, by omega, by omega, by decide, ?_⟩
    ext <;> dsimp [scale,mix] <;> ring
  · by_cases hac : c ≤ a
    ·
      by_cases hh0_0 : 0 ≤ ((-2)*a+(1)*b)
      ·
        by_cases hh1_0 : 0 ≤ ((-4)*a+(1)*b)
        ·
          refine ⟨(((0,4,0),(1,4,0),(1,4,1)),7969209665402071429219), by exact List.mem_of_getElem? (i := 7) rfl, ((-4)*a+(1)*b),((4)*a+(-4)*c),((4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
          ext <;> dsimp [scale,mix] <;> ring
        by_cases hh1_1 : 0 ≤ ((4)*a+(-1)*b+(-4)*c)
        ·
          refine ⟨(((2,4,0),(2,4,1),(1,4,0)),7969209665401568112739), by exact List.mem_of_getElem? (i := 8) rfl, ((4)*a+(-1)*b+(-4)*c),((4)*c),((-4)*a+(2)*b), 4, by omega, by omega, by omega, by decide, ?_⟩
          ext <;> dsimp [scale,mix] <;> ring
        by_cases hh1_2 : 0 ≤ ((-1)*b+(4)*c)
        ·
          refine ⟨(((2,4,2),(1,4,1),(2,4,1)),42349800157367941893063939327541803), by exact List.mem_of_getElem? (i := 9) rfl, ((-1)*b+(4)*c),((-4)*a+(2)*b),((4)*a+(-4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
          ext <;> dsimp [scale,mix] <;> ring
        refine ⟨(((2,4,1),(1,4,1),(1,4,0)),7969209665402071429219), by exact List.mem_of_getElem? (i := 10) rfl, ((4)*a+(-1)*b),((-4)*a+(1)*b+(4)*c),((1)*b+(-4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh0_1 : 0 ≤ ((2)*a+(-1)*b+(-2)*c)
      ·
        by_cases hh1_0 : 0 ≤ ((4)*a+(-3)*b+(-4)*c)
        ·
          refine ⟨(((4,4,0),(4,4,1),(3,4,0)),743472616975269496061340097220706403), by exact List.mem_of_getElem? (i := 11) rfl, ((4)*a+(-3)*b+(-4)*c),((4)*c),((-4)*a+(4)*b), 4, by omega, by omega, by omega, by decide, ?_⟩
          ext <;> dsimp [scale,mix] <;> ring
        by_cases hh1_1 : 0 ≤ ((-1)*b+(4)*c)
        ·
          refine ⟨(((4,4,2),(3,4,1),(4,4,1)),54681789919376541509996631743270944), by exact List.mem_of_getElem? (i := 12) rfl, ((-1)*b+(4)*c),((-4)*a+(4)*b),((4)*a+(-2)*b+(-4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
          ext <;> dsimp [scale,mix] <;> ring
        by_cases hh1_2 : 0 ≤ ((-4)*a+(3)*b)
        ·
          refine ⟨(((2,4,0),(3,4,0),(3,4,1)),41873118962620658943966004422115433), by exact List.mem_of_getElem? (i := 13) rfl, ((-4)*a+(3)*b),((4)*a+(-2)*b+(-4)*c),((4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
          ext <;> dsimp [scale,mix] <;> ring
        refine ⟨(((3,4,1),(3,4,0),(4,4,1)),41873435875270718302656063028068449), by exact List.mem_of_getElem? (i := 14) rfl, ((-4)*a+(3)*b+(4)*c),((1)*b+(-4)*c),((4)*a+(-3)*b), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh0_2 : 0 ≤ ((-1)*b+(2)*c)
      ·
        refine ⟨(((2,2,2),(1,2,1),(2,2,1)),52735626861932814864758653738549768), by exact List.mem_of_getElem? (i := 15) rfl, ((-1)*b+(2)*c),((-2)*a+(2)*b),((2)*a+(-2)*c), 2, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh1_0 : 0 ≤ ((4)*a+(-3)*b)
      ·
        refine ⟨(((4,4,2),(3,4,2),(3,4,1)),52085641490109127695731383578792032), by exact List.mem_of_getElem? (i := 16) rfl, ((4)*a+(-3)*b),((-4)*a+(2)*b+(4)*c),((2)*b+(-4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh1_1 : 0 ≤ ((-4)*a+(1)*b+(4)*c)
      ·
        refine ⟨(((2,4,2),(2,4,1),(3,4,2)),52085322101597879232212803476521773), by exact List.mem_of_getElem? (i := 17) rfl, ((-4)*a+(1)*b+(4)*c),((2)*b+(-4)*c),((4)*a+(-2)*b), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh1_2 : 0 ≤ ((1)*b+(-4)*c)
      ·
        refine ⟨(((2,4,0),(3,4,1),(2,4,1)),41873118962620658943966004422115433), by exact List.mem_of_getElem? (i := 18) rfl, ((1)*b+(-4)*c),((4)*a+(-2)*b),((-4)*a+(2)*b+(4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      refine ⟨(((2,4,1),(3,4,1),(3,4,2)),52409840655237416493064489506177385), by exact List.mem_of_getElem? (i := 19) rfl, ((-4)*a+(3)*b),((4)*a+(-1)*b+(-4)*c),((-1)*b+(4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
      ext <;> dsimp [scale,mix] <;> ring
    ·
      by_cases hh0_0 : 0 ≤ ((1)*b+(-2)*c)
      ·
        by_cases hh1_0 : 0 ≤ ((1)*b+(-4)*c)
        ·
          refine ⟨(((0,4,0),(0,4,1),(1,4,1)),159084937117231792005155), by exact List.mem_of_getElem? (i := 20) rfl, ((1)*b+(-4)*c),((-4)*a+(4)*c),((4)*a), 4, by omega, by omega, by omega, by decide, ?_⟩
          ext <;> dsimp [scale,mix] <;> ring
        by_cases hh1_1 : 0 ≤ ((-4)*a+(-1)*b+(4)*c)
        ·
          by_cases hh2_0 : 0 ≤ ((-8)*a+(-3)*b+(8)*c)
          ·
            refine ⟨(((0,8,4),(1,8,4),(0,8,3)),164721161196903293618553880), by exact List.mem_of_getElem? (i := 21) rfl, ((-8)*a+(-3)*b+(8)*c),((8)*a),((4)*b+(-8)*c), 8, by omega, by omega, by omega, by decide, ?_⟩
            ext <;> dsimp [scale,mix] <;> ring
          by_cases hh2_1 : 0 ≤ ((8)*a+(-1)*b)
          ·
            refine ⟨(((2,8,4),(1,8,3),(1,8,4)),252201579132747776), by exact List.mem_of_getElem? (i := 22) rfl, ((8)*a+(-1)*b),((4)*b+(-8)*c),((-8)*a+(-2)*b+(8)*c), 8, by omega, by omega, by omega, by decide, ?_⟩
            ext <;> dsimp [scale,mix] <;> ring
          by_cases hh2_2 : 0 ≤ ((3)*b+(-8)*c)
          ·
            refine ⟨(((0,8,2),(0,8,3),(1,8,3)),252201579132747776), by exact List.mem_of_getElem? (i := 23) rfl, ((3)*b+(-8)*c),((-8)*a+(-2)*b+(8)*c),((8)*a), 8, by omega, by omega, by omega, by decide, ?_⟩
            ext <;> dsimp [scale,mix] <;> ring
          refine ⟨(((1,8,3),(0,8,3),(1,8,4)),252201579132747776), by exact List.mem_of_getElem? (i := 24) rfl, ((8)*a+(3)*b+(-8)*c),((-8)*a+(1)*b),((-3)*b+(8)*c), 8, by omega, by omega, by omega, by decide, ?_⟩
          ext <;> dsimp [scale,mix] <;> ring
        by_cases hh1_2 : 0 ≤ ((4)*a+(-1)*b)
        ·
          by_cases hh2_0 : 0 ≤ ((8)*a+(-3)*b)
          ·
            refine ⟨(((4,8,4),(3,8,3),(3,8,4)),42349800154156732682465453822574639), by exact List.mem_of_getElem? (i := 25) rfl, ((8)*a+(-3)*b),((4)*b+(-8)*c),((-8)*a+(8)*c), 8, by omega, by omega, by omega, by decide, ?_⟩
            ext <;> dsimp [scale,mix] <;> ring
          by_cases hh2_1 : 0 ≤ ((3)*b+(-8)*c)
          ·
            refine ⟨(((2,8,2),(2,8,3),(3,8,3)),9903546582662828722212839587), by exact List.mem_of_getElem? (i := 26) rfl, ((3)*b+(-8)*c),((-8)*a+(8)*c),((8)*a+(-2)*b), 8, by omega, by omega, by omega, by decide, ?_⟩
            ext <;> dsimp [scale,mix] <;> ring
          by_cases hh2_2 : 0 ≤ ((-8)*a+(-1)*b+(8)*c)
          ·
            refine ⟨(((2,8,4),(3,8,4),(2,8,3)),203099538452051569919789080), by exact List.mem_of_getElem? (i := 27) rfl, ((-8)*a+(-1)*b+(8)*c),((8)*a+(-2)*b),((4)*b+(-8)*c), 8, by omega, by omega, by omega, by decide, ?_⟩
            ext <;> dsimp [scale,mix] <;> ring
          refine ⟨(((2,8,3),(3,8,4),(3,8,3)),42349800154808419256538256002646571), by exact List.mem_of_getElem? (i := 28) rfl, ((-8)*a+(3)*b),((-3)*b+(8)*c),((8)*a+(1)*b+(-8)*c), 8, by omega, by omega, by omega, by decide, ?_⟩
          ext <;> dsimp [scale,mix] <;> ring
        refine ⟨(((1,4,2),(1,4,1),(0,4,1)),9903846497033739061171102753), by exact List.mem_of_getElem? (i := 29) rfl, ((-1)*b+(4)*c),((4)*a+(1)*b+(-4)*c),((-4)*a+(1)*b), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh0_1 : 0 ≤ ((-2)*a+(-1)*b+(2)*c)
      ·
        refine ⟨(((0,2,2),(1,2,2),(0,2,1)),99509106823560639537542728720), by exact List.mem_of_getElem? (i := 30) rfl, ((-2)*a+(-1)*b+(2)*c),((2)*a),((2)*b+(-2)*c), 2, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh0_2 : 0 ≤ ((2)*a+(-1)*b)
      ·
        refine ⟨(((2,2,2),(1,2,1),(1,2,2)),783467753295811300892477704), by exact List.mem_of_getElem? (i := 31) rfl, ((2)*a+(-1)*b),((2)*b+(-2)*c),((-2)*a+(2)*c), 2, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh1_0 : 0 ≤ ((-3)*b+(4)*c)
      ·
        refine ⟨(((2,4,4),(2,4,3),(1,4,3)),222442350989284131752378368), by exact List.mem_of_getElem? (i := 32) rfl, ((-3)*b+(4)*c),((4)*a+(2)*b+(-4)*c),((-4)*a+(2)*b), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh1_1 : 0 ≤ ((4)*a+(1)*b+(-4)*c)
      ·
        refine ⟨(((2,4,2),(1,4,2),(2,4,3)),203099537875590817616365848), by exact List.mem_of_getElem? (i := 33) rfl, ((4)*a+(1)*b+(-4)*c),((-4)*a+(2)*b),((-2)*b+(4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh1_2 : 0 ≤ ((-4)*a+(1)*b)
      ·
        refine ⟨(((0,4,2),(1,4,3),(1,4,2)),79702066162715004681003863064), by exact List.mem_of_getElem? (i := 34) rfl, ((-4)*a+(1)*b),((-2)*b+(4)*c),((4)*a+(2)*b+(-4)*c), 4, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      refine ⟨(((1,4,2),(1,4,3),(2,4,3)),203099537875450080136399128), by exact List.mem_of_getElem? (i := 35) rfl, ((3)*b+(-4)*c),((-4)*a+(-1)*b+(4)*c),((4)*a+(-1)*b), 4, by omega, by omega, by omega, by decide, ?_⟩
      ext <;> dsimp [scale,mix] <;> ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cone_free9 (a b c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hcb : c ≤ b) :
    ∃ tm ∈ free9, Cone tm.1 (a,b,c) := by
  by_cases hab : b ≤ a
  ·
    refine ⟨(((1,0,0),(1,1,0),(1,1,1)),((-7,-4,-4),(-4,-1,8),(-4,8,-1))), by exact List.mem_of_getElem? (i := 0) rfl, ((1)*a+(-1)*b),((1)*b+(-1)*c),((1)*c), 1, by omega, by omega, by omega, by decide, ?_⟩
    ext <;> dsimp [scale,mix] <;> ring
  · by_cases hac : c ≤ a
    ·
      by_cases hh0_0 : 0 ≤ ((-2)*a+(1)*b)
      ·
        refine ⟨(((0,2,0),(1,2,0),(1,2,1)),((-1,-8,-4),(-8,-1,4),(-4,4,-7))), by exact List.mem_of_getElem? (i := 1) rfl, ((-2)*a+(1)*b),((2)*a+(-2)*c),((2)*c), 2, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh0_1 : 0 ≤ ((2)*a+(-1)*b+(-2)*c)
      ·
        refine ⟨(((2,2,0),(2,2,1),(1,2,0)),((-7,-4,-4),(-4,-1,8),(-4,8,-1))), by exact List.mem_of_getElem? (i := 2) rfl, ((2)*a+(-1)*b+(-2)*c),((2)*c),((-2)*a+(2)*b), 2, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      by_cases hh0_2 : 0 ≤ ((-1)*b+(2)*c)
      ·
        refine ⟨(((2,2,2),(1,2,1),(2,2,1)),((-7,-4,-4),(-4,-1,8),(-4,8,-1))), by exact List.mem_of_getElem? (i := 3) rfl, ((-1)*b+(2)*c),((-2)*a+(2)*b),((2)*a+(-2)*c), 2, by omega, by omega, by omega, by decide, ?_⟩
        ext <;> dsimp [scale,mix] <;> ring
      refine ⟨(((2,2,1),(1,2,1),(1,2,0)),((-7,-4,-4),(-4,-1,8),(-4,8,-1))), by exact List.mem_of_getElem? (i := 4) rfl, ((2)*a+(-1)*b),((-2)*a+(1)*b+(2)*c),((1)*b+(-2)*c), 2, by omega, by omega, by omega, by decide, ?_⟩
      ext <;> dsimp [scale,mix] <;> ring
    ·
      refine ⟨(((0,1,0),(0,1,1),(1,1,1)),((-1,-8,-4),(-8,-1,4),(-4,4,-7))), by exact List.mem_of_getElem? (i := 5) rfl, ((1)*b+(-1)*c),((-1)*a+(1)*c),((1)*a), 1, by omega, by omega, by omega, by decide, ?_⟩
      ext <;> dsimp [scale,mix] <;> ring

end A271775.Geometry

namespace A271775.Geometry

theorem select231 (a b c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hcb : c ≤ b)
    (h3 : splitAt 3 (norm (a,b,c))) (h7 : splitAt 7 (norm (a,b,c)))
    (h11 : splitAt 11 (norm (a,b,c))) :
    ∃ m : Mat, regular 231 m ∧ legal 231 m (a,b,c) ∧
      231*height (a,b,c) ≤ 5*margin (act m (a,b,c)) := by
  let v : Vec := (a,b,c)
  obtain ⟨tm,hm,ht⟩ := cone_angles a b c ha hc hcb
  have cx := List.all_eq_true.mp all_cross tm hm
  obtain ⟨i,hi3,hi7,hi11,hdir⟩ := cross_sound cx common11_eq (local3 v h3) (local7 v h7) (local11 v h11)
  obtain ⟨m,hm',hcov⟩ := dirOK_sound (List.all_eq_true.mp all_dirs tm hm) hdir
  have leg (p : ℕ) (h : (localBits matrices p (red p v)).testBit i = true) : legal p m v := by
    obtain ⟨m',he,hh⟩ := bits_sound h
    rw [hm'] at he
    cases he
    exact legal_red.mp (of_decide_eq_true hh)
  have hleg := leg 3 hi3
  have hleg' := leg 7 hi7
  have hleg'' := leg 11 hi11
  have hreg := of_decide_eq_true (List.all_eq_true.mp all_regular m (List.mem_of_getElem? hm'))
  refine ⟨m,hreg,?_,covers_sound ht hcov⟩
  dsimp only [legal] at hleg hleg' hleg'' ⊢
  change (act m v).1 % 231 = 0 ∧ (act m v).2.1 % 231 = 0 ∧ (act m v).2.2 % 231 = 0
  omega

theorem select9 (a b c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hcb : c ≤ b) :
    ∃ m : Mat, regular 9 m ∧ 9*height (a,b,c) ≤ 5*margin (act m (a,b,c)) := by
  obtain ⟨tm,hm,ht⟩ := cone_free9 a b c ha hc hcb
  have ⟨hreg,hcov⟩ := of_decide_eq_true (List.all_eq_true.mp all_free tm hm)
  exact ⟨tm.2,hreg,covers_sound ht hcov⟩

end A271775.Geometry

namespace A271775.Geometry

private theorem splitAt_of_split {p N : Nat} (h : A271775.SplitAt p N) :
    splitAt p (N:ℤ) := by
  obtain ⟨r,hr,he⟩ := h
  apply List.any_eq_true.mpr
  refine ⟨r.val, List.mem_range.mpr r.isLt, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  refine ⟨by omega,?_⟩
  rw [add_comm]
  exact_mod_cast he

private theorem natNorm (a b c : Nat) :
    norm ((a:ℤ),(b:ℤ),(c:ℤ)) = ((a^2+b^2+c^2:Nat):ℤ) := by
  simp [norm,dot,pow_two]

private theorem absParity (u : ℤ) : (u.natAbs:ℤ)%2 = u%2 := by
  rcases Int.natAbs_eq u with h|h <;> omega

private theorem absSq (u : ℤ) : (u.natAbs:ℤ)^2 = u^2 := by
  simp [pow_two]

private theorem absMargin (x y z : ℤ) :
    margin (x,y,z) = (x.natAbs:ℤ) - (A271775.dist y.natAbs z.natAbs:ℤ) := by
  simp only [margin,A271775.dist, Int.natCast_natAbs]
  rcases le_total y.natAbs z.natAbs with h|h
  · have hh : |y| ≤ |z| := by
      simpa only [← Int.natCast_natAbs] using (show (y.natAbs:ℤ) ≤ (z.natAbs:ℤ) by exact_mod_cast h)
    rw [abs_of_nonpos (by omega : |y|-|z| ≤ 0)]
    rw [Nat.sub_eq_zero_of_le h,zero_add,Int.natCast_sub h,Int.natCast_natAbs,Int.natCast_natAbs]
    ring
  · have hh : |z| ≤ |y| := by
      simpa only [← Int.natCast_natAbs] using (show (z.natAbs:ℤ) ≤ (y.natAbs:ℤ) by exact_mod_cast h)
    rw [abs_of_nonneg (by omega : 0 ≤ |y|-|z|)]
    rw [Nat.sub_eq_zero_of_le h,add_zero,Int.natCast_sub h,Int.natCast_natAbs,Int.natCast_natAbs]

private theorem convert (a b c k : Nat) (x y z : ℤ)
    (hn : norm (x,y,z) = (k:ℤ)^2 * norm ((a:ℤ),(b:ℤ),(c:ℤ)))
    (hx : x%2=(a:ℤ)%2) (hy : y%2=(b:ℤ)%2) (hz : z%2=(c:ℤ)%2)
    (hm : (k:ℤ)*height ((a:ℤ),(b:ℤ),(c:ℤ)) ≤ 5*margin (x,y,z)) :
    ∃ A B C : Nat, A^2+B^2+C^2 = k^2*(a^2+b^2+c^2) ∧
      A271775.PreservesParity a b c A B C ∧ k*max a b ≤ 5*(A-A271775.dist B C) := by
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_,?_,?_⟩
  · rw [natNorm] at hn
    change x*x+y*y+z*z = _ at hn
    exact_mod_cast (show (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2 =
        (k:ℤ)^2*((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2) by
      rw [absSq,absSq,absSq]; push_cast at hn; nlinarith only [hn])
  · refine ⟨?_,?_,?_⟩
    · exact_mod_cast (absParity x).trans hx
    · exact_mod_cast (absParity y).trans hy
    · exact_mod_cast (absParity z).trans hz
  · rw [absMargin] at hm
    have hheight : height ((a:ℤ),(b:ℤ),(c:ℤ)) = (max a b : Nat) := by simp [height]
    rw [hheight] at hm
    have hzle : ((A271775.dist y.natAbs z.natAbs):ℤ) ≤ (x.natAbs:ℤ) := by
      have hnon : 0 ≤ (k:ℤ)*(max a b:Nat) := by positivity
      omega
    have hzle' : A271775.dist y.natAbs z.natAbs ≤ x.natAbs := by exact_mod_cast hzle
    rw [← Int.natCast_sub hzle'] at hm
    exact_mod_cast hm

def Select231 : Prop := ∀ (a b c : ℤ), 0 ≤ a → 0 ≤ c → c ≤ b →
    splitAt 3 (norm (a,b,c)) → splitAt 7 (norm (a,b,c)) → splitAt 11 (norm (a,b,c)) →
    ∃ m : Mat, regular 231 m ∧ legal 231 m (a,b,c) ∧
      231*height (a,b,c) ≤ 5*margin (act m (a,b,c))

def Select9 : Prop := ∀ (a b c : ℤ), 0 ≤ a → 0 ≤ c → c ≤ b →
    ∃ m : Mat, regular 9 m ∧ 9*height (a,b,c) ≤ 5*margin (act m (a,b,c))

theorem modular_of_selection (sel : Select231) : A271775.ModularGeometry := by
  intro a b c hcb tests
  let v : Vec := ((a:ℤ),(b:ℤ),(c:ℤ))
  obtain ⟨h3,h7,h11⟩ := tests
  have hs p (h : A271775.SplitAt p (a^2+b^2+c^2)) : splitAt p (norm v) := by
    rw [show norm v = _ from natNorm a b c]; exact splitAt_of_split h
  obtain ⟨m,hr,hl,hm⟩ := sel a b c (by positivity) (by positivity) (by exact_mod_cast hcb)
    (hs _ h3) (hs _ h7) (hs _ h11)
  let u := act m v
  let x := u.1/231
  let y := u.2.1/231
  let z := u.2.2/231
  obtain ⟨hl1,hl2,hl3⟩ := hl
  change u.1%231=0 at hl1
  change u.2.1%231=0 at hl2
  change u.2.2%231=0 at hl3
  have hx : u.1=231*x := by dsimp [x]; omega
  have hy : u.2.1=231*y := by dsimp [y]; omega
  have hz : u.2.2=231*z := by dsimp [z]; omega
  have hnorm := regular_norm hr v
  change u.1*u.1+u.2.1*u.2.1+u.2.2*u.2.2=231^2*norm v at hnorm
  rw [hx,hy,hz] at hnorm
  have ⟨h1,h2,h3'⟩ := regular_parity hr v
  change u.1%2=(a:ℤ)%2 at h1
  change u.2.1%2=(b:ℤ)%2 at h2
  change u.2.2%2=(c:ℤ)%2 at h3'
  change 231*height v ≤ 5*(|u.1|-abs (|u.2.1|-|u.2.2|)) at hm
  rw [hx,hy,hz,abs_mul,abs_mul,abs_mul,← mul_sub,abs_mul] at hm
  norm_num only [abs_of_nonneg,Int.reduceAbs] at hm
  have res := convert a b c 1 x y z
    (by change x*x+y*y+z*z=1^2*norm v; linarith only [hnorm])
    (by omega) (by omega) (by omega)
    (by change 1*height v ≤ 5*(|x|-abs (|y|-|z|)); linarith only [hm])
  simpa only [one_pow,one_mul] using res

theorem scaled_of_selection (sel : Select9) : A271775.ScaledGeometry := by
  intro a b c hcb
  let v : Vec := ((a:ℤ),(b:ℤ),(c:ℤ))
  obtain ⟨m,hr,hm⟩ := sel a b c (by positivity) (by positivity) (by exact_mod_cast hcb)
  have ⟨hx,hy,hz⟩ := regular_parity hr v
  exact convert a b c 9 _ _ _ (regular_norm hr v) hx hy hz hm

end A271775.Geometry

theorem A271775.modularGeometry : A271775.ModularGeometry :=
  Geometry.modular_of_selection Geometry.select231

theorem A271775.scaledGeometry : A271775.ScaledGeometry :=
  Geometry.scaled_of_selection Geometry.select9

namespace A271775Prefix

def Good (n : ℕ) : Prop :=
  ∃ x y z w : ℕ,
    n = x^2 + y^2 + z^2 + w^2 ∧ y ≤ x ∧ z ≤ y ∧ z ≤ w ∧ IsSquare (x - y)

def force {α : Type} (f : ℕ → α) (v : ℕ) : α :=
  match v with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem force_eq {α : Type} (f : ℕ → α) (v : ℕ) : force f v = f v := by
  cases v <;> rfl

def lowMask (bits : ℕ) : ℕ := (1 <<< bits) - 1

def SquareSound (parity mask : ℕ) : Prop :=
  ∀ i, mask.testBit i = true → ∃ w, w % 2 = parity ∧ w^2 / 2 = i

def squareLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, w, acc =>
    force (squareLoop k (w + 2)) (acc ||| ((1 : ℕ) <<< (w^2 / 2)))

theorem squareLoop_sound (parity k w acc : ℕ) (hw : w % 2 = parity)
    (hacc : SquareSound parity acc) : SquareSound parity (squareLoop k w acc) := by
  induction k generalizing w acc with
  | zero => exact hacc
  | succ k ih =>
    rw [squareLoop, force_eq]
    apply ih _ _ (by omega)
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with h | h
    · exact hacc i h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      obtain ⟨hl, ht⟩ := h
      have hzero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht
      exact ⟨w, hw, by have := of_decide_eq_true hl; omega⟩

def squaresEven : ℕ := squareLoop 500 0 0
def squaresOdd : ℕ := squareLoop 500 1 0

theorem squaresEven_sound : SquareSound 0 squaresEven :=
  squareLoop_sound _ _ _ _ rfl (by simp [SquareSound])

theorem squaresOdd_sound : SquareSound 1 squaresOdd :=
  squareLoop_sound _ _ _ _ rfl (by simp [SquareSound])

def PairSound (maxZ mask : ℕ) : Prop :=
  ∀ i, mask.testBit i = true → ∃ z w, z ≤ maxZ ∧ z^2 + w^2 = 2*i+1

def pairRow (evenBits oddBits z : ℕ) : ℕ :=
  (((if z % 2 = 0 then oddBits else evenBits) <<< (z^2 / 2)) &&& lowMask 500000)

private theorem sq_mod_two (x : ℕ) : x^2 % 2 = x%2 := by
  rw [Nat.pow_mod]
  have h : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem pairRow_sound {evenBits oddBits z : ℕ}
    (he : SquareSound 0 evenBits) (ho : SquareSound 1 oddBits) :
    PairSound z (pairRow evenBits oddBits z) := by
  intro i hi
  unfold pairRow at hi
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true] at hi
  obtain ⟨⟨hlt, hbit⟩, _⟩ := hi
  have hle : z^2 / 2 ≤ i := of_decide_eq_true hlt
  by_cases hz : z%2 = 0
  · rw [if_pos hz] at hbit
    obtain ⟨w, hw, hs⟩ := ho _ hbit
    have hz' := sq_mod_two z
    have hw' := sq_mod_two w
    exact ⟨z, w, le_rfl, by omega⟩
  · rw [if_neg hz] at hbit
    obtain ⟨w, hw, hs⟩ := he _ hbit
    have hz' := sq_mod_two z
    have hw' := sq_mod_two w
    exact ⟨z, w, le_rfl, by omega⟩

theorem pair_le {m n b : ℕ} (hmn : m ≤ n) (h : PairSound m b) : PairSound n b := by
  intro i hi
  obtain ⟨z,w,hz,hw⟩ := h i hi
  exact ⟨z,w,hz.trans hmn,hw⟩

theorem pair_or {m a b : ℕ} (ha : PairSound m a) (hb : PairSound m b) :
    PairSound m (a ||| b) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

def pairLoop (evenBits oddBits : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k + 1, z, b =>
    force (pairLoop evenBits oddBits k (z+1)) (b ||| pairRow evenBits oddBits z)

theorem pairLoop_sound {evenBits oddBits : ℕ}
    (he : SquareSound 0 evenBits) (ho : SquareSound 1 oddBits)
    (limit k z b : ℕ) (hbound : z + k ≤ limit+1) (hb : PairSound limit b) :
    PairSound limit (pairLoop evenBits oddBits k z b) := by
  induction k generalizing z b with
  | zero => exact hb
  | succ k ih =>
    rw [pairLoop, force_eq]
    apply ih _ _ (by omega)
    exact pair_or hb (pair_le (by omega) (pairRow_sound he ho))

def pairs (evenBits oddBits maxZ : ℕ) : ℕ := pairLoop evenBits oddBits (maxZ+1) 0 0

theorem pairs_sound {evenBits oddBits : ℕ}
    (he : SquareSound 0 evenBits) (ho : SquareSound 1 oddBits) (maxZ : ℕ) :
    PairSound maxZ (pairs evenBits oddBits maxZ) :=
  pairLoop_sound he ho _ _ _ _ (by omega) (by simp [PairSound])

def CoverSound (lo mask : ℕ) : Prop :=
  ∀ i, mask.testBit i = true → Good (2*(lo+i)+1)

theorem cover_or {l a b : ℕ} (ha : CoverSound l a) (hb : CoverSound l b) :
    CoverSound l (a ||| b) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

theorem gap_zero (y r : ℕ) {z w : ℕ} (hzy : z ≤ y) (hs : z^2 + w^2 = 2*r+1) :
    Good (2*(y^2+r)+1) := by
  rcases le_total z w with hzw | hwz
  · exact ⟨y,y,z,w,by omega,le_rfl,hzy,hzw,by simp⟩
  · exact ⟨y,y,w,z,by omega,le_rfl,hwz.trans hzy,hwz,by simp⟩

def aligned (lo y b : ℕ) : ℕ :=
  if lo ≤ y^2 then b <<< (y^2-lo) else b >>> (lo-y^2)

theorem aligned_sound {lo y b : ℕ} (hb : PairSound y b) :
    CoverSound lo (aligned lo y b) := by
  intro i hi
  unfold aligned at hi
  by_cases h : lo ≤ y^2
  · rw [if_pos h, Nat.testBit_shiftLeft, Bool.and_eq_true] at hi
    obtain ⟨hl, hb'⟩ := hi
    have hp : y^2-lo ≤ i := of_decide_eq_true hl
    obtain ⟨z,w,hz,hw⟩ := hb _ hb'
    have hg := gap_zero y (i-(y^2-lo)) hz hw
    rwa [show y^2 + (i-(y^2-lo)) = lo+i by omega] at hg
  · rw [if_neg h, Nat.testBit_shiftRight] at hi
    obtain ⟨z,w,hz,hw⟩ := hb _ hi
    have hg := gap_zero y (lo-y^2+i) hz hw
    rwa [show y^2 + (lo-y^2+i) = lo+i by omega] at hg

def coverLoop (evenBits oddBits full lo width : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, g => g
  | k + 1, y, b, g =>
    force (fun next =>
      force (coverLoop evenBits oddBits full lo width k (y+1) next)
        (g ||| (aligned lo y next &&& lowMask width)))
      (if 1000 ≤ y then full else b ||| pairRow evenBits oddBits y)

theorem coverLoop_sound {evenBits oddBits full : ℕ}
    (he : SquareSound 0 evenBits) (ho : SquareSound 1 oddBits) (hfull : PairSound 1000 full)
    (lo width k y b g : ℕ) (hb : PairSound y b) (hg : CoverSound lo g) :
    CoverSound lo (coverLoop evenBits oddBits full lo width k y b g) := by
  induction k generalizing y b g with
  | zero => exact hg
  | succ k ih =>
    rw [coverLoop, force_eq, force_eq]
    have hnext : PairSound y (if 1000 ≤ y then full else b ||| pairRow evenBits oddBits y) := by
      split
      · exact pair_le (by assumption) hfull
      · exact pair_or hb (pairRow_sound he ho)
    apply ih _ _ _ (pair_le (Nat.le_succ y) hnext)
    apply cover_or hg
    intro i hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact aligned_sound (lo := lo) hnext i hi.1

/-- This search only sets loop bounds. The soundness proof works with any bounds. -/
def sqrtLoop (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x =>
    let t := x + 2^k
    sqrtLoop n k (if t*t ≤ n then t else x)

def sqrtBound (n : ℕ) : ℕ := sqrtLoop n 15 0

def band (evenBits oddBits full lo width : ℕ) : ℕ :=
  let first := sqrtBound (lo-500000)
  let last := sqrtBound (lo+width-1)
  force (fun b => coverLoop evenBits oddBits full lo width (last+1-first) first b 0)
    (if 1000 ≤ first then full else pairs evenBits oddBits first)

theorem band_sound {evenBits oddBits full : ℕ}
    (he : SquareSound 0 evenBits) (ho : SquareSound 1 oddBits) (hfull : PairSound 1000 full)
    (lo width : ℕ) : CoverSound lo (band evenBits oddBits full lo width) := by
  simp only [band, force_eq]
  apply coverLoop_sound he ho hfull
  · split
    · exact pair_le (by assumption) hfull
    · exact pairs_sound he ho _
  · simp [CoverSound]

end A271775Prefix

namespace A271775Prefix

structure Progression where
  step : ℕ
  first : ℕ
  stop : ℕ
  deriving DecidableEq

def Progression.Valid (r : Progression) : Prop :=
  (r.step = 81 ∨ r.step = 231) ∧ r.first < r.step

instance (r : Progression) : Decidable r.Valid := by
  unfold Progression.Valid
  infer_instance

def Progression.Contains (r : Progression) (i : ℕ) : Prop :=
  i % r.step = r.first ∧ i < r.stop

def Target (ranges : List Progression) (i : ℕ) : Prop :=
  ∃ r ∈ ranges, r.Contains i

def geom (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + base * geom base k

private theorem geom_mul_add (base count : ℕ) (hb : 0 < base) :
    geom base count * (base-1) + 1 = base^count := by
  induction count with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, pow_succ']
    calc
      (1 + base * geom base n) * (base - 1) + 1 =
          ((base - 1) + 1) + base * (geom base n * (base - 1)) := by ring
      _ = base * (geom base n * (base - 1) + 1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ base)]
        ring
      _ = base * base ^ n := by rw [ih]

def stripe (step count : ℕ) : ℕ := (((1 : ℕ) <<< (step*count))-1)/(((1 : ℕ) <<< step)-1)

private theorem one_lt_two_pow {step : ℕ} (h : 0 < step) : 1 < (2 : ℕ)^step := by
  cases step with
  | zero => omega
  | succ n =>
    rw [pow_succ]
    have hpos : 0 < (2 : ℕ)^n := Nat.two_pow_pos n
    omega

theorem stripe_eq_geom {step : ℕ} (h : 0 < step) (count : ℕ) :
    stripe step count = geom (2^step) count := by
  have hg := geom_mul_add (2^step) count (Nat.two_pow_pos step)
  have hm : geom (2^step) count * (2^step-1) = (2^step)^count-1 := by omega
  simp only [Nat.shiftLeft_eq, Nat.one_mul, pow_mul, ← hm, stripe]
  exact Nat.mul_div_cancel _ (by have := one_lt_two_pow h; omega)

theorem geom_bit {step count index : ℕ} (hstep : 0 < step) (hi : index < count) :
    (geom (2^step) count).testBit (step*index) = true := by
  have hb := one_lt_two_pow hstep
  induction count generalizing index with
  | zero => omega
  | succ count ih =>
    rw [geom, Nat.add_comm 1, Nat.testBit_two_pow_mul_add _ hb]
    cases index with
    | zero => simp [hstep]
    | succ k =>
      have hprod : step*(k+1) = step*k + step := Nat.mul_succ _ _
      rw [hprod, if_neg (by omega : ¬ step * k + step < step), Nat.add_sub_cancel]
      exact ih (by omega)

theorem stripe_bit {step count index : ℕ} (hstep : 0 < step) (hi : index < count) :
    (stripe step count).testBit (step*index) = true := by
  rw [stripe_eq_geom hstep]
  exact geom_bit hstep hi

def Progression.offset (r : Progression) (lo : ℕ) : ℕ :=
  (r.first + r.step - lo % r.step) % r.step

def Progression.mask (r : Progression) (lo width : ℕ) : ℕ :=
  if r.stop ≤ lo then 0 else
    let first := r.offset lo
    let stop := min width (r.stop-lo)
    if first < stop then
      stripe r.step ((stop-1-first)/r.step+1) <<< first
    else 0

theorem Progression.mask_complete {r : Progression} (hv : r.Valid) {lo width i : ℕ}
    (hi : i < width) (hc : r.Contains (lo+i)) : (r.mask lo width).testBit i = true := by
  obtain ⟨hm,hr⟩ := hv
  obtain ⟨he,hstop⟩ := hc
  have hstep : 0 < r.step := by omega
  have hoff : r.offset lo = i%r.step := by
    rcases hm with hs | hs
    · simp [Progression.offset, hs] at he hr ⊢
      omega
    · simp [Progression.offset, hs] at he hr ⊢
      omega
  have hf : r.offset lo ≤ i := hoff ▸ Nat.mod_le _ _
  have hi' : i < min width (r.stop-lo) := by omega
  have hlt : r.offset lo < min width (r.stop-lo) := by omega
  have heq : r.offset lo + r.step*(i/r.step) = i := by
    rw [hoff]
    exact Nat.mod_add_div i r.step
  have hcount : i/r.step < (min width (r.stop-lo)-1-r.offset lo)/r.step+1 := by
    apply Nat.lt_succ_iff.mpr
    apply (Nat.le_div_iff_mul_le hstep).2
    rw [Nat.mul_comm]
    omega
  unfold Progression.mask
  rw [if_neg (by omega), if_pos hlt, Nat.testBit_shiftLeft, Bool.and_eq_true]
  refine ⟨decide_eq_true hf, ?_⟩
  rw [show i-r.offset lo = r.step*(i/r.step) by omega]
  exact stripe_bit hstep hcount

def targetLoop (lo width : ℕ) : List Progression → ℕ → ℕ
  | [], g => g
  | r :: rs, g => force (targetLoop lo width rs) (g ||| r.mask lo width)

theorem targetLoop_mono (lo width : ℕ) (rs : List Progression) (g i : ℕ)
    (h : g.testBit i = true) : (targetLoop lo width rs g).testBit i = true := by
  induction rs generalizing g with
  | nil => exact h
  | cons r rs ih =>
    rw [targetLoop, force_eq]
    apply ih
    rw [Nat.testBit_or, Bool.or_eq_true]
    exact Or.inl h

theorem targetLoop_complete (rs : List Progression) (hv : ∀ r ∈ rs, r.Valid)
    (lo width i g : ℕ) (hi : i < width) (h : Target rs (lo+i)) :
    (targetLoop lo width rs g).testBit i = true := by
  induction rs generalizing g with
  | nil => simp [Target] at h
  | cons r rs ih =>
    obtain ⟨p,hp,hc⟩ := h
    rw [targetLoop, force_eq]
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      apply targetLoop_mono
      rw [Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr (Progression.mask_complete (hv r (List.mem_cons_self ..)) hi hc)
    · exact ih (fun s hs => hv s (List.mem_cons_of_mem _ hs)) _ ⟨p,hm,hc⟩

end A271775Prefix

namespace A271775Prefix

structure Witness where
  index : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  d : ℕ

def Witness.check (v : Witness) : Bool :=
  decide (2*v.index+1 = v.x^2+v.y^2+v.z^2+v.w^2 ∧
    v.y ≤ v.x ∧ v.z ≤ v.y ∧ v.z ≤ v.w ∧ v.x-v.y = v.d*v.d)

theorem Witness.sound {v : Witness} (h : v.check = true) : Good (2*v.index+1) := by
  obtain ⟨hn,hy,hz,hw,hd⟩ := of_decide_eq_true h
  exact ⟨v.x,v.y,v.z,v.w,hn,hy,hz,hw,v.d,hd⟩

def exceptionMask (lo width : ℕ) : List Witness → ℕ
  | [] => 0
  | v :: vs =>
    (if lo ≤ v.index ∧ v.index < lo+width then (1 : ℕ) <<< (v.index-lo) else 0)
      ||| exceptionMask lo width vs

theorem exceptionMask_sound (lo width : ℕ) (vs : List Witness)
    (hv : ∀ v ∈ vs, v.check = true) : CoverSound lo (exceptionMask lo width vs) := by
  induction vs with
  | nil => simp [CoverSound, exceptionMask]
  | cons v vs ih =>
    rw [exceptionMask]
    apply cover_or
    · split
      · rename_i h
        intro i hi
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hi
        obtain ⟨hl, hbit⟩ := hi
        have hle : v.index-lo ≤ i := of_decide_eq_true hl
        have h0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
        have hg := Witness.sound (hv v (List.mem_cons_self ..))
        rwa [show v.index = lo+i by omega] at hg
      · simp [CoverSound]
    · exact ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))

/-- Repeat the active residue pattern in blocks of `step` bits. -/
private def repeatPattern (step count pattern : ℕ) : ℕ :=
  stripe step count * pattern

private theorem repeatPattern_complete {step count pattern i : ℕ}
    (hs : 0 < step) (hp : pattern < 2 ^ step) (hi : i / step < count)
    (hbit : pattern.testBit (i % step) = true) :
    (repeatPattern step count pattern).testBit i = true := by
  unfold repeatPattern
  rw [stripe_eq_geom hs]
  induction count generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [geom, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_comm,
      Nat.testBit_two_pow_mul_add _ hp]
    split
    · rename_i h
      simpa only [Nat.mod_eq_of_lt h] using hbit
    · rename_i h
      have hle : step ≤ i := by omega
      have hsum : i - step + step = i := Nat.sub_add_cancel hle
      have hmod : (i - step) % step = i % step := by
        conv_rhs => rw [← hsum]
        simp
      have hdiv : (i - step) / step + 1 = i / step := by
        conv_rhs => rw [← hsum, Nat.add_div_right _ hs]
      exact ih (by omega) (by rwa [hmod])

private def fullRows (lo width step : ℕ) (rows : List Progression) : List Progression :=
  rows.filter (fun r => r.step == step && decide (lo + width ≤ r.stop))

private def fullPattern (lo width step : ℕ) (rows : List Progression) : ℕ :=
  (targetLoop lo step (fullRows lo width step rows) 0) % (1 <<< step)

private theorem fullPattern_complete (rows : List Progression) (hv : ∀ r ∈ rows, r.Valid)
    {lo width step i : ℕ} (hs : 0 < step) (hi : i < width) {r : Progression}
    (hr : r ∈ rows) (hst : r.step = step) (hrange : lo + width ≤ r.stop)
    (hc : r.Contains (lo+i)) :
    (repeatPattern step (width / step + 1) (fullPattern lo width step rows)).testBit i = true := by
  have hm := Nat.mod_lt i hs
  have htarget : Target (fullRows lo width step rows) (lo+i%step) := by
    refine ⟨r, List.mem_filter.mpr ⟨hr, by simp [hst, hrange]⟩, ?_⟩
    obtain ⟨hmod, _⟩ := hc
    constructor
    · rw [hst] at hmod ⊢
      calc
        (lo + i % step) % step = (lo + i) % step := by
          exact (Nat.add_mod_mod lo i step)
        _ = r.first := hmod
    · have hsmall := Nat.mod_le i step
      omega
  unfold fullPattern
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  apply repeatPattern_complete hs (Nat.mod_lt _ (Nat.two_pow_pos _))
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hi))
  · rw [Nat.testBit_mod_two_pow]
    simp only [hm, decide_true, Bool.true_and]
    exact targetLoop_complete _ (fun s h => hv s (List.mem_filter.mp h).1) _ _ _ _ hm htarget

private def fastTarget (lo width : ℕ) (rows : List Progression) : ℕ :=
  ((repeatPattern 81 (width / 81 + 1) (fullPattern lo width 81 rows) |||
    repeatPattern 231 (width / 231 + 1) (fullPattern lo width 231 rows)) &&& lowMask width) |||
  targetLoop lo width (rows.filter (fun r => decide (r.stop < lo + width))) 0

private theorem fastTarget_complete (rows : List Progression) (hv : ∀ r ∈ rows, r.Valid)
    (lo width i : ℕ) (hi : i < width) (ht : Target rows (lo+i)) :
    (fastTarget lo width rows).testBit i = true := by
  obtain ⟨r, hr, hc⟩ := ht
  simp only [fastTarget, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    lowMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, hi, decide_true, and_true]
  by_cases hs : lo + width ≤ r.stop
  · rcases (hv r hr).1 with h | h
    · exact Or.inl (Or.inl (fullPattern_complete rows hv (by decide) hi hr h hs hc))
    · exact Or.inl (Or.inr (fullPattern_complete rows hv (by decide) hi hr h hs hc))
  · apply Or.inr
    exact targetLoop_complete _ (fun s h => hv s (List.mem_filter.mp h).1) _ _ _ _ hi
      ⟨r, List.mem_filter.mpr ⟨hr, by simpa using Nat.lt_of_not_ge hs⟩, hc⟩

def checkedMask (cover : Unit → ℕ) (rows : List Progression) (vs : List Witness)
    (lo width : ℕ) : Bool :=
  force (fun target => if target = 0 then true else
    decide (((cover () ||| exceptionMask lo width vs) &&& target)
      = target)) (fastTarget lo width rows)

theorem checkedMask_sound {cover : Unit → ℕ}
    {rows : List Progression} (hv : ∀ r ∈ rows, r.Valid)
    {vs : List Witness} (hw : ∀ v ∈ vs, v.check = true)
    {lo width : ℕ} (hs : CoverSound lo (cover ()))
    (h : checkedMask cover rows vs lo width = true)
    {i : ℕ} (hi : i < width) (ht : Target rows (lo+i)) : Good (2*(lo+i)+1) := by
  have hb := fastTarget_complete rows hv lo width i hi ht
  unfold checkedMask at h
  rw [force_eq] at h
  split at h
  · rename_i hh
    rw [hh] at hb
    simp at hb
  · have eq := of_decide_eq_true h
    have hh := congrArg (fun m : ℕ => m.testBit i) eq
    rw [Nat.testBit_and, hb, Bool.and_true] at hh
    exact cover_or hs (exceptionMask_sound lo width vs hw) i hh

def checkedBand (evenBits oddBits full : ℕ) (rows : List Progression) (vs : List Witness)
    (lo width : ℕ) : Bool :=
  checkedMask (fun _ => band evenBits oddBits full lo width) rows vs lo width

theorem checkedBand_sound {evenBits oddBits full : ℕ}
    (he : SquareSound 0 evenBits) (ho : SquareSound 1 oddBits) (hf : PairSound 1000 full)
    {rows : List Progression} (hv : ∀ r ∈ rows, r.Valid)
    {vs : List Witness} (hw : ∀ v ∈ vs, v.check = true)
    {lo width : ℕ} (h : checkedBand evenBits oddBits full rows vs lo width = true)
    {i : ℕ} (hi : i < width) (ht : Target rows (lo+i)) : Good (2*(lo+i)+1) :=
  checkedMask_sound (cover := fun _ => band evenBits oddBits full lo width)
    hv hw (band_sound he ho hf lo width) h hi ht

/-- Accumulate shifts of the shared two-square mask at the listed values of y. -/
def selectedCover (full lo width : ℕ) : List ℕ → ℕ → ℕ
  | [], g => g
  | y :: ys, g =>
    force (selectedCover full lo width ys)
      (if 1000 ≤ y then g ||| aligned lo y full else g)

theorem selectedCover_sound {full : ℕ} (hf : PairSound 1000 full)
    (lo width : ℕ) (ys : List ℕ) {g : ℕ} (hg : CoverSound lo g) :
    CoverSound lo (selectedCover full lo width ys g) := by
  induction ys generalizing g with
  | nil => exact hg
  | cons y ys ih =>
    rw [selectedCover, force_eq]
    apply ih
    split
    · exact cover_or hg (aligned_sound (pair_le (by assumption) hf))
    · exact hg

def width : ℕ := 1048576

end A271775Prefix

namespace A271775Prefix
namespace Data

def gaps81 : List ℕ := [
  0, 0, 17, 0, 0, 14, 0, 0, 38, 0, 0, 8, 0, 0, 5, 0, 0, 29, 0, 0, 1, 0, 0, 4, 0, 0, 20, 0, 0, 10, 0, 0, 13, 0, 0,
  11, 0, 0, 19, 0, 0, 22, 0, 0, 2, 0, 0, 28, 0, 0, 31, 0, 0, 7, 0, 0, 37, 0, 0, 40, 0, 0, 16, 0, 0, 35, 0, 0, 32, 0,
  0, 25, 0, 0, 26, 0, 0, 23, 0, 0, 34]

def gaps231 : List ℕ := [
  18, 8, 0, 3, 1, 0, 9, 10, 0, 18, 1, 0, 30, 7, 0, 0, 4, 0, 6, 2, 0, 18, 7, 0, 3, 1, 0, 9, 17, 0, 3, 4, 0, 9, 5,
  0, 21, 10, 0, 6, 5, 0, 18, 1, 0, 3, 8, 0, 0, 4, 0, 0, 2, 0, 12, 2, 0, 0, 10, 0, 6, 2, 0, 3, 7, 0, 9, 8, 0, 12,
  10, 0, 24, 1, 0, 51, 7, 0, 0, 4, 0, 57, 2, 0, 39, 8, 0, 12, 13, 0, 0, 10, 0, 3, 2, 0, 9, 5, 0, 0, 11, 0, 36, 2, 0,
  24, 1, 0, 6, 1, 0, 0, 4, 0, 0, 1, 0, 12, 2, 0, 15, 4, 0, 15, 19, 0, 3, 13, 0, 3, 29, 0, 0, 11, 0, 3, 1, 0, 9, 5,
  0, 6, 4, 0, 6, 19, 0, 24, 1, 0, 6, 8, 0, 12, 4, 0, 0, 1, 0, 9, 2, 0, 36, 4, 0, 15, 5, 0, 3, 1, 0, 6, 1, 0, 51,
  4, 0, 0, 4, 0, 9, 2, 0, 0, 14, 0, 15, 2, 0, 3, 1, 0, 3, 13, 0, 9, 4, 0, 0, 5, 0, 12, 2, 0, 6, 10, 0, 6, 23, 0,
  3, 7, 0, 9, 1, 0, 0, 25, 0, 18, 2, 0, 30, 14, 0, 6, 17, 0, 36, 5, 0]

def exceptions : List Witness := [
  ⟨2, 2, 1, 0, 0, 1⟩,
  ⟨7, 3, 2, 1, 1, 1⟩,
  ⟨14, 4, 3, 0, 2, 1⟩,
  ⟨26, 3, 2, 2, 6, 1⟩,
  ⟨32, 6, 5, 0, 2, 1⟩,
  ⟨74, 9, 8, 0, 2, 1⟩,
  ⟨77, 9, 8, 1, 3, 1⟩,
  ⟨110, 11, 10, 0, 0, 1⟩,
  ⟨119, 11, 10, 3, 3, 1⟩,
  ⟨185, 13, 12, 3, 7, 1⟩,
  ⟨40544609, 6285, 6285, 305, 1412, 0⟩,
  ⟨110879151, 10479, 10479, 70, 1461, 0⟩,
  ⟨11267585, 3279, 3279, 455, 908, 0⟩,
  ⟨13260398, 3554, 3554, 9, 1122, 0⟩,
  ⟨14970323, 3803, 3803, 105, 1002, 0⟩,
  ⟨15497972, 3870, 3870, 241, 992, 0⟩,
  ⟨16311197, 3973, 3973, 291, 984, 0⟩,
  ⟨17950469, 4177, 4177, 195, 984, 0⟩,
  ⟨18386660, 4226, 4226, 612, 825, 0⟩,
  ⟨18977879, 4293, 4293, 406, 965, 0⟩,
  ⟨18983135, 4299, 4299, 538, 845, 0⟩,
  ⟨20145164, 4420, 4420, 240, 1077, 0⟩,
  ⟨20424773, 4461, 4461, 269, 988, 0⟩,
  ⟨21241010, 4542, 4542, 478, 997, 0⟩,
  ⟨22653197, 4705, 4705, 324, 963, 0⟩,
  ⟨22869119, 4725, 4725, 35, 1042, 0⟩,
  ⟨23422592, 4776, 4776, 208, 1087, 0⟩,
  ⟨23783219, 4815, 4815, 335, 1042, 0⟩,
  ⟨23934512, 4836, 4836, 592, 863, 0⟩,
  ⟨24222791, 4865, 4865, 18, 1053, 0⟩,
  ⟨24291635, 4875, 4875, 286, 985, 0⟩,
  ⟨24320492, 4872, 4872, 436, 989, 0⟩,
  ⟨24474968, 4896, 4896, 17, 1004, 0⟩,
  ⟨24495518, 4890, 4890, 406, 1001, 0⟩,
  ⟨25708730, 5014, 5014, 690, 813, 0⟩,
  ⟨25965338, 5040, 5040, 254, 1031, 0⟩,
  ⟨25990535, 5043, 5043, 302, 1013, 0⟩,
  ⟨25991369, 5031, 5031, 431, 1084, 0⟩,
  ⟨26292122, 5076, 5076, 418, 937, 0⟩,
  ⟨26590820, 5106, 5106, 488, 895, 0⟩,
  ⟨26633912, 5112, 5112, 271, 964, 0⟩,
  ⟨26669066, 5112, 5112, 169, 1022, 0⟩,
  ⟨26946974, 5136, 5136, 106, 1061, 0⟩,
  ⟨27120884, 5158, 5158, 471, 900, 0⟩,
  ⟨27973520, 5240, 5240, 471, 900, 0⟩,
  ⟨28276994, 5262, 5262, 565, 926, 0⟩,
  ⟨28306754, 5268, 5268, 719, 770, 0⟩,
  ⟨29080028, 5346, 5346, 25, 1000, 0⟩,
  ⟨29196104, 5356, 5356, 144, 999, 0⟩,
  ⟨29413424, 5370, 5370, 643, 860, 0⟩,
  ⟨29534876, 5382, 5382, 199, 1048, 0⟩,
  ⟨29628107, 5391, 5391, 22, 1063, 0⟩,
  ⟨30050654, 5436, 5436, 229, 974, 0⟩,
  ⟨30159143, 5445, 5445, 101, 1006, 0⟩,
  ⟨30573134, 5478, 5478, 170, 1049, 0⟩,
  ⟨30796127, 5501, 5501, 378, 963, 0⟩,
  ⟨30886007, 5511, 5511, 323, 962, 0⟩,
  ⟨30895967, 5513, 5513, 309, 954, 0⟩,
  ⟨31249565, 5541, 5541, 260, 1013, 0⟩,
  ⟨31346651, 5547, 5547, 194, 1057, 0⟩,
  ⟨31347575, 5551, 5551, 390, 957, 0⟩,
  ⟨31411727, 5547, 5547, 131, 1126, 0⟩,
  ⟨31435754, 5538, 5538, 86, 1235, 0⟩,
  ⟨31546397, 5571, 5571, 272, 973, 0⟩,
  ⟨31624271, 5573, 5573, 102, 1059, 0⟩,
  ⟨31634477, 5573, 5573, 429, 984, 0⟩,
  ⟨31804253, 5595, 5595, 316, 949, 0⟩,
  ⟨31868861, 5599, 5599, 405, 936, 0⟩,
  ⟨31874288, 5592, 5592, 440, 1007, 0⟩,
  ⟨31941467, 5607, 5607, 569, 826, 0⟩,
  ⟨31950377, 5607, 5607, 76, 1009, 0⟩,
  ⟨32488946, 5646, 5646, 5, 1106, 0⟩,
  ⟨32512649, 5649, 5649, 41, 1096, 0⟩,
  ⟨32555852, 5652, 5652, 299, 1064, 0⟩,
  ⟨32651108, 5670, 5670, 376, 929, 0⟩,
  ⟨32680643, 5671, 5671, 234, 993, 0⟩,
  ⟨32930930, 5688, 5688, 62, 1073, 0⟩,
  ⟨33011690, 5698, 5698, 402, 963, 0⟩,
  ⟨33197987, 5709, 5709, 713, 838, 0⟩,
  ⟨33253505, 5703, 5703, 188, 1193, 0⟩,
  ⟨33365738, 5730, 5730, 446, 931, 0⟩,
  ⟨33476660, 5740, 5740, 420, 939, 0⟩,
  ⟨33600185, 5749, 5749, 537, 900, 0⟩,
  ⟨33644378, 5746, 5746, 174, 1107, 0⟩,
  ⟨33752432, 5764, 5764, 492, 903, 0⟩,
  ⟨33758669, 5765, 5765, 192, 1005, 0⟩,
  ⟨33760160, 5762, 5762, 627, 852, 0⟩,
  ⟨33786242, 5760, 5760, 26, 1103, 0⟩,
  ⟨33830759, 5773, 5773, 210, 981, 0⟩,
  ⟨33969626, 5780, 5780, 162, 1047, 0⟩,
  ⟨34124822, 5794, 5794, 177, 1038, 0⟩,
  ⟨34141475, 5799, 5799, 110, 1007, 0⟩,
  ⟨34549100, 5834, 5834, 105, 1008, 0⟩,
  ⟨34573205, 5837, 5837, 552, 837, 0⟩,
  ⟨34589324, 5838, 5838, 119, 1000, 0⟩,
  ⟨34668788, 5844, 5844, 164, 1003, 0⟩,
  ⟨34748735, 5851, 5851, 138, 1005, 0⟩,
  ⟨34785833, 5851, 5851, 84, 1047, 0⟩,
  ⟨34915139, 5865, 5865, 625, 802, 0⟩,
  ⟨35194670, 5880, 5880, 229, 1090, 0⟩,
  ⟨35357528, 5904, 5904, 25, 1000, 0⟩,
  ⟨35366360, 5904, 5904, 185, 992, 0⟩,
  ⟨35416820, 5908, 5908, 93, 1008, 0⟩,
  ⟨35436860, 5910, 5910, 239, 980, 0⟩,
  ⟨35439017, 5907, 5907, 416, 959, 0⟩,
  ⟨35461160, 5904, 5904, 308, 1055, 0⟩,
  ⟨35512484, 5916, 5916, 376, 941, 0⟩,
  ⟨35590112, 5922, 5922, 179, 1004, 0⟩,
  ⟨35590730, 5916, 5916, 670, 857, 0⟩,
  ⟨35819585, 5931, 5931, 65, 1132, 0⟩,
  ⟨35875931, 5939, 5939, 150, 1089, 0⟩,
  ⟨35918699, 5941, 5941, 246, 1089, 0⟩,
  ⟨35934524, 5952, 5952, 640, 779, 0⟩,
  ⟨36154277, 5965, 5965, 237, 1044, 0⟩,
  ⟨36432725, 5975, 5975, 285, 1176, 0⟩,
  ⟨36445148, 5994, 5994, 185, 1000, 0⟩,
  ⟨36518048, 6000, 6000, 289, 976, 0⟩,
  ⟨36621698, 6006, 6006, 251, 1018, 0⟩,
  ⟨36627206, 6000, 6000, 67, 1118, 0⟩,
  ⟨36691925, 6015, 6015, 251, 980, 0⟩,
  ⟨36793418, 6024, 6024, 247, 974, 0⟩,
  ⟨36963518, 6024, 6024, 106, 1157, 0⟩,
  ⟨37049003, 6045, 6045, 161, 994, 0⟩,
  ⟨37081130, 6042, 6042, 718, 797, 0⟩,
  ⟨37510865, 6077, 6077, 513, 948, 0⟩,
  ⟨38031017, 6123, 6123, 16, 1039, 0⟩,
  ⟨38303339, 6141, 6141, 406, 1009, 0⟩,
  ⟨38306903, 6141, 6141, 139, 1082, 0⟩,
  ⟨38445848, 6156, 6156, 220, 1025, 0⟩,
  ⟨38515670, 6158, 6158, 378, 1023, 0⟩,
  ⟨38706476, 6164, 6164, 555, 1056, 0⟩,
  ⟨38751542, 6174, 6174, 658, 913, 0⟩,
  ⟨38841260, 6192, 6192, 157, 988, 0⟩,
  ⟨38847851, 6189, 6189, 194, 1025, 0⟩,
  ⟨38875928, 6192, 6192, 340, 977, 0⟩,
  ⟨39084098, 6204, 6204, 86, 1087, 0⟩,
  ⟨39085100, 6210, 6210, 200, 1001, 0⟩,
  ⟨39086933, 6211, 6211, 69, 1008, 0⟩,
  ⟨39094871, 6209, 6209, 510, 909, 0⟩,
  ⟨39173309, 6201, 6201, 389, 1136, 0⟩,
  ⟨39195989, 6219, 6219, 179, 1004, 0⟩,
  ⟨39209516, 6212, 6212, 468, 1011, 0⟩,
  ⟨39228602, 6222, 6222, 586, 829, 0⟩,
  ⟨39263705, 6225, 6225, 335, 956, 0⟩,
  ⟨39290972, 6222, 6222, 304, 1031, 0⟩,
  ⟨39375242, 6234, 6234, 358, 947, 0⟩,
  ⟨39412583, 6235, 6235, 126, 1029, 0⟩,
  ⟨39515504, 6236, 6236, 264, 1089, 0⟩,
  ⟨39537809, 6239, 6239, 81, 1104, 0⟩,
  ⟨39586814, 6248, 6248, 690, 789, 0⟩,
  ⟨39768629, 6265, 6265, 672, 765, 0⟩,
  ⟨39778673, 6267, 6267, 175, 988, 0⟩,
  ⟨40326314, 6310, 6310, 102, 1005, 0⟩,
  ⟨40410797, 6303, 6303, 541, 1036, 0⟩,
  ⟨40437689, 6319, 6319, 519, 864, 0⟩,
  ⟨40573607, 6317, 6317, 789, 846, 0⟩,
  ⟨40626824, 6328, 6328, 9, 1080, 0⟩,
  ⟨41400293, 6393, 6393, 275, 992, 0⟩,
  ⟨41497250, 6400, 6400, 426, 945, 0⟩,
  ⟨41589590, 6402, 6402, 193, 1082, 0⟩,
  ⟨41616320, 6408, 6408, 97, 1048, 0⟩,
  ⟨41639162, 6400, 6400, 102, 1161, 0⟩,
  ⟨41709308, 6408, 6408, 100, 1133, 0⟩,
  ⟨41714411, 6417, 6417, 169, 1022, 0⟩,
  ⟨41731421, 6417, 6417, 19, 1052, 0⟩,
  ⟨42076319, 6447, 6447, 614, 805, 0⟩,
  ⟨42357389, 6465, 6465, 125, 1052, 0⟩,
  ⟨42407285, 6471, 6471, 608, 835, 0⟩,
  ⟨42417977, 6471, 6471, 628, 833, 0⟩,
  ⟨42575036, 6486, 6486, 409, 920, 0⟩,
  ⟨42639674, 6490, 6490, 243, 990, 0⟩,
  ⟨42668834, 6490, 6490, 162, 1035, 0⟩,
  ⟨42841769, 6489, 6489, 164, 1201, 0⟩,
  ⟨42927710, 6510, 6510, 439, 950, 0⟩,
  ⟨42957275, 6515, 6515, 399, 930, 0⟩,
  ⟨42962540, 6498, 6498, 232, 1193, 0⟩,
  ⟨43123325, 6525, 6525, 499, 920, 0⟩,
  ⟨43154186, 6526, 6526, 330, 1011, 0⟩,
  ⟨43232837, 6533, 6533, 216, 1029, 0⟩,
  ⟨43292534, 6540, 6540, 650, 787, 0⟩,
  ⟨43316348, 6540, 6540, 419, 956, 0⟩,
  ⟨43547360, 6558, 6558, 68, 1037, 0⟩,
  ⟨44039111, 6597, 6597, 106, 1013, 0⟩,
  ⟨44539934, 6636, 6636, 326, 949, 0⟩,
  ⟨44550707, 6633, 6633, 434, 959, 0⟩,
  ⟨44665079, 6645, 6645, 110, 1003, 0⟩,
  ⟨44679821, 6643, 6643, 189, 1032, 0⟩,
  ⟨44887100, 6660, 6660, 251, 1000, 0⟩,
  ⟨44993858, 6670, 6670, 459, 894, 0⟩,
  ⟨45275090, 6684, 6684, 130, 1087, 0⟩,
  ⟨45792437, 6729, 6729, 43, 1012, 0⟩,
  ⟨46040054, 6738, 6738, 670, 911, 0⟩,
  ⟨46157018, 6756, 6756, 158, 1001, 0⟩,
  ⟨46299092, 6758, 6758, 564, 969, 0⟩,
  ⟨46325255, 6769, 6769, 42, 1005, 0⟩,
  ⟨46549787, 6771, 6771, 278, 1153, 0⟩,
  ⟨46616612, 6786, 6786, 128, 1057, 0⟩,
  ⟨46713083, 6785, 6785, 201, 1146, 0⟩,
  ⟨46742567, 6785, 6785, 483, 1086, 0⟩,
  ⟨46808501, 6805, 6805, 237, 972, 0⟩,
  ⟨46808825, 6805, 6805, 60, 999, 0⟩,
  ⟨46835555, 6783, 6783, 97, 1282, 0⟩,
  ⟨46945715, 6813, 6813, 302, 983, 0⟩,
  ⟨47017319, 6813, 6813, 310, 1051, 0⟩,
  ⟨47120351, 6825, 6825, 187, 1022, 0⟩,
  ⟨47185880, 6832, 6832, 57, 1008, 0⟩,
  ⟨47270606, 6832, 6832, 126, 1083, 0⟩,
  ⟨47276276, 6832, 6832, 429, 1008, 0⟩,
  ⟨47297822, 6834, 6834, 242, 1063, 0⟩,
  ⟨47379470, 6840, 6840, 629, 890, 0⟩,
  ⟨47489792, 6852, 6852, 16, 1039, 0⟩,
  ⟨47527214, 6852, 6852, 170, 1061, 0⟩,
  ⟨47922656, 6886, 6886, 36, 1005, 0⟩,
  ⟨47995232, 6888, 6888, 196, 1031, 0⟩,
  ⟨48125966, 6894, 6894, 25, 1094, 0⟩,
  ⟨48174242, 6904, 6904, 462, 897, 0⟩,
  ⟨48211664, 6906, 6906, 244, 989, 0⟩,
  ⟨48300845, 6909, 6909, 227, 1040, 0⟩,
  ⟨48374555, 6915, 6915, 706, 785, 0⟩,
  ⟨48519464, 6924, 6924, 304, 1031, 0⟩,
  ⟨58198215, 7595, 7595, 91, 1010, 0⟩,
  ⟨66838077, 8143, 8143, 589, 844, 0⟩,
  ⟨75375837, 8653, 8653, 539, 844, 0⟩,
  ⟨75966504, 8686, 8686, 416, 931, 0⟩,
  ⟨81598515, 9003, 9003, 57, 1042, 0⟩,
  ⟨82878717, 9071, 9071, 592, 917, 0⟩,
  ⟨82971348, 9080, 9080, 581, 844, 0⟩,
  ⟨84840699, 9181, 9181, 286, 1009, 0⟩,
  ⟨86045958, 9246, 9246, 63, 1054, 0⟩,
  ⟨86136741, 9247, 9247, 172, 1109, 0⟩,
  ⟨87062820, 9302, 9302, 217, 1012, 0⟩,
  ⟨88125651, 9357, 9357, 183, 1054, 0⟩,
  ⟨89638932, 9438, 9438, 216, 1039, 0⟩,
  ⟨94270482, 9680, 9680, 238, 1039, 0⟩,
  ⟨94626090, 9700, 9700, 55, 1034, 0⟩,
  ⟨95899494, 9760, 9760, 10, 1133, 0⟩,
  ⟨96964173, 9821, 9821, 11, 1012, 0⟩,
  ⟨97193325, 9829, 9829, 112, 1075, 0⟩,
  ⟨97410234, 9844, 9844, 199, 986, 0⟩,
  ⟨98746107, 9911, 9911, 7, 1018, 0⟩,
  ⟨99992814, 9974, 9974, 566, 839, 0⟩,
  ⟨102283872, 10088, 10088, 1, 1016, 0⟩,
  ⟨102857214, 10116, 10116, 139, 1014, 0⟩,
  ⟨103257075, 10135, 10135, 526, 895, 0⟩,
  ⟨105713859, 10255, 10255, 415, 962, 0⟩,
  ⟨108154968, 10374, 10374, 147, 1024, 0⟩,
  ⟨108728541, 10403, 10403, 232, 979, 0⟩,
  ⟨111567531, 10537, 10537, 106, 1033, 0⟩,
  ⟨112704975, 10589, 10589, 22, 1075, 0⟩,
  ⟨112735929, 10589, 10589, 431, 1016, 0⟩,
  ⟨113032071, 10607, 10607, 298, 979, 0⟩,
  ⟨113691807, 10633, 10633, 389, 1054, 0⟩,
  ⟨113946831, 10649, 10649, 230, 1019, 0⟩,
  ⟨114490836, 10670, 10670, 367, 1072, 0⟩,
  ⟨116226108, 10750, 10750, 556, 1009, 0⟩,
  ⟨118301181, 10851, 10851, 155, 1044, 0⟩,
  ⟨118313424, 10852, 10852, 295, 1004, 0⟩,
  ⟨118318737, 10847, 10847, 721, 896, 0⟩,
  ⟨118409982, 10858, 10858, 199, 994, 0⟩,
  ⟨119034606, 10886, 10886, 295, 986, 0⟩,
  ⟨119312961, 10895, 10895, 728, 833, 0⟩,
  ⟨119373483, 10901, 10901, 62, 1039, 0⟩,
  ⟨119519244, 10908, 10908, 244, 1005, 0⟩,
  ⟨120062094, 10928, 10928, 790, 811, 0⟩,
  ⟨120613491, 10957, 10957, 122, 1049, 0⟩,
  ⟨120724602, 10962, 10962, 614, 861, 0⟩,
  ⟨121305567, 10989, 10989, 563, 882, 0⟩,
  ⟨121419450, 10996, 10996, 370, 937, 0⟩,
  ⟨122950287, 11059, 11059, 118, 1133, 0⟩,
  ⟨123192144, 11076, 11076, 216, 991, 0⟩,
  ⟨123224022, 11076, 11076, 237, 1018, 0⟩,
  ⟨123294483, 11079, 11079, 177, 1034, 0⟩,
  ⟨124726446, 11142, 11142, 18, 1079, 0⟩,
  ⟨124747236, 11146, 11146, 671, 760, 0⟩,
  ⟨125004801, 11157, 11157, 76, 1023, 0⟩,
  ⟨125165115, 11165, 11165, 310, 959, 0⟩,
  ⟨125190987, 11165, 11165, 130, 1025, 0⟩,
  ⟨125332590, 11170, 11170, 505, 934, 0⟩,
  ⟨125932035, 11195, 11195, 710, 839, 0⟩,
  ⟨126269295, 11213, 11213, 22, 1037, 0⟩,
  ⟨126339750, 11216, 11216, 550, 883, 0⟩,
  ⟨126708195, 11227, 11227, 442, 1063, 0⟩,
  ⟨126779112, 11234, 11234, 533, 932, 0⟩,
  ⟨127057236, 11248, 11248, 64, 1037, 0⟩,
  ⟨128188674, 11298, 11298, 170, 1029, 0⟩,
  ⟨128209695, 11297, 11297, 578, 917, 0⟩,
  ⟨128467260, 11304, 11304, 300, 1133, 0⟩,
  ⟨128490459, 11313, 11313, 375, 934, 0⟩,
  ⟨128783736, 11326, 11326, 664, 755, 0⟩,
  ⟨131013810, 11422, 11422, 133, 1042, 0⟩,
  ⟨131767794, 11456, 11456, 194, 1009, 0⟩,
  ⟨136387101, 11655, 11655, 283, 1008, 0⟩,
  ⟨139061157, 11771, 11771, 643, 772, 0⟩,
  ⟨141328653, 11867, 11867, 77, 1000, 0⟩,
  ⟨142835004, 11928, 11928, 685, 804, 0⟩,
  ⟨143097651, 11939, 11939, 230, 1031, 0⟩,
  ⟨143385015, 11951, 11951, 250, 1027, 0⟩,
  ⟨144292383, 11991, 11991, 206, 987, 0⟩,
  ⟨144590142, 12002, 12002, 146, 1031, 0⟩,
  ⟨150907761, 12261, 12261, 260, 1041, 0⟩,
  ⟨151401870, 12284, 12284, 427, 910, 0⟩,
  ⟨151532847, 12289, 12289, 22, 1013, 0⟩,
  ⟨152369760, 12322, 12322, 28, 1037, 0⟩,
  ⟨152800575, 12341, 12341, 470, 883, 0⟩,
  ⟨153900135, 12385, 12385, 61, 1010, 0⟩,
  ⟨154310853, 12401, 12401, 272, 989, 0⟩,
  ⟨154885119, 12425, 12425, 410, 917, 0⟩,
  ⟨156066915, 12471, 12471, 310, 993, 0⟩,
  ⟨156186342, 12476, 12476, 418, 947, 0⟩,
  ⟨158496573, 12569, 12569, 37, 1016, 0⟩,
  ⟨158707476, 12578, 12578, 28, 1001, 0⟩,
  ⟨159746052, 12618, 12618, 36, 1031, 0⟩,
  ⟨160750440, 12658, 12658, 212, 1003, 0⟩,
  ⟨161487330, 12686, 12686, 475, 938, 0⟩,
  ⟨161602599, 12681, 12681, 131, 1254, 0⟩,
  ⟨161835447, 12701, 12701, 118, 1013, 0⟩,
  ⟨161879106, 12702, 12702, 338, 981, 0⟩,
  ⟨162332559, 12721, 12721, 586, 821, 0⟩,
  ⟨163812345, 12773, 12773, 313, 1108, 0⟩,
  ⟨164165775, 12793, 12793, 62, 1003, 0⟩,
  ⟨164576493, 12807, 12807, 208, 1035, 0⟩,
  ⟨164758290, 12814, 12814, 5, 1058, 0⟩,
  ⟨165944475, 12859, 12859, 658, 865, 0⟩,
  ⟨166557780, 12884, 12884, 740, 757, 0⟩,
  ⟨167231376, 12912, 12912, 72, 1009, 0⟩,
  ⟨167381295, 12917, 12917, 317, 982, 0⟩,
  ⟨167508345, 12919, 12919, 737, 820, 0⟩,
  ⟨167613219, 12925, 12925, 233, 1030, 0⟩,
  ⟨168582957, 12961, 12961, 712, 827, 0⟩,
  ⟨168677898, 12968, 12968, 218, 985, 0⟩,
  ⟨168737496, 12968, 12968, 272, 1031, 0⟩,
  ⟨169799403, 13009, 13009, 26, 1063, 0⟩,
  ⟨169957869, 13017, 13017, 331, 960, 0⟩,
  ⟨170103630, 13022, 13022, 313, 982, 0⟩,
  ⟨170129502, 13024, 13024, 62, 1003, 0⟩,
  ⟨170512038, 13036, 13036, 82, 1069, 0⟩,
  ⟨170876094, 13052, 13052, 334, 965, 0⟩,
  ⟨171429570, 13066, 13066, 523, 1070, 0⟩,
  ⟨171871935, 13085, 13085, 110, 1139, 0⟩,
  ⟨171974730, 13094, 13094, 355, 958, 0⟩,
  ⟨173246385, 13139, 13139, 127, 1100, 0⟩,
  ⟨173417094, 13146, 13146, 426, 1009, 0⟩,
  ⟨173521275, 13153, 13153, 602, 823, 0⟩,
  ⟨174109632, 13176, 13176, 448, 897, 0⟩,
  ⟨174331392, 13182, 13182, 21, 1064, 0⟩,
  ⟨174578100, 13192, 13192, 13, 1048, 0⟩,
  ⟨174638160, 13196, 13196, 217, 980, 0⟩,
  ⟨176272947, 13255, 13255, 191, 1058, 0⟩,
  ⟨176602122, 13268, 13268, 646, 841, 0⟩,
  ⟨176711154, 13274, 13274, 646, 779, 0⟩,
  ⟨176871699, 13279, 13279, 14, 1039, 0⟩,
  ⟨178059501, 13325, 13325, 373, 932, 0⟩,
  ⟨178638618, 13346, 13346, 58, 1021, 0⟩,
  ⟨179420553, 13375, 13375, 464, 919, 0⟩,
  ⟨179635845, 13381, 13381, 488, 965, 0⟩,
  ⟨179936145, 13393, 13393, 488, 943, 0⟩,
  ⟨180346170, 13410, 13410, 355, 954, 0⟩,
  ⟨180631455, 13419, 13419, 195, 1042, 0⟩,
  ⟨181073589, 13437, 13437, 29, 1020, 0⟩,
  ⟨183330459, 13521, 13521, 426, 919, 0⟩,
  ⟨183444573, 13521, 13521, 373, 1056, 0⟩,
  ⟨183952542, 13536, 13536, 117, 1202, 0⟩,
  ⟨184322142, 13556, 13556, 443, 958, 0⟩,
  ⟨184462359, 13563, 13563, 470, 891, 0⟩,
  ⟨185791995, 13605, 13605, 705, 946, 0⟩,
  ⟨186005439, 13619, 13619, 211, 1006, 0⟩,
  ⟨186172914, 13624, 13624, 506, 929, 0⟩,
  ⟨186365337, 13625, 13625, 169, 1192, 0⟩,
  ⟨187087212, 13654, 13654, 328, 1097, 0⟩,
  ⟨187208025, 13661, 13661, 145, 1072, 0⟩,
  ⟨188144499, 13697, 13697, 65, 1034, 0⟩,
  ⟨188992731, 13727, 13727, 71, 1058, 0⟩,
  ⟨189145884, 13734, 13734, 689, 756, 0⟩,
  ⟨189714144, 13752, 13752, 135, 1084, 0⟩,
  ⟨189846969, 13759, 13759, 104, 1031, 0⟩,
  ⟨190457964, 13780, 13780, 373, 1000, 0⟩,
  ⟨190582935, 13787, 13787, 197, 982, 0⟩,
  ⟨190843734, 13792, 13792, 595, 946, 0⟩,
  ⟨191194392, 13808, 13808, 64, 1031, 0⟩,
  ⟨191390511, 13815, 13815, 258, 1003, 0⟩,
  ⟨191632830, 13820, 13820, 194, 1115, 0⟩,
  ⟨191789217, 13827, 13827, 244, 1071, 0⟩,
  ⟨191905410, 13834, 13834, 85, 1022, 0⟩,
  ⟨192573693, 13857, 13857, 208, 1035, 0⟩,
  ⟨193111230, 13878, 13878, 327, 958, 0⟩,
  ⟨193878612, 13902, 13902, 456, 1009, 0⟩,
  ⟨193903098, 13906, 13906, 250, 995, 0⟩,
  ⟨194289792, 13920, 13920, 16, 1023, 0⟩,
  ⟨195540888, 13962, 13962, 580, 933, 0⟩,
  ⟨196222800, 13990, 13990, 124, 995, 0⟩,
  ⟨196322361, 13993, 13993, 80, 1015, 0⟩,
  ⟨196495149, 13997, 13997, 355, 1016, 0⟩,
  ⟨197005428, 14018, 14018, 47, 1000, 0⟩,
  ⟨197006814, 14018, 14018, 505, 866, 0⟩,
  ⟨197062716, 14018, 14018, 128, 1049, 0⟩,
  ⟨197549202, 14036, 14036, 602, 847, 0⟩,
  ⟨197830560, 14042, 14042, 148, 1133, 0⟩,
  ⟨197840262, 14046, 14046, 338, 993, 0⟩,
  ⟨198572070, 14072, 14072, 118, 1043, 0⟩,
  ⟨198974934, 14086, 14086, 506, 929, 0⟩,
  ⟨199032222, 14088, 14088, 706, 789, 0⟩,
  ⟨199381263, 14101, 14101, 19, 1042, 0⟩,
  ⟨199652919, 14107, 14107, 446, 1045, 0⟩,
  ⟨199999881, 14121, 14121, 420, 1009, 0⟩,
  ⟨200157885, 14129, 14129, 533, 880, 0⟩]

end Data
end A271775Prefix

namespace A271775Prefix
namespace Data

def choose231 (r : ℕ) : ℕ := gaps231.getD r 0
def choose81 (r : ℕ) : ℕ := gaps81.getD r 0

def row231 (r : ℕ) : Progression := ⟨231,r,19*(choose231 r)^4⟩
def row81 (r : ℕ) : Progression := ⟨81,r,19*(choose81 r)^4⟩

private def computedRanges : List Progression :=
  ((List.range 231).filter (fun r => (2*r+1)%3 != 2)).map row231 ++
  ((List.range 81).filter (fun r => (2*r+1)%3 == 2)).map row81

def ranges : List Progression := [
  ⟨231, 81, 200564019⟩, ⟨231, 174, 128538819⟩, ⟨231, 75, 128538819⟩, ⟨81, 59, 48640000⟩,
  ⟨231, 84, 43955379⟩, ⟨81, 8, 39617584⟩, ⟨81, 56, 35609059⟩, ⟨231, 228, 31912704⟩,
  ⟨231, 162, 31912704⟩, ⟨231, 102, 31912704⟩, ⟨81, 65, 28511875⟩, ⟨81, 80, 25390384⟩,
  ⟨81, 68, 19922944⟩, ⟨81, 50, 17546899⟩, ⟨231, 222, 15390000⟩, ⟨231, 12, 15390000⟩,
  ⟨231, 130, 13438339⟩, ⟨81, 17, 13438339⟩, ⟨81, 47, 11678464⟩, ⟨81, 74, 8682544⟩,
  ⟨231, 217, 7421875⟩, ⟨81, 71, 7421875⟩, ⟨231, 147, 6303744⟩, ⟨231, 105, 6303744⟩,
  ⟨231, 72, 6303744⟩, ⟨231, 208, 5316979⟩, ⟨81, 77, 5316979⟩, ⟨81, 41, 4450864⟩,
  ⟨231, 36, 3695139⟩, ⟨81, 26, 3040000⟩, ⟨231, 145, 2476099⟩, ⟨231, 124, 2476099⟩,
  ⟨81, 38, 2476099⟩, ⟨231, 219, 1994544⟩, ⟨231, 42, 1994544⟩, ⟨231, 21, 1994544⟩,
  ⟨231, 9, 1994544⟩, ⟨231, 0, 1994544⟩, ⟨231, 226, 1586899⟩, ⟨231, 28, 1586899⟩,
  ⟨81, 2, 1586899⟩, ⟨81, 62, 1245184⟩, ⟨231, 186, 961875⟩, ⟨231, 165, 961875⟩,
  ⟨231, 123, 961875⟩, ⟨231, 120, 961875⟩, ⟨231, 223, 729904⟩, ⟨231, 184, 729904⟩,
  ⟨81, 5, 729904⟩, ⟨231, 193, 542659⟩, ⟨231, 127, 542659⟩, ⟨231, 88, 542659⟩,
  ⟨81, 32, 542659⟩, ⟨231, 201, 393984⟩, ⟨231, 153, 393984⟩, ⟨231, 117, 393984⟩,
  ⟨231, 87, 393984⟩, ⟨231, 69, 393984⟩, ⟨231, 54, 393984⟩, ⟨231, 133, 278179⟩,
  ⟨231, 100, 278179⟩, ⟨81, 35, 278179⟩, ⟨231, 205, 190000⟩, ⟨231, 91, 190000⟩,
  ⟨231, 70, 190000⟩, ⟨231, 58, 190000⟩, ⟨231, 37, 190000⟩, ⟨231, 7, 190000⟩,
  ⟨81, 29, 190000⟩, ⟨231, 213, 124659⟩, ⟨231, 195, 124659⟩, ⟨231, 180, 124659⟩,
  ⟨231, 159, 124659⟩, ⟨231, 138, 124659⟩, ⟨231, 96, 124659⟩, ⟨231, 66, 124659⟩,
  ⟨231, 33, 124659⟩, ⟨231, 27, 124659⟩, ⟨231, 6, 124659⟩, ⟨231, 151, 77824⟩,
  ⟨231, 85, 77824⟩, ⟨231, 67, 77824⟩, ⟨231, 46, 77824⟩, ⟨231, 1, 77824⟩,
  ⟨81, 11, 77824⟩, ⟨231, 211, 45619⟩, ⟨231, 76, 45619⟩, ⟨231, 64, 45619⟩,
  ⟨231, 22, 45619⟩, ⟨231, 13, 45619⟩, ⟨81, 53, 45619⟩, ⟨231, 225, 24624⟩,
  ⟨231, 207, 24624⟩, ⟨231, 204, 24624⟩, ⟨231, 171, 24624⟩, ⟨231, 150, 24624⟩,
  ⟨231, 144, 24624⟩, ⟨231, 141, 24624⟩, ⟨231, 108, 24624⟩, ⟨231, 60, 24624⟩,
  ⟨231, 39, 24624⟩, ⟨231, 18, 24624⟩, ⟨231, 229, 11875⟩, ⟨231, 199, 11875⟩,
  ⟨231, 166, 11875⟩, ⟨231, 139, 11875⟩, ⟨231, 97, 11875⟩, ⟨231, 40, 11875⟩,
  ⟨231, 34, 11875⟩, ⟨81, 14, 11875⟩, ⟨231, 196, 4864⟩, ⟨231, 178, 4864⟩,
  ⟨231, 175, 4864⟩, ⟨231, 163, 4864⟩, ⟨231, 154, 4864⟩, ⟨231, 142, 4864⟩,
  ⟨231, 121, 4864⟩, ⟨231, 112, 4864⟩, ⟨231, 79, 4864⟩, ⟨231, 49, 4864⟩,
  ⟨231, 31, 4864⟩, ⟨231, 16, 4864⟩, ⟨81, 23, 4864⟩, ⟨231, 210, 1539⟩,
  ⟨231, 192, 1539⟩, ⟨231, 189, 1539⟩, ⟨231, 168, 1539⟩, ⟨231, 135, 1539⟩,
  ⟨231, 129, 1539⟩, ⟨231, 126, 1539⟩, ⟨231, 93, 1539⟩, ⟨231, 63, 1539⟩,
  ⟨231, 45, 1539⟩, ⟨231, 30, 1539⟩, ⟨231, 24, 1539⟩, ⟨231, 3, 1539⟩,
  ⟨231, 220, 304⟩, ⟨231, 202, 304⟩, ⟨231, 187, 304⟩, ⟨231, 181, 304⟩,
  ⟨231, 160, 304⟩, ⟨231, 118, 304⟩, ⟨231, 103, 304⟩, ⟨231, 94, 304⟩,
  ⟨231, 82, 304⟩, ⟨231, 61, 304⟩, ⟨231, 55, 304⟩, ⟨231, 52, 304⟩,
  ⟨231, 19, 304⟩, ⟨81, 44, 304⟩, ⟨231, 214, 19⟩, ⟨231, 190, 19⟩,
  ⟨231, 172, 19⟩, ⟨231, 169, 19⟩, ⟨231, 157, 19⟩, ⟨231, 148, 19⟩,
  ⟨231, 136, 19⟩, ⟨231, 115, 19⟩, ⟨231, 109, 19⟩, ⟨231, 106, 19⟩,
  ⟨231, 73, 19⟩, ⟨231, 43, 19⟩, ⟨231, 25, 19⟩, ⟨231, 10, 19⟩,
  ⟨231, 4, 19⟩, ⟨81, 20, 19⟩, ⟨231, 216, 0⟩, ⟨231, 198, 0⟩,
  ⟨231, 183, 0⟩, ⟨231, 177, 0⟩, ⟨231, 156, 0⟩, ⟨231, 132, 0⟩,
  ⟨231, 114, 0⟩, ⟨231, 111, 0⟩, ⟨231, 99, 0⟩, ⟨231, 90, 0⟩,
  ⟨231, 78, 0⟩, ⟨231, 57, 0⟩, ⟨231, 51, 0⟩, ⟨231, 48, 0⟩,
  ⟨231, 15, 0⟩]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem ranges_include : ∀ r ∈ computedRanges, r ∈ ranges := by
  have h : computedRanges.all (fun r => decide (r ∈ ranges)) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem row231_mem {r : ℕ} (hr : r < 231) (hm : (2*r+1)%3 ≠ 2) :
    row231 r ∈ ranges := by
  apply ranges_include
  apply List.mem_append.mpr
  left
  apply List.mem_map.mpr
  exact ⟨r, by simp [hr, hm], rfl⟩

theorem row81_mem {r : ℕ} (hr : r < 81) (hm : (2*r+1)%3 = 2) :
    row81 r ∈ ranges := by
  apply ranges_include
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  exact ⟨r, by simp [hr, hm], rfl⟩

theorem ranges_valid : ∀ r ∈ ranges, r.Valid := by
  have h : ranges.all (fun r => decide r.Valid) = true := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem ranges_sorted :
    ranges.Pairwise (fun a b : Progression => b.stop ≤ a.stop) := by
  decide +kernel

/-- Ranges appear in decreasing order of their endpoints. -/
private def activeRanges (lo : ℕ) : List Progression :=
  ranges.takeWhile (fun r => decide (lo < r.stop))

private theorem active_valid (lo : ℕ) : ∀ r ∈ activeRanges lo, r.Valid :=
  fun r hr => ranges_valid r (List.takeWhile_subset _ hr)

private theorem active_mem {rs : List Progression} (lo : ℕ)
    (hs : rs.Pairwise (fun a b => b.stop ≤ a.stop))
    {r : Progression} (hr : r ∈ rs) (hlo : lo < r.stop) :
    r ∈ rs.takeWhile (fun s => decide (lo < s.stop)) := by
  induction rs with
  | nil => simp at hr
  | cons s rest ih =>
    obtain ⟨hle, hsorted⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [List.takeWhile_cons, if_pos (show decide (lo < r.stop) = true from decide_eq_true hlo)]
      exact List.mem_cons_self ..
    · have hlt : lo < s.stop := hlo.trans_le (hle r hr)
      rw [List.takeWhile_cons, if_pos (show decide (lo < s.stop) = true from decide_eq_true hlt)]
      exact List.mem_cons_of_mem _ (ih hsorted hr)

private theorem target_active {lo i : ℕ} (hlo : lo ≤ i) (h : Target ranges i) :
    Target (activeRanges lo) i := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, active_mem lo ranges_sorted hr (hlo.trans_lt hc.2), hc⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem exceptions_valid : ∀ v ∈ exceptions, v.check = true := by
  have h : exceptions.all (fun v => v.check) = true := by decide +kernel
  exact List.all_eq_true.mp h

theorem target_bound {i : ℕ} (h : Target ranges i) : i < 200564019 := by
  have h' : ranges.all (fun r => decide (r.stop ≤ 200564019)) = true := by decide +kernel
  obtain ⟨r,hr,_,hstop⟩ := h
  exact hstop.trans_le (of_decide_eq_true (List.all_eq_true.mp h' r hr))

def Checked (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → Target ranges i → Good (2*i+1)

/-- Bits of the bounded two-square mask in hexadecimal, low blocks first.
The equality below checks the data against the same square sums used in the proof. -/
private def fullPairBlocks : List ℕ := [
  0x55045005145041040114045440005041541044145101055005544141000445150044101040105444015145005104104041051145044004105045151104544145045501045101500044005140115100500050144045055101145011104045145044500051141144005145401101144504114141105005005505051045045115044104041041544101105045010141101150045101145004505001104145155044544141140544144140000115045100140140044051105505155104444045045105140141040050101445115141401004145104015100141101144505050044505144140440140045440154005141050005105054105505011140101115044405005141144051041441004144400145004141055105001141140505141005505045141044010005541104145541104140041051141444140140545144041104115041544151004405111144045154101104044004145150145141105004405101141400155101044115140540104105140155004144151144541041045541104101504044101041100045441154104145011105445154044144055001105145141105145000041115044500054045041044105045051040104150145001141101540115145044054045501144141145045105105110044401145004505141104040050105445001145541114045141055100444101140444155040504144140444145140005015005041114144105001145501151004140055045104140141540145045444011041444144145144045101004141045505014045505105140004111044441105101441050141145144101541100104541014045005140141444155105404104145101114001141045104544140140545115004001045041145115140041115145540000105444050105140051100545045045404145001544055144445041140141110104141015105140150144440145045105101104544145045400111041140105045104044001545051140100110041505105141504004145105104005541144145105015045404051104544145001405055041004045044401111144141050145045055104105041144045114045501145141540001144444114104100054141041105104505141040145150001541141001544155105045015045141104101041051005145115140044115004504144141044141044405105041501154044505050105541041104544155100005144141440001105441115105041144045044040001505140144445115045505145044504150105044101001441051141041054100141101144101105041404145101104155140544101100501150045144044144445110040105051005104015041140144145401111144445114144041041104501141141145141005504044041444055140045111144141144105041055101445050104501105045545005100040155044400115141041144144100055101505100144545141045105041100501044045005010145101150001545055104445150004140015141404145140504155005044115144041140045005055105145010140140054041500045145140115141445005141540115105105005105101041044444154044005141101504114005545015105100144041141045041541111044041151004104144141440145144005105044505054104141050105004150105545045045105044141440111101445100101540050145144114101144041044405151045145145100044100144441111145501014144145044101141150144041014044405045141544155140001115145400144044545005100545051100444105101401045141140150145404054144541100141045055005540140100505005005405145041504145145045111145040144105045041105105150044100011045501105141440015045540114041440044144105015045141141140541151044105014100104155144045100005441154004145014105445101141444155040105100101544115045445105044101050105141105105140011144144150045541145001544014105005015145500044141101040105105044044545145004501141041545145105444005105140154141001015104444011044045154145105004101404141105404155045140010140144041005541150100145055040504104145440141145041111145441144105104015101540041044105145005501105040044051140541105104541044105045054004401141144444055045401151141540140141444105141105110044105051104544110105141145001104041141144054041441115145541100045004155101104151144505144041504045040144114140041101144441154005000055005001145144441154005004105041045105145444015141141104145504005000545151144545150145505001101544055040041154005101154041044014101141151144544141040105145141004154045405004100141051145145051004544051104141114045101045141544105105445001140440150141145004144505150004141155000501150101444155101045005041145140004145041005105111104440045045500141140144145145001115040501150145145050105444001104505014044141144140540140145445000145041054105104054000545105104105151045505144000445151140405115005140144145045014105101150040544105145001140040144155141445141145541054045044005004505141104545011005000044145104154140441115045141111104045045004444051100544145044405045040144115144005114145501150001105055145141150144500045045504115041444145101045105041544144041105050001505100144504151045105145001544005101441014145541154000145105104441151104044105041445145001500155105045115104501100145140054105041055140045044044501145141145104145045111045540050141144044105404141044445051100505141141544141101404045144140054105141011105005111104005114044500005045540105145404115005541045044005051001144111104545054041105041101140150145545105140440114045144051001441140144105141041104155140540151145045015104041054145105044005040051145501015045504104100504155041005005145501104044145145104141111144444144045545004041144114044441105001041114141045015101540015140545151044105145001044045144400110145541150101541044101144110144005155145505005100444115141044145140401140145101055005545141044545141005505104105004051045045004141541145140105011101005141140444151041501101141504105045540114044140110144144055105545050044045014045501005141504111145005014145144144141045045004145150005540155044505101001100054104445001145041154105041055105504100004445015041140145141544141145405115045141054044141005105544045104544051045104140141541155144041015140401150101545055100144141040501145044105145140100151045405104105501014005145044105441151140544115040005144105444044140440105145501145145005001104445150044145154005005045040144144145141111105541144101045015140504051100145145041401155041104055144445110145500154105044045101145140105441011045405005141444145145404110005141144141100115005445151044105111005445141000544055140044115100540144145145010105044151144504145041505141041001055045444105104501150144501045101501001144101044145101141140544014045445155145140154041145044105505051040104154044505141144444115145044011045041014144100055105144111144040141045504145001540151145505001045541014104145041145545151000145014045001154141544044045445111105445114105000045101545141105105114040105145141444051145001015105541004144141154005040151044145105045444045141144111040405105145500150045005014104545041040505151005504145100141144141041115141141104144404045105544111140041145005505145041540150140441151141540104005145015104144010144541115045405100145004151105440104141541145145105054005541041104505155044005045101544051144105014144040054144141005105405141144545154001501145141404151045041111144544040105145015100145041145540040005501104140544115045445105045000154101144145101505151140545154040144141041100145105445014141041114141141045105540055140040145044504145141541045105005115004441144140545051005505110104545045141105140041140155005445115144441154041144051104145140144104155045405141144004141144445115004101055105144011105541151104145015040405005141540145141145100145501140005105054144041151044445155005505050101104154140441104144545114045141015005444101040505145044101145041444145144444011141141154141105045105105110144500045045544101141444154140044111101541154045005045005145155004445101041405105100545055145045104045440114141105015105445150144540114141105045140504145041044055145540110005145041105545051144145154001501105145540015004045115105540145140145041001501050044545145044105141101044155105405114145141150145140054045540101140405155045104051141544105045445105045045110144145050101444151105045051041104144101540154105445115141441044144144155101045141144405151001501105140144145145441105104540054145045054104501145144541114045005144041545051101445104145101114045545045004545051004145051105504045101544150144041155145101114145005055005104051140545105005501145144544154144441001145541051105145054101145140044441151045105144141404144145544115001541144105105005045545111140141151044505155000144015145044114145501140145045015105441151145404145045505045141104015045444111144541150145140151101545040144141155005541145041444104105445115145100154141145045104505155040145055044405100141505155005445015145141144145440055105145111104545051145504105141104145145401045045541154144145051104545141044541055005105044145540155101405115144041155145144045101445150144505155041505145140540151145144115105541054045145054145145111144545105045405151141544155141445105145505154045145055105545151145545155,
  0x40550015050451414040510450001151445041400411010511055450401451451000054011451010041101454441150051001541011051450015011410045410150440010011415441450040451100411411541450000501051050151440451550445000451404001050454450150055400441445450011001051011044410411451051401400401551050451050444010541051040551014451401004041150401051450441441551414451100041010550451440441051411400001441150454051010415400550411451040454001040451450511441451501405451450055050501404001141014011051451451001000450450044441410011451440450010441411001051004411101415411541040400051011450500401410550451450011404400411450041101415011441051050450055011100445450410444041451011040101400451141445410140441450051054451001004041551444041450015000410414440541440411501411040451054440110441411010414011410454401140010451051451001450411440411051011110045451550405041400001440551040450041450010541440010151415001001405411450451041551015440401454000150411441140441450401011441511415450540051051001415401150410410151044411540050040151010040511445051400450451440404441111004051011044410541051410541045441551445451050050000051415401011410451000001011500454410441015051411441450100055050441001041541450400051415011041450450510011441511400440050411040450451440511444010010454001551051450110051050000445411150055041051404441411445401141411411441441410150055451400040441500445051411011440501040401041005411440450450111040011111041441510415010451411041550414440050441410501451051141055450401441051100051400400415001041454401150440411540011400451055051510405041150005051011410010450050450050455011540415410550010411101044441441411041051011440450454051011411401441040400510055451001045440110451011400055001451044450051454411550411400411005450401440011140454051451005401511041410101014410001451440541445401501445450050040051151411400450444441001055051140011450511041410010455441550000050401411401451414011101041011141410450540054441511401010450041051450414001451444441010454011441051450151000411141444001440414041001411450541014441051011011440414050150054441410444051510411050011405440551450451501450411001451050050054011501445040140011041441445041550440450151001410111401450041051450511041441440444051441014441150414451000045401140411450411015051410045411140451041510004400451050050151451440541451410011055450110410051550055040451411440041400051010054401401441401500041411500005441440411451440011401551454450150414011101441440401010451441404451550455051441004451011454410150041400141050450141055400101001011111454050451415040401414001401454010440441050550041451511045450510015010450411441441044001050051401151450410541045041411405411000441001010415441551401011110411411140051050050455451001041010510455041041404440511410041150415450441050050451001050511405440400404051451001440551050401040455011041411441541044011511444441550000451051415040040414450111404401400451450411044050541441411540445011450401051111050041101055401401405410450041051410041051450444010411411041151054010451041411541051000550015451010444410440054041001404441051454050110440411541401440511015451510041450440050051040015401450410451151401011440050440541400451011445050550455051551400001510450400011455440501011440501045411010455001050450001051410441541010451150450001140451451051005441101444451550015000450400401501040411141414401140410050151010440551400401440445041410411050551414450011455011141041400411010451501045411151441051051414440400410400450015011441041050450014451501041051410450011401044441550410041140415411411450010111054441510005441450011010001411441150015411010444411501001040541005050401441010540451011150005041051444451141401401541001410051051011410010451550444011451414440501044410151441400041411011541051450111444451050451051450411441410450040000455401501041440511051441450005440150411050401415400550444451011410000141444440451005001411441051451405011440001441501450451550045410541451040140050011411405451410054050441455401011014450050415001510451450111045401511405451510041050451411400401414000151454010101450400451455401101440441010455011540410440441440451111051411441050450110041451501450411000445051050410441151054441151014400041410051540045411001001451410454441450014040411410441141051011541451040050005451451041400550405051010005051010454411111405011400055450550051450510040050541045010450411441041454051040405401541401040541054051010440041510441051410451401550054440151440411401450450411055451111404051050455040001415441040451041140441410440450410511011451401045450400411051440414401550450411051044451501441040551005401010415001150011040051405440400454010051051411141450441001051411511001451140444441451405041550410450041015010440451440150004451011445411450054010051410051541014011011054411140450410551015040401405011451014040440405440051044451051451410000011050101010411501441401550454011010050441551440451150015010441401050550051010511045451510445041441011000511455401040051401501051450151450040411445401150411041441005001011414451141441051501450450010015450510050450540450011401405440511440041151440401541410451450011040510445050450445411411415001151040010051441410000451410051055450050004050510450041441415051411044050140455410541005450411054451411000440110441051450411001151450051110414001401451440101015411411045001440055041451001440501454451141045410451451040500054411401440450050050041050014441441014451051451011540010410541441451511401451110450050411411041141444410140055440040450000551050441510415410510455011010401401411444001011455400541041450451051451400005050150011411051414440051414440151001411440410040410054051541440051100414050451005410511450451141455011141045450140040410011401441451415001411415041400444441441445410500451050541051450411001051500411010451404440040450011150054401411401050451045440510040411140441041401415041541051410151401410041411410451455451100444451400415041150411441440414041150054051101441410551014441011045050550051050041404401451054051151440401541010411451004041410440041450055451451004440111444041010055010001450450440011411551441411110454051041011401150414051051401011501440400510041410411444041151011050450411440141454410551011401501050450441045440511405410410455051040054401511040051101054411551041440440051411501045410450415011041004441550004441011451411440440050540451051501445441010451010111014440451010450111451010541440440051054451511451441410405050440015001550410451150445411001051411041054410511401451040445000441411441111414411050455001501410450041015011450041441540441051400404040441444400011451411401445410551055011101440450551455040450414401151044051510455001441401440410041051511041050550410040441451040451050451040454411550451440541015011011445050150001011050405441411001451111011400141441400400455401510444451150054011051415440151010450051444011540041400511040411111454051450004051451011401541054001051415400140450450541055041100405051400441450410411441001440051100415400540051450451051411141041411500411051050404441111450041141414410401455010550014451510445410041050001041011440450450450541054411141450450011050441411445051040411051441415000010054051151041011111410450540015450511440440540451001451404041111454041141455401400410010411450040511445401050445010511401441151014400050051441401401410141015451411414451540450001451415041440450011140411011041440440411051451110044050550051041441011401551450401011454400500441400410041450441445050000445040451405451511414450041045010541451010550045411411005441151050050011415441451404401051050011500450450450005051100441451550055000051440401540450411151451410051411440151050440001005450010055051000411040551444450110455410540051450111441011401445411550444001041410441451044441151410051541451050540015410001441041510415000451015040541450450101455411400411451111050451501444400550401451410001041500044451041455001101011450510055450050041451440400011451015011141454440051050401441015040451054050510404410511045051001411041451010451511440411441451410151040441100444401050050041451015440451410451010404010540441450110054051511045010510410051441405401041405040151410411541451440050415001011041050050414051501401441541050451140015450440011440541055411511455051010414051410400441510400451051055001540451051410044451411405411550045040451405040041454010111440010140040450451055441511401051440015051051015451150000441011045410441055400541011411501401411,
  0x54515504400114014104415110140001414514105410544000510514114004044515014110014414054414110400410004154115410414505110410505100014504004400514404514015414444410514544015114514405500554010100450411500500104514040404100514501410540000404114504114514011014414111500140105100150415010104100510540404004010505010404415114514514500540104014010400014544111114054011414010405510454014114054504404550500500150000514444111104500115414004505410510414004414105100550110514144411114144411504014014414500104500004415114450511110150414500004405514100414410140101414014100410444510104444414504110114110540004404544511010514115004404504510510505114010115004150114514044401414504511514144010410000504500500111104410114404450505110154414000544500114014511414410004510114501014504515404100010504054014104544111500154104410410514010154115010000400104514514410144015414100101514144114414500005500154410500040504404550404514014511514544410500154105000414501410454014014450511004440504510110404500140114104010115404414105410410414114404510100510004514544415400404101510454010004504405100114011110044510504550500514114415104054410004014015410514405500014504010014114504500515514100411510040401500114514414500104500440115114454110104450004510154401500004511414554105414114511500500414014044400104144514014110401104404410504444011000414405410504401514014415104410114114014510114544511514540014414044104410150115004410405510450510110110005500500500514504104410514104110144511010440514504450414400114004510140111104454105104014505100450510104414504400500114410140014514554110114504005404514405104150115110410405404110510114014004014440411500554104014014100410514515000454410400540514514114015414144110014450111404100511110144414114440411500514504000104005414404000514514011414504100110450411514014114404550414104154504514404401110550011400410505110514115014454014500150410110044415504504404114144104014110505000454104104044115104410410010554400504504401004550011514100500500444415010414405004150510500100405504500510410454004410514501410014504110410510404510015514104410514040111500054515414104104510540004104554511404450500114154410110444500500504111010514114400544011104404415504510414510154414104540101510114110014010101010514505510440505504110500410014115414540010414544004414554001100104504114400511100510410504054414114544515410014005404414504400414111104454111504500114500110411514404400514410014100504005510400415110050504100150100504114415514514110110414001414500100404154404114040510100400115400144410514444501104104115010514504410104511014114115504450510514100411404404411410150114414510414500544115110450004104154514514000404510100501414554114014514500100040510414450005104150504504040514500440111004004115010554405510440405014414515404140504404050411514500511514554014000114400510500515100054405504040510004514410510444400114510111404504101510454510104444515100400014404154004414150110400514105010414504104544115100450015504510000414150015010100410004544411014514401510114510104544500504500404100014415014500510110554104404514401410550101114454500504104514114044414514044410510440115004510404510050011514414115500440404500114105410104101414550110414144504110554114014054010414450414400114411004400511110450005410504505010150500010444115500510510514544404114140400514114010504410105510104015114414014104050504410150001514500410414054114010114505014104514014014411404150514510110401504540510504044500010404005510514404014500510004510014514150011104540011504014005414014514110140505104414501504454114114150414100500101410510115414400005100510511100444010004550414514014504514040500504414010014404401100550414100414505114510010400054010514140511414550105014500000410154504014400515104550504410454415114104110504514104410510105400554005014044510500400504114114015414144101514110105404510105510454510100444411400550505414100404410544401004110410014504104100414015004110514104540400504154405510544511104154114400004005510410414004414115500444510514000415414104410114054114000500505500044414504454405100510100110154514104404511014110115414050400110544101100454415500150410514150415404004505500054115014514501110004404014410104404410114514514011500544410514544001414014504510510511000054114504010110110154414400554501510504114004504000100504511114404415100040515114054410110500511104540104404410505010550405100140104504450414414104000514444510414440110410114414110144514114050015004554514414050404104144411510500105404504501400000111514414511500100514510144415504040500114150114404550105410410415114414505410550104510104015414404104410554001010404504010414414100414114400400110500050414014444511014114115110010104110114515114040111504450500504140405514514011114154014014510405104404505104404510100450515500114405110504110410554015404404401500110015110044410504110410400150414504404510110414115010500514410140505100004405404154110504150411104504101504554004410014401510450014404454510104450500014114510500140501404110105410514505110554500110040505414410004514114400514500515500510110404504505000144111110414005404500414414054001514144101514544110410414005100114014104410514504540410104010405010554510510544114014010105414450104114014511504400505414040415514144110514414104404114404500450505110504404500550100514114400010500011114444001414504115500510010004054110400150514504014411404044410514450115010114101500104514010450105404510500510044110510544411514040114410550104100554510114004504010550114110144005414404515404444114414500501410104111014450400504050100514410415504500511114404115114510500110554500114410014400050014504100414114144401504514011414114500014050015104014015404440404014154415500144501414104114014504104510114511010444515104110004510104414514540410404140115400414114110510010110454405504514504114010011514544500500500115014514404410044510514040515504450114110054015110504010510044100410414501410004100104044510510110510404154415510100114014550015404014501510440105004414501104510404514014410014540111004054011510504504400550414110004405504550114504144415410414501014514110410504404514510505000450514104110111514104015514544010414044500004110501400550414110504511004510414400150404404404111404114011010104401100544511114014015104150514414110405004500511114450114014414401110504115514410414400550104510100101504544100114554014410150504010414514004054514514000114004054404510044405504510115414114004510450011114444505104540414414050410414000501504504101514404401400514505110454500504510110414104014514554000110104015414500501414154510104450505000510514404004414104044101510450501414114504400454115104510011004540414114054015110104410110550010414410505500454501110450514000404404114014405004544111000514114004504405510550414110004414504150510504054514414404101114100105410544105500514011014414015504550400014104005114540405414544110014500504000414511110410110000550504510514404504504110410054115014414501510044510014454411500110404514100015100550501414014105014510104510150404110414505404150000510150410504504110514514411004004404410510411104054110504450114110140415514044500514104015404404115110414401114040105504100404514140414510540511500540014414010504110544105510414401404000514414014514114504511404544004004544405500110514110410010504550014114114415114444015510110105414504101010510114114454511400440104504554010404104510514500105500514400510040404114414515000550114404114405414154111504444100400504501110110415104040510504450411100014015404444510114450511410110101500510104014554005504400110510040405504444410110114014400410514100154515010454411104444404500114401510504510404154104414114101510404415514014110404140500104150115404504510414054005014514005110554105114440015414110110400150010514144510104514004414014104510540005104414514500050514110154411110100501414414014414510101410544415014040514500540414014104010114550411504514105410414405014554414100054504100400511014110014010540411514504504004114401400454510014010515504050114104054400114504510510544104410400514510514114110444101404544014410114401504040500510550110404414505500454500014414115000510400510114514000544111410504111014410504510154405114044504114510510504044415500400115010144000414514105410504015014044114104150500014444411414444410514154115504010105000554501114454514100400514510114004500400411414154105014014500504404015114400,
  0x4544041040101040040144051044504110045001044144144015141405040144405115045501115001540141105405114105145054101005044004501051105044114041405145000100144141444105145501140045100145000141150040141055004444104101144140145441000141540014145005055105504045040541101004101141040505155140040110144141004005104045101045150044401145141504005141040154144044011101540144100105041005145110144545105005501141101044054145004004000501111005141015105441041144105154040105045040504144044144115144001150145101045104545040144101150001400154141444115144045015100444000101145001001504151144501140044005101101040055004445015105141114144140115101444141144445155041144045140400104105405011045041144140141010004440155104105015004105044141441005005044105145441040105144054104105140044405155040405145040144050145445101101500050044145051105141141140400110045005141004504105001440101141100041045105045004545051144045105004501045141040140141041104041541114101100015045044151000445104005505155041444051140001001105145154105045005105001110045441155041001105140444040145440111141540054145005004005505101140101051045104044101500045144045110001101144105004005105444155104140145000404045001105154044445110145501150140045005104541041040144114145101140041100005104445115041140140141045040104505050004045155004505140044544055101441115101041040140141055105140011104045104045404045101104145141401104005441144140140050044545101100541051005104114101540005144441111045041154045100045101544000041100151005405100140104155001005114104141050041145150105041151104505105045441144040500141100404105004501100045045011104541000144544104004105040141544144145401015140541014041405045005504110140105104141104004140444141144045141141540144101105055105005050144540045044500145044044110045040015001541105145005044001541141144445100045500145101504004044144114101040154140141005101441111144044144045105145141000155044040105144545140141141055004144050145104115005501045041104115141445001100140110141141040001505141044504155004104041101044115101441015041141154100141001001145115144445050040504105040145145005001104045140110044544051101145051144445000145104040101500150105445000141401154044140015000405151004100055005105105140544141104441004101001055145004044005501150004141115041405140141444155041144001104101004045145014145145041044440140005505004101144144145441104044505110101040055101404140101545145040501045040140141104044101105101154105144155105001100044141115045541100040404054140400111141541004145045010000145054040445151044101145001004011105045100141141010141545015104404141144004055100005141041504105045404045044001014140144045105145051104141054041400104145540104145045110145101150141145045105005151044504001004504041041144145001145005144400114045041051144444111104405051004004155040540045144404114145505114144145001101540111104145041045101140101540010145001015045001140044140144001544101040505105041545105140104110005044115001401050144105054001440145104141111045004145001444145145405005105100054045445040104504151100101154005501045100044144045441144105141104145045054101140150140505144041105004001040155144404101104401015005140051105144140040141115045004001041544110141444115140140000141104044000545010140445151045404144000544055141041114141400104104045015001045141105404145041505140141504154041441004100540110044144155105500001104144114001145045141040105044404114041540110140145041005501155004045055045104041141441105104005015004041144045441055105105000144005144105500101141044045101405155045140054000145001101545140104541111045005104141540101005445115045040141100004005100540041140045055044405145140104151045445011005500000045105050144100151144540105045405154041140051101445005045000144041004050104145140105404155000105005041140114005041011145041114040005105000145151140144144044004040041400155140001111145401104105104054105105054144540005044105005101441044044440001141540044105005051104441151140145051104105144101400044101005154044440154101101001104045151044104151001105145105100155041040110044441101045045015105401011144145044045501141141144014144045104141540110045140040145504041000445151040405151100544141100045004105045154140100055105544101104001005040504145041544045145005015045441004104105141100145150104045054005105140140140054005444105105541044144144055101541141004505145044100101100445051044405111144141010040141004105500150140545114145405045141544011041041145045501150005145044000104141044501041001501001104104104144405105145441011100040041105104050140444145045101141001544041145541111104540050101045044145144050140101104001105105141444150045004010041541104145101055001545110004145140041504145001140150145045114140041154144005015001405040144544155001141105140144145045441115140041000105141011104545044044105050044501144141444010145040111041400104101545004005104111040545100044401145141140151101444045145100110105141005101541101144404115045105045101400045140405115040141145104141040104441140104104055005505104000440115005145115104401154140144045140041141100101144045500150040504011045445005005141044045144054104401051145505015005001105100504104141445001144401150005144045100505151044141054005145041040144054001040104144041104144005055105044154040145145041105144041101145144444010005540144005045055105041101000540105100505001140444144005440115141100104044104045005140151004044151040505045104540015145045100145441145105104011105044051144500154041500144141004150041145005140400110045005005145505001044145054005001045001444111001405111105144150141101005101505111044545051044001141141440040104005015144141144145145144004140101104004145004444005141444105145404004005541050141045040101105011104441014041105144001541041145000114101040154044544041101145140044005155045405145140540011141001111105541044144044054101541010040544104040401145105104111141440104145041054044145055000544101000545151001505044141140104040541115004101114145044055145504150000101041045501140001400155140005115100545040100145011105145140144540151045401104041044141104445001000401044101004115005544041140145050044145044101044045105445110104100114145145000004441155104440155041400145101401140145045105144541100041501011105140010104141104145401145040440155104441045145540144141001045104501111044041155044004041145504004005444015101140154105140044100545101044005055045500105041104141105104010045541100004145051105545050004505001005104155040100155040444115104444154105100051101445140141501045005100105140440140140044115105141040045144050101541010144144111045505101141104140040445105141101140045144015104144111004541054041101045100105154005041005144041114005405014104440101140541055141004145040504050044441051045041014105145045105044140144145054001505005041404144001044111101541145045105055000045141144504141004004101001444055045101104145101154105141014141400041144544111040101045141500105045405101140145010005145045005444151144144014045501104101544115141045115141400044000144104105141111044045145044005140141040154105441011101140110145140045105505004144441011005504105140145141140405114045140054044145005004445141100105055100005040041540155144444010045040140141040015100105141140105114044500145044104141144045105104440055041104014101500141140505111041005044141544044141445105145101154100041041104541051100444145000505041101040150045000115044405154144045054005140151001504105041105004041544015104405100045501144101141051104104150144541150044044100001444145145000105144141000041105041000545014144145151005401005100505041141044115105041044145444010105445141140444044100405105041104145005445141144541100140041015005540041044145144004500141145544101141001105144140055041104005001405011044101114044504141140540151145540015144100144145141055004045011144445145045404150140140114145405105041401154004105041100141101105505014005101044000140144141004015145041150145004100101505040104501145005440004101540151045045014104541010145101044105101101104444004001405141140000151041445105005501054045045051100545151044544104101005100141004144141401155041141104145040005105544051140105145044505040041504115144040000045541141005145044104105150140441145005505005100044015105544105041441140140101014045505040044441155041105155001544004105041014145140010045104011105045011105144015041005041100504111004444110144541140145101054005141051004445140044540145141140114004045105145140014100105045001405104144,
  0x11405050140044051011414441450010451010455010541451410551001051510041451400005000041411411500404411011401001500410440551041441501005051050451051450014001051444041511411000141050450041000450101441411400415050010454440541050441151454010450051010510055451501445000410004050451001400541451040011044411540001450151450451411444400510415001411415001450444450141441001001441400411051410511411041540045010411401401050054451050055401440410051051010041510445451550040451401400440541414000051041011541050400151044041050444441500451040400011001011414051010451011501405410401014051410045450550440011441014440551440440111014401141441040450001441411040050440454051411050041511454401040051400151410450541005410500445441110440051040411401011411451001454000140411450410401441501001451550015051550411400440440010141450411040000050151055000011414451450415011440011401510044040111455410541040450140041440001401411110451051040014401050454440150410401401041050450055441511401051450005011441011010550440051141414010041054440151040401501445440451411011451411040000450451051005411401450450101004450401445451540011001040415441011050011111450400051411450440045051111441451150000041010404040111051450110411011541411000551051050111440441410055001051415440041414001000451451441041450010044451410014410150011051040415000441414041110404411141451441440040051011441041550415451411400000500450441151015410000411450451051401511444011010454040401401441541004450050444011100451410551045041011445051141011050451400041441440411501450010140051040140015401501400411450454041050451441450404410101451000040451400550050410501004410540451051041410001110445440051014410501450000150405451411045011510401051451014440551050010001050451140441410051054041500414041450415050450415041050450050051410411401411441541051440511441441400444400011005441110410051011415001540000450051051051150444451050041051401405011450014410050451400540055010411010450111440451150444041041415041400410411550455411441001400010055411510045450440041010041411401141404400001450410451440440501015051411444040510045010451404401411045441151050000441451450040010411411041451110054051041414440151010450000455051440011450110001411010415451140045040450011440541050411050454000141440411511050401011405441410451001041415400501444411011441411441040450401051401441445410550055050441014001551050441111011011441415050500041450501401400411454010401011000151450450440455411101051040151054401511441040100450040011404041450454051101444410501451450451015050510400010550444000050005041051010441050001401441410010041454051410405050440445051501411001541054440150051451140451010550005451010440051440455041411411441001404041150451011540041051511055450500441410050400451000405401541010411141014410441410040411011450141044010450455001051401451100054450041004410141051450440055450011044411100450011411410041550404451451000011500410440050055450511401041550050050010050441541450011151044010151410410451051441411405441450011050450004441150444001001055010000051050541411451401444010540410051111014441400454441141401051401451440450050411511440411510045011051011040441440410001455401441451411050040450511005401050005050451011040110014401141044001541451440550055450441001051500014001411405441040404451151401001540414410440001051100441441151445001410415400551054440151415000441411410101050450011044411510405041440400401011414001050055401150041010411055451411005410050441041041410401450415050151450011001451040051415411410405040550441051451404400111440451111055040401451040101041011500450450050454000410415400551044451051455011500010001451040451111001051510050450440411440411454411141451410041400440410051041451000410440455011050415441450040411111405401040005010510050451100041400451055050011401440540414041551404410440041000540054411001441051010415001451004400441050401141051410550411450141054451101401401440415051011015041140411011100445411400411450500041440511441051100410011551401441151040050011444440441400050401055011400444451510041001411415041441054450111051410001050410451045051000444450440455401411415441410450010050045401141440450500010051551001051410451000441014411110044051051014411441451000551015400011444451540451050451404040011414451051044400401051050441054401110440041050454051451054400501410450051005010450041410451041440101444050440054050440401041541451001150414400101410400111455410410005041050411050450001441401444451101441450101041410150055450401041411510055051051004441551044041141401411440450050551011000511444041500441401051010440450040451001451411541411400151040400410445441510411010401414051550454050150001411101054050411045410511400411141444011400411041151010041551454001501451400411001011100445441440405050010445400551040050051441411450411410001054051001404001550451041410015440411054051100055011540000450401445051411041450540440000541415001510440441051455400441051440550014450411455010410015051041401441111414040010415410501451451141011001410441051140050001441015441450414440110441011140450450410044050511441051050015050041411411141444441141455411041454400451000001111005451050004011440411441040414441401441411140001450511001050401445411150411051010044400551450440051010001451440050000051451500445411510011041051005440551051050141451411041441410050050410510445041010415050441405000550410441051005451401051450500004010511400401540450010451414401051454011150051401541410411411055040100440411500445440451405401151050050051411400401441000541015410151044011040455011451011451041450041010014401541440440501051441400040440541455001440415401451050411150000001001451440550015440411401041110405041041405041511444451141055410010410010541010010501045451510414051041401041451401001011451011440400450511045051011044051550011010541410441441454001100011450141440450051055440010445051410454001440410041151400441110455411540051050550051451111401010450044410050410441410444441041404011401450010150051411441045441510040050041014450441040441141055410440455450011004401501001401511405051010415041550050450451401410001411440550045050110441051040050011450451041100444450151055000551411440501051051000045410110441011011415441010054400111450401501450440511415451100440450540011040451014401451054051150440450040450050501050051111011040450451010000411401541454041051444000540441000550015011011440050450401051411405000101454451011051011540051450001054401551441450010404051441011401511410451050004401540405040150040451510404011451051040011411401440054400401455401141450050051054041400404050440451051450055441450004411040055401111040400051001451501041411500454011041414441151450050141405411441411000150441400511045410010455050501011440151010441001455001401441440101054450410455441540411011001004040451454410141401011501401440551050410101441451440055001011015441551044410111414400441011450441040040450404451110441001410411440111044410040441411501011400540055040010044411011051041451405441451404011410411010101440450410015440511045450450450011450455401440450451100044410050440400151011451010445050400405041441405041401414451050055000141051450400414411501001450140041041151411440411410450051455010540451040040005410110011400550455010450401440541410411150445011001450451511054441101004051400455041040010041541044451011411410500011040550041451040441041150054051011410051450414041051411011001415040440045051511441040511455010011015440051450451100045411041400400041010450410445001110014051451440041510410401050445411500451410550054441411441040540440011051411401150050451111411401541011440451454451110441451450041050400415040541010440140401441540441010501041411101410411450414041441400440051050051050444411141400051550051451501044410450411041041415401451444410051054411140441450450011450411441011440011040411405451510050051051054000041405410541004011511444451011040001050410401141010051450055011540011410551044401401045051550055040441451441001414410051451401500450050141055440500400411440050051440015441510045450111414011441001450511451001401444410450444050141400441451404401051415000441051050450051010410005450510450051050014040110450410101041401441410451050050451111001441140405441440405040050440440150441401500010410511001010551400441440455011411415440150454411041454000101401450051055011510005401410401051401015400441440450550040411541041400441055411111400440410045040411410041151050041110041011451441450511041401511,
  0x10104054115504500500104454004414440511004400115500500501510500411010410005404150510514044415510414000504144100414010104404514515110454014104540404510004405514000500414554001410114500500544114110554411404110010104050404404100511510414015000410514100150511104414405404010114014140401514100011514554015410014100110504014104450500500440504100104501510504400414510114000510104400514111114004415504410004100144400504540515404154105004414504510110401110404401100510104410544015014100101510440004410514505010144504114450400504110104104014410014114511410054005414504504404154114110454401004540515104154004410004110500500511410504405500450514014514514500550004500014011010544110514454004014504510510504400110054400104450514404000015510444110014454100010514505010404510414044015504410110514104111414444401004010114414150400100554101114410411104550500410010005504500411410554110000514501000504515014440414504100504500550005104540510114414015114004001510444505014404415000100114514140010504554410514514011414110404410140115100410504104010411104144414504104401114504510414114004510504111100404514500450410114110415114040501104454105014010511110444114010050004500514504414154004500444001514404115410514004410114510414010514404510114004140511010044500410554100404514105410514105114454401114440514014014400114104504114540114000100505510450014110450015500410410514114015000444000500414011510504504110540405104054504404150514004144415404014501100110114410510501514004401004454014504510511504144414414540010014140104414410105500450411110454005104510104510154400504400510014510015014514510410544501000004505104104504510110410500404511410014104000014501100454505410044500404550110504014111514504111510140015014114504010150404114444501114050514114144404110144505010510115404404104400444115110004114504550414410054410504400511504114004414014405010500510010050405504110014414010001510404510104544105404104001514544414104410511100400411000014410014440111500504505410514104110554115114014511004440104414010010504100010510510105404104501510400105100454404400144504510114005414144110514540110410404505100550415414014014404410404500154504110440101014454111014150500500414505014014115514440410114040415514504014514110014400110005500150411110444500100150410400104404404100511014150114410504501510504114104450015500100110514110414500054401510414114014514505510140105114000515404450100004154411414544411104014004414114104510500400104550414100450404110104415410544510514414005404514115500110510000404105504104410514054410504504110100504115404410000010154415100404105404410514414140015114500500414444110414544404410004114110050114404450514514050005500544510500444005414414505400154114014044501404100110514500400514140510104050111500010104110414401014414015500450004114114411014510110500550110010504001014454415014054404500450515110014415510044110014044515410414505100500114010544105100550114400144400510044010014114014014410100500554515104004511004504504510154405114100101014450114404510400500500501400454005004150510114100515400444410114404111014504104500410504100404515514500110110110411504040111510104005414014504000550514004454510104450014004544414510500500404510015410500105100514500114054500504050004514110404514440510100050115414414505104544005114454400504410505010154004514544511504404011010110404010154415014110504404510404504054010100504511500510000414114411010454410014400510104144014514110415414140500514510005404510405510504110014454505100540100410104514004044110500514101004544505510454411104010414010550410504154001514004515114040110410114504500504510010010115104510410510500005114544400404114114410010401500154510110454500100410514110054400510514011014104104004414100410540515104444415100150514514000415400504411510040505404510404510514101004514114404500014514004411514144000414454111004014004510050115104450115400404000114140414500500400110454111004514000510154110510404515504510414514140504514500111514544114410444001000150410010054504504100500414114001004540504410404011014504405410150414110450415504510514400450414114500001110004105514010101410414115104404111504540504404144415110050110504540014404414105510400505014450110500150400514114415114504100004154511004504505500504410104150014400410510004114005514044511114400015010504404410410511010454105500044110504114010110104410114154004410500501500504114404444514104450514014114505514104010400554105410414101400144504100054405504010510500010414100444505414450015014510104510400101104404405404110504400554401114404510514554014504014404010100514000450414004140514104114400510154101414104115404114005510054510114404510504140401504150014414500401404014015404404400110550505010400101504100510414150004114544511104544010410514011110114114004044410000554104510014015104104510100554005414514400410544114414050511500100414114150011410140000404110114404504504110444410014444514010410504110100415414400105510554100404500105400114111114054514504150114400454014500444500110144014510500104110154111004444115404510410114144014514544401410054110010410104404404505104014515004550411400014005104504411410554110404000505510044005014454014504010514414010415404540110404014010010514111510554404114404515404540104510154400014440510114114015010504504410150401100414401504450404010014515510100401504110104014444105510414401104400415504410404514110014104540114504454010414414005100510504110054501500410514014544015014504511014510111410114404400044510110040515500150510410044000104410511510414105014504404414010101114404110504540105510104405414144400114110005404504001410454514114550105000010104014114410410504511504504101410004514400544010014014500104050504104114405514400511114050004400500505410510415404050010504540510004104504504540401500150114414510500100454014014410115104050414100040014510504015004414115410114101510044405114410415104140114014540415504144511114454010114514501400510501104010500004510110504114400410540510010454015404114504514510514104054504400410501414044415110044101510414105414104100510504401110500515504400510114054014514500011404440115410414505010514411010454000504544104000144005414500510514540015404114405110144114014450414004100410504054504110500511410144005404410404400554010104414114514540414510044415014104110500450110404410504010014515100054410400540504514514011400500011500554110410504505510154014010414504104010514504140400114410411100510105410414100414110415100014115404540100514140414110540410510154414014400505400514101114054515004550410100104400514504110414154111414410510400014504114404014404110014504140411104044111510404010010510400410550505114000510000110114514010111110504101404444014414150501500100515100440404514450514110050414400444004414114115014504505010550511014044404504110014114004414510540401500514004010510500110544110110410005504510504014144015404014110004444110410414005514000104114050010100450515510014015114404510500450511404510105010150114114044411104540510114054400504140500504104104404110015110454415114404505000150504100010405410504001514544110404104405510410411504014110504540510104010511510444510514540105410154405010504414010054104504110510510104414114544515100014004400510504500114514100444415100540114010550401510004501014450115104514101510400105004450404004050514404150015514154400514444115000514105510540401014410510404510015014054010404144511514554415414004100500550515104500404504000514114014415410504401100500114414100015510140511114444104400554414110114414510440401404550111404404104110054404100404104404400514414154104104504511414000105414044405510154510110410110100100404404044415114500115510414004414510101000504015110454011500450504110114400514144510514000111104414504000454514010054110504100500510104015414544010510114111014404504414104415014004111504540414504010411404404111104554415410114505510104001014450510104540410414144415100540000010044100414510411500150114100010505100514100400150404114404410410514115404504500510540501514014411500140014410050411404404511504444100014504501100514114110414514010550004414010411114544105100450014400010504500554504004050505504450004114410414500140101514400104414414104110554110114000405504110404510114004414110111504154104404414501114514510000444505400500411404110011010144410514544515014114501510044414104550115404500404410050415010504511110414104014414014010554114,
  0x111144445140045501105001544005005441104105541054145044010001044150144440014041144005140400104145404114140541110145141040005440055100145054045501005141445110005000105005540100140505044105505051044041100044504041100144115104441055140141044144100055100105101144405151040004005101540044045401101041140154140044041105101011104145004041101145041140151145544100105400140145044015001144141100405155045004050100144151040445105104045054145040044105441100104045014004101144141440155041401004145101054044141101000144040100105111041544004141144014045001115005141104105044055005144050140545145004404101041005115144005001144101154005040051104140000140540115145101100001444044101044115141501144145105041001544140140144150041404145004540055105040114141040045041141014100041151044144004040405141141000155045445115044501010144044015105505101140141000040401111140500101145445001105144154100041045105045151005145111004105040140144005000445015140101144105101151101045010040404154045000105041040140145405101005441154140145015101504105104545004045005140141501144044445105044041154045505001101401141104504045041404005040504151140045054001041054041104040105140140144540101045004141045100155141004005045500111044144001104545151144105054004105045141104004044541014005101150144044040141540141100045001044105051001404155144005001101540140105141054105144050100540141041104101041004014144440001045441140045104154004544141144541150040545101101144001105000111041101054144105015104005154004040115041405105141404105041440101100540140101405054101144050104145154145501145141140111144441144105440104101141045004405100000105055044100001141544140004045015141040154045001044105505001044444155004100045040100151145101011045540040044044011104144151104440041041105154101144155045445105041445010104144054101545101040105051040105144101144140104444014105501050000141144101401141144100105005445045141544045140045100000501140041141055004440140044540045005504105041045044101441115145500114140004015100544101040145105144004105041404040044445111145141154105100011001141150144041014045505100145404045145044011141540145141105014000105151044401145005405141001000054101045004100441114105045001145444000104101151040105144140400015045400114144144150041145040005145011105504144041501141101544114140041100045500154041144145100105151044141145040544100000540051105000005144041150005100015005045040140401155045104004041540145141404015045541014140444001104541150004144004105101144141540155145001111105001144005044045001105040144501045045105041104044151140401015100541014141040045105440101044545005040404005100144004141145104145101150001105054044445111044105011001501045041104114041041105100544104144145050005100151141445105045401145041044054100441101045540144144145055105141000104001105040145105100404111041444114141040054105104044001105151100440151005005145100445010140045114001140144104005005105004151004444041040501145140504015004405145045540010145141015101545041104041010045101144104540104100444115005040154101045045004500151044145144044505041141140155101005110044001104105101045045501111144044040041000155141104045145444104041545100144105040101541040105544054045005104040040145005441111000041104141104115101041141144005055044441145140504054044045114001140040145144054105141115004445015041004005100105145141044101104001150045440055104504041040401155105105041041544150141441054044100114145001001105440141100405145005505041041400151144044111145401150105045044101045100144101145005505101141004114041544005140140144040004045004145050140544151041001150100504045141045014104540100100105005104445100144140115005500145141400115004041011104400100141045045104405010144141144041501045141104015005444114105540050001145045101104105040544115044101140141441141005445004141101114144141050105540011044145155140500005101540104005005044045540140104105050005041151044545001000105144005140145141445005141441151104144001100145101144405111045005045140544051144441011101040050145105004145505050104145010045401044141540151140040104140101054005145000005145150105445105000005041141104150144441004141141104001041140005404150040545105005105140041440141144005111101400054105141001004145144144040140045505104100405051145044111041540144000545055004101150100505141140105145101140055140045150140501154000144010105400141140144150041505145045504005005444014004041145144145040005540010140045110045500104041140114005404114145541044101044041144105150004141055040401051041104015105040005005541054044040015105145100145445014005004005141104144145405111145141010044105141004540151004141055001140144041140051141005104044441044045104055001044005004501145040505145140540101001440105105541044101040054104541111100444005144005001001544144104405141145101144044044045104540111104041115000505045104140155145000115145041001105001055100504151140101144000504041041144150144145011044540144101101005145145040040441154005505015041444101045404015001045144145101011001405151040145150044104104141404054041004110144040140144141005005004151140544141041505004100100105045445004144101150144105050100445041144141050045104145101505104101445115141040104040504000104000150044444115101505101101144155104041015045140050001041011105141001104404104045504140141140044005405104045001151104045051005440051104045154044105104001040145144541105145041054105040044101400141140145155045401104000544140141045015105404044145105014101541141045504000005005101141100155140445101045401150001005155100405141040541005004145001140144144140401015145100114141045045000501154100004041041504141041445005044405110144141144101545051101105100104501111105501105041044014104044041041540100101105051104444041044145051045005105100504055104045104145141150044040004001400150144104041041101101101500145044045111144541110045145044105144011100144144000401154141404114141405105044544154044145000004400041045504151000101040041440145101404015045141054141141045104404011144000145005400141141544004005005114005501100004005051104405045104541040041101144140100151140041114145041110141104055001145041144100114045504045140444141104444051101141014145101044105141001144105014045005141004004055040400110004501145045145041100141041140441115005104041040044154144505105140501010144041055104544101140405145005104055041140115145444101145104050005144044101045150041100155041501005001404105145040105140541100140005114005105101140445101005505144100444040005041104041540154145145015001445054004104015041104105101545040045441114144101110000444045005545051104045014105501045141504111145001055045140004040045005104105141004541101044500144141040155005044000145041040044101015100545101140441141041501144101540105141101015040101154000044050145005150100144051044405140140540055100444115145005044145144015101141040145004015044505144100040051145441105104501004105141150105401040044445055041041140001544141101445005145100150000104005104141011044101051004405044101104154145041111145541114144044044000104111144544044145505005041140100144445141041041150105144041005105150004541144005004105145440104141440100140500145141101001004444150044145000045501145001500015145004114040440004145105011041544111140444105041500001141104150041444115000541110044045015105501040145145044041101144000104105145045114045040054000005054105400051000041115044504141101544115104400005045141100144141041104104111044405140045400045141145145045405001005440004045505051000541041104505051105100140141040105145400115145041150140044041101104141044500110005405005140444111101045000105441111141041054005141150140144105005004145101444141101445105141541104004101054140144001044445154005101055140144140004041115144541104141045045101144051140005104004404141041544150040045114141501140105144011005144110104441105044145105041044154044444011001041000141005014005405145104505111001500044101144044045405004144140044145500015101445141144144151100500144141404144141444155044441140100140054100045051140141140044101105045144055041405105105100155140004044105400141044444151004005040141504115004541015105140100145041041044545010140441115045504145000144141001005115001405104140105040104140150105045045041005145100400111141001004105440054045144041000105141044500055005141140140104141145444111105501044004144044105501055000105115005504141140540055101044101140401140001144014104445151144001144145505044041140114141440105145541110141041011105540,
  0x14450411401451400414011051015401150444410551010001441000040151011051510404451450444011411441041111054410051451401101440450511045440010444411100451041451005441400055051140400011141450400410015451500001450540410010001415401541000451151450401540450440451000041400055041410055000411405401411440440010051010541411050141045400410445451150400401441411400410404051050055011540050450451044451511001451510005000011411041141410401111011001041444450010051401400404041051450051050401040011044451111410411440041450501011050401405400510455011040454440451044051141411411051011050410041441511001401110054051411005040500455450141054411400400440151450450511441000150015051000410041451054050001445040501451040510055450410051410140041011450414400511014051151441001540401050051050010010005051450404451000014001450040440141451401041040410541051401141004451450451041410014441041444011010445401041441450511055040511045050511011040411405401450400010051444401540411000451015451411441011540405000411405440411450450101055410010050400401015411011445051000445050411001041510415411051455000140401450550405451401440450450440040450010041400054011151041051000450010551045400511410450050441010050404440151400401011045410401041440541041011501440440550455401011010000501414441041415401441440010140050451011404411510051051451011450051440401141051401500455050040014050111445001140410050451011001500010410541444411501451400500041451411040451440045011411450401111444011001401401401410450451005051510045450550001010011405000040055450150051410141451400041414451011440440500445041441011040450450010150004051000041050150045441511014010450450051041411401151054051041454011501411451451015411001044041550015441450005440011414440010051410440411010500051400541441441010014050450411401501014010050455010001415050050000411511045451450044040411400001541054001451445411101050440151014441010405450450451041040455041441404451111411410540011400010041450500441010450011001051414441440400441111445401401010050540051041410045040410455010551015400511050041051454011500450450011050450111015400050410041411414041400014050141445411500001411451045400511441440140411401050405441150410411151454401041410450411051051410441410450005041411411450541040050150441401141441410410014411010044411441045001410005441440450051550050411101041400400005451511000040540401051041410440151454051050054011010451400550011441410444010510451040051411401110445051040050010500411440140414411411445451140450011151015440451404451041010050140000450441041401101404441500005050441410441541450401151050400041440401451050440511400011050415401050005001511444440001051411541051010410051010500045011040451051010404451451444401101411411041450040450055011510440451541045011050011040401050010141405410441051450151044451001404451410015050441450040150414440150444411511050050551010450411004441500045000441011041051454411011000000540401010411455010411041401550045050411414040141050050111051451041440410511001451501450450150455041040411441440010041040451410541401041511005011010041440110450051441415001441404440111450011501411000451044441050405011550454041011405451411050040100054400441441450451010400500405441001000051451005041151404441050044000540451450551040050511445041550010000411451401001444401050451001051451450450010441501401450450445011400015001101441441001415401440000450541010451101405411040415050141400401551050441151004410540451010140055441410440411410411041451005000441410450101401411141450451151054050511441440140405451450415001500444451140054010400051050011011400450041441440410011400010441151440001040445000501405410001015041400445451051041050410414441141050451001051411141451410401055010111440451550445041050011400410450451040415401541441410511041411511040410040411041441005000550454410050054400540051000041415410011405001150440051411405440011454441150054450441001440440054401410051441100454051041015401510400051051451010440410010551044041501045051440055410411401441440414011151015410141050440101045441050404041400444011441405450411404450110051401041015050050050050100401411551445041451000441011450401511404010401001040540051400511441000500451051450041440500450400041445411040451410111054451401441441150011051451411041140015451110401411501411010451004010111441051110044011450010001041450441140054401500401440451001041510415050410005010011405440411054450001400011441051011511055451010045451510050441050414441451404001150440010541440050410004411111441050150450011401401411550450440141450411440415440441015451101005051450454011401400000501454410411055010540041440441045010011045011140414051451441441410010441051410011100451050151051450101441011450014040051411441541441010111454001040450440411451441511401040440454041500401440450444051001055051541011050540011440401405000050441050041414401451414040051411011401050401450050001111044451100445450441014400151410411040445411101441410141010051500044441040411050411001041540450051010001411441011440551050000511440450440051010401014041011400411551455401540411450401045010100041451140440001411444041111000450101455411400410410550055050110040451010454041400410440051041051011455400441040410110005011411045440550441001541410400451404410150450410541400440051014011010451051410441051001005441501414450140015000441051041500051401511005051050444051441400441151054011040055010100051450541001400411445441500050050050011450150044000151440400041454450011014440501405410451451011450405401451040451401045410500010450150041411500041010440054051051015041151454441051415001050411040110055451011404440500441041051401400400411011100455011441451040041414450510400441450004050501405041110410411041445451401451050151010050410440011440415051450011400000054440051415401541411410441045051010445440450055441411411041401050400111410011500441010111051451151440041510015041410005451401440000150444011441441010511050011410044450550051041000400401551414010050454011141011440451015041401445041540410011050045440110454001151051010511050440441014001410441451150450000451404040551000000051445011440451410551401410511445411440005010450401001041454011041444051101440400141010441500015411050401050450005441410404451110015411140040450450011441501400401510415051011414401141450401111405001040451050551044450541445451010040050051001410411450451001451001541041450550004411001045401011415051440015000450004451440440001101450450151055040010441011100451000451454441051050450111441001051451450050041051410005050510045041000411001551045410050401410541051010441455411001000410510440041511410040451454051140041051100001450411005410411055000150451051400404400511440450141414401441441040111011050400445051450450051440401440510014410010055410540401040540045410151001450050450050450011001051410451151455010140455400441041051511401410550055010041411441141010451400051410040440410151005441500005040410054011450451041551014010111445410551041440540050441401444011500051000051414400451455040141011011401040040540055050111441051400454041051015041540450451101455411040451440110040451111410441450005001011401400510410441010440411500450050441054050411441011540410400451004441150040400150411400041400050411015001110440410550445051451415411100050050151010410541055410510011050110444451450411051451410441410454041050455001401440400110050441501045040150441050441450401050044451050444400111411400440005451011001051500055041451004441411011441151014410401441050540011010411404410450054051051410441551014011041041041540451400451045050411455050050015050411400040401414410141400411140410411411045441511040401440055051440001040541044451100450401441050010101051051501445401100004010051410441451454001041414410440045010150051450011444041501450051001015440151450450440450411501411410051055051511404441540005051441051001550410410011405000411011010511050410511441440440444011001404040111404001051455401441411050110405041100405451550041050110411040451050450001441451441411450411004040110050450550054041450415001011440050150455410441041441501054451010044450450400411001411001450040451001410411141411040541001410450405011140045011440405451411450451151001401501041450501054400111441011150450011040014400540010401441015411040041050551001411111444441450004050411040441441414411011414401150450410441044440410404441450011051410005041050041411040450401441051050451041441501405410110451041041004440551450050111415050001041050450050,
  0x4050401100444005504100014110140400514440411004510014014404400110550501010104505404440114404154015514000510414544100414100011010114404114440110100514114404014411114504501100554004400510104010554114504050015500440510104154004404104410410510014404014500410454115104410404500450500510110405010544111114554110410104405010504404004054514104550514400514411510044410104554105410114105510414404114404005504110110414040415414450411414014104014500004504554105014444101104550010110144404514404411000554114014504001100104414104114414400100514514150414104140400414450111010504515500540105114014514404114004514154010010444010414514015014010500510500101504404510500450500014110004410504101510414104404050105510454110114440514504050010014010400414500515504040115410110105110554510110054105104510410000514004514544401514500001110500404500144514014410501404000404414054410104514110110050014400414105410114110014454511400500411004104415504140510100144511404514504510050414114554114500510400104014000400544010504414101014104404010554015100010410504450504400150005510400501514154115410414405500400015414404114104550410104144405100544110414044114404410505400454104014054111114010514410150404100444111414554105010500500000504515110410400504150114114050415514004111414400104114400405010550501114414504400010104514110014514540110114550004410014500504500510004054515000000405014040414410104100504504415000514101510454511104104415404410014514110414410140501000500104414414014110504114000054401504100514504114015510444510104544114404514400110040110410450511404500514500054115100544411400514105010000104000010115114414111114140110504050415010000514100110015404514401110414415114014404504150504514514400414444110004544101414000401510154010100054515400510504500154404514044400114444111410514504410504514014000114504450511510100011514504411104044104404510401500514411110150404104050514110100404414000110400154105000504511100540514114444415504050014504010414004104511100404111004000400510414515410410115404150014114154510014044501414514010014154400400510005100404415410450414110114411100544404410514105414500105500014400114444111500510410414004400504540101504414110514410004510154415010444501404500504014144011010114410510140115014504501114100500004440514100050501510004404114544410510154105014014505010114111014540101504400504504150414514144100510000015410514110400450504104414110400550100514104405014404110414554014414404501500154005500054514100450000504114415504404010000110115010504405510500414014454115514510000414140414414544405514514000414510101100010114014404105004140514400514005410400511504404114510514501110504405014054401400010414500110414400544100514050115000410505500414104110414415400410005114040400404540111014110414010114104100540510004550515104010514104150015514504400514010014410114105500014511114004500504544014410110415410040500404150115014414401010554505100444105104110010414140410104144000110140115414554004410150104104410101500550514414014011010004101410444104410504504410444105110450100504540110514514011110144410014150110104014401410454500014414514100500514104114014414404110104514011404504501100554415114014504504450500404050001414400511010004514400400404510510105010540110500110400110104415004144000514114010414410514400554414114054510004014504110154401504500511000514115014010000500140015104440515104110014500140505500500501410050105004154105510414401104414414410550104514154410404044414510150014014000104410550104114454515404400514110054414010540501414014111414414100100144015114404105104440414000004414114410011504450004410410505104500504110054400504410510414010004114144511414504414414100405500414404110500111404150114514040410014444511510104101414510515500050001114414511004544014014114005514144010514500004004514501510400514100410414100550504414114105014544010100440011010514105510514414110054504410400414504100415104440005114514115414414504100014100014404011100550510514404405104504411504104014504510401100014511014454510004550514400150001100114100414454011414114400500444515100404004004100514510050410500540410504440105010504000500554501014414505404140110500154400114504101114450010404100510410550514104054414400014514110114415510144400514410110410514104510544510504440501004040410114154110114504410104514015010044405010444100000010504514410014004154015010100411500544114400514401510010500100450015404110104114004414514400510010144101514510505410510000114450011104500114514054405510054500014500111004510504504444111010444415400500104404044405004504100400504111410104105510110415010044500504110514504004415414400110114514001010514105110504415010050115500500504514040400510540410514154114014010504400454101404414510000110514410154505410504001410150114004404501410104115114040414114150404514000010504544111500410011014114500400554404104404411104450114514544010114500511404014004504104404400550014100000501504050014114144404110444500500014114414400104514500511010454104404550015504010410414000500504454500414410505100544510114410005100510414014144015114544511100104111410410010110154505104010414100414114504004415110504001510150004014504405400504111514044400500500110414154405414104510514140115004104505100154510010414015500510000500114410410544015404444111414004504410444415110010114104140500400150415514400411114454110510514001410114110004454104500150410410104010504514411414110114400514104504004100104440515100550411510154404500104511414414105404414400110144500010510405104150514500050015100444001114444014410514505400504101004014114404454104104110401510544510514504100404114504400150514404014405504010504114040015000500501514400005404550104500514511104044010104440414114154410514100405510550110014004400110114011110444104004410414410454015404444510510140005110514405510144104014450504500510500004040014100110511510404105404514100414154014104414501004500501100150411504404110114550514004414501000050501114554400100150404510114415514440011500014111410004404410510404110040414004140514004114414510440011014414015410114505410500105400004111504540500510054500114504410410154000414550101000510515110454111010540510414114005504004500410414115014400501510500014114454004504100104110550414504540410410414004110510500000444104100000515004550400014154401500504511504454015410114404514000415004044514104450115104114405410544400114510101410500005510114110014444015504510014510104404514440500500554004404004110100554505010010515404510510004100011410504511414444010014404005500054410114414504504400414510010115104144511510054101010110401000400104014414501510100500514054400414144110114510015000514505110044515104004505500540504114504014014144011110140110414000104410404511014010514500550514504104005404010010114550115000110505404454510010410114004410501014144415410144011514014504404510004000544514000014111000150504500044404504500511414144111414510411000504111100454010404054410414140415500544100110414111010504004010154504014404515404410110514050400504140501510544005404554500100010515104010011500400104014154414500500505114504014404114005110550411014400514104050004504110410510540500504554114104410505000500404110010505504110510010154004514514501414010115400404404510114414110400514504450510414054011104444110514144404400404405410504101114440401500540504410114015104100510014540114000504111500454114000454115100414004504104415414404511114510101404004504110550401510040104404550114404144415414004411114550105010050500510114014010444014010540510404100415510044414404150010400110504500554105014050511104400414500514414104504511404510001514114400110540415114414401504050414114054405104114511114454004004404401110514101004014410404550115400114011510440510114544415404104004410010504100014514400400510514150410510500501404000115000014105510454011114400404000554110504150014514540501004014100414014400010514514500440105400440110400100110514144510510044115410104404100140514114410415414110414414054014104444414400514105414514100400050111014414514104140014004054415004104510414150115500510405510400504014444510500110500510014405014104010004144110414500101510550015114404114100510415404054014410444401114114500410510004510514501004514115404150510010104415504404401510114114014110505500140515104450114104410500510004401514500511404450115414104101410454410400054411500110100114040514504544010404414104010554101410,
  0x51100005101140505054004505001100045151045444101044400014145141054005140140004104115004004145141504011141444155044101144041044041100444040140544154005505004040144154005001111141441105041045055104144151140001145040005105041400114104505101140440104100144050105005110144501051044100015141000140100444111041145140141105041005400151044000141005105045101144154100004010044541144145141115004441050144504041001441145001040055040444000144541150145145015101541001040005144041501105101501004045005105145040154001140045105501150044141051140105045140404115105044045144041144144001054104145110140441114045000144140044105005404001045441111040105040105545000004505055005000104141440045005441110105041104041044045141144140044504115045105001140444151141005115105105050105041000005140101145544044044400041140100115140445101044501150005141150104445051044545155005105000000004104101401115141500110044044005105144045040045105045005101041505015000041110145540104005541005104104041104441005101105101041000150144404154141541004144105045005445101104441050005004144101500045040041114145101114141044015105501111144044115001401145041500054045045115144500040000044011144145041144144100041500114041144011144445104045144154140144014004501141041441105044105140001140155001441015041000114101145104104541110140044144005444105141444001141004005005141044105144041101144150104141041005105044040540154101405005005441054101144005100104141144105155045001144040100141145440151105401154104144000105541151104145010045004105040044105140045001145441004044041055004145110000101101005504044141040140145540011144541114104005051140404041000505045045405105040500145044440115045004044100145055105104110045041144044501001041444154105405115141541144044105054001144141144545150040444101101000045145040100141401150045104010104445005004500155041104041041104155141004015144141110145440045001504040144144154105000145101040111004005011100540040141145045001101151004545005044505101145404055000404005145140050001140015105504110140445155045104044040504001145505005001500140004145040044141041104001055045101041101500104101044015101445104040144055001145140145504144001505044140104051145401004105440014044041110101141000144504101044541141141500140141445100104101054040141055004445051100145054004505041101105154140041105145141004100404011105044111040540111100400140041140055040445140045541054104045011105005140044545151044001104140440155105404100041141045105101041005004151140445051000500145101144055044041104145101104145100005141041011104504145040400044141104055041001005044544140140145051105445150101045110004001101041544005100044110104500014141145101104141141044144145044405100101404055004045015105041044140100015105540014104045041005400101101045144040405110045541044104141054105505140000540051005100144100540104100401115044001144144145055100044000044105051045505105144400111101405115100540041045145054005040111100545105045001141141104144041501105105101010045004054104544141140441054001105050140144110145040114045045114045005045000404151141141145001404141041544110144005011045401014005005045104145110004441044045405104140444045005440005104001144145104045001445155144441150045105145000400040144001105101040054145541005005404011140144114041504105141100115005000145140041140145141044105141051100105140041401005101004114045444111000140145100141045101104101004440145044405141140444145141501014145140114045101001040545001144005155041500100040544151045405110040005144144144000001144151104144051045104044041104011144045004004041050101044155100505041144501055045141140001500151105045115100001044101045004104501010100544011041401144040544115141040105044001144004545055104141101140144104100505040141044154045400145000500114145004055105540001140544101044104145045440045000045101144141105005045045005045110104141155041501104001440154000004115041140044141105014044405151040040145045005114100104051105041014145440140101044015101401141145505055000500104101404141004445101144101040044045045100505051004141154005001145141540111041045104144440144041105044100001115144405100040505100041141111101044004145140014100541051001105001144405044105104140041444044145401015045040150044144001105541151104541044000004104004540155044041101100441155145104050105101041140500005045104145040504001105545005005041014145141040105540151104104110005005051101044141141405101004401014045145000100505151104145115005101040101044044144001114005401104141040155104104150140045144041505040001144111044445100140541110045140014005140144144101055041000105141444100141444011141041150144405055005145011044044111145505141100540005144000040045540140145045015001041050040404105041505105145104110044404000041500051041145051001545000004104154041101045140140115144444011144140110100044045144405140040101141040501041141540145100045115144145010041140005105144001145405141004504044101444141145440105045140140000040150101144140104444055044145104141140144045445115140000104044044045101541140144104111001501105140545050145001015105141040105141050104541010144401004105404145001044145101445105041401154041045054104544100104045115001005005145504044145440110105101015044004001105144151140044041044505101101144145104545101145101144105105050041005100044540015000505145140000044001400104100541044104101050001445041044505151045104144100040055141000114105141044145140000105445111004540044045145001140504154045045111140501150004145015105100011140105045041401144140545114100044101045140150141100005105504050004141154144004041001544045105045054141141104045141004101545111140145114045504140000544141004004115005540144144045001001505151004540041044004140141000055144141001045441104104140051141540141140105141045505055100144100045405005105145040145045050004545051141000111004404141101104114140044101001501104044100055105001111000440111005504045141144154041401105145540014144045050004444045140541005045001045041145141104405010104140100005405045005141050100541110004105105141040145044044155141041004045001050005105151140145141045504144004104011105001104145400055145005000100045041140540151041004140140500105045140115000541044105104001100545011000045154044400155140144004045045015141405104141141005005101111041545140044500041141140015105440014144540140145140110105045100044404011040140005041400145101405115104001154140101051104505144104144005005005040141100155145441115004400044041504015101045141144405045044505105040104140041005140105000054145144054005500141044445105005001045101504154141445005100000155004145005100444151144401151004505041141040151101140015145441114105001055145144110140545041041505051041540114140044001145545114004105054100145000040140154041100101140544004144044014001401144001005001005445110044141151044544145141040010145005000145501144104144005101045041144544100041501144141101115040444115104141050141104005101541001040145144145105145101440104141404050044140010041100040105504150040145055005101041144440015004441014044141100145041044105141111104401115041404145101144105105401104001440114140145050145001101004445114005105154001440144045041014145040144141144041100441041105544105044501144100544050145045110104500004140045154000141150104445101045005041000544154140445005004101154004044014004505155140545115001101045041104104045401105040541010104045000101404140100141141105404141040440011044005150005441040105144045005544110040141141004401105144044141145040105101501145145001055105541140040404051005505005001144004145105010001141004145144051045005150004044155041404044041504141005041100140140140141005055100140040140145050001401144140104105105041105101540144045044145105405141004401054044045100040544044101440011141101154100040044101445115144444015005404045141444145141004115044501110144041051101044051004505005145104004140100015145044105144541154040140055001541101144505044001001140144040000141041014145500054045105044001500151104145111001001005140404114001105115045001104045104051144541150104501145004404055140100114105044015145505114145005045004004141101141100045005141041544141004444001005040150105141041101041150144141110040144105140444105145400011141441144045101015000044044144444040041505001101005115104045004045400150041545014105441141144104045040104144101540155004405105044101110140041041105045051144045054005501140105104010100001115105540015141105001105104051044540105004105145000040151105545000005141114145141015,
  0x451044450511040441500014050451011001001011400011415400001040440451445411411401410440455050050401441001044041010445011441050440151055451400455411450015000011004040451410440041411411400441051411050441111040041510455451401015400151010041141445011041050410551050451150444400410000051411400001140044450040045401400055450551014410401401411141001011441405440101404010551450000540050050050055041110404410510401040010441440511050450111451401150451400441041051101044400000405041451411441050005051050014411501441450001415050500045450140450051540005401440454051141054051541400000411014040411441050040414050440405401101040441051454400401451050501015410411405410050010051440011040511410010151414011140441440511041411011444441450055000440001411041054400140410401141454450141050440111400450051414010010415441111454450100051001001050450440051401101044411410415041011010441551444041051401400011450010500014011411405051410441001440015041451451450141051010440450010041454441410441441100411050400415040540440441150445441101041450150050450110411451400445001011410440101050411041415001141411051451005050500445041550041450410405400441040410111411010400050410411055441001440451450455010410405010451040011150015411441005450510040000111001440050454051440011001011454441050454411501441440151011400410045010550051000051444041400414051111000410101441010441054411410441450450014011000414041541415441051444000440011440551400411511445041110055050111011401440044401051455410141050440111045401011455451450411051010414040541444010011051011140041440440000450111404001510011411051400401551050440111410411001411050550040451141445011010415001451005050151450051001415411140451450041001440511444441540400041411010041450410451440041011501451450041001040501441410540401011451404401151010051050415401451011400450054041500444011450444010000001041150015450011050411501450440140050451000440451450001041550015441450414011110001011541401450501051041500010010550401051441011400551440411141044000441040441441011450411001051110054450051401401501454011040055411401401410540015401451041450050410050050415441451400441011051401440414410411044051111444041541055000451011440441450411551455400140400410151050001010405041450414051040055440050404411040444411540050050141041411101405410150440051041400441051054051150405011041440010450440401511401441500040051411014440511050011141455410041051440101054050511045040440014011450401040401050450151044400501410451511001450411441451540040010411414040011454011151411401040011400450015040550041010140445001011015051450054450010450410440441010511011440110444451511014001401400401410010001450445001441441450511044441411040010010441011011455001501410001140410411511451440410005411011040041440455050400401041101410440150001410501411050141051400511045051050415050551005001411400011041454050540001010501044451410414400550051000441000441441450410011455401041410401041005040500001411540055011050415041550440450100410001441051040551010451101405051440451051011410041551454040140415411441451010550041441000405401511454050051011440051000451441410401501051410001044051101001401540415051451051041540454410150005401410040410410051440410440440540054000401401440051044401011455000500411450410455450410445450100441050411014400511044450041450411101051010440044041111054041150451040400405441410000050100450011141400051051051011411044440410401411441015401541450441011054410140451410151004011451440010010050051041405451410004441010051410541055440401045011511000050051414001051411440551410451401455001041401010551040011501405441000015050450411440501410410041051401441450450510044001400405451010451051410411440011044451111401411541000450540441410400440411440044051050010041551454400150045011441451040040041451411005010510015051011001400051440451010055401141451450151044441400444001510011051411014041050414011110441410101050440051055450550441050540455011400411411151450041150001401540004440451011050100401410441445011401411440501414450011041011140410010540045451110040440440401041441405441401450001150450401151040040410055450511041410510440040441404441540441010050454411040451040410015451011444010400455000051411401500410451151051050140401440141005011001445451150440041440410001411014040041451000500441411141045440411401011150054440450010441141054411051404011001050410541011401411405451410041001450010440551444450011405000540005040511011010401440010551451010040414041510444441511011401440451050450041450511445450050455001411055000111040450140415410541451450110000051410044001440414051451415000550045051051000011101410050451050040401445451400411011551010401050054450151400440400411050041051011011451400510040050400415001451040450150451000400051410111051451501404441050444441051411400441454011050445010540041450010014001041045440510411051441415410451414441141040001401445440101055451400000011510450051410004441510014451411045410040411400550040011510401050150444041441450041541004450011444011510010040411045451411045441550051050011011441441041400101451010140410450051005001510001441050015050450405441401400441101044041441411400511050451501455010440055050051414400151440441051015011501040050100000411411045411010011411401005440441440451141451401500411450001014010551401441550404001441405050450450450150454411001440050510055440110441011400451001440411041010450050011451000141411050051001051010445401540404001411411441440054410111051411541050410550014451110040451540001041041414040440451041150451401041441400510440400511041050540410000541400400111454411011450041541451000441005410401044041500451051051004001550454001051010410041401451440010411511044411100414051010005441541410411051405001540400450501041050100445451050055040451410051401444001050015410001450440050015441111005011411410050441405001411444451511041411541050440051051051401440010150054010410054441151040041110405410441051040010015451411400450410055041040010440540441440140451411140051440140454451010405040550045011041401041040054450050441051501450450141045010010011400110455011451415000150004441141454400401401411410051050500445441050001010411401001051004050051441411540411400451041451011400441150410040411415011011010041150041011540045400411045451111441450451440050041404401451410041011014410501051040541010441510404051450404011441445441501014451041001410451441040141000401410045051150440050451415001051015441000055010500410000450450010110441450410055050500411440501440401150405401040450450411050401511014451450414041410401401110400050101054001541011041541011011401441401150415441050414041050450440041410401040451050410055051111041451400450051450014400540450451101045410040445410041050010111445440441410011050010001510444051401401011441411410500015040411401441500041010411451040141444440050050411511011440041051001100445451510045011401015441511051010141015410441450410111450440111404450450451001151015441040414011051404041541040010511054450111044450040050051441415400010414440141450411040450040450001011411041051540454401411405041510440401151005010441450050101015010510441451050454010050001441101454411051455010440401050040044441401004441511041050441411441441450010550410411140050450550055400010001451450445010450451441511440440111411010401011050151001410500441001450445050001410400551455440040005411401451010410455041401044451000051001450414440010050451141410411141401450051004440500451401150014041041005040140410441150400410501051400551050050011401440440014451051415041051450410011055400540411010450045051500444411140011051011001451441004450151440010141450000411054451001040051511405041401014400450440041150051011400400450110051050110045401050451051401401401541444451151414010500450440541015451411005010500411000411404401411451441051040400501011050001440411501401401150054041441405441151414450050455051040410400011001441400055011140051050451411441440454411011055411040450001141015051411000040440410051450014441400440041110451011440051410451005451041001011150044010041414451141450401001414400401414050001051451510445440010445011010015400150410411401015400501441050410050451411440441050401040451455000440054011051445400511041410451004410011041451000455001441015041111410051141454000440451410440054050110005450410445051110411441101004040101411440541040410151055001001400451500444001441415441411054001110441410441441051011015400411041440500401411441005400451054451110051410440000440,
  0x4500100504110010050100104504410414150014114504401414100010414110504400554511114454410104410514100140501400500511410444015004144400110504515114444014514140110514010404504504414514444115010410505100114105004410114004110414410150410514500501114150014000010404410440515000014510404540404104154411500514501500104110404014104414044011114044514104410415410104410510540501504114115014400105110554414110454115104510000410150010400544111510504015010000411410154514010404001400554500500044015110140511510114100414414405400514115000004001104540004514114411014000110514550010404550005410454500004454511400110404514010411404140114414114110014400104500554414110004510504040414504100405400404410104114004500104405510110111010454114104000110104104401110454400114144104014510401114550400114450405104500105510154004114504511400454001410414004510004414114114415500050100514100411404500511410050114010114515100154001114004014404554110014014401504544510514004014014510000100450114000444514504440114104140114510544000514404111410154104010444410114004105110540414514150414410440515504044014414414405110014514010450005404110510414104014504540110114554101404514001510104510114450015500010504504054015104150510014010105414410504410544015114000401104440010410154005514104400510550504000410005510000511114414514500500400014114405014004500414540111404400101400554415100010504504110414104054410500504011110504101410510504500500415404014104504550410410144515504104001510154010014110400500554504000054514014540514110114014400504514010150114410110500500140514104444411404000114504504414104400111500410015114414005010454005104414514004110104110054401504144500514550014014014100410010011100450114104410511510114405500440500114510410404010005000414510110144515400110504514154410404540101504104015414410514110440400010454501100450510404054014004500510404144105414010405100014404500410514504540014114014404114544500510500005414104501410510111114440114014500114504144410504044504514510101400514500500454100014414111100550404414510404004104111504054100010500505410154001110010414504050514504004415410044011010540014000414505010514104114444001504510511414044000414504411110004000404510505000554511014010515100550114500004400510504411014454110000114411100414100014414414104054104500100405504440510414414115014400001500554504514004401400510110404140400510144511114514011404144104510150515100450515410450510114150411100100105500414115404414404110004100110044514500550404500040014110540400504150115114514505010444410010414104004410414004144014010414511514144115404504404500154510000400515400110415110054015004504510410440510404500505410114115114544000504440410114000415410144500414050110404110504410444110114404515000054000514114010400144110110514101410500005510140015404014510004100500404140105110440510504414004410554501110500405004414111504510500500004011510544410010144104014500105400150514114414505004510104410454005114044511400004105514404500510500515000444414000140514514150004514414001414414114014014505100110405114010500404540110400050015114504410414554005414114104100040505100444515504010510114114000110444401504510015010404110110450111014400114404104014510154414414500411004454104414414500010154514510040500000010514010114111500140410504140011410500005110114414104050515104050504114014014114440101510510105414400505410554115104410411000140104114554410514000410500550004404504504110414011004454515004140500500114415010510010514404111404104504504444414014010515504500415404150014100044501004500115410510404510514104014554400500410010514044410514404001014154010414410515500504404104454514100550000510114404414000500410044114010504501510140010510050015500110510114110114000044411110444111004554404410140511104400005400150104104054411414404505010410014404114100110544514004044514400050514104000414410004501510504111014410001500040500014444110404550014510100404504550500504410111414014000510514515110014104004100114414150005400544501510504514404514501100014114114410110504500514500000405010540410510144105410400114410554014004444111504104500504154410114044510510110110004414500510414115110410011100450504100000505404404111414050115410440505110414015010040514414450514100114011414040104010414015410114005400404405000400111504010510400144414114144411410544104514100500100154505000010415100510514410154404010014111110510014414504101404500515110054404504110114404110411104404101504044505004414500500440104110514515004440100404014410514540511014014015410114410510450515004014511500054404104014414114504101504510004404510105000500111514444411104510414504114505514040500504154104414014504100444004000414504514500414000054411110104501414404004414104404110054100110010015504440114514410401110504110400554100514514401410500015010044500004540510414140414104100010114550004004514505504404501100454405500410111514110400414104111510000511010504504510144015104010014404450114504154005004404010110144110000104401000504511014450114504550410104100014014400001414050114400110105100544104414454405500550414500050504514404101414404104000540501010544515114400001514100014514100405404504105504050110010514000510110501114454105404410110514114411404504400410454015114110104410150514014040411500410114110040404510540100114414005414114004104554410110444511500450404114144410510500500404554115010400005000104515100154100504510510010154015504040410014004115414014410400150514004400415104510010514050014114540001500554005014104500510444105414404011504500410410054414114004510414500114000550505500454114010450514110010500010114405410044111514504011000114405510110404014044014104500114000514414514444111010510105114514101500114014014410111004410510414044011504554000404154100010510405504504515114044511104050505010010405414004500404554500410514401110544114000154414000110110114150404504540510114114004014514504110450505014404505404444110104004001510404501110450011004104100410410515400404014104440514004150015010444510414514115410114004500550400110444501500410410500150414510104101104154001414400404110514511100410505100510104404544000510004511500400114514410404410044114114050014504540514410014401514440411110554005414500504014414010114010510504040514114054410414040410104110515404514404500000405114504005100140404504044415404100011414140100014500115510410411100054114400550114414114014114044500000140010400404104100514514010054115004500504510144515404544010410114110414440404500054515114404105014510404110144405114100515014444001410500100510404405014454414500140004400450011104544110514050114004514505410514500010404511504510004500154410400144401104114015410010504514500511104404400504400415114104415510504001514104014000514005410550100114150110504450004514100014100440010400054101404410115100510514110410105500414514014044004110444511414504014410104401110100015514410115504550110514054411110404111500414104410414005410010404104050511014440114414110415504144400504540114400400404510454504114044114100000504514514010410144101510000101504504400510154005014044414400140514504150405414404511110154115400510501110514411014454014504540511004100415100544010504154504010014501000454510004410111104400504510140004500500500014054115000414010510144405100404400504054510410050414104104510110414110414414101400454505404414514400510010110010401504144501104454105010110104110540514104410505500400510114154000410044405514114115414414105510550411000404514504540010114144404114540411400444114404014505010004511000414500500110504400010005514504510504444015014110401114154114014010111104110015514014404114040400410114501414010504410550105100054510400140410510104411504504110400550115004114115400010411114454104500414404104104411504540110504154011404504105510510410410050410104110504500154400404440510114444105010104104010500414014404014410550110510154004514504015510050110010400105500410415014440510004550500504104005114504011414500011514514101500540504114414411004050500504150414104400401014414115014110504500554005014410010400550414114044411514440111110114414404104504000110515104540411104410114114104415410544500510000105014414010500554110004444105104510404414010404114040410504414101010414504110114415500050105400410404414114101414500511014440114000154005400104104110414010500550100404004405110540110510154100414400405010154111004054410504500510004544414500144400514500111504504,
  0x45105004001440051144140145040504105140100151044445015104540011145101041105440001104144114045001140141540105004401115105141104101144005105405041040005051040005001101044114000401011141105144145101055105044100144441044004504045040104105045404105141540150140045110104505141000505005045044040101100051145445114140001004145140041001140044040405141005504141140404111040041111105140040145145054001140051144405001141404105141544111005445144001101154045144050004444101104541150004101045040000144140441011005541105145045005004104150040140041041101105000544154100141110145441044004145015141105140144101141041500114141104150144444111041545144105000055005144140040144051004505140141144045141001114141001154145145005105041151100144155040000144100500055040440104044500140105045051105005054100140154041405144001005105100440100140540154040105005104405100044045115040001041140540055005405051105140054105140041100144011104445055005104000141540145144005101005541144040105001005145110004445105004005140141540055040104104044040154141100055141445141140505114044005055040140141104000114105500044145105040004441100145145101044405100101544000041045105144400044044041045104541151144540141001541005000040000101041105105400114100005054105145044140405005045504145001540105144401010041041114101145004001544050040040150145505101141444054040004155100401044105105055101145141144140141045101045105040001145005104104140155004001055000001141144544014040105005141004111045140101144140010041104040005144051144044144045500040101144011100004115001544154140004005105105011041404145040505141100044115105401004145140004145140011105544010140444115001044100101544140141401014041541144044041040005105014104140055041105144141101055000045005044141140144404014101005101004501145045501041040144151041404051140441050045101014104440141040545100005005100104404144101444114045101150000145055100505150040101045004105005101104150045445114141001104101040015045140141140540144004500105001104055044441001145005104105141051100145000005401151045100005040444155105444115141041140140104145004504150144144051041045144101004111045045004144501010045100011105001151100144041041505101041405154005444001144501150045104055105405051040145154100100101140400101141441140100540114001145045104404041044005155004400044105540045101044015145101104141100015005045111044044141045105144101140144145505111045041150004045050001500140104545015040401154100540105044044100141041150045100004101545141101101144045004005040444150104044010105541004041041004001141051144541155005045045040140015001005005101500054005145051000545141044505151004101045141004014045401111145141110144441041005540151104004140005004045000544104140045001145541040105145054101145051100501104005504000105404111144444101041041145140005055001100150104444111005005105101540044145100114145100054144005005105540041044144114041501044140404140041004114004045140145041045104541051105144144045100144101144115004045105000140114041041155005505101044105015044540041100404101101445015041140014045005015104541005044045150040404044140505141100005115045141140145445051105141050100404054144101044101140154101441101100401054141044004101501000144404055041105145100040001100004115105040100145105040105141050144501015045401045041440114001144005144541150001101015140145141004141044005405055141000144105441100144441114144044045101544051140545041044004104001540145044401111140141140105040045104144110044101055005545105001004141044005011140541144144101041004401154104500141040505145101141045100400110041041054141105015101445100144544105041005041141004144045440104004041010041144054101545050104144154041501101105544144145044104044400145141001041105105151004441155044504040140140155104445005045041114005101041105405101144445154040000110141404005041404115004044144144144001101145111000145054045105105040400105045001001141401154140100151101000140144501144041504041140404111040045101101440050001145044104541145104545011045001141101444045140445000141401114040541045104105051104105110145505005040100054104041154041540100045005051105444050140145100005104041045144051044041110045540155104145055004101140000504145041105105141044140140044111101041044044005044045444111140145151005500105101540001044045010045501044101105015004044141145144140041105144041100041041405005000501010105144014005544141100145050044141145141144104145444115104100114100045004005441151040544110040501141141540055105001005101141104101541010005045100144005005105104144041444141105000005004441054140105004104544051100101054040001104144500144144441110145001145041140045100445001140004051041505105140440040145105110000501004145044054144501111044044005005405155041140055041404105000101050145045051100044141141401145005504044101140104041441111044040144101001011105504101100145145004500041040404154044440110145541140000105011101145144144540155000404005140001151005004105145041044144404055001545141004541010140104141101500040044044014145141010045145005105441111144500144001504144145504155001005114004441100005105014101045010144005140041001105141044005105505101145500040041140045141104150044040151040105100141540105141405005004105050104001044005504111145005115044400105001540011145005101040540044100141111105044111104045044005105144141004111041041114045440114045000015101545041044501054001105141141044101145441010105001014105144050005101151104040005144404144041140155040445144144100044040045041004005051100544045005001145140104114145441104104540015141044010101444041140540101041104104041104155140144101045100154104145001140044110100541155044405105040044015144044115041505144040105054005141051040044041041405144101544054145045104104040044044001114100445040100501141001145041001104105005445015040541150141105004104500001104045150044401040040505015045044115101100040140144005105105050044545044044500001140104145005445051105101140141001055105545040000444114005504141040540045141401114004101115104140051005444141104005015045100144141540101104544115041401144145104055105145000104501145045505151140000150005441101105405050045041051101140100145441005040005145100544154000045105141000104045105101104445110140501141001540044041104054144000014105441100145145044105044051100504144000505044000145045144405100104441114045141040100141140144541111101105100141044045145404155141101144040101004005544041004144051045001005100544011045045004145140141100144010005440041040540001041501141141104155044505004141501100144145054004145040144001010045501045141400105005441010105004154041145045101505010044140115040404141140444150104044110005141144045141151005140111104405055045540041001144145144045101045101050144044041101504005000145055044101040041440010105445105145040054105540001100445101140101151044505144140444155100045110000541014100044014005041151004505004000005144045140115141441101145500114004145015104001151140044054004005005101544004144401015045140104005005041045504050100144145005400045001144151104045110145545144000141055105144110041041105045405100040000151041044011141540144145100151005541041104545041045405101100504045141005110105041104004144011004400145044140104004105044001501155041441111144540040141545004105005041040104145145501105100140101145440145045440054041045004101100000044141141000105141145544014105405015045140050041140045100505111044101104041400045100544145141105111005441114144005051000145041044440004041000150140500055145445005040041114100140045001405151045101054045104144140404140045444111101541054005005140000000050040144015044044045000044151101041004044401144005041004105104111044445145005100005141140014145441104141141110145044054104444100000444044045505145000040105104044141141141050104141045104105050104000155044404001101444154041400015140500101105101045001145001144545110005405141100044051145144100045541144001145014041400141000504154041005105140504145044444115000105150141044045005501050145140114040501105141504114105044011145541004101044001104001101044045001044101140141544151100045004045441154100040000105140014140404114040104140141045141145005115105101114044544041104140151004004015100105140141400055041045115145401004001144051101545100144505104040505045044140140005041105105501055100144054004401041144141114005401141041500145140545105145001044004140014140545151040144055001104004141100041145041011144404104145041051105004150041505001005405105040104144140441000044140154105,
  0x41411410051004040510450410510004040410014441151050450011450000501441011541010451101405040450445440040005041411444050010015411500441050511011411441444400510450041400415401451054001151450000141451440450005050511000011110405051010004001511450411440045400441011450140040041101045400050404051441401400151404441051051010140010450011015051410445451140011010411011040441445411010451400041450040410451040411001450410055051040414440151044051110054411401051410051051440501014410150400050040000441140450440001415011041011450550045411411404401000411441450015440140450041140440001541441410000054411541440440510005050410415050450050441141445010441405450501041410401401050001450011051014040141444451050414411441010440441050051110405450510441051011055040051040450150401411541411400400055401110400401010015000451401400451411041151404410401001410500454411111044040440050001441400401011054041151054441540041440411015451000455001440454011411405441411404441140051410140451410440001411501441051140014000040400440111450451010010011440451040051041450411440411110045040410401451541414410051004011000054450051045441410404440041440041440015441440044451511011011541050450011011441401045411550440041051410401411450000141414400001441010550051401110445051400445010051410040151451051041445401101051010141454051401404441550011001550014001440410411050405411500441040401011450101450451140415011051415440050410411051440001441011441411051050110405450050014441410411041500054450140400411441001410510045411051404411550440041451014450410044051140450410541044010110055001501001051451010010441405401411014450101414400440451400150011451001045441510054051001441441110454451010054010550051450140051010411005451040040041451411441111414011040450011000050050001004401511440440450051010401411400541410410151445410040000050101001051500415450050050040440415001551044450010455011501041440500045011400441000550440450051410041451444440110414411441440040051054040550041050410454011010015450411450050101004411441415450551044441510444040051001040410010041550410411451440401501441410501050050000441011540445011451415000051404400111451001051040050451055011100441451050445051411011400101054450101411410040441400040051451110004051540411001111400441051044051050414451501401040510055441400045410500050001401011001540450040151451410100011441041005451411445051540415011051000401410400401150015410141010410101011410550045440040440010451404040551414051051045011100450010540045440511440410151051040440411040000444441401011410101450010401055041510001410440415051450045401541450011101415401411041450151010451501444411450050051050410441000414401051011400441050010550404440001440451110445051451011440411450441040451011400051450110004441101051041110415050440405400140404451051441411001450411550011040011441451140400401441400441141454451010005400501411440041014051450441440410041011041014410450044440150051000501054400051055411111404411541445051401001041401450010550051001140401410411041450511045000450455011401040400441054411011454411411451440510000441001401001550400051410405441411055450150045400500411450041440410510400441550054051501415041400410040050455001440451050141041440011015050450045010051011401441054411011414011040040450551044441410444041440051050000415041051404051110400411540011450150040041510041011510451041051414400501410041150405401040451040110041051111445450401414011411011440541000410441415411540410010041055411400045041500410001041441041550040450141040410411011050441015410411441411140445000440404401151440051111454400141401440001051011510005451440405041511411440400014050041051441501450450540011000010440051450450001450014401450444051040045411541451410401005441511001400140450410441415401151450410000414400401011440501001440451445040400454050451001411501400001151004010141440440541051411411044450110414011411415001451414400041041401540410440511045440111441441140011050450000041500454010000055011050450410040011041411000040450455040050401441511405051041011401541010050451451050401444410550441001150004400551454011051411450001411000040005411000444411510455051441000400541440450100411011001051011051040450110401441010001451001011040550054401040044011501040450551045410410041041540051000041415410411054451141444401441405410011015010000441450511005051410414401550010450440051411041011010551005451011440450050054000051441041440404050040051011541441040511055440411041410550411051010415401450454040011040411501451400141405041410041011510051041450004441110010411111000450001441450501050011501444051140015011010411400501414440011444011540441050151040441010045441450050410411401441440054410111411011041450410450001441451004411550405050400405410541040451110404011040055050551010051501441411010454040041410041151414440451010011041000050040055441510005441100451040441055040450450440000414411551450450041014051111441000540411041051000041140401040051041010401411410451015441500000411400054010510401441151440451041411400501401450441054441410055051100445051400015441001050440100411401501441001511010440111440451550455040410411040451454010150050000440441000551041400141004000050051041440001411411450451041414410141404440540015010011005041550451011050404441111444411550051000041440050041055011510441411110014000051454441551400051041414010511051410151040411401441451400054000400011041441441411040055411540050450451054041111404440400051041550401440451404441011055051140051450410011011101040401410004041051404400510050441051055411440451041510041410501005451000445051450001440541050411051445400041011450100004051451444401100414000411411050400454011151401401101051040041014450011440450440404010051400441051414440101455401401411450411011001110445050540004050001411440550414450040440411441041410551051450010044051450051041451005400150454040010041410541441050411415451111044450440040051000405001540040400111450051440450440101011051400415041400415051051001001410010450040054410401451011141045411511401411150450041451405401041014450041400011140451410410044451501440051140015051451011411100450401050055011040454400510010401500405401451451001410010441541004051511455000140041000450051441401405400550445050011454401051014001040401010411011050500054051500441441510455051041015000051401411001405411441401450111440451100444011440411051001410040110054051011445401100051410051014000001055450140011010410415440011440441141441001141410051450055050110045051540444011411415441541000000141051411500410410501011001551444450050451001050415050410450051000414400140441450101051451411045050511410010440414400441454401110054410541001440451054051411401001450440041411041041411450051151045010411000050500045401500405441040454051050411440151411451050445010440451410401045041401445400510051050550400401441054011051451440141011450550045041010000010050454011410414040451040011111014011041450440541011050401445011400455411051400401441054001011015411101011050450004041010441411510041041041004440510410441140401411541051050041050410511440041551414051411405000110410401110454410401041440451050050511440410040454011010455440140454441010415000550411050451044051010401411450401051001005441451011001151440400501450000451444451111000011100045040051405441451040010050445441041400410101055411411015050400050050441010400550414010141054411100441441401005401411045051550451440051404401450000050151051410140451400441045401101440451140410040400015051051414451011055011040455440540041450511445410550050050411010400541054011450414011041040450551050000000404451450401011440455441111444410111410400540001050011051000401445401150455050411410441001450041151410001041451050550451451001005441410040051550015400150440410041451400041450440141010050501455441540051011441411040010010411111440400501411451041014450400041051410451411441415401141440041110405401401000050410055010550404440440445011411410051410044440011450001440451010410004411011044041550454041451411400441450011140450011400401050001055411500441440150451050440005400111040041101414001011000440111001450511440051110044051050001040511454410051055410141041400441055401411045050040410050150011440451410450010451050540410050441055411100411451110045050411411400141410401140445401141400051511040441510400011040041051050411401540444040011455410540011010550051411141445011010450001001414411041454441051005410040054440450044041411001451501415000451004040550440451540454401040,
  0x15404014401100414504010050501504510514000154010110104510414504005014514004000144514010410504400550014114054405414444411510504104504000505410500111014004510404540110110104011404144510514010105004514401414454114000044404100110501410154401014144010504514511400404504110554400114150010004400114510114401114400511104450005410414501110514115014454004104454414504044404114544410410050004010500501100554115404440101004510414500100104010504400414414100414154100500544511114010405504500414104150011104404505414454114004510405510440105110404504504550110114414010514504010014054010414114500400550014104400105500450510014154410510050501514014110414110005510504511014410401100140410414100014410140010504554404010004504000510511004140504104510104000014004014440510104444011404514015000154504114040115000110514414044414114100511510114105014010504410140404414454010400100410114154405504004400114550111404540404500510515114450510410040404404100405404540100510514111004104105510044405100054114500510104504144400010444510010444111510500104410414415014414115100140400114040001514114410510150104004514504004114115104414410104550515100114401514504511010000015014000501500504514104440411504010504504010014504540110014400011410414515410504500114414411004014114404144011114144511410554010414114100400510505500044100504410104104004415500444500004514100014144005510550500014000405414500414114154014110440411114504104414014400110154114000410501100400514404054005114504511400544014510104401510110410114010410404450014404000405114404410410150001014404505004554114110454111504100114114050404504544110510550514404410100110414115014514514500140004400110405500000001410554110410104411010414411014014114504540514500110411100400411100554115400110401500414400014454105004550000514114514514000011104110104414140504000550505104414111110400110504144404510100501010454100404504501510104115104450415004040504514110005500504410114054101114514105100410400110410504000510014100144411014044511504514010404110504510110405104450515504140510004050411400104101510104114400510101510014410010540114404450414414150414414540500100100115414414114110540110110454514404414114000010010504544011510044104000514404110154414414400405500100404110000404014500411410544104414514104000550010110054410510540504110104401104004500404450115004514501410044510014054511400450500510104414404444011410114010504404405510414515114000004500550114500050014504404100104554014400100105114010101004454011500550510500100015410544400410004514404510505100044110010054500104110504110044405514004411410510115404500114510500115100454405404154000114050405104504011514050105014000501410110504414010114000450014510114111514544110504554015410414404110440504104054514514410110004014004500044501400500014414514100500450101104004415504410014414154004414500510104100114114014505110150005010454504104510414400014015500050110514554011410114404104044504110410111504100410514050400014544411004414005010114405400544105114510401500540010404114010514100501104510014400504415100410105114454504500544004000114000404104500504450111410400504410144014114040510104510114500054015110540410114514105410054104000514510004004114114550510014140411414104415504014110404000501400504415014054010104040514100444415114100500010544105414110500510444515110044005100010014514050410504544501100454111014504504010154105114410115400540105514154411000404511110554400014114404500010514100014504500410014400100415110540401414514105414510100510554400110040411000514504004054410514000110404514114014404504010510105510400105000540410400154105414440111514444000014044004510114500114440515104010504510014415114500014100510005004514405410554004114440500404000400504554015114004110404010115504504004400450510110444115000150100504104405014010111414510110410404505414010414114454414104540101504144015100404510010504504410114501510504114110154115100410110014040404500544001404014104400510510400010514114010115104414514400154405110400001414040014000500501510514114400444414500150510414110501500444511404454014004504401110014104014414405414510110004144410100544405514500011014114505510050515104014504004450514114050015110104400514400104010504404110104411100400401504550410414110400514050500104454105010414501014554504100450405100510115404110014114040101104404515410414400510100114014450001504550504504054014104004401410514015410510404410100111010444410404544514110144010414044110410554115400010005510444401114454511500110504400004114414500101504444011410100400100514410110014114114440014104154405514404004510044110410404504400514014004044014404510110510400415504544501510014114504110505400114414114054004100100514510140404114400501004110105400410501114440414110010405104150104514010411110440110500054504000504504400500105114414511004150104110114414114544510510110015014000414500410414100044015004410510110114015100544101114404111414514100400514101514404500504140414510154510014500510404550105414440505100004005000444504510110010514010014514040110514504100414404005410050514010440414104110114514450404000540410510150105104104500410550110104404511104050514414104415514104010100540014000414505104414515004010410404450505510100410404544001414040101014104501410544014114114415400050500504144414410440511110500004010504104110110415010414011504554500500044405500544011514114110414110405400404405100410515004540514510010401514104400014550014404510001110444514014014004410110504004150404500504101114404115010410504110414415100014514400040114410554411404100511510450011404104504500404011000010414404450504114144005510550000414110115004004105114014101110044515104410015114150014010440110404114515400000504510540115000004005404110410414054011504104111514544114400010501500054010104450114500554410410014004114144100110404100414510400410550104514014501404500114510150414500004510510410004414054504510054115110414514510400504504000015400540111414514104004004005500400415104044110500550500500410401110004510004454010110510505110414504004054115400500410510144410010554411510104114400400104504114011110044500004450514510154001414504111414540015014110500410504505004114010504150114514110011004504410404054101014504511500544400110414505004514114510140400500440501414100004414004104110510515504414015000450114004114414114100401004510100004544000110154110110044114004440414414114405510540515004454111400400104100154504110004105504010004010414414104144410414400115010510005510150100104410414500440514514014405110154101510554104414510401010414115004444510504500105100114401404140410410140415404114104110410010104100515500500500514110415414504011410514101010104414000544415014040500104544100104054410514004411114454111010514001410510504400410104500010110404144511414044410404050114414510405100144504114450411504400410500114004504504415414514015014514400500504411114414114504010510114500414000504401514454110004514405010414501104454114000150114414014011000104501410544005414100504510500514014414111500050011010154404010400501514014111000114004010014515004504004404550414014150000004440510500550004414404505110004411110054105500514504414104015504400410514504114400500005500104400514440500104000504414050501014140510510110105014114400010104104104454511504400514510144415510104514110150114400414500510410511114444000100550404004014415410404010514404011510414504410454405010050510504500404104054014014444501014514111010104004500510115010014111504510511504140015514404410114110414410110504000040405114000500104550114400100001414504510404554101414400511100140114010444414100154414410140414500544101504114115010514401410554000504010515404440100414110010110400511514444004404100104510500011104044415114450404104104405500000410514114104404514101110554410014404515104010004504110414410144501000514105414004504100054505100410505400400510414110015410104511504444010004110405104110114004410104004410411514014414114544500110550405404104501410550105104550511100500514514054004104140110014450004404110510110004411104400405400550504110154411414504001014154000414500501510154400510050110004550510104014510404444401104504014000404005400514114014450114414050500414044010114504415110004114404510005500540115114014005100550514510540400510504401414554100014504100110004410114414014404450110414110415400554110500414115014014001400104504114414515504410115514140411114540100404510011,
  0x40441145004400104140000144105404005001500104104045050001141141004500055044005104041500054105545115145041044044004001141405000044104150045505045000504111104045015101544054141045050104101151140141105045405141101404115101404105141401150145140145000545150044145050001144004140144144101040111045400154005044040104144115040144105001405041041441151140045001000541140104145055104044150044500040100501105101000154104444144145541044105100054005005001144444141045505000105144000141045105005141015040045005005445050044144105001101001100500055005041110144441040141005045105105051144001014005500155001040114044441005045400114101140041104504141004044154040004041140500155041445004101140154141101144101545000140441115041100141041404145145004115045540104044140050105040115004405005005105104041541015044405101144041110040144050001141100044004145004005144101444041105445145100141014104145040105041041144045115045000045145144111141041101045500100040105055104540051144500141004501045141144110004501114105541010145005015040544141100145141040101114041104145040044110105140010105044054104004150145141140040501101141044154105044011001541000145104111005045150144005111005441104101104040044001100045441150001101014104041044140445155040101145140004004040441011144100140144545045105500011144444150145500045101544014041041011041040040141044045004104110144105105040505041045144114001044001041101150141140004004500110144005151045004040141404141041504115000500114144140041145444001104140055005101104040440145104045011145444044045144045101405101001505144005505105100044141001405111004101014145004055101441000000101115041044141001100145041440005045101054045141054104545111000141145005500040141145154005401111145541000044445054105044140100544144141505141040044054104041001145441050044105045001145100144500014004104000145444005141400015141001115104105005005145040100144150044104104001540055145141104101401150104041014040045111144544005041104144040404150001401101144501040141141045104544041045145144041001045141544105105005101145500140140101004001501111044144055004540041041440151004005015140041044144100041104004011100405045004404145041145140144441114005540]

private def joinPairBlocks : List ℕ → ℕ
  | [] => 0
  | b :: bs => (joinPairBlocks bs <<< 32768) ||| b

private def fullPairMask : ℕ := joinPairBlocks fullPairBlocks

/-- A window uses bit zero for the pair sum indexed by its lower endpoint. -/
private def PairWindowSound (lo limit mask : ℕ) : Prop :=
  ∀ i, mask.testBit i = true → ∃ z w, z ≤ limit ∧ z^2 + w^2 = 2*(lo+i)+1

private def pairWindowLoop (evenBits oddBits lo span : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k+1, z, b =>
    force (pairWindowLoop evenBits oddBits lo span k (z+1))
      (b ||| ((pairRow evenBits oddBits z >>> lo) &&& lowMask span))

private theorem pairWindowLoop_sound {evenBits oddBits : ℕ}
    (he : SquareSound 0 evenBits) (ho : SquareSound 1 oddBits)
    (lo span limit k z b : ℕ) (hbound : z+k ≤ limit+1) (hb : PairWindowSound lo limit b) :
    PairWindowSound lo limit (pairWindowLoop evenBits oddBits lo span k z b) := by
  induction k generalizing z b with
  | zero => exact hb
  | succ k ih =>
    rw [pairWindowLoop, force_eq]
    apply ih _ _ (by omega)
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hb i hi
    · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hi
      obtain ⟨z', w, hz, hw⟩ := pairRow_sound (z := z) he ho (lo+i) hi.1
      exact ⟨z', w, hz.trans (by omega), hw⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem lowerPairMask_eq :
    fullPairMask &&& lowMask 250000 =
      pairWindowLoop squaresEven squaresOdd 0 250000 1000 0 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem upperPairMask_eq :
    fullPairMask >>> 250000 =
      pairWindowLoop squaresEven squaresOdd 250000 250000 1000 0 0 := by
  decide +kernel

private theorem fullPairMask_sound : PairSound 1000 fullPairMask := by
  intro i hi
  by_cases hs : i < 250000
  · have hb : (fullPairMask &&& lowMask 250000).testBit i = true := by
      simp only [Nat.testBit_and, hi, lowMask, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow_sub_one, hs, decide_true, Bool.and_self]
    rw [lowerPairMask_eq] at hb
    have := pairWindowLoop_sound squaresEven_sound squaresOdd_sound 0 250000
      1000 1000 0 0 (by decide) (by simp [PairWindowSound]) i hb
    simpa only [Nat.zero_add] using this
  · have ha : 250000 + (i-250000) = i := by omega
    have hb : (fullPairMask >>> 250000).testBit (i-250000) = true := by
      rw [Nat.testBit_shiftRight, ha]
      exact hi
    rw [upperPairMask_eq] at hb
    have := pairWindowLoop_sound squaresEven_sound squaresOdd_sound 250000 250000
      1000 1000 0 0 (by decide) (by simp [PairWindowSound]) (i-250000) hb
    simpa only [ha] using this

private def checkLowBand (lo span : ℕ) : Bool :=
  force (fun e => force (fun o => force (fun full =>
    checkedBand e o full (activeRanges lo) exceptions lo span) fullPairMask) squaresOdd) squaresEven

private theorem lowBand_of_check (lo span : ℕ) (h : checkLowBand lo span = true) :
    Checked lo (lo + span) := by
  unfold checkLowBand at h
  simp only [force_eq] at h
  intro i hlo hhi ht
  have he : lo + (i-lo) = i := Nat.add_sub_of_le hlo
  have hg := checkedBand_sound squaresEven_sound squaresOdd_sound fullPairMask_sound
    (active_valid lo) exceptions_valid h (show i-lo < span by omega) (by rw [he]; exact target_active hlo ht)
  rwa [he] at hg

private def checkedSelection (lo : ℕ) (ys : List ℕ) : Bool :=
  force (fun full =>
    checkedMask (fun _ => selectedCover full lo width ys 0) (activeRanges lo) exceptions lo width)
    fullPairMask

private theorem selected_of_check (lo : ℕ) (ys : List ℕ)
    (h : checkedSelection lo ys = true) : Checked lo (lo + width) := by
  unfold checkedSelection at h
  rw [force_eq] at h
  intro i hlo hhi ht
  have he : lo + (i-lo) = i := Nat.add_sub_of_le hlo
  have hs : CoverSound lo (selectedCover fullPairMask lo width ys 0) :=
    selectedCover_sound fullPairMask_sound _ _ _ (by simp [CoverSound])
  have hg := checkedMask_sound (cover := fun _ => selectedCover fullPairMask lo width ys 0)
    (active_valid lo) exceptions_valid hs h
    (show i-lo < width by omega) (by rw [he]; exact target_active hlo ht)
  rwa [he] at hg

theorem join_checked {lo mid hi : ℕ} (left : Checked lo mid) (right : Checked mid hi) :
    Checked lo hi := by
  intro i hlo hhi ht
  rcases Nat.lt_or_ge i mid with h | h
  · exact left i hlo h ht
  · exact right i h hhi ht

end Data
end A271775Prefix

namespace A271775Prefix.Data

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified0 : Checked 0 1048576 :=
  join_checked
    (lowBand_of_check 0 524288 (by decide +kernel))
    (lowBand_of_check 524288 524288 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified1 : Checked 1048576 2097152 :=
  join_checked
    (lowBand_of_check 1048576 524288 (by decide +kernel))
    (lowBand_of_check 1572864 524288 (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified2 : Checked 2097152 3145728 :=
  selected_of_check 2097152 [1283, 1353, 1356, 1364, 1367, 1368, 1379, 1413, 1414, 1418, 1419, 1425,
      1428, 1431, 1434, 1440, 1441, 1442, 1443, 1444, 1445, 1446, 1447, 1449,
      1450, 1451, 1452, 1458, 1461, 1462, 1463, 1467, 1470, 1476, 1477, 1485,
      1496, 1500, 1509, 1516, 1519, 1530, 1533, 1547, 1550, 1554, 1556, 1561,
      1584, 1587, 1594, 1595, 1603, 1610, 1611, 1614, 1616, 1617, 1620, 1621,
      1624, 1625, 1626, 1629, 1630, 1631, 1632, 1635, 1638, 1640, 1641, 1642,
      1644, 1645, 1653, 1656, 1659, 1660, 1661, 1665, 1673, 1689, 1692, 1694,
      1697, 1701, 1734] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified3 : Checked 3145728 4194304 :=
  selected_of_check 3145728 [1632, 1683, 1689, 1694, 1698, 1722, 1738, 1741, 1743, 1746, 1749, 1750,
      1752, 1757, 1761, 1762, 1763, 1764, 1767, 1768, 1770, 1771, 1772, 1773,
      1776, 1779, 1781, 1782, 1783, 1785, 1786, 1792, 1793, 1794, 1797, 1800,
      1803, 1804, 1805, 1812, 1821, 1834, 1848, 1859, 1862, 1863, 1867, 1870,
      1872, 1887, 1890, 1897, 1899, 1904, 1907, 1908, 1911, 1914, 1917, 1920,
      1923, 1925, 1926, 1928, 1929, 1931, 1932, 1933, 1935, 1936, 1938, 1939,
      1941, 1944, 1946, 1947, 1948, 1953, 1956, 1958, 1959, 1967, 1982, 1988,
      1991, 1992, 1997, 2028] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified4 : Checked 4194304 5242880 :=
  selected_of_check 4194304 [1953, 1963, 1977, 2002, 2006, 2010, 2014, 2016, 2019, 2023, 2025, 2028,
      2030, 2031, 2034, 2035, 2037, 2040, 2043, 2044, 2045, 2046, 2047, 2048,
      2049, 2051, 2052, 2054, 2058, 2059, 2061, 2064, 2065, 2070, 2072, 2076,
      2078, 2079, 2084, 2085, 2097, 2101, 2106, 2127, 2128, 2130, 2135, 2136,
      2137, 2145, 2151, 2156, 2163, 2166, 2167, 2169, 2170, 2172, 2174, 2175,
      2176, 2177, 2178, 2181, 2184, 2185, 2186, 2187, 2188, 2190, 2191, 2192,
      2194, 2196, 2197, 2199, 2200, 2202, 2203, 2205, 2211, 2212, 2217, 2221,
      2232, 2235, 2237, 2258] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified5 : Checked 5242880 6291456 :=
  selected_of_check 5242880 [2203, 2216, 2219, 2229, 2230, 2238, 2253, 2262, 2265, 2268, 2274, 2275,
      2277, 2278, 2280, 2281, 2282, 2283, 2285, 2286, 2287, 2288, 2289, 2290,
      2291, 2292, 2295, 2296, 2298, 2299, 2300, 2301, 2304, 2307, 2310, 2317,
      2319, 2325, 2326, 2327, 2335, 2337, 2342, 2343, 2364, 2373, 2376, 2380,
      2382, 2384, 2387, 2391, 2392, 2394, 2397, 2398, 2400, 2401, 2402, 2403,
      2405, 2406, 2408, 2409, 2411, 2412, 2413, 2415, 2416, 2418, 2419, 2421,
      2422, 2424, 2427, 2430, 2431, 2432, 2433, 2436, 2439, 2442, 2445, 2448,
      2450, 2453] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified6 : Checked 6291456 7340032 :=
  selected_of_check 6291456 [2427, 2432, 2439, 2443, 2460, 2469, 2472, 2478, 2481, 2482, 2484, 2485,
      2489, 2492, 2493, 2496, 2499, 2502, 2504, 2505, 2506, 2507, 2508, 2509,
      2511, 2513, 2514, 2516, 2517, 2520, 2526, 2527, 2529, 2530, 2531, 2534,
      2535, 2541, 2544, 2545, 2547, 2556, 2562, 2566, 2568, 2571, 2573, 2574,
      2576, 2583, 2586, 2588, 2589, 2593, 2597, 2604, 2607, 2608, 2611, 2613,
      2614, 2615, 2616, 2618, 2619, 2621, 2622, 2625, 2628, 2629, 2631, 2632,
      2634, 2637, 2640, 2643, 2644, 2646, 2652, 2666, 2667, 2673, 2676, 2677,
      2679] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified7 : Checked 7340032 8388608 :=
  selected_of_check 7340032 [2629, 2634, 2642, 2653, 2658, 2669, 2673, 2678, 2681, 2682, 2685, 2688,
      2691, 2694, 2697, 2698, 2699, 2700, 2702, 2703, 2704, 2705, 2706, 2707,
      2709, 2711, 2712, 2714, 2715, 2716, 2718, 2721, 2724, 2726, 2727, 2733,
      2736, 2739, 2744, 2745, 2748, 2751, 2752, 2761, 2763, 2772, 2775, 2777,
      2778, 2786, 2787, 2790, 2796, 2797, 2798, 2799, 2802, 2805, 2808, 2809,
      2810, 2811, 2812, 2814, 2815, 2817, 2820, 2821, 2822, 2823, 2826, 2829,
      2830, 2833, 2835, 2838, 2841, 2844, 2847, 2849, 2856, 2862, 2870] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified8 : Checked 8388608 9437184 :=
  selected_of_check 8388608 [2826, 2832, 2837, 2842, 2846, 2856, 2859, 2865, 2868, 2870, 2871, 2874,
      2877, 2880, 2883, 2886, 2887, 2889, 2892, 2893, 2894, 2895, 2896, 2898,
      2901, 2903, 2904, 2905, 2907, 2908, 2913, 2914, 2919, 2922, 2928, 2937,
      2940, 2942, 2946, 2947, 2949, 2952, 2958, 2966, 2967, 2970, 2971, 2973,
      2976, 2977, 2979, 2981, 2982, 2985, 2986, 2987, 2988, 2991, 2992, 2993,
      2994, 2996, 2997, 2998, 2999, 3000, 3002, 3006, 3007, 3008, 3009, 3015,
      3018, 3027, 3030, 3036, 3039, 3045] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified9 : Checked 9437184 10485760 :=
  selected_of_check 9437184 [3006, 3009, 3013, 3018, 3020, 3022, 3030, 3045, 3048, 3051, 3054, 3057,
      3059, 3060, 3061, 3063, 3064, 3066, 3068, 3069, 3072, 3073, 3075, 3077,
      3078, 3080, 3081, 3084, 3086, 3087, 3090, 3093, 3096, 3098, 3100, 3101,
      3102, 3103, 3105, 3113, 3129, 3134, 3135, 3138, 3140, 3144, 3146, 3147,
      3150, 3153, 3155, 3156, 3157, 3159, 3160, 3161, 3162, 3164, 3165, 3166,
      3168, 3169, 3171, 3173, 3174, 3176, 3177, 3180, 3182, 3183, 3185, 3186,
      3192, 3195, 3197, 3200, 3213, 3219, 3222, 3228] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified10 : Checked 10485760 11534336 :=
  selected_of_check 10485760 [3189, 3194, 3198, 3201, 3204, 3207, 3210, 3211, 3213, 3215, 3216, 3219,
      3220, 3222, 3225, 3227, 3228, 3229, 3230, 3231, 3234, 3237, 3238, 3239,
      3240, 3242, 3244, 3246, 3249, 3250, 3252, 3253, 3255, 3257, 3261, 3264,
      3267, 3270, 3273, 3274, 3276, 3282, 3286, 3294, 3295, 3297, 3300, 3303,
      3309, 3311, 3312, 3315, 3316, 3318, 3321, 3322, 3323, 3324, 3325, 3327,
      3329, 3330, 3331, 3332, 3333, 3334, 3336, 3337, 3339, 3342, 3343, 3344,
      3345, 3348, 3350, 3354, 3356, 3359, 3363, 3366, 3369] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified11 : Checked 11534336 12582912 :=
  selected_of_check 11534336 [3332, 3333, 3334, 3336, 3337, 3351, 3354, 3357, 3360, 3365, 3367, 3371,
      3375, 3376, 3378, 3381, 3384, 3386, 3387, 3390, 3392, 3393, 3395, 3396,
      3398, 3399, 3402, 3403, 3405, 3407, 3408, 3409, 3411, 3414, 3416, 3421,
      3423, 3426, 3428, 3429, 3432, 3435, 3437, 3438, 3439, 3444, 3446, 3447,
      3450, 3455, 3458, 3459, 3462, 3465, 3468, 3469, 3470, 3471, 3473, 3474,
      3476, 3477, 3479, 3480, 3481, 3483, 3484, 3486, 3488, 3489, 3490, 3492,
      3493, 3495, 3498, 3500, 3501, 3503, 3504, 3507, 3510, 3516, 3525, 3534] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified12 : Checked 12582912 13631488 :=
  selected_of_check 12582912 [3484, 3489, 3493, 3495, 3498, 3507, 3510, 3514, 3516, 3517, 3519, 3522,
      3523, 3528, 3531, 3534, 3537, 3538, 3539, 3540, 3542, 3543, 3546, 3547,
      3549, 3552, 3554, 3555, 3558, 3559, 3560, 3561, 3564, 3565, 3568, 3570,
      3572, 3573, 3575, 3582, 3585, 3588, 3591, 3594, 3595, 3597, 3598, 3600,
      3601, 3608, 3609, 3612, 3613, 3615, 3618, 3619, 3620, 3621, 3624, 3626,
      3627, 3628, 3629, 3630, 3631, 3632, 3633, 3636, 3638, 3639, 3640, 3642,
      3645, 3647, 3648, 3651, 3654, 3662, 3663, 3666, 3675] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified13 : Checked 13631488 14680064 :=
  selected_of_check 13631488 [3639, 3640, 3654, 3657, 3658, 3660, 3663, 3666, 3669, 3670, 3671, 3672,
      3675, 3678, 3680, 3681, 3684, 3687, 3690, 3691, 3693, 3696, 3698, 3699,
      3700, 3701, 3702, 3703, 3705, 3708, 3714, 3715, 3717, 3722, 3723, 3725,
      3726, 3729, 3735, 3738, 3741, 3744, 3747, 3750, 3753, 3756, 3759, 3760,
      3762, 3765, 3766, 3768, 3769, 3771, 3772, 3774, 3777, 3780, 3783, 3784,
      3786, 3787, 3789, 3792, 3795, 3797, 3798, 3801, 3804, 3813, 3822] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified14 : Checked 14680064 15728640 :=
  selected_of_check 14680064 [3777, 3780, 3786, 3792, 3793, 3795, 3796, 3799, 3801, 3804, 3806, 3807,
      3809, 3810, 3813, 3816, 3819, 3822, 3823, 3827, 3828, 3831, 3833, 3834,
      3837, 3838, 3840, 3841, 3843, 3846, 3849, 3852, 3855, 3858, 3861, 3864,
      3867, 3870, 3872, 3873, 3874, 3876, 3879, 3882, 3885, 3887, 3888, 3891,
      3893, 3894, 3897, 3900, 3903, 3904, 3906, 3907, 3909, 3912, 3915, 3918,
      3921, 3924, 3927, 3929, 3930, 3933, 3935, 3936, 3945, 3948, 3957, 3960] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified15 : Checked 15728640 16777216 :=
  selected_of_check 15728640 [3909, 3923, 3924, 3927, 3928, 3930, 3933, 3936, 3939, 3942, 3945, 3948,
      3951, 3954, 3957, 3959, 3960, 3962, 3963, 3966, 3969, 3970, 3972, 3973,
      3975, 3978, 3981, 3984, 3987, 3990, 3993, 3994, 3996, 3999, 4000, 4002,
      4005, 4011, 4014, 4017, 4020, 4023, 4026, 4029, 4032, 4033, 4034, 4035,
      4036, 4038, 4041, 4042, 4043, 4044, 4047, 4049, 4050, 4053, 4055, 4056,
      4059, 4062, 4065, 4071, 4074, 4077, 4080, 4086] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified16 : Checked 16777216 17825792 :=
  selected_of_check 16777216 [4044, 4047, 4050, 4053, 4054, 4058, 4059, 4062, 4065, 4068, 4071, 4072,
      4074, 4077, 4080, 4083, 4086, 4089, 4092, 4093, 4095, 4096, 4097, 4098,
      4101, 4102, 4104, 4107, 4108, 4110, 4113, 4114, 4116, 4118, 4119, 4122,
      4125, 4128, 4131, 4134, 4137, 4138, 4140, 4141, 4143, 4146, 4149, 4152,
      4155, 4157, 4158, 4161, 4162, 4163, 4164, 4167, 4170, 4171, 4173, 4176,
      4179, 4182, 4183, 4185, 4186, 4187, 4188, 4191, 4194, 4197, 4200, 4203,
      4206, 4212] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified17 : Checked 17825792 18874368 :=
  selected_of_check 17825792 [4170, 4172, 4176, 4179, 4184, 4185, 4188, 4191, 4193, 4197, 4199, 4200,
      4203, 4206, 4209, 4212, 4214, 4215, 4218, 4220, 4221, 4224, 4226, 4227,
      4230, 4233, 4236, 4238, 4239, 4240, 4242, 4245, 4247, 4248, 4249, 4251,
      4253, 4254, 4256, 4257, 4260, 4261, 4263, 4266, 4268, 4269, 4272, 4275,
      4278, 4281, 4284, 4286, 4287, 4288, 4290, 4291, 4292, 4293, 4296, 4298,
      4299, 4302, 4305, 4308, 4311, 4314, 4317, 4320, 4322, 4323, 4326, 4329,
      4335] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified18 : Checked 18874368 19922944 :=
  selected_of_check 18874368 [4302, 4305, 4308, 4311, 4314, 4316, 4317, 4318, 4320, 4323, 4326, 4327,
      4329, 4332, 4333, 4335, 4338, 4339, 4341, 4344, 4345, 4347, 4349, 4350,
      4353, 4356, 4359, 4360, 4362, 4365, 4368, 4369, 4371, 4372, 4374, 4376,
      4377, 4380, 4382, 4383, 4384, 4385, 4386, 4389, 4391, 4392, 4393, 4395,
      4398, 4399, 4400, 4401, 4402, 4404, 4405, 4407, 4410, 4413, 4416, 4417,
      4419, 4422, 4425, 4427, 4428, 4429, 4431, 4433, 4434, 4437, 4440, 4442,
      4443, 4446, 4452, 4455] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified19 : Checked 19922944 20971520 :=
  selected_of_check 19922944 [4410, 4416, 4419, 4422, 4425, 4429, 4431, 4434, 4437, 4440, 4443, 4445,
      4446, 4449, 4452, 4453, 4455, 4456, 4457, 4458, 4459, 4460, 4461, 4464,
      4467, 4468, 4469, 4470, 4473, 4476, 4479, 4480, 4482, 4485, 4487, 4488,
      4491, 4493, 4494, 4495, 4497, 4500, 4506, 4509, 4512, 4514, 4515, 4518,
      4520, 4521, 4522, 4523, 4524, 4526, 4527, 4528, 4529, 4530, 4531, 4532,
      4533, 4534, 4535, 4536, 4539, 4541, 4542, 4543, 4545, 4547, 4548, 4551,
      4554, 4555, 4557] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified20 : Checked 20971520 22020096 :=
  selected_of_check 20971520 [4530, 4534, 4535, 4536, 4538, 4545, 4551, 4554, 4557, 4560, 4561, 4562,
      4563, 4566, 4569, 4570, 4572, 4575, 4576, 4577, 4578, 4579, 4581, 4582,
      4584, 4585, 4586, 4587, 4590, 4593, 4595, 4596, 4599, 4602, 4605, 4607,
      4608, 4611, 4612, 4613, 4617, 4619, 4620, 4622, 4623, 4624, 4626, 4629,
      4630, 4632, 4635, 4636, 4638, 4639, 4641, 4642, 4643, 4644, 4646, 4647,
      4650, 4652, 4653, 4655, 4656, 4657, 4658, 4659, 4662, 4665, 4668, 4671,
      4674, 4677, 4684] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified21 : Checked 22020096 23068672 :=
  selected_of_check 22020096 [4658, 4659, 4662, 4665, 4668, 4670, 4671, 4674, 4676, 4677, 4678, 4680,
      4683, 4685, 4686, 4689, 4691, 4692, 4693, 4694, 4695, 4698, 4700, 4701,
      4703, 4704, 4705, 4707, 4709, 4710, 4713, 4716, 4719, 4720, 4722, 4725,
      4727, 4728, 4731, 4734, 4737, 4739, 4740, 4743, 4745, 4746, 4749, 4750,
      4751, 4752, 4755, 4757, 4758, 4760, 4761, 4763, 4764, 4765, 4766, 4767,
      4769, 4770, 4773, 4776, 4777, 4778, 4779, 4780, 4782, 4785, 4788] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified22 : Checked 23068672 24117248 :=
  selected_of_check 23068672 [4758, 4761, 4763, 4764, 4767, 4768, 4770, 4773, 4776, 4777, 4778, 4779,
      4781, 4782, 4785, 4786, 4787, 4788, 4791, 4793, 4794, 4797, 4800, 4803,
      4805, 4806, 4807, 4808, 4809, 4810, 4812, 4815, 4816, 4818, 4819, 4820,
      4821, 4822, 4824, 4827, 4829, 4830, 4832, 4833, 4836, 4839, 4841, 4842,
      4845, 4848, 4851, 4854, 4857, 4858, 4860, 4863, 4864, 4866, 4867, 4869,
      4872, 4873, 4875, 4876, 4878, 4881, 4884, 4885, 4886, 4887, 4890, 4893,
      4896, 4899] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified23 : Checked 24117248 25165824 :=
  selected_of_check 24117248 [4872, 4875, 4876, 4878, 4879, 4881, 4883, 4884, 4887, 4888, 4889, 4890,
      4893, 4894, 4896, 4899, 4900, 4901, 4902, 4903, 4905, 4907, 4908, 4910,
      4911, 4912, 4913, 4914, 4917, 4919, 4920, 4923, 4926, 4928, 4929, 4930,
      4931, 4932, 4933, 4934, 4935, 4938, 4939, 4941, 4942, 4944, 4945, 4947,
      4950, 4951, 4952, 4953, 4955, 4956, 4957, 4959, 4960, 4962, 4964, 4965,
      4968, 4969, 4970, 4971, 4974, 4975, 4977, 4979, 4980, 4982, 4983, 4984,
      4986, 4989, 4991, 4992, 4995, 4998, 5001, 5004, 5007, 5010, 5013] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified24 : Checked 25165824 26214400 :=
  selected_of_check 25165824 [4971, 4977, 4980, 4982, 4983, 4986, 4989, 4992, 4994, 4998, 5000, 5001,
      5003, 5004, 5006, 5007, 5009, 5010, 5011, 5013, 5015, 5016, 5017, 5019,
      5020, 5021, 5022, 5023, 5025, 5026, 5027, 5028, 5029, 5030, 5031, 5034,
      5037, 5040, 5043, 5046, 5049, 5051, 5052, 5053, 5054, 5055, 5058, 5061,
      5062, 5063, 5064, 5065, 5067, 5068, 5070, 5073, 5075, 5076, 5077, 5079,
      5081, 5082, 5088, 5089, 5090, 5091, 5094, 5096, 5097, 5099, 5100, 5101,
      5103, 5106, 5112] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified25 : Checked 26214400 27262976 :=
  selected_of_check 26214400 [5081, 5082, 5085, 5088, 5090, 5091, 5094, 5097, 5100, 5102, 5103, 5106,
      5107, 5108, 5109, 5110, 5111, 5112, 5113, 5115, 5117, 5118, 5121, 5124,
      5126, 5127, 5128, 5130, 5133, 5134, 5136, 5138, 5139, 5142, 5143, 5145,
      5146, 5148, 5149, 5151, 5152, 5153, 5154, 5157, 5160, 5163, 5165, 5166,
      5168, 5169, 5170, 5171, 5172, 5173, 5174, 5175, 5176, 5178, 5179, 5180,
      5181, 5182, 5183, 5184, 5187, 5188, 5190, 5193, 5195, 5196, 5197, 5199,
      5202, 5208, 5211] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified26 : Checked 27262976 28311552 :=
  selected_of_check 27262976 [5181, 5184, 5185, 5187, 5190, 5192, 5193, 5196, 5198, 5199, 5200, 5202,
      5203, 5205, 5208, 5211, 5213, 5214, 5215, 5216, 5217, 5220, 5223, 5224,
      5225, 5226, 5229, 5232, 5233, 5235, 5237, 5238, 5239, 5240, 5241, 5244,
      5246, 5247, 5250, 5252, 5253, 5255, 5256, 5257, 5259, 5260, 5262, 5264,
      5265, 5266, 5268, 5269, 5271, 5272, 5274, 5277, 5278, 5279, 5280, 5281,
      5283, 5284, 5286, 5289, 5290, 5291, 5292, 5293, 5295, 5298, 5301, 5303,
      5305, 5306, 5307, 5310, 5313, 5316] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified27 : Checked 28311552 29360128 :=
  selected_of_check 28311552 [5279, 5280, 5283, 5286, 5289, 5292, 5294, 5295, 5298, 5301, 5303, 5304,
      5306, 5307, 5313, 5314, 5316, 5317, 5318, 5319, 5320, 5322, 5324, 5325,
      5327, 5328, 5330, 5331, 5332, 5333, 5334, 5335, 5337, 5338, 5340, 5343,
      5345, 5346, 5348, 5349, 5350, 5351, 5352, 5354, 5355, 5358, 5361, 5362,
      5364, 5367, 5370, 5371, 5373, 5374, 5376, 5378, 5379, 5381, 5382, 5384,
      5385, 5386, 5388, 5391, 5394, 5397, 5399, 5400, 5402, 5403, 5406, 5409,
      5411] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified28 : Checked 29360128 30408704 :=
  selected_of_check 29360128 [5376, 5379, 5382, 5385, 5387, 5388, 5394, 5397, 5400, 5403, 5406, 5408,
      5409, 5411, 5412, 5413, 5415, 5416, 5417, 5418, 5421, 5422, 5424, 5425,
      5426, 5427, 5429, 5430, 5433, 5434, 5435, 5436, 5439, 5440, 5442, 5445,
      5446, 5448, 5449, 5451, 5452, 5454, 5455, 5457, 5460, 5463, 5466, 5467,
      5468, 5469, 5470, 5472, 5473, 5475, 5478, 5479, 5480, 5481, 5482, 5484,
      5486, 5487, 5490, 5493, 5495, 5496, 5498, 5499, 5501, 5502, 5505, 5506] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified29 : Checked 30408704 31457280 :=
  selected_of_check 30408704 [5475, 5476, 5478, 5481, 5487, 5489, 5490, 5493, 5494, 5496, 5499, 5501,
      5502, 5504, 5505, 5506, 5507, 5508, 5511, 5513, 5514, 5516, 5517, 5519,
      5520, 5523, 5524, 5526, 5527, 5529, 5530, 5532, 5533, 5534, 5535, 5537,
      5538, 5541, 5544, 5546, 5547, 5548, 5549, 5550, 5553, 5554, 5556, 5559,
      5560, 5561, 5562, 5565, 5568, 5570, 5571, 5574, 5576, 5577, 5579, 5580,
      5582, 5583, 5584, 5586, 5587, 5589, 5591, 5592, 5593, 5595, 5598, 5601] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified30 : Checked 31457280 32505856 :=
  selected_of_check 31457280 [5568, 5570, 5574, 5575, 5577, 5580, 5583, 5584, 5586, 5589, 5591, 5592,
      5595, 5597, 5598, 5600, 5601, 5602, 5604, 5605, 5607, 5608, 5610, 5611,
      5613, 5616, 5617, 5619, 5621, 5622, 5624, 5625, 5627, 5628, 5629, 5630,
      5631, 5632, 5634, 5637, 5640, 5642, 5643, 5644, 5645, 5646, 5649, 5651,
      5652, 5654, 5655, 5658, 5659, 5661, 5662, 5663, 5664, 5665, 5666, 5667,
      5668, 5670, 5671, 5673, 5674, 5675, 5676, 5677, 5679, 5682, 5685, 5688,
      5691, 5694, 5698] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified31 : Checked 32505856 33554432 :=
  selected_of_check 32505856 [5661, 5664, 5666, 5667, 5670, 5673, 5675, 5676, 5677, 5679, 5680, 5682,
      5685, 5686, 5688, 5689, 5691, 5694, 5695, 5697, 5698, 5700, 5703, 5706,
      5708, 5709, 5710, 5711, 5712, 5713, 5715, 5718, 5719, 5721, 5722, 5724,
      5725, 5727, 5729, 5730, 5732, 5733, 5735, 5736, 5737, 5738, 5739, 5740,
      5741, 5742, 5743, 5744, 5745, 5748, 5749, 5750, 5751, 5754, 5756, 5757,
      5759, 5760, 5761, 5762, 5763, 5765, 5766, 5769, 5772, 5775, 5776, 5777,
      5778, 5781, 5784] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified32 : Checked 33554432 34603008 :=
  selected_of_check 33554432 [5754, 5757, 5760, 5762, 5763, 5766, 5767, 5769, 5770, 5772, 5775, 5777,
      5778, 5779, 5780, 5781, 5783, 5784, 5786, 5787, 5789, 5790, 5791, 5792,
      5793, 5796, 5799, 5800, 5802, 5803, 5804, 5805, 5807, 5808, 5810, 5811,
      5814, 5816, 5817, 5818, 5819, 5820, 5821, 5822, 5823, 5824, 5826, 5829,
      5830, 5831, 5832, 5833, 5834, 5835, 5837, 5838, 5839, 5840, 5841, 5843,
      5844, 5845, 5846, 5847, 5850, 5851, 5853, 5854, 5856, 5858, 5859, 5862,
      5864, 5867, 5868, 5871, 5874, 5875, 5880] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified33 : Checked 34603008 35651584 :=
  selected_of_check 34603008 [5850, 5853, 5856, 5857, 5859, 5860, 5861, 5862, 5864, 5865, 5867, 5868,
      5871, 5873, 5874, 5875, 5877, 5878, 5880, 5881, 5883, 5884, 5885, 5886,
      5888, 5889, 5891, 5892, 5894, 5895, 5897, 5898, 5899, 5900, 5901, 5903,
      5904, 5906, 5907, 5908, 5910, 5912, 5913, 5915, 5916, 5918, 5919, 5921,
      5922, 5925, 5926, 5927, 5928, 5929, 5931, 5932, 5934, 5937, 5938, 5939,
      5940, 5942, 5943, 5946, 5948, 5949, 5951, 5952, 5955, 5958, 5959, 5961] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified34 : Checked 35651584 36700160 :=
  selected_of_check 35651584 [5934, 5940, 5942, 5943, 5946, 5949, 5951, 5952, 5955, 5958, 5959, 5961,
      5964, 5965, 5967, 5968, 5969, 5970, 5973, 5975, 5976, 5978, 5979, 5982,
      5983, 5984, 5985, 5988, 5991, 5993, 5994, 5995, 5996, 5997, 6000, 6001,
      6003, 6004, 6005, 6006, 6009, 6012, 6013, 6015, 6018, 6019, 6020, 6021,
      6023, 6024, 6027, 6029, 6030, 6032, 6033, 6036, 6039, 6042, 6045, 6048,
      6049, 6054] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified35 : Checked 36700160 37748736 :=
  selected_of_check 36700160 [6018, 6021, 6023, 6024, 6027, 6029, 6030, 6032, 6033, 6036, 6039, 6042,
      6045, 6046, 6048, 6049, 6050, 6051, 6054, 6056, 6057, 6059, 6060, 6062,
      6063, 6065, 6066, 6067, 6069, 6072, 6073, 6075, 6076, 6077, 6078, 6081,
      6083, 6084, 6086, 6087, 6090, 6091, 6093, 6094, 6096, 6099, 6100, 6101,
      6102, 6103, 6104, 6105, 6108, 6110, 6111, 6113, 6114, 6117, 6120, 6121,
      6123, 6126, 6127, 6129, 6131, 6132, 6138] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified36 : Checked 37748736 38797312 :=
  selected_of_check 37748736 [6114, 6117, 6118, 6120, 6123, 6126, 6127, 6129, 6130, 6131, 6132, 6135,
      6137, 6138, 6140, 6141, 6144, 6145, 6147, 6148, 6149, 6150, 6153, 6156,
      6157, 6158, 6159, 6162, 6164, 6165, 6166, 6168, 6171, 6172, 6174, 6175,
      6177, 6180, 6181, 6182, 6183, 6186, 6189, 6192, 6194, 6195, 6196, 6198,
      6199, 6201, 6202, 6203, 6204, 6207, 6208, 6209, 6210, 6211, 6212, 6213,
      6216, 6219, 6222, 6225] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified37 : Checked 38797312 39845888 :=
  selected_of_check 38797312 [6192, 6198, 6201, 6202, 6204, 6207, 6210, 6211, 6213, 6216, 6218, 6219,
      6221, 6222, 6225, 6226, 6228, 6229, 6230, 6231, 6233, 6234, 6235, 6236,
      6237, 6238, 6240, 6243, 6244, 6246, 6247, 6248, 6249, 6252, 6253, 6255,
      6256, 6258, 6261, 6263, 6264, 6265, 6266, 6267, 6270, 6272, 6273, 6275,
      6276, 6279, 6281, 6282, 6283, 6284, 6285, 6288, 6289, 6290, 6291, 6292,
      6297, 6299, 6300, 6309] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified38 : Checked 39845888 40894464 :=
  selected_of_check 39845888 [6282, 6285, 6288, 6290, 6291, 6293, 6297, 6299, 6300, 6303, 6304, 6306,
      6308, 6309, 6310, 6312, 6314, 6315, 6317, 6318, 6319, 6321, 6326, 6327,
      6328, 6333, 6336, 6337, 6339, 6342, 6344, 6345, 6346, 6348, 6351, 6353,
      6354, 6357, 6358, 6360, 6361, 6363, 6364, 6366, 6369, 6371, 6372, 6373,
      6375, 6376, 6381, 6384, 6390] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified39 : Checked 40894464 41943040 :=
  selected_of_check 40894464 [6357, 6366, 6369, 6372, 6373, 6375, 6377, 6378, 6379, 6380, 6381, 6384,
      6386, 6387, 6390, 6391, 6396, 6398, 6399, 6400, 6402, 6405, 6407, 6408,
      6411, 6414, 6417, 6418, 6419, 6420, 6423, 6426, 6427, 6429, 6432, 6434,
      6435, 6436, 6437, 6438, 6440, 6441, 6444, 6445, 6447, 6450, 6452, 6453,
      6454, 6456, 6459, 6461, 6462, 6471] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified40 : Checked 41943040 42991616 :=
  selected_of_check 41943040 [6441, 6445, 6452, 6453, 6454, 6459, 6461, 6462, 6465, 6468, 6470, 6471,
      6472, 6473, 6474, 6475, 6476, 6479, 6480, 6481, 6482, 6483, 6486, 6487,
      6489, 6490, 6492, 6495, 6498, 6499, 6501, 6504, 6506, 6507, 6508, 6510,
      6513, 6515, 6516, 6518, 6519, 6522, 6524, 6525, 6526, 6528, 6529, 6531,
      6533, 6534, 6535, 6537, 6542, 6543, 6546, 6549, 6552] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified41 : Checked 42991616 44040192 :=
  selected_of_check 42991616 [6522, 6526, 6528, 6531, 6533, 6534, 6537, 6540, 6542, 6546, 6549, 6550,
      6551, 6552, 6553, 6555, 6558, 6560, 6561, 6562, 6564, 6567, 6569, 6570,
      6571, 6573, 6574, 6576, 6579, 6580, 6581, 6582, 6585, 6588, 6589, 6591,
      6594, 6595, 6596, 6597, 6600, 6603, 6605, 6606, 6607, 6609, 6610, 6612,
      6614, 6615, 6616, 6618, 6621, 6623, 6624, 6627] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified42 : Checked 44040192 45088768 :=
  selected_of_check 44040192 [6603, 6605, 6607, 6608, 6612, 6614, 6616, 6618, 6621, 6623, 6624, 6627,
      6630, 6632, 6633, 6634, 6636, 6639, 6641, 6643, 6645, 6648, 6650, 6651,
      6652, 6654, 6657, 6661, 6663, 6666, 6668, 6669, 6672, 6673, 6675, 6676,
      6677, 6678, 6680, 6681, 6682, 6684, 6687, 6688, 6690, 6693, 6695, 6696,
      6697, 6699, 6702, 6704, 6705] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified43 : Checked 45088768 46137344 :=
  selected_of_check 45088768 [6684, 6692, 6693, 6695, 6696, 6697, 6699, 6702, 6704, 6705, 6706, 6708,
      6711, 6713, 6714, 6715, 6716, 6717, 6720, 6721, 6722, 6723, 6724, 6726,
      6729, 6731, 6732, 6733, 6735, 6738, 6741, 6742, 6744, 6748, 6749, 6750,
      6751, 6753, 6754, 6756, 6758, 6759, 6762, 6764, 6765, 6768, 6769, 6770,
      6771, 6774, 6776, 6777, 6778, 6780, 6783] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified44 : Checked 46137344 47185920 :=
  selected_of_check 46137344 [6759, 6762, 6765, 6768, 6769, 6771, 6774, 6775, 6776, 6777, 6780, 6782,
      6783, 6785, 6786, 6789, 6792, 6794, 6795, 6796, 6798, 6801, 6802, 6803,
      6804, 6807, 6809, 6810, 6812, 6813, 6816, 6819, 6820, 6822, 6823, 6825,
      6828, 6830, 6831, 6832, 6834, 6837, 6839, 6840, 6843, 6846, 6848, 6849,
      6850, 6853, 6855, 6857, 6858, 6859, 6866] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified45 : Checked 47185920 48234496 :=
  selected_of_check 47185920 [6834, 6837, 6843, 6846, 6849, 6850, 6852, 6854, 6857, 6858, 6859, 6861,
      6864, 6866, 6867, 6869, 6870, 6873, 6875, 6876, 6877, 6879, 6882, 6884,
      6885, 6886, 6888, 6892, 6893, 6894, 6895, 6897, 6900, 6903, 6904, 6906,
      6907, 6909, 6911, 6912, 6913, 6914, 6915, 6918, 6920, 6921, 6924, 6927,
      6930, 6931, 6936, 6938] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified46 : Checked 48234496 49283072 :=
  selected_of_check 48234496 [6912, 6915, 6920, 6921, 6923, 6927, 6930, 6931, 6933, 6936, 6937, 6938,
      6939, 6940, 6942, 6944, 6945, 6947, 6948, 6951, 6952, 6953, 6954, 6956,
      6957, 6958, 6962, 6963, 6965, 6967, 6969, 6973, 6974, 6980, 6981, 6984,
      6985, 6986, 6988, 6989, 6990, 6991, 6992, 6993, 6995, 7002, 7003] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified47 : Checked 49283072 50331648 :=
  selected_of_check 49283072 [6992, 6995, 6998, 7000, 7002, 7003, 7007, 7012, 7014, 7018, 7019, 7021,
      7022, 7023, 7026, 7028, 7033, 7035, 7037, 7040, 7044, 7047, 7051, 7055,
      7056, 7058, 7060, 7061, 7062, 7063, 7065, 7068, 7070, 7077, 7079, 7084] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified48 : Checked 50331648 51380224 :=
  selected_of_check 50331648 [7065, 7070, 7076, 7079, 7083, 7084, 7089, 7091, 7092, 7094, 7095, 7096,
      7098, 7099, 7100, 7101, 7102, 7105, 7110, 7112, 7117, 7121, 7123, 7124,
      7128, 7130, 7131, 7133, 7134, 7135, 7138, 7139, 7140, 7142, 7145, 7147,
      7156, 7160] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified49 : Checked 51380224 52428800 :=
  selected_of_check 51380224 [7142, 7147, 7149, 7152, 7154, 7156, 7157, 7161, 7166, 7167, 7168, 7169,
      7172, 7173, 7175, 7176, 7177, 7179, 7180, 7182, 7184, 7187, 7188, 7191,
      7198, 7201, 7205, 7208, 7210, 7211, 7212, 7215, 7217, 7219, 7222, 7224,
      7230, 7233] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified50 : Checked 52428800 53477376 :=
  selected_of_check 52428800 [7209, 7210, 7221, 7222, 7223, 7226, 7230, 7231, 7232, 7233, 7237, 7238,
      7241, 7242, 7243, 7245, 7250, 7252, 7254, 7257, 7259, 7261, 7263, 7264,
      7266, 7271, 7272, 7275, 7278, 7279, 7280, 7282, 7285, 7286, 7287, 7292,
      7296, 7297, 7299] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified51 : Checked 53477376 54525952 :=
  selected_of_check 53477376 [7289, 7294, 7296, 7299, 7300, 7303, 7304, 7305, 7308, 7309, 7310, 7311,
      7314, 7315, 7320, 7321, 7322, 7327, 7329, 7331, 7332, 7334, 7336, 7341,
      7342, 7345, 7347, 7348, 7349, 7352, 7353, 7355, 7356, 7358, 7359, 7362,
      7364, 7368, 7371, 7373] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified52 : Checked 54525952 55574528 :=
  selected_of_check 54525952 [7351, 7352, 7355, 7356, 7365, 7369, 7373, 7376, 7378, 7380, 7381, 7385,
      7386, 7387, 7388, 7391, 7392, 7394, 7397, 7398, 7399, 7406, 7408, 7413,
      7415, 7418, 7420, 7421, 7422, 7423, 7424, 7425, 7428, 7429, 7431, 7432,
      7436, 7441, 7443] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified53 : Checked 55574528 56623104 :=
  selected_of_check 55574528 [7428, 7436, 7439, 7443, 7446, 7448, 7450, 7451, 7453, 7454, 7455, 7457,
      7458, 7461, 7462, 7464, 7468, 7469, 7472, 7473, 7474, 7481, 7483, 7485,
      7488, 7490, 7491, 7492, 7495, 7496, 7497, 7499, 7501, 7502, 7505, 7506,
      7509, 7518] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified54 : Checked 56623104 57671680 :=
  selected_of_check 56623104 [7503, 7506, 7507, 7511, 7513, 7514, 7516, 7518, 7519, 7520, 7523, 7525,
      7527, 7528, 7530, 7534, 7537, 7538, 7541, 7546, 7547, 7549, 7551, 7552,
      7553, 7556, 7558, 7560, 7561, 7562, 7563, 7564, 7565, 7567, 7572, 7574,
      7579, 7583, 7586] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified55 : Checked 57671680 58720256 :=
  selected_of_check 57671680 [7572, 7574, 7577, 7579, 7585, 7586, 7587, 7589, 7590, 7593, 7594, 7595,
      7597, 7598, 7600, 7602, 7604, 7605, 7607, 7608, 7609, 7611, 7616, 7618,
      7623, 7627, 7628, 7630, 7631, 7633, 7635, 7638, 7639, 7640, 7642, 7644,
      7646, 7651, 7653] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified56 : Checked 58720256 59768832 :=
  selected_of_check 58720256 [7635, 7638, 7641, 7646, 7647, 7648, 7649, 7651, 7653, 7656, 7660, 7662,
      7663, 7664, 7667, 7670, 7672, 7673, 7676, 7679, 7681, 7682, 7683, 7686,
      7688, 7689, 7693, 7694, 7695, 7697, 7699, 7700, 7704, 7705, 7706, 7707,
      7708, 7712, 7714, 7718, 7719, 7723] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified57 : Checked 59768832 60817408 :=
  selected_of_check 59768832 [7704, 7714, 7716, 7719, 7721, 7723, 7725, 7726, 7727, 7728, 7730, 7731,
      7733, 7734, 7737, 7740, 7744, 7747, 7748, 7749, 7752, 7754, 7755, 7758,
      7761, 7763, 7765, 7766, 7767, 7768, 7769, 7770, 7771, 7772, 7775, 7777,
      7778, 7780, 7781, 7782, 7784, 7793] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified58 : Checked 60817408 61865984 :=
  selected_of_check 60817408 [7772, 7777, 7779, 7784, 7789, 7791, 7792, 7793, 7795, 7796, 7798, 7799,
      7800, 7803, 7804, 7807, 7808, 7810, 7815, 7817, 7821, 7824, 7825, 7826,
      7828, 7831, 7832, 7833, 7835, 7837, 7838, 7840, 7842, 7844, 7847, 7849,
      7850, 7852, 7859] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified59 : Checked 61865984 62914560 :=
  selected_of_check 61865984 [7835, 7840, 7843, 7849, 7852, 7853, 7854, 7857, 7859, 7860, 7861, 7864,
      7865, 7866, 7868, 7870, 7873, 7875, 7877, 7880, 7882, 7884, 7886, 7887,
      7891, 7894, 7895, 7898, 7899, 7901, 7902, 7903, 7904, 7905, 7908, 7909,
      7910, 7912, 7914, 7917] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified60 : Checked 62914560 63963136 :=
  selected_of_check 62914560 [7905, 7908, 7910, 7915, 7917, 7919, 7924, 7926, 7927, 7928, 7930, 7931,
      7933, 7936, 7937, 7938, 7940, 7942, 7943, 7945, 7947, 7950, 7952, 7954,
      7959, 7961, 7964, 7966, 7967, 7968, 7969, 7970, 7971, 7972, 7975, 7978,
      7979, 7980, 7985] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified61 : Checked 63963136 65011712 :=
  selected_of_check 63963136 [7971, 7980, 7985, 7987, 7989, 7992, 7993, 7994, 7996, 7997, 7998, 8001,
      8002, 8003, 8007, 8008, 8012, 8013, 8015, 8017, 8020, 8022, 8024, 8027,
      8029, 8030, 8031, 8032, 8034, 8035, 8036, 8038, 8041, 8045, 8047, 8049,
      8052] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified62 : Checked 65011712 66060288 :=
  selected_of_check 65011712 [8036, 8037, 8041, 8043, 8044, 8045, 8052, 8055, 8059, 8062, 8063, 8064,
      8066, 8067, 8068, 8069, 8070, 8071, 8073, 8074, 8078, 8080, 8081, 8085,
      8088, 8090, 8091, 8092, 8095, 8097, 8099, 8100, 8101, 8102, 8104, 8106,
      8108, 8111, 8113, 8118, 8121] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified63 : Checked 66060288 67108864 :=
  selected_of_check 66060288 [8108, 8111, 8113, 8115, 8118, 8122, 8123, 8125, 8126, 8128, 8129, 8132,
      8133, 8134, 8135, 8136, 8139, 8141, 8143, 8148, 8150, 8151, 8157, 8158,
      8160, 8162, 8163, 8165, 8166, 8167, 8168, 8169, 8170, 8173, 8174, 8176,
      8178, 8181] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified64 : Checked 67108864 68157440 :=
  selected_of_check 67108864 [8167, 8168, 8173, 8174, 8177, 8178, 8181, 8183, 8184, 8185, 8188, 8190,
      8191, 8192, 8195, 8199, 8201, 8202, 8206, 8211, 8212, 8213, 8216, 8218,
      8220, 8223, 8225, 8227, 8228, 8229, 8230, 8231, 8232, 8234, 8235, 8239,
      8244, 8245, 8246, 8253] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified65 : Checked 68157440 69206016 :=
  selected_of_check 68157440 [8228, 8232, 8235, 8238, 8239, 8244, 8245, 8246, 8251, 8253, 8254, 8255,
      8257, 8258, 8260, 8262, 8264, 8265, 8268, 8269, 8272, 8273, 8275, 8279,
      8283, 8286, 8288, 8289, 8290, 8291, 8293, 8295, 8297, 8298, 8300, 8302,
      8309, 8316] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified66 : Checked 69206016 70254592 :=
  selected_of_check 69206016 [8297, 8304, 8306, 8309, 8310, 8311, 8314, 8315, 8316, 8319, 8320, 8321,
      8322, 8323, 8327, 8328, 8329, 8330, 8332, 8335, 8337, 8339, 8342, 8344,
      8346, 8349, 8351, 8352, 8353, 8354, 8356, 8357, 8358, 8360, 8363, 8364,
      8365, 8367, 8372] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified67 : Checked 70254592 71303168 :=
  selected_of_check 70254592 [8356, 8367, 8370, 8371, 8372, 8377, 8378, 8379, 8381, 8382, 8383, 8384,
      8385, 8386, 8387, 8388, 8392, 8393, 8395, 8398, 8400, 8404, 8407, 8409,
      8411, 8412, 8414, 8415, 8416, 8418, 8419, 8421, 8422, 8423, 8425, 8426,
      8429, 8430] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified68 : Checked 71303168 72351744 :=
  selected_of_check 71303168 [8423, 8426, 8430, 8433, 8437, 8438, 8439, 8440, 8442, 8443, 8444, 8447,
      8448, 8449, 8451, 8454, 8458, 8459, 8463, 8464, 8465, 8468, 8469, 8470,
      8475, 8476, 8477, 8478, 8480, 8481, 8482, 8484, 8486, 8489, 8493, 8496,
      8497, 8498] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified69 : Checked 72351744 73400320 :=
  selected_of_check 72351744 [8480, 8484, 8487, 8489, 8491, 8496, 8498, 8500, 8503, 8506, 8507, 8509,
      8510, 8511, 8514, 8516, 8517, 8518, 8519, 8521, 8524, 8526, 8528, 8531,
      8532, 8533, 8535, 8537, 8540, 8542, 8543, 8544, 8545, 8547, 8552, 8554,
      8559, 8562, 8563] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified70 : Checked 73400320 74448896 :=
  selected_of_check 73400320 [8542, 8547, 8549, 8552, 8554, 8557, 8559, 8561, 8562, 8563, 8564, 8566,
      8568, 8569, 8570, 8573, 8574, 8577, 8580, 8584, 8587, 8591, 8592, 8596,
      8597, 8598, 8600, 8601, 8602, 8603, 8605, 8608, 8610, 8612, 8613, 8617,
      8624] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified71 : Checked 74448896 75497472 :=
  selected_of_check 74448896 [8606, 8610, 8613, 8616, 8617, 8619, 8620, 8624, 8625, 8627, 8628, 8629,
      8630, 8631, 8632, 8635, 8636, 8638, 8640, 8643, 8645, 8647, 8652, 8654,
      8657, 8658, 8660, 8661, 8662, 8664, 8667, 8668, 8671, 8672, 8673, 8675,
      8676, 8682] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified72 : Checked 75497472 76546048 :=
  selected_of_check 75497472 [8664, 8671, 8673, 8674, 8678, 8680, 8682, 8685, 8687, 8689, 8690, 8691,
      8692, 8694, 8695, 8696, 8697, 8700, 8701, 8702, 8706, 8708, 8713, 8715,
      8717, 8720, 8722, 8723, 8724, 8727, 8728, 8729, 8730, 8731, 8732, 8734,
      8739, 8741] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified73 : Checked 76546048 77594624 :=
  selected_of_check 76546048 [8722, 8723, 8724, 8729, 8731, 8738, 8741, 8744, 8745, 8746, 8748, 8749,
      8750, 8752, 8753, 8755, 8756, 8759, 8761, 8762, 8764, 8768, 8771, 8772,
      8773, 8777, 8778, 8781, 8782, 8783, 8784, 8785, 8788, 8790, 8791, 8792,
      8794, 8797, 8799] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified74 : Checked 77594624 78643200 :=
  selected_of_check 77594624 [8785, 8790, 8793, 8794, 8796, 8797, 8799, 8801, 8804, 8806, 8808, 8811,
      8813, 8814, 8815, 8818, 8821, 8822, 8825, 8826, 8827, 8829, 8832, 8834,
      8836, 8837, 8839, 8840, 8841, 8843, 8844, 8848, 8849, 8850, 8851, 8852,
      8855, 8856, 8862] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified75 : Checked 78643200 79691776 :=
  selected_of_check 78643200 [8843, 8848, 8855, 8856, 8857, 8858, 8860, 8862, 8863, 8865, 8866, 8867,
      8869, 8870, 8871, 8872, 8874, 8876, 8878, 8881, 8883, 8885, 8886, 8888,
      8889, 8891, 8892, 8893, 8898, 8899, 8900, 8902, 8904, 8906, 8907, 8909,
      8910, 8911, 8913, 8920] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified76 : Checked 79691776 80740352 :=
  selected_of_check 79691776 [8911, 8913, 8914, 8915, 8916, 8917, 8918, 8921, 8922, 8924, 8925, 8926,
      8927, 8930, 8932, 8933, 8937, 8939, 8940, 8944, 8946, 8948, 8951, 8953,
      8954, 8955, 8957, 8958, 8959, 8960, 8961, 8962, 8963, 8964, 8965, 8966,
      8969, 8970, 8974, 8980, 8981] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified77 : Checked 80740352 81788928 :=
  selected_of_check 80740352 [8962, 8965, 8966, 8969, 8971, 8974, 8975, 8976, 8980, 8981, 8983, 8984,
      8986, 8987, 8988, 8990, 8993, 8995, 8997, 8998, 9001, 9002, 9004, 9005,
      9009, 9010, 9011, 9012, 9014, 9015, 9016, 9020, 9021, 9023, 9024, 9025,
      9026, 9027, 9028, 9031] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified78 : Checked 81788928 82837504 :=
  selected_of_check 81788928 [9028, 9030, 9032, 9034, 9035, 9037, 9039, 9041, 9042, 9045, 9046, 9047,
      9049, 9050, 9053, 9054, 9055, 9057, 9058, 9060, 9064, 9065, 9067, 9069,
      9070, 9071, 9072, 9074, 9075, 9076, 9078, 9079, 9081, 9082, 9085, 9086,
      9087, 9093, 9094, 9098] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified79 : Checked 82837504 83886080 :=
  selected_of_check 82837504 [9081, 9085, 9086, 9091, 9092, 9093, 9096, 9098, 9100, 9101, 9102, 9103,
      9105, 9107, 9109, 9112, 9113, 9114, 9116, 9119, 9120, 9123, 9126, 9130,
      9131, 9133, 9134, 9135, 9137, 9138, 9140, 9142, 9144, 9148, 9149, 9151] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified80 : Checked 83886080 84934656 :=
  selected_of_check 83886080 [9135, 9140, 9142, 9147, 9148, 9149, 9151, 9156, 9157, 9158, 9159, 9160,
      9162, 9163, 9164, 9165, 9167, 9168, 9169, 9170, 9175, 9179, 9181, 9182,
      9184, 9185, 9186, 9188, 9189, 9190, 9191, 9192, 9193, 9196, 9197, 9200,
      9207, 9212] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified81 : Checked 84934656 85983232 :=
  selected_of_check 84934656 [9191, 9196, 9198, 9200, 9203, 9206, 9207, 9209, 9210, 9212, 9213, 9214,
      9215, 9217, 9221, 9222, 9224, 9225, 9226, 9228, 9232, 9233, 9235, 9236,
      9237, 9240, 9241, 9243, 9244, 9245, 9246, 9247, 9250, 9251, 9252, 9254,
      9255, 9256, 9259, 9263, 9268] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified82 : Checked 85983232 87031808 :=
  selected_of_check 85983232 [9247, 9250, 9252, 9256, 9261, 9263, 9266, 9267, 9269, 9270, 9272, 9273,
      9275, 9276, 9277, 9278, 9280, 9284, 9285, 9286, 9287, 9288, 9289, 9291,
      9294, 9295, 9296, 9298, 9301, 9302, 9303, 9305, 9306, 9309, 9310, 9311,
      9312, 9313, 9315, 9317, 9320, 9324] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified83 : Checked 87031808 88080384 :=
  selected_of_check 87031808 [9305, 9307, 9310, 9317, 9318, 9321, 9322, 9323, 9324, 9326, 9328, 9329,
      9331, 9332, 9333, 9334, 9335, 9336, 9338, 9340, 9343, 9345, 9350, 9351,
      9354, 9355, 9357, 9359, 9360, 9361, 9362, 9364, 9366, 9367, 9369, 9371,
      9372, 9375, 9376, 9379, 9380] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified84 : Checked 88080384 89128960 :=
  selected_of_check 88080384 [9361, 9362, 9365, 9369, 9371, 9373, 9375, 9377, 9378, 9380, 9382, 9384,
      9386, 9387, 9388, 9389, 9390, 9391, 9393, 9394, 9399, 9401, 9405, 9406,
      9408, 9409, 9410, 9412, 9413, 9415, 9417, 9419, 9420, 9421, 9422, 9424,
      9426, 9427, 9428, 9431, 9438] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified85 : Checked 89128960 90177536 :=
  selected_of_check 89128960 [9422, 9424, 9427, 9431, 9432, 9433, 9434, 9435, 9438, 9441, 9442, 9443,
      9445, 9446, 9448, 9450, 9451, 9452, 9454, 9455, 9456, 9457, 9459, 9464,
      9465, 9466, 9467, 9468, 9470, 9471, 9473, 9474, 9476, 9477, 9478, 9479,
      9482, 9483, 9485, 9490] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified86 : Checked 90177536 91226112 :=
  selected_of_check 90177536 [9471, 9472, 9477, 9478, 9481, 9483, 9487, 9488, 9490, 9492, 9493, 9496,
      9497, 9498, 9499, 9501, 9502, 9503, 9504, 9506, 9507, 9508, 9511, 9513,
      9514, 9515, 9518, 9522, 9523, 9524, 9525, 9526, 9527, 9529, 9532, 9533,
      9534, 9536, 9537, 9540, 9541, 9548, 9549] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified87 : Checked 91226112 92274688 :=
  selected_of_check 91226112 [9529, 9532, 9534, 9536, 9538, 9541, 9542, 9543, 9545, 9547, 9548, 9549,
      9552, 9553, 9554, 9555, 9556, 9559, 9560, 9562, 9564, 9567, 9569, 9571,
      9573, 9574, 9575, 9576, 9578, 9580, 9581, 9582, 9584, 9585, 9586, 9587,
      9588, 9590, 9592, 9595, 9596, 9597, 9599] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified88 : Checked 92274688 93323264 :=
  selected_of_check 92274688 [9586, 9589, 9592, 9593, 9595, 9596, 9597, 9598, 9599, 9602, 9604, 9606,
      9607, 9609, 9611, 9613, 9617, 9618, 9620, 9621, 9622, 9623, 9624, 9625,
      9626, 9628, 9630, 9631, 9632, 9633, 9634, 9635, 9636, 9637, 9639, 9640,
      9641, 9644, 9646, 9648, 9651] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified89 : Checked 93323264 94371840 :=
  selected_of_check 93323264 [9639, 9640, 9644, 9648, 9649, 9651, 9652, 9653, 9657, 9658, 9659, 9660,
      9661, 9662, 9663, 9664, 9665, 9666, 9669, 9672, 9673, 9676, 9679, 9680,
      9683, 9685, 9686, 9688, 9690, 9691, 9694, 9695, 9696, 9697, 9698, 9701,
      9702, 9703, 9704, 9707, 9710] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified90 : Checked 94371840 95420416 :=
  selected_of_check 94371840 [9694, 9695, 9697, 9698, 9702, 9703, 9705, 9706, 9707, 9709, 9710, 9713,
      9714, 9716, 9717, 9718, 9721, 9723, 9724, 9725, 9728, 9732, 9735, 9736,
      9737, 9739, 9740, 9742, 9743, 9745, 9746, 9747, 9749, 9750, 9751, 9753,
      9754, 9756, 9758, 9763] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified91 : Checked 95420416 96468992 :=
  selected_of_check 95420416 [9749, 9751, 9755, 9756, 9758, 9760, 9763, 9764, 9765, 9767, 9768, 9769,
      9771, 9772, 9773, 9774, 9775, 9776, 9778, 9779, 9780, 9781, 9784, 9786,
      9787, 9791, 9793, 9794, 9795, 9796, 9797, 9798, 9800, 9801, 9802, 9804,
      9805, 9806, 9807, 9809, 9812] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified92 : Checked 96468992 97517568 :=
  selected_of_check 96468992 [9802, 9805, 9806, 9807, 9808, 9809, 9812, 9813, 9816, 9819, 9822, 9823,
      9824, 9825, 9826, 9828, 9829, 9830, 9831, 9832, 9833, 9835, 9837, 9840,
      9841, 9842, 9844, 9848, 9849, 9850, 9851, 9852, 9853, 9855, 9856, 9860,
      9861, 9862, 9863, 9868, 9869] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified93 : Checked 97517568 98566144 :=
  selected_of_check 97517568 [9853, 9854, 9855, 9861, 9862, 9863, 9866, 9868, 9870, 9872, 9873, 9874,
      9875, 9877, 9878, 9879, 9881, 9882, 9883, 9886, 9889, 9890, 9893, 9894,
      9896, 9897, 9900, 9901, 9902, 9903, 9905, 9906, 9907, 9908, 9909, 9910,
      9911, 9912, 9914, 9917, 9921] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified94 : Checked 98566144 99614720 :=
  selected_of_check 98566144 [9904, 9906, 9912, 9914, 9917, 9918, 9919, 9921, 9923, 9925, 9926, 9927,
      9928, 9930, 9931, 9932, 9933, 9934, 9935, 9936, 9938, 9940, 9941, 9945,
      9947, 9949, 9952, 9954, 9955, 9956, 9957, 9958, 9959, 9960, 9961, 9962,
      9963, 9967, 9968, 9970, 9973, 9976] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified95 : Checked 99614720 100663296 :=
  selected_of_check 99614720 [9959, 9963, 9966, 9971, 9972, 9973, 9974, 9976, 9977, 9978, 9979, 9980,
      9982, 9983, 9984, 9987, 9988, 9989, 9991, 9993, 9994, 9995, 9996, 9997,
      9998, 10002, 10003, 10004, 10005, 10006, 10010, 10011, 10012, 10013, 10015, 10017,
      10018, 10021, 10022, 10024, 10025, 10026] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified96 : Checked 100663296 101711872 :=
  selected_of_check 100663296 [10013, 10014, 10015, 10016, 10017, 10018, 10020, 10022, 10026, 10029, 10031, 10032,
      10033, 10036, 10037, 10038, 10039, 10040, 10041, 10042, 10043, 10047, 10049, 10050,
      10054, 10057, 10058, 10059, 10060, 10061, 10063, 10064, 10065, 10066, 10068, 10071,
      10072, 10073, 10075, 10076, 10080] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified97 : Checked 101711872 102760448 :=
  selected_of_check 101711872 [10066, 10071, 10072, 10073, 10075, 10076, 10077, 10079, 10080, 10081, 10082, 10083,
      10084, 10085, 10086, 10087, 10090, 10092, 10094, 10096, 10099, 10101, 10102, 10103,
      10105, 10106, 10108, 10109, 10110, 10111, 10112, 10113, 10115, 10116, 10117, 10118,
      10119, 10120, 10121, 10124, 10125, 10127, 10128] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified98 : Checked 102760448 103809024 :=
  selected_of_check 102760448 [10115, 10124, 10125, 10127, 10128, 10131, 10132, 10133, 10134, 10135, 10136, 10137,
      10138, 10141, 10142, 10143, 10145, 10147, 10148, 10150, 10152, 10153, 10154, 10156,
      10157, 10159, 10160, 10163, 10164, 10165, 10166, 10167, 10169, 10170, 10171, 10172,
      10173, 10176, 10178, 10179, 10180, 10183] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified99 : Checked 103809024 104857600 :=
  selected_of_check 103809024 [10170, 10171, 10175, 10176, 10177, 10178, 10180, 10182, 10183, 10185, 10186, 10187,
      10189, 10190, 10191, 10192, 10194, 10195, 10197, 10200, 10201, 10202, 10203, 10204,
      10205, 10206, 10208, 10211, 10212, 10213, 10214, 10215, 10216, 10217, 10218, 10219,
      10220, 10222, 10225, 10227, 10228, 10229, 10234, 10237] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified100 : Checked 104857600 105906176 :=
  selected_of_check 104857600 [10224, 10225, 10226, 10227, 10229, 10230, 10233, 10234, 10236, 10237, 10238, 10240,
      10241, 10244, 10245, 10246, 10247, 10248, 10249, 10251, 10252, 10253, 10256, 10257,
      10260, 10262, 10264, 10266, 10267, 10268, 10269, 10270, 10271, 10273, 10274, 10276,
      10277, 10278, 10281, 10286] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified101 : Checked 105906176 106954752 :=
  selected_of_check 105906176 [10267, 10269, 10271, 10273, 10274, 10278, 10279, 10281, 10282, 10285, 10286, 10288,
      10290, 10291, 10292, 10293, 10295, 10297, 10299, 10302, 10304, 10306, 10307, 10308,
      10309, 10310, 10311, 10312, 10313, 10314, 10317, 10318, 10319, 10320, 10322, 10323,
      10325, 10326, 10327, 10329, 10330, 10333, 10334, 10337] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified102 : Checked 106954752 108003328 :=
  selected_of_check 106954752 [10330, 10332, 10333, 10334, 10335, 10336, 10337, 10339, 10340, 10341, 10343, 10344,
      10345, 10346, 10348, 10350, 10351, 10354, 10355, 10358, 10359, 10361, 10362, 10365,
      10367, 10368, 10369, 10370, 10372, 10374, 10376, 10378, 10379, 10380, 10381, 10384,
      10388, 10389, 10391] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified103 : Checked 108003328 109051904 :=
  selected_of_check 108003328 [10374, 10376, 10379, 10380, 10381, 10383, 10385, 10388, 10389, 10390, 10391, 10392,
      10395, 10396, 10397, 10400, 10401, 10402, 10405, 10406, 10407, 10409, 10410, 10411,
      10414, 10416, 10417, 10418, 10419, 10420, 10421, 10423, 10424, 10425, 10426, 10427,
      10428, 10429, 10432, 10435] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified104 : Checked 109051904 110100480 :=
  selected_of_check 109051904 [10421, 10424, 10431, 10432, 10434, 10435, 10436, 10437, 10439, 10440, 10441, 10442,
      10443, 10444, 10445, 10446, 10448, 10449, 10450, 10451, 10453, 10455, 10456, 10457,
      10458, 10460, 10464, 10465, 10466, 10467, 10468, 10469, 10471, 10472, 10473, 10475,
      10476, 10477, 10478, 10480, 10481, 10484, 10486, 10488, 10491] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified105 : Checked 110100480 111149056 :=
  selected_of_check 110100480 [10472, 10477, 10480, 10482, 10483, 10484, 10486, 10487, 10488, 10489, 10491, 10493,
      10495, 10497, 10498, 10500, 10501, 10502, 10504, 10505, 10506, 10508, 10509, 10510,
      10511, 10513, 10516, 10517, 10518, 10519, 10520, 10521, 10523, 10525, 10526, 10527,
      10528, 10530, 10532, 10534, 10535] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified106 : Checked 111149056 112197632 :=
  selected_of_check 111149056 [10525, 10526, 10527, 10528, 10530, 10533, 10534, 10535, 10537, 10538, 10539, 10541,
      10542, 10543, 10544, 10545, 10549, 10550, 10554, 10556, 10557, 10559, 10560, 10561,
      10563, 10564, 10565, 10566, 10567, 10568, 10570, 10571, 10572, 10573, 10574, 10575,
      10576, 10578, 10579, 10583, 10584, 10586] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified107 : Checked 112197632 113246208 :=
  selected_of_check 112197632 [10571, 10572, 10577, 10579, 10580, 10581, 10582, 10583, 10586, 10587, 10589, 10590,
      10591, 10592, 10593, 10594, 10596, 10598, 10599, 10600, 10603, 10605, 10607, 10608,
      10609, 10610, 10611, 10612, 10614, 10615, 10619, 10620, 10621, 10622, 10623, 10624,
      10625, 10626, 10627, 10629, 10630, 10631, 10632, 10633, 10634, 10638] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified108 : Checked 113246208 114294784 :=
  selected_of_check 113246208 [10626, 10627, 10628, 10629, 10630, 10631, 10633, 10634, 10637, 10638, 10640, 10641,
      10642, 10643, 10645, 10647, 10648, 10649, 10652, 10653, 10654, 10656, 10659, 10660,
      10663, 10664, 10665, 10666, 10667, 10668, 10669, 10670, 10671, 10673, 10675, 10676,
      10677, 10678, 10680, 10681, 10682, 10685] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified109 : Checked 114294784 115343360 :=
  selected_of_check 114294784 [10673, 10674, 10680, 10681, 10682, 10684, 10685, 10686, 10687, 10688, 10689, 10691,
      10693, 10694, 10695, 10696, 10697, 10698, 10699, 10701, 10702, 10703, 10704, 10705,
      10706, 10708, 10709, 10710, 10713, 10714, 10715, 10717, 10718, 10719, 10720, 10722,
      10724, 10725, 10726, 10727, 10728, 10729, 10731] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified110 : Checked 115343360 116391936 :=
  selected_of_check 115343360 [10725, 10726, 10728, 10729, 10731, 10732, 10733, 10734, 10735, 10736, 10737, 10740,
      10741, 10742, 10743, 10744, 10747, 10748, 10749, 10750, 10751, 10752, 10754, 10756,
      10757, 10758, 10759, 10761, 10762, 10763, 10764, 10765, 10766, 10768, 10772, 10773,
      10774, 10775, 10776, 10777, 10779, 10780, 10781] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified111 : Checked 116391936 117440512 :=
  selected_of_check 116391936 [10770, 10774, 10775, 10777, 10778, 10780, 10781, 10783, 10784, 10785, 10786, 10787,
      10788, 10790, 10791, 10792, 10795, 10796, 10798, 10799, 10801, 10802, 10803, 10805,
      10808, 10809, 10810, 10811, 10812, 10813, 10814, 10816, 10817, 10818, 10819, 10820,
      10821, 10822, 10823, 10824, 10827, 10829, 10832, 10833] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified112 : Checked 117440512 118489088 :=
  selected_of_check 117440512 [10823, 10824, 10825, 10827, 10828, 10829, 10831, 10832, 10834, 10835, 10836, 10838,
      10839, 10841, 10842, 10843, 10845, 10846, 10847, 10849, 10850, 10851, 10852, 10854,
      10856, 10857, 10858, 10859, 10860, 10861, 10862, 10863, 10864, 10865, 10866, 10867,
      10868, 10869, 10871, 10872, 10876, 10883] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified113 : Checked 118489088 119537664 :=
  selected_of_check 118489088 [10866, 10867, 10869, 10871, 10873, 10874, 10876, 10878, 10880, 10882, 10883, 10884,
      10885, 10886, 10887, 10889, 10891, 10894, 10896, 10897, 10900, 10901, 10902, 10903,
      10904, 10905, 10906, 10907, 10908, 10909, 10911, 10912, 10913, 10915, 10918, 10920,
      10922, 10923, 10924, 10927, 10929] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified114 : Checked 119537664 120586240 :=
  selected_of_check 119537664 [10913, 10917, 10919, 10920, 10922, 10923, 10926, 10927, 10928, 10929, 10930, 10932,
      10933, 10934, 10935, 10936, 10937, 10938, 10939, 10941, 10942, 10944, 10945, 10946,
      10948, 10949, 10950, 10953, 10955, 10956, 10957, 10958, 10959, 10960, 10961, 10962,
      10963, 10964, 10965, 10966, 10967, 10970, 10971, 10975] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified115 : Checked 120586240 121634816 :=
  selected_of_check 120586240 [10962, 10963, 10968, 10970, 10971, 10972, 10973, 10974, 10975, 10976, 10977, 10978,
      10979, 10981, 10982, 10983, 10985, 10986, 10988, 10989, 10990, 10992, 10993, 10994,
      10995, 10996, 10997, 10999, 11001, 11004, 11005, 11006, 11007, 11008, 11009, 11010,
      11011, 11012, 11013, 11015, 11016, 11017, 11018, 11019, 11022, 11026] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified116 : Checked 121634816 122683392 :=
  selected_of_check 121634816 [11010, 11011, 11013, 11014, 11016, 11017, 11018, 11023, 11025, 11026, 11027, 11028,
      11029, 11030, 11032, 11033, 11034, 11036, 11037, 11038, 11040, 11041, 11045, 11048,
      11049, 11050, 11051, 11052, 11053, 11054, 11055, 11056, 11058, 11059, 11060, 11062,
      11063, 11065, 11067, 11073] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified117 : Checked 122683392 123731968 :=
  selected_of_check 122683392 [11058, 11059, 11060, 11065, 11067, 11069, 11070, 11071, 11072, 11073, 11074, 11075,
      11076, 11077, 11079, 11080, 11081, 11082, 11083, 11087, 11088, 11089, 11092, 11093,
      11094, 11095, 11096, 11098, 11099, 11100, 11102, 11103, 11104, 11105, 11106, 11107,
      11109, 11110, 11111, 11113, 11114, 11117] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified118 : Checked 123731968 124780544 :=
  selected_of_check 123731968 [11104, 11109, 11110, 11111, 11115, 11116, 11117, 11118, 11119, 11120, 11121, 11122,
      11124, 11125, 11126, 11127, 11128, 11131, 11132, 11135, 11137, 11138, 11139, 11140,
      11142, 11143, 11144, 11146, 11147, 11148, 11149, 11150, 11151, 11153, 11156, 11157,
      11158, 11159, 11160, 11161, 11164] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified119 : Checked 124780544 125829120 :=
  selected_of_check 124780544 [11153, 11157, 11158, 11159, 11160, 11163, 11165, 11166, 11168, 11169, 11170, 11171,
      11172, 11173, 11175, 11176, 11177, 11179, 11180, 11181, 11183, 11184, 11186, 11188,
      11191, 11192, 11193, 11194, 11195, 11196, 11198, 11199, 11200, 11202, 11203, 11204,
      11205, 11206, 11209, 11212, 11215] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified120 : Checked 125829120 126877696 :=
  selected_of_check 125829120 [11199, 11201, 11205, 11206, 11207, 11208, 11209, 11210, 11212, 11213, 11214, 11215,
      11216, 11217, 11219, 11220, 11221, 11223, 11224, 11226, 11227, 11230, 11231, 11232,
      11233, 11234, 11235, 11236, 11237, 11238, 11239, 11241, 11242, 11243, 11244, 11245,
      11246, 11247, 11248, 11249, 11250, 11251, 11254, 11257, 11258, 11263] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified121 : Checked 126877696 127926272 :=
  selected_of_check 126877696 [11247, 11249, 11250, 11252, 11254, 11255, 11256, 11257, 11258, 11259, 11260, 11261,
      11263, 11265, 11268, 11270, 11271, 11272, 11275, 11276, 11277, 11278, 11279, 11280,
      11281, 11282, 11283, 11285, 11286, 11287, 11288, 11289, 11290, 11291, 11293, 11294,
      11296, 11297, 11298, 11300, 11301, 11303, 11308] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified122 : Checked 127926272 128974848 :=
  selected_of_check 127926272 [11291, 11293, 11295, 11296, 11298, 11300, 11302, 11303, 11304, 11305, 11307, 11308,
      11309, 11311, 11312, 11313, 11314, 11315, 11317, 11318, 11319, 11320, 11324, 11325,
      11326, 11328, 11329, 11330, 11331, 11333, 11334, 11335, 11336, 11337, 11338, 11340,
      11342, 11343, 11344, 11349] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified123 : Checked 128974848 130023424 :=
  selected_of_check 128974848 [11344, 11345, 11349, 11350, 11351, 11352, 11356, 11357, 11358, 11359, 11361, 11365,
      11366, 11368, 11371, 11372, 11375, 11377, 11378, 11379, 11380, 11382, 11384, 11385,
      11387, 11388, 11394, 11399] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified124 : Checked 130023424 131072000 :=
  selected_of_check 130023424 [11386, 11387, 11393, 11396, 11398, 11400, 11401, 11403, 11405, 11406, 11407, 11408,
      11410, 11412, 11413, 11415, 11419, 11420, 11421, 11422, 11423, 11424, 11426, 11427,
      11428, 11429, 11433, 11435, 11436, 11440, 11441, 11442] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified125 : Checked 131072000 132120576 :=
  selected_of_check 131072000 [11431, 11434, 11441, 11442, 11445, 11447, 11448, 11449, 11450, 11452, 11453, 11454,
      11455, 11456, 11457, 11459, 11461, 11462, 11466, 11468, 11469, 11470, 11473, 11475,
      11476, 11477, 11478, 11480, 11483, 11484, 11492] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified126 : Checked 132120576 133169152 :=
  selected_of_check 132120576 [11475, 11480, 11483, 11489, 11490, 11491, 11492, 11494, 11496, 11497, 11498, 11499,
      11501, 11503, 11504, 11505, 11506, 11508, 11512, 11513, 11515, 11518, 11519, 11520,
      11522, 11524, 11525, 11527, 11529, 11531, 11532] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified127 : Checked 133169152 134217728 :=
  selected_of_check 133169152 [11525, 11526, 11531, 11532, 11533, 11536, 11538, 11539, 11540, 11543, 11545, 11548,
      11552, 11553, 11555, 11557, 11560, 11561, 11562, 11564, 11565, 11566, 11567, 11568,
      11569, 11573, 11574, 11575, 11582] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified128 : Checked 134217728 135266304 :=
  selected_of_check 134217728 [11566, 11571, 11574, 11580, 11581, 11582, 11583, 11585, 11587, 11588, 11589, 11590,
      11592, 11595, 11596, 11597, 11599, 11602, 11603, 11604, 11606, 11607, 11608, 11609,
      11610, 11611, 11613, 11616, 11617, 11618, 11623] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified129 : Checked 135266304 136314880 :=
  selected_of_check 135266304 [11611, 11615, 11616, 11617, 11618, 11620, 11624, 11627, 11629, 11630, 11631, 11636,
      11637, 11638, 11639, 11641, 11644, 11646, 11648, 11651, 11652, 11653, 11655, 11657,
      11658, 11659, 11660, 11662, 11664, 11666, 11669, 11671] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified130 : Checked 136314880 137363456 :=
  selected_of_check 136314880 [11658, 11660, 11669, 11671, 11672, 11673, 11674, 11675, 11676, 11677, 11678, 11679,
      11680, 11681, 11685, 11686, 11688, 11690, 11691, 11692, 11694, 11695, 11697, 11699,
      11700, 11701, 11702, 11704, 11713, 11714, 11716] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified131 : Checked 137363456 138412032 :=
  selected_of_check 137363456 [11704, 11707, 11711, 11714, 11715, 11718, 11720, 11721, 11722, 11723, 11725, 11727,
      11729, 11730, 11734, 11735, 11736, 11737, 11739, 11742, 11743, 11744, 11746, 11749,
      11750, 11753, 11755, 11758] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified132 : Checked 138412032 139460608 :=
  selected_of_check 138412032 [11746, 11747, 11749, 11751, 11756, 11757, 11760, 11762, 11763, 11764, 11765, 11766,
      11769, 11770, 11771, 11772, 11777, 11778, 11779, 11781, 11784, 11785, 11788, 11790,
      11791, 11792, 11793, 11795, 11797, 11799, 11800, 11802] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified133 : Checked 139460608 140509184 :=
  selected_of_check 139460608 [11797, 11800, 11802, 11804, 11805, 11806, 11807, 11809, 11811, 11812, 11813, 11818,
      11820, 11821, 11825, 11826, 11827, 11828, 11830, 11832, 11833, 11834, 11835, 11837,
      11839, 11840, 11841, 11846, 11848] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified134 : Checked 140509184 141557760 :=
  selected_of_check 140509184 [11834, 11837, 11842, 11846, 11847, 11848, 11849, 11851, 11853, 11854, 11855, 11858,
      11860, 11861, 11862, 11867, 11868, 11869, 11874, 11875, 11876, 11877, 11879, 11881,
      11882, 11883, 11884, 11886, 11887, 11888, 11891] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified135 : Checked 141557760 142606336 :=
  selected_of_check 141557760 [11882, 11883, 11888, 11890, 11891, 11895, 11896, 11897, 11898, 11900, 11902, 11903,
      11904, 11907, 11909, 11910, 11914, 11917, 11918, 11919, 11921, 11922, 11924, 11925,
      11926, 11928, 11930, 11931, 11933, 11935, 11938] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified136 : Checked 142606336 143654912 :=
  selected_of_check 142606336 [11925, 11930, 11932, 11933, 11935, 11937, 11938, 11939, 11940, 11944, 11945, 11947,
      11951, 11952, 11953, 11954, 11956, 11958, 11959, 11960, 11963, 11965, 11966, 11967,
      11968, 11970, 11973, 11974, 11975, 11979] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified137 : Checked 143654912 144703488 :=
  selected_of_check 143654912 [11968, 11973, 11974, 11975, 11977, 11980, 11981, 11984, 11986, 11987, 11988, 11989,
      11991, 11993, 11994, 11995, 11996, 11998, 12001, 12002, 12005, 12007, 12008, 12009,
      12010, 12011, 12012, 12014, 12015, 12016, 12019, 12022, 12023] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified138 : Checked 144703488 145752064 :=
  selected_of_check 144703488 [12014, 12015, 12021, 12022, 12023, 12026, 12028, 12029, 12030, 12031, 12036, 12037,
      12038, 12039, 12040, 12042, 12043, 12047, 12049, 12050, 12051, 12052, 12054, 12056,
      12057, 12058, 12061, 12065, 12071] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified139 : Checked 145752064 146800640 :=
  selected_of_check 145752064 [12058, 12059, 12063, 12064, 12066, 12068, 12071, 12072, 12073, 12075, 12077, 12078,
      12079, 12082, 12084, 12085, 12086, 12087, 12088, 12092, 12093, 12094, 12096, 12097,
      12098, 12099, 12100, 12101, 12105, 12106, 12107] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified140 : Checked 146800640 147849216 :=
  selected_of_check 146800640 [12098, 12103, 12106, 12107, 12109, 12110, 12112, 12113, 12114, 12115, 12117, 12120,
      12121, 12124, 12125, 12126, 12127, 12129, 12133, 12134, 12135, 12136, 12138, 12140,
      12141, 12142, 12143, 12144, 12145, 12147, 12149, 12154] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified141 : Checked 147849216 148897792 :=
  selected_of_check 147849216 [12142, 12143, 12145, 12150, 12152, 12155, 12156, 12157, 12159, 12162, 12163, 12164,
      12166, 12169, 12170, 12173, 12174, 12177, 12178, 12180, 12182, 12183, 12185, 12187,
      12189, 12190, 12191, 12192, 12194] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified142 : Checked 148897792 149946368 :=
  selected_of_check 148897792 [12184, 12188, 12194, 12196, 12197, 12198, 12199, 12201, 12203, 12204, 12205, 12208,
      12210, 12211, 12212, 12213, 12217, 12218, 12219, 12222, 12223, 12224, 12225, 12226,
      12227, 12229, 12231, 12232, 12233, 12234] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified143 : Checked 149946368 150994944 :=
  selected_of_check 149946368 [12232, 12233, 12234, 12238, 12240, 12241, 12243, 12245, 12246, 12247, 12248, 12250,
      12253, 12254, 12257, 12259, 12260, 12261, 12262, 12265, 12266, 12267, 12268, 12269,
      12271, 12273, 12274, 12275, 12276, 12278, 12282] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified144 : Checked 150994944 152043520 :=
  selected_of_check 150994944 [12273, 12274, 12280, 12282, 12283, 12285, 12287, 12288, 12289, 12290, 12294, 12295,
      12296, 12299, 12301, 12302, 12303, 12304, 12306, 12308, 12309, 12310, 12311, 12313,
      12315, 12316, 12317, 12318, 12320, 12321, 12322, 12323] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified145 : Checked 152043520 153092096 :=
  selected_of_check 152043520 [12313, 12316, 12323, 12324, 12325, 12329, 12330, 12331, 12332, 12334, 12336, 12337,
      12338, 12341, 12344, 12345, 12346, 12348, 12350, 12351, 12352, 12353, 12355, 12357,
      12358, 12359, 12362, 12364, 12366] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified146 : Checked 153092096 154140672 :=
  selected_of_check 153092096 [12355, 12358, 12359, 12362, 12364, 12366, 12369, 12371, 12373, 12374, 12376, 12378,
      12379, 12380, 12381, 12383, 12387, 12390, 12392, 12393, 12394, 12395, 12397, 12399,
      12400, 12401, 12402, 12404, 12406, 12407, 12413] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified147 : Checked 154140672 155189248 :=
  selected_of_check 154140672 [12399, 12400, 12406, 12408, 12409, 12411, 12413, 12414, 12415, 12416, 12418, 12420,
      12421, 12422, 12423, 12425, 12427, 12428, 12430, 12434, 12435, 12436, 12437, 12439,
      12441, 12442, 12443, 12446, 12448, 12450, 12451] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified148 : Checked 155189248 156237824 :=
  selected_of_check 155189248 [12444, 12446, 12448, 12449, 12450, 12451, 12453, 12455, 12456, 12457, 12458, 12460,
      12463, 12464, 12465, 12467, 12470, 12471, 12472, 12474, 12477, 12478, 12479, 12481,
      12483, 12484, 12485, 12486, 12488, 12490, 12491, 12492] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified149 : Checked 156237824 157286400 :=
  selected_of_check 156237824 [12483, 12484, 12486, 12488, 12491, 12492, 12493, 12497, 12498, 12499, 12500, 12504,
      12505, 12506, 12507, 12509, 12513, 12514, 12515, 12516, 12518, 12519, 12520, 12521,
      12522, 12523, 12525, 12526, 12527, 12532, 12534, 12535] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified150 : Checked 157286400 158334976 :=
  selected_of_check 157286400 [12524, 12527, 12528, 12534, 12535, 12537, 12540, 12541, 12542, 12544, 12546, 12547,
      12548, 12551, 12553, 12555, 12556, 12558, 12560, 12561, 12562, 12563, 12565, 12567,
      12568, 12569, 12570, 12573, 12574, 12576] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified151 : Checked 158334976 159383552 :=
  selected_of_check 158334976 [12568, 12569, 12572, 12575, 12576, 12579, 12581, 12582, 12583, 12584, 12586, 12588,
      12589, 12590, 12593, 12595, 12598, 12600, 12602, 12603, 12604, 12605, 12606, 12607,
      12609, 12610, 12611, 12612, 12616] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified152 : Checked 159383552 160432128 :=
  selected_of_check 159383552 [12607, 12608, 12610, 12617, 12618, 12621, 12623, 12624, 12625, 12626, 12628, 12630,
      12631, 12632, 12635, 12637, 12638, 12639, 12642, 12644, 12645, 12646, 12647, 12649,
      12651, 12652, 12653, 12654, 12658, 12660, 12661] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified153 : Checked 160432128 161480704 :=
  selected_of_check 160432128 [12652, 12653, 12654, 12656, 12658, 12661, 12663, 12665, 12666, 12667, 12668, 12672,
      12673, 12674, 12675, 12677, 12680, 12681, 12682, 12684, 12686, 12687, 12688, 12689,
      12691, 12694, 12695, 12696, 12698, 12701] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified154 : Checked 161480704 162529280 :=
  selected_of_check 161480704 [12694, 12695, 12696, 12700, 12701, 12702, 12703, 12707, 12708, 12709, 12710, 12712,
      12714, 12715, 12716, 12717, 12719, 12723, 12724, 12725, 12726, 12727, 12728, 12729,
      12730, 12733, 12735, 12736, 12737, 12740] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified155 : Checked 162529280 163577856 :=
  selected_of_check 162529280 [12730, 12731, 12734, 12738, 12740, 12742, 12743, 12744, 12745, 12749, 12750, 12751,
      12752, 12754, 12757, 12758, 12761, 12763, 12764, 12765, 12768, 12770, 12771, 12772,
      12773, 12775, 12778, 12779, 12780, 12781, 12783, 12784] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified156 : Checked 163577856 164626432 :=
  selected_of_check 163577856 [12772, 12773, 12780, 12784, 12785, 12786, 12787, 12789, 12790, 12791, 12792, 12793,
      12794, 12800, 12801, 12802, 12803, 12805, 12806, 12807, 12810, 12812, 12813, 12814,
      12815, 12817, 12819, 12820, 12821, 12824] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified157 : Checked 164626432 165675008 :=
  selected_of_check 164626432 [12812, 12813, 12817, 12819, 12820, 12824, 12826, 12827, 12828, 12829, 12831, 12833,
      12834, 12835, 12838, 12840, 12841, 12842, 12843, 12847, 12849, 12850, 12851, 12852,
      12854, 12855, 12856, 12857, 12859, 12861, 12862, 12865] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified158 : Checked 165675008 166723584 :=
  selected_of_check 165675008 [12859, 12862, 12863, 12866, 12868, 12869, 12870, 12871, 12873, 12876, 12877, 12878,
      12880, 12882, 12883, 12884, 12885, 12886, 12889, 12891, 12892, 12894, 12896, 12897,
      12898, 12899, 12903, 12905, 12906] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified159 : Checked 166723584 167772160 :=
  selected_of_check 166723584 [12898, 12899, 12904, 12905, 12906, 12908, 12910, 12911, 12912, 12913, 12915, 12917,
      12918, 12919, 12920, 12922, 12924, 12925, 12927, 12931, 12932, 12933, 12934, 12936,
      12938, 12939, 12940, 12941, 12943, 12950] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified160 : Checked 167772160 168820736 :=
  selected_of_check 167772160 [12939, 12940, 12941, 12943, 12944, 12947, 12948, 12949, 12950, 12952, 12953, 12954,
      12957, 12959, 12960, 12961, 12964, 12966, 12967, 12968, 12969, 12973, 12974, 12975,
      12976, 12978, 12979, 12980, 12981, 12982, 12983, 12985] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified161 : Checked 168820736 169869312 :=
  selected_of_check 168820736 [12980, 12981, 12987, 12988, 12989, 12990, 12992, 12995, 12996, 12997, 12998, 12999,
      13001, 13002, 13003, 13004, 13007, 13008, 13009, 13010, 13011, 13013, 13015, 13016,
      13017, 13018, 13020, 13022, 13024, 13027, 13029] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified162 : Checked 169869312 170917888 :=
  selected_of_check 169869312 [13016, 13018, 13023, 13027, 13029, 13030, 13031, 13032, 13034, 13036, 13037, 13038,
      13039, 13041, 13043, 13045, 13046, 13048, 13050, 13051, 13052, 13053, 13055, 13057,
      13058, 13059, 13060, 13062, 13064, 13066, 13069] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified163 : Checked 170917888 171966464 :=
  selected_of_check 170917888 [13062, 13066, 13067, 13069, 13071, 13072, 13073, 13074, 13076, 13079, 13080, 13083,
      13085, 13086, 13087, 13088, 13090, 13092, 13093, 13094, 13095, 13099, 13100, 13101,
      13102, 13106, 13107, 13108, 13109] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified164 : Checked 171966464 173015040 :=
  selected_of_check 171966464 [13100, 13101, 13104, 13106, 13107, 13108, 13111, 13113, 13114, 13115, 13117, 13118,
      13120, 13121, 13122, 13125, 13127, 13128, 13129, 13132, 13134, 13135, 13136, 13137,
      13139, 13141, 13142, 13143, 13144, 13148] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified165 : Checked 173015040 174063616 :=
  selected_of_check 173015040 [13136, 13142, 13143, 13144, 13146, 13149, 13150, 13153, 13155, 13156, 13157, 13158,
      13160, 13162, 13163, 13165, 13167, 13169, 13170, 13171, 13172, 13174, 13176, 13177,
      13178, 13179, 13181, 13185, 13188, 13191] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified166 : Checked 174063616 175112192 :=
  selected_of_check 174063616 [13180, 13181, 13184, 13188, 13190, 13191, 13192, 13193, 13195, 13197, 13198, 13200,
      13202, 13204, 13205, 13206, 13207, 13209, 13211, 13213, 13214, 13215, 13216, 13218,
      13219, 13220, 13221, 13223, 13225, 13226] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified167 : Checked 175112192 176160768 :=
  selected_of_check 175112192 [13219, 13223, 13227, 13228, 13229, 13230, 13232, 13233, 13234, 13235, 13237, 13239,
      13240, 13241, 13242, 13244, 13246, 13247, 13251, 13252, 13253, 13254, 13255, 13256,
      13257, 13258, 13260, 13261, 13262, 13265, 13267] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified168 : Checked 176160768 177209344 :=
  selected_of_check 176160768 [13256, 13262, 13263, 13265, 13268, 13269, 13270, 13272, 13274, 13275, 13276, 13277,
      13279, 13282, 13283, 13284, 13286, 13288, 13289, 13290, 13291, 13293, 13295, 13296,
      13297, 13298, 13300, 13302, 13303, 13304, 13307, 13310] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified169 : Checked 177209344 178257920 :=
  selected_of_check 177209344 [13298, 13302, 13303, 13305, 13307, 13310, 13311, 13312, 13314, 13315, 13316, 13317,
      13318, 13319, 13321, 13323, 13325, 13326, 13328, 13330, 13331, 13332, 13333, 13335,
      13337, 13338, 13339, 13340, 13342, 13344, 13345, 13347] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified170 : Checked 178257920 179306496 :=
  selected_of_check 178257920 [13338, 13339, 13340, 13344, 13345, 13346, 13347, 13349, 13351, 13352, 13353, 13354,
      13356, 13357, 13358, 13359, 13360, 13361, 13363, 13365, 13366, 13367, 13368, 13370,
      13372, 13373, 13374, 13375, 13379, 13381, 13386, 13387, 13388] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified171 : Checked 179306496 180355072 :=
  selected_of_check 179306496 [13374, 13376, 13377, 13379, 13380, 13384, 13386, 13387, 13388, 13389, 13391, 13393,
      13394, 13395, 13396, 13398, 13400, 13401, 13402, 13404, 13405, 13406, 13407, 13408,
      13409, 13410, 13412, 13414, 13415, 13416, 13417, 13419, 13421, 13422, 13423] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified172 : Checked 180355072 181403648 :=
  selected_of_check 180355072 [13412, 13415, 13419, 13423, 13424, 13426, 13428, 13429, 13430, 13431, 13432, 13433,
      13434, 13435, 13437, 13438, 13439, 13440, 13442, 13443, 13444, 13447, 13449, 13450,
      13451, 13452, 13454, 13456, 13457, 13458, 13461, 13464] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified173 : Checked 181403648 182452224 :=
  selected_of_check 181403648 [13454, 13457, 13458, 13460, 13461, 13463, 13464, 13465, 13466, 13468, 13471, 13472,
      13473, 13475, 13476, 13477, 13478, 13479, 13482, 13484, 13485, 13486, 13487, 13489,
      13491, 13492, 13493, 13496, 13498, 13500, 13501, 13503] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified174 : Checked 182452224 183500800 :=
  selected_of_check 182452224 [13490, 13493, 13496, 13498, 13499, 13503, 13505, 13506, 13507, 13508, 13510, 13512,
      13513, 13514, 13515, 13517, 13519, 13520, 13521, 13522, 13524, 13527, 13528, 13529,
      13531, 13533, 13534, 13535, 13536, 13541, 13542] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified175 : Checked 183500800 184549376 :=
  selected_of_check 183500800 [13534, 13535, 13536, 13537, 13538, 13540, 13541, 13543, 13545, 13547, 13548, 13549,
      13550, 13551, 13552, 13554, 13556, 13557, 13559, 13561, 13562, 13563, 13564, 13565,
      13566, 13568, 13569, 13570, 13571, 13572, 13575, 13576, 13577, 13578] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified176 : Checked 184549376 185597952 :=
  selected_of_check 184549376 [13571, 13576, 13577, 13578, 13580, 13582, 13583, 13584, 13585, 13587, 13589, 13590,
      13591, 13592, 13596, 13598, 13599, 13600, 13601, 13603, 13604, 13605, 13606, 13608,
      13610, 13611, 13615, 13617, 13618, 13619, 13620] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified177 : Checked 185597952 186646528 :=
  selected_of_check 185597952 [13610, 13613, 13615, 13617, 13618, 13619, 13620, 13621, 13622, 13624, 13625, 13626,
      13627, 13629, 13631, 13632, 13633, 13636, 13638, 13639, 13640, 13643, 13645, 13646,
      13647, 13648, 13650, 13652, 13653, 13654, 13657] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified178 : Checked 186646528 187695104 :=
  selected_of_check 186646528 [13645, 13650, 13652, 13655, 13657, 13659, 13660, 13661, 13662, 13664, 13666, 13667,
      13668, 13669, 13671, 13673, 13674, 13675, 13676, 13678, 13680, 13681, 13682, 13683,
      13685, 13687, 13688, 13690, 13692, 13694, 13695, 13697] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified179 : Checked 187695104 188743680 :=
  selected_of_check 187695104 [13688, 13689, 13690, 13692, 13694, 13695, 13696, 13697, 13699, 13700, 13701, 13703,
      13704, 13706, 13707, 13708, 13709, 13710, 13713, 13715, 13716, 13717, 13718, 13722,
      13723, 13724, 13725, 13729, 13730, 13731, 13734, 13737] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified180 : Checked 188743680 189792256 :=
  selected_of_check 188743680 [13725, 13730, 13731, 13732, 13734, 13736, 13737, 13738, 13739, 13741, 13743, 13744,
      13745, 13748, 13750, 13751, 13752, 13755, 13756, 13757, 13758, 13759, 13760, 13762,
      13764, 13765, 13767, 13769, 13774] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified181 : Checked 189792256 190840832 :=
  selected_of_check 189792256 [13760, 13765, 13766, 13769, 13771, 13772, 13773, 13774, 13776, 13778, 13779, 13780,
      13781, 13783, 13785, 13786, 13787, 13788, 13790, 13793, 13794, 13795, 13797, 13799,
      13800, 13801, 13802, 13803, 13804, 13806, 13807, 13808, 13813] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified182 : Checked 190840832 191889408 :=
  selected_of_check 190840832 [13801, 13802, 13804, 13806, 13807, 13809, 13813, 13814, 13815, 13816, 13817, 13818,
      13820, 13821, 13822, 13825, 13826, 13827, 13828, 13829, 13830, 13832, 13834, 13835,
      13836, 13839, 13841, 13843, 13844, 13846, 13849] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified183 : Checked 191889408 192937984 :=
  selected_of_check 191889408 [13835, 13841, 13842, 13843, 13844, 13846, 13848, 13849, 13850, 13851, 13853, 13855,
      13856, 13857, 13858, 13862, 13863, 13864, 13865, 13867, 13869, 13870, 13871, 13872,
      13874, 13876, 13877, 13878, 13881, 13882, 13883, 13884, 13885] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified184 : Checked 192937984 193986560 :=
  selected_of_check 192937984 [13874, 13877, 13878, 13883, 13884, 13885, 13888, 13890, 13891, 13892, 13893, 13895,
      13897, 13898, 13899, 13900, 13902, 13904, 13905, 13907, 13909, 13911, 13912, 13913,
      13914, 13916, 13917, 13918, 13919, 13920, 13922, 13923, 13925] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified185 : Checked 193986560 195035136 :=
  selected_of_check 193986560 [13916, 13919, 13920, 13921, 13923, 13925, 13926, 13927, 13928, 13929, 13930, 13932,
      13933, 13934, 13935, 13936, 13937, 13939, 13941, 13942, 13944, 13946, 13947, 13948,
      13949, 13950, 13951, 13953, 13954, 13956, 13958, 13961] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified186 : Checked 195035136 196083712 :=
  selected_of_check 195035136 [13953, 13954, 13956, 13960, 13961, 13962, 13963, 13965, 13967, 13968, 13969, 13970,
      13972, 13974, 13975, 13976, 13977, 13979, 13981, 13982, 13983, 13984, 13986, 13987,
      13988, 13989, 13990, 13991, 13992, 13995, 13996, 13997, 14000] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified187 : Checked 196083712 197132288 :=
  selected_of_check 196083712 [13991, 13993, 13996, 13997, 13998, 14000, 14002, 14003, 14004, 14005, 14007, 14009,
      14010, 14011, 14012, 14014, 14015, 14016, 14018, 14019, 14021, 14023, 14024, 14025,
      14026, 14029, 14030, 14031, 14032, 14033, 14034, 14036, 14037] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified188 : Checked 197132288 198180864 :=
  selected_of_check 197132288 [14028, 14031, 14032, 14035, 14037, 14038, 14039, 14040, 14042, 14044, 14045, 14046,
      14047, 14049, 14050, 14051, 14052, 14053, 14055, 14056, 14058, 14059, 14060, 14061,
      14063, 14065, 14066, 14067, 14068, 14070, 14072, 14073] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified189 : Checked 198180864 199229440 :=
  selected_of_check 198180864 [14061, 14065, 14066, 14068, 14070, 14072, 14073, 14075, 14077, 14080, 14081, 14082,
      14084, 14085, 14086, 14087, 14088, 14089, 14091, 14092, 14094, 14095, 14096, 14097,
      14098, 14100, 14101, 14102, 14103, 14104, 14105, 14106, 14107, 14108, 14109] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified190 : Checked 199229440 200278016 :=
  selected_of_check 199229440 [14101, 14104, 14105, 14107, 14108, 14109, 14110, 14112, 14114, 14115, 14116, 14117,
      14118, 14119, 14121, 14122, 14124, 14125, 14128, 14129, 14130, 14131, 14133, 14135,
      14136, 14137, 14138, 14140, 14142, 14143, 14144, 14145, 14147] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified191 : Checked 200278016 201326592 :=
  selected_of_check 200278016 [14137, 14138, 14140, 14142, 14144, 14145, 14147, 14149, 14150, 14151, 14152, 14154,
      14157] (by decide +kernel)

theorem verified_up_to_limit : Checked 0 201326592 :=
  (join_checked (join_checked (join_checked (join_checked (join_checked (join_checked (join_checked verified0
              (join_checked verified1
                verified2))
            (join_checked verified3
              (join_checked verified4
                verified5)))
          (join_checked (join_checked verified6
              (join_checked verified7
                verified8))
            (join_checked verified9
              (join_checked verified10
                verified11))))
        (join_checked (join_checked (join_checked verified12
              (join_checked verified13
                verified14))
            (join_checked verified15
              (join_checked verified16
                verified17)))
          (join_checked (join_checked verified18
              (join_checked verified19
                verified20))
            (join_checked verified21
              (join_checked verified22
                verified23)))))
      (join_checked (join_checked (join_checked (join_checked verified24
              (join_checked verified25
                verified26))
            (join_checked verified27
              (join_checked verified28
                verified29)))
          (join_checked (join_checked verified30
              (join_checked verified31
                verified32))
            (join_checked verified33
              (join_checked verified34
                verified35))))
        (join_checked (join_checked (join_checked verified36
              (join_checked verified37
                verified38))
            (join_checked verified39
              (join_checked verified40
                verified41)))
          (join_checked (join_checked verified42
              (join_checked verified43
                verified44))
            (join_checked verified45
              (join_checked verified46
                verified47))))))
    (join_checked (join_checked (join_checked (join_checked (join_checked verified48
              (join_checked verified49
                verified50))
            (join_checked verified51
              (join_checked verified52
                verified53)))
          (join_checked (join_checked verified54
              (join_checked verified55
                verified56))
            (join_checked verified57
              (join_checked verified58
                verified59))))
        (join_checked (join_checked (join_checked verified60
              (join_checked verified61
                verified62))
            (join_checked verified63
              (join_checked verified64
                verified65)))
          (join_checked (join_checked verified66
              (join_checked verified67
                verified68))
            (join_checked verified69
              (join_checked verified70
                verified71)))))
      (join_checked (join_checked (join_checked (join_checked verified72
              (join_checked verified73
                verified74))
            (join_checked verified75
              (join_checked verified76
                verified77)))
          (join_checked (join_checked verified78
              (join_checked verified79
                verified80))
            (join_checked verified81
              (join_checked verified82
                verified83))))
        (join_checked (join_checked (join_checked verified84
              (join_checked verified85
                verified86))
            (join_checked verified87
              (join_checked verified88
                verified89)))
          (join_checked (join_checked verified90
              (join_checked verified91
                verified92))
            (join_checked verified93
              (join_checked verified94
                verified95)))))))
  (join_checked (join_checked (join_checked (join_checked (join_checked (join_checked verified96
              (join_checked verified97
                verified98))
            (join_checked verified99
              (join_checked verified100
                verified101)))
          (join_checked (join_checked verified102
              (join_checked verified103
                verified104))
            (join_checked verified105
              (join_checked verified106
                verified107))))
        (join_checked (join_checked (join_checked verified108
              (join_checked verified109
                verified110))
            (join_checked verified111
              (join_checked verified112
                verified113)))
          (join_checked (join_checked verified114
              (join_checked verified115
                verified116))
            (join_checked verified117
              (join_checked verified118
                verified119)))))
      (join_checked (join_checked (join_checked (join_checked verified120
              (join_checked verified121
                verified122))
            (join_checked verified123
              (join_checked verified124
                verified125)))
          (join_checked (join_checked verified126
              (join_checked verified127
                verified128))
            (join_checked verified129
              (join_checked verified130
                verified131))))
        (join_checked (join_checked (join_checked verified132
              (join_checked verified133
                verified134))
            (join_checked verified135
              (join_checked verified136
                verified137)))
          (join_checked (join_checked verified138
              (join_checked verified139
                verified140))
            (join_checked verified141
              (join_checked verified142
                verified143))))))
    (join_checked (join_checked (join_checked (join_checked (join_checked verified144
              (join_checked verified145
                verified146))
            (join_checked verified147
              (join_checked verified148
                verified149)))
          (join_checked (join_checked verified150
              (join_checked verified151
                verified152))
            (join_checked verified153
              (join_checked verified154
                verified155))))
        (join_checked (join_checked (join_checked verified156
              (join_checked verified157
                verified158))
            (join_checked verified159
              (join_checked verified160
                verified161)))
          (join_checked (join_checked verified162
              (join_checked verified163
                verified164))
            (join_checked verified165
              (join_checked verified166
                verified167)))))
      (join_checked (join_checked (join_checked (join_checked verified168
              (join_checked verified169
                verified170))
            (join_checked verified171
              (join_checked verified172
                verified173)))
          (join_checked (join_checked verified174
              (join_checked verified175
                verified176))
            (join_checked verified177
              (join_checked verified178
                verified179))))
        (join_checked (join_checked (join_checked verified180
              (join_checked verified181
                verified182))
            (join_checked verified183
              (join_checked verified184
                verified185)))
          (join_checked (join_checked verified186
              (join_checked verified187
                verified188))
            (join_checked verified189
              (join_checked verified190
                verified191))))))))

end A271775Prefix.Data

namespace A271775Prefix
open Data

theorem finite_good {i : ℕ} (h : Target ranges i) : Good (2*i+1) := by
  have hlt : i < 201326592 := Nat.lt_of_lt_of_le (target_bound h) (by decide)
  exact verified_up_to_limit i (Nat.zero_le _) hlt h

end A271775Prefix

namespace A271775Prefix

open Data

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem compare231 :
    ∀ r : Fin 231, (2*r.val+1)%3 ≠ 2 →
      choose231 r.val = A271775.gap231 ((2*r.val+1)%231) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem compare81 :
    ∀ r : Fin 81, (2*r.val+1)%3 = 2 →
      choose81 r.val = A271775.gap81 ((2*r.val+1)%81) := by
  decide +kernel

theorem target_of_small {i : ℕ} (h : 2*i+1 < 38 * (A271775.chosenGap (2*i+1))^4) :
    Target ranges i := by
  unfold A271775.chosenGap at h
  by_cases hm : (2*i+1)%3 = 2
  · rw [if_pos hm] at h
    let r := i%81
    have hr : r < 81 := Nat.mod_lt _ (by decide)
    have he : (2*i+1)%81 = (2*r+1)%81 := by dsimp [r]; omega
    have hmode : (2*r+1)%3 = 2 := by dsimp [r]; omega
    have hd := compare81 ⟨r, hr⟩ hmode
    refine ⟨row81 r, row81_mem hr hmode, rfl, ?_⟩
    change i < 19*(choose81 r)^4
    change choose81 r = A271775.gap81 ((2*r+1)%81) at hd
    rw [he, ← hd] at h
    omega
  · rw [if_neg hm] at h
    let r := i%231
    have hr : r < 231 := Nat.mod_lt _ (by decide)
    have he : (2*i+1)%231 = (2*r+1)%231 := by dsimp [r]; omega
    have hmode : (2*r+1)%3 ≠ 2 := by dsimp [r]; omega
    have hd := compare231 ⟨r, hr⟩ hmode
    refine ⟨row231 r, row231_mem hr hmode, rfl, ?_⟩
    change i < 19*(choose231 r)^4
    change choose231 r = A271775.gap231 ((2*r+1)%231) at hd
    rw [he, ← hd] at h
    omega

end A271775Prefix

theorem A271775.smallOddCertificate : A271775.SmallOddCertificate := by
  intro n hn h
  obtain ⟨i, hi⟩ := hn
  have he : n = 2*i+1 := by omega
  subst n
  exact A271775Prefix.finite_good (A271775Prefix.target_of_small h)

theorem oma_root_main_oeis_a271775 : type_of% @OMA.S_oeis_a271775.main :=
  A271775.good_of_certificates A271775.modularGeometry A271775.scaledGeometry
    A271775.smallOddCertificate

/-- The root holds for every n; this step is the case n > 250. -/
theorem OMA.solution : OMA.R_oeis_a271775_R1.H2 := by
  intro n _
  exact oma_root_main_oeis_a271775 n
