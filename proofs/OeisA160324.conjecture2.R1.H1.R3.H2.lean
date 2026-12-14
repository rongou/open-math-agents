import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R3
import Mathlib

-- Credit: @MBimrose
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA160324.conjecture2.R1.H1.R2.H3.lean (same-root step reuse)

/-!
# Step `OeisA160324.conjecture2.R1.H1.R2.H3`

Hypothesis `H3` of the merged reduction `reductions/OeisA160324.conjecture2.R1.H1.R2`:
`∀ m, 4 ≤ m → m < 7 → ∀ n, ∃ w : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m+(i:ℕ)+1) (w i)`,
i.e. the three separate dimensions `m = 4, 5, 6` of the mixed polygonal-number problem
(Sun's mixed polygonal number theorem in the first nontrivial dimensions).

**Transport note.** This file is the proof of `OeisA160324.conjecture2.R1.H1.R3.H2`
(`proofs/OeisA160324.conjecture2.R1.H1.R3.H2.lean`) carried over to the identical obligation
`OeisA160324.conjecture2.R1.H1.R2.H3`. The two target types have the *same body*:
`OMA.R_OeisA160324_conjecture2_R1_H1_R3.H2` and `OMA.R_OeisA160324_conjecture2_R1_H1_R2.H3`
are both the bare `def` displayed above, so the obligations are one proposition; only the
parent-reduction import and the stated target name change. Nothing below depends on the
name of the target (the case bodies prove the unfolded goal).

Case bodies: the shared prelude appears once and the final theorem names are
`a160324_R1H1R1_H2/H3/H4`.

* `m = 4` — the step proof of this same problem from PR #110705
  (`proofs/OeisA160324.conjecture2.R1.H1.R1.H2.lean`, head `d446df5c`),
  restored verbatim. That pull request is **pending**, not closed: the project site's
  pending list (`/api/pending?view=earliest`, which drops a closed pull request within
  15 minutes) still carries it as of 2026-12-09T23:01Z (pending PR 110705, listed since 2026-11-29T17:39:14Z).
  Same-problem verbatim reuse is permitted for merged or pending sources, so this body's
  provenance is within the rule; the other case bodies are described below.
* `m = 5` — **derived here, independently**: no proof text of any other submission of this
  problem is used. The `SunFive` body below is the original derivation prepared in
  `proofs/A160324.H2.w5.lean`; the theorem `a160324_R1H1R1_H3` after it is a one-line
  application.
* `m = 6` — Credit: adapted `m = 6` construction from PR #110140
  (`proofs/OeisA160324.conjecture2.R1.H1.R1.H4.lean`): the `A160324W6` body (pairing
  the six orders from the ends, base/offset by `mod 15`, Gauss three-triangular numbers from
  the merged Legendre proof, kernel-checked bitset below `150000`). It was prepared as
  `proofs/A160324.H2.w6.lean`; `a160324_R1H1R1_H4` is a one-line application.

## Provenance of the number-theoretic component (revised)

Each case is a finite kernel-checked certificate for a bounded initial segment
(`decide +kernel` bitsets) plus a large-`n` argument that uses Legendre's three-square
theorem. In this version that theorem is **not** ported from ATLAS. It is the project's
*merged* proof from the reduction `OMAReductions.R_mo_302465_R1_H2_R2`
(`OMAmo302465R1H1Legendre.legendre_three_squares`, merged via PR #67827, credited in that
file). Because the `check` lint allows only `Mathlib` imports after the parent reduction,
that Mathlib-only block is reproduced in this file verbatim (see the banner below) with its
project attribution. A wrapper restates it in the exact `Nat.` form the case bodies call. No
external ATLAS proof code and no external licence text remains in this file.

The bitset helpers in the shared prelude are reused from
`proofs/OeisA160324.conjecture2.R1.H2.lean`. Original step credit: @MBimrose.
-/

namespace OMAW_A160324_R1H1R1

open OeisA160324

def H2 : Prop := ∀ n : ℕ, ∃ x : Fin 4 → ℕ, n = ∑ i : Fin 4, polygonalNumber (4+(i:ℕ)+1) (x i)
def H3 : Prop := ∀ n : ℕ, ∃ x : Fin 5 → ℕ, n = ∑ i : Fin 5, polygonalNumber (5+(i:ℕ)+1) (x i)
def H4 : Prop := ∀ n : ℕ, ∃ x : Fin 6 → ℕ, n = ∑ i : Fin 6, polygonalNumber (6+(i:ℕ)+1) (x i)

end OMAW_A160324_R1H1R1


/- =====================================================================
   Legendre's three-square theorem.

   The `check` lint permits only `Mathlib` imports after the parent reduction, so the
   theorem cannot be imported as a second project module. What follows is therefore the
   project's *merged* proof, reproduced from the merged reduction
   `OMAReductions.R_mo_302465_R1_H2_R2` (module `OMAmo302465R1H1Legendre`, merged via
   project PR #67827; itself built from `proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean`
   and the squarefree three-square core of the merged `proofs/OeisA241898.conjecture_2.lean`
   and `proofs/oeis-a377224.R1.H1.lean`, via Dirichlet and Minkowski). It contains **no ATLAS
   code**: the earlier ATLAS port is gone. The block is Mathlib-only and is reproduced verbatim
   from the merged module so that the kernel checks exactly the project's verified proof.

   A wrapper at the end of the block restates the theorem in the root `Nat.` namespace,
   which is the form the case bodies below call.
   ===================================================================== -/


/- The Legendre three-square proof below is reproduced verbatim (Mathlib-only) from the
merged project reduction `OMAReductions.R_mo_302465_R1_H2_R2`, namespace
`OMAmo302465R1H1Legendre`, merged as the `H1` step of mo-302465 (project PR #67827). That
merged module carries its own authorship and provenance (its own header cites
`proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean` and the squarefree three-square core of
`proofs/OeisA241898.conjecture_2.lean` and `proofs/oeis-a377224.R1.H1.lean`); it contains no
external ATLAS code. -/

-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMAmo302465R1H1Legendre



/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2=m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2=k) := by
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
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x^2+y^2+z^2=m) := by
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
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x^2+y^2+z^2=m) := by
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
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → (∃ x y z : ℕ, x^2+y^2+z^2=n) := by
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

end OMAmo302465R1H1Legendre

/- Wrapper: the merged project theorem in the root `Nat.` form used by the case bodies. -/
namespace Nat

theorem exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (n : Nat) (h : ¬ ∃ a b : Nat, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : Nat, x ^ 2 + y ^ 2 + z ^ 2 = n :=
  OMAmo302465R1H1Legendre.legendre_three_squares n (by
    intro a b hEq
    exact h ⟨a, b, hEq⟩)

end Nat

namespace SunPolygonal

open OeisA160324 (polygonalNumber)

def value (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => polygonalNumber s x + value (s + 1) xs

def represents (s d n : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length = d ∧ value s xs = n

lemma twice_half (u : ℕ) : 2 * (((u+1)*u)/2) = (u+1)*u := by
  have h : 2 ∣ (u+1)*u := by
    rcases (show 2 ∣ u ∨ 2 ∣ u+1 by omega) with he | he
    · exact dvd_mul_of_dvd_right he _
    · exact dvd_mul_of_dvd_left he _
  omega

lemma value_fin (s : ℕ) (xs : List ℕ) :
    value s xs = ∑ i : Fin xs.length, polygonalNumber (s+(i:ℕ)) (xs.get i) := by
  induction xs generalizing s with
  | nil => simp [value]
  | cons x xs ih =>
    change value s (x::xs) = ∑ i : Fin (xs.length+1), polygonalNumber (s+(i:ℕ)) ((x::xs).get i)
    rw [Fin.sum_univ_succ]
    simpa [value, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg (polygonalNumber s x + ·) (ih (s+1))

lemma to_catalog {m n : ℕ} (h : represents (m+1) m n) :
    ∃ x : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m+(i:ℕ)+1) (x i) := by
  obtain ⟨xs, hlen, hval⟩ := h
  subst m
  refine ⟨xs.get, ?_⟩
  rw [← hval]
  simpa only [Nat.add_right_comm] using (value_fin (xs.length+1) xs)



/-- Bits from one extra polygonal position whose index is less than `choices`. -/
def addChoices (s bits : ℕ) : (choices : ℕ) → ℕ
  | 0 => 0
  | j+1 => addChoices s bits j ||| (bits <<< polygonalNumber s j)

lemma addChoices_sound (s bits choices n : ℕ)
    (hn : (addChoices s bits choices).testBit n = true) :
    ∃ x, polygonalNumber s x ≤ n ∧ bits.testBit (n - polygonalNumber s x) = true := by
  induction choices with
  | zero => simp [addChoices] at hn
  | succ j ih =>
    simp only [addChoices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hn
    rcases hn with h | h
    · exact ih h
    · exact ⟨j, h⟩

/-- Bit n certifies a representation by d positions starting at order s.
Keep the lowest cap bits and allow each index from zero up to choices − 1. -/
def reachableWith (cap choices s : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => addChoices s (reachableWith cap choices (s+1) d) choices % 2^cap

lemma reachableWith_sound (cap choices s d n : ℕ)
    (hn : (reachableWith cap choices s d).testBit n = true) : represents s d n := by
  induction d generalizing s n with
  | zero =>
    have hz : n = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn
    subst n
    exact ⟨[], rfl, rfl⟩
  | succ d ih =>
    simp only [reachableWith, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hn
    obtain ⟨x, hle, hbit⟩ := addChoices_sound _ _ _ _ hn.2
    obtain ⟨xs, hlen, he⟩ := ih _ _ hbit
    exact ⟨x::xs, by simp [hlen], by simp only [value, he]; omega⟩

lemma twice_polygon (a x : ℕ) :
    2*polygonalNumber (a+2) x + a*x = a*x^2 + 2*x := by
  cases x with
  | zero => simp [polygonalNumber]
  | succ u =>
    have h := congrArg (fun z : ℕ => a*z) (twice_half u)
    simp only [polygonalNumber, Nat.add_sub_cancel, Nat.succ_sub_one]
    nlinarith only [h]

end SunPolygonal

/-
For orders 5,6,7,8 the completed-square equation admits finitely many
rational orthogonal coordinate changes. Put 40n+29 = p²+10m and take
p in a prescribed class near the square root. Then m = 2 mod 4, so
Legendre writes m as a sum of three squares. The 36 residue classes
below specify p and select a coordinate change after folding the
three signed roots into residues 0 through 36 and sorting them.

A row gives 360 times one polygonal index, apart from the fixed
offset 60,90,108,120 respectively. The spatial coefficients are
stored divided by five. The Gram check certifies the norm identity.
The slope check ensures nonnegative indices when 50 times every root
magnitude is at most p. Both facts and every congruence choice are
checked here in the kernel. For the finite initial interval, three
polygonal terms cover consecutive offsets and the fourth fills the gaps.
-/
namespace SunFour

/-- The three spatial coefficients are stored in units of five. -/
structure Row where
  p : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving Inhabited

structure Frame where
  a : Row
  b : Row
  c : Row
  d : Row
  deriving Inhabited

def dot (f : Frame) (u v : Row → ℤ) : ℤ :=
  3*u f.a*v f.a + 4*u f.b*v f.b + 5*u f.c*v f.c + 6*u f.d*v f.d

def slope (a : Row) : Bool :=
  decide (0 ≤ a.p ∧ 5*(|a.x|+|a.y|+|a.z|) ≤ 50*a.p)

def valid (f : Frame) : Bool :=
  slope f.a && slope f.b && slope f.c && slope f.d &&
  decide (dot f Row.p Row.p=6480 ∧ dot f Row.x Row.x=2592 ∧ dot f Row.y Row.y=2592 ∧
    dot f Row.z Row.z=2592 ∧ dot f Row.p Row.x=0 ∧ dot f Row.p Row.y=0 ∧ dot f Row.p Row.z=0 ∧
    dot f Row.x Row.y=0 ∧ dot f Row.x Row.z=0 ∧ dot f Row.y Row.z=0)

def linear (a : Row) (p x y z : ℤ) := a.p*p+a.x*(5*x)+a.y*(5*y)+a.z*(5*z)

def hit (f : Frame) (p x y z : ℤ) : Bool :=
  decide ((linear f.a p x y z+60)%360=0 ∧ (linear f.b p x y z+90)%360=0 ∧
          (linear f.c p x y z+108)%360=0 ∧ (linear f.d p x y z+120)%360=0)

structure ClassData where
  p : ℕ
  residue : ℕ
  witnesses : Array ℕ
  deriving Inhabited
def frames : Array Frame := #[
  ⟨⟨30,12,6,18⟩,⟨5,18,5,(-17)⟩,⟨16,0,(-20),(-4)⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨30,(-12),6,(-18)⟩,⟨5,(-18),5,17⟩,⟨16,0,(-20),4⟩,⟨20,12,8,8⟩⟩,
  ⟨⟨30,(-12),18,(-6)⟩,⟨5,(-18),(-17),(-5)⟩,⟨16,0,(-4),20⟩,⟨20,12,(-8),(-8)⟩⟩,
  ⟨⟨20,24,(-8),(-8)⟩,⟨20,(-6),16,(-14)⟩,⟨16,(-12),(-16),(-4)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨30,12,18,6⟩,⟨5,18,(-17),5⟩,⟨16,0,(-4),(-20)⟩,⟨20,(-12),(-8),8⟩⟩,
  ⟨⟨15,(-3),(-27),(-6)⟩,⟨10,(-12),8,(-20)⟩,⟨31,(-3),5,10⟩,⟨10,18,2,(-8)⟩⟩,
  ⟨⟨20,24,8,(-8)⟩,⟨20,(-6),(-16),(-14)⟩,⟨16,(-12),16,(-4)⟩,⟨20,0,(-4),16⟩⟩,
  ⟨⟨5,(-9),(-22),17⟩,⟨30,0,12,12⟩,⟨21,(-9),(-6),(-15)⟩,⟨10,18,(-8),(-2)⟩⟩,
  ⟨⟨30,6,18,(-12)⟩,⟨5,5,(-17),(-18)⟩,⟨16,(-20),(-4),0⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨30,6,18,12⟩,⟨5,5,(-17),18⟩,⟨16,(-20),(-4),0⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨30,6,12,(-18)⟩,⟨5,5,18,17⟩,⟨16,(-20),0,4⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨30,6,(-18),(-12)⟩,⟨5,5,17,(-18)⟩,⟨16,(-20),4,0⟩,⟨20,8,8,12⟩⟩,
  ⟨⟨30,18,(-6),12⟩,⟨5,(-17),(-5),18⟩,⟨16,(-4),20,0⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨30,18,(-6),(-12)⟩,⟨5,(-17),(-5),(-18)⟩,⟨16,(-4),20,0⟩,⟨20,(-8),(-8),12⟩⟩,
  ⟨⟨20,(-8),(-8),(-24)⟩,⟨20,16,(-14),6⟩,⟨16,(-16),(-4),12⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨20,(-8),(-24),(-8)⟩,⟨20,16,6,(-14)⟩,⟨16,(-16),12,(-4)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨30,18,(-12),6⟩,⟨5,(-17),(-18),5⟩,⟨16,(-4),0,(-20)⟩,⟨20,(-8),12,8⟩⟩,
  ⟨⟨20,(-24),8,(-8)⟩,⟨20,6,14,16⟩,⟨16,12,4,(-16)⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨30,(-6),(-12),(-18)⟩,⟨5,(-5),(-18),17⟩,⟨16,20,0,4⟩,⟨20,(-8),12,8⟩⟩,
  ⟨⟨15,(-27),(-6),3⟩,⟨10,8,(-20),12⟩,⟨31,5,10,3⟩,⟨10,2,(-8),(-18)⟩⟩,
  ⟨⟨5,(-17),(-9),22⟩,⟨30,(-12),0,(-12)⟩,⟨21,15,(-9),6⟩,⟨10,2,18,8⟩⟩,
  ⟨⟨30,(-6),12,(-18)⟩,⟨5,(-5),18,17⟩,⟨16,20,0,4⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨5,(-17),22,9⟩,⟨30,(-12),(-12),0⟩,⟨21,15,6,9⟩,⟨10,2,8,(-18)⟩⟩,
  ⟨⟨5,(-2),(-15),25⟩,⟨10,20,12,8⟩,⟨11,(-14),15,7⟩,⟨30,0,(-6),(-6)⟩⟩,
  ⟨⟨5,2,(-15),(-25)⟩,⟨10,(-20),12,(-8)⟩,⟨11,14,15,(-7)⟩,⟨30,0,(-6),6⟩⟩,
  ⟨⟨10,(-18),(-10),(-20)⟩,⟨30,0,(-12),12⟩,⟨6,18,(-6),(-12)⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨10,(-18),(-20),10⟩,⟨30,0,12,12⟩,⟨6,18,(-12),6⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨30,(-12),(-18),(-6)⟩,⟨5,(-18),17,(-5)⟩,⟨16,0,4,20⟩,⟨20,12,8,(-8)⟩⟩,
  ⟨⟨20,8,(-8),(-24)⟩,⟨20,14,16,6⟩,⟨16,4,(-16),12⟩,⟨20,(-16),4,0⟩⟩,
  ⟨⟨30,12,6,(-18)⟩,⟨5,18,5,17⟩,⟨16,0,(-20),4⟩,⟨20,(-12),8,8⟩⟩,
  ⟨⟨20,8,(-8),(-24)⟩,⟨20,(-16),(-14),6⟩,⟨16,16,(-4),12⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨20,8,(-24),(-8)⟩,⟨20,(-16),6,(-14)⟩,⟨16,16,12,(-4)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨5,(-22),9,17⟩,⟨30,12,0,12⟩,⟨21,(-6),9,(-15)⟩,⟨10,(-8),(-18),(-2)⟩⟩,
  ⟨⟨10,(-10),(-20),18⟩,⟨30,(-12),12,0⟩,⟨6,(-6),(-12),(-18)⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨30,18,(-12),(-6)⟩,⟨5,(-17),(-18),(-5)⟩,⟨16,(-4),0,20⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨10,(-10),20,18⟩,⟨30,(-12),(-12),0⟩,⟨6,(-6),12,(-18)⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨5,25,(-2),15⟩,⟨10,8,20,(-12)⟩,⟨11,7,(-14),(-15)⟩,⟨30,(-6),0,6⟩⟩,
  ⟨⟨20,24,(-8),(-8)⟩,⟨20,(-6),(-14),16⟩,⟨16,(-12),(-4),(-16)⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨20,24,(-8),8⟩,⟨20,(-6),(-14),(-16)⟩,⟨16,(-12),(-4),16⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨30,12,(-18),(-6)⟩,⟨5,18,17,(-5)⟩,⟨16,0,4,20⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨15,(-3),6,27⟩,⟨10,(-12),20,(-8)⟩,⟨31,(-3),(-10),(-5)⟩,⟨10,18,8,(-2)⟩⟩,
  ⟨⟨20,(-8),8,(-24)⟩,⟨20,(-14),(-16),6⟩,⟨16,(-4),16,12⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨10,20,(-18),10⟩,⟨30,(-12),0,12⟩,⟨6,12,18,6⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨10,20,10,18⟩,⟨30,(-12),12,0⟩,⟨6,12,6,(-18)⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨5,(-25),2,15⟩,⟨10,(-8),(-20),(-12)⟩,⟨11,(-7),14,(-15)⟩,⟨30,6,0,6⟩⟩,
  ⟨⟨30,(-18),(-12),(-6)⟩,⟨5,17,(-18),(-5)⟩,⟨16,4,0,20⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨15,6,27,3⟩,⟨10,20,(-8),12⟩,⟨31,(-10),(-5),3⟩,⟨10,8,(-2),(-18)⟩⟩,
  ⟨⟨30,6,(-18),12⟩,⟨5,5,17,18⟩,⟨16,(-20),4,0⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨40,(-8),4,12⟩,⟨5,2,(-25),3⟩,⟨14,20,2,(-6)⟩,⟨10,(-8),(-2),(-18)⟩⟩,
  ⟨⟨10,(-28),6,2⟩,⟨15,6,21,(-9)⟩,⟨24,0,(-12),(-12)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨10,2,28,6⟩,⟨15,(-9),(-6),21⟩,⟨24,(-12),0,(-12)⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨30,(-12),6,(-18)⟩,⟨10,4,(-24),(-4)⟩,⟨14,20,6,(-2)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨40,(-12),(-8),(-4)⟩,⟨5,(-3),2,25⟩,⟨14,6,20,(-2)⟩,⟨10,18,(-8),2⟩⟩,
  ⟨⟨10,(-28),2,6⟩,⟨15,6,(-9),21⟩,⟨24,0,(-12),(-12)⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨15,(-6),27,(-3)⟩,⟨20,0,(-2),22⟩,⟨19,18,(-1),(-7)⟩,⟨20,(-12),(-8),(-8)⟩⟩,
  ⟨⟨10,28,(-6),(-2)⟩,⟨15,(-6),(-21),9⟩,⟨24,0,12,12⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨10,(-28),(-6),2⟩,⟨15,6,(-21),(-9)⟩,⟨24,0,12,(-12)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨15,27,3,(-6)⟩,⟨20,(-2),(-22),0⟩,⟨19,(-1),7,18⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨10,(-2),6,(-28)⟩,⟨15,9,21,6⟩,⟨24,12,(-12),0⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨40,12,(-8),(-4)⟩,⟨5,3,2,25⟩,⟨14,(-6),20,(-2)⟩,⟨10,(-18),(-8),2⟩⟩,
  ⟨⟨10,6,(-2),28⟩,⟨15,21,9,(-6)⟩,⟨24,(-12),12,0⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨10,(-2),(-6),28⟩,⟨15,9,(-21),(-6)⟩,⟨24,12,12,0⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨40,12,8,4⟩,⟨5,3,(-2),(-25)⟩,⟨14,(-6),(-20),2⟩,⟨10,(-18),8,(-2)⟩⟩,
  ⟨⟨15,27,6,(-3)⟩,⟨20,(-2),0,22⟩,⟨19,(-1),(-18),(-7)⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨10,(-2),6,28⟩,⟨15,9,21,(-6)⟩,⟨24,12,(-12),0⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨10,(-2),(-6),(-28)⟩,⟨15,9,(-21),6⟩,⟨24,12,12,0⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨10,(-2),(-28),6⟩,⟨15,9,6,21⟩,⟨24,12,0,(-12)⟩,⟨20,(-16),4,0⟩⟩,
  ⟨⟨10,(-2),28,(-6)⟩,⟨15,9,(-6),(-21)⟩,⟨24,12,0,12⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨10,6,(-28),2⟩,⟨15,21,6,(-9)⟩,⟨24,(-12),0,(-12)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨10,(-28),(-2),6⟩,⟨15,6,9,21⟩,⟨24,0,12,(-12)⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨10,6,2,(-28)⟩,⟨15,21,(-9),6⟩,⟨24,(-12),(-12),0⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨40,4,8,(-12)⟩,⟨5,(-25),(-2),(-3)⟩,⟨14,2,(-20),6⟩,⟨10,(-2),8,18⟩⟩,
  ⟨⟨10,6,28,(-2)⟩,⟨15,21,(-6),9⟩,⟨24,(-12),0,12⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨15,3,(-6),(-27)⟩,⟨20,(-22),0,2⟩,⟨19,7,18,1⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨10,28,6,(-2)⟩,⟨15,(-6),21,9⟩,⟨24,0,(-12),12⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨30,12,18,6⟩,⟨10,(-4),4,(-24)⟩,⟨14,(-20),2,6⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨40,8,(-4),(-12)⟩,⟨5,(-2),25,(-3)⟩,⟨14,(-20),(-2),6⟩,⟨10,8,2,18⟩⟩,
  ⟨⟨10,(-28),6,(-2)⟩,⟨15,6,21,9⟩,⟨24,0,(-12),12⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨10,2,(-6),(-28)⟩,⟨15,(-9),(-21),6⟩,⟨24,(-12),12,0⟩,⟨20,16,0,4⟩⟩,
  ⟨⟨30,6,12,(-18)⟩,⟨10,(-24),(-4),(-4)⟩,⟨14,6,(-20),(-2)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨30,12,6,(-18)⟩,⟨10,(-4),(-24),(-4)⟩,⟨14,(-20),6,(-2)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨10,28,(-2),(-6)⟩,⟨15,(-6),9,(-21)⟩,⟨24,0,12,12⟩,⟨20,(-4),(-16),0⟩⟩,
  ⟨⟨30,(-18),(-6),12⟩,⟨10,(-4),24,(-4)⟩,⟨14,(-2),(-6),(-20)⟩,⟨20,16,0,4⟩⟩,
  ⟨⟨30,18,(-12),6⟩,⟨10,4,4,(-24)⟩,⟨14,2,20,6⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨30,18,(-6),(-12)⟩,⟨10,4,24,4⟩,⟨14,2,(-6),20⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨30,(-18),(-12),6⟩,⟨10,(-4),4,(-24)⟩,⟨14,(-2),20,6⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨10,(-6),(-28),(-2)⟩,⟨15,(-21),6,9⟩,⟨24,12,0,12⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨30,(-6),12,18⟩,⟨10,24,(-4),4⟩,⟨14,(-6),(-20),2⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨10,22,14,12⟩,⟨15,(-3),(-15),18⟩,⟨24,(-12),12,0⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨10,(-6),2,(-28)⟩,⟨15,(-21),(-9),6⟩,⟨24,12,(-12),0⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨40,(-4),(-8),12⟩,⟨5,25,2,3⟩,⟨14,(-2),20,(-6)⟩,⟨10,2,(-8),(-18)⟩⟩,
  ⟨⟨10,2,(-6),28⟩,⟨15,(-9),(-21),(-6)⟩,⟨24,(-12),12,0⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨10,(-6),(-2),28⟩,⟨15,(-21),9,(-6)⟩,⟨24,12,12,0⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨10,(-6),(-28),2⟩,⟨15,(-21),6,(-9)⟩,⟨24,12,0,(-12)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨10,2,6,(-28)⟩,⟨15,(-9),21,6⟩,⟨24,(-12),(-12),0⟩,⟨20,16,0,4⟩⟩,
  ⟨⟨10,(-28),2,(-6)⟩,⟨15,6,(-9),(-21)⟩,⟨24,0,(-12),12⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨10,2,(-28),(-6)⟩,⟨15,(-9),6,(-21)⟩,⟨24,(-12),0,12⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨40,(-12),8,4⟩,⟨5,(-3),(-2),(-25)⟩,⟨14,6,(-20),2⟩,⟨10,18,8,(-2)⟩⟩,
  ⟨⟨10,28,6,2⟩,⟨15,(-6),21,(-9)⟩,⟨24,0,(-12),(-12)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨10,28,(-6),2⟩,⟨15,(-6),(-21),(-9)⟩,⟨24,0,12,(-12)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨10,(-6),2,28⟩,⟨15,(-21),(-9),(-6)⟩,⟨24,12,(-12),0⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨10,(-2),28,6⟩,⟨15,9,(-6),21⟩,⟨24,12,0,(-12)⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨30,(-6),(-18),(-12)⟩,⟨10,24,(-4),4⟩,⟨14,(-6),(-2),20⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨40,(-4),(-8),(-12)⟩,⟨5,25,2,(-3)⟩,⟨14,(-2),20,6⟩,⟨10,2,(-8),18⟩⟩,
  ⟨⟨40,(-12),(-4),8⟩,⟨5,(-3),25,(-2)⟩,⟨14,6,(-2),(-20)⟩,⟨10,18,2,8⟩⟩,
  ⟨⟨10,28,(-2),6⟩,⟨15,(-6),9,21⟩,⟨24,0,12,(-12)⟩,⟨20,(-4),(-16),0⟩⟩,
  ⟨⟨30,(-12),(-6),18⟩,⟨5,(-18),(-5),(-17)⟩,⟨16,0,20,(-4)⟩,⟨20,12,(-8),(-8)⟩⟩,
  ⟨⟨30,(-6),(-18),12⟩,⟨5,(-5),17,18⟩,⟨16,20,4,0⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨10,20,18,(-10)⟩,⟨30,(-12),0,(-12)⟩,⟨6,12,(-18),(-6)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨10,20,18,10⟩,⟨30,(-12),0,12⟩,⟨6,12,(-18),6⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨30,(-12),(-18),6⟩,⟨5,(-18),17,5⟩,⟨16,0,4,(-20)⟩,⟨20,12,8,8⟩⟩,
  ⟨⟨10,14,22,12⟩,⟨10,20,(-8),(-12)⟩,⟨26,(-2),(-10),12⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨30,18,12,(-6)⟩,⟨5,(-17),18,(-5)⟩,⟨16,(-4),0,20⟩,⟨20,(-8),(-12),(-8)⟩⟩,
  ⟨⟨30,(-12),(-6),(-18)⟩,⟨5,(-18),(-5),17⟩,⟨16,0,20,4⟩,⟨20,12,(-8),8⟩⟩,
  ⟨⟨15,6,(-27),(-3)⟩,⟨10,20,8,(-12)⟩,⟨31,(-10),5,(-3)⟩,⟨10,8,2,18⟩⟩,
  ⟨⟨20,24,8,8⟩,⟨20,(-6),14,(-16)⟩,⟨16,(-12),4,16⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨20,8,24,(-8)⟩,⟨20,14,(-6),16⟩,⟨16,4,(-12),(-16)⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨20,24,(-8),8⟩,⟨20,(-6),16,14⟩,⟨16,(-12),(-16),4⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨20,8,8,(-24)⟩,⟨20,14,(-16),6⟩,⟨16,4,16,12⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨30,(-18),12,6⟩,⟨5,17,18,5⟩,⟨16,4,0,(-20)⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨5,(-22),9,(-17)⟩,⟨30,12,0,(-12)⟩,⟨21,(-6),9,15⟩,⟨10,(-8),(-18),2⟩⟩,
  ⟨⟨15,3,(-6),27⟩,⟨10,12,(-20),(-8)⟩,⟨31,3,10,(-5)⟩,⟨10,(-18),(-8),(-2)⟩⟩,
  ⟨⟨15,3,(-27),6⟩,⟨10,12,8,20⟩,⟨31,3,5,(-10)⟩,⟨10,(-18),2,8⟩⟩,
  ⟨⟨10,(-12),14,22⟩,⟨10,12,20,(-8)⟩,⟨26,(-12),(-2),(-10)⟩,⟨20,12,(-8),8⟩⟩,
  ⟨⟨5,9,17,22⟩,⟨30,0,12,(-12)⟩,⟨21,9,(-15),6⟩,⟨10,(-18),(-2),8⟩⟩,
  ⟨⟨15,3,27,(-6)⟩,⟨10,12,(-8),(-20)⟩,⟨31,3,(-5),10⟩,⟨10,(-18),(-2),(-8)⟩⟩,
  ⟨⟨15,3,6,(-27)⟩,⟨10,12,20,8⟩,⟨31,3,(-10),5⟩,⟨10,(-18),8,2⟩⟩,
  ⟨⟨10,(-12),(-22),(-14)⟩,⟨10,12,8,(-20)⟩,⟨26,(-12),10,2⟩,⟨20,12,(-8),8⟩⟩,
  ⟨⟨10,18,(-10),(-20)⟩,⟨30,0,(-12),12⟩,⟨6,(-18),(-6),(-12)⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨20,(-8),8,(-24)⟩,⟨20,16,14,6⟩,⟨16,(-16),4,12⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨10,18,(-20),10⟩,⟨30,0,12,12⟩,⟨6,(-18),(-12),6⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨30,18,6,(-12)⟩,⟨5,(-17),5,(-18)⟩,⟨16,(-4),(-20),0⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨10,(-22),14,12⟩,⟨10,8,20,(-12)⟩,⟨26,10,(-2),12⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨10,(-10),20,(-18)⟩,⟨30,(-12),(-12),0⟩,⟨6,(-6),12,18⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨10,(-22),(-14),(-12)⟩,⟨10,8,(-20),12⟩,⟨26,10,2,(-12)⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨10,(-22),(-14),12⟩,⟨10,8,(-20),(-12)⟩,⟨26,10,2,12⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨10,(-10),(-18),(-20)⟩,⟨30,(-12),0,12⟩,⟨6,(-6),18,(-12)⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨15,(-27),(-3),6⟩,⟨10,8,(-12),20⟩,⟨31,5,(-3),(-10)⟩,⟨10,2,18,8⟩⟩,
  ⟨⟨10,14,12,22⟩,⟨10,20,(-12),(-8)⟩,⟨26,(-2),12,(-10)⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨30,18,6,12⟩,⟨5,(-17),5,18⟩,⟨16,(-4),(-20),0⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨30,(-6),18,12⟩,⟨5,(-5),(-17),18⟩,⟨16,20,(-4),0⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨15,27,(-6),(-3)⟩,⟨10,(-8),(-20),(-12)⟩,⟨31,(-5),10,(-3)⟩,⟨10,(-2),(-8),18⟩⟩,
  ⟨⟨10,10,(-20),(-18)⟩,⟨30,12,12,0⟩,⟨6,6,(-12),18⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨5,(-22),(-17),(-9)⟩,⟨30,12,(-12),0⟩,⟨21,(-6),15,(-9)⟩,⟨10,(-8),2,18⟩⟩,
  ⟨⟨30,12,(-6),(-18)⟩,⟨5,18,(-5),17⟩,⟨16,0,20,4⟩,⟨20,(-12),(-8),8⟩⟩,
  ⟨⟨10,20,10,(-18)⟩,⟨30,(-12),12,0⟩,⟨6,12,6,18⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨30,(-12),18,6⟩,⟨5,(-18),(-17),5⟩,⟨16,0,(-4),(-20)⟩,⟨20,12,(-8),8⟩⟩,
  ⟨⟨10,(-14),(-12),22⟩,⟨10,(-20),12,(-8)⟩,⟨26,2,(-12),(-10)⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨15,(-6),27,(-3)⟩,⟨10,(-20),(-8),(-12)⟩,⟨31,10,(-5),(-3)⟩,⟨10,(-8),(-2),18⟩⟩,
  ⟨⟨10,10,(-18),(-20)⟩,⟨30,12,0,12⟩,⟨6,6,18,(-12)⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨5,17,22,(-9)⟩,⟨30,12,(-12),0⟩,⟨21,(-15),6,(-9)⟩,⟨10,(-2),8,18⟩⟩,
  ⟨⟨10,22,12,(-14)⟩,⟨15,(-3),18,15⟩,⟨24,(-12),0,(-12)⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨5,(-10),15,23⟩,⟨20,8,18,(-10)⟩,⟨29,(-10),(-9),(-1)⟩,⟨10,16,(-6),10⟩⟩,
  ⟨⟨10,22,(-12),14⟩,⟨15,(-3),(-18),(-15)⟩,⟨24,(-12),0,12⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨10,22,(-14),(-12)⟩,⟨15,(-3),15,(-18)⟩,⟨24,(-12),(-12),0⟩,⟨20,8,8,12⟩⟩,
  ⟨⟨5,(-10),23,(-15)⟩,⟨20,8,(-10),(-18)⟩,⟨29,(-10),(-1),9⟩,⟨10,16,10,6⟩⟩,
  ⟨⟨10,22,12,14⟩,⟨15,(-3),18,(-15)⟩,⟨24,(-12),0,12⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨10,12,22,14⟩,⟨15,18,(-3),(-15)⟩,⟨24,0,(-12),12⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨15,6,3,(-27)⟩,⟨20,0,(-22),2⟩,⟨19,(-18),7,1⟩,⟨20,12,8,8⟩⟩,
  ⟨⟨10,(-22),(-14),(-12)⟩,⟨15,3,15,(-18)⟩,⟨24,12,(-12),0⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨15,(-6),(-27),(-3)⟩,⟨20,0,2,22⟩,⟨19,18,1,(-7)⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨5,15,10,(-23)⟩,⟨20,18,(-8),10⟩,⟨29,(-9),10,1⟩,⟨10,(-6),(-16),(-10)⟩⟩,
  ⟨⟨10,(-12),14,(-22)⟩,⟨15,(-18),(-15),3⟩,⟨24,0,12,12⟩,⟨20,12,(-8),(-8)⟩⟩,
  ⟨⟨10,(-22),14,12⟩,⟨15,3,(-15),18⟩,⟨24,12,12,0⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨10,22,(-12),(-14)⟩,⟨15,(-3),(-18),15⟩,⟨24,(-12),0,(-12)⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨10,(-14),(-12),(-22)⟩,⟨15,15,(-18),3⟩,⟨24,(-12),0,12⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨10,22,14,(-12)⟩,⟨15,(-3),(-15),(-18)⟩,⟨24,(-12),12,0⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨10,22,(-14),12⟩,⟨15,(-3),15,18⟩,⟨24,(-12),(-12),0⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨10,(-14),12,(-22)⟩,⟨15,15,18,3⟩,⟨24,(-12),0,12⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨40,8,4,12⟩,⟨5,(-2),(-25),3⟩,⟨14,(-20),2,(-6)⟩,⟨10,8,(-2),(-18)⟩⟩,
  ⟨⟨40,12,4,8⟩,⟨5,3,(-25),(-2)⟩,⟨14,(-6),2,(-20)⟩,⟨10,(-18),(-2),8⟩⟩,
  ⟨⟨25,(-22),(-9),7⟩,⟨10,(-4),24,4⟩,⟨19,14,(-3),13⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨10,(-12),(-14),(-22)⟩,⟨15,(-18),15,3⟩,⟨24,0,(-12),12⟩,⟨20,12,8,(-8)⟩⟩,
  ⟨⟨40,12,(-4),(-8)⟩,⟨5,3,25,2⟩,⟨14,(-6),(-2),20⟩,⟨10,(-18),2,(-8)⟩⟩,
  ⟨⟨40,4,8,12⟩,⟨5,(-25),(-2),3⟩,⟨14,2,(-20),(-6)⟩,⟨10,(-2),8,(-18)⟩⟩,
  ⟨⟨5,15,23,(-10)⟩,⟨20,18,(-10),8⟩,⟨29,(-9),(-1),(-10)⟩,⟨10,(-6),10,16⟩⟩,
  ⟨⟨5,15,(-23),10⟩,⟨20,18,10,(-8)⟩,⟨29,(-9),1,10⟩,⟨10,(-6),(-10),(-16)⟩⟩,
  ⟨⟨10,12,(-14),(-22)⟩,⟨15,18,15,3⟩,⟨24,0,(-12),12⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨40,(-12),(-4),(-8)⟩,⟨5,(-3),25,2⟩,⟨14,6,(-2),20⟩,⟨10,18,2,(-8)⟩⟩,
  ⟨⟨10,12,14,(-22)⟩,⟨15,18,(-15),3⟩,⟨24,0,12,12⟩,⟨20,(-12),(-8),(-8)⟩⟩,
  ⟨⟨5,10,(-23),(-15)⟩,⟨20,(-8),10,(-18)⟩,⟨29,10,1,9⟩,⟨10,(-16),(-10),6⟩⟩,
  ⟨⟨25,(-7),(-9),(-22)⟩,⟨10,(-4),24,(-4)⟩,⟨19,(-13),(-3),14⟩,⟨20,16,0,4⟩⟩,
  ⟨⟨10,14,12,(-22)⟩,⟨15,(-15),18,3⟩,⟨24,12,0,12⟩,⟨20,(-8),(-12),(-8)⟩⟩,
  ⟨⟨10,14,(-12),(-22)⟩,⟨15,(-15),(-18),3⟩,⟨24,12,0,12⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨5,23,(-10),(-15)⟩,⟨20,(-10),8,(-18)⟩,⟨29,(-1),(-10),9⟩,⟨10,10,16,6⟩⟩,
  ⟨⟨5,(-23),(-15),10⟩,⟨20,10,(-18),(-8)⟩,⟨29,1,9,10⟩,⟨10,(-10),6,(-16)⟩⟩,
  ⟨⟨10,(-14),(-22),(-12)⟩,⟨15,15,3,(-18)⟩,⟨24,(-12),12,0⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨15,27,(-3),(-6)⟩,⟨20,(-2),22,0⟩,⟨19,(-1),(-7),18⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨10,(-12),22,14⟩,⟨15,(-18),(-3),(-15)⟩,⟨24,0,(-12),12⟩,⟨20,12,8,(-8)⟩⟩,
  ⟨⟨30,12,(-6),(-18)⟩,⟨10,(-4),24,(-4)⟩,⟨14,(-20),(-6),(-2)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨40,(-4),(-12),(-8)⟩,⟨5,25,(-3),2⟩,⟨14,(-2),6,20⟩,⟨10,2,18,(-8)⟩⟩,
  ⟨⟨30,(-12),(-18),(-6)⟩,⟨10,4,(-4),24⟩,⟨14,20,(-2),(-6)⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨40,(-4),12,8⟩,⟨5,25,3,(-2)⟩,⟨14,(-2),(-6),(-20)⟩,⟨10,2,(-18),8⟩⟩,
  ⟨⟨30,18,(-6),12⟩,⟨10,4,24,(-4)⟩,⟨14,2,(-6),(-20)⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨30,18,6,(-12)⟩,⟨10,4,(-24),4⟩,⟨14,2,6,20⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨30,6,18,(-12)⟩,⟨10,(-24),4,4⟩,⟨14,6,2,20⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨30,6,18,12⟩,⟨10,(-24),4,(-4)⟩,⟨14,6,2,(-20)⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨10,(-6),28,(-2)⟩,⟨15,(-21),(-6),9⟩,⟨24,12,0,12⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨10,2,(-28),6⟩,⟨15,(-9),6,21⟩,⟨24,(-12),0,(-12)⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨30,12,(-18),(-6)⟩,⟨10,(-4),(-4),24⟩,⟨14,(-20),(-2),(-6)⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨40,8,12,4⟩,⟨5,(-2),3,(-25)⟩,⟨14,(-20),(-6),2⟩,⟨10,8,(-18),(-2)⟩⟩,
  ⟨⟨10,14,12,(-22)⟩,⟨10,20,(-12),8⟩,⟨26,(-2),12,10⟩,⟨20,(-8),(-12),(-8)⟩⟩,
  ⟨⟨10,14,22,(-12)⟩,⟨10,20,(-8),12⟩,⟨26,(-2),(-10),(-12)⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨30,(-6),(-12),18⟩,⟨5,(-5),(-18),(-17)⟩,⟨16,20,0,(-4)⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨15,6,3,(-27)⟩,⟨10,20,12,8⟩,⟨31,(-10),3,5⟩,⟨10,8,(-18),2⟩⟩,
  ⟨⟨20,(-8),(-8),24⟩,⟨20,16,(-14),(-6)⟩,⟨16,(-16),(-4),(-12)⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨30,6,(-12),(-18)⟩,⟨5,5,(-18),17⟩,⟨16,(-20),0,4⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨10,10,20,18⟩,⟨30,12,(-12),0⟩,⟨6,6,12,(-18)⟩,⟨20,(-16),4,0⟩⟩,
  ⟨⟨15,27,3,(-6)⟩,⟨10,(-8),12,(-20)⟩,⟨31,(-5),3,10⟩,⟨10,(-2),(-18),(-8)⟩⟩,
  ⟨⟨10,22,(-14),(-12)⟩,⟨10,(-8),(-20),12⟩,⟨26,(-10),2,(-12)⟩,⟨20,8,8,12⟩⟩,
  ⟨⟨10,(-20),(-18),(-10)⟩,⟨30,12,0,(-12)⟩,⟨6,(-12),18,(-6)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨10,(-18),(-20),(-10)⟩,⟨30,0,12,(-12)⟩,⟨6,18,(-12),(-6)⟩,⟨20,0,(-4),16⟩⟩,
  ⟨⟨20,8,(-24),8⟩,⟨20,(-16),6,14⟩,⟨16,16,12,4⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨20,8,24,8⟩,⟨20,14,(-6),(-16)⟩,⟨16,4,(-12),16⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨5,22,(-17),9⟩,⟨30,(-12),(-12),0⟩,⟨21,6,15,9⟩,⟨10,8,2,(-18)⟩⟩,
  ⟨⟨15,6,3,27⟩,⟨10,20,12,(-8)⟩,⟨31,(-10),3,(-5)⟩,⟨10,8,(-18),(-2)⟩⟩,
  ⟨⟨15,(-27),3,6⟩,⟨10,8,12,20⟩,⟨31,5,3,(-10)⟩,⟨10,2,(-18),8⟩⟩,
  ⟨⟨15,(-27),(-3),(-6)⟩,⟨10,8,(-12),(-20)⟩,⟨31,5,(-3),10⟩,⟨10,2,18,(-8)⟩⟩,
  ⟨⟨30,(-18),6,12⟩,⟨5,17,5,18⟩,⟨16,4,(-20),0⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨15,(-6),(-3),27⟩,⟨10,(-20),(-12),(-8)⟩,⟨31,10,(-3),(-5)⟩,⟨10,(-8),18,(-2)⟩⟩,
  ⟨⟨15,(-3),6,(-27)⟩,⟨10,(-12),20,8⟩,⟨31,(-3),(-10),5⟩,⟨10,18,8,2⟩⟩,
  ⟨⟨5,(-9),17,(-22)⟩,⟨30,0,12,12⟩,⟨21,(-9),(-15),(-6)⟩,⟨10,18,(-2),(-8)⟩⟩,
  ⟨⟨10,12,(-22),(-14)⟩,⟨10,(-12),8,(-20)⟩,⟨26,12,10,2⟩,⟨20,(-12),(-8),8⟩⟩,
  ⟨⟨20,(-24),8,8⟩,⟨20,6,14,(-16)⟩,⟨16,12,4,16⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨20,24,8,(-8)⟩,⟨20,(-6),14,16⟩,⟨16,(-12),4,(-16)⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨10,(-10),(-20),(-18)⟩,⟨30,(-12),12,0⟩,⟨6,(-6),(-12),18⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨30,12,(-6),18⟩,⟨5,18,(-5),(-17)⟩,⟨16,0,20,(-4)⟩,⟨20,(-12),(-8),(-8)⟩⟩,
  ⟨⟨20,8,8,24⟩,⟨20,14,(-16),(-6)⟩,⟨16,4,16,(-12)⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨20,8,(-24),(-8)⟩,⟨20,14,6,16⟩,⟨16,4,12,(-16)⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨20,8,24,(-8)⟩,⟨20,(-16),(-6),(-14)⟩,⟨16,16,(-12),(-4)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨15,3,(-27),(-6)⟩,⟨10,12,8,(-20)⟩,⟨31,3,5,10⟩,⟨10,(-18),2,(-8)⟩⟩,
  ⟨⟨15,6,27,(-3)⟩,⟨10,20,(-8),(-12)⟩,⟨31,(-10),(-5),(-3)⟩,⟨10,8,(-2),18⟩⟩,
  ⟨⟨20,(-24),(-8),(-8)⟩,⟨20,6,16,(-14)⟩,⟨16,12,(-16),(-4)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨10,(-14),(-12),22⟩,⟨15,15,(-18),(-3)⟩,⟨24,(-12),0,(-12)⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨10,(-14),(-22),12⟩,⟨15,15,3,18⟩,⟨24,(-12),12,0⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨40,(-4),8,12⟩,⟨5,5,18,(-17)⟩,⟨14,(-10),(-12),(-14)⟩,⟨10,18,(-8),(-2)⟩⟩,
  ⟨⟨40,4,12,8⟩,⟨5,(-5),(-17),18⟩,⟨14,10,(-14),(-12)⟩,⟨10,(-18),(-2),(-8)⟩⟩,
  ⟨⟨40,(-12),(-8),4⟩,⟨5,17,(-18),(-5)⟩,⟨14,14,12,10⟩,⟨10,2,8,(-18)⟩⟩,
  ⟨⟨10,(-22),12,(-14)⟩,⟨15,3,18,15⟩,⟨24,12,0,(-12)⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨30,(-6),18,(-12)⟩,⟨5,(-5),(-17),(-18)⟩,⟨16,20,(-4),0⟩,⟨20,(-8),(-8),12⟩⟩,
  ⟨⟨15,27,(-6),3⟩,⟨10,(-8),(-20),12⟩,⟨31,(-5),10,3⟩,⟨10,(-2),(-8),(-18)⟩⟩,
  ⟨⟨15,27,(-3),(-6)⟩,⟨10,(-8),(-12),(-20)⟩,⟨31,(-5),(-3),10⟩,⟨10,(-2),18,(-8)⟩⟩,
  ⟨⟨5,17,(-9),22⟩,⟨30,12,0,(-12)⟩,⟨21,(-15),(-9),6⟩,⟨10,(-2),18,8⟩⟩,
  ⟨⟨10,22,14,(-12)⟩,⟨10,(-8),20,12⟩,⟨26,(-10),(-2),(-12)⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨30,6,12,18⟩,⟨5,5,18,(-17)⟩,⟨16,(-20),0,(-4)⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨30,(-18),(-6),(-12)⟩,⟨5,17,(-5),(-18)⟩,⟨16,4,20,0⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨10,(-20),10,18⟩,⟨30,12,12,0⟩,⟨6,(-12),6,(-18)⟩,⟨20,(-4),(-16),0⟩⟩,
  ⟨⟨10,(-20),18,(-10)⟩,⟨30,12,0,(-12)⟩,⟨6,(-12),(-18),(-6)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨5,22,(-9),(-17)⟩,⟨30,(-12),0,(-12)⟩,⟨21,6,(-9),15⟩,⟨10,8,18,2⟩⟩,
  ⟨⟨10,12,22,14⟩,⟨10,(-12),(-8),20⟩,⟨26,12,(-10),(-2)⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨10,12,(-14),(-22)⟩,⟨10,(-12),(-20),8⟩,⟨26,12,2,10⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨30,(-6),(-18),(-12)⟩,⟨5,(-5),17,(-18)⟩,⟨16,20,4,0⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨10,(-14),(-12),(-22)⟩,⟨10,(-20),12,8⟩,⟨26,2,(-12),10⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨20,8,(-8),24⟩,⟨20,(-16),(-14),(-6)⟩,⟨16,16,(-4),(-12)⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨10,(-14),(-22),(-12)⟩,⟨10,(-20),8,12⟩,⟨26,2,10,(-12)⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨10,10,(-18),20⟩,⟨30,12,0,(-12)⟩,⟨6,6,18,12⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨10,22,14,12⟩,⟨10,(-8),20,(-12)⟩,⟨26,(-10),(-2),12⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨5,17,(-22),9⟩,⟨30,12,12,0⟩,⟨21,(-15),(-6),9⟩,⟨10,(-2),(-8),(-18)⟩⟩,
  ⟨⟨10,(-18),(-10),20⟩,⟨30,0,(-12),(-12)⟩,⟨6,18,(-6),12⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨10,20,(-18),(-10)⟩,⟨30,(-12),0,(-12)⟩,⟨6,12,18,(-6)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨5,9,22,17⟩,⟨30,0,(-12),12⟩,⟨21,9,6,(-15)⟩,⟨10,(-18),8,(-2)⟩⟩,
  ⟨⟨30,(-18),6,(-12)⟩,⟨5,17,5,(-18)⟩,⟨16,4,(-20),0⟩,⟨20,8,8,12⟩⟩,
  ⟨⟨5,(-25),2,(-15)⟩,⟨10,(-8),(-20),12⟩,⟨11,(-7),14,15⟩,⟨30,6,0,(-6)⟩⟩,
  ⟨⟨10,10,(-20),18⟩,⟨30,12,12,0⟩,⟨6,6,(-12),(-18)⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨5,22,17,(-9)⟩,⟨30,(-12),12,0⟩,⟨21,6,(-15),(-9)⟩,⟨10,8,(-2),18⟩⟩,
  ⟨⟨20,(-8),(-24),8⟩,⟨20,16,6,14⟩,⟨16,(-16),12,4⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨15,6,(-3),(-27)⟩,⟨10,20,(-12),8⟩,⟨31,(-10),(-3),5⟩,⟨10,8,18,2⟩⟩,
  ⟨⟨5,(-2),15,25⟩,⟨10,20,(-12),8⟩,⟨11,(-14),(-15),7⟩,⟨30,0,6,(-6)⟩⟩,
  ⟨⟨20,(-8),(-24),8⟩,⟨20,(-14),6,(-16)⟩,⟨16,(-4),12,16⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨30,6,(-12),18⟩,⟨5,5,(-18),(-17)⟩,⟨16,(-20),0,(-4)⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨5,9,(-17),(-22)⟩,⟨30,0,(-12),12⟩,⟨21,9,15,(-6)⟩,⟨10,(-18),2,(-8)⟩⟩,
  ⟨⟨5,(-17),(-22),(-9)⟩,⟨30,(-12),12,0⟩,⟨21,15,(-6),(-9)⟩,⟨10,2,(-8),18⟩⟩,
  ⟨⟨40,(-12),4,(-8)⟩,⟨5,(-3),(-25),2⟩,⟨14,6,2,20⟩,⟨10,18,(-2),(-8)⟩⟩,
  ⟨⟨40,(-12),8,(-4)⟩,⟨5,(-3),(-2),25⟩,⟨14,6,(-20),(-2)⟩,⟨10,18,8,2⟩⟩,
  ⟨⟨10,2,6,28⟩,⟨15,(-9),21,(-6)⟩,⟨24,(-12),(-12),0⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨30,(-6),12,(-18)⟩,⟨10,24,(-4),(-4)⟩,⟨14,(-6),(-20),(-2)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨30,(-6),18,12⟩,⟨10,24,4,(-4)⟩,⟨14,(-6),2,(-20)⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨40,4,(-8),12⟩,⟨5,(-25),2,3⟩,⟨14,2,20,(-6)⟩,⟨10,(-2),(-8),(-18)⟩⟩,
  ⟨⟨30,(-18),12,6⟩,⟨10,(-4),(-4),(-24)⟩,⟨14,(-2),(-20),6⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨40,(-8),12,4⟩,⟨5,2,3,(-25)⟩,⟨14,20,(-6),2⟩,⟨10,(-8),(-18),(-2)⟩⟩,
  ⟨⟨30,(-12),(-18),6⟩,⟨10,4,(-4),(-24)⟩,⟨14,20,(-2),6⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨40,(-4),(-12),8⟩,⟨5,25,(-3),(-2)⟩,⟨14,(-2),6,(-20)⟩,⟨10,2,18,8⟩⟩,
  ⟨⟨30,18,6,12⟩,⟨10,4,(-24),(-4)⟩,⟨14,2,6,(-20)⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨40,8,(-12),4⟩,⟨5,(-2),(-3),(-25)⟩,⟨14,(-20),6,2⟩,⟨10,8,18,(-2)⟩⟩,
  ⟨⟨10,28,2,6⟩,⟨15,(-6),(-9),21⟩,⟨24,0,(-12),(-12)⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨40,(-4),12,(-8)⟩,⟨5,25,3,2⟩,⟨14,(-2),(-6),20⟩,⟨10,2,(-18),(-8)⟩⟩,
  ⟨⟨30,(-12),6,18⟩,⟨10,4,(-24),4⟩,⟨14,20,6,2⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨10,(-28),(-6),(-2)⟩,⟨15,6,(-21),9⟩,⟨24,0,12,12⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨10,(-6),(-2),(-28)⟩,⟨15,(-21),9,6⟩,⟨24,12,12,0⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨30,(-6),(-12),18⟩,⟨10,24,4,4⟩,⟨14,(-6),20,2⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨30,(-12),(-6),(-18)⟩,⟨10,4,24,(-4)⟩,⟨14,20,(-6),(-2)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨40,8,(-4),12⟩,⟨5,(-2),25,3⟩,⟨14,(-20),(-2),(-6)⟩,⟨10,8,2,(-18)⟩⟩,
  ⟨⟨5,22,(-17),(-9)⟩,⟨30,(-12),(-12),0⟩,⟨21,6,15,(-9)⟩,⟨10,8,2,18⟩⟩,
  ⟨⟨15,6,(-3),27⟩,⟨10,20,(-12),(-8)⟩,⟨31,(-10),(-3),(-5)⟩,⟨10,8,18,(-2)⟩⟩,
  ⟨⟨20,(-8),24,8⟩,⟨20,(-14),(-6),(-16)⟩,⟨16,(-4),(-12),16⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨15,(-27),3,(-6)⟩,⟨10,8,12,(-20)⟩,⟨31,5,3,10⟩,⟨10,2,(-18),(-8)⟩⟩,
  ⟨⟨15,(-6),27,3⟩,⟨10,(-20),(-8),12⟩,⟨31,10,(-5),3⟩,⟨10,(-8),(-2),(-18)⟩⟩,
  ⟨⟨10,(-14),22,12⟩,⟨10,(-20),(-8),(-12)⟩,⟨26,2,(-10),12⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨10,(-14),(-22),12⟩,⟨10,(-20),8,(-12)⟩,⟨26,2,10,12⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨10,10,18,(-20)⟩,⟨30,12,0,12⟩,⟨6,6,(-18),(-12)⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨10,(-20),18,10⟩,⟨30,12,0,12⟩,⟨6,(-12),(-18),6⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨15,(-3),(-27),6⟩,⟨10,(-12),8,20⟩,⟨31,(-3),5,(-10)⟩,⟨10,18,2,8⟩⟩,
  ⟨⟨5,9,17,(-22)⟩,⟨30,0,12,12⟩,⟨21,9,(-15),(-6)⟩,⟨10,(-18),(-2),(-8)⟩⟩,
  ⟨⟨5,17,(-9),(-22)⟩,⟨30,12,0,12⟩,⟨21,(-15),(-9),(-6)⟩,⟨10,(-2),18,(-8)⟩⟩,
  ⟨⟨5,17,(-22),(-9)⟩,⟨30,12,12,0⟩,⟨21,(-15),(-6),(-9)⟩,⟨10,(-2),(-8),18⟩⟩,
  ⟨⟨35,(-3),(-2),(-19)⟩,⟨20,(-6),16,14⟩,⟨11,21,(-2),5⟩,⟨10,(-6),(-16),10⟩⟩,
  ⟨⟨5,9,22,(-17)⟩,⟨30,0,(-12),(-12)⟩,⟨21,9,6,15⟩,⟨10,(-18),8,2⟩⟩,
  ⟨⟨35,3,19,2⟩,⟨20,6,(-14),(-16)⟩,⟨11,(-21),(-5),2⟩,⟨10,6,(-10),16⟩⟩,
  ⟨⟨35,(-2),(-19),(-3)⟩,⟨20,16,14,(-6)⟩,⟨11,(-2),5,21⟩,⟨10,(-16),10,(-6)⟩⟩,
  ⟨⟨30,(-18),12,(-6)⟩,⟨5,17,18,(-5)⟩,⟨16,4,0,20⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨30,(-18),(-12),6⟩,⟨5,17,(-18),5⟩,⟨16,4,0,(-20)⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨30,12,18,(-6)⟩,⟨5,18,(-17),(-5)⟩,⟨16,0,(-4),20⟩,⟨20,(-12),(-8),(-8)⟩⟩,
  ⟨⟨5,22,9,(-17)⟩,⟨30,(-12),0,(-12)⟩,⟨21,6,9,15⟩,⟨10,8,(-18),2⟩⟩,
  ⟨⟨35,19,2,3⟩,⟨20,(-14),(-16),6⟩,⟨11,(-5),2,(-21)⟩,⟨10,(-10),16,6⟩⟩,
  ⟨⟨10,22,(-4),(-18)⟩,⟨15,13,10,17⟩,⟨24,(-4),(-16),4⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨10,(-18),22,(-4)⟩,⟨15,17,13,10⟩,⟨24,4,(-4),(-16)⟩,⟨20,(-8),(-8),12⟩⟩,
  ⟨⟨10,18,(-22),4⟩,⟨15,(-17),(-13),(-10)⟩,⟨24,(-4),4,16⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨10,(-22),4,18⟩,⟨15,(-13),(-10),(-17)⟩,⟨24,4,16,(-4)⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨10,(-22),(-12),14⟩,⟨15,3,(-18),(-15)⟩,⟨24,12,0,12⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨40,12,8,(-4)⟩,⟨5,(-17),18,5⟩,⟨14,(-14),(-12),(-10)⟩,⟨10,(-2),(-8),18⟩⟩,
  ⟨⟨10,18,22,(-4)⟩,⟨15,(-17),13,10⟩,⟨24,(-4),(-4),(-16)⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨10,(-22),4,(-18)⟩,⟨15,(-13),(-10),17⟩,⟨24,4,16,4⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨10,28,2,(-6)⟩,⟨15,(-6),(-9),(-21)⟩,⟨24,0,(-12),12⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨10,6,(-28),(-2)⟩,⟨15,21,6,9⟩,⟨24,(-12),0,12⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨15,(-3),27,(-6)⟩,⟨10,(-12),(-8),(-20)⟩,⟨31,(-3),(-5),10⟩,⟨10,18,(-2),(-8)⟩⟩,
  ⟨⟨5,(-9),(-22),(-17)⟩,⟨30,0,12,(-12)⟩,⟨21,(-9),(-6),15⟩,⟨10,18,(-8),2⟩⟩,
  ⟨⟨20,(-24),(-8),8⟩,⟨20,6,(-14),(-16)⟩,⟨16,12,(-4),16⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨5,17,22,9⟩,⟨30,12,(-12),0⟩,⟨21,(-15),6,9⟩,⟨10,(-2),8,(-18)⟩⟩,
  ⟨⟨10,(-20),(-10),(-18)⟩,⟨30,12,(-12),0⟩,⟨6,(-12),(-6),18⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨10,(-20),10,(-18)⟩,⟨30,12,12,0⟩,⟨6,(-12),6,18⟩,⟨20,(-4),(-16),0⟩⟩,
  ⟨⟨10,18,(-10),20⟩,⟨30,0,(-12),(-12)⟩,⟨6,(-18),(-6),12⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨10,18,10,20⟩,⟨30,0,12,(-12)⟩,⟨6,(-18),6,12⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨15,6,(-27),3⟩,⟨10,20,8,12⟩,⟨31,(-10),5,3⟩,⟨10,8,2,(-18)⟩⟩,
  ⟨⟨5,9,(-22),(-17)⟩,⟨30,0,12,(-12)⟩,⟨21,9,(-6),15⟩,⟨10,(-18),(-8),2⟩⟩,
  ⟨⟨40,4,(-12),(-8)⟩,⟨5,(-25),(-3),2⟩,⟨14,2,6,20⟩,⟨10,(-2),18,(-8)⟩⟩,
  ⟨⟨40,8,12,(-4)⟩,⟨5,(-2),3,25⟩,⟨14,(-20),(-6),(-2)⟩,⟨10,8,(-18),2⟩⟩,
  ⟨⟨40,12,(-4),8⟩,⟨5,3,25,(-2)⟩,⟨14,(-6),(-2),(-20)⟩,⟨10,(-18),2,8⟩⟩,
  ⟨⟨10,2,28,(-6)⟩,⟨15,(-9),(-6),(-21)⟩,⟨24,(-12),0,12⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨40,(-8),4,(-12)⟩,⟨5,2,(-25),(-3)⟩,⟨14,20,2,6⟩,⟨10,(-8),(-2),18⟩⟩,
  ⟨⟨10,18,20,10⟩,⟨30,0,(-12),12⟩,⟨6,(-18),12,6⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨15,(-27),6,3⟩,⟨10,8,20,12⟩,⟨31,5,(-10),3⟩,⟨10,2,8,(-18)⟩⟩,
  ⟨⟨10,(-22),14,(-12)⟩,⟨10,8,20,12⟩,⟨26,10,(-2),(-12)⟩,⟨20,(-8),(-8),12⟩⟩,
  ⟨⟨15,(-27),(-6),(-3)⟩,⟨10,8,(-20),(-12)⟩,⟨31,5,10,(-3)⟩,⟨10,2,(-8),18⟩⟩,
  ⟨⟨10,(-22),12,(-14)⟩,⟨10,8,(-12),(-20)⟩,⟨26,10,12,2⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨10,14,(-12),22⟩,⟨10,20,12,(-8)⟩,⟨26,(-2),(-12),(-10)⟩,⟨20,(-8),12,8⟩⟩,
  ⟨⟨10,(-12),(-22),14⟩,⟨10,12,8,20⟩,⟨26,(-12),10,(-2)⟩,⟨20,12,(-8),(-8)⟩⟩,
  ⟨⟨15,3,27,6⟩,⟨10,12,(-8),20⟩,⟨31,3,(-5),(-10)⟩,⟨10,(-18),(-2),8⟩⟩,
  ⟨⟨15,3,6,27⟩,⟨10,12,20,(-8)⟩,⟨31,3,(-10),(-5)⟩,⟨10,(-18),8,(-2)⟩⟩,
  ⟨⟨30,18,12,6⟩,⟨5,(-17),18,5⟩,⟨16,(-4),0,(-20)⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨15,(-3),(-6),27⟩,⟨10,(-12),(-20),(-8)⟩,⟨31,(-3),10,(-5)⟩,⟨10,18,(-8),(-2)⟩⟩]

def classes : Array ClassData := #[
  ⟨367,70,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,14,17,18,19,6,20,21,22,19,23,24,25,25,26,17,25,27,28,29,30,31,32,30,33,34,22,35,36,12,7,37,38,39,40,1,28,41,42,43,44,45,46,47]⟩,
  ⟨373,62,#[48,49,50,51,50,49,52,53,54,55,56,53,57,58,59,60,50,61,62,63,64,65,66,67,68,69,70,49,71,72,73,74,75,76,55,77,78,74,79,80,81,82,82,71,83,58,84,72,85,86,69,87,88,56,49,87,89,77,90,91,92,93,94,95,61,96,70,78,97,94,98,65,59,99,81,50,51,100,57,64,67,101,59,61,68,69,71,96,77,86,50,60,100,58,61,69,102,49,103,91,104,105,61,86,50,57,53,86]⟩,
  ⟨7,6,#[16,106,107,108,109,2,110,111,112,113,114,42,44,115,38,3,116,117,115,3,38,118,3,119,120,121,122,118,123,124,125,126,127,118,109,108,128,129,130,14,41,14,131,107,132,41,133,134,135,136,137,130,6,3,115,117,38,47,138,124,139,34,140,129,10,141,28,142,118,4,143,144,14,145,146,133,136,147,31,148,14,149,150,21]⟩,
  ⟨403,46,#[151,152,153,154,84,155,84,156,83,157,97,52,158,159,160,161,162,163,151,52,164,165,166,88,167,168,169,170,171,51,172,54,173,51,156,154,166,174,175,176,177,162,178,179,180,181,182,183,184,185,186,187,90,183]⟩,
  ⟨363,90,#[58,72,60,96,65,68,58,68,88,188,186,160,93,92,81,74,172,189,169,56,157,99,56,72,61,49,49,67,61,53,65,70,88,86,101,91,154,178,94,72,96,51,190,163,191,159,192,93,154,177,179,55,193,64,54,194,166,88,79,195,196,88,154,101,177,77,197,55,55,69,70,66,77,172,81,58,198,61,64,186,188,199,157,200,50,53,67,166,72,154,88,78,179,51,159,81,101,193,70,49,96,53,66,58,179,55,166,98]⟩,
  ⟨67,6,#[138,201,202,203,16,13,43,43,204,205,15,18,149,149,206,207,118,149,208,150,150,116,207,209,210,26,30,211,212,116,213,28,25,211,205,14,214,27,215,106,108,108,135,134,133,216,217,33,33,21,35,10,39,31,218,219,9,29,42,17,202,14,25,112,115,6,8,115,120,127,31,123,220,221,222,13,223,130,3,224,108,119,207,134]⟩,
  ⟨7,22,#[33,225,16,13,12,13,35,20,136,33,16,22,7,224,224,40,3,226,32,29,3,118,227,118,149,28,207,213,228,118,116,120,31,45,229,212,30,21,18,230,211,21,46,231,15,108,109,5,6,24,203,19,137,26,1,232,30,10,3,42]⟩,
  ⟨23,122,#[61,164,233,100,72,66,68,186,72,68,185,234,74,168,77,157,188,98,81,105,78,192,159,197,157,60,157,49,51,177,68,48,76,157,78,234,186,61,86,67,153,61,60,64,56,78,77,49,235,96,91,69,95,166,88,61,236,81,67,55,58,74,182,174,78,163,164,88,91,50,61,86,95,92,163,188,89,172,154,66,53,152,193,91,237,70,60,186,168,77,157,55,238,186,53,74,157,70,177,186,234,67,153,92,53,49,96,166,179,67,78,50,191,188,49,91,52,49,74,182]⟩,
  ⟨127,6,#[42,15,145,14,138,214,107,17,211,12,239,138,10,240,241,242,242,243,142,207,207,244,245,213,118,227,228,0,4,246,246,247,144,120,40,248,5,249,7,214,250,220,20,33,203,17,22,139,251,33,232,147,252,45,221,253,254,221,18,43,1,108,146,204,149,255,256,257,210,25,258,32,108,46,128,132,19,119,120,11,34,44,3,33]⟩,
  ⟨7,34,#[228,136,35,28,37,38,33,41,228,136,35,33,42,259,43,145,260,126,232,29,27,26,0,259,44,45,44,142,149,119,261,262,263,264,265,266,108,265,15,267,0,268,23,2,3,268,6,128,11,47,269,208,9,141,252,229,212,31,106,126,232,270,26,25,108,244,13,108,271,23,229,33]⟩,
  ⟨3,42,#[272,91,198,74,80,200,273,69,89,197,105,49,151,64,73,274,275,60,276,277,78,197,198,278,100,279,82,280,78,49,281,282,61,74,283,284,66,84,63,285,101,61,165,151,190,48,74,151,77,286,287,91,95,104,93,69,65,198,288,289,48,100,290,83,283,151,285,197,77,78,56,291]⟩,
  ⟨7,42,#[113,292,1,145,43,259,293,2,265,146,294,113,139,133,35,33,217,22,22,295,35,12,31,24,296,297,31,7,229,120,298,17,139,26,14,138,34,25,26,149,241,242,10,207,299,25,228,211,213,116,300,15,7,43,204,301,131,107,33,135,144,47,4,215,108,113,44,116,302,128,109,139]⟩,
  ⟨17,22,#[116,28,244,10,11,47,213,118,28,269,9,118,3,303,42,249,304,4,3,2,43,305,25,25,220,26,124,258,117,306,307,18,308,21,33,136,136,27,309,120,114,45,209,209,246,240,6,250,35,6,16,254,310,15,311,43,312,2,313,31]⟩,
  ⟨3,54,#[314,71,98,287,99,60,58,154,179,67,77,70,153,233,65,89,91,315,50,72,59,164,58,316,55,50,168,53,81,91,100,50,168,314,95,81,66,68,164,157,53,48,51,92,58,153,65,50,86,163,68,153,168,317,188,56,98,96,189,186,318,77,66,99,319,69,60,52,316,88,68,94,92,320,315,321,81,74,86,159,274,71,194,55,64,80,153,316,154,78,67,59,322,50,77,89,314,66,105,60,323,58,65,86,168,179,98,77,99,70,88,316,317,233,151,153,53,65,64,168]⟩,
  ⟨67,42,#[5,15,7,324,221,325,40,214,5,40,46,5,134,140,12,17,326,133,133,19,16,22,3,117,115,224,37,130,11,6,30,27,46,21,108,109,2,214,1,119,299,28,47,8,327,328,30,39,329,0,253,330,130,331,259,14,20,19,136,41,32,221,9,42,203,42,149,118,213,332,110,46]⟩,
  ⟨7,58,#[208,10,6,19,137,20,8,9,17,18,47,150,211,26,333,1,0,25,32,23,246,258,223,27,31,30,30,30,329,32,3,117,2,37,47,11,8,9,224,40,14,205,42,112,43,16,17,38,41,35,43,39,25,2,17,28,263,245,20,12,115,39,118,207,45,266]⟩,
  ⟨363,138,#[186,49,96,172,200,178,86,165,50,97,169,160,277,104,66,166,67,334,97,164,166,50,96,188,159,158,280,90,56,48,167,200,277,322,334,162,335,61,156,64,67,336,90,337,159,338,153,336,68,154,49,160,335,165,273,166,66,86,273,88,338,190,280,61,154,68,156,190,72,154,157,65]⟩,
  ⟨127,42,#[128,330,130,46,294,41,339,14,128,42,145,128,21,340,341,342,16,136,13,225,343,133,226,4,47,39,298,29,297,309,8,129,145,344,34,18,15,265,344,44,38,37,209,3,38,230,345,118,302,346,347,292,109,231,41,2,41,225,348,20,117,115,38,21,14,16,10,261,329,5,349,145]⟩,
  ⟨7,70,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,14,17,18,19,6,20,21,22,19,23,24,25,25,26,17,25,27,28,29,30,31,32,30,33,34,22,35,36,12,7,37,38,39,40,1,28,41,42,43,44,45,46,47]⟩,
  ⟨13,62,#[48,49,50,51,50,49,52,53,54,55,56,53,57,58,59,60,50,61,62,63,64,65,66,67,68,69,70,49,71,72,73,74,75,76,55,77,78,74,79,80,81,82,82,71,83,58,84,72,85,86,69,87,88,56,49,87,89,77,90,91,92,93,94,95,61,96,70,78,97,94,98,65,59,99,81,50,51,100,57,64,67,101,59,61,68,69,71,96,77,86,50,60,100,58,61,69,102,49,103,91,104,105,61,86,50,57,53,86]⟩,
  ⟨367,6,#[16,106,107,108,109,2,110,111,112,113,114,42,44,115,38,3,116,117,115,3,38,118,3,119,120,121,122,118,123,124,125,126,127,118,109,108,128,129,130,14,41,14,131,107,132,41,133,134,135,136,137,130,6,3,115,117,38,47,138,124,139,34,140,129,10,141,28,142,118,4,143,144,14,145,146,133,136,147,31,148,14,149,150,21]⟩,
  ⟨43,46,#[151,152,153,154,84,155,84,156,83,157,97,52,158,159,160,161,162,163,151,52,164,165,166,88,167,168,169,170,171,51,172,54,173,51,156,154,166,174,175,176,177,162,178,179,180,181,182,183,184,185,186,187,90,183]⟩,
  ⟨3,90,#[58,72,60,96,65,68,58,68,88,188,186,160,93,92,81,74,172,189,169,56,157,99,56,72,61,49,49,67,61,53,65,70,88,86,101,91,154,178,94,72,96,51,190,163,191,159,192,93,154,177,179,55,193,64,54,194,166,88,79,195,196,88,154,101,177,77,197,55,55,69,70,66,77,172,81,58,198,61,64,186,188,199,157,200,50,53,67,166,72,154,88,78,179,51,159,81,101,193,70,49,96,53,66,58,179,55,166,98]⟩,
  ⟨427,6,#[138,201,202,203,16,13,43,43,204,205,15,18,149,149,206,207,118,149,208,150,150,116,207,209,210,26,30,211,212,116,213,28,25,211,205,14,214,27,215,106,108,108,135,134,133,216,217,33,33,21,35,10,39,31,218,219,9,29,42,17,202,14,25,112,115,6,8,115,120,127,31,123,220,221,222,13,223,130,3,224,108,119,207,134]⟩,
  ⟨367,22,#[33,225,16,13,12,13,35,20,136,33,16,22,7,224,224,40,3,226,32,29,3,118,227,118,149,28,207,213,228,118,116,120,31,45,229,212,30,21,18,230,211,21,46,231,15,108,109,5,6,24,203,19,137,26,1,232,30,10,3,42]⟩,
  ⟨383,122,#[61,164,233,100,72,66,68,186,72,68,185,234,74,168,77,157,188,98,81,105,78,192,159,197,157,60,157,49,51,177,68,48,76,157,78,234,186,61,86,67,153,61,60,64,56,78,77,49,235,96,91,69,95,166,88,61,236,81,67,55,58,74,182,174,78,163,164,88,91,50,61,86,95,92,163,188,89,172,154,66,53,152,193,91,237,70,60,186,168,77,157,55,238,186,53,74,157,70,177,186,234,67,153,92,53,49,96,166,179,67,78,50,191,188,49,91,52,49,74,182]⟩,
  ⟨487,6,#[42,15,145,14,138,214,107,17,211,12,239,138,10,240,241,242,242,243,142,207,207,244,245,213,118,227,228,0,4,246,246,247,144,120,40,248,5,249,7,214,250,220,20,33,203,17,22,139,251,33,232,147,252,45,221,253,254,221,18,43,1,108,146,204,149,255,256,257,210,25,258,32,108,46,128,132,19,119,120,11,34,44,3,33]⟩,
  ⟨367,34,#[228,136,35,28,37,38,33,41,228,136,35,33,42,259,43,145,260,126,232,29,27,26,0,259,44,45,44,142,149,119,261,262,263,264,265,266,108,265,15,267,0,268,23,2,3,268,6,128,11,47,269,208,9,141,252,229,212,31,106,126,232,270,26,25,108,244,13,108,271,23,229,33]⟩,
  ⟨363,42,#[272,91,198,74,80,200,273,69,89,197,105,49,151,64,73,274,275,60,276,277,78,197,198,278,100,279,82,280,78,49,281,282,61,74,283,284,66,84,63,285,101,61,165,151,190,48,74,151,77,286,287,91,95,104,93,69,65,198,288,289,48,100,290,83,283,151,285,197,77,78,56,291]⟩,
  ⟨367,42,#[113,292,1,145,43,259,293,2,265,146,294,113,139,133,35,33,217,22,22,295,35,12,31,24,296,297,31,7,229,120,298,17,139,26,14,138,34,25,26,149,241,242,10,207,299,25,228,211,213,116,300,15,7,43,204,301,131,107,33,135,144,47,4,215,108,113,44,116,302,128,109,139]⟩,
  ⟨377,22,#[116,28,244,10,11,47,213,118,28,269,9,118,3,303,42,249,304,4,3,2,43,305,25,25,220,26,124,258,117,306,307,18,308,21,33,136,136,27,309,120,114,45,209,209,246,240,6,250,35,6,16,254,310,15,311,43,312,2,313,31]⟩,
  ⟨363,54,#[314,71,98,287,99,60,58,154,179,67,77,70,153,233,65,89,91,315,50,72,59,164,58,316,55,50,168,53,81,91,100,50,168,314,95,81,66,68,164,157,53,48,51,92,58,153,65,50,86,163,68,153,168,317,188,56,98,96,189,186,318,77,66,99,319,69,60,52,316,88,68,94,92,320,315,321,81,74,86,159,274,71,194,55,64,80,153,316,154,78,67,59,322,50,77,89,314,66,105,60,323,58,65,86,168,179,98,77,99,70,88,316,317,233,151,153,53,65,64,168]⟩,
  ⟨427,42,#[5,15,7,324,221,325,40,214,5,40,46,5,134,140,12,17,326,133,133,19,16,22,3,117,115,224,37,130,11,6,30,27,46,21,108,109,2,214,1,119,299,28,47,8,327,328,30,39,329,0,253,330,130,331,259,14,20,19,136,41,32,221,9,42,203,42,149,118,213,332,110,46]⟩,
  ⟨367,58,#[208,10,6,19,137,20,8,9,17,18,47,150,211,26,333,1,0,25,32,23,246,258,223,27,31,30,30,30,329,32,3,117,2,37,47,11,8,9,224,40,14,205,42,112,43,16,17,38,41,35,43,39,25,2,17,28,263,245,20,12,115,39,118,207,45,266]⟩,
  ⟨3,138,#[186,49,96,172,200,178,86,165,50,97,169,160,277,104,66,166,67,334,97,164,166,50,96,188,159,158,280,90,56,48,167,200,277,322,334,162,335,61,156,64,67,336,90,337,159,338,153,336,68,154,49,160,335,165,273,166,66,86,273,88,338,190,280,61,154,68,156,190,72,154,157,65]⟩,
  ⟨487,42,#[128,330,130,46,294,41,339,14,128,42,145,128,21,340,341,342,16,136,13,225,343,133,226,4,47,39,298,29,297,309,8,129,145,344,34,18,15,265,344,44,38,37,209,3,38,230,345,118,302,346,347,292,109,231,41,2,41,225,348,20,117,115,38,21,14,16,10,261,329,5,349,145]⟩]

def rootTable : Array (List ℕ) := #[
[0,12,24,36],[1,17],[],[],[2,34],[],[],[],[],[3,21,27],[],[],
[],[],[],[],[4,32],[],[],[],[],[],[],[],
[],[5,13],[],[],[],[],[],[],[],[],[],[],
[6,18,30],[],[],[],[],[],[],[],[],[],[],[],
[],[7,25],[],[],[14,22],[],[],[],[],[],[],[],
[],[],[],[],[8,28],[],[],[],[],[],[],[],
[],[19,35],[],[],[],[],[],[],[],[9,15,33],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[23,31],[],[],[10,26],[],[],[],[],[],[],[],
[],[],[],[],[16,20],[],[],[],[],[],[],[],
[],[11,29],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[]]
private lemma lookup_root : ∀ z : Fin 37, z.val ∈ rootTable[z.val^2%144]! := by decide +kernel

def triples (r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 37).flatMap fun x => (List.range 37).flatMap fun y =>
    if x ≤ y then (rootTable[(r+144-(x^2+y^2)%144)%144]!).filterMap fun z =>
      if y ≤ z then some (x,y,z) else none
    else []

lemma in_triples {x y z r : ℕ} (h : x ≤ y) (h' : y ≤ z) (hu : z ≤ 36)
    (hr : (x^2+y^2+z^2)%144=r) : (x,y,z) ∈ triples r := by
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨y,List.mem_range.mpr (by omega),?_⟩
  simp only [if_pos h, List.mem_filterMap]
  have index : (r+144-(x^2+y^2)%144)%144=z^2%144 := by omega
  rw [index]
  exact ⟨z,lookup_root ⟨z,by omega⟩,by simp [h']⟩

def certified (j : Fin 36) : Bool :=
  let e := classes[j.val]!
  let ts := triples e.residue
  decide (e.p<720 ∧ e.residue%4=2 ∧ e.residue<144 ∧
    (40*j.val+29)%1440=(e.p^2+10*e.residue)%1440) &&
    ts.zipIdx.all fun ⟨(x,y,z),i⟩ =>
      let k := e.witnesses[i]?.getD frames.size
      decide (k < frames.size) && hit frames[k]! e.p x y z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gram : frames.all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert0 : certified 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert1 : certified 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert2 : certified 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert3 : certified 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert4 : certified 4=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert5 : certified 5=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert6 : certified 6=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert7 : certified 7=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert8 : certified 8=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert9 : certified 9=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert10 : certified 10=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert11 : certified 11=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert12 : certified 12=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert13 : certified 13=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert14 : certified 14=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert15 : certified 15=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert16 : certified 16=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert17 : certified 17=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert18 : certified 18=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert19 : certified 19=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert20 : certified 20=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert21 : certified 21=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert22 : certified 22=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert23 : certified 23=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert24 : certified 24=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert25 : certified 25=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert26 : certified 26=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert27 : certified 27=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert28 : certified 28=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert29 : certified 29=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert30 : certified 30=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert31 : certified 31=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert32 : certified 32=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert33 : certified 33=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert34 : certified 34=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert35 : certified 35=true := by decide +kernel

theorem table (j : Fin 36) : certified j=true := by
  fin_cases j
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35

lemma entry (j : Fin 36) :
    let e := classes[j.val]!
    e.p<720 ∧ e.residue%4=2 ∧ e.residue<144 ∧
      (40*j.val+29)%1440=(e.p^2+10*e.residue)%1440 := by
  have h := table j
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

lemma findFrame (j : Fin 36) (x y z : ℕ) (h : x ≤ y) (h' : y ≤ z) (hu : z ≤ 36)
    (hr : (x^2+y^2+z^2)%144=(classes[j.val]!).residue) :
    ∃ f : Frame, valid f = true ∧ hit f (classes[j.val]!).p x y z = true := by
  let e := classes[j.val]!
  let ts := triples e.residue
  have hin : (x,y,z) ∈ ts := in_triples h h' hu hr
  obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hin
  have hz : ((x,y,z),i) ∈ ts.zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_eq_getElem hi,hget]
  have certifiedJ := table j
  simp only [certified,Bool.and_eq_true] at certifiedJ
  have all := certifiedJ.2
  have found := List.all_eq_true.mp all _ hz
  let k := e.witnesses[i]?.getD frames.size
  change (decide (k < frames.size) && hit frames[k]! e.p x y z)=true at found
  simp only [Bool.and_eq_true] at found
  obtain ⟨hk,hf⟩ := found
  have hk' : k < frames.size := of_decide_eq_true hk
  refine ⟨frames[k]!,?_,hf⟩
  have H := Array.all_eq_true.mp gram k hk'
  simpa [getElem!_pos, hk'] using H

end SunFour
namespace SunFour
open SunPolygonal
open OeisA160324 (polygonalNumber)

private lemma initialBits : reachableWith 8000 80 5 4=2^8000-1 := by decide +kernel
private lemma tailBits : reachableWith 200000 320 6 3 / 2^8000 = 2^192000-1 := by decide +kernel

private lemma initial (n : ℕ) (hn : n<5000000000) : represents 5 4 n := by
  by_cases hs : n<8000
  · apply reachableWith_sound 8000 80
    rw [initialBits,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hs
  let x := Nat.findGreatest (fun i => polygonalNumber 5 i+8000 ≤ n) n
  have hx : polygonalNumber 5 x+8000 ≤ n := Nat.findGreatest_spec
    (P := fun i => polygonalNumber 5 i+8000 ≤ n) (Nat.zero_le _) (by change 0+8000 ≤ n; omega)
  have nx : x ≤ 60000 := by
    by_contra! h
    have H := Nat.mul_le_mul_right x (show 60001≤x by omega)
    nlinarith only [H,twice_polygon 3 x,hn,hx,h]
  have upp : n < polygonalNumber 5 (x+1)+8000 := by
    by_contra! h
    have H : x+1 ≤ n := by nlinarith only [h,twice_polygon 3 (x+1),Nat.zero_le (x*x)]
    exact Nat.findGreatest_is_greatest (P := fun i => polygonalNumber 5 i+8000 ≤ n)
      (show x<x+1 by omega) H h
  have step : polygonalNumber 5 (x+1)=polygonalNumber 5 x+3*x+1 := by
    nlinarith only [twice_polygon 3 x,twice_polygon 3 (x+1)]
  let rem := n-polygonalNumber 5 x
  have hl : 8000 ≤ rem := by dsimp [rem]; omega
  have hu : rem < 200000 := by dsimp [rem]; omega
  have bit : (reachableWith 200000 320 6 3).testBit rem = true := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hl
    rw [hv,Nat.add_comm 8000,Nat.testBit_add,tailBits,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨xs,hlen,he⟩ := reachableWith_sound 200000 320 6 3 rem bit
  exact ⟨x::xs, by simp [hlen], by simp only [value,he]; dsimp [rem]; omega⟩

private lemma identity (f : Frame) (ok : valid f=true) (p x y z : ℤ) :
    3*(linear f.a p x y z)^2+4*(linear f.b p x y z)^2+
    5*(linear f.c p x y z)^2+6*(linear f.d p x y z)^2 =
    6480*(p^2+10*(x^2+y^2+z^2)) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9,H10⟩ := ok.2
  unfold dot at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  unfold linear
  linear_combination p^2*H1 + (25*x^2)*H2 + (25*y^2)*H3 + (25*z^2)*H4 +
    (10*p*x)*H5+(10*p*y)*H6+(10*p*z)*H7+(50*x*y)*H8+(50*x*z)*H9+(50*y*z)*H10

private lemma linear_nonneg (a : Row) (ha : slope a=true) (p x y z b : ℤ)
    (hp : 50*b ≤ p) (hx : |x| ≤ b) (hy : |y| ≤ b) (hz : |z| ≤ b) :
    0 ≤ linear a p x y z := by
  obtain ⟨hpos,hs⟩ := of_decide_eq_true ha
  have t (v w : ℤ) (h : |w|≤b) : -( |v| * b ) ≤ v*w := by
    have H := mul_le_mul_of_nonneg_left h (abs_nonneg v)
    have H' := neg_abs_le (v*w)
    rw [abs_mul] at H'
    linarith only [H,H']
  have B : 0 ≤ b := le_trans (abs_nonneg x) hx
  unfold linear
  nlinarith only [t a.x x hx,t a.y y hy,t a.z z hz,
    mul_le_mul_of_nonneg_right hs B,mul_le_mul_of_nonneg_left hp hpos]

private def residue (x : ℤ) := (x%72).toNat

private lemma liftHit (a : Row) (p p0 : ℕ) (hp : p%360=p0%360) (x y z c : ℤ)
    (h : (linear a p0 (residue x) (residue y) (residue z)+c)%360=0) :
    (linear a p x y z+c)%360=0 := by
  have P : (p:ℤ) ≡ (p0:ℤ) [ZMOD 360] := by exact_mod_cast hp
  have aux (v : ℤ) : 5*v ≡ 5*(residue v :ℤ) [ZMOD 360] := by
    change _%360=_%360
    dsimp [residue]
    omega
  unfold linear at *
  have eq := ((((P.mul_left a.p).add ((aux x).mul_left a.x)).add
    ((aux y).mul_left a.y)).add ((aux z).mul_left a.z)).add_right c
  exact Eq.trans eq h

private lemma coordinate (a : Row) (ha : slope a=true) (p p0 : ℕ) (hp : p%360=p0%360)
    (x y z b c : ℤ) (hp' : 50*b ≤ (p:ℤ)) (hx : |x|≤b) (hy : |y|≤b)
    (hz : |z|≤b) (hc : 0≤c)
    (h : (linear a p0 (residue x) (residue y) (residue z)+c)%360=0) :
    ∃ v : ℕ, linear a p x y z=360*(v:ℤ)-c := by
  have e := liftHit a p p0 hp x y z c h
  have pos := linear_nonneg a ha p x y z b hp' hx hy hz
  exact ⟨((linear a p x y z+c)/360).toNat, by omega⟩

private lemma residue_square (v : ℤ) :
    v^2 = (residue v : ℤ)^2 + 144*((v/72)*(v%72)+36*(v/72)^2) := by
  have hv : v = v%72+72*(v/72) := by omega
  dsimp [residue]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  nth_rw 1 [hv]
  ring

private lemma ordered (j : Fin 36) (p n m : ℕ) (hp : p%360=(classes[j.val]!).p%360)
    (form : 40*n+29=p^2+10*m) (hr : m%144=(classes[j.val]!).residue)
    (x y z b : ℤ) (h50 : 50*b ≤ (p:ℤ))
    (H : x^2+y^2+z^2=(m:ℤ)) (hx : |x|≤b) (hy : |y|≤b) (hz : |z|≤b)
    (hxy : residue x ≤ residue y) (hyz : residue y ≤ residue z) (hu : residue z ≤ 36) :
    represents 5 4 n := by
  have rem : ((residue x)^2+(residue y)^2+(residue z)^2)%144=(classes[j.val]!).residue := by
    have E1 := residue_square x
    have E2 := residue_square y
    have E3 := residue_square z
    zify at hr ⊢
    omega
  obtain ⟨f,hf,hg⟩ := findFrame j _ _ _ hxy hyz hu rem
  have ident := identity f hf p x y z
  simp only [valid,Bool.and_eq_true] at hf
  obtain ⟨⟨⟨fa,fb⟩,fc⟩,fd⟩ := hf.1
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true hg
  obtain ⟨a,ea⟩ := coordinate f.a fa _ _ hp x y z b 60 h50 hx hy hz (by decide) ha
  obtain ⟨a',eb⟩ := coordinate f.b fb _ _ hp x y z b 90 h50 hx hy hz (by decide) hb
  obtain ⟨a'',ec⟩ := coordinate f.c fc _ _ hp x y z b 108 h50 hx hy hz (by decide) hc
  obtain ⟨a''',ed⟩ := coordinate f.d fd _ _ hp x y z b 120 h50 hx hy hz (by decide) hd
  rw [ea,eb,ec,ed,H] at ident
  refine ⟨[a,a',a'',a'''],rfl,?_⟩
  dsimp only [value]
  have A := twice_polygon 3 a
  have B := twice_polygon 4 a'
  have C := twice_polygon 5 a''
  have D := twice_polygon 6 a'''
  zify at form A B C D ⊢
  nlinarith only [ident,form,A,B,C,D]

private def signed (v : ℕ) : ℤ := if v%72 ≤ 36 then (v:ℤ) else -(v:ℤ)

private lemma signed_facts (v : ℕ) :
    residue (signed v)≤36 ∧ (signed v)^2=(v:ℤ)^2 ∧ |signed v|=(v:ℤ) := by
  dsimp [signed,residue]
  split <;> simp <;> omega

private lemma large (n : ℕ) (hn : 5000000000 ≤ n) : represents 5 4 n := by
  let j : Fin 36 := ⟨n%36,by omega⟩
  let p0 := (classes[j.val]!).p
  let r := (classes[j.val]!).residue
  obtain ⟨h0,hr4,hr0,hclass⟩ := entry j
  change p0<720 at h0
  change r%4=2 at hr4
  change r<144 at hr0
  change (40*(n%36)+29)%1440=(p0^2+10*r)%1440 at hclass
  let h := Nat.findGreatest (fun t => (720*t+p0)^2 ≤ 40*n+29) n
  have start : (720*560+p0)^2 ≤ 40*n+29 := by
    calc (720*560+p0)^2 ≤ (720*560+720)^2 := by gcongr
         _ ≤ 40*n+29 := by omega
  have lo := Nat.findGreatest_spec (P := fun t => (720*t+p0)^2≤40*n+29)
    (by omega : 560≤n) start
  have hh : 560≤h := Nat.le_findGreatest (P := fun t => (720*t+p0)^2≤40*n+29) (by omega) start
  let p := 720*h+p0
  change p^2≤40*n+29 at lo
  have hi : 40*n+29 < (p+720)^2 := by
    by_contra! fail
    have step : (720*(h+1)+p0)^2 ≤ 40*n+29 := by simpa [p,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using fail
    have le : h+1 ≤ n := by
      by_contra! dis
      nlinarith only [step,dis,hn,Nat.mul_self_le_mul_self dis, Nat.zero_le (h*p0),Nat.zero_le (p0^2)]
    exact Nat.findGreatest_is_greatest (P := fun t => (720*t+p0)^2≤40*n+29)
      (show h<h+1 by omega) le step
  have pp : p^2=p0^2+1440*(360*h^2+h*p0) := by dsimp [p]; ring
  let m := (40*n+29-p^2)/10
  have form : 40*n+29=p^2+10*m := by dsimp [m]; omega
  have hr : m%144=r := by dsimp [m]; omega
  have mx : ∀ v : ℕ, v^2 ≤ m → 50*v ≤ p := by
    intro v hv
    by_contra! big
    have H := Nat.mul_self_le_mul_self (show p+1≤50*v by omega)
    have pmin : 400000 ≤ p := by dsimp [p]; omega
    have HH := Nat.mul_le_mul_right p pmin
    nlinarith only [H,HH,pmin,hi,form,hv]
  obtain ⟨a,b,c,habc⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven m (by
    have hm : m%4=2 := by omega
    rintro ⟨d,k,e⟩
    cases d with
    | zero => simp at e; omega
    | succ d =>
      have E : m=4*(4^d*(8*k+7)) := by rw [e,pow_succ]; ring
      omega)
  have ba := mx a (by omega)
  have bb := mx b (by omega)
  have bc := mx c (by omega)
  obtain ⟨ua,sa,aa⟩ := signed_facts a
  obtain ⟨ub,sb,ab⟩ := signed_facts b
  obtain ⟨uc,sc,ac⟩ := signed_facts c
  have hp : p%360=p0%360 := by dsimp [p]; omega
  have g := ordered j p n m hp form hr
  let bound : ℤ := (p:ℤ)/50
  have h50 : 50*bound ≤ (p:ℤ) := by dsimp [bound]; omega
  have A : |signed a|≤bound := by dsimp [bound]; omega
  have B : |signed b|≤bound := by dsimp [bound]; omega
  have C : |signed c|≤bound := by dsimp [bound]; omega
  zify at habc
  rcases le_total (residue (signed a)) (residue (signed b)) with h|h <;>
    rcases le_total (residue (signed a)) (residue (signed c)) with h'|h' <;>
    rcases le_total (residue (signed b)) (residue (signed c)) with h''|h'' <;>
    first
    | exact g _ _ _ bound h50 (by omega) A B C (by omega) (by omega) uc
    | exact g _ _ _ bound h50 (by omega) A C B (by omega) (by omega) ub
    | exact g _ _ _ bound h50 (by omega) B A C (by omega) (by omega) uc
    | exact g _ _ _ bound h50 (by omega) B C A (by omega) (by omega) ua
    | exact g _ _ _ bound h50 (by omega) C A B (by omega) (by omega) ub
    | exact g _ _ _ bound h50 (by omega) C B A (by omega) (by omega) ua

end SunFour

theorem a160324_R1H1R1_H2 : OMAW_A160324_R1H1R1.H2 := by
  intro n
  apply SunPolygonal.to_catalog
  by_cases hn : n<5000000000
  · exact SunFour.initial n hn
  · exact SunFour.large n (by omega)

namespace SunFive

open SunPolygonal
open OeisA160324 (polygonalNumber)

/- ### Kernel certificates for the finite range below `10^10` -/

/-- Every `n < 1000` is a sum of one polygonal number of each of the orders `6,…,10`
with all five indices below `11`. -/
private lemma smallBits : reachableWith 1000 11 6 5 = 2 ^ 1000 - 1 := by decide +kernel

/-- Starting at order `7`, four polygonal positions with indices below `162` reach every
integer in the interval `[1000, 301001)`. -/
private lemma tailBits : reachableWith 301001 162 7 4 / 2 ^ 1000 = 2 ^ 300001 - 1 := by
  decide +kernel

/-- Any `n < 10^10` is a sum of one polygonal number of each of the orders `6,…,10`.
One hexagonal number is peeled off and the remainder is looked up in `tailBits`. -/
private lemma initial (n : ℕ) (hn : n < 10000000000) : represents 6 5 n := by
  by_cases hs : n < 1000
  · apply reachableWith_sound 1000 11 6 5
    rw [smallBits, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hs
  let x := Nat.findGreatest (fun i => polygonalNumber 6 i + 1000 ≤ n) n
  have hx : polygonalNumber 6 x + 1000 ≤ n :=
    Nat.findGreatest_spec (P := fun i => polygonalNumber 6 i + 1000 ≤ n) (m := 0)
      (Nat.zero_le n) (by change 0 + 1000 ≤ n; omega)
  have nx : x ≤ 75000 := by
    by_contra! h
    have H : 75001 * x ≤ x * x := Nat.mul_le_mul_right x (by omega)
    nlinarith only [H, twice_polygon 4 x, hn, hx, h]
  have upp : n < polygonalNumber 6 (x + 1) + 1000 := by
    by_contra! h
    have le : x + 1 ≤ n := by nlinarith only [h, twice_polygon 4 (x + 1), Nat.zero_le (x * x)]
    exact Nat.findGreatest_is_greatest (show x < x + 1 by omega) le h
  have step : polygonalNumber 6 (x + 1) = polygonalNumber 6 x + 4 * x + 1 := by
    nlinarith only [twice_polygon 4 x, twice_polygon 4 (x + 1)]
  let rem := n - polygonalNumber 6 x
  have hl : 1000 ≤ rem := by dsimp only [rem]; omega
  have hu : rem < 301001 := by dsimp only [rem]; omega
  have bit : (reachableWith 301001 162 7 4).testBit rem = true := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hl
    rw [hv, Nat.add_comm 1000, Nat.testBit_add, tailBits, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨xs, hlen, he⟩ := reachableWith_sound 301001 162 7 4 rem bit
  exact ⟨x :: xs, by simp [hlen], by simp only [value, he]; dsimp only [rem]; omega⟩

/- ### The quadratic identity -/

/-- Twice the constant part of the identity `quad`. -/
def offset (t s : ℕ) : ℕ := 300 * t ^ 2 + 425 * t + 210 * s ^ 2 + 12 * s + 149

/-- `offset` evaluated at the two arithmetic progressions used for the tail. -/
def base (h r j : ℕ) : ℕ := offset (36 * h + r) (50 * h + j)

private lemma base_shift (h r j : ℕ) :
    base h r j = offset r j + 300 * (h * (3046 * h + 70 * j + 72 * r + 53)) := by
  unfold base offset
  ring

private lemma base_gap (h r j : ℕ) :
    base (h + 1) r j = base h r j + (1827600 * h + 21000 * j + 21600 * r + 929700) := by
  unfold base offset
  ring

/-- The polygonal number formula, extended to `ℚ`. -/
private def Pq (k : ℕ) (x : ℚ) : ℚ := ((k - 2) * x ^ 2 + (4 - k) * x) / 2

private lemma Pq_eq (k x : ℕ) (hk : 2 ≤ k) :
    ((polygonalNumber k x : ℕ) : ℚ) = Pq k (x : ℚ) := by
  have h := twice_polygon (k - 2) x
  have hk' : k - 2 + 2 = k := by omega
  rw [hk'] at h
  have h' : (2 : ℚ) * ((polygonalNumber k x : ℕ) : ℚ) + (((k - 2 : ℕ)) : ℚ) * (x : ℚ) =
      (((k - 2 : ℕ)) : ℚ) * (x : ℚ) ^ 2 + 2 * (x : ℚ) := by
    exact_mod_cast h
  have hkq : (((k - 2 : ℕ)) : ℚ) = (k : ℚ) - 2 := by
    push_cast [hk]
    ring
  rw [hkq] at h'
  simp only [Pq]
  linarith only [h']

/-- The algebraic heart of the construction: with `u = (5(a+b)-1)/2` and `v = (5(a-b)-1)/2`
the five indices below give twice `offset` plus `150 (a²+b²+c²)`. -/
private lemma quad (t s u v c a b : ℚ) (hu : 2 * u + 1 = 5 * (a + b))
    (hv : 2 * v + 1 + 5 * b = 5 * a) :
    2 * (Pq 6 (5 + 6 * t + u + 4 * c) + Pq 7 (1 + 7 * s + v) +
        Pq 8 (6 + 8 * t - 3 * c) + Pq 9 (5 * s - v) + Pq 10 (2 + 3 * t + 2 * c - u)) =
      2 * (300 * t ^ 2 + 425 * t + 210 * s ^ 2 + 12 * s + 149) + 150 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have hu' : u = (5 * (a + b) - 1) / 2 := by linarith only [hu]
  have hv' : v = (5 * (a - b) - 1) / 2 := by linarith only [hv]
  rw [hu', hv']
  simp only [Pq]
  ring

/- ### The residue table -/

/-- For every residue `i` modulo `25` there is a unique `j < 25` with
`10 j² + 12 j - 1 ≡ i (mod 25)`; this is that table. -/
private def jrow : List ℕ :=
  [3, 16, 14, 22, 15, 18, 6, 4, 12, 5, 8, 21, 19, 2, 20, 23, 11, 9, 17, 10, 13, 1, 24,
    7, 0]

/-- The `j` of the residue table at the residue `i`. -/
private def pickJ (i : ℕ) : ℕ := jrow.getD (i % 25) 0

/-- The `r` of the residue table at the residue `i`, chosen so that
`125 r ≡ i - (210 j² + 12 j + 224)` modulo `300`. -/
private def pickR (i : ℕ) : ℕ :=
  ((i + 300 - (210 * pickJ i ^ 2 + 12 * pickJ i + 224) % 300) % 300) / 25 * 5 % 12

private lemma pickJ_lt : ∀ i : Fin 300, pickJ (i : ℕ) < 25 := by decide +kernel

private lemma pickR_lt (i : ℕ) : pickR i < 12 := Nat.mod_lt _ (by decide)

/-- The residue table hits every residue modulo `300`. -/
private lemma covered :
    ∀ i : Fin 300, (offset (pickR (i : ℕ)) (pickJ (i : ℕ)) + 75) % 300 = (i : ℕ) := by
  decide +kernel

/- ### Legendre's three-square theorem -/

private lemma three_squares (m : ℕ) (hm : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7)) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = m :=
  OMAmo302465R1H1Legendre.legendre_three_squares m hm

/-- A number `≡ 1 (mod 4)` is a sum of three squares two of which have opposite parity. -/
private lemma squareParity (m : ℕ) (hm : m % 4 = 1) :
    ∃ a b c : ℕ, b ≤ a ∧ (a + b) % 2 = 1 ∧ a ^ 2 + b ^ 2 + c ^ 2 = m := by
  obtain ⟨x, y, z, hxyz⟩ := three_squares m (by
    rintro d e rfl
    cases d with
    | zero => simp only [pow_zero, one_mul] at hm; omega
    | succ d =>
      have h4 : 4 ^ (d + 1) * (8 * e + 7) = 4 * (4 ^ d * (8 * e + 7)) := by
        rw [pow_succ]
        ring
      rw [h4] at hm
      omega)
  have pair : ∀ u v w : ℕ, u < 4 → v < 4 → w < 4 → (u ^ 2 + v ^ 2 + w ^ 2) % 4 = 1 →
      (u + v) % 2 = 1 ∨ (u + w) % 2 = 1 ∨ (v + w) % 2 = 1 := by
    intro u v w hu hv hw h1
    interval_cases u <;> interval_cases v <;> interval_cases w <;> omega
  have h1 : ((x % 4) ^ 2 + (y % 4) ^ 2 + (z % 4) ^ 2) % 4 = 1 := by
    have h : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 1 := by rw [hxyz, hm]
    simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h
  have sorted : ∀ a b c : ℕ, (a + b) % 2 = 1 → a ^ 2 + b ^ 2 + c ^ 2 = m →
      ∃ a b c : ℕ, b ≤ a ∧ (a + b) % 2 = 1 ∧ a ^ 2 + b ^ 2 + c ^ 2 = m := by
    intro a b c hp he
    rcases le_total b a with h | h
    · exact ⟨a, b, c, h, hp, he⟩
    · exact ⟨b, a, c, by omega, by omega, by omega⟩
  rcases pair (x % 4) (y % 4) (z % 4) (by omega) (by omega) (by omega) h1 with e | e | e
  · exact sorted x y z (by omega) hxyz
  · exact sorted x z y (by omega) (by omega)
  · exact sorted y z x (by omega) (by omega)

/- ### The tail -/

set_option maxHeartbeats 2000000 in
private lemma large (n : ℕ) (hn : 10000000000 ≤ n) : represents 6 5 n := by
  have hi : n % 300 < 300 := Nat.mod_lt _ (by decide)
  let i : Fin 300 := ⟨n % 300, hi⟩
  let r := pickR (i : ℕ)
  let j := pickJ (i : ℕ)
  have hi' : (i : ℕ) = n % 300 := rfl
  have hr : r < 12 := pickR_lt _
  have hj : j < 25 := pickJ_lt i
  have hres : (offset r j + 75) % 300 = (i : ℕ) := covered i
  have b100 : base 100 r j ≤ n := by
    calc base 100 r j ≤ base 100 11 24 := by unfold base offset; gcongr <;> omega
      _ ≤ 10000000000 := by decide
      _ ≤ n := hn
  let h := Nat.findGreatest (fun k => base k r j ≤ n) (n + 1)
  have lo : base h r j ≤ n :=
    Nat.findGreatest_spec (P := fun k => base k r j ≤ n) (m := 100) (by omega) b100
  have hh : 100 ≤ h :=
    Nat.le_findGreatest (P := fun k => base k r j ≤ n) (m := 100) (by omega) b100
  have hbign : n < base (n + 1) r j := by
    dsimp only [base, offset]
    nlinarith only [Nat.zero_le n, Nat.zero_le r, Nat.zero_le j]
  have hP : ¬ (base (n + 1) r j ≤ n) := by omega
  have hstep : h = Nat.findGreatest (fun k => base k r j ≤ n) n := by
    have := Nat.findGreatest_succ (P := fun k => base k r j ≤ n) n
    rw [if_neg hP] at this
    exact this
  have hle : h ≤ n := by rw [hstep]; exact Nat.findGreatest_le n
  have upper : n < base (h + 1) r j := by
    by_contra! hb
    exact Nat.findGreatest_is_greatest (P := fun k => base k r j ≤ n) (n := n + 1)
      (k := h + 1) (Nat.lt_succ_self h) (by omega) hb
  have shift := base_shift h r j
  have gap := base_gap h r j
  obtain ⟨m, hm1, hm4⟩ : ∃ m : ℕ, n = base h r j + 75 * m ∧ m % 4 = 1 := by
    refine ⟨(n - base h r j) / 75, by omega, by omega⟩
  obtain ⟨a, b, c, hba, hpar, habc⟩ := squareParity m hm4
  have bound : ∀ v : ℕ, v ^ 2 ≤ m → v ≤ 16 * h := by
    have q1 : 75 * m < 1827600 * h + 1671300 := by omega
    have hprod : 100 * h ≤ h * h := Nat.mul_le_mul_right h hh
    have q2 : 1827600 * h + 1671300 < 75 * (16 * h + 1) ^ 2 := by nlinarith only [hh, hprod]
    intro v hv
    by_contra! big
    have h2 : (16 * h + 1) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left big 2
    nlinarith only [hv, h2, q1, q2]
  have ha := bound a (by omega)
  have hb := bound b (by omega)
  have hc := bound c (by omega)
  let t := 36 * h + r
  let s := 50 * h + j
  let u := (5 * (a + b)) / 2
  let v := (5 * (a - b)) / 2
  have U : 2 * u + 1 = 5 * (a + b) := by dsimp only [u]; omega
  have V : 2 * v + 1 + 5 * b = 5 * a := by dsimp only [v]; omega
  have l1 : 3 * c ≤ 6 + 8 * t := by dsimp only [t]; omega
  have l2 : v ≤ 5 * s := by dsimp only [s]; omega
  have l3 : u ≤ 2 + 3 * t + 2 * c := by dsimp only [t]; omega
  let x1 := 5 + 6 * t + u + 4 * c
  let x2 := 1 + 7 * s + v
  let x3 := 6 + 8 * t - 3 * c
  let x4 := 5 * s - v
  let x5 := 2 + 3 * t + 2 * c - u
  have e1 : (x1 : ℚ) = 5 + 6 * (t : ℚ) + (u : ℚ) + 4 * (c : ℚ) := by
    dsimp only [x1]; push_cast; ring
  have e2 : (x2 : ℚ) = 1 + 7 * (s : ℚ) + (v : ℚ) := by
    dsimp only [x2]; push_cast; ring
  have e3 : (x3 : ℚ) = 6 + 8 * (t : ℚ) - 3 * (c : ℚ) := by
    dsimp only [x3]; rw [Nat.cast_sub l1]; push_cast; ring
  have e4 : (x4 : ℚ) = 5 * (s : ℚ) - (v : ℚ) := by
    dsimp only [x4]; rw [Nat.cast_sub l2]; push_cast; ring
  have e5 : (x5 : ℚ) = 2 + 3 * (t : ℚ) + 2 * (c : ℚ) - (u : ℚ) := by
    dsimp only [x5]; rw [Nat.cast_sub l3]; push_cast; ring
  have eU : 2 * (u : ℚ) + 1 = 5 * ((a : ℚ) + (b : ℚ)) := by exact_mod_cast U
  have eV : 2 * (v : ℚ) + 1 + 5 * (b : ℚ) = 5 * (a : ℚ) := by exact_mod_cast V
  have eab : ((m : ℕ) : ℚ) = (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 := by
    rw [← habc]; push_cast; ring
  have eoff : ((offset t s : ℕ) : ℚ) =
      300 * (t : ℚ) ^ 2 + 425 * (t : ℚ) + 210 * (s : ℚ) ^ 2 + 12 * (s : ℚ) + 149 := by
    rw [offset]; push_cast; ring
  have ebase : n = offset t s + 75 * m := hm1
  have eq : ((value 6 [x1, x2, x3, x4, x5] : ℕ) : ℚ) = (n : ℚ) := by
    have hval : ((value 6 [x1, x2, x3, x4, x5] : ℕ) : ℚ) =
        Pq 6 (x1 : ℚ) + Pq 7 (x2 : ℚ) + Pq 8 (x3 : ℚ) + Pq 9 (x4 : ℚ) + Pq 10 (x5 : ℚ) := by
      simp only [value, Nat.cast_add, Nat.cast_zero]
      rw [Pq_eq 6 x1 (by decide), Pq_eq 7 x2 (by decide), Pq_eq 8 x3 (by decide),
        Pq_eq 9 x4 (by decide), Pq_eq 10 x5 (by decide)]
      ring
    rw [e1, e2, e3, e4, e5] at hval
    have hq := quad (t : ℚ) (s : ℚ) (u : ℚ) (v : ℚ) (c : ℚ) (a : ℚ) (b : ℚ) eU eV
    have en : (n : ℚ) = (offset t s : ℚ) + 75 * ((m : ℕ) : ℚ) := by
      rw [ebase]; push_cast; ring
    linarith only [hval, hq, en, eoff, eab]
  refine ⟨[x1, x2, x3, x4, x5], rfl, ?_⟩
  exact Nat.cast_inj.mp eq

theorem a160324_H3_indep : OMAW_A160324_R1H1R1.H3 := by
  intro n
  apply SunPolygonal.to_catalog
  by_cases hn : n < 10000000000
  · exact initial n hn
  · exact large n (by omega)

end SunFive

/- Independent `m = 5` body: proved in this repository (see the header). -/
theorem a160324_R1H1R1_H3 : OMAW_A160324_R1H1R1.H3 :=
  SunFive.a160324_H3_indep

open OeisA160324 (polygonalNumber)

namespace A160324W6

/- ### Doubling a polygonal number -/

/-- `2 · p_k(x) + (k-4)x = (k-2)x²`: the quadratic form of a `k`-gonal number, with the
subtraction avoided on the left. -/
lemma two_mul_poly (k x : ℕ) (hk : 4 ≤ k) :
    2 * polygonalNumber k x + (k - 4) * x = (k - 2) * x ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, x * (x - 1) = 2 * t := by
    rcases Nat.even_or_odd x with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨u * (x - 1), by rw [hu]; ring⟩
    · have hx1 : x - 1 = 2 * u := by omega
      exact ⟨x * u, by rw [hx1]; ring⟩
  have hdiv : x * (x - 1) / 2 = t := by omega
  have hident : x ^ 2 = x + x * (x - 1) := by
    rcases x with _ | m
    · norm_num
    · have h : m + 1 - 1 = m := by omega
      rw [h]
      ring
  have hsq : x ^ 2 = x + 2 * t := by omega
  have hk' : k - 4 + 4 = k := Nat.sub_add_cancel hk
  simp only [polygonalNumber, hdiv]
  rw [hsq]
  have hA : k - 2 = (k - 4) + 2 := by omega
  rw [hA]
  ring

/- ### Three triangular numbers (Gauss) from Legendre's three-square theorem -/

/-- `4^a (8b+7)` is never `3` modulo `8`. -/
lemma pow4_mul_seven_mod_eight (a b : ℕ) : 4 ^ a * (8 * b + 7) % 8 ≠ 3 := by
  rcases a with _ | _ | a
  · rw [show (4 ^ 0 : ℕ) = 1 by norm_num, one_mul]
    have h : (8 * b + 7) % 8 = 7 := by omega
    rw [h]
    norm_num
  · rw [show (4 ^ 1 : ℕ) = 4 by norm_num]
    have h : 4 * (8 * b + 7) = 4 + (4 * b + 3) * 8 := by ring
    rw [h, Nat.add_mul_mod_self_right]
    norm_num
  · rw [show 4 ^ (a + 2) = 16 * 4 ^ a by rw [pow_add]; ring]
    have h : 16 * 4 ^ a * (8 * b + 7) = 8 * (2 * 4 ^ a * (8 * b + 7)) := by ring
    rw [h, Nat.mul_mod_right]
    norm_num

/-- If three squares sum to `3` modulo `8`, all three roots are odd (finite check). -/
lemma odd_of_three_squares_mod_eight (u v w : ℕ)
    (h : (u ^ 2 + v ^ 2 + w ^ 2) % 8 = 3) : u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1 := by
  have key : ∀ a b c : Fin 8,
      (((a : ℕ) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2) % 8 = 3) →
      (a : ℕ) % 2 = 1 ∧ (b : ℕ) % 2 = 1 ∧ (c : ℕ) % 2 = 1 := by decide +kernel
  have e1 : (u % 8) ^ 2 % 8 = u ^ 2 % 8 := (Nat.pow_mod u 2 8).symm
  have e2 : (v % 8) ^ 2 % 8 = v ^ 2 % 8 := (Nat.pow_mod v 2 8).symm
  have e3 : (w % 8) ^ 2 % 8 = w ^ 2 % 8 := (Nat.pow_mod w 2 8).symm
  have hu : ((u % 8) ^ 2 + (v % 8) ^ 2 + (w % 8) ^ 2) % 8 = 3 := by omega
  have k := key ⟨u % 8, by omega⟩ ⟨v % 8, by omega⟩ ⟨w % 8, by omega⟩ hu
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using k

/-- **Gauss**: every `2k` is a sum `x(x+1) + y(y+1) + z(z+1)`. -/
theorem three_triangular (k : ℕ) :
    ∃ x y z : ℕ, x * (x + 1) + y * (y + 1) + z * (z + 1) = 2 * k := by
  obtain ⟨u, v, w, h⟩ :=
    OMAmo302465R1H1Legendre.legendre_three_squares (8 * k + 3)
      (fun a b hab => pow4_mul_seven_mod_eight a b (by omega))
  have h3 : (u ^ 2 + v ^ 2 + w ^ 2) % 8 = 3 := by omega
  obtain ⟨hu, hv, hw⟩ := odd_of_three_squares_mod_eight u v w h3
  refine ⟨u / 2, v / 2, w / 2, ?_⟩
  have eu : u = 2 * (u / 2) + 1 := by omega
  have ev : v = 2 * (v / 2) + 1 := by omega
  have ew : w = 2 * (w / 2) + 1 := by omega
  nlinarith only [h, eu, ev, ew]

/- ### The residue cover modulo `15` -/

/-- Each residue modulo `15` is `3r + 5s + 3` for some `r < 5`, `s < 3`. -/
lemma cover_fifteen : ∀ i : Fin 15, ∃ r : Fin 5, ∃ s : Fin 3,
    (3 * (r : ℕ) + 5 * (s : ℕ) + 3) % 15 = (i : ℕ) := by decide +kernel

lemma cover (n : ℕ) :
    ∃ r s : ℕ, r < 5 ∧ s < 3 ∧ (3 * r + 5 * s + 3) % 15 = n % 15 := by
  obtain ⟨r, s, h⟩ := cover_fifteen ⟨n % 15, by omega⟩
  exact ⟨r, s, by omega, by omega, h⟩

/- ### The centres -/

/-- The part of `n` consumed by the three centre families `t = 5h + r`, `v = 3h + s`, `h`. -/
def base (h r s : ℕ) : ℕ :=
  15 * (5 * h + r) ^ 2 + 3 * (5 * h + r) + 45 * (3 * h + s) ^ 2 + 5 * (3 * h + s) +
    420 * h ^ 2 + 15 * h + 3

lemma base_mod (h r s : ℕ) : base h r s % 15 = (3 * r + 5 * s + 3) % 15 := by
  unfold base
  omega

lemma base_succ (h r s : ℕ) :
    base (h + 1) r s = base h r s + (2400 * h + 150 * r + 270 * s + 1245) := by
  unfold base
  ring

lemma base_ten_four_two : base 10 4 2 = 132295 := by decide

lemma base_ge (h r s : ℕ) : h < base h r s := by
  unfold base
  nlinarith only [Nat.zero_le h, Nat.zero_le r, Nat.zero_le s]

lemma base_mono_right {r s : ℕ} (hr : r ≤ 4) (hs : s ≤ 2) : base 10 r s ≤ base 10 4 2 := by
  unfold base
  gcongr

/- ### The bitset certificate for the small range -/

/-- `spread s c bits` sets bit `i + p_s(x)` for every set bit `i` of `bits` and every
`x < c`: one convolution step of the reachability bitset. -/
def spread (s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | x + 1, bits => bits <<< polygonalNumber s x ||| spread s x bits

/-- Bitset of the numbers expressible as a sum of `d` polygonal numbers of orders
`s, s+1, …, s+d-1`, each index `< choices`. -/
def reach (cap choices : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, s => spread s choices (reach cap choices d (s + 1)) % 2 ^ cap

lemma spread_sound (s choices bits n : ℕ) (h : (spread s choices bits).testBit n = true) :
    ∃ x, x < choices ∧ polygonalNumber s x ≤ n ∧
      bits.testBit (n - polygonalNumber s x) = true := by
  induction choices with
  | zero => simp [spread] at h
  | succ x ih =>
    simp only [spread, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨x, by omega, by omega, by simpa using h.2⟩
    · obtain ⟨x', hx', hle', hb'⟩ := ih h
      exact ⟨x', by omega, hle', hb'⟩

lemma reach_sound (cap choices d s n : ℕ)
    (h : (reach cap choices d s).testBit n = true) :
    ∃ f : Fin d → ℕ, n = ∑ i : Fin d, polygonalNumber (s + (i : ℕ)) (f i) := by
  induction d generalizing s n with
  | zero =>
    simp only [reach, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨Fin.elim0, by simp [h]⟩
  | succ d ih =>
    simp only [reach, Nat.testBit_mod_two_pow, Bool.and_eq_true] at h
    obtain ⟨x, hx, hle, hb⟩ := spread_sound s choices _ n h.2
    obtain ⟨f, hf⟩ := ih (s + 1) _ hb
    refine ⟨Fin.cons x f, ?_⟩
    have hsum : (∑ i : Fin (d + 1), polygonalNumber (s + (i : ℕ))
          ((Fin.cons x f : Fin (d + 1) → ℕ) i)) =
        polygonalNumber s x + ∑ i : Fin d, polygonalNumber (s + 1 + (i : ℕ)) (f i) := by
      rw [Fin.sum_univ_succ]
      have h0 : polygonalNumber (s + (↑(0 : Fin (d + 1)) : ℕ))
          ((Fin.cons x f : Fin (d + 1) → ℕ) 0) = polygonalNumber s x := by simp
      rw [h0]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.cons_succ, Fin.val_succ]
      have h1 : s + ((i : ℕ) + 1) = s + 1 + (i : ℕ) := by omega
      rw [h1]
    rw [hsum, ← hf, Nat.add_sub_cancel' hle]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Kernel-checked bitset: every `n < 150000` is a sum of six polygonal numbers of orders
`7, 8, 9, 10, 11, 12` with all indices `< 128`. -/
lemma certificate : reach 150000 128 6 7 = 2 ^ 150000 - 1 := by decide +kernel

/-- A full bitset certificate covers every `n < cap`. -/
lemma cover_sound (cap choices d s : ℕ) (H : reach cap choices d s = 2 ^ cap - 1) {n : ℕ}
    (hn : n < cap) : ∃ f : Fin d → ℕ, n = ∑ i : Fin d, polygonalNumber (s + (i : ℕ)) (f i) := by
  refine reach_sound cap choices d s n ?_
  rw [H, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hn

lemma small (n : ℕ) (hn : n < 150000) :
    ∃ f : Fin 6 → ℕ, n = ∑ i : Fin 6, polygonalNumber (7 + (i : ℕ)) (f i) :=
  cover_sound 150000 128 6 7 certificate hn

/- ### The large range -/

lemma large (n : ℕ) (hn : 150000 ≤ n) :
    ∃ f : Fin 6 → ℕ, n = ∑ i : Fin 6, polygonalNumber (7 + (i : ℕ)) (f i) := by
  obtain ⟨r, s, hr, hs, hcov⟩ := cover n
  -- the centre `h` is the largest one whose base fits into `n`
  have hstart : base 10 r s ≤ n := by
    have h1 : base 10 r s ≤ base 10 4 2 := base_mono_right (by omega) (by omega)
    have h2 : base 10 4 2 = 132295 := base_ten_four_two
    omega
  obtain ⟨h, hdef, hbase, hmax⟩ : ∃ h : ℕ, h = Nat.findGreatest (fun t => base t r s ≤ n) n ∧
      base h r s ≤ n ∧ ∀ t, h < t → ¬ (base t r s ≤ n) := by
    refine ⟨Nat.findGreatest (fun t => base t r s ≤ n) n, rfl, ?_, ?_⟩
    · have hpos : 0 < Nat.findGreatest (fun t => base t r s ≤ n) n :=
        Nat.findGreatest_pos.2 ⟨10, by omega, by omega, hstart⟩
      exact Nat.findGreatest_of_ne_zero (P := fun t => base t r s ≤ n) (h := rfl) (by omega)
    · intro t ht hle
      have h1 : t ≤ base t r s := le_of_lt (base_ge t r s)
      exact Nat.findGreatest_is_greatest (k := t) ht (by omega) hle
  have hh : 10 ≤ h := by
    by_contra! hlt
    exact hmax 10 hlt hstart
  have hnext : n < base (h + 1) r s := by
    by_contra! hcon
    exact hmax (h + 1) (by omega) hcon
  -- the leftover is a multiple of `15`
  have hdiff : (n - base h r s) % 15 = 0 := by
    have h1 := base_mod h r s
    omega
  set k := (n - base h r s) / 15 with kdef
  have hk : n = base h r s + 15 * k := by
    rw [kdef]
    omega
  -- three triangular numbers for `2k`
  obtain ⟨x, y, z, hxyz⟩ := three_triangular k
  -- they are no larger than `8h`, so the three subtractions are honest
  have hkub : 15 * k < 2400 * h + 150 * r + 270 * s + 1245 := by
    have h1 := base_succ h r s
    rw [kdef]
    omega
  have hbound : ∀ u : ℕ, u * (u + 1) ≤ 2 * k → u ≤ 8 * h := by
    intro u hu
    by_contra! big
    have HH : 10 * h ≤ h * h := Nat.mul_le_mul_right h hh
    have Hsquare : (8 * h + 1) * (8 * h + 1) ≤ u * u := Nat.mul_le_mul big big
    nlinarith only [Hsquare, HH, hu, hkub, hr, hs, hh]
  have hx : x ≤ 2 * (5 * h + r) := by
    have := hbound x (by omega)
    omega
  have hy : y ≤ 3 * (3 * h + s) := by
    have := hbound y (by omega)
    omega
  have hz : z ≤ 8 * h := hbound z (by omega)
  -- the six indices
  set t := 5 * h + r with tdef
  set v := 3 * h + s with vdef
  set a := 2 * t - x with adef
  set b := 3 * v - y with bdef
  set c := 8 * h - z with cdef
  have ha : x + a = 2 * t := by rw [adef]; omega
  have hb : y + b = 3 * v := by rw [bdef]; omega
  have hc : z + c = 8 * h := by rw [cdef]; omega
  -- the three pair identities
  have p1 : 2 * (polygonalNumber 7 a + polygonalNumber 12 (t + 1 + x)) =
      30 * t ^ 2 + 6 * t + 2 + 15 * (x * (x + 1)) := by
    have d1 := two_mul_poly 7 a (by norm_num)
    have d2 := two_mul_poly 12 (t + 1 + x) (by norm_num)
    nlinarith only [d1, d2, ha]
  have p2 : 2 * (polygonalNumber 8 b + polygonalNumber 11 (2 * v + 1 + y)) =
      90 * v ^ 2 + 10 * v + 2 + 15 * (y * (y + 1)) := by
    have d1 := two_mul_poly 8 b (by norm_num)
    have d2 := two_mul_poly 11 (2 * v + 1 + y) (by norm_num)
    nlinarith only [d1, d2, hb]
  have p3 : 2 * (polygonalNumber 9 c + polygonalNumber 10 (7 * h + 1 + z)) =
      840 * h ^ 2 + 30 * h + 2 + 15 * (z * (z + 1)) := by
    have d1 := two_mul_poly 9 c (by norm_num)
    have d2 := two_mul_poly 10 (7 * h + 1 + z) (by norm_num)
    nlinarith only [d1, d2, hc]
  have hbase_eq : base h r s =
      15 * t ^ 2 + 3 * t + 45 * v ^ 2 + 5 * v + 420 * h ^ 2 + 15 * h + 3 := by
    rw [tdef, vdef]
    rfl
  -- the witness
  refine ⟨![a, b, c, 7 * h + 1 + z, 2 * v + 1 + y, t + 1 + x], ?_⟩
  have hsix : (∑ i : Fin 6, polygonalNumber (7 + (i : ℕ))
        (![a, b, c, 7 * h + 1 + z, 2 * v + 1 + y, t + 1 + x] i)) =
      polygonalNumber 7 a + polygonalNumber 8 b + polygonalNumber 9 c +
        polygonalNumber 10 (7 * h + 1 + z) + polygonalNumber 11 (2 * v + 1 + y) +
        polygonalNumber 12 (t + 1 + x) := by
    have h0 : (![a, b, c, 7 * h + 1 + z, 2 * v + 1 + y, t + 1 + x] : Fin 6 → ℕ) 0 = a := rfl
    have h1 : (![a, b, c, 7 * h + 1 + z, 2 * v + 1 + y, t + 1 + x] : Fin 6 → ℕ) 1 = b := rfl
    have h2 : (![a, b, c, 7 * h + 1 + z, 2 * v + 1 + y, t + 1 + x] : Fin 6 → ℕ) 2 = c := rfl
    have h3 : (![a, b, c, 7 * h + 1 + z, 2 * v + 1 + y, t + 1 + x] : Fin 6 → ℕ) 3 =
      7 * h + 1 + z := rfl
    have h4 : (![a, b, c, 7 * h + 1 + z, 2 * v + 1 + y, t + 1 + x] : Fin 6 → ℕ) 4 =
      2 * v + 1 + y := rfl
    have h5 : (![a, b, c, 7 * h + 1 + z, 2 * v + 1 + y, t + 1 + x] : Fin 6 → ℕ) 5 =
      t + 1 + x := rfl
    rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    norm_num
  rw [hsix]
  nlinarith only [p1, p2, p3, hk, hbase_eq, hxyz]

end A160324W6

/-- **Every natural number is a sum of six polygonal numbers of orders `7` to `12`.** -/
theorem a160324_H4_indep : OMAW_A160324_R1H1R1.H4 := by
  intro n
  have key : ∃ f : Fin 6 → ℕ, n = ∑ i : Fin 6, polygonalNumber (7 + (i : ℕ)) (f i) := by
    rcases Nat.lt_or_ge n 150000 with hn | hn
    · exact A160324W6.small n hn
    · exact A160324W6.large n hn
  obtain ⟨f, hf⟩ := key
  refine ⟨f, ?_⟩
  rw [hf]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega


/- Adapted `m = 6` body: see the header for credit. -/
theorem a160324_R1H1R1_H4 : OMAW_A160324_R1H1R1.H4 :=
  a160324_H4_indep

/-- Assembly: the three dimensions are exactly the hypothesis `H3` of the reduction. -/

theorem OMA.solution : OMA.R_OeisA160324_conjecture2_R1_H1_R3.H2 := by
  intro m hm hm' n
  interval_cases m
  · exact a160324_R1H1R1_H2 n
  · exact a160324_R1H1R1_H3 n
  · exact a160324_R1H1R1_H4 n
