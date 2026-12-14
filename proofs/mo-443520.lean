import OMAStatements.S_mo_443520
import Mathlib

namespace OMA.P443520

noncomputable def G (σ τ : ℝ) (x y : ℂ) : ℂ := (1 - ((σ : ℂ) * x + (τ : ℂ) * y))⁻¹

noncomputable def Φ (x y : ℂ) : ℝ :=
  4 + (2 * (G 1 1 x y).re - 1) + (2 * (G (-1) (-1) x y).re - 1)
    + (2 * (G 1 (-1) x y).re - 1) + (2 * (G (-1) 1 x y).re - 1)
    - 2 * (2 * (G 1 0 x y).re - 1) - 2 * (2 * (G (-1) 0 x y).re - 1)
    - 2 * (2 * (G 0 1 x y).re - 1) - 2 * (2 * (G 0 (-1) x y).re - 1)

lemma ne_of_small (ζ : ℂ) (h : ‖ζ‖ ^ 2 ≤ 2 / 10000) :
    1 - ζ ≠ 0 ∧ 1 - -ζ ≠ 0 ∧ 1 - ζ ^ 2 ≠ 0 := by
  have hn : ‖ζ‖ < 1 := by nlinarith [norm_nonneg ζ]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have : ζ = 1 := by linear_combination -h0
    rw [this] at hn; simp at hn
  · intro h0
    have : ζ = -1 := by linear_combination h0
    rw [this] at hn; simp at hn
  · intro h0
    have h2 : ‖ζ ^ 2‖ = 1 := by
      have : ζ ^ 2 = 1 := by linear_combination -h0
      rw [this]; simp
    rw [norm_pow] at h2
    nlinarith [norm_nonneg ζ]

lemma pair (ζ : ℂ) (h : ‖ζ‖ ^ 2 ≤ 2 / 10000) :
    (1 - ζ)⁻¹ + (1 - -ζ)⁻¹ = 2 + 2 * ζ ^ 2 + 2 * ζ ^ 4 + 2 * (ζ ^ 6 * (1 - ζ ^ 2)⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := ne_of_small ζ h
  field_simp
  ring

lemma tb (ζ : ℂ) (h : ‖ζ‖ ^ 2 ≤ 2 / 10000) : ‖ζ ^ 6 * (1 - ζ ^ 2)⁻¹‖ ≤ 1 / 10 ^ 11 := by
  have hA : 9998 / 10000 ≤ ‖1 - ζ ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (ζ ^ 2)
    rw [norm_one, norm_pow] at this
    linarith
  have hB : ‖ζ‖ ^ 6 ≤ 8 / 10 ^ 12 := by
    have h0 : 0 ≤ ‖ζ‖ ^ 2 := by positivity
    calc ‖ζ‖ ^ 6 = (‖ζ‖ ^ 2) ^ 3 := by ring
      _ ≤ (2 / 10000) ^ 3 := by gcongr
      _ = 8 / 10 ^ 12 := by norm_num
  rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  nlinarith

lemma sq_add_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have := norm_add_le x y
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

lemma sq_sub_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have := norm_sub_le x y
  nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

lemma Φ_bound (x y : ℂ) (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1 / 10000) : |Φ x y| ≤ 121 / 10 ^ 9 := by
  have hs := sq_add_le x y
  have ht := sq_sub_le x y
  have hx : ‖x‖ ^ 2 ≤ 2 / 10000 := by nlinarith [sq_nonneg ‖y‖]
  have hy : ‖y‖ ^ 2 ≤ 2 / 10000 := by nlinarith [sq_nonneg ‖x‖]
  have hs' : ‖x + y‖ ^ 2 ≤ 2 / 10000 := by linarith
  have ht' : ‖x - y‖ ^ 2 ≤ 2 / 10000 := by linarith
  set A : ℂ := (x + y) ^ 6 * (1 - (x + y) ^ 2)⁻¹ with hA
  set B : ℂ := (x - y) ^ 6 * (1 - (x - y) ^ 2)⁻¹ with hB
  set C : ℂ := x ^ 6 * (1 - x ^ 2)⁻¹ with hC
  set D : ℂ := y ^ 6 * (1 - y ^ 2)⁻¹ with hD
  set E : ℂ := 2 * A + 2 * B - 2 * (2 * C) - 2 * (2 * D) with hE
  have hEb : ‖E‖ ≤ 12 / 10 ^ 11 := by
    have a1 := tb _ hs'
    have a2 := tb _ ht'
    have a3 := tb _ hx
    have a4 := tb _ hy
    have e1 := norm_sub_le (2 * A + 2 * B - 2 * (2 * C)) (2 * (2 * D))
    have e2 := norm_sub_le (2 * A + 2 * B) (2 * (2 * C))
    have e3 := norm_add_le (2 * A) (2 * B)
    rw [← hA] at a1
    rw [← hB] at a2
    rw [← hC] at a3
    rw [← hD] at a4
    simp only [norm_mul, Complex.norm_ofNat] at e1 e2 e3
    rw [hE]
    linarith
  have key : Φ x y = 2 * (24 * (x ^ 2 * y ^ 2) + E).re := by
    have g1 : G 1 1 x y + G (-1) (-1) x y = (1 - (x + y))⁻¹ + (1 - -(x + y))⁻¹ := by
      simp only [G]; push_cast; ring_nf
    have g2 : G 1 (-1) x y + G (-1) 1 x y = (1 - (x - y))⁻¹ + (1 - -(x - y))⁻¹ := by
      simp only [G]; push_cast; ring_nf
    have g3 : G 1 0 x y + G (-1) 0 x y = (1 - x)⁻¹ + (1 - -x)⁻¹ := by
      simp only [G]; push_cast; ring_nf
    have g4 : G 0 1 x y + G 0 (-1) x y = (1 - y)⁻¹ + (1 - -y)⁻¹ := by
      simp only [G]; push_cast; ring_nf
    rw [pair _ hs'] at g1
    rw [pair _ ht'] at g2
    rw [pair _ hx] at g3
    rw [pair _ hy] at g4
    have hc : G 1 1 x y + G (-1) (-1) x y + G 1 (-1) x y + G (-1) 1 x y
        - 2 * G 1 0 x y - 2 * G (-1) 0 x y - 2 * G 0 1 x y - 2 * G 0 (-1) x y
        = 24 * (x ^ 2 * y ^ 2) + E - 4 := by
      rw [hE]
      linear_combination g1 + g2 - 2 * g3 - 2 * g4
    have hΦ : Φ x y = 2 * (G 1 1 x y + G (-1) (-1) x y + G 1 (-1) x y + G (-1) 1 x y
        - 2 * G 1 0 x y - 2 * G (-1) 0 x y - 2 * G 0 1 x y - 2 * G 0 (-1) x y).re + 8 := by
      simp only [Φ, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [hΦ, hc]
    simp only [Complex.sub_re, Complex.re_ofNat]
    ring
  rw [key]
  have hre := Complex.abs_re_le_norm (24 * (x ^ 2 * y ^ 2) + E)
  have hn : ‖24 * (x ^ 2 * y ^ 2) + E‖ ≤ 24 * (‖x‖ ^ 2 * ‖y‖ ^ 2) + ‖E‖ := by
    refine (norm_add_le _ _).trans ?_
    simp [norm_mul, norm_pow]
  have hxy : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ 1 / 10 ^ 8 / 4 := by
    nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  rw [abs_mul, abs_two]
  nlinarith [abs_nonneg (24 * (x ^ 2 * y ^ 2) + E).re]

lemma Φ_real (p q : ℝ) (h : |p| < 1 / 10 ∧ |q| < 1 / 10) : Φ (p : ℂ) (q : ℂ) =
    4 + (2 * (1 - (p + q))⁻¹ - 1) + (2 * (1 - (-p - q))⁻¹ - 1)
    + (2 * (1 - (p - q))⁻¹ - 1) + (2 * (1 - (-p + q))⁻¹ - 1)
    - 2 * (2 * (1 - p)⁻¹ - 1) - 2 * (2 * (1 - -p)⁻¹ - 1)
    - 2 * (2 * (1 - q)⁻¹ - 1) - 2 * (2 * (1 - -q)⁻¹ - 1) := by
  have hG : ∀ σ τ : ℝ, (G σ τ p q).re = (1 - (σ * p + τ * q))⁻¹ := by
    intro σ τ
    simp only [G]
    rw [show (1 - ((σ : ℂ) * (p : ℂ) + (τ : ℂ) * (q : ℂ))) = ((1 - (σ * p + τ * q) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_inv, Complex.ofReal_re]
  simp only [Φ, hG]
  ring_nf

end OMA.P443520

open OMA.P443520 in
theorem OMA.solution : type_of% @OMA.S_mo_443520.main := by
  intro d hd H _ _ _ _ hK
  have i0lt : 0 < d := by omega
  have i1lt : 1 < d := by omega
  set i0 : Fin d := ⟨0, i0lt⟩ with hi0
  set i1 : Fin d := ⟨1, i1lt⟩ with hi1
  have hne : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [hi0, hi1] at this
  let r : ℝ := 1 / 100
  let v : ℝ → ℝ → OMA.S_mo_443520.Space d := fun σ τ =>
    EuclideanSpace.single i0 ((σ * r : ℝ) : ℂ) + EuclideanSpace.single i1 ((τ * r : ℝ) : ℂ)
  have hv : ∀ σ τ : ℝ, |σ| ≤ 1 → |τ| ≤ 1 → ‖v σ τ‖ < 1 := by
    intro σ τ hσ hτ
    refine (norm_add_le _ _).trans_lt ?_
    rw [PiLp.norm_single, PiLp.norm_single, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    have : |r| = 1 / 100 := by simp [r]
    rw [this]; nlinarith [abs_nonneg σ, abs_nonneg τ]
  have v0 : ∀ σ τ : ℝ, (v σ τ) i0 = ((σ * r : ℝ) : ℂ) := by
    intro σ τ; simp [v, hne.symm]
  have v1 : ∀ σ τ : ℝ, (v σ τ) i1 = ((τ * r : ℝ) : ℂ) := by
    intro σ τ; simp [v, hne]
  have vin : ∀ σ τ : ℝ, ∀ z : OMA.S_mo_443520.Space d,
      inner ℂ (v σ τ) z = (σ : ℂ) * ((r : ℂ) * z i0) + (τ : ℂ) * ((r : ℂ) * z i1) := by
    intro σ τ z
    simp only [v, inner_add_left, EuclideanSpace.inner_single_left, Complex.conj_ofReal]
    push_cast; ring
  let O : OMA.S_mo_443520.Ball d := ⟨0, by simp⟩
  let P : ∀ σ τ : ℝ, |σ| ≤ 1 → |τ| ≤ 1 → OMA.S_mo_443520.Ball d :=
    fun σ τ h1 h2 => ⟨v σ τ, hv σ τ h1 h2⟩
  let k : OMA.S_mo_443520.Ball d → H := fun w => RKHS.kerFun H w (1 : ℝ)
  have hk : ∀ w z, k w z = OMA.S_mo_443520.harmonicKernel z w := by
    intro w z; simp only [k]; rw [RKHS.kerFun_apply]; exact hK z w
  have hkin : ∀ (f : H) w, inner ℝ f (k w) = f w := by
    intro f w; simp only [k]; rw [RKHS.inner_kerFun, Real.inner_apply, mul_one]
  let X : OMA.S_mo_443520.Ball d → ℂ := fun z => (r : ℂ) * z.1 i0
  let Y : OMA.S_mo_443520.Ball d → ℂ := fun z => (r : ℂ) * z.1 i1
  have hkP : ∀ σ τ h1 h2 z, k (P σ τ h1 h2) z = 2 * (G σ τ (X z) (Y z)).re - 1 := by
    intro σ τ h1 h2 z
    rw [hk]; simp only [OMA.S_mo_443520.harmonicKernel, P, G, X, Y]
    rw [vin]
  have hkO : ∀ z, k O z = 1 := by
    intro z; rw [hk]; simp [OMA.S_mo_443520.harmonicKernel, O]; norm_num
  have a1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have am : |(-1 : ℝ)| ≤ 1 := by norm_num
  have a0 : |(0 : ℝ)| ≤ 1 := by norm_num
  let u : H := (4 : ℝ) • k O + k (P 1 1 a1 a1) + k (P (-1) (-1) am am) + k (P 1 (-1) a1 am)
    + k (P (-1) 1 am a1) - (2 : ℝ) • k (P 1 0 a1 a0) - (2 : ℝ) • k (P (-1) 0 am a0)
    - (2 : ℝ) • k (P 0 1 a0 a1) - (2 : ℝ) • k (P 0 (-1) a0 am)
  have hu : ∀ z, u z = Φ (X z) (Y z) := by
    intro z
    simp only [u, RKHS.coe_add, RKHS.coe_sub, RKHS.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hkP, hkO, Φ]
    ring
  have hXY : ∀ z : OMA.S_mo_443520.Ball d, ‖X z‖ ^ 2 + ‖Y z‖ ^ 2 ≤ 1 / 10000 := by
    intro z
    have hz := z.2
    have h2 : ‖z.1‖ ^ 2 = ∑ i, ‖z.1 i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ z.1
    have h3 : ∑ i ∈ ({i0, i1} : Finset (Fin d)), ‖z.1 i‖ ^ 2 ≤ ∑ i, ‖z.1 i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    rw [Finset.sum_pair hne] at h3
    simp only [X, Y, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have : r ^ 2 = 1 / 10000 := by norm_num [r]
    rw [this]
    nlinarith [norm_nonneg z.1]
  have hub : ∀ z, |u z| ≤ 121 / 10 ^ 9 := fun z => by rw [hu]; exact Φ_bound _ _ (hXY z)
  have hval : ∀ σ τ h1 h2, u (P σ τ h1 h2) = Φ ((σ * r * r : ℝ) : ℂ) ((τ * r * r : ℝ) : ℂ) := by
    intro σ τ h1 h2
    rw [hu]
    simp only [X, Y, P, v0, v1]
    push_cast; ring_nf
  have huO : u O = 0 := by
    rw [hu]; simp only [X, Y, O]; simp [Φ, G]; norm_num
  have huu : inner ℝ u u = 4 * u O + u (P 1 1 a1 a1) + u (P (-1) (-1) am am) + u (P 1 (-1) a1 am)
    + u (P (-1) 1 am a1) - 2 * u (P 1 0 a1 a0) - 2 * u (P (-1) 0 am a0)
    - 2 * u (P 0 1 a0 a1) - 2 * u (P 0 (-1) a0 am) := by
    have e : inner ℝ u u = inner ℝ u ((4 : ℝ) • k O + k (P 1 1 a1 a1) + k (P (-1) (-1) am am)
      + k (P 1 (-1) a1 am) + k (P (-1) 1 am a1) - (2 : ℝ) • k (P 1 0 a1 a0)
      - (2 : ℝ) • k (P (-1) 0 am a0) - (2 : ℝ) • k (P 0 1 a0 a1)
      - (2 : ℝ) • k (P 0 (-1) a0 am)) := rfl
    rw [e]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hkin]
  have hnorm : (8 * 10 ^ 6) ^ 2 * inner ℝ u u > 1 := by
    rw [huu, huO]
    simp only [hval]
    rw [Φ_real _ _ (by norm_num [r, abs_lt]), Φ_real _ _ (by norm_num [r, abs_lt]),
      Φ_real _ _ (by norm_num [r, abs_lt]), Φ_real _ _ (by norm_num [r, abs_lt]),
      Φ_real _ _ (by norm_num [r, abs_lt]), Φ_real _ _ (by norm_num [r, abs_lt]),
      Φ_real _ _ (by norm_num [r, abs_lt]), Φ_real _ _ (by norm_num [r, abs_lt])]
    norm_num [r]
  have hkOO : inner ℝ (k O) (k O) = 1 := by rw [hkin, hkO]
  have hcomm : inner ℝ u (k O) = inner ℝ (k O) u := real_inner_comm _ _
  refine ⟨k O + (8 * 10 ^ 6 : ℝ) • u, k O - (8 * 10 ^ 6 : ℝ) • u, ?_, ?_, ?_⟩
  · intro z
    simp only [RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hkO]
    have := hub z
    rw [abs_le] at this
    nlinarith
  · intro z
    simp only [RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hkO]
    have := hub z
    rw [abs_le] at this
    nlinarith
  · simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hkOO, hcomm]
    nlinarith
