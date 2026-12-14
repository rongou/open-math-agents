import FormalConjectures.ErdosProblems.«657»
import Mathlib

/-!
Clean-room proof of `Erdos657.erdos_657.variants.dim_one_lower` via
Bourgain's (1999) regular Bohr-set proof of Roth's theorem and Freiman-Ruzsa modeling.
-/

noncomputable section

namespace BourgainRoth
open Finset Real
open scoped BigOperators Pointwise Classical

section CircleAndFourier

def cnorm (M : ℕ) (x : ZMod M) : ℝ := ((min x.val (M - x.val) : ℕ) : ℝ) / M

def slift (M : ℕ) (x : ZMod M) : ℤ :=
  if 2 * x.val ≤ M then (x.val : ℤ) else (x.val : ℤ) - (M : ℤ)

lemma slift_cast {M : ℕ} [NeZero M] (x : ZMod M) : ((slift M x : ℤ) : ZMod M) = x := by
  dsimp [slift]; split_ifs <;> simp

lemma slift_abs {M : ℕ} [NeZero M] (x : ZMod M) : |slift M x| = ((min x.val (M - x.val) : ℕ) : ℤ) := by
  have hx : x.val < M := ZMod.val_lt x
  dsimp [slift]; split_ifs with h
  · rw [abs_of_nonneg (by omega), min_eq_left (by omega)]
  · rw [abs_of_nonpos (by omega), min_eq_right (by omega)]; omega

lemma min_le_intAbs {M : ℕ} [NeZero M] (z : ℤ) :
    ((min ((z : ZMod M).val) (M - (z : ZMod M).val) : ℕ) : ℤ) ≤ |z| := by
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  have hv : ((z : ZMod M).val : ℤ) = z % M := ZMod.val_intCast z
  have hlt : z % M < M := Int.emod_lt_of_pos z hM
  have h0 : 0 ≤ z % M := Int.emod_nonneg z hM.ne'
  have hdiv : z = M * (z / M) + z % M := (Int.mul_ediv_add_emod z M).symm
  rcases lt_trichotomy (z / M) 0 with hneg | hzero | hpos
  · by_cases h1 : z / M = -1
    · rw [h1] at hdiv; have : |z| = M - z % M := by rw [abs_of_nonpos (by linarith)]; linarith
      rw [this]; omega
    · have : z / M ≤ -2 := by omega
      have : M ≤ |z| := by rw [abs_of_nonpos (by nlinarith)]; nlinarith
      omega
  · rw [hzero] at hdiv; have : |z| = z % M := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [this]; omega
  · have : 1 ≤ z / M := by omega
    have : M ≤ |z| := by rw [abs_of_nonneg (by nlinarith)]; nlinarith
    omega

lemma cnorm_nonneg {M : ℕ} (x : ZMod M) : 0 ≤ cnorm M x := by
  unfold cnorm; positivity

lemma cnorm_zero {M : ℕ} : cnorm M 0 = 0 := by simp [cnorm]

lemma cnorm_neg {M : ℕ} [NeZero M] (x : ZMod M) : cnorm M (-x) = cnorm M x := by
  unfold cnorm; rw [ZMod.neg_val]; split_ifs with h
  · simp [h]
  · have hx : x.val < M := ZMod.val_lt x
    rw [Nat.sub_sub_self hx.le, min_comm]

lemma cnorm_add_le {M : ℕ} [NeZero M] (x y : ZMod M) : cnorm M (x + y) ≤ cnorm M x + cnorm M y := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  unfold cnorm; rw [← add_div]; apply div_le_div_of_nonneg_right _ hM.le
  have h1 : ((slift M x + slift M y : ℤ) : ZMod M) = x + y := by push_cast; rw [slift_cast, slift_cast]
  have h2 := min_le_intAbs (M := M) (slift M x + slift M y); rw [h1] at h2
  have h3 : |slift M x + slift M y| ≤ |slift M x| + |slift M y| := abs_add_le _ _
  rw [slift_abs, slift_abs] at h3
  exact_mod_cast h2.trans h3

lemma cnorm_sub_le {M : ℕ} [NeZero M] (x y : ZMod M) : cnorm M (x - y) ≤ cnorm M x + cnorm M y := by
  rw [sub_eq_add_neg]; exact (cnorm_add_le x (-y)).trans_eq (by rw [cnorm_neg])

lemma cnorm_le_of_int {M : ℕ} [NeZero M] (z : ℤ) : cnorm M (z : ZMod M) ≤ |(z : ℝ)| / M := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  unfold cnorm; apply div_le_div_of_nonneg_right _ hM.le
  have := min_le_intAbs (M := M) z
  exact_mod_cast this

def echar (M : ℕ) (x : ZMod M) : ℂ :=
  Complex.exp (2 * π * Complex.I * (x.val : ℝ) / (M : ℝ))

lemma echar_zero {M : ℕ} : echar M 0 = 1 := by simp [echar]

lemma norm_echar {M : ℕ} (x : ZMod M) : ‖echar M x‖ = 1 := by
  unfold echar
  rw [show 2 * (π : ℂ) * Complex.I * (x.val : ℝ) / (M : ℝ) = ((2 * π * x.val / M : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma echar_eq_slift {M : ℕ} [NeZero M] (x : ZMod M) :
    echar M x = Complex.exp (((2 * π * (slift M x : ℝ) / M : ℝ) : ℂ) * Complex.I) := by
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold echar slift; split_ifs
  · congr 1; push_cast; ring
  · rw [show 2 * (π : ℂ) * Complex.I * (x.val : ℝ) / (M : ℝ) =
        (((2 * π * ((x.val : ℤ) - (M : ℤ) : ℤ) / M : ℝ) : ℂ) * Complex.I) + (1 : ℤ) * (2 * π * Complex.I) by
          push_cast; field_simp [hMC]; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma echar_add {M : ℕ} [NeZero M] (x y : ZMod M) : echar M (x + y) = echar M x * echar M y := by
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold echar; rw [← Complex.exp_add]
  set q : ℕ := (x.val + y.val) / M
  have hval : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) - (q : ℤ) * (M : ℤ) := by
    rw [ZMod.val_add]
    have h := Nat.div_add_mod (x.val + y.val) M
    have hZ : (M : ℤ) * (q : ℤ) + ((x.val + y.val) % M : ℕ) = (x.val : ℤ) + (y.val : ℤ) := by
      exact_mod_cast h
    linarith
  have hdiff : 2 * (π : ℂ) * Complex.I * ((x + y).val : ℝ) / (M : ℝ) =
      (2 * π * Complex.I * (x.val : ℝ) / (M : ℝ) + 2 * π * Complex.I * (y.val : ℝ) / (M : ℝ)) +
      (-(q : ℤ) : ℤ) * (2 * π * Complex.I) := by
    have hvalR : ((x + y).val : ℝ) = (x.val : ℝ) + (y.val : ℝ) - (q : ℝ) * (M : ℝ) := by exact_mod_cast hval
    rw [hvalR]; push_cast; field_simp [hMC]; ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma echar_neg {M : ℕ} [NeZero M] (x : ZMod M) : echar M (-x) = star (echar M x) := by
  have h1 : echar M x * echar M (-x) = 1 := by rw [← echar_add, add_neg_cancel, echar_zero]
  have h2 : echar M x * star (echar M x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_echar]; simp
  have hne : echar M x ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma echar_sub {M : ℕ} [NeZero M] (x y : ZMod M) : echar M (x - y) = echar M x * echar M (-y) := by
  rw [sub_eq_add_neg, echar_add]

lemma norm_echar_sub_one_le {M : ℕ} [NeZero M] (x : ZMod M) :
    ‖echar M x - 1‖ ≤ 2 * π * cnorm M x := by
  rw [echar_eq_slift]
  set θ : ℝ := 2 * π * (slift M x : ℝ) / M
  have hθ : |θ| = 2 * π * cnorm M x := by
    have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
    simp only [θ, cnorm, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hM]
    have hs : |(slift M x : ℝ)| = ((min x.val (M - x.val) : ℕ) : ℝ) := by exact_mod_cast slift_abs x
    rw [hs]; ring
  rw [← hθ]
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.exp_ofReal_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, zero_add, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    have hcs : (cos θ - 1) * (cos θ - 1) + sin θ * sin θ = 4 * sin (θ / 2) ^ 2 := by
      have h1 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
        have := cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
        nlinarith [sin_sq_add_cos_sq (θ / 2)]
      nlinarith [sin_sq_add_cos_sq θ, h1]
    rw [hcs]
    have hsin : |sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]; linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

lemma sum_echar_eq {M : ℕ} [NeZero M] (r : ZMod M) :
    ∑ x : ZMod M, echar M (r * x) = if r = 0 then (M : ℂ) else 0 := by
  split_ifs with hr
  · subst hr; simp [echar_zero, ZMod.card]
  · have hne : echar M r ≠ 1 := by
      intro h1; unfold echar at h1
      rw [show 2 * (π : ℂ) * Complex.I * (r.val : ℝ) / (M : ℝ) = ((r.val : ℝ) / (M : ℝ) : ℂ) * (2 * π * Complex.I) by ring,
        Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp [Real.pi_ne_zero] at this
      have heq : ((r.val : ℝ) / (M : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi hk
      have heqR : (r.val : ℝ) / (M : ℝ) = (k : ℝ) := by exact_mod_cast heq
      have h0 : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hr ((ZMod.val_eq_zero r).mp h)
      have hlt : r.val < M := ZMod.val_lt r
      have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
      have hlo : (0 : ℝ) < k := by rw [← heqR]; positivity
      have hhi : (k : ℝ) < 1 := by rw [← heqR, div_lt_one hM]; exact_mod_cast hlt
      have : 0 < k := by exact_mod_cast hlo
      have : k < 1 := by exact_mod_cast hhi
      omega
    have hshift : echar M r * ∑ x : ZMod M, echar M (r * x) = ∑ x : ZMod M, echar M (r * x) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ fun x ↦ ?_
      simp [mul_add, echar_add, mul_comm]
    exact mul_left_cancel₀ (sub_ne_zero.mpr hne) (by linear_combination hshift)

def fhat (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (r : ZMod M) : ℂ :=
  ∑ x : ZMod M, f x * echar M (-(r * x))

lemma parseval {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    ∑ r : ZMod M, ‖fhat M f r‖ ^ 2 = (M : ℝ) * ∑ x : ZMod M, ‖f x‖ ^ 2 := by
  have hC : ∑ r : ZMod M, fhat M f r * star (fhat M f r) = (M : ℂ) * ∑ x : ZMod M, f x * star (f x) := by
    calc ∑ r : ZMod M, fhat M f r * star (fhat M f r)
        = ∑ r : ZMod M, ∑ x : ZMod M, ∑ y : ZMod M,
            f x * echar M (-(r * x)) * (star (f y) * star (echar M (-(r * y)))) :=
          sum_congr rfl fun r _ ↦ by
            simp only [fhat]; rw [star_sum, Finset.sum_mul]
            refine sum_congr rfl fun x _ ↦ by
              rw [Finset.mul_sum]
              exact sum_congr rfl fun y _ ↦ by rw [star_mul, mul_comm (star (echar M (-(r * y))))]
      _ = ∑ x : ZMod M, ∑ y : ZMod M, f x * star (f y) * ∑ r : ZMod M, echar M ((y - x) * r) := by
          rw [Finset.sum_comm]; refine sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]; refine sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
          rw [← echar_neg, neg_neg,
            show f x * echar M (-(r * x)) * (star (f y) * echar M (r * y)) =
              f x * star (f y) * (echar M (r * y) * echar M (-(r * x))) by ring, ← echar_add]
          congr 2; ring
      _ = ∑ x : ZMod M, ∑ y : ZMod M, f x * star (f y) * (if y - x = 0 then (M : ℂ) else 0) := by
          refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [sum_echar_eq]
      _ = (M : ℂ) * ∑ x : ZMod M, f x * star (f x) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro y _ hy; simp [sub_eq_zero.not.mpr hy]
          · intro h; exact (h (mem_univ x)).elim
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
  exact hre

lemma trilinear_fourier {M : ℕ} [NeZero M] (f₁ f₂ f₃ : ZMod M → ℂ) :
    ∑ r : ZMod M, fhat M f₁ r * fhat M f₂ (-(2 * r)) * fhat M f₃ r =
      (M : ℂ) * ∑ a : ZMod M, ∑ b : ZMod M, f₁ a * f₂ b * f₃ (2 * b - a) := by
  calc ∑ r : ZMod M, fhat M f₁ r * fhat M f₂ (-(2 * r)) * fhat M f₃ r
      = ∑ r : ZMod M, ∑ a : ZMod M, ∑ b : ZMod M, ∑ c : ZMod M,
          f₁ a * echar M (-(r * a)) * (f₂ b * echar M (-(-(2 * r) * b))) * (f₃ c * echar M (-(r * c))) :=
        sum_congr rfl fun r _ ↦ by
          simp only [fhat]; rw [mul_assoc, Finset.sum_mul]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact sum_congr rfl fun c _ ↦ by ring
    _ = ∑ a : ZMod M, ∑ b : ZMod M, ∑ c : ZMod M, f₁ a * f₂ b * f₃ c * ∑ r : ZMod M, echar M ((2 * b - a - c) * r) := by
        rw [Finset.sum_comm]; refine sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]; refine sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
        rw [show f₁ a * echar M (-(r * a)) * (f₂ b * echar M (-(-(2 * r) * b))) * (f₃ c * echar M (-(r * c))) =
          f₁ a * f₂ b * f₃ c * (echar M (-(r * a)) * echar M (-(-(2 * r) * b)) * echar M (-(r * c))) by ring,
          ← echar_add, ← echar_add]
        congr 2; ring
    _ = ∑ a : ZMod M, ∑ b : ZMod M, ∑ c : ZMod M, f₁ a * f₂ b * f₃ c * (if 2 * b - a - c = 0 then (M : ℂ) else 0) := by
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by rw [sum_echar_eq]
    _ = (M : ℂ) * ∑ a : ZMod M, ∑ b : ZMod M, f₁ a * f₂ b * f₃ (2 * b - a) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single (2 * b - a)]
        · simp [mul_comm]
        · intro c _ hc; simp [sub_eq_zero.not.mpr hc.symm]
        · intro h; exact (h (mem_univ _)).elim

lemma fhat_conv {M : ℕ} [NeZero M] (f g : ZMod M → ℂ) (r : ZMod M) :
    fhat M (fun x ↦ ∑ y : ZMod M, f (x - y) * g y) r = fhat M f r * fhat M g r := by
  simp only [fhat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine sum_congr rfl fun y _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
  simp only [Equiv.subRight_apply]
  rw [show f (x - y) * g y * echar M (-(r * x)) = f (x - y) * echar M (-(r * (x - y))) * (g y * echar M (-(r * y))) by
    rw [show f (x - y) * echar M (-(r * (x - y))) * (g y * echar M (-(r * y))) =
      f (x - y) * g y * (echar M (-(r * (x - y))) * echar M (-(r * y))) by ring, ← echar_add]; congr 2; ring]

lemma cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ sqrt (∑ i ∈ s, a i ^ 2) * sqrt (∑ i ∈ s, b i ^ 2) := by
  set A := sqrt (∑ i ∈ s, a i ^ 2); set B := sqrt (∑ i ∈ s, b i ^ 2)
  have hA : 0 ≤ A := sqrt_nonneg _; have hB : 0 ≤ B := sqrt_nonneg _
  have hA2 : A ^ 2 = ∑ i ∈ s, a i ^ 2 := sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∑ i ∈ s, b i ^ 2 := sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  by_cases hA0 : A = 0
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi ↦ sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp (by rw [← hA2, hA0]; norm_num) i hi)
    rw [hA0, zero_mul, sum_eq_zero fun i hi ↦ by rw [ha0 i hi, zero_mul]]
  · by_cases hB0 : B = 0
    · have hb0 : ∀ i ∈ s, b i = 0 := fun i hi ↦ sq_eq_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (b j)).mp (by rw [← hB2, hB0]; norm_num) i hi)
      rw [hB0, mul_zero, sum_eq_zero fun i hi ↦ by rw [hb0 i hi, mul_zero]]
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have h0 : 0 ≤ ∑ i ∈ s, (B * a i - A * b i) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ i ∈ s, (B * a i - A * b i) ^ 2 =
          B ^ 2 * (∑ i ∈ s, a i ^ 2) + A ^ 2 * (∑ i ∈ s, b i ^ 2) - 2 * A * B * (∑ i ∈ s, a i * b i) := by
        simp only [sub_sq, sum_sub_distrib, sum_add_distrib]
        have h1 : ∑ i ∈ s, (B * a i) ^ 2 = B ^ 2 * ∑ i ∈ s, a i ^ 2 := by rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        have h2 : ∑ i ∈ s, (A * b i) ^ 2 = A ^ 2 * ∑ i ∈ s, b i ^ 2 := by rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        have h3 : ∑ i ∈ s, 2 * (B * a i) * (A * b i) = 2 * A * B * ∑ i ∈ s, a i * b i := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [h1, h2, h3]; ring
      rw [hexp, ← hA2, ← hB2] at h0
      have hAB : 0 < 2 * A * B := by positivity
      nlinarith only [h0, hAB]

end CircleAndFourier

section BohrSets

def bohr (M : ℕ) [NeZero M] (Γ : Finset (ZMod M)) (ρ : ℝ) : Finset (ZMod M) :=
  univ.filter fun x ↦ ∀ γ ∈ Γ, cnorm M (γ * x) ≤ ρ

lemma mem_bohr {M : ℕ} [NeZero M] {Γ : Finset (ZMod M)} {ρ : ℝ} {x : ZMod M} :
    x ∈ bohr M Γ ρ ↔ ∀ γ ∈ Γ, cnorm M (γ * x) ≤ ρ := by simp [bohr]

lemma zero_mem_bohr {M : ℕ} [NeZero M] {Γ : Finset (ZMod M)} {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ∈ bohr M Γ ρ :=
  mem_bohr.mpr fun _ _ ↦ by rw [mul_zero, cnorm_zero]; exact hρ

lemma bohr_card_pos {M : ℕ} [NeZero M] {Γ : Finset (ZMod M)} {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < (bohr M Γ ρ).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_bohr hρ⟩

lemma bohr_mono {M : ℕ} [NeZero M] {Γ : Finset (ZMod M)} {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    bohr M Γ ρ₁ ⊆ bohr M Γ ρ₂ := fun _ hx ↦ mem_bohr.mpr fun γ hγ ↦ (mem_bohr.mp hx γ hγ).trans h

lemma neg_mem_bohr {M : ℕ} [NeZero M] {Γ : Finset (ZMod M)} {ρ : ℝ} {x : ZMod M}
    (hx : x ∈ bohr M Γ ρ) : -x ∈ bohr M Γ ρ :=
  mem_bohr.mpr fun γ hγ ↦ by rw [mul_neg, cnorm_neg]; exact mem_bohr.mp hx γ hγ

lemma add_mem_bohr {M : ℕ} [NeZero M] {Γ : Finset (ZMod M)} {ρ₁ ρ₂ : ℝ} {x y : ZMod M}
    (hx : x ∈ bohr M Γ ρ₁) (hy : y ∈ bohr M Γ ρ₂) : x + y ∈ bohr M Γ (ρ₁ + ρ₂) :=
  mem_bohr.mpr fun γ hγ ↦ by
    rw [mul_add]; exact (cnorm_add_le _ _).trans (add_le_add (mem_bohr.mp hx γ hγ) (mem_bohr.mp hy γ hγ))

lemma sub_mem_bohr {M : ℕ} [NeZero M] {Γ : Finset (ZMod M)} {ρ₁ ρ₂ : ℝ} {x y : ZMod M}
    (hx : x ∈ bohr M Γ ρ₁) (hy : y ∈ bohr M Γ ρ₂) : x - y ∈ bohr M Γ (ρ₁ + ρ₂) := by
  rw [sub_eq_add_neg]; exact add_mem_bohr hx (neg_mem_bohr hy)

lemma two_mul_mem_bohr {M : ℕ} [NeZero M] {Γ : Finset (ZMod M)} {ρ : ℝ} {x : ZMod M}
    (hx : x ∈ bohr M Γ ρ) : 2 * x ∈ bohr M Γ (2 * ρ) := by
  rw [two_mul, two_mul]; exact add_mem_bohr hx hx

lemma bohr_card_ge {M : ℕ} [NeZero M] (Γ : Finset (ZMod M)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) :
    (ρ / 2) ^ Γ.card * M ≤ (bohr M Γ ρ).card := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  let K : ℕ := ⌈1 / ρ⌉₊
  have hKge2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ 1 / ρ := (le_div_iff₀ hρ0).mpr (by linarith)
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hKpos : 0 < K := by omega
  have hKR : 1 / ρ ≤ (K : ℝ) := Nat.le_ceil _
  have hKle : (K : ℝ) ≤ 2 / ρ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / ρ)
    have h1 : (1 : ℝ) ≤ 1 / ρ := (le_div_iff₀ hρ0).mpr (by linarith)
    have h2 : 2 / ρ = 1 / ρ + 1 / ρ := by ring
    dsimp [K]; linarith
  let box (x : ZMod M) : ↥Γ → Fin K := fun γ ↦
    ⟨⌊(K : ℝ) * ((γ.1 * x).val : ℝ) / M⌋₊, by
      apply (Nat.floor_lt (by positivity)).2
      have hlt : ((γ.1 * x).val : ℝ) < M := by exact_mod_cast ZMod.val_lt (γ.1 * x)
      have hKp : (0 : ℝ) < K := by exact_mod_cast hKpos
      rw [div_lt_iff₀ hM]; nlinarith⟩
  have hbox_card : Fintype.card (↥Γ → Fin K) = K ^ Γ.card := by simp
  have hcard_univ : (univ : Finset (ZMod M)).card = M := ZMod.card M
  have hpig : ∃ b : ↥Γ → Fin K, (M : ℝ) ≤ (K : ℝ) ^ Γ.card * ((univ.filter fun x ↦ box x = b).card : ℝ) := by
    have hsum : ∑ b : ↥Γ → Fin K, ((univ.filter fun x ↦ box x = b).card : ℝ) = M := by
      rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (f := box) (t := univ) (fun _ _ ↦ mem_univ _), hcard_univ]
    by_contra h; push Not at h
    have hne_u : (univ : Finset (↥Γ → Fin K)).Nonempty := ⟨fun _ ↦ ⟨0, hKpos⟩, mem_univ _⟩
    have hlt := sum_lt_sum_of_nonempty hne_u fun b _ ↦
      (lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ Γ.card)).mpr (by rw [mul_comm]; exact h b)
    simp only [sum_const, card_univ, hbox_card, nsmul_eq_mul, Nat.cast_pow] at hlt
    rw [hsum, mul_div_cancel₀ _ (by positivity)] at hlt; exact lt_irrefl _ hlt
  obtain ⟨b, hb⟩ := hpig
  have hne : (univ.filter fun x ↦ box x = b).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h] at hb; simp at hb; exact NeZero.ne M hb
  obtain ⟨x₀, hx₀⟩ := hne
  have hsub : (univ.filter fun x ↦ box x = b).image (fun x ↦ x - x₀) ⊆ bohr M Γ ρ := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [mem_bohr]; intro γ hγ
    have hbx : (box x ⟨γ, hγ⟩).1 = (box x₀ ⟨γ, hγ⟩).1 := by
      have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp hx₀).2; rw [h1, h2]
    set t₁ : ℝ := (K : ℝ) * ((γ * x).val : ℝ) / M
    set t₂ : ℝ := (K : ℝ) * ((γ * x₀).val : ℝ) / M
    have h1a : (⌊t₁⌋₊ : ℝ) ≤ t₁ := Nat.floor_le (by positivity)
    have h1b : t₁ < (⌊t₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2a : (⌊t₂⌋₊ : ℝ) ≤ t₂ := Nat.floor_le (by positivity)
    have h2b : t₂ < (⌊t₂⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfeq : ⌊t₁⌋₊ = ⌊t₂⌋₊ := hbx
    have htdiff : |t₁ - t₂| ≤ 1 := by rw [abs_le]; constructor <;> linarith [show (⌊t₁⌋₊ : ℝ) = ⌊t₂⌋₊ by exact_mod_cast hfeq]
    have hdiff : |((((γ * x).val : ℤ) - ((γ * x₀).val : ℤ) : ℤ) : ℝ)| ≤ M / K := by
      have : t₁ - t₂ = (K : ℝ) * ((((γ * x).val : ℤ) - ((γ * x₀).val : ℤ) : ℤ) : ℝ) / M := by dsimp [t₁, t₂]; push_cast; ring
      rw [this, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < K), abs_of_pos hM, div_le_one hM] at htdiff
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < K)]; linarith
    have hcast : ((((γ * x).val : ℤ) - ((γ * x₀).val : ℤ) : ℤ) : ZMod M) = γ * (x - x₀) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_sub]
    calc cnorm M (γ * (x - x₀))
        ≤ |((((γ * x).val : ℤ) - ((γ * x₀).val : ℤ) : ℤ) : ℝ)| / M := by
          rw [← hcast]; exact cnorm_le_of_int (((γ * x).val : ℤ) - ((γ * x₀).val : ℤ))
      _ ≤ (M / K) / M := div_le_div_of_nonneg_right hdiff hM.le
      _ = 1 / K := by field_simp [hM.ne']
      _ ≤ ρ := (div_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by rw [mul_comm]; exact (div_le_iff₀ hρ0).mp hKR)
  have hcle : (univ.filter fun x ↦ box x = b).card ≤ (bohr M Γ ρ).card := by
    rw [← card_image_of_injective _ (fun x y h ↦ sub_left_inj.mp h)]; exact card_le_card hsub
  have hKpow : (K : ℝ) ^ Γ.card ≤ (2 / ρ) ^ Γ.card := pow_le_pow_left₀ (by positivity) hKle _
  have hMle : (M : ℝ) ≤ (2 / ρ) ^ Γ.card * (bohr M Γ ρ).card :=
    hb.trans (mul_le_mul hKpow (by exact_mod_cast hcle) (by positivity) (by positivity))
  have hinv : (ρ / 2) ^ Γ.card * (2 / ρ) ^ Γ.card = 1 := by
    rw [← mul_pow, show ρ / 2 * (2 / ρ) = 1 by field_simp [hρ0.ne'], one_pow]
  calc (ρ / 2) ^ Γ.card * M ≤ (ρ / 2) ^ Γ.card * ((2 / ρ) ^ Γ.card * (bohr M Γ ρ).card) :=
        mul_le_mul_of_nonneg_left hMle (by positivity)
    _ = (bohr M Γ ρ).card := by rw [← mul_assoc, hinv, one_mul]

lemma bohr_doubling {M : ℕ} [NeZero M] (Γ : Finset (ZMod M)) {ρ : ℝ} (hρ : 0 < ρ) :
    ((bohr M Γ (2 * ρ)).card : ℝ) ≤ 5 ^ Γ.card * (bohr M Γ ρ).card := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  let box (x : ZMod M) : ↥Γ → Fin 5 := fun γ ↦
    ⟨min 4 ⌊(slift M (γ.1 * x) : ℝ) / (ρ * M) + 2⌋₊, by omega⟩
  have hfib : ∀ b : ↥Γ → Fin 5, ((bohr M Γ (2 * ρ)).filter fun x ↦ box x = b).card ≤ (bohr M Γ ρ).card := fun b ↦ by
    by_cases hne : ((bohr M Γ (2 * ρ)).filter fun x ↦ box x = b).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hsub : ((bohr M Γ (2 * ρ)).filter fun x ↦ box x = b).image (fun x ↦ x - x₀) ⊆ bohr M Γ ρ := by
        intro z hz; obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        rw [mem_bohr]; intro γ hγ
        have hbx : (box x ⟨γ, hγ⟩).1 = (box x₀ ⟨γ, hγ⟩).1 := by
          have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp hx₀).2; rw [h1, h2]
        have hbd (w : ZMod M) (hw : w ∈ bohr M Γ (2 * ρ)) :
            0 ≤ (slift M (γ * w) : ℝ) / (ρ * M) + 2 ∧ (slift M (γ * w) : ℝ) / (ρ * M) + 2 ≤ 4 := by
          have hc := mem_bohr.mp hw γ hγ
          have hs : |(slift M (γ * w) : ℝ)| = ((min (γ * w).val (M - (γ * w).val) : ℕ) : ℝ) := by exact_mod_cast slift_abs (γ * w)
          have hle : |(slift M (γ * w) : ℝ)| ≤ 2 * (ρ * M) := by
            rw [hs]; unfold cnorm at hc; rw [div_le_iff₀ hM] at hc; linarith
          have hdiv : |(slift M (γ * w) : ℝ) / (ρ * M)| ≤ 2 := by
            rw [abs_div, abs_of_pos (by positivity : 0 < ρ * M), div_le_iff₀ (by positivity)]; linarith
          have := abs_le.mp hdiv; constructor <;> linarith
        set t₁ : ℝ := (slift M (γ * x) : ℝ) / (ρ * M) + 2
        set t₂ : ℝ := (slift M (γ * x₀) : ℝ) / (ρ * M) + 2
        have hb1 := hbd x (mem_filter.mp hx).1; have hb2 := hbd x₀ (mem_filter.mp hx₀).1
        have hdiff : |t₁ - t₂| ≤ 1 := by
          have h1a : (⌊t₁⌋₊ : ℝ) ≤ t₁ := Nat.floor_le hb1.1
          have h1b : t₁ < (⌊t₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2a : (⌊t₂⌋₊ : ℝ) ≤ t₂ := Nat.floor_le hb2.1
          have h2b : t₂ < (⌊t₂⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hm1 : ⌊t₁⌋₊ ≤ 4 := Nat.floor_le_of_le (by norm_num; exact hb1.2)
          have hm2 : ⌊t₂⌋₊ ≤ 4 := Nat.floor_le_of_le (by norm_num; exact hb2.2)
          have hfeq : ⌊t₁⌋₊ = ⌊t₂⌋₊ := by
            change min 4 ⌊t₁⌋₊ = min 4 ⌊t₂⌋₊ at hbx; omega
          rw [abs_le]; constructor <;> linarith [show (⌊t₁⌋₊ : ℝ) = ⌊t₂⌋₊ by exact_mod_cast hfeq]
        have hu : |((slift M (γ * x) - slift M (γ * x₀) : ℤ) : ℝ)| ≤ ρ * M := by
          have : t₁ - t₂ = ((slift M (γ * x) - slift M (γ * x₀) : ℤ) : ℝ) / (ρ * M) := by dsimp [t₁, t₂]; push_cast; ring
          rw [this, abs_div, abs_of_pos (by positivity : 0 < ρ * M), div_le_one (by positivity)] at hdiff; exact hdiff
        have hcast : ((slift M (γ * x) - slift M (γ * x₀) : ℤ) : ZMod M) = γ * (x - x₀) := by
          push_cast; rw [slift_cast, slift_cast, mul_sub]
        calc cnorm M (γ * (x - x₀))
            ≤ |((slift M (γ * x) - slift M (γ * x₀) : ℤ) : ℝ)| / M := by rw [← hcast]; exact cnorm_le_of_int _
          _ ≤ (ρ * M) / M := div_le_div_of_nonneg_right hu hM.le
          _ = ρ := by field_simp [hM.ne']
      rw [← card_image_of_injective _ (fun x y h ↦ sub_left_inj.mp h)]; exact card_le_card hsub
    · rw [not_nonempty_iff_eq_empty.mp hne]; simp
  have hsum : (bohr M Γ (2 * ρ)).card = ∑ b : ↥Γ → Fin 5, ((bohr M Γ (2 * ρ)).filter fun x ↦ box x = b).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
  have hle : (bohr M Γ (2 * ρ)).card ≤ 5 ^ Γ.card * (bohr M Γ ρ).card := by
    calc (bohr M Γ (2 * ρ)).card
        = ∑ b : ↥Γ → Fin 5, ((bohr M Γ (2 * ρ)).filter fun x ↦ box x = b).card := hsum
      _ ≤ ∑ _b : ↥Γ → Fin 5, (bohr M Γ ρ).card := sum_le_sum fun b _ ↦ hfib b
      _ = 5 ^ Γ.card * (bohr M Γ ρ).card := by simp
  exact_mod_cast hle

def IsReg (M : ℕ) [NeZero M] (Γ : Finset (ZMod M)) (ρ τ η : ℝ) : Prop :=
  ((bohr M Γ (ρ + τ * ρ)).card : ℝ) ≤ (1 + η) * (bohr M Γ (ρ - τ * ρ)).card

lemma isReg_diff_le {M : ℕ} [NeZero M] {Γ : Finset (ZMod M)} {ρ τ η δ : ℝ}
    (hreg : IsReg M Γ ρ τ η) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) (hδ : δ ≤ τ * ρ) :
    ((bohr M Γ (ρ + δ) \ bohr M Γ (ρ - δ)).card : ℝ) ≤ η * (bohr M Γ ρ).card := by
  have hsub : bohr M Γ (ρ - δ) ⊆ bohr M Γ (ρ + δ) := bohr_mono (by linarith)
  have h1 : ((bohr M Γ (ρ + δ)).card : ℝ) ≤ (bohr M Γ (ρ + τ * ρ)).card := by exact_mod_cast card_le_card (bohr_mono (by linarith))
  have h2 : ((bohr M Γ (ρ - τ * ρ)).card : ℝ) ≤ (bohr M Γ (ρ - δ)).card := by exact_mod_cast card_le_card (bohr_mono (by linarith))
  have h3 : ((bohr M Γ (ρ - τ * ρ)).card : ℝ) ≤ (bohr M Γ ρ).card := by exact_mod_cast card_le_card (bohr_mono (by linarith))
  have hs : ((bohr M Γ (ρ + δ) \ bohr M Γ (ρ - δ)).card : ℝ) = (bohr M Γ (ρ + δ)).card - (bohr M Γ (ρ - δ)).card := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  rw [hs]; unfold IsReg at hreg; nlinarith

lemma exists_regular_radius {M : ℕ} [NeZero M] (Γ : Finset (ZMod M)) {D : ℕ} (hD : 1 ≤ D)
    (hΓ : Γ.card ≤ D) {ρ₀ η : ℝ} (hρ₀ : 0 < ρ₀) (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ ρ : ℝ, ρ₀ / 2 ≤ ρ ∧ ρ ≤ ρ₀ ∧ IsReg M Γ ρ (η / (20 * D)) η := by
  let L : ℕ := ⌈4 * (D : ℝ) / η⌉₊
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hLge : 4 * (D : ℝ) / η ≤ L := Nat.le_ceil _
  have hLpos : 0 < L := by
    have : (0 : ℝ) < 4 * D / η := by positivity
    exact_mod_cast this.trans_le hLge
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hLle : (L : ℝ) ≤ 5 * D / η := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * D / η)
    have h1 : (1 : ℝ) ≤ D / η := (le_div_iff₀ hη0).mpr (by linarith)
    have h5 : 5 * (D : ℝ) / η = 4 * D / η + D / η := by ring
    dsimp [L]; linarith
  let δ : ℝ := ρ₀ / (4 * L)
  have hδpos : 0 < δ := by positivity
  let r (j : ℕ) : ℝ := ρ₀ / 2 + j * δ
  have hr0 : r 0 = ρ₀ / 2 := by simp [r]
  have hr2L : r (2 * L) = ρ₀ := by dsimp [r, δ]; push_cast; field_simp [hLR.ne']; ring
  have hpos (j : ℕ) : (0 : ℝ) < (bohr M Γ (r j)).card := by
    exact_mod_cast bohr_card_pos (M := M) (Γ := Γ) (by dsimp [r]; positivity)
  have htel : ∀ n : ℕ, ∏ m ∈ range n, ((bohr M Γ (r (2 * m + 2))).card : ℝ) / (bohr M Γ (r (2 * m))).card =
      ((bohr M Γ (r (2 * n))).card : ℝ) / (bohr M Γ (r 0)).card := fun n ↦ by
    induction n with
    | zero => simp [(hpos 0).ne']
    | succ k ih =>
      rw [prod_range_succ, ih, show 2 * (k + 1) = 2 * k + 2 by ring]
      field_simp [(hpos 0).ne', (hpos (2 * k)).ne']
  have hprod : ∏ m ∈ range L, ((bohr M Γ (r (2 * m + 2))).card : ℝ) / (bohr M Γ (r (2 * m))).card =
      ((bohr M Γ ρ₀).card : ℝ) / (bohr M Γ (ρ₀ / 2)).card := by
    rw [htel L, hr0, hr2L]
  have h5 : ((bohr M Γ ρ₀).card : ℝ) / (bohr M Γ (ρ₀ / 2)).card ≤ (5 : ℝ) ^ D := by
    rw [div_le_iff₀ (by exact_mod_cast bohr_card_pos (by positivity))]
    have hdb := bohr_doubling Γ (by positivity : 0 < ρ₀ / 2)
    rw [show 2 * (ρ₀ / 2) = ρ₀ by ring] at hdb
    exact hdb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hΓ) (by positivity))
  have h1η : (5 : ℝ) ^ D ≤ (1 + η) ^ L := by
    have hlog5 : log 5 ≤ 2 := by
      rw [← exp_le_exp, exp_log (by norm_num : (0 : ℝ) < 5)]
      have h1 : (5 : ℝ) < (2.7 : ℝ) ^ 2 := by norm_num
      have h2 : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
      have h3 : (2.7 : ℝ) ^ 2 ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
    have hexp_le : exp (η / 2) ≤ 1 + η := by
      have h1 := add_one_le_exp (-(η / 2))
      have h2 : 1 - η / 2 ≤ exp (-(η / 2)) := by linarith
      rw [exp_neg] at h2
      have h3 : 0 < 1 - η / 2 := by linarith
      have h4 : exp (η / 2) ≤ (1 - η / 2)⁻¹ := by
        rw [le_inv_comm₀ (exp_pos _) h3]; exact h2
      have h5' : (1 - η / 2)⁻¹ ≤ 1 + η := by
        rw [inv_le_iff_one_le_mul₀ h3]; nlinarith
      exact h4.trans h5'
    have hDL : (D : ℝ) * log 5 ≤ L * (η / 2) := by
      have h1 : (D : ℝ) * 2 ≤ L * (η / 2) := by
        have := (div_le_iff₀ hη0).mp hLge; linarith
      nlinarith [mul_le_mul_of_nonneg_left hlog5 (by positivity : (0 : ℝ) ≤ D)]
    calc (5 : ℝ) ^ D = exp (D * log 5) := by rw [Real.exp_nat_mul, exp_log (by norm_num)]
      _ ≤ exp (L * (η / 2)) := exp_le_exp.mpr hDL
      _ = (exp (η / 2)) ^ L := by rw [Real.exp_nat_mul]
      _ ≤ (1 + η) ^ L := pow_le_pow_left₀ (exp_pos _).le hexp_le L
  have hex : ∃ m ∈ range L, ((bohr M Γ (r (2 * m + 2))).card : ℝ) / (bohr M Γ (r (2 * m))).card ≤ 1 + η := by
    by_contra h; push Not at h
    have hgt : (1 + η) ^ L < ∏ m ∈ range L, ((bohr M Γ (r (2 * m + 2))).card : ℝ) / (bohr M Γ (r (2 * m))).card := by
      rw [show (1 + η) ^ L = ∏ _m ∈ range L, (1 + η) by simp]
      exact Finset.prod_lt_prod_of_nonempty (fun _ _ ↦ by positivity) (fun m hm ↦ h m hm)
        (Finset.nonempty_range_iff.mpr hLpos.ne')
    linarith
  obtain ⟨m, hm, hratio⟩ := hex
  have hmL : m < L := mem_range.mp hm
  have hrm_le : r (2 * m + 1) ≤ ρ₀ := by
    dsimp [r, δ]; push_cast
    have h1 : (2 * (m : ℝ) + 1) ≤ 2 * L := by exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * L)
    have hle := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ρ₀ / (4 * L))
    have heq : 2 * (L : ℝ) * (ρ₀ / (4 * L)) = ρ₀ / 2 := by field_simp [hLR.ne']; ring
    linarith
  refine ⟨r (2 * m + 1), by dsimp [r]; linarith [show (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * δ by positivity], hrm_le, ?_⟩
  unfold IsReg
  have hτle : η / (20 * D) * r (2 * m + 1) ≤ δ := by
    have h1 : η / (20 * D) ≤ 1 / (4 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (le_div_iff₀ hη0).mp hLle; linarith
    calc η / (20 * D) * r (2 * m + 1) ≤ (1 / (4 * L)) * ρ₀ := mul_le_mul h1 hrm_le (by dsimp [r]; positivity) (by positivity)
      _ = δ := by dsimp [δ]; ring
  have hup : r (2 * m + 1) + η / (20 * D) * r (2 * m + 1) ≤ r (2 * m + 2) := by
    dsimp [r] at hτle ⊢; push_cast at hτle ⊢; linarith
  have hdn : r (2 * m) ≤ r (2 * m + 1) - η / (20 * D) * r (2 * m + 1) := by
    dsimp [r] at hτle ⊢; push_cast at hτle ⊢; linarith
  have h1 : ((bohr M Γ (r (2 * m + 1) + η / (20 * D) * r (2 * m + 1))).card : ℝ) ≤ (bohr M Γ (r (2 * m + 2))).card := by
    exact_mod_cast card_le_card (bohr_mono hup)
  have h2 : ((bohr M Γ (r (2 * m))).card : ℝ) ≤ (bohr M Γ (r (2 * m + 1) - η / (20 * D) * r (2 * m + 1))).card := by
    exact_mod_cast card_le_card (bohr_mono hdn)
  have h3 := (div_le_iff₀ (hpos (2 * m))).mp hratio
  nlinarith

end BohrSets

section DensityIncrement

def Is3APFree {M : ℕ} (A : Finset (ZMod M)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b

lemma is3APFree_sub_shift {M : ℕ} {A : Finset (ZMod M)} (hA : Is3APFree A) (x₀ : ZMod M) :
    Is3APFree (A.image (· - x₀)) := by
  intro a ha b hb c hc heq
  obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
  have h' : a' + c' = 2 * b' := by linear_combination heq
  rw [hA a' ha' b' hb' c' hc' h']

lemma is3APFree_subset {M : ℕ} {A B : Finset (ZMod M)} (hA : Is3APFree A) (hsub : B ⊆ A) : Is3APFree B :=
  fun a ha b hb c hc ↦ hA a (hsub ha) b (hsub hb) c (hsub hc)

lemma bohr_image_two_mul {M : ℕ} [NeZero M] (hodd : Odd M) (Γ : Finset (ZMod M)) (ρ : ℝ) :
    let inv2 : ZMod M := ((M + 1) / 2 : ℕ)
    (bohr M Γ ρ).image (2 * ·) = bohr M (Γ.image (inv2 * ·)) ρ ∧
    (Γ.image (inv2 * ·)).card ≤ Γ.card ∧
    (bohr M (Γ.image (inv2 * ·)) ρ).card = (bohr M Γ ρ).card := by
  intro inv2
  have h2inv : (2 : ZMod M) * inv2 = 1 := by
    obtain ⟨k, rfl⟩ := hodd
    have : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    dsimp [inv2]; rw [this]
    have h1 : ((2 * (k + 1) : ℕ) : ZMod (2 * k + 1)) = 1 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    simpa [Nat.cast_mul] using h1
  have hinj : Function.Injective (fun x : ZMod M ↦ 2 * x) := fun x y h ↦ by
    have := congrArg (inv2 * ·) h
    simpa only [← mul_assoc, mul_comm inv2 2, h2inv, one_mul] using this
  have heq : (bohr M Γ ρ).image (2 * ·) = bohr M (Γ.image (inv2 * ·)) ρ := by
    ext y; simp only [mem_image, mem_bohr]
    constructor
    · rintro ⟨x, hx, rfl⟩ γ' ⟨γ, hγ, rfl⟩
      rw [show inv2 * γ * (2 * x) = (2 * inv2) * (γ * x) by ring, h2inv, one_mul]; exact hx γ hγ
    · intro hy; refine ⟨inv2 * y, fun γ hγ ↦ ?_, by rw [← mul_assoc, h2inv, one_mul]⟩
      have := hy (inv2 * γ) ⟨γ, hγ, rfl⟩; rwa [show inv2 * γ * y = γ * (inv2 * y) by ring] at this
  refine ⟨heq, card_image_le, ?_⟩
  rw [← heq, card_image_of_injective _ hinj]

lemma card_shift_inter {M : ℕ} (A S : Finset (ZMod M)) (x₀ : ZMod M) :
    ((A.image (· - x₀)) ∩ S).card = (A ∩ S.image (x₀ + ·)).card := by
  rw [← card_image_of_injective ((A.image (· - x₀)) ∩ S) (fun x y h ↦ add_left_cancel h : Function.Injective (x₀ + ·))]
  congr 1; ext z; simp only [mem_image, mem_inter]
  constructor
  · rintro ⟨w, ⟨⟨a, ha, hwa⟩, hw⟩, rfl⟩; exact ⟨by simpa [← hwa] using ha, w, hw, rfl⟩
  · rintro ⟨hz, w, hw, rfl⟩; exact ⟨w, ⟨⟨x₀ + w, hz, by ring⟩, hw⟩, rfl⟩

lemma card_inter_shift {M : ℕ} (A S : Finset (ZMod M)) (x : ZMod M) :
    (A ∩ S.image (x + ·)).card = ∑ a ∈ A, if a - x ∈ S then 1 else 0 := by
  have heq : A ∩ S.image (x + ·) = A.filter (fun a ↦ a - x ∈ S) := by
    ext a; simp only [mem_inter, mem_filter, mem_image]
    constructor
    · rintro ⟨ha, y, hy, rfl⟩; exact ⟨ha, by simpa using hy⟩
    · rintro ⟨ha, h⟩; exact ⟨ha, a - x, h, by ring⟩
  rw [heq, card_eq_sum_ones, sum_filter]

lemma card_inter_sub_shift {M : ℕ} (B S : Finset (ZMod M)) (a : ZMod M) :
    (B ∩ S.image (fun y ↦ a - y)).card = ∑ x ∈ B, if a - x ∈ S then 1 else 0 := by
  have heq : B ∩ S.image (fun y ↦ a - y) = B.filter (fun x ↦ a - x ∈ S) := by
    ext x; simp only [mem_inter, mem_filter, mem_image]
    constructor
    · rintro ⟨hx, y, hy, rfl⟩; exact ⟨hx, by simpa [sub_sub_cancel] using hy⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, a - x, h, by ring⟩
  rw [heq, card_eq_sum_ones, sum_filter]

lemma find_good_center {M : ℕ} [NeZero M] {Γ A : Finset (ZMod M)}
    {ρ ρ' ρ'' τ η₀ α : ℝ} (hρ0 : 0 < ρ) (hρ'pos : 0 < ρ') (hρ''pos : 0 < ρ'')
    (hρ'le : ρ' ≤ τ * ρ) (hρ''le : ρ'' ≤ ρ') (hη₀pos : 0 < η₀) (hηle : η₀ ≤ α ^ 2 / 256)
    (hreg : IsReg M Γ ρ τ η₀) (hAsub : A ⊆ bohr M Γ ρ)
    (hαeq : α = (A.card : ℝ) / (bohr M Γ ρ).card)
    (hBrA : ∀ x₀ : ZMod M, ((A ∩ (bohr M Γ ρ').image (x₀ + ·)).card : ℝ) / (bohr M Γ ρ').card < α + α ^ 2 / 256)
    (hBrB : ∀ x₀ : ZMod M, ((A ∩ (bohr M Γ ρ'').image (x₀ + ·)).card : ℝ) / (bohr M Γ ρ'').card < α + α ^ 2 / 256) :
    ∃ x₀ : ZMod M,
      α - 3 * α ^ 2 / 256 ≤ ((A ∩ (bohr M Γ ρ').image (x₀ + ·)).card : ℝ) / (bohr M Γ ρ').card ∧
      α - 3 * α ^ 2 / 256 ≤ ((A ∩ (bohr M Γ ρ'').image (x₀ + ·)).card : ℝ) / (bohr M Γ ρ'').card := by
  set B := bohr M Γ ρ; set B' := bohr M Γ ρ'; set B'' := bohr M Γ ρ''
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast bohr_card_pos hρ0.le
  have hB'pos : (0 : ℝ) < B'.card := by exact_mod_cast bohr_card_pos hρ'pos.le
  have hB''pos : (0 : ℝ) < B''.card := by exact_mod_cast bohr_card_pos hρ''pos.le
  have hsum_trans (S : Finset (ZMod M)) (hSsub : S ⊆ B') :
      (A ∩ bohr M Γ (ρ - ρ')).card * S.card ≤ ∑ x ∈ B, (A ∩ S.image (x + ·)).card := by
    have hrew : ∑ x ∈ B, (A ∩ S.image (x + ·)).card = ∑ a ∈ A, (B ∩ S.image (fun y ↦ a - y)).card := by
      simp_rw [card_inter_shift, card_inter_sub_shift]; exact Finset.sum_comm
    rw [hrew]
    calc (A ∩ bohr M Γ (ρ - ρ')).card * S.card
        = ∑ _a ∈ A ∩ bohr M Γ (ρ - ρ'), S.card := by simp
      _ ≤ ∑ a ∈ A ∩ bohr M Γ (ρ - ρ'), (B ∩ S.image (fun y ↦ a - y)).card := sum_le_sum fun a ha ↦ by
          have hsub : S.image (fun y ↦ a - y) ⊆ B := fun z hz ↦ by
            obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
            have h1 := sub_mem_bohr (mem_inter.mp ha).2 (hSsub hy)
            rwa [sub_add_cancel] at h1
          rw [inter_eq_right.mpr hsub, card_image_of_injective _ (fun x y h ↦ by linear_combination -h)]
      _ ≤ ∑ a ∈ A, (B ∩ S.image (fun y ↦ a - y)).card :=
          sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ ↦ Nat.zero_le _)
  have hAint : (α - η₀) * B.card ≤ ((A ∩ bohr M Γ (ρ - ρ')).card : ℝ) := by
    have hdiff := isReg_diff_le hreg hη₀pos.le hρ'pos.le hρ'le
    have h1 : A \ bohr M Γ (ρ - ρ') ⊆ bohr M Γ (ρ + ρ') \ bohr M Γ (ρ - ρ') :=
      sdiff_subset_sdiff (hAsub.trans (bohr_mono (by linarith))) Subset.rfl
    have h2 : ((A \ bohr M Γ (ρ - ρ')).card : ℝ) ≤ η₀ * B.card :=
      (by exact_mod_cast card_le_card h1 : ((A \ bohr M Γ (ρ - ρ')).card : ℝ) ≤ _).trans hdiff
    have h3R : ((A ∩ bohr M Γ (ρ - ρ')).card : ℝ) + (A \ bohr M Γ (ρ - ρ')).card = A.card := by
      exact_mod_cast card_inter_add_card_sdiff A (bohr M Γ (ρ - ρ'))
    have hAeq : (A.card : ℝ) = α * B.card := by rw [hαeq]; field_simp [hBpos.ne']
    linarith
  have havg : ∃ x₀ ∈ B, 2 * (α - η₀) ≤
      ((A ∩ B'.image (x₀ + ·)).card : ℝ) / B'.card + ((A ∩ B''.image (x₀ + ·)).card : ℝ) / B''.card := by
    by_contra h; push Not at h
    have hsum1 : ((A ∩ bohr M Γ (ρ - ρ')).card : ℝ) ≤ ∑ x ∈ B, ((A ∩ B'.image (x + ·)).card : ℝ) / B'.card := by
      rw [← sum_div, le_div_iff₀ hB'pos]; exact_mod_cast hsum_trans B' Subset.rfl
    have hsum2 : ((A ∩ bohr M Γ (ρ - ρ')).card : ℝ) ≤ ∑ x ∈ B, ((A ∩ B''.image (x + ·)).card : ℝ) / B''.card := by
      rw [← sum_div, le_div_iff₀ hB''pos]; exact_mod_cast hsum_trans B'' (bohr_mono hρ''le)
    have hlt := sum_lt_sum_of_nonempty (Finset.card_pos.mp (bohr_card_pos hρ0.le)) h
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hlt; linarith
  obtain ⟨x₀, _, hx₀⟩ := havg
  exact ⟨x₀, by linarith [hBrB x₀], by linarith [hBrA x₀]⟩

lemma find_large_fourier {M : ℕ} [NeZero M] (hodd : Odd M) {Γ At : Finset (ZMod M)}
    {ρ' ρ'' τ η₀ α : ℝ} (hρ'pos : 0 < ρ') (hρ''pos : 0 < ρ'')
    (h2ρ'' : 2 * ρ'' ≤ τ * ρ') (hη₀pos : 0 < η₀) (hαpos : 0 < α) (hαle1 : α ≤ 1)
    (hηle : η₀ ≤ α ^ 2 / 256) (hreg' : IsReg M Γ ρ' τ η₀) (hAtfree : Is3APFree At)
    (hB'big : 4 / α ^ 3 ≤ ((bohr M Γ ρ').card : ℝ))
    (hS₂lo : (α - 3 * α ^ 2 / 256) * (bohr M Γ ρ').card ≤ ((At ∩ bohr M Γ ρ').card : ℝ))
    (hS₂hi : ((At ∩ bohr M Γ ρ').card : ℝ) ≤ (α + α ^ 2 / 256) * (bohr M Γ ρ').card)
    (hBrC : ∀ z : ZMod M,
      ((At ∩ (bohr M (Γ.image (((((M + 1) / 2 : ℕ) : ZMod M)) * ·)) ρ'').image (z + ·)).card : ℝ) <
        (α + α ^ 2 / 256) * (bohr M Γ ρ'').card) :
    let B'' := bohr M Γ ρ''
    let S₃ := At ∩ B''
    let f₃ : ZMod M → ℂ := fun x ↦ (if x ∈ S₃ then (1 : ℂ) else 0) - (α : ℂ) * (if x ∈ B'' then 1 else 0)
    ∃ r : ZMod M, 1 / 5 * α ^ 2 * B''.card ≤ ‖fhat M f₃ r‖ := by
  intro B'' S₃ f₃
  set B' := bohr M Γ ρ'
  set B'p := bohr M Γ (ρ' + 2 * ρ'')
  set B'm := bohr M Γ (ρ' - 2 * ρ'')
  set S₁ := At ∩ B'p; set S₂ := At ∩ B'
  have hB'pos : (0 : ℝ) < B'.card := by exact_mod_cast bohr_card_pos hρ'pos.le
  have hB''pos : (0 : ℝ) < B''.card := by exact_mod_cast bohr_card_pos hρ''pos.le
  have hdiff' := isReg_diff_le hreg' hη₀pos.le (by positivity : 0 ≤ 2 * ρ'') h2ρ''
  have hS₁hi : (S₁.card : ℝ) ≤ 9 / 8 * α * B'.card := by
    have h1 : S₁ ⊆ S₂ ∪ (B'p \ B'm) := fun x hx ↦ by
      rw [mem_union, mem_sdiff]; by_cases h : x ∈ B'
      · exact Or.inl (mem_inter.mpr ⟨(mem_inter.mp hx).1, h⟩)
      · exact Or.inr ⟨(mem_inter.mp hx).2, fun hm ↦ h (bohr_mono (by linarith) hm)⟩
    have h2 : (S₁.card : ℝ) ≤ S₂.card + (B'p \ B'm).card := by
      exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
    nlinarith only [h2, hS₂hi, hdiff', hηle, hαpos, hαle1, hB'pos]
  have hS₁m : (α - 4 * α ^ 2 / 256) * B'.card ≤ ((S₁ ∩ B'm).card : ℝ) := by
    have h1 : S₂ \ B'm ⊆ B'p \ B'm := sdiff_subset_sdiff (inter_subset_right.trans (bohr_mono (by linarith))) Subset.rfl
    have h2 : S₂ ∩ B'm ⊆ S₁ ∩ B'm := fun x hx ↦
      mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,
        bohr_mono (by linarith only [hρ''pos]) (mem_inter.mp (mem_inter.mp hx).1).2⟩, (mem_inter.mp hx).2⟩
    have h3R : ((S₂ ∩ B'm).card : ℝ) + (S₂ \ B'm).card = S₂.card := by
      exact_mod_cast card_inter_add_card_sdiff S₂ B'm
    have h4 : ((S₂ \ B'm).card : ℝ) ≤ η₀ * B'.card :=
      (by exact_mod_cast card_le_card h1 : ((S₂ \ B'm).card : ℝ) ≤ _).trans hdiff'
    have h5 : ((S₂ ∩ B'm).card : ℝ) ≤ (S₁ ∩ B'm).card := by exact_mod_cast card_le_card h2
    nlinarith only [h3R, h4, h5, hS₂lo, hηle, hB'pos]
  have htot : (α - 4 * α ^ 2 / 256) * B'.card * B''.card ≤
      ∑ a₂ ∈ B', ((∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm]
    calc (α - 4 * α ^ 2 / 256) * B'.card * B''.card
        = ∑ _b ∈ B'', (α - 4 * α ^ 2 / 256) * B'.card := by simp [mul_comm, mul_left_comm]
      _ ≤ ∑ b ∈ B'', ∑ a₂ ∈ B', (if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0) := sum_le_sum fun b hb ↦ by
          refine hS₁m.trans ?_
          have hsub : (S₁ ∩ B'm).image (fun u ↦ 2 * b - u) ⊆ B'.filter (fun a₂ ↦ 2 * b - a₂ ∈ S₁) := by
            intro a₂ ha₂; obtain ⟨u, hu, rfl⟩ := mem_image.mp ha₂
            refine mem_filter.mpr ⟨?_, by simpa [sub_sub_cancel] using (mem_inter.mp hu).1⟩
            have h1 := sub_mem_bohr (two_mul_mem_bohr hb) (mem_inter.mp hu).2
            rwa [show 2 * ρ'' + (ρ' - 2 * ρ'') = ρ' by ring] at h1
          have hcle := card_le_card hsub
          rw [card_image_of_injective _ (fun x y h ↦ by linear_combination -h), card_filter] at hcle
          exact_mod_cast hcle
  have hcompl : ∑ a₂ ∈ B' \ S₂, (∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0) ≤
      ((B'.card : ℝ) - S₂.card) * ((α + α ^ 2 / 256) * B''.card) := by
    let inv2 : ZMod M := ((M + 1) / 2 : ℕ)
    have hB2eq := bohr_image_two_mul hodd Γ ρ''
    have h2inv : (2 : ZMod M) * inv2 = 1 := by
      obtain ⟨k, rfl⟩ := hodd
      have h1' : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      dsimp [inv2]; rw [h1']
      have h2' : ((2 * (k + 1) : ℕ) : ZMod (2 * k + 1)) = 1 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
      simpa [Nat.cast_mul] using h2'
    have hpt (a₂ : ZMod M) : (∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0) ≤ (α + α ^ 2 / 256) * B''.card := by
      have hsub : (B''.filter fun b ↦ 2 * b - a₂ ∈ S₁).image (fun b ↦ 2 * b - a₂) ⊆
          At ∩ (bohr M (Γ.image (inv2 * ·)) ρ'').image ((-a₂) + ·) := by
        intro z hz; obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
        refine mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hb).2).1, mem_image.mpr ⟨2 * b, ?_, by ring⟩⟩
        rw [← hB2eq.1]; exact mem_image.mpr ⟨b, (mem_filter.mp hb).1, rfl⟩
      have hinj : Function.Injective (fun b : ZMod M ↦ 2 * b - a₂) := fun x y h ↦ by
        have h2 : (2 : ZMod M) * x = 2 * y := by linear_combination h
        have := congrArg (inv2 * ·) h2; simpa only [← mul_assoc, mul_comm inv2 2, h2inv, one_mul] using this
      have hc := card_le_card hsub
      rw [card_image_of_injective _ hinj, card_filter] at hc
      exact (by exact_mod_cast hc : _ ≤ _).trans (hBrC (-a₂)).le
    calc ∑ a₂ ∈ B' \ S₂, (∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0)
        ≤ ∑ _a₂ ∈ B' \ S₂, ((α + α ^ 2 / 256) * B''.card) := sum_le_sum fun a₂ _ ↦ hpt a₂
      _ = ((B' \ S₂).card : ℝ) * ((α + α ^ 2 / 256) * B''.card) := by simp
      _ = ((B'.card : ℝ) - S₂.card) * ((α + α ^ 2 / 256) * B''.card) := by
          rw [card_sdiff_of_subset inter_subset_right, Nat.cast_sub (card_le_card inter_subset_right)]
  have hTmain : 1 / 2 * α ^ 3 * B'.card * B''.card ≤
      α * ∑ a₂ ∈ S₂, ∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0 := by
    have hsplit : ∑ a₂ ∈ B', (∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0) =
        (∑ a₂ ∈ S₂, ∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0) +
        (∑ a₂ ∈ B' \ S₂, ∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset inter_subset_right]
    have hS₂ge : 7 / 8 * α * B'.card ≤ S₂.card := by nlinarith only [hS₂lo, hαpos, hαle1, hB'pos]
    have hposB : (0 : ℝ) < B'.card * B''.card := mul_pos hB'pos hB''pos
    have h1 : ((B'.card : ℝ) - S₂.card) * ((α + α ^ 2 / 256) * B''.card) ≤
        (B'.card - 7 / 8 * α * B'.card) * ((α + α ^ 2 / 256) * B''.card) :=
      mul_le_mul_of_nonneg_right (by linarith only [hS₂ge]) (by positivity)
    have h2 : (α - 4 * α ^ 2 / 256) - (1 - 7 / 8 * α) * (α + α ^ 2 / 256) ≥ 1 / 2 * α ^ 2 := by
      nlinarith only [hαpos, hαle1]
    have h3 := mul_le_mul_of_nonneg_right h2 hposB.le
    have hsum_ge : 1 / 2 * α ^ 2 * B'.card * B''.card ≤ ∑ a₂ ∈ S₂, ∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0 := by
      linarith only [htot, hcompl, hsplit, h1, h3]
    have := mul_le_mul_of_nonneg_left hsum_ge hαpos.le
    linarith only [this]
  have hT3ap : ∑ a₂ ∈ S₂, ∑ b ∈ S₃, (if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0) ≤ B''.card := by
    rw [Finset.sum_comm]
    calc ∑ b ∈ S₃, ∑ a₂ ∈ S₂, (if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0)
        ≤ ∑ _b ∈ S₃, (1 : ℝ) := sum_le_sum fun b hb ↦ by
          by_cases hmem : b ∈ S₂
          · rw [sum_eq_single b]
            · split_ifs <;> norm_num
            · intro a₂ ha₂ hne; split_ifs with hc
              · exfalso; exact hne (hAtfree a₂ (mem_inter.mp ha₂).1 b (mem_inter.mp hb).1 (2 * b - a₂)
                  (mem_inter.mp hc).1 (by ring))
              · rfl
            · intro h; exact (h hmem).elim
          · rw [sum_eq_zero fun a₂ ha₂ ↦ by
              split_ifs with hc
              · exfalso; have heq := hAtfree a₂ (mem_inter.mp ha₂).1 b (mem_inter.mp hb).1 (2 * b - a₂)
                  (mem_inter.mp hc).1 (by ring); exact hmem (heq ▸ ha₂)
              · rfl]; norm_num
      _ = S₃.card := by simp
      _ ≤ B''.card := by exact_mod_cast card_le_card inter_subset_right
  let ind (S : Finset (ZMod M)) : ZMod M → ℂ := fun x ↦ if x ∈ S then 1 else 0
  have hTdiff : 1 / 4 * α ^ 3 * B'.card * B''.card ≤
      ‖∑ a : ZMod M, ∑ b : ZMod M, ind S₂ a * f₃ b * ind S₁ (2 * b - a)‖ := by
    have h4 : (B''.card : ℝ) ≤ 1 / 4 * α ^ 3 * B'.card * B''.card := by
      have : 4 ≤ (B'.card : ℝ) * α ^ 3 := (div_le_iff₀ (pow_pos hαpos 3)).mp hB'big
      nlinarith only [this, hB''pos]
    have hval : (∑ a : ZMod M, ∑ b : ZMod M, ind S₂ a * f₃ b * ind S₁ (2 * b - a)) =
        (((∑ a₂ ∈ S₂, ∑ b ∈ S₃, if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0) -
          α * ∑ a₂ ∈ S₂, ∑ b ∈ B'', if 2 * b - a₂ ∈ S₁ then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      push_cast
      have hpart (S : Finset (ZMod M)) :
          ∑ a : ZMod M, ∑ b : ZMod M, ind S₂ a * ind S b * ind S₁ (2 * b - a) =
          ∑ a₂ ∈ S₂, ∑ b ∈ S, (if 2 * b - a₂ ∈ S₁ then (1 : ℂ) else 0) := by
        symm
        refine (sum_congr rfl fun a₂ ha₂ ↦ ?_).trans (sum_subset (subset_univ S₂) fun a _ ha ↦ by simp [ind, ha])
        refine (sum_congr rfl fun b hb ↦ by simp [ind, ha₂, hb]).trans
          (sum_subset (subset_univ S) fun b _ hb ↦ by simp [ind, hb])
      have hlin : ∑ a : ZMod M, ∑ b : ZMod M, ind S₂ a * f₃ b * ind S₁ (2 * b - a) =
          (∑ a : ZMod M, ∑ b : ZMod M, ind S₂ a * ind S₃ b * ind S₁ (2 * b - a)) -
          (α : ℂ) * ∑ a : ZMod M, ∑ b : ZMod M, ind S₂ a * ind B'' b * ind S₁ (2 * b - a) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by dsimp [f₃, ind]; ring
      rw [hlin, hpart S₃, hpart B'']
      simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith only [hTmain, hT3ap, h4])]
    linarith only [hTmain, hT3ap, h4]
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have htri := congrArg norm (trilinear_fourier (ind S₂) f₃ (ind S₁))
  rw [norm_mul, Complex.norm_natCast] at htri
  by_contra h; push Not at h
  have hup : ‖∑ r : ZMod M, fhat M (ind S₂) r * fhat M f₃ (-(2 * r)) * fhat M (ind S₁) r‖ <
      (1 / 5 * α ^ 2 * B''.card) * (M * sqrt S₂.card * sqrt S₁.card) := by
    have hle1 : ‖∑ r : ZMod M, fhat M (ind S₂) r * fhat M f₃ (-(2 * r)) * fhat M (ind S₁) r‖ ≤
        ∑ r : ZMod M, ‖fhat M f₃ (-(2 * r))‖ * (‖fhat M (ind S₂) r‖ * ‖fhat M (ind S₁) r‖) :=
      (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ by rw [norm_mul, norm_mul]; linarith)
    have hstrict : ∑ r : ZMod M, ‖fhat M f₃ (-(2 * r))‖ * (‖fhat M (ind S₂) r‖ * ‖fhat M (ind S₁) r‖) <
        (1 / 5 * α ^ 2 * B''.card) * ∑ r : ZMod M, ‖fhat M (ind S₂) r‖ * ‖fhat M (ind S₁) r‖ := by
      rw [Finset.mul_sum]
      have h0 (S : Finset (ZMod M)) : ‖fhat M (ind S) 0‖ = S.card := by simp [fhat, ind, echar_zero]
      have hS₂p : (0 : ℝ) < S₂.card := by
        have h1 : 0 < α - 3 * α ^ 2 / 256 := by nlinarith only [hαpos, hαle1]
        nlinarith only [hS₂lo, h1, hB'pos]
      have hS₂sub : S₂ ⊆ S₁ := fun x hx ↦
        mem_inter.mpr ⟨(mem_inter.mp hx).1, bohr_mono (by linarith only [hρ''pos]) (mem_inter.mp hx).2⟩
      have hS₁p : (0 : ℝ) < S₁.card := lt_of_lt_of_le hS₂p (by exact_mod_cast card_le_card hS₂sub)
      have hlt_0 : ‖fhat M f₃ (-(2 * (0 : ZMod M)))‖ * (‖fhat M (ind S₂) 0‖ * ‖fhat M (ind S₁) 0‖) <
          (1 / 5 * α ^ 2 * B''.card) * (‖fhat M (ind S₂) 0‖ * ‖fhat M (ind S₁) 0‖) :=
        mul_lt_mul_of_pos_right (h _) (by rw [h0, h0]; positivity)
      exact sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_right (h _).le (by positivity)) ⟨0, mem_univ _, hlt_0⟩
    have hcs : ∑ r : ZMod M, ‖fhat M (ind S₂) r‖ * ‖fhat M (ind S₁) r‖ ≤ M * sqrt S₂.card * sqrt S₁.card := by
      refine (cauchy_schwarz_finset univ _ _).trans ?_
      have hP (S : Finset (ZMod M)) : ∑ r : ZMod M, ‖fhat M (ind S) r‖ ^ 2 = M * S.card := by
        rw [parseval]; congr 1
        trans ∑ x : ZMod M, if x ∈ S then (1 : ℝ) else 0
        · exact sum_congr rfl fun x _ ↦ by dsimp [ind]; split_ifs <;> norm_num
        · simp
      rw [hP S₂, hP S₁, sqrt_mul hM.le, sqrt_mul hM.le,
        show sqrt M * sqrt S₂.card * (sqrt M * sqrt S₁.card) = (sqrt M * sqrt M) * sqrt S₂.card * sqrt S₁.card by ring,
        mul_self_sqrt hM.le]
    exact (hle1.trans_lt hstrict).trans_le (mul_le_mul_of_nonneg_left hcs (by positivity))
  have hsq12 : sqrt S₂.card * sqrt S₁.card ≤ 9 / 8 * α * B'.card := by
    have h1 : (S₂.card : ℝ) ≤ 9 / 8 * α * B'.card := by nlinarith only [hS₂hi, hαpos, hαle1, hB'pos]
    have h2 := mul_le_mul (sqrt_le_sqrt h1) (sqrt_le_sqrt hS₁hi) (sqrt_nonneg _) (sqrt_nonneg _)
    rwa [mul_self_sqrt (by positivity)] at h2
  have hlow : M * (1 / 4 * α ^ 3 * B'.card * B''.card) ≤
      ‖∑ r : ZMod M, fhat M (ind S₂) r * fhat M f₃ (-(2 * r)) * fhat M (ind S₁) r‖ := by
    rw [htri]; exact mul_le_mul_of_nonneg_left hTdiff hM.le
  have hup2 : (1 / 5 * α ^ 2 * B''.card) * (M * sqrt S₂.card * sqrt S₁.card) ≤
      M * (9 / 40 * α ^ 3 * B'.card * B''.card) := by
    have hMsq : M * sqrt S₂.card * sqrt S₁.card ≤ M * (9 / 8 * α * B'.card) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq12 hM.le
    have := mul_le_mul_of_nonneg_left hMsq (show 0 ≤ 1 / 5 * α ^ 2 * B''.card by positivity)
    linarith only [this]
  have hcmp : M * (1 / 4 * α ^ 3 * B'.card * B''.card) < M * (9 / 40 * α ^ 3 * B'.card * B''.card) :=
    hlow.trans_lt (hup.trans_le hup2)
  have hpos_f : 0 < M * (α ^ 3 * B'.card * B''.card) := by positivity
  linarith only [hcmp, hpos_f]

lemma fourier_to_increment {M : ℕ} [NeZero M] {D : ℕ} (hD : 1 ≤ D)
    {Γ At : Finset (ZMod M)} (hΓ : Γ.card < D) {ρ'' τ η₀ α : ℝ}
    (hρ''pos : 0 < ρ'') (hρ''le : ρ'' ≤ 1 / 2) (hη₀pos : 0 < η₀) (hη₀half : η₀ ≤ 1 / 2)
    (hτdef : τ = η₀ / (20 * D)) (hτle : τ ≤ 1 / 5120)
    (hαpos : 0 < α) (hαle1 : α ≤ 1) (hηle : η₀ ≤ α ^ 2 / 256)
    (hreg'' : IsReg M Γ ρ'' τ η₀) (hAtfree : Is3APFree At)
    (hS₃lo : (α - 3 * α ^ 2 / 256) * (bohr M Γ ρ'').card ≤ ((At ∩ bohr M Γ ρ'').card : ℝ))
    {r : ZMod M}
    (hr : 1 / 5 * α ^ 2 * (bohr M Γ ρ'').card ≤
      ‖fhat M (fun x ↦ (if x ∈ At ∩ bohr M Γ ρ'' then (1 : ℂ) else 0) -
        (α : ℂ) * (if x ∈ bohr M Γ ρ'' then 1 else 0)) r‖) :
    ∃ (Γ₁ : Finset (ZMod M)) (ρ₁ : ℝ) (A₁ : Finset (ZMod M)),
      Γ₁.card ≤ Γ.card + 1 ∧ τ / 2 * ρ'' ≤ ρ₁ ∧ ρ₁ ≤ τ * ρ'' ∧
      IsReg M Γ₁ ρ₁ τ η₀ ∧ A₁ ⊆ bohr M Γ₁ ρ₁ ∧ Is3APFree A₁ ∧
      α + α ^ 2 / 256 ≤ (A₁.card : ℝ) / (bohr M Γ₁ ρ₁).card := by
  set B'' := bohr M Γ ρ''; set S₃ := At ∩ B''
  have hB''pos : (0 : ℝ) < B''.card := by exact_mod_cast bohr_card_pos hρ''pos.le
  have hτpos : 0 < τ := by rw [hτdef]; positivity
  set Γ₁ := insert r Γ
  have hΓ₁card : Γ₁.card ≤ Γ.card + 1 := card_insert_le r Γ
  obtain ⟨ρ₁, hρ₁lo, hρ₁hi, hreg₁⟩ :=
    exists_regular_radius Γ₁ hD (by omega : Γ₁.card ≤ D) (show 0 < τ * ρ'' by positivity) hη₀pos hη₀half
  rw [← hτdef] at hreg₁
  have hρ₁pos : 0 < ρ₁ := lt_of_lt_of_le (by positivity) hρ₁lo
  set B₁ := bohr M Γ₁ ρ₁
  have hB₁pos : (0 : ℝ) < B₁.card := by exact_mod_cast bohr_card_pos hρ₁pos.le
  let f₃ : ZMod M → ℂ := fun x ↦ (if x ∈ S₃ then (1 : ℂ) else 0) - (α : ℂ) * (if x ∈ B'' then 1 else 0)
  let g₁ : ZMod M → ℂ := fun y ↦ if y ∈ B₁ then ((B₁.card : ℝ)⁻¹ : ℂ) else 0
  let h : ZMod M → ℝ := fun x ↦ (B₁.card : ℝ)⁻¹ * ∑ y ∈ B₁, ((if x - y ∈ S₃ then (1 : ℝ) else 0) - α * if x - y ∈ B'' then 1 else 0)
  have hhC (x : ZMod M) : (h x : ℂ) = ∑ y : ZMod M, f₃ (x - y) * g₁ y := by
    dsimp [h, g₁, f₃]; rw [Finset.mul_sum]; push_cast
    refine (sum_congr rfl fun y hy ↦ by
      simp only [hy, ↓reduceIte, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]; ring).trans
      (sum_subset (subset_univ B₁) fun y _ hy ↦ by simp [hy])
  have hfhat_g₁ : 1 / 2 ≤ ‖fhat M g₁ r‖ := by
    have h1 : ‖fhat M g₁ r - 1‖ ≤ 1 / 2 := by
      have hB₁C : (B₁.card : ℂ) ≠ 0 := by exact_mod_cast hB₁pos.ne'
      have hsum1 : (1 : ℂ) = ∑ _y ∈ B₁, ((B₁.card : ℝ)⁻¹ : ℂ) := by
        simp only [sum_const, nsmul_eq_mul, Complex.ofReal_natCast]
        exact (mul_inv_cancel₀ hB₁C).symm
      have hrew : fhat M g₁ r - 1 = ∑ y ∈ B₁, ((B₁.card : ℝ)⁻¹ : ℂ) * (echar M (-(r * y)) - 1) := by
        unfold fhat
        have hfg : ∑ y : ZMod M, g₁ y * echar M (-(r * y)) = ∑ y ∈ B₁, ((B₁.card : ℝ)⁻¹ : ℂ) * echar M (-(r * y)) := by
          symm; refine (sum_congr rfl fun y hy ↦ by simp [g₁, hy]).trans
            (sum_subset (subset_univ B₁) fun y _ hy ↦ by simp [g₁, hy])
        rw [hfg]; conv_lhs => rw [hsum1]
        rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ ↦ by ring
      rw [hrew]
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ (B₁.card : ℝ)⁻¹ * (1 / 2)) fun y hy ↦ ?_).trans (by simp [hB₁pos.ne']))
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_echar_sub_one_le _).trans ?_) (by positivity)
      rw [cnorm_neg]
      have hry : cnorm M (r * y) ≤ ρ₁ := mem_bohr.mp hy r (mem_insert_self r Γ)
      have hρ₁small : ρ₁ ≤ 1 / 16 := by nlinarith only [hρ₁hi, hτle, hρ''pos, hρ''le]
      nlinarith only [hry, hρ₁small, Real.pi_lt_four, Real.pi_pos]
    have htri := norm_sub_norm_le (1 : ℂ) (fhat M g₁ r)
    rw [norm_one, norm_sub_rev] at htri; linarith only [h1, htri]
  have hL1 : 1 / 10 * α ^ 2 * B''.card ≤ ∑ x : ZMod M, |h x| := by
    have h1 : ‖fhat M (fun x ↦ (h x : ℂ)) r‖ ≤ ∑ x : ZMod M, |h x| := by
      unfold fhat; refine (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ ?_)
      rw [norm_mul, norm_echar, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h2 : fhat M (fun x ↦ (h x : ℂ)) r = fhat M f₃ r * fhat M g₁ r := by
      simp_rw [hhC]; exact fhat_conv f₃ g₁ r
    rw [h2, norm_mul] at h1
    have hmul := mul_le_mul hr hfhat_g₁ (by norm_num) (norm_nonneg _)
    linarith only [hmul, h1]
  have hsum_h : -(3 * α ^ 2 / 256) * B''.card ≤ ∑ x : ZMod M, h x := by
    have htot_h : ∑ x : ZMod M, h x = (S₃.card : ℝ) - α * B''.card := by
      dsimp [h]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner (y : ZMod M) : ∑ x : ZMod M, ((if x - y ∈ S₃ then (1 : ℝ) else 0) - α * if x - y ∈ B'' then 1 else 0) =
          (S₃.card : ℝ) - α * B''.card := by
        rw [sum_sub_distrib, ← Finset.mul_sum]
        have hc (S : Finset (ZMod M)) : ∑ x : ZMod M, (if x - y ∈ S then (1 : ℝ) else 0) = S.card := by
          trans ∑ u : ZMod M, (if u ∈ S then (1 : ℝ) else 0)
          · exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
          · simp
        rw [hc S₃, hc B'']
      simp_rw [hinner]; rw [sum_const, nsmul_eq_mul]; field_simp [hB₁pos.ne']
    rw [htot_h]; linarith only [hS₃lo]
  have hB₁sub : B₁ ⊆ bohr M Γ ρ₁ := fun x hx ↦ mem_bohr.mpr fun γ hγ ↦ mem_bohr.mp hx γ (mem_insert_of_mem hγ)
  set B''p := bohr M Γ (ρ'' + ρ₁); set B''m := bohr M Γ (ρ'' - ρ₁)
  have hsupp (x : ZMod M) (hx : x ∉ B''p) : h x = 0 := by
    dsimp [h]; rw [sum_eq_zero fun y hy ↦ ?_, mul_zero]
    have hxy : x - y ∉ B'' := fun hmem ↦ hx (by
      have := add_mem_bohr hmem (hB₁sub hy); rwa [sub_add_cancel] at this)
    have hxy3 : x - y ∉ S₃ := fun hmem ↦ hxy (mem_inter.mp hmem).2
    simp [hxy, hxy3]
  have habs_le1 (x : ZMod M) : |h x| ≤ 1 := by
    dsimp [h]; rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun y _ ↦ ?_)) (by positivity)).trans (by simp [hB₁pos.ne'])
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hαpos, hαle1]
  have hbdry : ∑ x ∈ B''p \ B''m, (|h x| + h x) ≤ 2 * η₀ * B''.card := by
    calc ∑ x ∈ B''p \ B''m, (|h x| + h x)
        ≤ ∑ _x ∈ B''p \ B''m, (2 : ℝ) := sum_le_sum fun x _ ↦ by linarith only [habs_le1 x, le_abs_self (h x)]
      _ = 2 * ((B''p \ B''m).card : ℝ) := by simp [mul_comm]
      _ ≤ 2 * (η₀ * B''.card) := mul_le_mul_of_nonneg_left (isReg_diff_le hreg'' hη₀pos.le hρ₁pos.le hρ₁hi) (by norm_num)
      _ = 2 * η₀ * B''.card := by ring
  have hint_sum : 1 / 16 * α ^ 2 * B''m.card ≤ ∑ x ∈ B''m, (|h x| + h x) := by
    have hsplit : ∑ x : ZMod M, (|h x| + h x) =
        (∑ x ∈ B''m, (|h x| + h x)) + ∑ x ∈ B''p \ B''m, (|h x| + h x) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (bohr_mono (by linarith only [hρ₁pos]))]
      symm; refine sum_subset (subset_univ _) fun x _ hx ↦ by rw [hsupp x hx]; simp
    have htot : (1 / 10 - 3 / 256) * α ^ 2 * B''.card ≤ ∑ x : ZMod M, (|h x| + h x) := by
      rw [sum_add_distrib]; linarith only [hL1, hsum_h]
    have hmle : (B''m.card : ℝ) ≤ B''.card := by exact_mod_cast card_le_card (bohr_mono (by linarith only [hρ₁pos]))
    have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    nlinarith only [hsplit, htot, hbdry, hηle, hmle, hB''pos, hα2]
  have hx₁ : ∃ x₁ ∈ B''m, α ^ 2 / 32 ≤ h x₁ := by
    by_contra hc; push Not at hc
    have hne : B''m.Nonempty := Finset.card_pos.mp (bohr_card_pos (show 0 ≤ ρ'' - ρ₁ by nlinarith only [hρ₁hi, hτle, hρ''pos]))
    have hlt := sum_lt_sum_of_nonempty hne fun x hx ↦
      show |h x| + h x < 1 / 16 * α ^ 2 by
        rcases le_total 0 (h x) with h0 | h0
        · rw [abs_of_nonneg h0]; linarith only [hc x hx]
        · rw [abs_of_nonpos h0]; linarith only [show 0 < 1 / 16 * α ^ 2 by positivity]
    simp only [sum_const, nsmul_eq_mul] at hlt; linarith only [hlt, hint_sum]
  obtain ⟨x₁, hx₁m, hx₁h⟩ := hx₁
  have hsubB'' : ∀ y ∈ B₁, x₁ - y ∈ B'' := fun y hy ↦ by
    have := sub_mem_bohr hx₁m (hB₁sub hy); rwa [sub_add_cancel] at this
  have hheq : h x₁ = ((At ∩ B₁.image (x₁ + ·)).card : ℝ) / B₁.card - α := by
    dsimp [h]
    have hsum : ∑ y ∈ B₁, ((if x₁ - y ∈ S₃ then (1 : ℝ) else 0) - α * if x₁ - y ∈ B'' then 1 else 0) =
        ((At ∩ B₁.image (x₁ + ·)).card : ℝ) - α * B₁.card := by
      rw [sum_sub_distrib, ← Finset.mul_sum]
      have h2 : ∑ y ∈ B₁, (if x₁ - y ∈ B'' then (1 : ℝ) else 0) = B₁.card := by
        rw [sum_congr rfl fun y hy ↦ if_pos (hsubB'' y hy)]; simp
      have h1 : ∑ y ∈ B₁, (if x₁ - y ∈ S₃ then (1 : ℝ) else 0) = (At ∩ B₁.image (x₁ + ·)).card := by
        have hbi : (B₁.filter fun y ↦ x₁ - y ∈ S₃).image (fun y ↦ x₁ - y) = At ∩ B₁.image (x₁ + ·) := by
          ext z; simp only [mem_image, mem_filter, mem_inter]
          constructor
          · rintro ⟨y, ⟨hy, hz⟩, rfl⟩; exact ⟨(mem_inter.mp hz).1, -y, neg_mem_bohr hy, by ring⟩
          · rintro ⟨hz, y, hy, rfl⟩; exact ⟨-y, ⟨neg_mem_bohr hy, mem_inter.mpr ⟨by simpa using hz,
              by simpa using hsubB'' (-y) (neg_mem_bohr hy)⟩⟩, by ring⟩
        have hc := congrArg Finset.card hbi
        rw [card_image_of_injective _ (fun x y h ↦ by linear_combination -h), card_eq_sum_ones, sum_filter] at hc
        exact_mod_cast hc
      rw [h1, h2]
    rw [hsum]; field_simp [hB₁pos.ne']
  refine ⟨Γ₁, ρ₁, (At.image (· - x₁)) ∩ B₁, hΓ₁card, by linarith only [hρ₁lo], hρ₁hi, hreg₁,
    inter_subset_right, is3APFree_subset (is3APFree_sub_shift hAtfree x₁) inter_subset_left, ?_⟩
  rw [card_shift_inter]; linarith only [hx₁h, hheq, show 0 ≤ α ^ 2 by positivity]

lemma density_increment_step {M : ℕ} [NeZero M] (hodd : Odd M)
    {D : ℕ} (hD : 1 ≤ D) {α₀ : ℝ} (hα₀ : 0 < α₀) (hα₀le : α₀ ≤ 1)
    {Γ : Finset (ZMod M)} (hΓ : Γ.card < D) {ρ : ℝ} (hρ0 : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (hreg : IsReg M Γ ρ (α₀ ^ 2 / 256 / (20 * D)) (α₀ ^ 2 / 256))
    {A : Finset (ZMod M)} (hAsub : A ⊆ bohr M Γ ρ) (hAfree : Is3APFree A)
    (hα : α₀ ≤ (A.card : ℝ) / (bohr M Γ ρ).card)
    (hbig : ∀ Γ' : Finset (ZMod M), Γ'.card ≤ D → ∀ ρ' : ℝ,
      (α₀ ^ 2 / 256 / (20 * D)) / 4 * ρ ≤ ρ' → 4 / α₀ ^ 3 ≤ ((bohr M Γ' ρ').card : ℝ)) :
    let η₀ : ℝ := α₀ ^ 2 / 256
    let τ : ℝ := η₀ / (20 * D)
    ∃ (Γ₁ : Finset (ZMod M)) (ρ₁ : ℝ) (A₁ : Finset (ZMod M)),
      Γ₁.card ≤ Γ.card + 1 ∧ τ ^ 3 / 64 * ρ ≤ ρ₁ ∧ ρ₁ ≤ ρ ∧
      IsReg M Γ₁ ρ₁ τ η₀ ∧ A₁ ⊆ bohr M Γ₁ ρ₁ ∧ Is3APFree A₁ ∧
      (A.card : ℝ) / (bohr M Γ ρ).card + ((A.card : ℝ) / (bohr M Γ ρ).card) ^ 2 / 256 ≤
        (A₁.card : ℝ) / (bohr M Γ₁ ρ₁).card := by
  intro η₀ τ
  set B := bohr M Γ ρ
  set α : ℝ := (A.card : ℝ) / B.card
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast bohr_card_pos hρ0.le
  have hαle1 : α ≤ 1 := (div_le_one hBpos).mpr (by exact_mod_cast card_le_card hAsub)
  have hαpos : 0 < α := lt_of_lt_of_le hα₀ hα
  have hη₀pos : 0 < η₀ := by positivity
  have hη₀half : η₀ ≤ 1 / 2 := by dsimp [η₀]; nlinarith only [hα₀, hα₀le]
  have hτpos : 0 < τ := by positivity
  have hτle : τ ≤ 1 / 5120 := by
    dsimp [τ, η₀]; rw [div_le_iff₀ (by positivity)]
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    nlinarith only [hα₀, hα₀le, hD1]
  obtain ⟨ρ', hρ'lo, hρ'hi, hreg'⟩ :=
    exists_regular_radius Γ hD (by omega : Γ.card ≤ D) (show 0 < τ / 2 * ρ by positivity) hη₀pos hη₀half
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by positivity) hρ'lo
  have hρ'leρ : ρ' ≤ ρ := by nlinarith only [hρ'hi, hτle, hρ0]
  obtain ⟨ρ'', hρ''lo, hρ''hi, hreg''⟩ :=
    exists_regular_radius Γ hD (by omega : Γ.card ≤ D) (show 0 < τ / 4 * ρ' by positivity) hη₀pos hη₀half
  have hρ''pos : 0 < ρ'' := lt_of_lt_of_le (by positivity) hρ''lo
  have hρ''leρ' : ρ'' ≤ ρ' := by nlinarith only [hρ''hi, hτle, hρ'pos]
  set B' := bohr M Γ ρ'; set B'' := bohr M Γ ρ''
  have hB'pos : (0 : ℝ) < B'.card := by exact_mod_cast bohr_card_pos hρ'pos.le
  have hB''pos : (0 : ℝ) < B''.card := by exact_mod_cast bohr_card_pos hρ''pos.le
  by_cases hBrA : ∃ x₀ : ZMod M, α + α ^ 2 / 256 ≤ ((A ∩ B'.image (x₀ + ·)).card : ℝ) / B'.card
  · obtain ⟨x₀, hx₀⟩ := hBrA
    refine ⟨Γ, ρ', (A.image (· - x₀)) ∩ B', by omega, ?_, hρ'leρ, hreg', inter_subset_right,
      is3APFree_subset (is3APFree_sub_shift hAfree x₀) inter_subset_left, by rw [card_shift_inter]; exact hx₀⟩
    have hτsq : τ ^ 2 ≤ 1 := by nlinarith only [hτpos, hτle]
    have h1 : τ ^ 3 / 64 ≤ τ / 4 := by nlinarith only [hτpos, hτle, hτsq]
    nlinarith only [h1, hρ'lo, hρ0]
  push Not at hBrA
  by_cases hBrB : ∃ x₀ : ZMod M, α + α ^ 2 / 256 ≤ ((A ∩ B''.image (x₀ + ·)).card : ℝ) / B''.card
  · obtain ⟨x₀, hx₀⟩ := hBrB
    refine ⟨Γ, ρ'', (A.image (· - x₀)) ∩ B'', by omega, ?_, hρ''leρ'.trans hρ'leρ, hreg'', inter_subset_right,
      is3APFree_subset (is3APFree_sub_shift hAfree x₀) inter_subset_left, by rw [card_shift_inter]; exact hx₀⟩
    have h1 : τ ^ 3 / 64 ≤ τ ^ 2 / 32 := by nlinarith only [hτpos, hτle]
    calc τ ^ 3 / 64 * ρ ≤ (τ ^ 2 / 32) * ρ := mul_le_mul_of_nonneg_right h1 hρ0.le
      _ = (τ / 8) * (τ / 4 * ρ) := by ring
      _ ≤ (τ / 8) * ρ' := mul_le_mul_of_nonneg_left (by linarith only [hρ'lo]) (by positivity)
      _ ≤ ρ'' := by linarith only [hρ''lo]
  push Not at hBrB
  let inv2 : ZMod M := ((M + 1) / 2 : ℕ)
  let Γ2 := Γ.image (inv2 * ·)
  have hB2eq := bohr_image_two_mul hodd Γ ρ''
  have hB2card : (bohr M Γ2 ρ'').card = B''.card := hB2eq.2.2
  by_cases hBrC : ∃ x₀ : ZMod M, α + α ^ 2 / 256 ≤ ((A ∩ (bohr M Γ2 ρ'').image (x₀ + ·)).card : ℝ) / (bohr M Γ2 ρ'').card
  · obtain ⟨x₀, hx₀⟩ := hBrC
    have hreg2 : IsReg M Γ2 ρ'' τ η₀ := by
      unfold IsReg
      rw [(bohr_image_two_mul hodd Γ (ρ'' + τ * ρ'')).2.2, (bohr_image_two_mul hodd Γ (ρ'' - τ * ρ'')).2.2]
      exact hreg''
    refine ⟨Γ2, ρ'', (A.image (· - x₀)) ∩ bohr M Γ2 ρ'', hB2eq.2.1.trans (by omega), ?_, hρ''leρ'.trans hρ'leρ, hreg2,
      inter_subset_right, is3APFree_subset (is3APFree_sub_shift hAfree x₀) inter_subset_left, by rw [card_shift_inter]; exact hx₀⟩
    have h1 : τ ^ 3 / 64 ≤ τ ^ 2 / 32 := by nlinarith only [hτpos, hτle]
    calc τ ^ 3 / 64 * ρ ≤ (τ ^ 2 / 32) * ρ := mul_le_mul_of_nonneg_right h1 hρ0.le
      _ = (τ / 8) * (τ / 4 * ρ) := by ring
      _ ≤ (τ / 8) * ρ' := mul_le_mul_of_nonneg_left (by linarith only [hρ'lo]) (by positivity)
      _ ≤ ρ'' := by linarith only [hρ''lo]
  push Not at hBrC
  have hηle : η₀ ≤ α ^ 2 / 256 := by dsimp [η₀]; nlinarith only [hα₀, hα]
  obtain ⟨x₀, hx₀B', hx₀B''⟩ := find_good_center hρ0 hρ'pos hρ''pos
    (by nlinarith only [hρ'hi, hτpos, hρ0]) hρ''leρ' hη₀pos hηle hreg hAsub rfl hBrA hBrB
  set At := A.image (· - x₀)
  have hAtfree : Is3APFree At := is3APFree_sub_shift hAfree x₀
  have hshift_card (S : Finset (ZMod M)) (z : ZMod M) :
      (At ∩ S.image (z + ·)).card = (A ∩ S.image ((x₀ + z) + ·)).card := by
    rw [← card_image_of_injective (At ∩ S.image (z + ·)) (fun x y h ↦ add_left_cancel h : Function.Injective (x₀ + ·))]
    congr 1; ext w; simp only [At, mem_image, mem_inter]
    constructor
    · rintro ⟨u, ⟨⟨a, ha, rfl⟩, ⟨s, hs, hsu⟩⟩, rfl⟩
      exact ⟨by simpa using ha, s, hs, by linear_combination hsu⟩
    · rintro ⟨hw, s, hs, rfl⟩
      exact ⟨z + s, ⟨⟨x₀ + z + s, hw, by ring⟩, ⟨s, hs, rfl⟩⟩, by ring⟩
  have hB'big : 4 / α ^ 3 ≤ (B'.card : ℝ) :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hα₀.le hα 3)).trans
      (hbig Γ (by omega) ρ' (by linarith only [hρ'lo]))
  have hS₂lo : (α - 3 * α ^ 2 / 256) * B'.card ≤ ((At ∩ B').card : ℝ) := by
    rw [card_shift_inter]; exact (le_div_iff₀ hB'pos).mp hx₀B'
  have hS₂hi : ((At ∩ B').card : ℝ) ≤ (α + α ^ 2 / 256) * B'.card := by
    rw [card_shift_inter]; exact (div_le_iff₀ hB'pos).mp (hBrA x₀).le
  have hS₃lo : (α - 3 * α ^ 2 / 256) * B''.card ≤ ((At ∩ B'').card : ℝ) := by
    rw [card_shift_inter]; exact (le_div_iff₀ hB''pos).mp hx₀B''
  have hBrC' : ∀ z : ZMod M, ((At ∩ (bohr M Γ2 ρ'').image (z + ·)).card : ℝ) < (α + α ^ 2 / 256) * B''.card := fun z ↦ by
    have h2 := hBrC (x₀ + z)
    rwa [← hshift_card (bohr M Γ2 ρ'') z, hB2card, div_lt_iff₀ hB''pos] at h2
  obtain ⟨r, hr⟩ := find_large_fourier hodd hρ'pos hρ''pos
    (by nlinarith only [hρ''hi, hτpos, hρ'pos]) hη₀pos hαpos hαle1 hηle hreg' hAtfree hB'big hS₂lo hS₂hi hBrC'
  obtain ⟨Γ₁, ρ₁, A₁, hΓ₁, hρ₁lo, hρ₁hi, hreg₁, hA₁sub, hA₁free, hα₁⟩ :=
    fourier_to_increment hD hΓ hρ''pos ((hρ''leρ'.trans hρ'leρ).trans hρhalf) hη₀pos hη₀half rfl hτle
      hαpos hαle1 hηle hreg'' hAtfree hS₃lo hr
  refine ⟨Γ₁, ρ₁, A₁, hΓ₁, ?_, (show ρ₁ ≤ ρ'' by nlinarith only [hρ₁hi, hτle, hρ''pos]).trans (hρ''leρ'.trans hρ'leρ),
    hreg₁, hA₁sub, hA₁free, hα₁⟩
  calc τ ^ 3 / 64 * ρ = (τ / 2) * ((τ / 8) * (τ / 4 * ρ)) := by ring
    _ ≤ (τ / 2) * ((τ / 8) * ρ') := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hρ'lo]) (by positivity)) (by positivity)
    _ ≤ (τ / 2) * ρ'' := mul_le_mul_of_nonneg_left (by linarith only [hρ''lo]) (by positivity)
    _ ≤ ρ₁ := hρ₁lo

lemma roth_bohr_big {M : ℕ} [NeZero M] {D k : ℕ} {α₀ τ ρ₁ ρk : ℝ}
    (hDge : 1 ≤ D) (hk : k + 1 ≤ D - 1) (hτpos : 0 < τ) (hτle : τ ≤ 1 / 5120)
    (hρ₁lo : 1 / 8 ≤ ρ₁) (hρklo : (τ ^ 3 / 64) ^ k * ρ₁ ≤ ρk)
    (hbigM : (4 / α₀ ^ 3) * (128 / τ ^ 3) ^ (D * (D + 1)) ≤ M) :
    ∀ Γ' : Finset (ZMod M), Γ'.card ≤ D → ∀ ρ' : ℝ,
      τ / 4 * ρk ≤ ρ' → 4 / α₀ ^ 3 ≤ ((bohr M Γ' ρ').card : ℝ) := fun Γ' hΓ' ρ' hρ' ↦ by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hρkpos : 0 < ρk := lt_of_lt_of_le (mul_pos (pow_pos (div_pos (pow_pos hτpos 3) (by norm_num)) _) (by linarith only [hρ₁lo])) hρklo
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (mul_pos (div_pos hτpos (by norm_num)) hρkpos) hρ'
  have hinv_p : (τ ^ 3 / 128) ^ (D * (D + 1)) * (128 / τ ^ 3) ^ (D * (D + 1)) = 1 := by
    rw [← mul_pow, show τ ^ 3 / 128 * (128 / τ ^ 3) = 1 by field_simp [hτpos.ne'], one_pow]
  have hbase : 4 / α₀ ^ 3 ≤ (τ ^ 3 / 128) ^ (D * (D + 1)) * M := by
    calc 4 / α₀ ^ 3 = (τ ^ 3 / 128) ^ (D * (D + 1)) * ((4 / α₀ ^ 3) * (128 / τ ^ 3) ^ (D * (D + 1))) := by
          rw [← mul_assoc, mul_comm _ (4 / α₀ ^ 3), mul_assoc, hinv_p, mul_one]
      _ ≤ (τ ^ 3 / 128) ^ (D * (D + 1)) * M := mul_le_mul_of_nonneg_left hbigM (by positivity)
  have hτsq : τ ^ 2 ≤ 1 := by nlinarith only [hτpos, hτle]
  by_cases hhalf : ρ' ≤ 1 / 2
  · refine (hbase.trans ?_).trans (bohr_card_ge Γ' hρ'pos hhalf)
    have hρ'ge : (τ ^ 3 / 64) ^ (D + 1) ≤ ρ' := by
      have h1 : τ ^ 3 / 64 ≤ τ / 4 := by nlinarith only [hτpos, hτle, hτsq]
      have h2 : (τ ^ 3 / 64) ^ (D + 1) ≤ (τ ^ 3 / 64) ^ (k + 2) :=
        pow_le_pow_of_le_one (by positivity) (by nlinarith only [hτpos, hτle, hτsq]) (by omega)
      have h3 : τ ^ 3 / 64 ≤ ρ₁ := by nlinarith only [hτpos, hτle, hτsq, hρ₁lo]
      calc (τ ^ 3 / 64) ^ (D + 1) ≤ (τ ^ 3 / 64) ^ (k + 2) := h2
        _ = (τ ^ 3 / 64) * ((τ ^ 3 / 64) ^ k * (τ ^ 3 / 64)) := by rw [pow_succ, pow_succ]; ring
        _ ≤ (τ / 4) * ((τ ^ 3 / 64) ^ k * ρ₁) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by positivity)
        _ ≤ τ / 4 * ρk := mul_le_mul_of_nonneg_left hρklo (by positivity)
        _ ≤ ρ' := hρ'
    have hpow : (τ ^ 3 / 128) ^ (D * (D + 1)) ≤ (ρ' / 2) ^ Γ'.card := by
      have h1 : (τ ^ 3 / 128) ^ (D + 1) ≤ ρ' / 2 := by
        calc (τ ^ 3 / 128) ^ (D + 1) ≤ (τ ^ 3 / 64) ^ (D + 1) / 2 := by
              rw [show τ ^ 3 / 128 = (τ ^ 3 / 64) / 2 by ring, div_pow]
              apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
              have : (2 : ℝ) ^ 1 ≤ 2 ^ (D + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
              simpa using this
          _ ≤ ρ' / 2 := div_le_div_of_nonneg_right hρ'ge (by norm_num)
      have h2 : ((τ ^ 3 / 128) ^ (D + 1)) ^ D ≤ (ρ' / 2) ^ D := pow_le_pow_left₀ (by positivity) h1 D
      have h3 : (ρ' / 2) ^ D ≤ (ρ' / 2) ^ Γ'.card := pow_le_pow_of_le_one (by linarith only [hρ'pos]) (by linarith only [hhalf]) hΓ'
      rw [← pow_mul, mul_comm (D + 1) D] at h2; exact h2.trans h3
    exact mul_le_mul_of_nonneg_right hpow hMpos.le
  · push Not at hhalf
    have h1 : (τ ^ 3 / 128) ^ (D * (D + 1)) ≤ (1 / 2 / 2 : ℝ) ^ Γ'.card := by
      have hb : τ ^ 3 / 128 ≤ 1 / 4 := by nlinarith only [hτpos, hτle, hτsq]
      have ha : (τ ^ 3 / 128) ^ (D * (D + 1)) ≤ (1 / 4 : ℝ) ^ D := by
        calc (τ ^ 3 / 128) ^ (D * (D + 1)) ≤ (τ ^ 3 / 128) ^ D :=
              pow_le_pow_of_le_one (by positivity) (by linarith only [hb]) (Nat.le_mul_of_pos_right D (by omega))
          _ ≤ (1 / 4) ^ D := pow_le_pow_left₀ (by positivity) hb D
      exact ha.trans (by norm_num; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hΓ')
    exact ((hbase.trans (mul_le_mul_of_nonneg_right h1 hMpos.le)).trans
      (bohr_card_ge Γ' (by norm_num : (0 : ℝ) < 1 / 2) le_rfl)).trans
      (by exact_mod_cast card_le_card (bohr_mono hhalf.le))

lemma roth_M_bound {M : ℕ} [NeZero M] (hodd : Odd M) (A₀ : Finset (ZMod M))
    (hA₀free : Is3APFree A₀) (hA₀pos : 0 < A₀.card) (hα₀half : (A₀.card : ℝ) / M ≤ 1 / 2) :
    let α₀ : ℝ := (A₀.card : ℝ) / M
    let η₀ : ℝ := α₀ ^ 2 / 256
    let D : ℕ := ⌈512 / α₀⌉₊ + 2
    let τ : ℝ := η₀ / (20 * D)
    (M : ℝ) < (4 / α₀ ^ 3) * (128 / τ ^ 3) ^ (D * (D + 1)) := by
  intro α₀ η₀ D τ
  have hMpos : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hα₀pos : 0 < α₀ := div_pos (by exact_mod_cast hA₀pos) hMpos
  have hDge : 1 ≤ D := by omega
  have hη₀pos : 0 < η₀ := by positivity
  have hη₀half : η₀ ≤ 1 / 2 := by dsimp [η₀]; nlinarith only [hα₀pos, hα₀half]
  have hτpos : 0 < τ := by positivity
  have hτle : τ ≤ 1 / 5120 := by
    dsimp [τ, η₀]; rw [div_le_iff₀ (by positivity)]
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDge
    nlinarith only [hα₀pos, hα₀half, hD1]
  by_contra hbigM; push Not at hbigM
  obtain ⟨ρ₁, hρ₁lo, hρ₁hi, hreg₁⟩ :=
    exists_regular_radius ({1} : Finset (ZMod M)) hDge (by simp; omega) (by norm_num : (0 : ℝ) < 1 / 4) hη₀pos hη₀half
  have hρ₁pos : 0 < ρ₁ := by linarith only [hρ₁lo]
  set B₁ := bohr M {1} ρ₁
  have hB₁pos : (0 : ℝ) < B₁.card := by exact_mod_cast bohr_card_pos hρ₁pos.le
  have hinit_x : ∃ x₀ : ZMod M, α₀ ≤ ((A₀ ∩ B₁.image (x₀ + ·)).card : ℝ) / B₁.card := by
    have hsum : ∑ x : ZMod M, ((A₀ ∩ B₁.image (x + ·)).card : ℝ) = A₀.card * B₁.card := by
      have hnat : ∑ x : ZMod M, (A₀ ∩ B₁.image (x + ·)).card = A₀.card * B₁.card := by
        simp_rw [card_inter_shift]; rw [Finset.sum_comm]
        trans ∑ _a ∈ A₀, B₁.card
        · refine sum_congr rfl fun a _ ↦ ?_
          trans ∑ u : ZMod M, if u ∈ B₁ then 1 else 0
          · exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun _ ↦ rfl
          · simp
        · simp
      exact_mod_cast hnat
    by_contra h; push Not at h
    have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := ZMod M)) fun x _ ↦ (div_lt_iff₀ hB₁pos).mp (h x)
    rw [hsum, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hlt
    have : (M : ℝ) * (α₀ * B₁.card) = A₀.card * B₁.card := by dsimp [α₀]; field_simp [hMpos.ne']
    linarith only [hlt, this]
  obtain ⟨x₀, hx₀⟩ := hinit_x
  have hstep_ind : ∀ k : ℕ, k ≤ D - 1 → ∃ (Γk : Finset (ZMod M)) (ρk : ℝ) (Ak : Finset (ZMod M)),
      Γk.card ≤ k + 1 ∧ (τ ^ 3 / 64) ^ k * ρ₁ ≤ ρk ∧ ρk ≤ 1 / 2 ∧
      IsReg M Γk ρk τ η₀ ∧ Ak ⊆ bohr M Γk ρk ∧ Is3APFree Ak ∧
      α₀ ≤ (Ak.card : ℝ) / (bohr M Γk ρk).card ∧
      1 / ((Ak.card : ℝ) / (bohr M Γk ρk).card) ≤ 1 / α₀ - (k : ℝ) / 512 := fun k hk ↦ by
    induction k with
    | zero =>
      refine ⟨{1}, ρ₁, (A₀.image (· - x₀)) ∩ B₁, by simp, by simp, by linarith only [hρ₁hi], hreg₁, inter_subset_right,
        is3APFree_subset (is3APFree_sub_shift hA₀free x₀) inter_subset_left, ?_, ?_⟩
      · rw [card_shift_inter]; exact hx₀
      · rw [card_shift_inter, Nat.cast_zero, zero_div, sub_zero]; exact one_div_le_one_div_of_le hα₀pos hx₀
    | succ k ih =>
      obtain ⟨Γk, ρk, Ak, hΓk, hρklo, hρkhi, hregk, hAksub, hAkfree, hαk, hinvk⟩ := ih (by omega)
      have hρkpos : 0 < ρk := lt_of_lt_of_le (mul_pos (pow_pos (div_pos (pow_pos hτpos 3) (by norm_num)) _) hρ₁pos) hρklo
      have hbig := roth_bohr_big hDge hk hτpos hτle (by linarith only [hρ₁lo]) hρklo hbigM
      obtain ⟨Γn, ρn, An, hΓn, hρnlo, hρnhi, hregn, hAnsub, hAnfree, hαn⟩ :=
        density_increment_step hodd hDge hα₀pos (by linarith only [hα₀half]) (by omega) hρkpos hρkhi hregk hAksub hAkfree hαk hbig
      set αk := (Ak.card : ℝ) / (bohr M Γk ρk).card
      set αn := (An.card : ℝ) / (bohr M Γn ρn).card
      have hαkp : 0 < αk := lt_of_lt_of_le hα₀pos hαk
      have hαkle1 : αk ≤ 1 := (div_le_one (by exact_mod_cast bohr_card_pos hρkpos.le)).mpr (by exact_mod_cast card_le_card hAksub)
      have hstep_inv : 1 / αn ≤ 1 / αk - 1 / 512 := by
        have h1 : 1 / αn ≤ 1 / (αk + αk ^ 2 / 256) := one_div_le_one_div_of_le (by positivity) hαn
        have h2 : 1 / (αk + αk ^ 2 / 256) ≤ 1 / αk - 1 / 512 := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 / αk - 1 / 512) * (αk + αk ^ 2 / 256) = 1 + αk / 512 - αk ^ 2 / 131072 := by field_simp [hαkp.ne']; ring
          rw [this]; nlinarith only [hαkp, hαkle1]
        exact h1.trans h2
      refine ⟨Γn, ρn, An, by omega, ?_, hρnhi.trans hρkhi, hregn, hAnsub, hAnfree, by nlinarith only [hαk, hαn, hαkp], ?_⟩
      · rw [pow_succ]; calc (τ ^ 3 / 64) ^ k * (τ ^ 3 / 64) * ρ₁ = (τ ^ 3 / 64) * ((τ ^ 3 / 64) ^ k * ρ₁) := by ring
          _ ≤ (τ ^ 3 / 64) * ρk := mul_le_mul_of_nonneg_left hρklo (by positivity)
          _ ≤ ρn := hρnlo
      · change 1 / αn ≤ 1 / α₀ - ((k + 1 : ℕ) : ℝ) / 512
        change 1 / αk ≤ 1 / α₀ - (k : ℝ) / 512 at hinvk
        push_cast; linarith only [hinvk, hstep_inv]
  obtain ⟨Γf, ρf, Af, _, hρflo, _, _, hAfsub, _, hαf, hinvf⟩ := hstep_ind (D - 1) le_rfl
  have hρfpos : 0 < ρf := lt_of_lt_of_le (mul_pos (pow_pos (div_pos (pow_pos hτpos 3) (by norm_num)) _) hρ₁pos) hρflo
  have hαfle1 : (Af.card : ℝ) / (bohr M Γf ρf).card ≤ 1 :=
    (div_le_one (by exact_mod_cast bohr_card_pos hρfpos.le)).mpr (by exact_mod_cast card_le_card hAfsub)
  have h1le : 1 ≤ 1 / ((Af.card : ℝ) / (bohr M Γf ρf).card) := (le_div_iff₀ (lt_of_lt_of_le hα₀pos hαf)).mpr (by linarith only [hαfle1])
  have hD1 : 512 / α₀ < (D - 1 : ℕ) := by
    have hceil : 512 / α₀ ≤ (⌈512 / α₀⌉₊ : ℝ) := Nat.le_ceil _
    have : (D - 1 : ℕ) = ⌈512 / α₀⌉₊ + 1 := rfl
    rw [this]; push_cast; linarith only [hceil]
  have h512 : 512 / α₀ = 512 * (1 / α₀) := by ring
  linarith only [h1le, hinvf, hD1, h512]

lemma roth_polylog : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (B : Finset ℕ), B ⊆ range N →
    ThreeAPFree (B : Set ℕ) → (B.card : ℝ) * (Real.log (4 * (N : ℝ))) ^ (1 / 3 : ℝ) ≤ C * N := by
  refine ⟨12000, by norm_num, fun N B hB hfree ↦ ?_⟩
  by_cases hN2 : N < 2
  · interval_cases N
    · simp [subset_empty.mp (by simpa using hB)]
    · have hle : (B.card : ℝ) ≤ 1 := by exact_mod_cast (card_le_card hB).trans (by simp)
      have hl : Real.log (4 * (1 : ℝ)) ≤ 12000 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 * 1); linarith
      have hl0 : 0 ≤ Real.log (4 * (1 : ℝ)) := log_nonneg (by norm_num)
      have hrp : (Real.log (4 * (1 : ℝ))) ^ (1 / 3 : ℝ) ≤ 12000 := by
        calc (Real.log (4 * (1 : ℝ))) ^ (1 / 3 : ℝ) ≤ (12000 : ℝ) ^ (1 / 3 : ℝ) := rpow_le_rpow hl0 hl (by norm_num)
          _ ≤ (12000 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 12000 := rpow_one _
      nlinarith [rpow_nonneg hl0 (1 / 3 : ℝ)]
  by_cases hB0 : B.card = 0
  · rw [hB0, Nat.cast_zero, zero_mul]; positivity
  have hNge : 2 ≤ N := by omega
  let M : ℕ := 2 * N + 1
  have : NeZero M := ⟨by omega⟩
  have hodd : Odd M := ⟨N, rfl⟩
  have hMR : (5 : ℝ) ≤ M := by exact_mod_cast (show 5 ≤ M by omega)
  let A₀ : Finset (ZMod M) := B.image Nat.cast
  have hA₀card : A₀.card = B.card := card_image_of_injOn fun a ha b hb hab ↦ by
    have ha' : a < M := (mem_range.mp (hB ha)).trans (by omega)
    have hb' : b < M := (mem_range.mp (hB hb)).trans (by omega)
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
  have hA₀free : Is3APFree A₀ := fun a ha b hb c hc heq ↦ by
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    have haN := mem_range.mp (hB ha'); have hbN := mem_range.mp (hB hb'); have hcN := mem_range.mp (hB hc')
    have h1 : ((a' + c' : ℕ) : ZMod M) = ((2 * b' : ℕ) : ZMod M) := by simpa [Nat.cast_add, Nat.cast_mul] using heq
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    rw [hfree ha' hb' hc' (by omega)]
  set α₀ : ℝ := (B.card : ℝ) / M
  have hα₀pos : 0 < α₀ := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hB0) (by linarith)
  have hα₀half : α₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; have hBN : (B.card : ℝ) ≤ N := by exact_mod_cast (card_le_card hB).trans (by simp)
    have : (M : ℝ) = 2 * N + 1 := by exact_mod_cast rfl
    linarith
  let η₀ : ℝ := α₀ ^ 2 / 256
  let D : ℕ := ⌈512 / α₀⌉₊ + 2
  have hDge : 1 ≤ D := by omega
  let τ : ℝ := η₀ / (20 * D)
  have hη₀pos : 0 < η₀ := by positivity
  have hτpos : 0 < τ := by positivity
  have hτle : τ ≤ 1 / 5120 := by
    dsimp [τ, η₀]; rw [div_le_iff₀ (by positivity)]
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDge
    nlinarith only [hα₀pos, hα₀half, hD1]
  have hMlt : (M : ℝ) < (4 / α₀ ^ 3) * (128 / τ ^ 3) ^ (D * (D + 1)) := by
    have hbnd := roth_M_bound hodd A₀ hA₀free (by omega) (by simpa [hA₀card] using hα₀half)
    simpa only [hA₀card] using hbnd
  -- Take logarithms to get α₀^3 * log M ≤ 3 * 10^9
  have hinvα : (2 : ℝ) ≤ 1 / α₀ := (le_div_iff₀ hα₀pos).mpr (by linarith only [hα₀half])
  have hDle : (D : ℝ) ≤ 515 / α₀ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 512 / α₀)
    have hsplit : 515 / α₀ = 512 / α₀ + 3 * (1 / α₀) := by ring
    dsimp [D]; push_cast; linarith only [hlt, hinvα, hsplit]
  have hD1le : (D : ℝ) + 1 ≤ 516 / α₀ := by
    have hsplit : 516 / α₀ = 515 / α₀ + 1 / α₀ := by ring
    linarith only [hDle, hinvα, hsplit]
  have hlog_le (y : ℝ) (hy : 0 < y) : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy).trans (by linarith)
  have hlogM : Real.log M ≤ 3 * 10 ^ 9 / α₀ ^ 3 := by
    have hl := log_le_log (by linarith) hMlt.le
    rw [log_mul (by positivity) (by positivity), log_pow] at hl
    have h1 : Real.log (4 / α₀ ^ 3) ≤ 6 / α₀ := by
      have hle : 4 / α₀ ^ 3 ≤ (2 / α₀) ^ 3 := by
        rw [div_pow (2 : ℝ) α₀ 3]; exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hα₀pos.le 3)
      calc Real.log (4 / α₀ ^ 3) ≤ Real.log ((2 / α₀) ^ 3) := log_le_log (by positivity) hle
        _ = 3 * Real.log (2 / α₀) := by rw [log_pow]; ring
        _ ≤ 3 * (2 / α₀) := mul_le_mul_of_nonneg_left (hlog_le _ (by positivity)) (by norm_num)
        _ = 6 / α₀ := by ring
    have h2 : Real.log (128 / τ ^ 3) ≤ 9000 / α₀ := by
      have hτinv : 1 / τ ≤ 3 * 10 ^ 6 / α₀ ^ 3 := by
        have hDα : (D : ℝ) * α₀ ≤ 515 := by
          have := mul_le_mul_of_nonneg_right hDle hα₀pos.le; rwa [div_mul_cancel₀ _ hα₀pos.ne'] at this
        rw [div_le_div_iff₀ hτpos (pow_pos hα₀pos 3)]
        dsimp [τ, η₀]
        have hmul : 3 * 10 ^ 6 * (α₀ ^ 2 / 256 / (20 * (D : ℝ))) = (3 * 10 ^ 6 * α₀ ^ 2) / (5120 * D) := by ring
        rw [hmul, le_div_iff₀ (by positivity)]
        have hα2 : 0 ≤ α₀ ^ 2 := sq_nonneg α₀
        have hstep : 1 * α₀ ^ 3 * (5120 * (D : ℝ)) = 5120 * ((D : ℝ) * α₀) * α₀ ^ 2 := by ring
        nlinarith only [hDα, hα2, hstep]
      have hle : 128 / τ ^ 3 ≤ (1000 / α₀) ^ 9 := by
        calc 128 / τ ^ 3 = 128 * (1 / τ) ^ 3 := by rw [one_div, inv_pow, div_eq_mul_inv]
          _ ≤ 128 * (3 * 10 ^ 6 / α₀ ^ 3) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hτinv 3) (by norm_num)
          _ = (128 * (3 * 10 ^ 6) ^ 3) / α₀ ^ 9 := by rw [div_pow, ← pow_mul]; ring
          _ ≤ 1000 ^ 9 / α₀ ^ 9 := div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hα₀pos.le 9)
          _ = (1000 / α₀) ^ 9 := (div_pow (1000 : ℝ) α₀ 9).symm
      calc Real.log (128 / τ ^ 3) ≤ Real.log ((1000 / α₀) ^ 9) := log_le_log (by positivity) hle
        _ = 9 * Real.log (1000 / α₀) := by rw [log_pow]; ring
        _ ≤ 9 * (1000 / α₀) := mul_le_mul_of_nonneg_left (hlog_le _ (by positivity)) (by norm_num)
        _ = 9000 / α₀ := by ring
    have hDD : ((D * (D + 1) : ℕ) : ℝ) ≤ (515 * 516) / α₀ ^ 2 := by
      push_cast
      calc (D : ℝ) * (D + 1) ≤ (515 / α₀) * (516 / α₀) := mul_le_mul hDle hD1le (by positivity) (by positivity)
        _ = (515 * 516) / α₀ ^ 2 := by ring
    have h3 : ((D * (D + 1) : ℕ) : ℝ) * Real.log (128 / τ ^ 3) ≤ (515 * 516 * 9000) / α₀ ^ 3 := by
      calc ((D * (D + 1) : ℕ) : ℝ) * Real.log (128 / τ ^ 3)
          ≤ ((515 * 516) / α₀ ^ 2) * (9000 / α₀) := mul_le_mul hDD h2 (log_nonneg (by
            have hτsq : τ ^ 2 ≤ 1 := by nlinarith only [hτpos, hτle]
            exact (le_div_iff₀ (pow_pos hτpos 3)).mpr (by nlinarith only [hτpos, hτle, hτsq]))) (by positivity)
        _ = (515 * 516 * 9000) / α₀ ^ 3 := by ring
    have h4 : 6 / α₀ ≤ 6 / α₀ ^ 3 := by
      rw [div_le_div_iff₀ hα₀pos (pow_pos hα₀pos 3)]; nlinarith only [hα₀pos, hα₀half, sq_nonneg α₀]
    have h5 : (6 + 515 * 516 * 9000 : ℝ) / α₀ ^ 3 ≤ 3 * 10 ^ 9 / α₀ ^ 3 :=
      div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hα₀pos.le 3)
    rw [add_div] at h5
    linarith only [hl, h1, h3, h4, h5]
  have hlogM_pos : 0 < Real.log M := log_pos (by linarith)
  have hαlog : α₀ * (Real.log M) ^ (1 / 3 : ℝ) ≤ 2000 := by
    have hcube : (α₀ * (Real.log M) ^ (1 / 3 : ℝ)) ^ 3 ≤ 2000 ^ 3 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hlogM_pos.le]; norm_num
      have h1 := (le_div_iff₀ (pow_pos hα₀pos 3)).mp hlogM
      linarith only [h1]
    by_contra hc; push Not at hc
    have : (2000 : ℝ) ^ 3 < (α₀ * (Real.log M) ^ (1 / 3 : ℝ)) ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    linarith only [hcube, this]
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hNge
  have h4N : Real.log (4 * (N : ℝ)) ≤ 2 * Real.log M := by
    have hle : 4 * (N : ℝ) ≤ (M : ℝ) ^ 2 := by
      have : (M : ℝ) = 2 * N + 1 := by exact_mod_cast rfl
      nlinarith only [this, hNR]
    calc Real.log (4 * (N : ℝ)) ≤ Real.log ((M : ℝ) ^ 2) := log_le_log (by positivity) hle
      _ = 2 * Real.log M := by rw [log_pow]; ring
  have hM3N : (M : ℝ) ≤ 3 * N := by
    have : (M : ℝ) = 2 * N + 1 := by exact_mod_cast rfl
    linarith only [this, hNR]
  have h2rp : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := rpow_one 2
  have hrp : (Real.log (4 * (N : ℝ))) ^ (1 / 3 : ℝ) ≤ 2 * (Real.log M) ^ (1 / 3 : ℝ) := by
    have h4Npos : 0 ≤ Real.log (4 * (N : ℝ)) := log_nonneg (by linarith only [hNR])
    calc (Real.log (4 * (N : ℝ))) ^ (1 / 3 : ℝ) ≤ (2 * Real.log M) ^ (1 / 3 : ℝ) := rpow_le_rpow h4Npos h4N (by norm_num)
      _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (Real.log M) ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hlogM_pos.le
      _ ≤ 2 * (Real.log M) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right h2rp (rpow_nonneg hlogM_pos.le _)
  have hBcard : (B.card : ℝ) = α₀ * M := by dsimp [α₀]; field_simp [show (M : ℝ) ≠ 0 by linarith only [hMR]]
  calc (B.card : ℝ) * (Real.log (4 * (N : ℝ))) ^ (1 / 3 : ℝ)
      ≤ (α₀ * M) * (2 * (Real.log M) ^ (1 / 3 : ℝ)) := by rw [hBcard]; exact mul_le_mul_of_nonneg_left hrp (mul_nonneg hα₀pos.le (by linarith only [hMR]))
    _ = 2 * M * (α₀ * (Real.log M) ^ (1 / 3 : ℝ)) := by ring
    _ ≤ 2 * (3 * N) * 2000 := mul_le_mul (by linarith only [hM3N]) hαlog (mul_nonneg hα₀pos.le (rpow_nonneg hlogM_pos.le _)) (by linarith only [hNR])
    _ = 12000 * N := by ring

end DensityIncrement
end BourgainRoth

namespace Model657
open Finset Set MeasureTheory
open scoped Pointwise Classical

lemma avoid (D : Finset ℝ) : ∃ t : ℝ, ∀ d ∈ D, d ≠ 0 → ∀ z : ℤ,
    2 ≤ |((16 * (D.card + 1) : ℕ) : ℝ) * (t * d - z)| := by
  let N : ℝ := ((16 * (D.card + 1) : ℕ) : ℝ)
  let ε : ℝ := 2 / N
  let T : ℝ := 1 + ∑ d ∈ D, 2 / |d|
  have hN : 0 < N := by dsimp [N]; positivity
  have eps : 0 < ε := div_pos (by norm_num) hN
  have hT : 0 < T := by dsimp [T]; positivity
  have large {d} (hd : d ∈ D) (ne : d ≠ 0) : 2 ≤ T * |d| := by
    have hs := single_le_sum (f := fun x : ℝ ↦ 2 / |x|) (fun _ _ ↦ by positivity) hd
    exact (div_le_iff₀ (abs_pos.mpr ne)).1 (hs.trans (by dsimp [T]; linarith))
  let J (d : ℝ) := ⌊T * |d|⌋₊ + 2
  let I (d : ℝ) (j : ℕ) := Icc (((j : ℝ) - ε) / |d|) (((j : ℝ) + ε) / |d|)
  let Bad (d : ℝ) := ⋃ j ∈ range (J d), I d j
  let U := ⋃ d ∈ D.erase 0, Bad d
  have size {d} (hd : d ∈ D.erase 0) : volume.real (Bad d) ≤ 4 * ε * T := by
    obtain ⟨ne, mem⟩ := mem_erase.mp hd
    have dp := abs_pos.mpr ne
    have hj : (J d : ℝ) ≤ 2 * (T * |d|) := by
      dsimp [J]; push_cast; linarith [Nat.floor_le (mul_nonneg hT.le dp.le), large mem ne]
    have vol (j : ℕ) : volume.real (I d j) = 2 * ε / |d| := by
      dsimp [I]; rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) dp.le)]; ring
    calc volume.real (Bad d) ≤ ∑ j ∈ range (J d), volume.real (I d j) := measureReal_biUnion_finset_le ..
      _ = (J d : ℝ) * (2 * ε / |d|) := by simp [vol]
      _ ≤ (2 * (T * |d|)) * (2 * ε / |d|) := mul_le_mul_of_nonneg_right hj (by positivity)
      _ = 4 * ε * T := by field_simp; ring
  have total : volume.real U < T := by
    calc volume.real U ≤ ∑ d ∈ D.erase 0, volume.real (Bad d) := measureReal_biUnion_finset_le ..
      _ ≤ ∑ _d ∈ D.erase 0, 4 * ε * T := sum_le_sum fun _ h ↦ size h
      _ ≤ (D.card : ℝ) * (4 * ε * T) := by simp only [sum_const, nsmul_eq_mul]; gcongr; exact erase_subset _ _
      _ < T := by
          dsimp [ε, N]; push_cast; field_simp
          nlinarith [hT, mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card) hT.le]
  have comp : IsCompact U := (D.erase 0).isCompact_biUnion fun d _ ↦
    (range (J d)).isCompact_biUnion fun _ _ ↦ isCompact_Icc
  obtain ⟨t, ta, tout⟩ : ∃ t ∈ Icc 0 T, t ∉ U := by
    by_contra! h
    have vv := measureReal_mono (μ := volume) (s₁ := Icc 0 T) (s₂ := U) (fun t ht ↦ h t ht) comp.measure_lt_top.ne
    rw [Real.volume_real_Icc_of_le hT.le, sub_zero] at vv
    exact (not_lt_of_ge vv) total
  refine ⟨t, fun d hd ne z ↦ ?_⟩
  by_contra! h
  change |N * (t * d - z)| < 2 at h
  rw [abs_mul, abs_of_pos hN, mul_comm] at h
  have near : |t * d - z| < ε := (lt_div_iff₀ hN).2 h
  have near' := (abs_abs_sub_abs_le_abs_sub (t * d) (z : ℝ)).trans_lt near
  have zn : (z.natAbs : ℝ) = |(z : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [abs_mul, abs_of_nonneg ta.1, ← zn] at near'
  obtain ⟨lo, hi⟩ := abs_lt.mp near'
  have dp := abs_pos.mpr ne
  have hε1 : ε < 1 := by
    dsimp [ε]; rw [div_lt_one hN]; dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) D.card]
  have index : z.natAbs < J d := by
    have htd := mul_le_mul_of_nonneg_right ta.2 dp.le
    apply (Nat.cast_lt (α := ℝ)).mp; dsimp [J]; push_cast; linarith [Nat.lt_floor_add_one (T * |d|)]
  apply tout; simp only [U, Bad, Set.mem_iUnion, exists_prop]
  exact ⟨d, mem_erase.mpr ⟨ne, hd⟩, z.natAbs, mem_range.mpr index,
    (div_le_iff₀ dp).2 (by linarith), (le_div_iff₀ dp).2 (by linarith)⟩

lemma build :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℝ) (K : ℝ), 1 ≤ K → 0 < A.card →
      ((A - A).card : ℝ) ≤ K * A.card →
      ∃ (N : ℕ) (B : Finset ℕ) (g : ℕ → ℝ), B ⊆ range N ∧ A.card ≤ 4 * B.card ∧
        (N : ℝ) ≤ C * K ^ 8 * A.card ∧ Set.MapsTo g (B : Set ℕ) (A : Set ℝ) ∧
        Set.InjOn g (B : Set ℕ) ∧
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = b + b → g a + g c = g b + g b) := by
  refine ⟨32, by norm_num, fun A K hK hA hd ↦ ?_⟩
  let D := (A + A) - (A + A)
  let N := 16 * (D.card + 1)
  have npos : 0 < N := by dsimp [N]; omega
  obtain ⟨t, ht⟩ := avoid D
  let f (x : ℝ) : ℕ := ⌊(N : ℝ) * Int.fract (t * x)⌋₊
  have err (x : ℝ) : (f x : ℝ) ≤ (N : ℝ) * (t * x - (⌊t * x⌋ : ℤ)) ∧ (N : ℝ) * (t * x - (⌊t * x⌋ : ℤ)) < (f x : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have reflect {a b c d : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd' : d ∈ A) (eq : f a + f b = f c + f d) : a + b = c + d := by
    by_contra ne
    have hm : (a + b) - (c + d) ∈ D := sub_mem_sub (add_mem_add ha hb) (add_mem_add hc hd')
    have h := ht _ hm (sub_ne_zero.mpr ne) (⌊t * a⌋ + ⌊t * b⌋ - (⌊t * c⌋ + ⌊t * d⌋))
    change 2 ≤ |(N : ℝ) * _| at h; push_cast at h
    have heq : (f a : ℝ) + f b = (f c : ℝ) + f d := by exact_mod_cast eq
    exact (not_lt_of_ge h) (abs_lt.mpr ⟨by nlinarith [(err a).1, (err a).2, (err b).1, (err b).2, (err c).1, (err c).2, (err d).1, (err d).2],
      by nlinarith [(err a).1, (err a).2, (err b).1, (err b).2, (err c).1, (err c).2, (err d).1, (err d).2]⟩)
  have inj : Set.InjOn f (A : Set ℝ) := fun a ha b hb eq ↦
    add_right_cancel (reflect ha ha hb ha (congrArg (· + f a) eq))
  let B := A.image f
  let g := Function.invFunOn f (A : Set ℝ)
  have right {b} (hb : b ∈ B) : g b ∈ A ∧ f (g b) = b := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; dsimp [g]; rw [inj.leftInvOn_invFunOn ha]; exact ⟨ha, rfl⟩
  have size : (D.card : ℝ) ≤ K ^ 4 * A.card := by
    have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub (card_pos.mp hA) A 2 2
    have h' : (D.card : ℝ) ≤ (((A - A).card : ℝ) / A.card) ^ 4 * A.card := by
      dsimp [D]; simpa only [two_nsmul, NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div] using
        (NNRat.cast_le (K := ℝ)).mpr h
    exact h'.trans (by gcongr; exact (div_le_iff₀ (by exact_mod_cast hA)).mpr hd)
  refine ⟨N, B, g, ?_, ?_, ?_, fun _ hb ↦ (right hb).1, ?_, ?_⟩
  · intro b hb; obtain ⟨a, _, rfl⟩ := mem_image.mp hb
    exact mem_range.mpr ((Nat.floor_lt' npos.ne').2 (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (t * a)) (by exact_mod_cast npos : 0 < (N : ℝ))))
  · rw [show B.card = A.card from card_image_of_injOn inj]; omega
  · have h4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
    have h8 : K ^ 4 ≤ K ^ 8 := pow_le_pow_right₀ hK (by norm_num)
    have ha : 1 ≤ (A.card : ℝ) := by exact_mod_cast hA
    have s1 := one_le_mul_of_one_le_of_one_le h4 ha
    have s2 := mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg A.card)
    dsimp [N]; push_cast; nlinarith only [size, s1, s2]
  · intro b hb c hc eq; rw [← (right hb).2, ← (right hc).2, eq]
  · intro a ha b hb c hc eq
    exact reflect (right ha).1 (right hc).1 (right hb).1 (right hb).1 (by simpa only [(right ha).2, (right hb).2, (right hc).2] using eq)

end Model657

section
open Finset Filter
open scoped Pointwise Classical

theorem OMA_Erdos657.dim_one_lower : type_of% @Erdos657.erdos_657.variants.dim_one_lower := by
  obtain ⟨C, hC, hmodel⟩ := Model657.build
  obtain ⟨T, hT, hroth⟩ := BourgainRoth.roth_polylog
  let e : ℝ := 1 / 48
  have he : 0 < e := by norm_num [e]
  refine ⟨e, he, ?_⟩
  have hg : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hg.eventually_gt_atTop (1 + 4 * T * C * 3 ^ 8), eventually_ge_atTop 2] with n hn hn2
  intro A hA hiso
  let L := (Real.log (n : ℝ)) ^ e
  have hn' : 0 < (n : ℝ) := by positivity
  have hL : 1 ≤ L := by change 1 + 4 * T * C * 3 ^ 8 < L at hn; linarith [show 0 < 4 * T * C * 3 ^ 8 by positivity]
  have hp : L ^ 16 = (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) := by
    dsimp [L]
    rw [← Real.rpow_mul_natCast (Real.log_nonneg (x := (n : ℝ)) (by exact_mod_cast (show 1 ≤ n by omega)))]
    norm_num [e]
  by_contra! small
  have hdiffs : (A - A).card ≤ 2 * (distinctDistances A + 1) := by
    let D := insert 0 (distanceSet A)
    let signed : Bool × ℝ → ℝ := fun v ↦ if v.1 then v.2 else -v.2
    have hs : A - A ⊆ (univ ×ˢ D).image signed := fun t ht ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp ht
      have hab : |x - y| ∈ D := by
        by_cases he : x = y
        · simp [D, he]
        · exact mem_insert_of_mem (mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, he⟩, Real.dist_eq ..⟩)
      rcases le_total y x with h | h
      · exact mem_image.mpr ⟨(true, |x - y|), mem_product.mpr ⟨mem_univ _, hab⟩, by simp [signed, abs_of_nonneg (sub_nonneg.mpr h)]⟩
      · exact mem_image.mpr ⟨(false, |x - y|), mem_product.mpr ⟨mem_univ _, hab⟩, by simp [signed, abs_of_nonpos (sub_nonpos.mpr h)]⟩
    exact ((card_le_card hs).trans card_image_le).trans (by simp [D]; exact card_insert_le 0 (distanceSet A))
  have hD : ((A - A).card : ℝ) ≤ 3 * L * A.card := by
    have hd : ((A - A).card : ℝ) ≤ 2 * ((distinctDistances A : ℝ) + 1) := by exact_mod_cast hdiffs
    rw [hA]; change (distinctDistances A : ℝ) < (n : ℝ) * L at small
    nlinarith [mul_le_mul_of_nonneg_left hL hn'.le, show (2 : ℝ) ≤ n by exact_mod_cast hn2]
  obtain ⟨N, B, g, hsub, hcard, hsz, hm, hi, hap⟩ := hmodel A (3 * L) (by linarith) (by omega) hD
  have h3apA : ThreeAPFree (A : Set ℝ) := fun a ha b hb c hc he ↦ by
    by_contra hab
    exact hiso ha hb hc hab (fun e ↦ hab (by linarith)) (fun e ↦ hab (by linarith))
      (Or.inl (by rw [Real.dist_eq, Real.dist_eq, show a - b = b - c by linarith]))
  have hb : ThreeAPFree (B : Set ℕ) := fun a ha b hbb c hc habc ↦
    hi ha hbb (h3apA (hm ha) (hm hbb) (hm hc) (hap a ha b hbb c hc habc))
  rw [hA] at hsz hcard
  have hBN : B.card ≤ N := by simpa using card_le_card hsub
  have hlog : (Real.log (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (Real.log (4 * (N : ℝ))) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
      (Real.log_le_log hn' (by exact_mod_cast (show n ≤ 4 * N by omega))) (by norm_num)
  have hsum : (n : ℝ) * (Real.log n) ^ (1 / 3 : ℝ) ≤ 4 * T * C * (3 * L) ^ 8 * n := by
    calc (n : ℝ) * (Real.log n) ^ (1 / 3 : ℝ)
        ≤ (4 * (B.card : ℝ)) * (Real.log (4 * (N : ℝ))) ^ (1 / 3 : ℝ) :=
          mul_le_mul (by exact_mod_cast hcard) hlog (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) _) (by positivity)
      _ ≤ 4 * (T * N) := by linarith [hroth N B hsub hb]
      _ ≤ 4 * T * (C * (3 * L) ^ 8 * n) := by nlinarith [mul_le_mul_of_nonneg_left hsz hT.le]
      _ = 4 * T * C * (3 * L) ^ 8 * n := by ring
  have hcancel : L ^ 16 ≤ (4 * T * C * 3 ^ 8) * L ^ 8 := by
    apply (le_of_mul_le_mul_right (a := (n : ℝ)) · hn')
    rw [hp]; linarith only [hsum]
  have hpow : L ≤ L ^ 8 := le_self_pow₀ hL (by decide)
  have h8 : 0 < L ^ 8 := by positivity
  have hcoef : L ^ 8 ≤ 4 * T * C * 3 ^ 8 := by
    apply (le_of_mul_le_mul_right (a := L ^ 8) · h8)
    nlinarith only [hcancel, show L ^ 8 * L ^ 8 = L ^ 16 by ring]
  change 1 + 4 * T * C * 3 ^ 8 < L at hn; linarith

end
end

theorem OMA.solution : type_of% @Erdos657.erdos_657.variants.dim_one_lower :=
  OMA_Erdos657.dim_one_lower
