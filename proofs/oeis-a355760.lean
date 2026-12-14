import OMAStatements.S_oeis_a355760
import Mathlib

namespace OMA.Aux355760

section


open Complex

abbrev QA (N : ℕ) := QuadraticAlgebra GaussianInt (N : GaussianInt) 0

/-- embedding ω ↦ t -/
noncomputable def emb (N : ℕ) (t : ℂ) (ht : t ^ 2 = N) : QA N →+* ℂ where
  toFun x := GaussianInt.toComplex x.re + t * GaussianInt.toComplex x.im
  map_one' := by
    change GaussianInt.toComplex (1 : QA N).re + t * GaussianInt.toComplex (1 : QA N).im = 1
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; simp
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_natCast,
      zero_mul, map_zero, add_zero]
    have : t * t = N := by rw [← ht]; ring
    linear_combination (GaussianInt.toComplex x.im * GaussianInt.toComplex y.im) * this.symm
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem emb_apply (N : ℕ) (t : ℂ) (ht : t ^ 2 = N) (x : QA N) :
    emb N t ht x = GaussianInt.toComplex x.re + t * GaussianInt.toComplex x.im := rfl

theorem emb_omega (N : ℕ) (t : ℂ) (ht : t ^ 2 = N) :
    emb N t ht (QuadraticAlgebra.omega) = t := by
  simp [emb_apply]

/-- p + s q = 0 for Gaussian p q and irrational real s forces p = q = 0. -/
theorem gauss_lin_indep (s : ℝ) (hs : Irrational s) (p q : GaussianInt)
    (h : GaussianInt.toComplex p + (s : ℂ) * GaussianInt.toComplex q = 0) : p = 0 ∧ q = 0 := by
  rw [GaussianInt.toComplex_def₂ p, GaussianInt.toComplex_def₂ q] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, add_zero] at hre him
  have hq1 : q.re = 0 := by
    by_contra hne
    apply hs
    refine ⟨(-p.re : ℚ) / q.re, ?_⟩
    have : (q.re : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast; field_simp; linarith
  have hq2 : q.im = 0 := by
    by_contra hne
    apply hs
    refine ⟨(-p.im : ℚ) / q.im, ?_⟩
    have : (q.im : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast; field_simp; linarith
  rw [hq1] at hre; rw [hq2] at him
  simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_eq_zero] at hre him
  constructor
  · ext <;> simp [hre, him]
  · ext <;> simp [hq1, hq2]

theorem emb_eq_zero (N : ℕ) (s : ℝ) (hs : Irrational s) (ht : ((s:ℂ)) ^ 2 = N) (x : QA N)
    (h : emb N s ht x = 0) : x = 0 := by
  obtain ⟨h1, h2⟩ := gauss_lin_indep s hs x.re x.im h
  ext <;> simp [h1, h2]

theorem emb_mul_conj (N : ℕ) (s : ℝ) (ht : ((s:ℂ)) ^ 2 = N) (ht' : ((-s : ℝ):ℂ) ^ 2 = N)
    (x : QA N) :
    emb N s ht x * emb N ((-s : ℝ) : ℂ) ht' x =
      GaussianInt.toComplex (x.re ^ 2 - (N : GaussianInt) * x.im ^ 2) := by
  simp only [emb_apply, map_sub, map_mul, map_pow, map_natCast]
  push_cast
  linear_combination (-(GaussianInt.toComplex x.im) ^ 2) * ht

theorem one_le_norm_gauss (g : GaussianInt) (hg : g ≠ 0) : 1 ≤ ‖GaussianInt.toComplex g‖ := by
  have h1 : (1 : ℝ) ≤ Complex.normSq (GaussianInt.toComplex g) := by
    rw [← GaussianInt.intCast_real_norm]
    have : 0 < g.norm := GaussianInt.norm_pos.mpr hg
    exact_mod_cast this
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (GaussianInt.toComplex g)]

/-- Liouville: a nonzero element has |x₊|·|x₋| ≥ 1. -/
theorem liouville (N : ℕ) (s : ℝ) (hs : Irrational s) (ht : ((s:ℂ)) ^ 2 = N)
    (ht' : ((-s : ℝ):ℂ) ^ 2 = N) (x : QA N) (hx : x ≠ 0) :
    1 ≤ ‖emb N s ht x‖ * ‖emb N ((-s:ℝ):ℂ) ht' x‖ := by
  rw [← norm_mul, emb_mul_conj]
  apply one_le_norm_gauss
  intro h0
  have := emb_mul_conj N s ht ht' x
  rw [h0, map_zero] at this
  rcases mul_eq_zero.mp this with h | h
  · exact hx (emb_eq_zero N s hs ht x h)
  · exact hx (emb_eq_zero N (-s) hs.neg ht' x h)

/-- the four integer coordinates -/
def coords (N : ℕ) (x : QA N) : Fin 4 → ℤ := ![x.re.re, x.re.im, x.im.re, x.im.im]

theorem coords_eq_zero (N : ℕ) (x : QA N) (h : coords N x = 0) : x = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [coords] at h0 h1 h2 h3
  ext <;> simp [h0, h1, h2, h3]

theorem coords_sum {ι : Type*} (S : Finset ι) (N : ℕ) (c : ι → ℤ) (y : ι → QA N) (i : Fin 4) :
    coords N (∑ j ∈ S, c j • y j) i = ∑ j ∈ S, c j * coords N (y j) i := by
  classical
  induction S using Finset.induction_on with
  | empty => fin_cases i <;> simp [coords]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    fin_cases i <;> simp [coords]

theorem coords_bound (N : ℕ) (s : ℝ) (hs1 : 1 ≤ s) (ht : ((s:ℂ)) ^ 2 = N)
    (ht' : ((-s : ℝ):ℂ) ^ 2 = N) (x : QA N) (B : ℝ)
    (h1 : ‖emb N s ht x‖ ≤ B) (h2 : ‖emb N ((-s:ℝ):ℂ) ht' x‖ ≤ B) (i : Fin 4) :
    |(coords N x i : ℝ)| ≤ B := by
  have hre : (2:ℂ) * GaussianInt.toComplex x.re = emb N s ht x + emb N ((-s:ℝ):ℂ) ht' x := by
    simp [emb_apply]; ring
  have him : (2 * s : ℂ) * GaussianInt.toComplex x.im =
      emb N s ht x - emb N ((-s:ℝ):ℂ) ht' x := by
    simp [emb_apply]; ring
  have bre : ‖GaussianInt.toComplex x.re‖ ≤ B := by
    have := congrArg norm hre
    rw [norm_mul, Complex.norm_two] at this
    have := norm_add_le (emb N s ht x) (emb N ((-s:ℝ):ℂ) ht' x)
    linarith
  have bim : ‖GaussianInt.toComplex x.im‖ ≤ B := by
    have := congrArg norm him
    rw [norm_mul] at this
    have hn : ‖(2 * s : ℂ)‖ = 2 * s := by
      rw [show (2 * s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hn] at this
    have := norm_sub_le (emb N s ht x) (emb N ((-s:ℝ):ℂ) ht' x)
    have hB : 0 ≤ B := le_trans (norm_nonneg _) h1
    nlinarith [norm_nonneg (GaussianInt.toComplex x.im)]
  have cre : ∀ g : GaussianInt, |(g.re:ℝ)| ≤ ‖GaussianInt.toComplex g‖ ∧
      |(g.im:ℝ)| ≤ ‖GaussianInt.toComplex g‖ := by
    intro g
    have e1 : (GaussianInt.toComplex g).re = g.re := by rw [GaussianInt.toComplex_def₂]
    have e2 : (GaussianInt.toComplex g).im = g.im := by rw [GaussianInt.toComplex_def₂]
    exact ⟨e1 ▸ Complex.abs_re_le_norm _, e2 ▸ Complex.abs_im_le_norm _⟩
  fin_cases i
  · exact le_trans (cre _).1 bre
  · exact le_trans (cre _).2 bre
  · exact le_trans (cre _).1 bim
  · exact le_trans (cre _).2 bim


end

section


open Polynomial

theorem vand (n : ℕ) (a : Fin n → ℂ) (x : Fin n → ℂ) (hx : Function.Injective x)
    (h : ∀ j, ∑ i, a i * x j ^ (i : ℕ) = 0) : a = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; funext i; exact i.elim0
  set P : ℂ[X] := ∑ i : Fin n, C (a i) * X ^ (i : ℕ) with hP
  have hev : ∀ j, P.eval (x j) = 0 := by
    intro j; rw [hP, eval_finsetSum]; simpa using h j
  have hdeg : P.natDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have := degree_sum_fin_lt a
    rw [← hP] at this
    rcases eq_or_ne P 0 with h0 | h0
    · rw [h0]; simpa using hn
    · exact (natDegree_lt_iff_degree_lt h0).mpr this
  have P0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx hev hdeg
  funext i
  have hc := congrArg (fun p => p.coeff (i : ℕ)) P0
  simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro b _ hb; rw [if_neg]; intro he; exact hb (Fin.ext he.symm)
  · simp

theorem zero_est (H L : ℕ) (s : ℝ) (hs : s ≠ 0) (w : ℂ) (hw0 : w ≠ 0)
    (hw : ∀ n : ℕ, 0 < n → w ^ n ≠ 1) (c : Fin H × Fin L → ℂ)
    (h0 : ∀ m1 < L, ∀ m2 < H,
      ∑ i : Fin H × Fin L, c i * ((m1 : ℂ) + m2 * s) ^ (i.1 : ℕ) * w ^ ((i.2 : ℕ) * m1) = 0) :
    c = 0 := by
  -- step 1: for each m1 < L, the coefficients in ζ vanish
  have step1 : ∀ m1 : Fin L, ∀ h : Fin H, ∑ l : Fin L, c (h, l) * (w ^ (m1 : ℕ)) ^ (l : ℕ) = 0 := by
    intro m1
    have := vand H (fun h => ∑ l : Fin L, c (h, l) * (w ^ (m1 : ℕ)) ^ (l : ℕ))
      (fun j : Fin H => (m1 : ℂ) + (j : ℕ) * s) ?_ ?_
    · intro h; exact congrFun this h
    · intro i j hij
      simp only [add_right_inj] at hij
      have : ((i : ℕ) : ℂ) = (j : ℕ) := mul_right_cancel₀ (by exact_mod_cast hs) hij
      exact Fin.ext (by exact_mod_cast this)
    · intro j
      have := h0 m1 m1.2 j j.2
      rw [Fintype.sum_prod_type] at this
      rw [← this]
      apply Finset.sum_congr rfl; intro h _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro l _
      rw [← pow_mul, mul_comm (m1 : ℕ) (l : ℕ)]; ring
  funext ⟨h, l⟩
  have := vand L (fun l => c (h, l)) (fun j : Fin L => w ^ (j : ℕ)) ?_ (fun m1 => step1 m1 h)
  · exact congrFun this l
  · intro i j hij
    simp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have : w ^ ((j : ℕ) - i) = 1 := by
        have e : w ^ (j : ℕ) = w ^ (i : ℕ) * w ^ ((j : ℕ) - i) := by
          rw [← pow_add]; congr 1; omega
        rw [e] at hij
        have := pow_ne_zero (i : ℕ) hw0
        field_simp at hij; exact hij.symm
      exact hw _ (by omega) this
    · have : w ^ ((i : ℕ) - j) = 1 := by
        have e : w ^ (i : ℕ) = w ^ (j : ℕ) * w ^ ((i : ℕ) - j) := by
          rw [← pow_add]; congr 1; omega
        rw [e] at hij
        have := pow_ne_zero (j : ℕ) hw0
        field_simp at hij; exact hij
      exact hw _ (by omega) this


end

section


theorem factor_zeros (Z : Finset ℂ) : ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ ζ ∈ Z, F ζ = 0) →
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ u, F u = (∏ ζ ∈ Z, (u - ζ)) * G u := by
  classical
  induction Z using Finset.induction_on with
  | empty => intro F hF _; exact ⟨F, hF, fun u => by simp⟩
  | insert a s ha ih =>
    intro F hF hZ
    have hG : Differentiable ℂ (dslope F a) := fun u =>
      ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).2
        hF.differentiableOn) u (Set.mem_univ u) |>.differentiableAt Filter.univ_mem
    have hFa : F a = 0 := hZ a (Finset.mem_insert_self a s)
    have hrel : ∀ u, F u = (u - a) * dslope F a u := by
      intro u; have := sub_smul_dslope F a u; rw [hFa, sub_zero, smul_eq_mul] at this
      exact this.symm
    obtain ⟨G, hGd, hGr⟩ := ih (dslope F a) hG (by
      intro ζ hζ
      have hne : ζ ≠ a := fun h => ha (h ▸ hζ)
      have h1 := hrel ζ
      rw [hZ ζ (Finset.mem_insert_of_mem hζ)] at h1
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact absurd (sub_eq_zero.1 h) hne
      · exact h)
    refine ⟨G, hGd, fun u => ?_⟩
    rw [hrel u, hGr u, Finset.prod_insert ha]; ring

theorem schwarz_zeros (F : ℂ → ℂ) (hF : Differentiable ℂ F) (Z : Finset ℂ) (hZ : ∀ ζ ∈ Z, F ζ = 0)
    (r R M : ℝ) (hr : 0 < r) (hRr : r < R) (hZr : ∀ ζ ∈ Z, ‖ζ‖ ≤ r)
    (hM : ∀ u : ℂ, ‖u‖ = R → ‖F u‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖F z‖ ≤ M * ((2 * r) / (R - r)) ^ Z.card := by
  obtain ⟨G, hGd, hGr⟩ := factor_zeros Z F hF hZ
  have hRr' : 0 < R - r := by linarith
  have hR0 : 0 < R := by linarith
  -- lower bound of the product on the sphere
  have hlow : ∀ u : ℂ, ‖u‖ = R → (R - r) ^ Z.card ≤ ‖∏ ζ ∈ Z, (u - ζ)‖ := by
    intro u hu
    rw [norm_prod, ← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => hRr'.le)
    intro ζ hζ
    have := norm_sub_norm_le u ζ
    linarith [hZr ζ hζ]
  have hGbd : ∀ u : ℂ, ‖u‖ = R → ‖G u‖ ≤ M / (R - r) ^ Z.card := by
    intro u hu
    have hp := hlow u hu
    have hpos : 0 < (R - r) ^ Z.card := pow_pos hRr' _
    rw [le_div_iff₀ hpos]
    calc ‖G u‖ * (R - r) ^ Z.card ≤ ‖G u‖ * ‖∏ ζ ∈ Z, (u - ζ)‖ :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = ‖F u‖ := by rw [hGr u, norm_mul, mul_comm]
      _ ≤ M := hM u hu
  have hGz : ‖G z‖ ≤ M / (R - r) ^ Z.card := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0:ℂ) R)
      Metric.isBounded_ball hGd.diffContOnCl
    · intro u hu
      rw [frontier_ball (0:ℂ) hR0.ne'] at hu
      exact hGbd u (by simpa using hu)
    · rw [closure_ball (0:ℂ) hR0.ne']
      simp only [Metric.mem_closedBall, dist_zero_right]; linarith
  have hup : ‖∏ ζ ∈ Z, (z - ζ)‖ ≤ (2 * r) ^ Z.card := by
    rw [norm_prod, ← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro ζ hζ
    have := norm_sub_le z ζ
    linarith [hZr ζ hζ]
  have hM0 : 0 ≤ M / (R - r) ^ Z.card := le_trans (norm_nonneg _) hGz
  rw [hGr z, norm_mul, div_pow]
  calc ‖∏ ζ ∈ Z, (z - ζ)‖ * ‖G z‖ ≤ (2 * r) ^ Z.card * (M / (R - r) ^ Z.card) :=
        mul_le_mul hup hGz (norm_nonneg _) (by positivity)
    _ = M * ((2 * r) ^ Z.card / (R - r) ^ Z.card) := by ring


end

section
open Complex Real

noncomputable def Fc (s : ℝ) (H L : ℕ) (c : Fin H × Fin L → ℤ) (z : ℂ) : ℂ :=
  ∑ i : Fin H × Fin L, (c i : ℂ) * z ^ (i.1 : ℕ) * cexp (2 * π * I * (i.2 : ℕ) * s * z)

def Xel (N : ℕ) (γ : GaussianInt) (H L E m1 m2 : ℕ) (i : Fin H × Fin L) : QA N :=
  ((m1 : QA N) + (m2 : QA N) * QuadraticAlgebra.omega) ^ (i.1 : ℕ) *
    (⟨γ, 0⟩ : QA N) ^ ((i.2 : ℕ) * m1) * QuadraticAlgebra.omega ^ (E - (i.2 : ℕ) * m1)

def Vel (N : ℕ) (γ : GaussianInt) (H L E m1 m2 : ℕ) (c : Fin H × Fin L → ℤ) : QA N :=
  ∑ i, c i • Xel N γ H L E m1 m2 i

theorem emb_gamma (N : ℕ) (t : ℂ) (ht : t ^ 2 = N) (γ : GaussianInt) :
    emb N t ht (⟨γ, 0⟩ : QA N) = GaussianInt.toComplex γ := by
  simp [emb_apply]

theorem exp_grid (N : ℕ) (s : ℝ) (hsN : (s : ℂ) * s = N) (l m1 m2 : ℕ) :
    cexp (2 * π * I * l * s * ((m1 : ℂ) + m2 * s)) = cexp (2 * π * I * s) ^ (l * m1) := by
  have e : 2 * π * I * l * s * ((m1 : ℂ) + m2 * s) =
      ((l * m1 : ℕ) : ℂ) * (2 * π * I * s) + ((l * m2 * N : ℕ) : ℂ) * (2 * π * I) := by
    push_cast; rw [← hsN]; ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem emb_Xel (N : ℕ) (s : ℝ) (hsN : ((s : ℂ)) ^ 2 = N) (γ : GaussianInt)
    (hγ : GaussianInt.toComplex γ = s * cexp (2 * π * I * s)) (H L E m1 m2 : ℕ)
    (i : Fin H × Fin L) (hE : (i.2 : ℕ) * m1 ≤ E) :
    emb N s hsN (Xel N γ H L E m1 m2 i) =
      (s : ℂ) ^ E * (((m1 : ℂ) + m2 * s) ^ (i.1 : ℕ) *
        cexp (2 * π * I * (i.2 : ℕ) * s * ((m1 : ℂ) + m2 * s))) := by
  have hsN' : (s : ℂ) * s = N := by rw [← hsN]; ring
  rw [exp_grid N s hsN' (i.2 : ℕ) m1 m2]
  simp only [Xel, map_mul, map_pow, map_add, map_natCast, emb_omega, emb_gamma, hγ]
  rw [mul_pow]
  have : (s : ℂ) ^ E = (s : ℂ) ^ ((i.2 : ℕ) * m1) * (s : ℂ) ^ (E - (i.2 : ℕ) * m1) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

theorem emb_Vel (N : ℕ) (s : ℝ) (hsN : ((s : ℂ)) ^ 2 = N) (γ : GaussianInt)
    (hγ : GaussianInt.toComplex γ = s * cexp (2 * π * I * s)) (H L E m1 m2 : ℕ)
    (hE : L * m1 ≤ E) (c : Fin H × Fin L → ℤ) :
    emb N s hsN (Vel N γ H L E m1 m2 c) = (s : ℂ) ^ E * Fc s H L c ((m1 : ℂ) + m2 * s) := by
  simp only [Vel, map_sum, Fc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_eq_mul, map_mul, map_intCast,
    emb_Xel N s hsN γ hγ H L E m1 m2 i (le_trans (Nat.mul_le_mul_right _ i.2.2.le) hE)]
  ring

theorem norm_emb_Xel_le (N : ℕ) (s : ℝ) (hs : 0 ≤ s) (t : ℂ) (htn : ‖t‖ = s) (ht : t ^ 2 = N)
    (γ : GaussianInt) (hγ : ‖GaussianInt.toComplex γ‖ = s) (H L E m1 m2 : ℕ)
    (i : Fin H × Fin L) (hE : (i.2 : ℕ) * m1 ≤ E) :
    ‖emb N t ht (Xel N γ H L E m1 m2 i)‖ ≤ ((m1 : ℝ) + m2 * s) ^ (i.1 : ℕ) * s ^ E := by
  simp only [Xel, map_mul, map_pow, map_add, map_natCast, emb_omega, emb_gamma, norm_mul,
    norm_pow, hγ, htn]
  have h1 : ‖(m1 : ℂ) + m2 * t‖ ≤ (m1 : ℝ) + m2 * s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, htn]; simp
  have : s ^ E = s ^ ((i.2 : ℕ) * m1) * s ^ (E - (i.2 : ℕ) * m1) := by
    rw [← pow_add]; congr 1; omega
  rw [this, ← mul_assoc]
  gcongr

theorem norm_emb_Vel_le (N : ℕ) (s : ℝ) (hs : 0 ≤ s) (t : ℂ) (htn : ‖t‖ = s) (ht : t ^ 2 = N)
    (γ : GaussianInt) (hγ : ‖GaussianInt.toComplex γ‖ = s) (H L E m1 m2 : ℕ)
    (hE : L * m1 ≤ E) (c : Fin H × Fin L → ℤ) (C ρ : ℝ) (hC : ∀ i, |(c i : ℝ)| ≤ C)
    (hρ1 : 1 ≤ ρ) (hρ : (m1 : ℝ) + m2 * s ≤ ρ) :
    ‖emb N t ht (Vel N γ H L E m1 m2 c)‖ ≤ (H * L : ℕ) * C * ρ ^ H * s ^ E := by
  simp only [Vel, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i : Fin H × Fin L, ‖emb N t ht (c i • Xel N γ H L E m1 m2 i)‖ ≤ C * ρ ^ H * s ^ E := by
    intro i
    rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul]
    have h1 := norm_emb_Xel_le N s hs t htn ht γ hγ H L E m1 m2 i
      (le_trans (Nat.mul_le_mul_right _ i.2.2.le) hE)
    have h2 : ((m1 : ℝ) + m2 * s) ^ (i.1 : ℕ) ≤ ρ ^ H :=
      (pow_le_pow_left₀ (by positivity) hρ _).trans (pow_le_pow_right₀ hρ1 i.1.2.le)
    have h3 : ‖((c i : ℤ) : ℂ)‖ ≤ C := by rw [Complex.norm_intCast]; exact hC i
    have h0 : 0 ≤ ‖emb N t ht (Xel N γ H L E m1 m2 i)‖ := norm_nonneg _
    calc ‖((c i : ℤ) : ℂ)‖ * ‖emb N t ht (Xel N γ H L E m1 m2 i)‖
        ≤ C * (((m1 : ℝ) + m2 * s) ^ (i.1 : ℕ) * s ^ E) := by
          gcongr; exact (norm_nonneg _).trans h3
      _ ≤ C * (ρ ^ H * s ^ E) := by
          have : 0 ≤ C := (abs_nonneg _).trans (hC i)
          gcongr
      _ = C * ρ ^ H * s ^ E := by ring
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring_nf; rfl

end

section
open Complex Real


theorem siegel_apply (N : ℕ) (s : ℝ) (hs1 : 1 ≤ s) (hsN : ((s : ℂ)) ^ 2 = N)
    (hsN' : ((-s : ℝ) : ℂ) ^ 2 = N) (γ : GaussianInt) (hγn : ‖GaussianInt.toComplex γ‖ = s)
    (H L T0 E : ℕ) (hT0 : 0 < T0) (hHL : 8 * T0 ^ 2 ≤ H * L) (hE : L * T0 ≤ E)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : (T0 : ℝ) * (1 + s) ≤ ρ) :
    ∃ c : Fin H × Fin L → ℤ, c ≠ 0 ∧
      (∀ m1 m2 : ℕ, m1 < T0 → m2 < T0 → Vel N γ H L E m1 m2 c = 0) ∧
      ∀ i, |(c i : ℝ)| ≤ ((H * L : ℕ) : ℝ) * (ρ ^ H * s ^ E) := by
  classical
  letI : ∀ m n : Type, [Fintype m] → [Fintype n] → SeminormedAddCommGroup (Matrix m n ℤ) :=
    fun _ _ _ _ => Matrix.seminormedAddCommGroup
  set B : ℝ := ρ ^ H * s ^ E with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hρ1) (one_le_pow₀ hs1)
  let A : Matrix ((Fin T0 × Fin T0) × Fin 4) (Fin H × Fin L) ℤ :=
    fun r i => coords N (Xel N γ H L E r.1.1 r.1.2 i) r.2
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hentry : ∀ r i, |((A r i : ℤ) : ℝ)| ≤ B := by
    intro r i
    have hm1 : (r.1.1 : ℕ) < T0 := r.1.1.2
    have hm2 : (r.1.2 : ℕ) < T0 := r.1.2.2
    have hEi : (i.2 : ℕ) * r.1.1 ≤ E :=
      le_trans (Nat.mul_le_mul i.2.2.le hm1.le) hE
    have hζ : ((r.1.1 : ℕ) : ℝ) + ((r.1.2 : ℕ) : ℝ) * s ≤ ρ := by
      have a1 : ((r.1.1 : ℕ) : ℝ) ≤ T0 := by exact_mod_cast hm1.le
      have a2 : ((r.1.2 : ℕ) : ℝ) ≤ T0 := by exact_mod_cast hm2.le
      nlinarith
    have hpow : (((r.1.1 : ℕ) : ℝ) + ((r.1.2 : ℕ) : ℝ) * s) ^ (i.1 : ℕ) * s ^ E ≤ B := by
      rw [hB]
      gcongr
      exact (pow_le_pow_left₀ (by positivity) hζ _).trans (pow_le_pow_right₀ hρ1 i.1.2.le)
    apply coords_bound N s hs1 hsN hsN' _ B
    · refine (norm_emb_Xel_le N s hs0 s ?_ hsN γ hγn H L E _ _ i hEi).trans hpow
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    · refine (norm_emb_Xel_le N s hs0 ((-s : ℝ) : ℂ) ?_ hsN' γ hγn H L E _ _ i hEi).trans hpow
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs0]
  have hA : ‖A‖ ≤ B := by
    rw [Matrix.norm_le_iff (by linarith)]
    intro r i
    rw [Int.norm_eq_abs]; exact hentry r i
  have hcardα : Fintype.card ((Fin T0 × Fin T0) × Fin 4) = 4 * T0 ^ 2 := by
    simp [Fintype.card_prod]; ring
  have hcardβ : Fintype.card (Fin H × Fin L) = H * L := by simp [Fintype.card_prod]
  have hn : Fintype.card ((Fin T0 × Fin T0) × Fin 4) < Fintype.card (Fin H × Fin L) := by
    rw [hcardα, hcardβ]; have : 0 < T0 ^ 2 := by positivity
    omega
  have hm : 0 < Fintype.card ((Fin T0 × Fin T0) × Fin 4) := by
    rw [hcardα]; positivity
  obtain ⟨t, ht0, htA, htn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hn hm
  refine ⟨t, ht0, ?_, ?_⟩
  · intro m1 m2 hm1 hm2
    apply coords_eq_zero
    funext k
    have := congrFun htA ((⟨m1, hm1⟩, ⟨m2, hm2⟩), k)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [Vel, coords_sum, Pi.zero_apply, ← this]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm]
  · intro i
    have h1 : ‖t i‖ ≤ ‖t‖ := norm_le_pi_norm t i
    rw [Int.norm_eq_abs] at h1
    have hbase : 1 ≤ (Fintype.card (Fin H × Fin L) : ℝ) * max 1 ‖A‖ := by
      have : (1 : ℝ) ≤ Fintype.card (Fin H × Fin L) := by
        rw [hcardβ]; have : 0 < H * L := by
          have := hn; rw [hcardα, hcardβ] at this; omega
        exact_mod_cast this
      nlinarith [le_max_left 1 ‖A‖]
    have hexp : ((Fintype.card ((Fin T0 × Fin T0) × Fin 4) : ℝ) /
        ((Fintype.card (Fin H × Fin L) : ℝ) - Fintype.card ((Fin T0 × Fin T0) × Fin 4))) ≤ 1 := by
      rw [hcardα, hcardβ]
      have h8 : ((8 * T0 ^ 2 : ℕ) : ℝ) ≤ ((H * L : ℕ) : ℝ) := by exact_mod_cast hHL
      push_cast at h8 ⊢
      have : (0 : ℝ) < T0 ^ 2 := by positivity
      rw [div_le_one (by nlinarith)]; nlinarith
    have h2 := htn.trans (Real.rpow_le_rpow_of_exponent_le hbase hexp)
    rw [Real.rpow_one] at h2
    calc |(t i : ℝ)| ≤ ‖t‖ := h1
      _ ≤ (Fintype.card (Fin H × Fin L) : ℝ) * max 1 ‖A‖ := h2
      _ ≤ ((H * L : ℕ) : ℝ) * B := by
        rw [hcardβ]; gcongr; exact max_le hB1 hA

end

section
open Complex Real

theorem Fc_differentiable (s : ℝ) (H L : ℕ) (c : Fin H × Fin L → ℤ) :
    Differentiable ℂ (Fc s H L c) := by
  unfold Fc; fun_prop

theorem Fc_circle (s : ℝ) (hs : 0 ≤ s) (H L : ℕ) (c : Fin H × Fin L → ℤ) (C : ℝ)
    (hC : ∀ i, |(c i : ℝ)| ≤ C) (R : ℝ) (hR : 1 ≤ R) (u : ℂ) (hu : ‖u‖ = R) :
    ‖Fc s H L c u‖ ≤ ((H * L : ℕ) : ℝ) * C * R ^ H * Real.exp (2 * π * L * s * R) := by
  unfold Fc
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i : Fin H × Fin L, ‖(c i : ℂ) * u ^ (i.1 : ℕ) * cexp (2 * π * I * (i.2 : ℕ) * s * u)‖
      ≤ C * R ^ H * Real.exp (2 * π * L * s * R) := by
    intro i
    rw [norm_mul, norm_mul, norm_pow, hu, Complex.norm_intCast, Complex.norm_exp]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC i)
    have e1 : R ^ (i.1 : ℕ) ≤ R ^ H := pow_le_pow_right₀ hR i.1.2.le
    have e2 : (2 * π * I * (i.2 : ℕ) * s * u).re ≤ 2 * π * L * s * R := by
      have : (2 * π * I * (i.2 : ℕ) * s * u).re = -(2 * π * (i.2 : ℕ) * s * u.im) := by
        simp [Complex.mul_re, Complex.mul_im] <;> ring
      rw [this]
      have him : -u.im ≤ R := by
        have := Complex.abs_im_le_norm u; rw [hu] at this; linarith [neg_abs_le u.im]
      have hl : ((i.2 : ℕ) : ℝ) ≤ L := by exact_mod_cast i.2.2.le
      have : 0 ≤ 2 * π * s := by positivity
      have hR0 : 0 ≤ R := by linarith
      have h1 : 2 * π * (i.2 : ℕ) * s * (-u.im) ≤ 2 * π * (i.2 : ℕ) * s * R := by
        apply mul_le_mul_of_nonneg_left him; positivity
      have h2 : 2 * π * (i.2 : ℕ) * s * R ≤ 2 * π * L * s * R := by
        have := mul_le_mul_of_nonneg_left hl this
        nlinarith
      linarith
    exact mul_le_mul (mul_le_mul (hC i) e1 (by positivity) hC0) (Real.exp_le_exp.mpr e2)
      (by positivity) (by positivity)
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring_nf; rfl

theorem grid_inj (s : ℝ) (hs : Irrational s) (a b a' b' : ℕ)
    (h : (a : ℂ) + b * s = a' + b' * s) : a = a' ∧ b = b' := by
  have h' : (a : ℝ) + b * s = a' + b' * s := by exact_mod_cast h
  by_cases hb : b = b'
  · subst hb; constructor
    · have : (a : ℝ) = a' := by linarith
      exact_mod_cast this
    · rfl
  · exfalso
    have hne : ((b : ℝ) - b') ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb)
    apply hs
    refine ⟨((a' : ℚ) - a) / (b - b'), ?_⟩
    push_cast
    field_simp
    linarith

theorem step (N : ℕ) (s : ℝ) (hs1 : 1 ≤ s) (hsI : Irrational s) (hsN : ((s : ℂ)) ^ 2 = N)
    (hsN' : ((-s : ℝ) : ℂ) ^ 2 = N) (γ : GaussianInt)
    (hγ : GaussianInt.toComplex γ = s * cexp (2 * π * I * s))
    (hγn : ‖GaussianInt.toComplex γ‖ = s) (H L T : ℕ) (hT : 0 < T)
    (c : Fin H × Fin L → ℤ) (C : ℝ) (hC : ∀ i, |(c i : ℝ)| ≤ C)
    (hineq : (((H * L : ℕ) : ℝ) * C) ^ 2 * (2 * T * (1 + s)) ^ H * (10 * T * (1 + s)) ^ H *
      Real.exp (2 * π * L * s * (10 * T * (1 + s))) * s ^ (2 * (2 * T * L)) < 2 ^ (T * T))
    (hvan : ∀ m1 m2 : ℕ, m1 < T → m2 < T → Fc s H L c ((m1 : ℂ) + m2 * s) = 0) :
    ∀ m1 m2 : ℕ, m1 < 2 * T → m2 < 2 * T → Fc s H L c ((m1 : ℂ) + m2 * s) = 0 := by
  classical
  intro m1 m2 hm1 hm2
  by_contra hF
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hC0 : 0 ≤ C := by
    by_cases hH : 0 < H * L
    · have hH1 : 0 < H := Nat.pos_of_mul_pos_right hH
      have hL1 : 0 < L := Nat.pos_of_mul_pos_left hH
      exact (abs_nonneg _).trans (hC (⟨0, hH1⟩, ⟨0, hL1⟩))
    · exfalso; apply hF; unfold Fc
      have : H * L = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h | h
      · subst h; simp
      · subst h; simp
  set E := 2 * T * L with hEdef
  have hE : L * m1 ≤ E := by rw [hEdef]; nlinarith
  set V := Vel N γ H L E m1 m2 c with hV
  have hVs : emb N s hsN V = (s : ℂ) ^ E * Fc s H L c ((m1 : ℂ) + m2 * s) :=
    emb_Vel N s hsN γ hγ H L E m1 m2 hE c
  have hV0 : V ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hVs
    have hsE : (s : ℂ) ^ E ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by linarith : s ≠ 0))
    exact hF ((mul_eq_zero.mp hVs.symm).resolve_left hsE)
  have hlio := liouville N s hsI hsN hsN' V hV0
  set σ := 1 + s with hσ
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hρ : (m1 : ℝ) + m2 * s ≤ 2 * T * σ := by
    have a1 : (m1 : ℝ) ≤ 2 * T := by exact_mod_cast hm1.le
    have a2 : (m2 : ℝ) ≤ 2 * T := by exact_mod_cast hm2.le
    rw [hσ]; nlinarith
  have hρ1 : 1 ≤ 2 * T * σ := by rw [hσ]; nlinarith
  have hconj := norm_emb_Vel_le N s hs0 ((-s : ℝ) : ℂ)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs0]) hsN' γ hγn
    H L E m1 m2 hE c C (2 * T * σ) hC hρ1 hρ
  -- Schwarz
  let Z : Finset ℂ := (Finset.univ : Finset (Fin T × Fin T)).image
    (fun m => ((m.1 : ℕ) : ℂ) + ((m.2 : ℕ) : ℂ) * s)
  have hZcard : Z.card = T * T := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      obtain ⟨h1, h2⟩ := grid_inj s hsI _ _ _ _ hxy
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hZ : ∀ ζ ∈ Z, Fc s H L c ζ = 0 := by
    intro ζ hζ
    simp only [Z, Finset.mem_image, Finset.mem_univ, true_and] at hζ
    obtain ⟨m, rfl⟩ := hζ
    exact hvan _ _ m.1.2 m.2.2
  have hr : (0 : ℝ) < 2 * T * σ := by linarith
  have hZr : ∀ ζ ∈ Z, ‖ζ‖ ≤ 2 * T * σ := by
    intro ζ hζ
    simp only [Z, Finset.mem_image, Finset.mem_univ, true_and] at hζ
    obtain ⟨m, rfl⟩ := hζ
    have a1 : ((m.1 : ℕ) : ℝ) ≤ T := by exact_mod_cast m.1.2.le
    have a2 : ((m.2 : ℕ) : ℝ) ≤ T := by exact_mod_cast m.2.2.le
    have : ((m.1 : ℕ) : ℂ) + ((m.2 : ℕ) : ℂ) * s = (((m.1 : ℕ) + (m.2 : ℕ) * s : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hσ]; nlinarith
  have hz : ‖(m1 : ℂ) + m2 * s‖ ≤ 2 * T * σ := by
    have : (m1 : ℂ) + m2 * s = (((m1 : ℝ) + m2 * s : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hρ
  have hR1 : (1 : ℝ) ≤ 10 * T * σ := by linarith
  have hsch := schwarz_zeros (Fc s H L c) (Fc_differentiable s H L c) Z hZ (2 * T * σ)
    (10 * T * σ) _ hr (by linarith) hZr
    (fun u hu => Fc_circle s hs0 H L c C hC _ hR1 u hu) _ hz
  have hhalf : (2 * (2 * T * σ)) / (10 * T * σ - 2 * T * σ) = 1 / 2 := by
    have hσ0 : σ ≠ 0 := by rw [hσ]; linarith
    have hT0 : (T : ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [hhalf, hZcard] at hsch
  -- combine
  have hplus : ‖emb N s hsN V‖ = s ^ E * ‖Fc s H L c ((m1 : ℂ) + m2 * s)‖ := by
    rw [hVs, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  rw [hplus] at hlio
  set Fv := ‖Fc s H L c ((m1 : ℂ) + m2 * s)‖
  set K1 := ((H * L : ℕ) : ℝ) * C * (2 * T * σ) ^ H * s ^ E
  set Mb := ((H * L : ℕ) : ℝ) * C * (10 * T * σ) ^ H * Real.exp (2 * π * L * s * (10 * T * σ))
  have hK1 : 0 ≤ K1 := by positivity
  have hsE : 0 ≤ s ^ E := by positivity
  have step1 : 1 ≤ s ^ E * Fv * K1 := hlio.trans (by gcongr)
  have step2 : s ^ E * Fv * K1 ≤ s ^ E * (Mb * (1 / 2) ^ (T * T)) * K1 := by gcongr
  have hfinal : s ^ E * (Mb * (1 / 2) ^ (T * T)) * K1 =
      ((((H * L : ℕ) : ℝ) * C) ^ 2 * (2 * T * σ) ^ H * (10 * T * σ) ^ H *
        Real.exp (2 * π * L * s * (10 * T * σ)) * s ^ (2 * E)) / 2 ^ (T * T) := by
    simp only [K1, Mb]; rw [one_div_pow]; ring
  rw [hfinal] at step2
  have h2pos : (0 : ℝ) < 2 ^ (T * T) := by positivity
  have := (div_lt_one h2pos).mpr hineq
  linarith

end

section


theorem nat_ineq (k j : ℕ) :
    32*k+252 + (5*k+34+j)*(4*2^(6*k+43)) + 126*2^(4*k+20)*2^(4*k+30+j) < (2^(4*k+30+j))^2 := by
  have hT : 2^(4*k+30+j) = 2^(4*k+20) * 2^(10+j) := by rw [← pow_add]; ring_nf
  have hY : 1024 ≤ 2^(10+j) := by
    calc 1024 = 2^10 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTT : (2^(4*k+30+j))^2 = 2^(6*k+45) * 2^(2*k+15+2*j) := by
    rw [← pow_mul, ← pow_add]; ring_nf
  have h4 : 4*2^(6*k+43) = 2^(6*k+45) := by rw [show 6*k+45 = (6*k+43)+1+1 by ring, pow_succ, pow_succ]; ring
  have hk1 : k + 1 ≤ 2^k := Nat.lt_two_pow_self
  have hkj : k + j + 1 ≤ 2^(k+j) := Nat.lt_two_pow_self
  have hU : 32*k+252 < 2^(6*k+45) := by
    have : 2^k ≤ 2^(6*k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add]; norm_num; nlinarith
  have hV : 2*(5*k+35+j) ≤ 2^(2*k+15+2*j) := by
    have : 2^(k+j) ≤ 2^(2*k+2*j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 2*k+15+2*j = 15 + (2*k+2*j) by ring, pow_add]; norm_num; nlinarith
  have key : (2^(4*k+20)*2^(10+j))^2 = 2^(6*k+45)*2^(2*k+15+2*j) := by rw [← hT]; exact hTT
  rw [h4, hT]
  clear hTT hT h4
  generalize 2^(6*k+45) = U at *
  generalize 2^(2*k+15+2*j) = V at *
  generalize 2^(4*k+20) = X at *
  generalize 2^(10+j) = Y at *
  have e1 : 2 * ((5*k+34+j)*U) + 2*(32*k+252) < U * V := by nlinarith
  have e2 : 2 * (126 * X * (X * Y)) ≤ (X*Y)^2 := by
    have : 252 * (X * X * Y) ≤ Y * (X * X * Y) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  rw [key]
  omega

theorem exp_two_pi_le : Real.exp (2 * Real.pi) ≤ 2 ^ 12 := by
  have h1 : Real.exp (2 * Real.pi) ≤ Real.exp 7 := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d2])
  have h2 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ^ 7 ≤ 3 ^ 7 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 7
  linarith [show (3:ℝ)^7 ≤ 2^12 by norm_num]

theorem numerics (s : ℝ) (hs : 1 ≤ s) (k : ℕ) (hk : 1 + s ≤ 2 ^ k) (j : ℕ) :
    (((2 ^ (2 * (4*k+30) - (2*k+20) + 3) * 2 ^ (2*k+20) : ℕ) : ℝ)) ^ 4 *
      (10 * ((2 ^ (4*k+30+j) : ℕ) : ℝ) * (1 + s)) ^ (4 * 2 ^ (2 * (4*k+30) - (2*k+20) + 3)) *
      Real.exp (20 * Real.pi * ((2 ^ (2*k+20) : ℕ) : ℝ) * s * (1 + s) * ((2 ^ (4*k+30+j) : ℕ) : ℝ)) *
      s ^ (6 * 2 ^ (2*k+20) * 2 ^ (4*k+30+j)) < 2 ^ ((2 ^ (4*k+30+j)) ^ 2) := by
  have hp : 2 * (4*k+30) - (2*k+20) + 3 = 6*k+43 := by omega
  rw [hp]; push_cast
  have hs2 : s ≤ 2 ^ k := by linarith
  have hA : ((2:ℝ)^(6*k+43) * 2^(2*k+20))^4 = 2^(32*k+252) := by
    rw [← pow_add, ← pow_mul]; ring_nf
  have hB : (10 * (2:ℝ)^(4*k+30+j) * (1+s))^(4*2^(6*k+43)) ≤
      2^((5*k+34+j)*(4*2^(6*k+43))) := by
    have hb : 10 * (2:ℝ)^(4*k+30+j) * (1+s) ≤ 2^(5*k+34+j) := by
      calc 10 * (2:ℝ)^(4*k+30+j) * (1+s) ≤ 16 * (2:ℝ)^(4*k+30+j) * 2^k := by
            gcongr; norm_num
        _ = 2^(5*k+34+j) := by ring_nf
    generalize 4*2^(6*k+43) = m
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hb m
  have hC : Real.exp (20 * Real.pi * (2:ℝ)^(2*k+20) * s * (1 + s) * (2:ℝ)^(4*k+30+j)) ≤
      2^(120*2^(4*k+20)*2^(4*k+30+j)) := by
    set n : ℕ := 10*2^(4*k+20)*2^(4*k+30+j) with hn
    have hx : 20 * Real.pi * (2:ℝ)^(2*k+20) * s * (1 + s) * (2:ℝ)^(4*k+30+j) ≤
        (n:ℝ) * (2 * Real.pi) := by
      have hss : s * (1 + s) ≤ 2^k * 2^k := by
        apply mul_le_mul hs2 hk (by linarith) (by positivity)
      have : (n:ℝ) * (2 * Real.pi) =
          20 * Real.pi * (2:ℝ)^(2*k+20) * (2^k * 2^k) * (2:ℝ)^(4*k+30+j) := by
        rw [hn]; push_cast; ring_nf
      rw [this]
      have hpi := Real.pi_pos
      have e : 20 * Real.pi * (2:ℝ)^(2*k+20) * s * (1 + s) * (2:ℝ)^(4*k+30+j) =
          (20 * Real.pi * (2:ℝ)^(2*k+20)) * (s * (1 + s)) * (2:ℝ)^(4*k+30+j) := by ring
      rw [e]
      gcongr
    calc Real.exp _ ≤ Real.exp ((n:ℝ) * (2 * Real.pi)) := Real.exp_le_exp.mpr hx
      _ = Real.exp (2 * Real.pi) ^ n := Real.exp_nat_mul _ _
      _ ≤ ((2:ℝ)^12) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le exp_two_pi_le n
      _ = 2^(120*2^(4*k+20)*2^(4*k+30+j)) := by rw [← pow_mul, hn]; ring_nf
  have hD : s^(6 * 2^(2*k+20) * 2^(4*k+30+j)) ≤ (2:ℝ)^(6*2^(4*k+20)*2^(4*k+30+j)) := by
    calc s^(6 * 2^(2*k+20) * 2^(4*k+30+j)) ≤ ((2:ℝ)^k)^(6 * 2^(2*k+20) * 2^(4*k+30+j)) :=
          pow_le_pow_left₀ (by linarith) hs2 _
      _ = 2^(k*(6 * 2^(2*k+20) * 2^(4*k+30+j))) := by rw [← pow_mul]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        have hk1 : k < 2^k := Nat.lt_two_pow_self
        have : 2^(4*k+20) = 2^k * 2^(3*k+20) := by rw [← pow_add]; ring_nf
        have h3 : 2^(2*k+20) ≤ 2^(3*k+20) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [this]
        have := Nat.mul_le_mul hk1.le h3
        calc k * (6 * 2 ^ (2 * k + 20) * 2 ^ (4 * k + 30 + j))
            = 6 * (k * 2 ^ (2 * k + 20)) * 2 ^ (4 * k + 30 + j) := by ring
          _ ≤ 6 * (2^k * 2^(3*k+20)) * 2 ^ (4 * k + 30 + j) := by gcongr
          _ = _ := by ring
  have hlt := nat_ineq k j
  have hs0 : (0:ℝ) ≤ s := by linarith
  calc ((2:ℝ)^(6*k+43) * 2^(2*k+20))^4 * (10 * (2:ℝ)^(4*k+30+j) * (1+s))^(4*2^(6*k+43)) *
        Real.exp (20 * Real.pi * (2:ℝ)^(2*k+20) * s * (1 + s) * (2:ℝ)^(4*k+30+j)) *
        s^(6 * 2^(2*k+20) * 2^(4*k+30+j))
      ≤ 2^(32*k+252) * 2^((5*k+34+j)*(4*2^(6*k+43))) * 2^(120*2^(4*k+20)*2^(4*k+30+j)) *
          2^(6*2^(4*k+20)*2^(4*k+30+j)) := by
        rw [hA]
        apply mul_le_mul _ hD (by positivity) (by positivity)
        apply mul_le_mul _ hC (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 2^(32*k+252 + (5*k+34+j)*(4*2^(6*k+43)) + 126*2^(4*k+20)*2^(4*k+30+j)) := by
        rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    _ < 2^((2^(4*k+30+j))^2) := pow_lt_pow_right₀ (by norm_num) hlt


end

section
def GSspec : Prop := ∀ a b : ℤ, ¬ IsSquare (a ^ 2 + b ^ 2) →
    ¬ (Real.sqrt ((a:ℝ)^2 + b^2) * Real.cos (2 * Real.pi * Real.sqrt ((a:ℝ)^2 + b^2)) = a ∧
       Real.sqrt ((a:ℝ)^2 + b^2) * Real.sin (2 * Real.pi * Real.sqrt ((a:ℝ)^2 + b^2)) = b)

theorem red (H : GSspec) : ∀ n : ℕ, 1 ≤ n → ∀ a b : ℤ, ((a : ℝ), (b : ℝ)) ∈ OMA.S_oeis_a355760.outerBoundary n →
    b = 0 ∧ 0 ≤ a := by
  intro n hn a b hab
  rcases hab with ⟨t, ⟨ht1, ht2⟩, he⟩ | ⟨hb, h1, _⟩
  · simp only [OMA.S_oeis_a355760.spiral, Prod.mk.injEq] at he
    obtain ⟨ha, hb⟩ := he
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have t0 : 0 ≤ t := by linarith
    have hsq : (a:ℝ)^2 + b^2 = t^2 := by
      rw [← ha, ← hb]; nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    have hst : Real.sqrt ((a:ℝ)^2 + b^2) = t := by rw [hsq]; exact Real.sqrt_sq t0
    by_cases hS : IsSquare (a ^ 2 + b ^ 2)
    · obtain ⟨m, hm⟩ := hS
      have hm' : ((a:ℝ)^2 + b^2) = ((|m| : ℤ):ℝ)^2 := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) = ((m * m : ℤ) : ℝ) := by rw [hm]
        push_cast at this; rw [this]; rw [Int.cast_abs, sq_abs]; ring
      have htm : t = ((|m| : ℤ):ℝ) := by
        rw [← hst, hm']; exact Real.sqrt_sq (by positivity)
      have hc : Real.cos (2 * Real.pi * t) = 1 := by
        rw [htm, show 2 * Real.pi * ((|m|:ℤ):ℝ) = ((|m|:ℤ):ℝ) * (2 * Real.pi) by ring]
        exact Real.cos_int_mul_two_pi _
      have hs : Real.sin (2 * Real.pi * t) = 0 := by
        rw [htm, show 2 * Real.pi * ((|m|:ℤ):ℝ) = ((2*|m|:ℤ):ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi _
      rw [hs, mul_zero] at hb; rw [hc, mul_one] at ha
      constructor
      · exact_mod_cast hb.symm
      · have : (0:ℝ) ≤ a := by rw [← ha]; exact t0
        exact_mod_cast this
    · exact absurd ⟨by rw [hst]; exact ha, by rw [hst]; exact hb⟩ (H a b hS)
  · refine ⟨by simpa using hb, ?_⟩
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have : (0:ℝ) ≤ a := by simp at h1; linarith
    exact_mod_cast this


end

section
open Complex Real

theorem bridge (s : ℝ) (hs1 : 1 ≤ s) (H L T T0 : ℕ) (hT0T : T0 ≤ T) (hT0 : 1 ≤ T0) (C : ℝ)
    (hC : C = ((H * L : ℕ) : ℝ) * ((T0 * (1 + s)) ^ H * s ^ (L * T0))) (X : ℝ)
    (hX : ((H * L : ℕ) : ℝ) ^ 4 * (10 * (T : ℝ) * (1 + s)) ^ (4 * H) *
      Real.exp (20 * π * (L : ℝ) * s * (1 + s) * (T : ℝ)) * s ^ (6 * L * T) < X) :
    (((H * L : ℕ) : ℝ) * C) ^ 2 * (2 * T * (1 + s)) ^ H * (10 * T * (1 + s)) ^ H *
      Real.exp (2 * π * L * s * (10 * T * (1 + s))) * s ^ (2 * (2 * T * L)) < X := by
  refine lt_of_le_of_lt ?_ hX
  set σ := 1 + s with hσ
  set P : ℝ := ((H * L : ℕ) : ℝ)
  have hP : 0 ≤ P := by positivity
  have hT0r : (T0 : ℝ) ≤ T := by exact_mod_cast hT0T
  have hT1 : (1 : ℝ) ≤ T0 := by exact_mod_cast hT0
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have hC' : C ≤ P * ((T * σ) ^ H * s ^ (L * T)) := by
    rw [hC]
    gcongr
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hexp : Real.exp (2 * π * L * s * (10 * T * σ)) = Real.exp (20 * π * L * s * σ * T) := by
    congr 1; ring
  rw [hexp]
  have hTs : (T : ℝ) * σ ≤ 10 * T * σ := by nlinarith
  have h2Ts : 2 * (T : ℝ) * σ ≤ 10 * T * σ := by nlinarith
  have hTs0 : 0 ≤ (T : ℝ) * σ := by positivity
  calc (P * C) ^ 2 * (2 * T * σ) ^ H * (10 * T * σ) ^ H *
        Real.exp (20 * π * L * s * σ * T) * s ^ (2 * (2 * T * L))
      ≤ (P * (P * ((T * σ) ^ H * s ^ (L * T)))) ^ 2 * (10 * T * σ) ^ H * (10 * T * σ) ^ H *
        Real.exp (20 * π * L * s * σ * T) * s ^ (2 * (2 * T * L)) := by gcongr
    _ ≤ (P * (P * ((10 * T * σ) ^ H * s ^ (L * T)))) ^ 2 * (10 * T * σ) ^ H * (10 * T * σ) ^ H *
        Real.exp (20 * π * L * s * σ * T) * s ^ (2 * (2 * T * L)) := by gcongr
    _ = P ^ 4 * (10 * T * σ) ^ (4 * H) * Real.exp (20 * π * L * s * σ * T) *
        s ^ (6 * L * T) := by
          rw [show 4 * H = H + H + H + H by ring, show 6 * L * T = L * T + L * T + 2 * (2 * T * L) by ring]
          simp only [pow_add, mul_pow]; ring

theorem pow_identity (p q : ℕ) (hpq : p ≤ q) :
    2 ^ (2 * q - p + 3) * 2 ^ p = 8 * (2 ^ q) ^ 2 := by
  rw [← pow_add, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  congr 1; omega

theorem GSspec_proof : GSspec := by
  intro a b hsq h
  -- N
  have hNnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  set N : ℕ := (a ^ 2 + b ^ 2).toNat with hNdef
  have hNZ : ((N : ℤ)) = a ^ 2 + b ^ 2 := Int.toNat_of_nonneg hNnn
  have hNR : ((N : ℝ)) = (a : ℝ) ^ 2 + b ^ 2 := by exact_mod_cast hNZ
  have hNsq : ¬ IsSquare N := by
    rintro ⟨m, hm⟩
    apply hsq; refine ⟨m, ?_⟩; rw [← hNZ, hm]; push_cast; ring
  set s : ℝ := Real.sqrt ((a : ℝ) ^ 2 + b ^ 2) with hsdef
  have hsN0 : s = Real.sqrt N := by rw [hNR]
  have hsI : Irrational s := by rw [hsN0]; exact irrational_sqrt_natCast_iff.mpr hNsq
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exact absurd ⟨0, by rw [h0]⟩ hNsq
    · exact h0
  have hs1 : 1 ≤ s := by
    rw [hsN0]; rw [Real.one_le_sqrt]; exact_mod_cast hN1
  have hs0 : 0 ≤ s := by linarith
  have hss : s * s = N := by rw [hsN0]; exact Real.mul_self_sqrt (by positivity)
  have hsN : ((s : ℂ)) ^ 2 = N := by rw [sq]; exact_mod_cast hss
  have hsN' : ((-s : ℝ) : ℂ) ^ 2 = N := by push_cast; rw [neg_sq]; exact hsN
  obtain ⟨hca, hsb⟩ := h
  set γ : GaussianInt := ⟨a, b⟩
  have hexpI : cexp (2 * π * I * s) = ((Real.cos (2 * π * s) : ℝ) : ℂ) +
      ((Real.sin (2 * π * s) : ℝ) : ℂ) * I := by
    rw [show (2 * π * I * s : ℂ) = ((2 * π * s : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I]
    push_cast; ring
  have hγ : GaussianInt.toComplex γ = s * cexp (2 * π * I * s) := by
    have e1 : ((a : ℤ) : ℂ) = (s : ℂ) * ((Real.cos (2 * π * s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_intCast, ← hca]; push_cast; ring
    have e2 : ((b : ℤ) : ℂ) = (s : ℂ) * ((Real.sin (2 * π * s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_intCast, ← hsb]; push_cast; ring
    rw [GaussianInt.toComplex_def', hexpI, e1, e2]; ring
  have hwn : ‖cexp (2 * π * I * s)‖ = 1 := by
    rw [show (2 * π * I * s : ℂ) = ((2 * π * s : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hγn : ‖GaussianInt.toComplex γ‖ = s := by
    rw [hγ, norm_mul, hwn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0, mul_one]
  set w := cexp (2 * π * I * s) with hw
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hwr : ∀ n : ℕ, 0 < n → w ^ n ≠ 1 := by
    intro n hn hwn1
    rw [hw, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hwn1
    obtain ⟨m, hm⟩ := hwn1
    have hpi : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (n : ℂ) * s = m := by
      have := hm; field_simp at this; linear_combination this
    have hr : (n : ℝ) * s = m := by exact_mod_cast this
    apply hsI
    refine ⟨(m : ℚ) / n, ?_⟩
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp; linarith
  -- parameters
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 + s) (by norm_num : (1 : ℝ) < 2)
  have hk' : 1 + s ≤ 2 ^ k := hk.le
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * k + 20 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 4 * k + 30 := ⟨_, rfl⟩
  have hpq : p ≤ q := by omega
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 2 ^ p := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ (2 * q - p + 3) := ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℕ, T0 = 2 ^ q := ⟨_, rfl⟩
  have hHL : H * L = 8 * T0 ^ 2 := by
    rw [hH, hL, hT0]; exact pow_identity p q hpq
  have hT0pos : 0 < T0 := by rw [hT0]; positivity
  set E0 := L * T0
  obtain ⟨c, hc0, hcV, hcb⟩ := siegel_apply N s hs1 hsN hsN' γ hγn H L T0 E0 hT0pos
    (by rw [hHL]) le_rfl (T0 * (1 + s)) (by
      have : (1 : ℝ) ≤ T0 := by exact_mod_cast hT0pos
      nlinarith) le_rfl
  set C : ℝ := ((H * L : ℕ) : ℝ) * ((T0 * (1 + s)) ^ H * s ^ (L * T0)) with hC
  have hsE : ∀ E : ℕ, (s : ℂ) ^ E ≠ 0 := fun E => pow_ne_zero _ (by exact_mod_cast (by linarith : s ≠ 0))
  have base : ∀ m1 m2 : ℕ, m1 < T0 → m2 < T0 → Fc s H L c ((m1 : ℂ) + m2 * s) = 0 := by
    intro m1 m2 h1 h2
    have := emb_Vel N s hsN γ hγ H L E0 m1 m2 (Nat.mul_le_mul_left _ h1.le) c
    rw [hcV m1 m2 h1 h2, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (hsE _)
  have ind : ∀ j : ℕ, ∀ m1 m2 : ℕ, m1 < 2 ^ (q + j) → m2 < 2 ^ (q + j) →
      Fc s H L c ((m1 : ℂ) + m2 * s) = 0 := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero, ← hT0]; exact base
    | succ j ih =>
      have hT : 0 < 2 ^ (q + j) := by positivity
      have h2 : 2 ^ (q + (j + 1)) = 2 * 2 ^ (q + j) := by rw [← add_assoc, pow_succ]; ring
      rw [h2]
      refine step N s hs1 hsI hsN hsN' γ hγ hγn H L (2 ^ (q + j)) hT c C hcb ?_ ih
      apply bridge s hs1 H L (2 ^ (q + j)) T0 (by rw [hT0]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
        hT0pos C hC
      have := numerics s hs1 k hk' j
      rw [← hp, ← hq, ← hH, ← hL, sq] at this
      rw [hHL] at this ⊢
      exact this
  -- final: zero estimate
  have hJ : q + (q - p + 3) = 2 * q - p + 3 := by omega
  have hfin := ind (q - p + 3)
  rw [hJ] at hfin
  have hcz := zero_est H L s (by linarith) w hw0 hwr (fun i => (c i : ℂ)) (by
    intro m1 hm1 m2 hm2
    have hLH : L ≤ 2 ^ (2 * q - p + 3) := by rw [hL]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hfin m1 m2 (lt_of_lt_of_le hm1 hLH) (hH ▸ hm2)
    rw [← this]; unfold Fc
    apply Finset.sum_congr rfl; intro i _
    rw [exp_grid N s (by exact_mod_cast hss) (i.2 : ℕ) m1 m2])
  apply hc0
  funext i
  have := congrFun hcz i
  simpa using this

end

end OMA.Aux355760

theorem OMA.solution : type_of% @OMA.S_oeis_a355760.main := by
  intro n hn a b hab
  exact OMA.Aux355760.red OMA.Aux355760.GSspec_proof n hn a b hab
