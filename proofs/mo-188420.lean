import OMAStatements.S_mo_188420

open Set Filter Topology
open scoped BigOperators Classical

namespace MO188420


/-! ## Module 1: Intrinsic `HasContLog`/`RankOne`, Half-Plane `Complex.log`, Winding & Core Lemmas 1–2 -/

def HasContLog {X : Type*} [TopologicalSpace X] (f : X → ℂ) : Prop :=
  ∃ g : X → ℂ, Continuous g ∧ ∀ x : X, Complex.exp (g x) = f x

def RankOne (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f₀ : X → ℂ, Continuous f₀ ∧ (∀ x, f₀ x ≠ 0) ∧ ¬ HasContLog f₀ ∧
    ∀ f : X → ℂ, Continuous f → (∀ x, f x ≠ 0) →
      ∃ k : ℤ, HasContLog (fun x => f x * (f₀ x) ^ (-k))

lemma hasContLog_one {X : Type*} [TopologicalSpace X] :
    HasContLog (fun _ : X => (1 : ℂ)) :=
  ⟨fun _ => 0, continuous_const, fun _ => Complex.exp_zero⟩

lemma hasContLog_mul {X : Type*} [TopologicalSpace X] {f₁ f₂ : X → ℂ}
    (h₁ : HasContLog f₁) (h₂ : HasContLog f₂) :
    HasContLog (fun x => f₁ x * f₂ x) := by
  obtain ⟨g₁, hc₁, he₁⟩ := h₁
  obtain ⟨g₂, hc₂, he₂⟩ := h₂
  exact ⟨fun x => g₁ x + g₂ x, hc₁.add hc₂, fun x => by rw [Complex.exp_add, he₁, he₂]⟩

lemma hasContLog_inv {X : Type*} [TopologicalSpace X] {f : X → ℂ} (h : HasContLog f) :
    HasContLog (fun x => (f x)⁻¹) := by
  obtain ⟨g, hc, he⟩ := h
  exact ⟨fun x => -g x, hc.neg, fun x => by rw [Complex.exp_neg, he]⟩

lemma hasContLog_zpow {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (h : HasContLog f) (k : ℤ) :
    HasContLog (fun x => (f x) ^ k) := by
  obtain ⟨g, hc, he⟩ := h
  exact ⟨fun x => (k : ℂ) * g x, continuous_const.mul hc, fun x => by
    dsimp only
    rw [Complex.exp_int_mul, he]⟩

lemma hasContLog_prod {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (f : ι → X → ℂ)
    (h : ∀ i ∈ s, HasContLog (f i)) :
    HasContLog (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasContLog_one
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hm := hasContLog_mul h1 h2
    simpa [Finset.prod_insert ha] using hm

lemma hasContLog_comp_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {f : Y → ℂ} :
    HasContLog (f ∘ e) ↔ HasContLog f := by
  constructor
  · rintro ⟨g, hc, he⟩
    exact ⟨g ∘ e.symm, hc.comp e.symm.continuous, fun y => by simpa using he (e.symm y)⟩
  · rintro ⟨g, hc, he⟩
    exact ⟨g ∘ e, hc.comp e.continuous, fun x => he (e x)⟩

lemma rankOne_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : RankOne X) : RankOne Y := by
  obtain ⟨f₀, hf₀_c, hf₀_ne, hf₀_nlog, hgen⟩ := hX
  refine ⟨f₀ ∘ e.symm, hf₀_c.comp e.symm.continuous, fun y => hf₀_ne (e.symm y), ?_, ?_⟩
  · intro hlog
    apply hf₀_nlog
    obtain ⟨g, hg_c, hg_e⟩ := hlog
    exact ⟨g ∘ e, hg_c.comp e.continuous, fun x => by simpa using hg_e (e x)⟩
  · intro f hf_c hf_ne
    obtain ⟨k, hk⟩ := hgen (f ∘ e) (hf_c.comp e.continuous) (fun x => hf_ne (e x))
    refine ⟨k, ?_⟩
    obtain ⟨g, hg_c, hg_e⟩ := hk
    exact ⟨g ∘ e.symm, hg_c.comp e.symm.continuous, fun y => by simpa using hg_e (e.symm y)⟩

lemma rankOne_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : RankOne X ↔ RankOne Y :=
  ⟨rankOne_of_homeomorph e, rankOne_of_homeomorph e.symm⟩

/-! ### Open-half-plane `Complex.log` helpers -/

lemma im_int_mul_two_pi_I (k : ℤ) :
    ((k : ℂ) * (2 * Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
  have h : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  simp only [Complex.mul_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, sub_zero]

lemma abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (hz : 0 < z.re) : |z.arg| < Real.pi / 2 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hcos : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg hz0]
    exact div_pos hz (norm_pos_iff.mpr hz0)
  rw [abs_lt]
  constructor
  · by_contra hle
    push Not at hle
    have h1 : Real.pi / 2 ≤ -z.arg := by linarith
    have h2 : -z.arg ≤ Real.pi := by linarith [Complex.neg_pi_lt_arg z]
    have hnp : Real.cos (-z.arg) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at hnp
    linarith
  · by_contra hle
    push Not at hle
    have hnp : Real.cos z.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [Complex.arg_le_pi z, Real.pi_pos])
    linarith

lemma div_mem_slitPlane_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    z / w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro ⟨hre, him⟩
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hz_eq : z = ((z / w).re : ℂ) * w := by
    have h1 : z / w = ((z / w).re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [← h1, div_mul_cancel₀ _ hw0]
  have hre_z : z.re = (z / w).re * w.re := by
    calc z.re = (((z / w).re : ℂ) * w).re := congr_arg Complex.re hz_eq
      _ = (z / w).re * w.re := by simp
  nlinarith

lemma log_div_eq_sub_of_re_pos {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log (z / w) = Complex.log z - Complex.log w := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hdiv0 : z / w ≠ 0 := div_ne_zero hz0 hw0
  have hexp : Complex.exp (Complex.log (z / w)) = Complex.exp (Complex.log z - Complex.log w) := by
    rw [Complex.exp_sub, Complex.exp_log hdiv0, Complex.exp_log hz0, Complex.exp_log hw0]
  have hz_arg : |z.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hz
  have hw_arg : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hw
  have hdiff_im : |(Complex.log z - Complex.log w).im| < Real.pi := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    calc |z.arg - w.arg| ≤ |z.arg| + |w.arg| := abs_sub _ _
      _ < Real.pi / 2 + Real.pi / 2 := add_lt_add hz_arg hw_arg
      _ = Real.pi := by ring
  have hlog_im_lt : |(Complex.log (z / w)).im| < Real.pi := by
    rw [Complex.log_im]
    have hsp := div_mem_slitPlane_of_re_pos hz hw
    have hne : (z / w).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hsp
    have h1 := Complex.neg_pi_lt_arg (z / w)
    have h2 := Complex.arg_le_pi (z / w)
    exact abs_lt.mpr ⟨h1, lt_of_le_of_ne h2 hne⟩
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have him_eq : (Complex.log (z / w)).im =
      (Complex.log z - Complex.log w).im + (k : ℝ) * (2 * Real.pi) := by
    have h1 := congr_arg Complex.im hk
    rw [Complex.add_im, im_int_mul_two_pi_I] at h1
    exact h1
  have hk0 : k = 0 := by
    have hbound : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      have : (k : ℝ) * (2 * Real.pi) = (Complex.log (z / w)).im - (Complex.log z - Complex.log w).im := by
        linarith
      rw [this]
      calc |(Complex.log (z / w)).im - (Complex.log z - Complex.log w).im|
          ≤ |(Complex.log (z / w)).im| + |(Complex.log z - Complex.log w).im| := abs_sub _ _
        _ < Real.pi + Real.pi := add_lt_add hlog_im_lt hdiff_im
        _ = 2 * Real.pi := by ring
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hbound
    have hk_lt1 : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    have hk_int : |k| < 1 := by exact_mod_cast hk_lt1
    have ⟨hlo, hhi⟩ := abs_lt.mp hk_int
    omega
  rw [hk, hk0]; simp

lemma log_div_of_rotated_re_pos {u z w : ℂ} (hu : u ≠ 0) (hz : 0 < (u * z).re) (hw : 0 < (u * w).re) :
    z / w ∈ Complex.slitPlane ∧
      Complex.log (z / w) = Complex.log (u * z) - Complex.log (u * w) := by
  have hrew : z / w = (u * z) / (u * w) := (mul_div_mul_left z w hu).symm
  rw [hrew]
  exact ⟨div_mem_slitPlane_of_re_pos hz hw, log_div_eq_sub_of_re_pos hz hw⟩

lemma log_div_add_of_rotated_re_pos {u a b c : ℂ} (hu : u ≠ 0)
    (ha : 0 < (u * a).re) (hb : 0 < (u * b).re) (hc : 0 < (u * c).re) :
    Complex.log (b / a) + Complex.log (c / b) = Complex.log (c / a) := by
  rw [(log_div_of_rotated_re_pos hu hb ha).2, (log_div_of_rotated_re_pos hu hc hb).2,
    (log_div_of_rotated_re_pos hu hc ha).2]
  ring

lemma div_mem_slitPlane_of_norm_sub_lt {z w : ℂ} (h : ‖z - w‖ < ‖w‖) :
    z / w ∈ Complex.slitPlane := by
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, norm_zero, sub_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg z))
  have h1 : ‖z / w - 1‖ < 1 := by
    rw [show z / w - 1 = (z - w) / w by field_simp [hw0], norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hw0)).mpr h
  have hre : 0 < (z / w).re := by
    have hre_sub : |(z / w - 1).re| ≤ ‖z / w - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re, abs_le] at hre_sub
    linarith
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)

lemma continuousWithinAt_log_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (hsp : f x ∈ Complex.slitPlane) :
    ContinuousWithinAt (fun y => Complex.log (f y)) s x :=
  ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := f)
    (Complex.differentiableAt_log hsp).continuousAt hf

lemma continuousAt_log_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (hsp : f x ∈ Complex.slitPlane) :
    ContinuousAt (fun y => Complex.log (f y)) x :=
  ContinuousAt.comp (g := Complex.log) (f := f)
    (Complex.differentiableAt_log hsp).continuousAt hf

/-! ### Continuous Tietze extension `ℂ` from closed subsets -/

lemma exists_continuous_extension_complex {s : Set ℂ} (hs : IsClosed s) {g : ↥s → ℂ}
    (hg : Continuous g) :
    ∃ G : ℂ → ℂ, Continuous G ∧ ∀ z : ↥s, G z.1 = g z := by
  let gRe : C(↥s, ℝ) := ⟨fun z => (g z).re, Complex.continuous_re.comp hg⟩
  let gIm : C(↥s, ℝ) := ⟨fun z => (g z).im, Complex.continuous_im.comp hg⟩
  obtain ⟨GRe, hGRe⟩ := gRe.exists_restrict_eq hs
  obtain ⟨GIm, hGIm⟩ := gIm.exists_restrict_eq hs
  refine ⟨fun z => (GRe z : ℂ) + (GIm z : ℂ) * Complex.I, ?_, ?_⟩
  · fun_prop
  · intro z
    have h1 : GRe z.1 = (g z).re := congr_arg (fun f : C(↥s, ℝ) => f z) hGRe
    have h2 : GIm z.1 = (g z).im := congr_arg (fun f : C(↥s, ℝ) => f z) hGIm
    apply Complex.ext
    · simp [h1]
    · simp [h2]

/-! ### Elementary Winding Number of Continuous Loops on `[0, 1]` -/

/-- Stepwise complex log sum along a uniform `n`-step partition of `[0, 1]`. -/
noncomputable def windSum (γ : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n,
    Complex.log (γ (((j + 1 : ℕ) : ℝ) / (n : ℝ)) / γ ((j : ℝ) / (n : ℝ)))

lemma exp_windSum {γ : ℝ → ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hloop : γ 1 = γ 0) (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    Complex.exp (windSum γ n) = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem : ∀ j ≤ n, ((j : ℝ) / (n : ℝ)) ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj)⟩
  unfold windSum
  rw [Complex.exp_sum]
  have hterm : ∀ j ∈ Finset.range n,
      Complex.exp (Complex.log (γ (((j + 1 : ℕ) : ℝ) / (n : ℝ)) / γ ((j : ℝ) / (n : ℝ)))) =
        γ (((j + 1 : ℕ) : ℝ) / (n : ℝ)) / γ ((j : ℝ) / (n : ℝ)) := by
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    exact Complex.exp_log (div_ne_zero (hne _ (hmem (j + 1) hjlt)) (hne _ (hmem j (Nat.le_of_lt hjlt))))
  rw [Finset.prod_congr rfl hterm]
  have htele : ∀ k ≤ n,
      ∏ j ∈ Finset.range k, (γ (((j + 1 : ℕ) : ℝ) / (n : ℝ)) / γ ((j : ℝ) / (n : ℝ))) =
        γ ((k : ℝ) / (n : ℝ)) / γ 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [div_self (hne 0 ⟨le_rfl, zero_le_one⟩)]
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hk)]
      have hne_k : γ ((k : ℝ) / (n : ℝ)) ≠ 0 := hne _ (hmem k (Nat.le_of_succ_le hk))
      field_simp [hne_k]
  rw [htele n le_rfl, div_self hn0, hloop, div_self (hne 0 ⟨le_rfl, zero_le_one⟩)]

lemma sum_range_mul_blocks (f : ℕ → ℂ) (m n : ℕ) :
    ∑ k ∈ Finset.range (m * n), f k =
      ∑ j ∈ Finset.range n, ∑ r ∈ Finset.range m, f (j * m + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring_nf

/-- Subdivision invariance: if `γ` varies by `< ‖γ t‖ / 2` on every `1/n`-step, then `windSum γ (m * n) = windSum γ n`. -/
lemma windSum_mul_eq {γ : ℝ → ℂ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsmall : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| ≤ 1 / (n : ℝ) →
      ‖γ t - γ s‖ < ‖γ s‖ / 2) :
    windSum γ (m * n) = windSum γ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h0 => by
    have h := hsmall t ht t ht (by simp)
    simp [h0] at h
  have hmem : ∀ {N : ℕ} (_ : 1 ≤ N) {k : ℕ} (_ : k ≤ N), ((k : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    fun {_} hN {_} hk => ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
  unfold windSum
  rw [sum_range_mul_blocks]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < n := Finset.mem_range.mp hj
  set s₀ : ℝ := (j : ℝ) / (n : ℝ)
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := hmem hn (Nat.le_of_lt hjlt)
  have hu_ne : (γ s₀)⁻¹ ≠ 0 := inv_ne_zero (hne s₀ hs₀)
  have hre_pos : ∀ r ≤ m, 0 < ((γ s₀)⁻¹ * γ (((j * m + r : ℕ) : ℝ) / ((m * n : ℕ) : ℝ))).re := by
    intro r hr
    set t : ℝ := ((j * m + r : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)
    have ht : t ∈ Icc (0 : ℝ) 1 := hmem (Nat.mul_pos hm hn) (by nlinarith)
    have hdiff : |s₀ - t| ≤ 1 / (n : ℝ) := by
      have hts : t - s₀ = (r : ℝ) / ((m : ℝ) * (n : ℝ)) := by
        simp only [t, s₀]; push_cast; field_simp [hn_pos.ne', hm_pos.ne']; ring
      rw [abs_sub_comm, hts, abs_of_nonneg (by positivity)]
      have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
      calc (r : ℝ) / ((m : ℝ) * (n : ℝ)) ≤ (m : ℝ) / ((m : ℝ) * (n : ℝ)) :=
            div_le_div_of_nonneg_right hr_le (by positivity)
        _ = 1 / (n : ℝ) := by field_simp [hm_pos.ne', hn_pos.ne']
    have hsm := hsmall s₀ hs₀ t ht hdiff
    have hnorm1 : ‖(γ s₀)⁻¹ * γ t - 1‖ < 1 / 2 := by
      have hrew : (γ s₀)⁻¹ * γ t - 1 = (γ t - γ s₀) / γ s₀ := by
        field_simp [hne s₀ hs₀]
      rw [hrew, norm_div]
      exact (div_lt_iff₀ (norm_pos_iff.mpr (hne s₀ hs₀))).mpr (by linarith)
    have hre_le : |((γ s₀)⁻¹ * γ t - 1).re| ≤ ‖(γ s₀)⁻¹ * γ t - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re, abs_le] at hre_le
    linarith
  have hterm : ∀ r ∈ Finset.range m,
      Complex.log (γ (((j * m + r + 1 : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)) /
          γ (((j * m + r : ℕ) : ℝ) / ((m * n : ℕ) : ℝ))) =
        Complex.log ((γ s₀)⁻¹ * γ (((j * m + (r + 1) : ℕ) : ℝ) / ((m * n : ℕ) : ℝ))) -
        Complex.log ((γ s₀)⁻¹ * γ (((j * m + r : ℕ) : ℝ) / ((m * n : ℕ) : ℝ))) := by
    intro r hr
    have hrlt : r < m := Finset.mem_range.mp hr
    exact (log_div_of_rotated_re_pos hu_ne (hre_pos (r + 1) hrlt) (hre_pos r (Nat.le_of_lt hrlt))).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun r =>
    Complex.log ((γ s₀)⁻¹ * γ (((j * m + r : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)))) m]
  have h1 : ((j * m + m : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
    push_cast; field_simp [hm_pos.ne', hn_pos.ne']
  have h0 : ((j * m + 0 : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) = s₀ := by
    simp only [s₀, add_zero]; push_cast; field_simp [hm_pos.ne', hn_pos.ne']
  have h1_pos : 0 < ((γ s₀)⁻¹ * γ (((j + 1 : ℕ) : ℝ) / (n : ℝ))).re := by
    have := hre_pos m le_rfl; rwa [h1] at this
  have h0_pos : 0 < ((γ s₀)⁻¹ * γ s₀).re := by
    have := hre_pos 0 (Nat.zero_le m); rwa [h0] at this
  rw [h1, h0]
  exact (log_div_of_rotated_re_pos hu_ne h1_pos h0_pos).2.symm

/-- Homotopy invariance: if `H : ℝ × ℝ → ℂ` is continuous and nowhere zero on `[0, 1] × [0, 1]`
with `H(s, 1) = H(s, 0)` for all `s ∈ [0, 1]`, then the fine-partition winding sums of `H(0, ·)`
and `H(1, ·)` are equal. -/
lemma windSum_homotopy_eq {H : ℝ × ℝ → ℂ}
    (hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hH_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ≠ 0)
    (hH_loop : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (s, 0)) :
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        |t₁ - t₂| ≤ 1 / (N : ℝ) → ‖H (s, t₂) - H (s, t₁)‖ < ‖H (s, t₁)‖ / 2) ∧
      windSum (fun t => H (0, t)) N = windSum (fun t => H (1, t)) N := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne_set : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hcomp.exists_isMinOn hne_set hH_cont.norm
  set c : ℝ := ‖H p₀‖
  have hc : 0 < c := norm_pos_iff.mpr (hH_ne p₀ hp₀)
  have hH_ge : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, c ≤ ‖H p‖ := fun p hp => hmin hp
  have huc : UniformContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hcomp.uniformContinuousOn_of_continuous hH_cont
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (c / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1N_lt : 1 / (N : ℝ) < δ := by
    have hle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N₀ 1
    exact (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ hδ).mp hN₀ |> fun h => by nlinarith)
  have hsmall : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      |t₁ - t₂| ≤ 1 / (N : ℝ) → ‖H (s, t₂) - H (s, t₁)‖ < ‖H (s, t₁)‖ / 2 := by
    intro s hs t₁ ht₁ t₂ ht₂ hd
    have hdist : dist (s, t₂) (s, t₁) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right (by positivity), Real.dist_eq, abs_sub_comm]
      exact hd.trans_lt h1N_lt
    have h1 := hδ_uc (s, t₂) ⟨hs, ht₂⟩ (s, t₁) ⟨hs, ht₁⟩ hdist
    rw [dist_eq_norm] at h1
    have hge := hH_ge (s, t₁) ⟨hs, ht₁⟩
    linarith
  refine ⟨N, hN1, hsmall, ?_⟩
  -- `s ↦ windSum (fun t => H (s, t)) N` is continuous on `[0, 1]` and takes values in `2πi ℤ`, hence constant!
  let Φ : ℝ → ℂ := fun s => windSum (fun t => H (s, t)) N
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
    unfold Φ windSum
    refine continuousOn_finsetSum _ fun j hj => ?_
    have hjlt : j < N := Finset.mem_range.mp hj
    have ht1 : ((j : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast Nat.le_of_lt hjlt)⟩
    have ht2 : (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hjlt)⟩
    have hq_cont : ContinuousOn (fun s => H (s, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (s, (j : ℝ) / (N : ℝ))) (Icc 0 1) :=
      (hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, ht2⟩).div
        (hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, ht1⟩)
        fun s hs => hH_ne _ ⟨hs, ht1⟩
    intro s hs
    have hdiff : |(j : ℝ) / (N : ℝ) - ((j + 1 : ℕ) : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
      have : (j : ℝ) / (N : ℝ) - ((j + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
        push_cast; field_simp [hNpos.ne']; ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
    have hsp : H (s, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) / H (s, (j : ℝ) / (N : ℝ)) ∈ Complex.slitPlane :=
      div_mem_slitPlane_of_norm_sub_lt (lt_of_lt_of_le (hsmall s hs _ ht1 _ ht2 hdiff) (by linarith [norm_nonneg (H (s, (j : ℝ) / (N : ℝ)))]))
    exact continuousWithinAt_log_comp (hq_cont s hs) hsp
  have hΦ_exp : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (Φ s) = 1 := fun s hs =>
    exp_windSum hN1 (hH_loop s hs) fun t ht => hH_ne (s, t) ⟨hs, ht⟩
  have hΦ_im_int : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, Φ s = (k : ℂ) * (2 * Real.pi * Complex.I) := fun s hs =>
    Complex.exp_eq_one_iff.mp (hΦ_exp s hs)
  -- Since `Φ` is continuous on the connected set `Icc 0 1`, `s ↦ (Φ s).im / (2 * π)` is continuous and `ℤ`-valued ⇒ constant!
  let ψ : ℝ → ℝ := fun s => (Φ s).im / (2 * Real.pi)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    (Complex.continuous_im.comp_continuousOn hΦ_cont).div_const _
  have hψ_int : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, ψ s = (k : ℝ) := fun s hs => by
    obtain ⟨k, hk⟩ := hΦ_im_int s hs
    refine ⟨k, ?_⟩
    simp only [ψ, hk, im_int_mul_two_pi_I]
    exact mul_div_cancel_right₀ (k : ℝ) Real.two_pi_pos.ne'
  have hψ_eq : ψ 0 = ψ 1 := by
    by_contra hne
    have hconn : IsPreconnected (ψ '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image ψ hψ_cont
    have h0 : ψ 0 ∈ ψ '' Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
    have h1 : ψ 1 ∈ ψ '' Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
    obtain ⟨k0, hk0⟩ := hψ_int 0 (left_mem_Icc.mpr zero_le_one)
    obtain ⟨k1, hk1⟩ := hψ_int 1 (right_mem_Icc.mpr zero_le_one)
    have hmid_mem : (min (k0 : ℝ) (k1 : ℝ) + 1 / 2) ∈ Icc (min (ψ 0) (ψ 1)) (max (ψ 0) (ψ 1)) := by
      have hk_ne : k0 ≠ k1 := fun h => hne (by rw [hk0, hk1, h])
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have hle : (k0 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hlt
        rw [hk0, hk1, min_eq_left (by linarith), max_eq_right (by linarith)]
        constructor <;> linarith
      · have hle : (k1 : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast hgt
        rw [hk0, hk1, min_eq_right (by linarith), max_eq_left (by linarith)]
        constructor <;> linarith
    have hsub_iv : Icc (min (ψ 0) (ψ 1)) (max (ψ 0) (ψ 1)) ⊆ ψ '' Icc (0 : ℝ) 1 := by
      rcases le_total (ψ 0) (ψ 1) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact hconn.Icc_subset h0 h1
      · rw [min_eq_right hle, max_eq_left hle]
        exact hconn.Icc_subset h1 h0
    obtain ⟨s, hs, hsmid⟩ := hsub_iv hmid_mem
    obtain ⟨ks, hks⟩ := hψ_int s hs
    have : ((ks : ℝ)) = ((min k0 k1 : ℤ) : ℝ) + 1 / 2 := by
      rw [← hks, hsmid]
      simp [Int.cast_min]
    have h2 : (2 * ks : ℤ) = 2 * min k0 k1 + 1 := by
      have h2R : ((2 * ks : ℤ) : ℝ) = ((2 * min k0 k1 + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h2R
    omega
  obtain ⟨k0, hk0⟩ := hΦ_im_int 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨k1, hk1⟩ := hΦ_im_int 1 (right_mem_Icc.mpr zero_le_one)
  have hk_eq : k0 = k1 := by
    have h0' : ψ 0 = (k0 : ℝ) := by
      simp only [ψ, hk0, im_int_mul_two_pi_I]
      exact mul_div_cancel_right₀ (k0 : ℝ) Real.two_pi_pos.ne'
    have h1' : ψ 1 = (k1 : ℝ) := by
      simp only [ψ, hk1, im_int_mul_two_pi_I]
      exact mul_div_cancel_right₀ (k1 : ℝ) Real.two_pi_pos.ne'
    have : (k0 : ℝ) = (k1 : ℝ) := by linarith
    exact_mod_cast this
  rw [show windSum (fun t => H (0, t)) N = Φ 0 from rfl,
    show windSum (fun t => H (1, t)) N = Φ 1 from rfl, hk0, hk1, hk_eq]

lemma windSum_const (c : ℂ) (hc : c ≠ 0) (n : ℕ) : windSum (fun _ => c) n = 0 := by
  unfold windSum
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [div_self hc, Complex.log_one]

lemma windSum_circle_zpow (R : ℝ) (hR : 0 < R) (m : ℤ) {n : ℕ} (hn : 4 * (m.natAbs + 1) ≤ n) :
    windSum (fun t => (R * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) ^ m) n =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold windSum
  have hterm : ∀ j ∈ Finset.range n,
      Complex.log (((R * Complex.exp ((2 * Real.pi * (((j + 1 : ℕ) : ℝ) / (n : ℝ)) : ℝ) * Complex.I)) ^ m) /
        ((R * Complex.exp ((2 * Real.pi * ((j : ℝ) / (n : ℝ)) : ℝ) * Complex.I)) ^ m)) =
      (((m : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    intro j _
    have hdiv : ((R * Complex.exp ((2 * Real.pi * (((j + 1 : ℕ) : ℝ) / (n : ℝ)) : ℝ) * Complex.I)) ^ m) /
        ((R * Complex.exp ((2 * Real.pi * ((j : ℝ) / (n : ℝ)) : ℝ) * Complex.I)) ^ m) =
        Complex.exp ((((m : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      rw [← div_zpow]
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      rw [mul_div_mul_left _ _ hR0, ← Complex.exp_sub, ← Complex.exp_int_mul]
      congr 1
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [hdiv]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero]
      have hm_le : |(m : ℝ)| ≤ (m.natAbs : ℝ) := by simp
      have h4 : (4 : ℝ) * ((m.natAbs : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn
      have hbound : |(m : ℝ) * (2 * Real.pi / (n : ℝ))| < Real.pi := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (n : ℝ))]
        rw [mul_div_assoc', div_lt_iff₀ hn_pos]
        nlinarith [Real.pi_pos]
      linarith [(abs_lt.mp hbound).1]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero]
      have h4 : (4 : ℝ) * ((m.natAbs : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn
      have hbound : |(m : ℝ) * (2 * Real.pi / (n : ℝ))| < Real.pi := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (n : ℝ))]
        rw [mul_div_assoc', div_lt_iff₀ hn_pos]
        have hm_le : |(m : ℝ)| ≤ (m.natAbs : ℝ) := by simp
        nlinarith [Real.pi_pos]
      linarith [(abs_lt.mp hbound).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hnC]

/-! ### Core Lemma 1: Pole Independence via Tietze Pasting & Winding Homotopy -/

lemma frontier_component_subset {α : Set ℂ} (hα : IsClosed α) {p : ℂ} (_hp : p ∈ αᶜ) :
    frontier (connectedComponentIn (αᶜ) p) ⊆ α := by
  have hopen : IsOpen (connectedComponentIn (αᶜ) p) :=
    hα.isOpen_compl.connectedComponentIn
  intro z hz
  by_contra hz_not
  have hz_mem : z ∈ αᶜ := hz_not
  have hopen_z : IsOpen (connectedComponentIn (αᶜ) z) := hα.isOpen_compl.connectedComponentIn
  have hz_in_cl : z ∈ closure (connectedComponentIn (αᶜ) p) := hz.1
  have hne : (connectedComponentIn (αᶜ) z ∩ connectedComponentIn (αᶜ) p).Nonempty :=
    mem_closure_iff.mp hz_in_cl _ hopen_z (mem_connectedComponentIn hz_mem)
  obtain ⟨w, hwz, hwp⟩ := hne
  have heq : connectedComponentIn (αᶜ) z = connectedComponentIn (αᶜ) p :=
    (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwp).symm
  have hz_in_U : z ∈ connectedComponentIn (αᶜ) p := heq ▸ mem_connectedComponentIn hz_mem
  exact hz.2 (hopen.interior_eq.symm ▸ hz_in_U)

/-- **Core Lemma 1:** If `U₁` is a bounded connected component of `αᶜ` with `p₁ ∈ U₁` and `p₂ ∉ closure U₁`,
and `(z - p₁)^m * (z - p₂)^n` has a continuous logarithm on `α`, then `m = 0`. -/
lemma pole_exp_eq_zero_of_hasContLog {α : Set ℂ} (hα : IsCompact α)
    {p₁ p₂ : ℂ} (hp₁ : p₁ ∈ αᶜ) (hU₁_bdd : Bornology.IsBounded (connectedComponentIn (αᶜ) p₁))
    (hp₂_not_cl : p₂ ∉ closure (connectedComponentIn (αᶜ) p₁))
    {m n : ℤ}
    (hlog : HasContLog (fun z : ↥α => (z.1 - p₁) ^ m * (z.1 - p₂) ^ n)) :
    m = 0 := by
  set U₁ := connectedComponentIn (αᶜ) p₁
  have hU₁_open : IsOpen U₁ := hα.isClosed.isOpen_compl.connectedComponentIn
  have hfront : frontier U₁ ⊆ α := frontier_component_subset hα.isClosed hp₁
  obtain ⟨g, hg_cont, hg_exp⟩ := hlog
  obtain ⟨G, hG_cont, hG_ext⟩ := exists_continuous_extension_complex hα.isClosed hg_cont
  -- Paste `exp(G z) * (z - p₂)^(-n)` on `closure U₁` and `(z - p₁)^m` on `U₁ᶜ`
  let Ψ : ℂ → ℂ := fun z =>
    if z ∈ U₁ then Complex.exp (G z) * (z - p₂) ^ (-n) else (z - p₁) ^ m
  have hΨ_cont : Continuous Ψ := by
    have h1 : ContinuousOn (fun z => Complex.exp (G z) * (z - p₂) ^ (-n)) (closure U₁) := by
      refine (Complex.continuous_exp.comp hG_cont).continuousOn.mul ?_
      refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) (-n) ?_
      intro z hz
      exact Or.inl (sub_ne_zero.mpr fun (h : z = p₂) => hp₂_not_cl (h ▸ hz))
    have h2 : ContinuousOn (fun z => (z - p₁) ^ m) U₁ᶜ := by
      refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m ?_
      intro z hz
      exact Or.inl (sub_ne_zero.mpr fun (h : z = p₁) => hz (h ▸ mem_connectedComponentIn hp₁))
    have hagree : ∀ z ∈ closure U₁ ∩ U₁ᶜ,
        Complex.exp (G z) * (z - p₂) ^ (-n) = (z - p₁) ^ m := by
      intro z hz
      have hz_fr : z ∈ frontier U₁ := ⟨hz.1, by rw [hU₁_open.interior_eq]; exact hz.2⟩
      have hz_α : z ∈ α := hfront hz_fr
      have hz_ne_p2 : z - p₂ ≠ 0 := sub_ne_zero.mpr fun h => hp₂_not_cl (h ▸ hz.1)
      rw [hG_ext ⟨z, hz_α⟩, hg_exp ⟨z, hz_α⟩, mul_assoc, ← zpow_add₀ hz_ne_p2, add_neg_cancel,
        zpow_zero, mul_one]
    have h1_Ψ : ContinuousOn Ψ (closure U₁) := h1.congr fun z hz => by
      by_cases hzu : z ∈ U₁
      · simp [Ψ, hzu]
      · simp only [Ψ, if_neg hzu]
        exact (hagree z ⟨hz, hzu⟩).symm
    have h2_Ψ : ContinuousOn Ψ U₁ᶜ := h2.congr fun z hz => by simp only [Ψ, if_neg hz]
    have hunion : ContinuousOn Ψ (closure U₁ ∪ U₁ᶜ) :=
      h1_Ψ.union_of_isClosed h2_Ψ isClosed_closure hU₁_open.isClosed_compl
    have huniv : closure U₁ ∪ U₁ᶜ = univ := by
      ext z; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases h : z ∈ U₁
      · exact Or.inl (subset_closure h)
      · exact Or.inr h
    rwa [huniv, continuousOn_univ] at hunion
  have hΨ_ne : ∀ z : ℂ, Ψ z ≠ 0 := by
    intro z
    by_cases hzu : z ∈ U₁
    · simp only [Ψ, if_pos hzu]
      refine mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ ?_)
      exact sub_ne_zero.mpr fun h => hp₂_not_cl (h ▸ subset_closure hzu)
    · simp only [Ψ, if_neg hzu]
      exact zpow_ne_zero _ (sub_ne_zero.mpr fun h => hzu (h ▸ mem_connectedComponentIn hp₁))
  -- Choose `R > 0` such that `U₁ ⊆ ball 0 R` and `‖p₁‖ < R`
  obtain ⟨R₀, hR₀⟩ := hU₁_bdd.subset_ball 0
  let R : ℝ := max R₀ (‖p₁‖ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hp₁_lt_R : ‖p₁‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hcircle_out : ∀ θ : ℝ, R * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) ∉ U₁ := by
    intro θ hmem
    have hb := Metric.mem_ball.mp (hR₀ hmem)
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hb
    exact absurd hb (not_lt.mpr (le_max_left R₀ (‖p₁‖ + 1)))
  -- Homotopy 1: `s ↦ Ψ(s * R * e^{2πi t})` from `Ψ(0)` to `Ψ(R e^{2πi t}) = (R e^{2πi t} - p₁)^m`
  let H₁ : ℝ × ℝ → ℂ := fun p => Ψ (p.1 * R * Complex.exp ((2 * Real.pi * p.2 : ℝ) * Complex.I))
  have hH₁_cont : ContinuousOn H₁ (Icc 0 1 ×ˢ Icc 0 1) :=
    (hΨ_cont.comp (by fun_prop)).continuousOn
  obtain ⟨N₁, hN₁_pos, hN₁_small, hH₁_eq⟩ := windSum_homotopy_eq hH₁_cont
    (fun p _ => hΨ_ne _) (fun s _ => by
      simp only [H₁, mul_one, mul_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
        Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I])
  -- Homotopy 2: `s ↦ (R e^{2πi t} - (1 - s) p₁)^m` from `(R e^{2πi t} - p₁)^m` to `(R e^{2πi t})^m`
  let H₂ : ℝ × ℝ → ℂ := fun p =>
    (R * Complex.exp ((2 * Real.pi * p.2 : ℝ) * Complex.I) - ((1 - p.1 : ℝ) : ℂ) * p₁) ^ m
  have hH₂_base_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (R : ℂ) * Complex.exp ((2 * Real.pi * p.2 : ℝ) * Complex.I) - ((1 - p.1 : ℝ) : ℂ) * p₁ ≠ 0 := by
    intro p hp
    refine sub_ne_zero.mpr fun heq => ?_
    have hnorm := congr_arg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hp.1.2)] at hnorm
    have h1 : (1 - p.1) * ‖p₁‖ ≤ ‖p₁‖ := by nlinarith [hp.1.1, norm_nonneg p₁]
    linarith
  have hH₂_ne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H₂ p ≠ 0 := fun p hp =>
    zpow_ne_zero _ (hH₂_base_ne p hp)
  have hH₂_cont : ContinuousOn H₂ (Icc 0 1 ×ˢ Icc 0 1) :=
    ContinuousOn.zpow₀ (by fun_prop) m fun p hp => Or.inl (hH₂_base_ne p hp)
  obtain ⟨N₂, hN₂_pos, hN₂_small, hH₂_eq⟩ := windSum_homotopy_eq hH₂_cont hH₂_ne
    (fun s _ => by
      simp only [H₂, mul_one, mul_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
        Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I])
  -- Refine both to common multiple `N = (4 * (m.natAbs + 1)) * N₁ * N₂`
  let M₀ : ℕ := 4 * (m.natAbs + 1)
  have hM₀_pos : 1 ≤ M₀ := by omega
  have hlink1 : windSum (fun t => H₁ (1, t)) (M₀ * N₂ * N₁) = windSum (fun t => H₁ (1, t)) N₁ :=
    windSum_mul_eq hN₁_pos (Nat.mul_pos hM₀_pos hN₂_pos) (hN₁_small 1 (right_mem_Icc.mpr zero_le_one))
  have hlink2 : windSum (fun t => H₂ (0, t)) (M₀ * N₁ * N₂) = windSum (fun t => H₂ (0, t)) N₂ :=
    windSum_mul_eq hN₂_pos (Nat.mul_pos hM₀_pos hN₁_pos) (hN₂_small 0 (left_mem_Icc.mpr zero_le_one))
  have hlink3 : windSum (fun t => H₂ (1, t)) (M₀ * N₁ * N₂) = windSum (fun t => H₂ (1, t)) N₂ :=
    windSum_mul_eq hN₂_pos (Nat.mul_pos hM₀_pos hN₁_pos) (hN₂_small 1 (right_mem_Icc.mpr zero_le_one))
  have hH1_0 : (fun t => H₁ (0, t)) = fun _ => Ψ 0 := by ext t; simp [H₁]
  have hH1_1_eq_H2_0 : (fun t => H₁ (1, t)) = (fun t => H₂ (0, t)) := by
    ext t
    simp only [H₁, H₂, Complex.ofReal_one, one_mul, sub_zero, Ψ, if_neg (hcircle_out t)]
  have hH2_1 : (fun t => H₂ (1, t)) = fun t => (R * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) ^ m := by
    ext t; simp [H₂]
  have hmul_eq : M₀ * N₂ * N₁ = M₀ * N₁ * N₂ := by ring
  have hzero : windSum (fun t => H₁ (0, t)) N₁ = 0 := by
    rw [hH1_0]; exact windSum_const (Ψ 0) (hΨ_ne 0) N₁
  have hm_wind : windSum (fun t => H₂ (1, t)) (M₀ * N₁ * N₂) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hH2_1]
    have hge : 4 * (m.natAbs + 1) ≤ M₀ * N₁ * N₂ :=
      calc 4 * (m.natAbs + 1) = M₀ * 1 * 1 := by simp [M₀]
        _ ≤ M₀ * N₁ * N₂ := by gcongr
    exact windSum_circle_zpow R hR_pos m hge
  have hall : (m : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    calc (m : ℂ) * (2 * Real.pi * Complex.I)
        = windSum (fun t => H₂ (1, t)) (M₀ * N₁ * N₂) := hm_wind.symm
      _ = windSum (fun t => H₂ (1, t)) N₂ := hlink3
      _ = windSum (fun t => H₂ (0, t)) N₂ := hH₂_eq.symm
      _ = windSum (fun t => H₂ (0, t)) (M₀ * N₁ * N₂) := hlink2.symm
      _ = windSum (fun t => H₁ (1, t)) (M₀ * N₂ * N₁) := by rw [← hH1_1_eq_H2_0, hmul_eq]
      _ = windSum (fun t => H₁ (1, t)) N₁ := hlink1
      _ = windSum (fun t => H₁ (0, t)) N₁ := hH₁_eq.symm
      _ = 0 := hzero
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hmC : (m : ℂ) = 0 := (mul_eq_zero.mp hall).resolve_right h2piI
  exact_mod_cast hmC

/-! ### Core Lemma 2: Clopen Pole Homotopy Inside Components of `αᶜ` -/

lemma hasContLog_pole_div_of_same_component {α : Set ℂ} (hα : IsCompact α)
    {p q : ℂ} (hp : p ∈ αᶜ) (hq : q ∈ connectedComponentIn (αᶜ) p) :
    HasContLog (fun z : ↥α => (z.1 - p) * (z.1 - q)⁻¹) := by
  let S : Set ℂ := {r ∈ αᶜ | HasContLog (fun z : ↥α => (z.1 - p) * (z.1 - r)⁻¹)}
  have hS_sub : S ⊆ αᶜ := fun _ hr => hr.1
  have hpS : p ∈ S := ⟨hp, by
    have heq : (fun z : ↥α => (z.1 - p) * (z.1 - p)⁻¹) = fun _ => 1 := by
      ext z; exact mul_inv_cancel₀ (sub_ne_zero.mpr fun h => hp (h ▸ z.2))
    rw [heq]; exact hasContLog_one⟩
  have hstep : ∀ r₀ ∈ αᶜ, ∃ ε > 0, ∀ r ∈ Metric.ball r₀ ε,
      r ∈ αᶜ ∧ HasContLog (fun z : ↥α => (z.1 - r₀) * (z.1 - r)⁻¹) := by
    intro r₀ hr₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hα.isClosed.isOpen_compl r₀ hr₀
    refine ⟨ε / 2, by positivity, fun r hr => ?_⟩
    have hr_out : r ∈ αᶜ := hball (Metric.ball_subset_ball (by linarith) hr)
    refine ⟨hr_out, ?_⟩
    have hsp : ∀ z : ↥α, (z.1 - r₀) / (z.1 - r) ∈ Complex.slitPlane := by
      intro z
      refine div_mem_slitPlane_of_norm_sub_lt ?_
      have hz_r0 : ε ≤ ‖z.1 - r₀‖ := by
        by_contra hlt
        push Not at hlt
        exact hball (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt)) z.2
      have hrr0 : ‖r - r₀‖ < ε / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hr
      have hz_r : ε / 2 < ‖z.1 - r‖ := by
        have htri : ‖z.1 - r₀‖ ≤ ‖z.1 - r‖ + ‖r - r₀‖ := by
          calc ‖z.1 - r₀‖ = ‖(z.1 - r) + (r - r₀)‖ := by ring_nf
            _ ≤ ‖z.1 - r‖ + ‖r - r₀‖ := norm_add_le _ _
        linarith
      have hnum : (z.1 - r₀) - (z.1 - r) = r - r₀ := by ring
      rw [hnum]
      linarith
    refine ⟨fun z : ↥α => Complex.log ((z.1 - r₀) / (z.1 - r)), ?_, fun z => ?_⟩
    · refine continuous_iff_continuousAt.mpr fun z => ?_
      have hq_cont : Continuous (fun w : ↥α => (w.1 - r₀) / (w.1 - r)) :=
        (continuous_subtype_val.sub continuous_const).div
          (continuous_subtype_val.sub continuous_const)
          fun w => sub_ne_zero.mpr fun (h : w.1 = r) => hr_out (h ▸ w.2)
      exact continuousAt_log_comp hq_cont.continuousAt (hsp z)
    · rw [Complex.exp_log (div_ne_zero (sub_ne_zero.mpr fun (h : z.1 = r₀) => hr₀ (h ▸ z.2))
        (sub_ne_zero.mpr fun (h : z.1 = r) => hr_out (h ▸ z.2))), div_eq_mul_inv]
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro r₀ hr₀
    obtain ⟨ε, hε, hε_prop⟩ := hstep r₀ hr₀.1
    refine ⟨ε, hε, fun r hr => ?_⟩
    obtain ⟨hr_out, hlog_step⟩ := hε_prop r hr
    refine ⟨hr_out, ?_⟩
    have hmul := hasContLog_mul hr₀.2 hlog_step
    have heq : (fun z : ↥α => (z.1 - p) * (z.1 - r₀)⁻¹ * ((z.1 - r₀) * (z.1 - r)⁻¹)) =
        fun z : ↥α => (z.1 - p) * (z.1 - r)⁻¹ := by
      ext z
      have hne : z.1 - r₀ ≠ 0 := sub_ne_zero.mpr fun h => hr₀.1 (h ▸ z.2)
      field_simp [hne]
    rwa [heq] at hmul
  have hS_closed_in : IsOpen (αᶜ \ S) := by
    rw [Metric.isOpen_iff]
    intro r₀ hr₀
    obtain ⟨ε, hε, hε_prop⟩ := hstep r₀ hr₀.1
    refine ⟨ε, hε, fun r hr => ?_⟩
    obtain ⟨hr_out, hlog_step⟩ := hε_prop r hr
    refine ⟨hr_out, fun hrS => hr₀.2 ⟨hr₀.1, ?_⟩⟩
    have hmul := hasContLog_mul hrS.2 (hasContLog_inv hlog_step)
    have heq : (fun z : ↥α => (z.1 - p) * (z.1 - r)⁻¹ * ((z.1 - r₀) * (z.1 - r)⁻¹)⁻¹) =
        fun z : ↥α => (z.1 - p) * (z.1 - r₀)⁻¹ := by
      ext z
      have hne_r : z.1 - r ≠ 0 := sub_ne_zero.mpr fun h => hr_out (h ▸ z.2)
      have hne_r0 : z.1 - r₀ ≠ 0 := sub_ne_zero.mpr fun h => hr₀.1 (h ▸ z.2)
      field_simp [hne_r, hne_r0]
    rwa [heq] at hmul
  -- `connectedComponentIn (αᶜ) p` is connected and covered by disjoint open sets `S` and `αᶜ \ S`
  have hsub : connectedComponentIn (αᶜ) p ⊆ S ∪ (αᶜ \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨connectedComponentIn_subset (αᶜ) p hz, h⟩
  have hdisj : (connectedComponentIn (αᶜ) p ∩ (S ∩ (αᶜ \ S))).Nonempty → False := fun ⟨z, _, h1, h2⟩ => h2.2 h1
  have hconn := isPreconnected_connectedComponentIn (F := αᶜ) (x := p)
  have hnot_out : ¬ (connectedComponentIn (αᶜ) p ∩ (αᶜ \ S)).Nonempty := by
    intro hne
    obtain ⟨z, hzU, hzS, hzNot⟩ := hconn S (αᶜ \ S) hS_open hS_closed_in hsub
      ⟨p, mem_connectedComponentIn hp, hpS⟩ hne
    exact hzNot.2 hzS
  have hqS : q ∈ S := by
    by_contra hq_not
    exact hnot_out ⟨q, hq, connectedComponentIn_subset (αᶜ) p hq, hq_not⟩
  exact hqS.2

/-- The exterior `(Metric.ball (0 : ℂ) R')ᶜ` of any positive-radius open ball in `ℂ` is connected. -/
lemma isConnected_compl_ball_complex {R' : ℝ} (hR'_pos : 0 < R') :
    IsConnected (Metric.ball (0 : ℂ) R')ᶜ := by
  refine IsPathConnected.isConnected ?_
  refine ⟨(R' : ℂ), by simp [Metric.mem_ball, abs_of_pos hR'_pos], fun w hw => ?_⟩
  have hw_ge : R' ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
  let γ₁ : ℝ → ℂ := fun t => (R' : ℂ) * Complex.exp ((t * w.arg : ℝ) * Complex.I)
  let γ₂ : ℝ → ℂ := fun t => ((1 - t) * R' + t * ‖w‖ : ℝ) * Complex.exp ((w.arg : ℝ) * Complex.I)
  let γ : ℝ → ℂ := fun t => if t ≤ (1 : ℝ) / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have h1c : Continuous (fun t : ℝ => γ₁ (2 * t)) := by unfold γ₁; fun_prop
    have h2c : Continuous (fun t : ℝ => γ₂ (2 * t - 1)) := by unfold γ₂; fun_prop
    have hmatch : γ₁ (2 * ((1 : ℝ) / 2)) = γ₂ (2 * ((1 : ℝ) / 2) - 1) := by
      simp [γ₁, γ₂]
    have h1' : ContinuousOn γ (Icc (0 : ℝ) ((1 : ℝ) / 2)) :=
      h1c.continuousOn.congr fun t ht => by simp only [γ, if_pos ht.2]
    have h2' : ContinuousOn γ (Icc ((1 : ℝ) / 2 : ℝ) 1) :=
      h2c.continuousOn.congr fun t ht => by
        by_cases hle : t ≤ (1 : ℝ) / 2
        · have heq : t = (1 : ℝ) / 2 := le_antisymm hle ht.1
          simp only [γ, if_pos hle]
          rw [heq]
          exact hmatch
        · simp only [γ, if_neg hle]
    have hu := h1'.union_of_isClosed h2' isClosed_Icc isClosed_Icc
    have hun : Icc (0 : ℝ) ((1 : ℝ) / 2) ∪ Icc ((1 : ℝ) / 2 : ℝ) 1 = Icc 0 1 :=
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    rwa [hun] at hu
  have hpath_cont : Continuous (fun t : unitInterval => γ t.1) :=
    hγ_cont.comp_continuous continuous_subtype_val fun t => t.2
  have hsrc : γ 0 = (R' : ℂ) := by
    simp only [γ, if_pos (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2), γ₁]
    simp
  have htgt : γ 1 = w := by
    simp only [γ, if_neg (by norm_num : ¬ ((1 : ℝ) ≤ (1 : ℝ) / 2)), γ₂]
    have hcoef : (1 - (2 * (1 : ℝ) - 1)) * R' + (2 * (1 : ℝ) - 1) * ‖w‖ = ‖w‖ := by ring
    rw [hcoef]
    exact Complex.norm_mul_exp_arg_mul_I w
  refine ⟨⟨⟨fun t => γ t.1, hpath_cont⟩, hsrc, htgt⟩, fun t => ?_⟩
  simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
  change R' ≤ ‖γ t.1‖
  by_cases hle : (t : ℝ) ≤ (1 : ℝ) / 2
  · simp only [γ, if_pos hle, γ₁, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR'_pos, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  · simp only [γ, if_neg hle, γ₂, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have ht0 : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
    have ht1 : 2 * (t : ℝ) - 1 ≤ 1 := by linarith [t.2.2]
    have hge : R' ≤ (1 - (2 * (t : ℝ) - 1)) * R' + (2 * (t : ℝ) - 1) * ‖w‖ := by nlinarith
    rw [abs_of_nonneg (by linarith)]
    exact hge

/-- Every point `q` in the unbounded component of `αᶜ` gives a trivial pole `HasContLog (z - q)`. -/
lemma hasContLog_pole_of_unbounded {α : Set ℂ} (hα : IsCompact α)
    {q : ℂ} (hq : q ∈ αᶜ) (hunb : ¬ Bornology.IsBounded (connectedComponentIn (αᶜ) q)) :
    HasContLog (fun z : ↥α => z.1 - q) := by
  obtain ⟨R, hR⟩ := hα.isBounded.subset_ball 0
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hα_ball : α ⊆ Metric.ball 0 R' := hR.trans (Metric.ball_subset_ball (le_max_left _ _))
  -- Outside `ball 0 R'` is connected and contained in `αᶜ`, and `connectedComponentIn (αᶜ) q` meets it!
  have hout_sub : (Metric.ball (0 : ℂ) R')ᶜ ⊆ αᶜ := compl_subset_compl.mpr hα_ball
  have hout_conn : IsConnected (Metric.ball (0 : ℂ) R')ᶜ := isConnected_compl_ball_complex hR'_pos
  -- Since `connectedComponentIn (αᶜ) q` is unbounded, it contains a point `w ∉ ball 0 R'`
  have hmeet : ∃ w ∈ connectedComponentIn (αᶜ) q, w ∈ (Metric.ball (0 : ℂ) R')ᶜ := by
    by_contra hnot
    push Not at hnot
    exact hunb ((Metric.isBounded_ball (x := (0 : ℂ)) (r := R')).subset fun w hw => by
      simpa [Metric.mem_ball, dist_zero_right] using hnot w hw)
  obtain ⟨w, hw_comp, hw_out⟩ := hmeet
  have hR'_in_comp : (R' : ℂ) ∈ connectedComponentIn (αᶜ) q := by
    have hsub_c := hout_conn.isPreconnected.subset_connectedComponentIn hw_out hout_sub
    have hR'_out : (R' : ℂ) ∈ (Metric.ball (0 : ℂ) R')ᶜ := by simp [Metric.mem_ball, abs_of_pos hR'_pos]
    exact connectedComponentIn_eq hw_comp ▸ hsub_c hR'_out
  have hR'_comp : q ∈ connectedComponentIn (αᶜ) (R' : ℂ) := by
    rw [← connectedComponentIn_eq hR'_in_comp]
    exact mem_connectedComponentIn hq
  -- `(z - R') * (z - q)⁻¹` has a continuous log, and `z - R'` has a continuous log since `Re(R' - z) > 0`!
  have hR'_αc : (R' : ℂ) ∈ αᶜ := hout_sub (by simp [Metric.mem_ball, abs_of_pos hR'_pos])
  have hdiv_log := hasContLog_pole_div_of_same_component hα hR'_αc hR'_comp
  have hR'_log : HasContLog (fun z : ↥α => z.1 - (R' : ℂ)) := by
    have hre_pos : ∀ z : ↥α, 0 < ((R' : ℂ) - z.1).re := by
      intro z
      have hb : ‖z.1‖ < R' := by simpa [Metric.mem_ball, dist_zero_right] using hα_ball z.2
      have h1 : z.1.re ≤ ‖z.1‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    refine ⟨fun z : ↥α => Complex.log ((R' : ℂ) - z.1) + Real.pi * Complex.I, ?_, fun z => ?_⟩
    · refine (continuous_iff_continuousAt.mpr fun z => ?_).add continuous_const
      exact continuousAt_log_comp (continuous_const.sub continuous_subtype_val).continuousAt
        (Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos z)))
    · rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log
        (fun h => by have := hre_pos z; simp [h] at this)]
      ring
  have hmul := hasContLog_mul hR'_log (hasContLog_inv hdiv_log)
  have heq : (fun z : ↥α => (z.1 - (R' : ℂ)) * ((z.1 - (R' : ℂ)) * (z.1 - q)⁻¹)⁻¹) =
      fun z : ↥α => z.1 - q := by
    ext z
    have h1 : z.1 - (R' : ℂ) ≠ 0 := sub_ne_zero.mpr fun h => hR'_αc (h ▸ z.2)
    have h2 : z.1 - q ≠ 0 := sub_ne_zero.mpr fun h => hq (h ▸ z.2)
    field_simp [h1, h2]
  rwa [heq] at hmul



/-! ## Module 2: Core Lemma 3 — Rectangular Grid Discrete-Curl Logarithm Decomposition -/

/-- A continuous function on `[0, 1]` whose exponential is identically `1` is constant. -/
lemma eq_of_continuousOn_Icc_exp_eq_one {φ : ℝ → ℂ} (hcont : ContinuousOn φ (Icc 0 1))
    (hexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (φ t) = 1) : φ 0 = φ 1 := by
  have him_int : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, φ t = (k : ℂ) * (2 * Real.pi * Complex.I) :=
    fun t ht => Complex.exp_eq_one_iff.mp (hexp t ht)
  let ψ : ℝ → ℝ := fun t => (φ t).im / (2 * Real.pi)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    (Complex.continuous_im.comp_continuousOn hcont).div_const _
  have hψ_int : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, ψ t = (k : ℝ) := fun t ht => by
    obtain ⟨k, hk⟩ := him_int t ht
    refine ⟨k, ?_⟩
    simp only [ψ, hk, im_int_mul_two_pi_I]
    exact mul_div_cancel_right₀ (k : ℝ) Real.two_pi_pos.ne'
  have hψ_eq : ψ 0 = ψ 1 := by
    by_contra hne
    have hconn : IsPreconnected (ψ '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image ψ hψ_cont
    have h0 : ψ 0 ∈ ψ '' Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
    have h1 : ψ 1 ∈ ψ '' Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
    obtain ⟨k0, hk0⟩ := hψ_int 0 (left_mem_Icc.mpr zero_le_one)
    obtain ⟨k1, hk1⟩ := hψ_int 1 (right_mem_Icc.mpr zero_le_one)
    have hmid_mem : (min (k0 : ℝ) (k1 : ℝ) + 1 / 2) ∈ Icc (min (ψ 0) (ψ 1)) (max (ψ 0) (ψ 1)) := by
      have hk_ne : k0 ≠ k1 := fun h => hne (by rw [hk0, hk1, h])
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have hle : (k0 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hlt
        rw [hk0, hk1, min_eq_left (by linarith), max_eq_right (by linarith)]
        constructor <;> linarith
      · have hle : (k1 : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast hgt
        rw [hk0, hk1, min_eq_right (by linarith), max_eq_left (by linarith)]
        constructor <;> linarith
    have hsub_iv : Icc (min (ψ 0) (ψ 1)) (max (ψ 0) (ψ 1)) ⊆ ψ '' Icc (0 : ℝ) 1 := by
      rcases le_total (ψ 0) (ψ 1) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact hconn.Icc_subset h0 h1
      · rw [min_eq_right hle, max_eq_left hle]; exact hconn.Icc_subset h1 h0
    obtain ⟨s, hs, hsmid⟩ := hsub_iv hmid_mem
    obtain ⟨ks, hks⟩ := hψ_int s hs
    have : (ks : ℝ) = ((min k0 k1 : ℤ) : ℝ) + 1 / 2 := by
      rw [← hks, hsmid]; simp [Int.cast_min]
    have h2 : (2 * ks : ℤ) = 2 * min k0 k1 + 1 := by
      have h2R : ((2 * ks : ℤ) : ℝ) = ((2 * min k0 k1 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2R
    omega
  obtain ⟨k0, hk0⟩ := him_int 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨k1, hk1⟩ := him_int 1 (right_mem_Icc.mpr zero_le_one)
  have h0' : ψ 0 = (k0 : ℝ) := by
    simp only [ψ, hk0, im_int_mul_two_pi_I]; exact mul_div_cancel_right₀ (k0 : ℝ) Real.two_pi_pos.ne'
  have h1' : ψ 1 = (k1 : ℝ) := by
    simp only [ψ, hk1, im_int_mul_two_pi_I]; exact mul_div_cancel_right₀ (k1 : ℝ) Real.two_pi_pos.ne'
  have hk_eq : k0 = k1 := by
    have : (k0 : ℝ) = (k1 : ℝ) := by linarith
    exact_mod_cast this
  rw [hk0, hk1, hk_eq]

/-- Finite closed pasting lemma for `ContinuousOn`. -/
lemma continuousOn_biUnion_of_isClosed {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} {S : Finset ι} {F : ι → Set X}
    (hclosed : ∀ i ∈ S, IsClosed (F i))
    (hcont : ∀ i ∈ S, ContinuousOn g (F i)) :
    ContinuousOn g (⋃ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hU : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext x; simp
    rw [hU]
    have hcl_s : IsClosed (⋃ i ∈ s, F i) :=
      s.finite_toSet.isClosed_biUnion fun i hi => hclosed i (Finset.mem_insert_of_mem hi)
    exact (hcont a (Finset.mem_insert_self a s)).union_of_isClosed
      (ih (fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
          (fun i hi => hcont i (Finset.mem_insert_of_mem hi)))
      (hclosed a (Finset.mem_insert_self a s)) hcl_s

/-! ### Discrete curl and rectangular-grid Poincaré lemma -/

def gridCurl (ωH ωV : ℤ × ℤ → ℂ) (s : ℤ × ℤ) : ℂ :=
  ωH (s.1, s.2) + ωV (s.1 + 1, s.2) - ωH (s.1, s.2 + 1) - ωV (s.1, s.2)

lemma gridCurl_sub (ωH₁ ωV₁ ωH₂ ωV₂ : ℤ × ℤ → ℂ) (s : ℤ × ℤ) :
    gridCurl (fun e => ωH₁ e - ωH₂ e) (fun e => ωV₁ e - ωV₂ e) s =
      gridCurl ωH₁ ωV₁ s - gridCurl ωH₂ ωV₂ s := by
  unfold gridCurl; ring

lemma gridCurl_finsetSum {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (ηH ηV : ι → ℤ × ℤ → ℂ) (s : ℤ × ℤ) :
    gridCurl (fun e => ∑ i ∈ S, c i * ηH i e) (fun e => ∑ i ∈ S, c i * ηV i e) s =
      ∑ i ∈ S, c i * gridCurl (ηH i) (ηV i) s := by
  unfold gridCurl
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_add, mul_sub]

/-- Discrete Poincaré potential on `[-M, M] × [-M, M]` for a curl-free 1-cochain. -/
def gridPotential (M : ℕ) (ωH ωV : ℤ × ℤ → ℂ) (v : ℤ × ℤ) : ℂ :=
  (∑ i ∈ Finset.range (v.1 + (M : ℤ)).toNat, ωH (-(M : ℤ) + (i : ℤ), -(M : ℤ))) +
  (∑ j ∈ Finset.range (v.2 + (M : ℤ)).toNat, ωV (v.1, -(M : ℤ) + (j : ℤ)))

lemma gridPotential_origin (M : ℕ) (ωH ωV : ℤ × ℤ → ℂ) :
    gridPotential M ωH ωV (-(M : ℤ), -(M : ℤ)) = 0 := by
  simp [gridPotential]

lemma gridPotential_stepV (M : ℕ) (ωH ωV : ℤ × ℤ → ℂ) {a b : ℤ} (hb : -(M : ℤ) ≤ b) :
    gridPotential M ωH ωV (a, b + 1) - gridPotential M ωH ωV (a, b) = ωV (a, b) := by
  unfold gridPotential
  have h1 : (b + 1 + (M : ℤ)).toNat = (b + (M : ℤ)).toNat + 1 := by omega
  have h2 : -(M : ℤ) + ((b + (M : ℤ)).toNat : ℤ) = b := by omega
  rw [h1, Finset.sum_range_succ, h2]
  ring

lemma gridPotential_stepH (M : ℕ) {ωH ωV : ℤ × ℤ → ℂ}
    (hcurl : ∀ a b : ℤ, -(M : ℤ) ≤ a → a < (M : ℤ) → -(M : ℤ) ≤ b → b < (M : ℤ) →
      gridCurl ωH ωV (a, b) = 0)
    {a b : ℤ} (ha1 : -(M : ℤ) ≤ a) (ha2 : a < (M : ℤ)) (hb1 : -(M : ℤ) ≤ b) (hb2 : b ≤ (M : ℤ)) :
    gridPotential M ωH ωV (a + 1, b) - gridPotential M ωH ωV (a, b) = ωH (a, b) := by
  have hstep : ∀ k : ℕ, k ≤ 2 * M →
      gridPotential M ωH ωV (a + 1, -(M : ℤ) + (k : ℤ)) -
        gridPotential M ωH ωV (a, -(M : ℤ) + (k : ℤ)) =
        ωH (a, -(M : ℤ) + (k : ℤ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero]
      unfold gridPotential
      have h0 : (-(M : ℤ) + (M : ℤ)).toNat = 0 := by omega
      have h1 : (a + 1 + (M : ℤ)).toNat = (a + (M : ℤ)).toNat + 1 := by omega
      have h2 : -(M : ℤ) + ((a + (M : ℤ)).toNat : ℤ) = a := by omega
      rw [h0, Finset.range_zero, Finset.sum_empty, h1, Finset.sum_range_succ, h2]
      ring
    | succ k ih =>
      intro hk
      have hk_le : k ≤ 2 * M := by omega
      have hbk1 : -(M : ℤ) ≤ -(M : ℤ) + (k : ℤ) := by omega
      have hbk2 : -(M : ℤ) + (k : ℤ) < (M : ℤ) := by omega
      have hv1 := gridPotential_stepV M ωH ωV (a := a + 1) hbk1
      have hv2 := gridPotential_stepV M ωH ωV (a := a) hbk1
      have hc := hcurl a (-(M : ℤ) + (k : ℤ)) ha1 ha2 hbk1 hbk2
      unfold gridCurl at hc
      dsimp only at hc
      have hcast : -(M : ℤ) + ((k + 1 : ℕ) : ℤ) = (-(M : ℤ) + (k : ℤ)) + 1 := by push_cast; ring
      rw [hcast]
      have hih := ih hk_le
      linear_combination hih + hv1 - hv2 + hc
  have hbk : (b + (M : ℤ)).toNat ≤ 2 * M := by omega
  have hbeq : -(M : ℤ) + ((b + (M : ℤ)).toNat : ℤ) = b := by omega
  have hres := hstep (b + (M : ℤ)).toNat hbk
  rwa [hbeq] at hres

/-! ### Grid geometry and pole-cochain curls -/

def gridVert (h : ℝ) (v : ℤ × ℤ) : ℂ :=
  (((v.1 : ℝ) * h : ℝ) : ℂ) + (((v.2 : ℝ) * h : ℝ) : ℂ) * Complex.I

noncomputable def gridCenter (h : ℝ) (s : ℤ × ℤ) : ℂ :=
  ((((s.1 : ℝ) + 1 / 2) * h : ℝ) : ℂ) + ((((s.2 : ℝ) + 1 / 2) * h : ℝ) : ℂ) * Complex.I

def gridSquare (h : ℝ) (s : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (s.1 : ℝ) * h ≤ z.re ∧ z.re ≤ ((s.1 : ℝ) + 1) * h ∧
           (s.2 : ℝ) * h ≤ z.im ∧ z.im ≤ ((s.2 : ℝ) + 1) * h}

lemma isClosed_gridSquare (h : ℝ) (s : ℤ × ℤ) : IsClosed (gridSquare h s) := by
  have heq : gridSquare h s =
      (Complex.re ⁻¹' Icc ((s.1 : ℝ) * h) (((s.1 : ℝ) + 1) * h)) ∩
      (Complex.im ⁻¹' Icc ((s.2 : ℝ) * h) (((s.2 : ℝ) + 1) * h)) := by
    ext z; simp [gridSquare, Icc, and_assoc]
  rw [heq]
  exact (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)

lemma gridCenter_mem_gridSquare {h : ℝ} (hh : 0 < h) (s : ℤ × ℤ) :
    gridCenter h s ∈ gridSquare h s := by
  simp only [gridSquare, gridCenter, mem_ofPred_eq, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma gridVert_mem_gridSquare {h : ℝ} (hh : 0 < h) {s : ℤ × ℤ} {dx dy : ℤ}
    (hdx : dx = 0 ∨ dx = 1) (hdy : dy = 0 ∨ dy = 1) :
    gridVert h (s.1 + dx, s.2 + dy) ∈ gridSquare h s := by
  simp only [gridSquare, gridVert, mem_ofPred_eq, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> push_cast <;>
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma gridVert_ne_gridCenter {h : ℝ} (hh : 0 < h) (v s : ℤ × ℤ) :
    gridVert h v ≠ gridCenter h s := by
  intro heq
  have hre := congr_arg Complex.re heq
  simp only [gridVert, gridCenter, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at hre
  have h1 : (v.1 : ℝ) = (s.1 : ℝ) + 1 / 2 := mul_right_cancel₀ hh.ne' hre
  have h2 : (2 * v.1 : ℤ) = 2 * s.1 + 1 := by
    have : ((2 * v.1 : ℤ) : ℝ) = ((2 * s.1 + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- For distinct grid squares `s ≠ s'`, `gridSquare h s - gridCenter h s'` lies strictly in an open half-plane. -/
lemma exists_halfPlane_of_ne_square {h : ℝ} (hh : 0 < h) {s s' : ℤ × ℤ} (hne : s ≠ s') :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ z ∈ gridSquare h s, 0 < (u * (z - gridCenter h s')).re := by
  have hcre : (gridCenter h s').re = ((s'.1 : ℝ) + 1 / 2) * h := by
    simp [gridCenter]
  have hcim : (gridCenter h s').im = ((s'.2 : ℝ) + 1 / 2) * h := by
    simp [gridCenter]
  by_cases h1 : s'.1 < s.1
  · refine ⟨1, one_ne_zero, fun z hz => ?_⟩
    have hle : (s'.1 : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast h1
    simp only [one_mul, Complex.sub_re, hcre]
    nlinarith [hz.1]
  · by_cases h2 : s.1 < s'.1
    · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, fun z hz => ?_⟩
      have hle : (s.1 : ℝ) + 1 ≤ (s'.1 : ℝ) := by exact_mod_cast h2
      simp only [neg_mul, one_mul, Complex.neg_re, Complex.sub_re, hcre]
      nlinarith [hz.2.1]
    · have ha : s.1 = s'.1 := by omega
      by_cases h3 : s'.2 < s.2
      · refine ⟨-Complex.I, neg_ne_zero.mpr Complex.I_ne_zero, fun z hz => ?_⟩
        have hle : (s'.2 : ℝ) + 1 ≤ (s.2 : ℝ) := by exact_mod_cast h3
        simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.sub_im, hcim]
        nlinarith [hz.2.2.1]
      · have h4 : s.2 < s'.2 := by
          by_contra hge
          have hb : s.2 = s'.2 := by omega
          exact hne (Prod.ext ha hb)
        refine ⟨Complex.I, Complex.I_ne_zero, fun z hz => ?_⟩
        have hle : (s.2 : ℝ) + 1 ≤ (s'.2 : ℝ) := by exact_mod_cast h4
        simp only [Complex.I_mul_re, Complex.sub_im, hcim]
        nlinarith [hz.2.2.2]

noncomputable def poleEtaH (h : ℝ) (s' : ℤ × ℤ) (e : ℤ × ℤ) : ℂ :=
  Complex.log ((gridVert h (e.1 + 1, e.2) - gridCenter h s') /
               (gridVert h (e.1, e.2) - gridCenter h s'))

noncomputable def poleEtaV (h : ℝ) (s' : ℤ × ℤ) (e : ℤ × ℤ) : ℂ :=
  Complex.log ((gridVert h (e.1, e.2 + 1) - gridCenter h s') /
               (gridVert h (e.1, e.2) - gridCenter h s'))

lemma pole_curl_ne {h : ℝ} (hh : 0 < h) {s s' : ℤ × ℤ} (hne : s ≠ s') :
    gridCurl (poleEtaH h s') (poleEtaV h s') s = 0 := by
  obtain ⟨u, hu, hpos⟩ := exists_halfPlane_of_ne_square hh hne
  have h00 := hpos _ (by simpa using gridVert_mem_gridSquare hh (s := s) (dx := 0) (dy := 0) (Or.inl rfl) (Or.inl rfl))
  have h10 := hpos _ (by simpa using gridVert_mem_gridSquare hh (s := s) (dx := 1) (dy := 0) (Or.inr rfl) (Or.inl rfl))
  have h11 := hpos _ (by simpa using gridVert_mem_gridSquare hh (s := s) (dx := 1) (dy := 1) (Or.inr rfl) (Or.inr rfl))
  have h01 := hpos _ (by simpa using gridVert_mem_gridSquare hh (s := s) (dx := 0) (dy := 1) (Or.inl rfl) (Or.inr rfl))
  unfold gridCurl poleEtaH poleEtaV
  rw [(log_div_of_rotated_re_pos hu h10 h00).2,
      (log_div_of_rotated_re_pos hu h11 h10).2,
      (log_div_of_rotated_re_pos hu h11 h01).2,
      (log_div_of_rotated_re_pos hu h01 h00).2]
  ring

lemma log_neg_I : Complex.log (-Complex.I) = -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
  have h : -Complex.I = Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_mul_I]
    simp
  rw [h]
  refine Complex.log_exp ?_ ?_
  · simp [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

lemma pole_curl_self {h : ℝ} (hh : 0 < h) (s : ℤ × ℤ) :
    gridCurl (poleEtaH h s) (poleEtaV h s) s = 2 * Real.pi * Complex.I := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hv00 : gridVert h (s.1, s.2) - gridCenter h s = ((h : ℂ) / 2) * (-1 - Complex.I) := by
    unfold gridVert gridCenter; push_cast; ring
  have hv10 : gridVert h (s.1 + 1, s.2) - gridCenter h s = ((h : ℂ) / 2) * (1 - Complex.I) := by
    unfold gridVert gridCenter; push_cast; ring
  have hv11 : gridVert h (s.1 + 1, s.2 + 1) - gridCenter h s = ((h : ℂ) / 2) * (1 + Complex.I) := by
    unfold gridVert gridCenter; push_cast; ring
  have hv01 : gridVert h (s.1, s.2 + 1) - gridCenter h s = ((h : ℂ) / 2) * (-1 + Complex.I) := by
    unfold gridVert gridCenter; push_cast; ring
  have h1 : (gridVert h (s.1 + 1, s.2) - gridCenter h s) / (gridVert h (s.1, s.2) - gridCenter h s) = Complex.I := by
    rw [hv10, hv00]
    have hd : ((h : ℂ) / 2) * (-1 - Complex.I) ≠ 0 := by
      refine mul_ne_zero (div_ne_zero hhC two_ne_zero) ?_
      intro h0; have := congr_arg Complex.re h0; simp at this
    rw [div_eq_iff hd]; ring_nf; simp [Complex.I_sq]; ring
  have h2 : (gridVert h (s.1 + 1, s.2 + 1) - gridCenter h s) / (gridVert h (s.1 + 1, s.2) - gridCenter h s) = Complex.I := by
    rw [hv11, hv10]
    have hd : ((h : ℂ) / 2) * (1 - Complex.I) ≠ 0 := by
      refine mul_ne_zero (div_ne_zero hhC two_ne_zero) ?_
      intro h0; have := congr_arg Complex.re h0; simp at this
    rw [div_eq_iff hd]; ring_nf; simp [Complex.I_sq]; ring
  have h3 : (gridVert h (s.1 + 1, s.2 + 1) - gridCenter h s) / (gridVert h (s.1, s.2 + 1) - gridCenter h s) = -Complex.I := by
    rw [hv11, hv01]
    have hd : ((h : ℂ) / 2) * (-1 + Complex.I) ≠ 0 := by
      refine mul_ne_zero (div_ne_zero hhC two_ne_zero) ?_
      intro h0; have := congr_arg Complex.re h0; simp at this
    rw [div_eq_iff hd]; ring_nf; simp [Complex.I_sq]; ring
  have h4 : (gridVert h (s.1, s.2 + 1) - gridCenter h s) / (gridVert h (s.1, s.2) - gridCenter h s) = -Complex.I := by
    rw [hv01, hv00]
    have hd : ((h : ℂ) / 2) * (-1 - Complex.I) ≠ 0 := by
      refine mul_ne_zero (div_ne_zero hhC two_ne_zero) ?_
      intro h0; have := congr_arg Complex.re h0; simp at this
    rw [div_eq_iff hd]; ring_nf; simp [Complex.I_sq]; ring
  unfold gridCurl poleEtaH poleEtaV
  rw [h1, h2, h3, h4, Complex.log_I, log_neg_I]
  push_cast
  ring

/-! ### Core Lemma 3: Finite Pole Decomposition of Nowhere-Zero Maps on Compact `α ⊆ ℂ` -/

lemma exists_pole_decomp {α : Set ℂ} (hα : IsCompact α) {f : ↥α → ℂ}
    (hf_cont : Continuous f) (hf_ne : ∀ z : ↥α, f z ≠ 0) :
    ∃ (S : Finset (ℤ × ℤ)) (q : ℤ × ℤ → ℂ) (k : ℤ × ℤ → ℤ),
      (∀ s ∈ S, q s ∈ αᶜ) ∧
      HasContLog (fun z : ↥α => f z * ∏ s ∈ S, (z.1 - q s) ^ (-k s)) := by
  by_cases hα_empty : α = ∅
  · refine ⟨∅, fun _ => 0, fun _ => 0, fun _ h => by simp at h, ?_⟩
    exact ⟨fun _ => 0, continuous_const, fun z => False.elim (by simpa [hα_empty] using z.2)⟩
  have hα_ne : α.Nonempty := Set.nonempty_iff_ne_empty.mpr hα_empty
  -- Step 1: Tietze extension of `f` to `F : ℂ → ℂ` and minimum norm `c > 0` on `α`
  obtain ⟨F, hF_cont, hF_ext⟩ := exists_continuous_extension_complex hα.isClosed hf_cont
  obtain ⟨z₀, hz₀, hmin⟩ := hα.exists_isMinOn hα_ne hF_cont.continuousOn.norm
  set c : ℝ := ‖F z₀‖
  have hc : 0 < c := by
    have : F z₀ = f ⟨z₀, hz₀⟩ := hF_ext ⟨z₀, hz₀⟩
    exact norm_pos_iff.mpr (this ▸ hf_ne ⟨z₀, hz₀⟩)
  have hF_ge : ∀ z ∈ α, c ≤ ‖F z‖ := fun z hz => hmin hz
  -- Step 2: Bounding integer box `[-R, R]²` and uniform continuity mesh `h = 1 / m`
  obtain ⟨R₀, hR₀⟩ := hα.isBounded.subset_ball 0
  obtain ⟨R, hR⟩ := exists_nat_gt (max R₀ 1)
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_le_of_lt (le_trans zero_le_one (le_max_right _ _)) hR
  have hα_box : ∀ z ∈ α, |z.re| < (R : ℝ) ∧ |z.im| < (R : ℝ) := by
    intro z hz
    have hb : ‖z‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hz
    have hltR : ‖z‖ < (R : ℝ) := lt_trans hb (lt_of_le_of_lt (le_max_left _ _) hR)
    exact ⟨lt_of_le_of_lt (Complex.abs_re_le_norm z) hltR,
           lt_of_le_of_lt (Complex.abs_im_le_norm z) hltR⟩
  let K : Set ℂ := (Complex.re ⁻¹' Icc (-(R : ℝ)) (R : ℝ)) ∩ (Complex.im ⁻¹' Icc (-(R : ℝ)) (R : ℝ))
  have hK_comp : IsCompact K := by
    have heq : K = Complex.equivRealProdCLM.toHomeomorph.symm ''
        (Icc (-(R : ℝ)) (R : ℝ) ×ˢ Icc (-(R : ℝ)) (R : ℝ)) := by
      ext z
      constructor
      · intro hz
        refine ⟨(z.re, z.im), ⟨hz.1, hz.2⟩, ?_⟩
        apply Complex.ext <;> simp
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨by simpa using hx, by simpa using hy⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.toHomeomorph.symm.continuous
  have hF_uc : UniformContinuousOn F K := hK_comp.uniformContinuousOn_of_continuous hF_cont.continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hF_uc (c / 4) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / δ)
  let m : ℕ := max m₀ 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let h : ℝ := 1 / (m : ℝ)
  have hh_pos : 0 < h := by positivity
  have h2h_lt : 2 * h < δ := by
    have hle : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left m₀ 1
    have h1 : 2 / δ < (m : ℝ) := lt_of_lt_of_le hm₀ hle
    have h2 : 2 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp h1
    have h3 : 2 * h = 2 / (m : ℝ) := by simp [h]; ring
    rw [h3, div_lt_iff₀ hm_pos]
    linarith
  let M : ℕ := R * m
  have hMh : (M : ℝ) * h = (R : ℝ) := by
    simp only [M, h, Nat.cast_mul]; field_simp [hm_pos.ne']
  -- Step 3: Grid squares `Grid = [-M, M)²`, `Filled`, `Empty`
  let Grid : Finset (ℤ × ℤ) := Finset.Ico (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Ico (-(M : ℤ)) (M : ℤ)
  let Filled : Finset (ℤ × ℤ) := Grid.filter (fun s => (gridSquare h s ∩ α).Nonempty)
  let Empty : Finset (ℤ × ℤ) := Grid \ Filled
  have hQ_sub_K : ∀ s ∈ Grid, gridSquare h s ⊆ K := by
    intro s hs z hz
    simp only [Grid, Finset.mem_product, Finset.mem_Ico] at hs
    have ha1 : -(M : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hs.1.1
    have ha2 : (s.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hs.1.2
    have hb1 : -(M : ℝ) ≤ (s.2 : ℝ) := by exact_mod_cast hs.2.1
    have hb2 : (s.2 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hs.2.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hMh]
  have hα_cover : α ⊆ ⋃ s ∈ Filled, gridSquare h s := by
    intro z hz
    obtain ⟨hre, him⟩ := hα_box z hz
    rw [abs_lt] at hre him
    let a : ℤ := ⌊z.re * (m : ℝ)⌋
    let b : ℤ := ⌊z.im * (m : ℝ)⌋
    have ha_grid : a ∈ Finset.Ico (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Ico]
      constructor
      · refine Int.le_floor.mpr ?_
        push_cast; simp only [M, Nat.cast_mul]; nlinarith
      · have h1 : (a : ℝ) ≤ z.re * (m : ℝ) := Int.floor_le _
        have h2 : z.re * (m : ℝ) < ((M : ℤ) : ℝ) := by
          push_cast; simp only [M, Nat.cast_mul]; nlinarith
        exact_mod_cast lt_of_le_of_lt h1 h2
    have hb_grid : b ∈ Finset.Ico (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Ico]
      constructor
      · refine Int.le_floor.mpr ?_
        push_cast; simp only [M, Nat.cast_mul]; nlinarith
      · have h1 : (b : ℝ) ≤ z.im * (m : ℝ) := Int.floor_le _
        have h2 : z.im * (m : ℝ) < ((M : ℤ) : ℝ) := by
          push_cast; simp only [M, Nat.cast_mul]; nlinarith
        exact_mod_cast lt_of_le_of_lt h1 h2
    have hz_in_Q : z ∈ gridSquare h (a, b) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := Int.floor_le (z.re * (m : ℝ))
        have hrew : (a : ℝ) * h = (a : ℝ) / (m : ℝ) := by simp [h]; ring
        rw [hrew, div_le_iff₀ hm_pos]; linarith
      · have := Int.lt_floor_add_one (z.re * (m : ℝ))
        have hrew : ((a : ℝ) + 1) * h = ((a : ℝ) + 1) / (m : ℝ) := by simp [h]; ring
        rw [hrew, le_div_iff₀ hm_pos]; linarith
      · have := Int.floor_le (z.im * (m : ℝ))
        have hrew : (b : ℝ) * h = (b : ℝ) / (m : ℝ) := by simp [h]; ring
        rw [hrew, div_le_iff₀ hm_pos]; linarith
      · have := Int.lt_floor_add_one (z.im * (m : ℝ))
        have hrew : ((b : ℝ) + 1) * h = ((b : ℝ) + 1) / (m : ℝ) := by simp [h]; ring
        rw [hrew, le_div_iff₀ hm_pos]; linarith
    have hs_filled : (a, b) ∈ Filled :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_grid, hb_grid⟩, ⟨z, hz_in_Q, hz⟩⟩
    exact mem_biUnion hs_filled hz_in_Q
  -- Step 4: On every `Filled` square, `F` lies strictly in an open half-plane `Re(u_s * F z) > 0`
  have hFilled_halfPlane : ∀ s ∈ Filled,
      ∃ u : ℂ, u ≠ 0 ∧ ∀ z ∈ gridSquare h s, 0 < (u * F z).re ∧ F z ≠ 0 := by
    intro s hs
    have hs_grid : s ∈ Grid := (Finset.mem_filter.mp hs).1
    obtain ⟨z_s, hz_s_Q, hz_s_α⟩ := (Finset.mem_filter.mp hs).2
    have hFzs_ge : c ≤ ‖F z_s‖ := hF_ge z_s hz_s_α
    have hFzs_ne : F z_s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hFzs_ge)
    refine ⟨(F z_s)⁻¹, inv_ne_zero hFzs_ne, fun z hz => ?_⟩
    have hdist : dist z z_s < δ := by
      rw [dist_eq_norm]
      have hdecomp : z - z_s = ((z - z_s).re : ℂ) + ((z - z_s).im : ℂ) * Complex.I :=
        (Complex.re_add_im (z - z_s)).symm
      have hle : ‖z - z_s‖ ≤ |(z - z_s).re| + |(z - z_s).im| := by
        calc ‖z - z_s‖ = ‖((z - z_s).re : ℂ) + ((z - z_s).im : ℂ) * Complex.I‖ := by rw [← hdecomp]
          _ ≤ ‖((z - z_s).re : ℂ)‖ + ‖((z - z_s).im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |(z - z_s).re| + |(z - z_s).im| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
      have hre_le : |(z - z_s).re| ≤ h := by
        rw [Complex.sub_re, abs_le]
        exact ⟨by linarith [hz.1, hz_s_Q.2.1], by linarith [hz.2.1, hz_s_Q.1]⟩
      have him_le : |(z - z_s).im| ≤ h := by
        rw [Complex.sub_im, abs_le]
        exact ⟨by linarith [hz.2.2.1, hz_s_Q.2.2.2], by linarith [hz.2.2.2, hz_s_Q.2.2.1]⟩
      linarith
    have hdiff := hδ_uc z (hQ_sub_K s hs_grid hz) z_s (hQ_sub_K s hs_grid hz_s_Q) hdist
    rw [dist_eq_norm] at hdiff
    have hnorm1 : ‖(F z_s)⁻¹ * F z - 1‖ < 1 / 4 := by
      have hrew : (F z_s)⁻¹ * F z - 1 = (F z - F z_s) / F z_s := by field_simp [hFzs_ne]
      rw [hrew, norm_div]
      exact (div_lt_iff₀ (norm_pos_iff.mpr hFzs_ne)).mpr (by linarith)
    have hre_pos : 0 < ((F z_s)⁻¹ * F z).re := by
      have h1 : |((F z_s)⁻¹ * F z - 1).re| ≤ ‖(F z_s)⁻¹ * F z - 1‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re, Complex.one_re, abs_le] at h1
      linarith
    refine ⟨hre_pos, fun h0 => by simp [h0] at hre_pos⟩
  -- Step 5: Vertex function `F̃`, edge 1-cochain `ω`, integer curls `k`, and pole-cancelled cochain `ω̃`
  let Ftilde : ℤ × ℤ → ℂ := fun v => if F (gridVert h v) ≠ 0 then F (gridVert h v) else 1
  have hFtilde_ne : ∀ v : ℤ × ℤ, Ftilde v ≠ 0 := fun v => by
    dsimp only [Ftilde]
    split_ifs with h0
    · exact h0
    · exact one_ne_zero
  have hFtilde_eq_F : ∀ s ∈ Filled, ∀ v : ℤ × ℤ, gridVert h v ∈ gridSquare h s →
      Ftilde v = F (gridVert h v) := by
    intro s hs v hv
    obtain ⟨_, _, hpos⟩ := hFilled_halfPlane s hs
    exact if_pos (hpos _ hv).2
  let ωH : ℤ × ℤ → ℂ := fun e => Complex.log (Ftilde (e.1 + 1, e.2) / Ftilde (e.1, e.2))
  let ωV : ℤ × ℤ → ℂ := fun e => Complex.log (Ftilde (e.1, e.2 + 1) / Ftilde (e.1, e.2))
  have hexp_ωH : ∀ e : ℤ × ℤ, Complex.exp (ωH e) = Ftilde (e.1 + 1, e.2) / Ftilde (e.1, e.2) :=
    fun e => Complex.exp_log (div_ne_zero (hFtilde_ne _) (hFtilde_ne _))
  have hexp_ωV : ∀ e : ℤ × ℤ, Complex.exp (ωV e) = Ftilde (e.1, e.2 + 1) / Ftilde (e.1, e.2) :=
    fun e => Complex.exp_log (div_ne_zero (hFtilde_ne _) (hFtilde_ne _))
  have hcurl_int : ∀ s : ℤ × ℤ, ∃ k : ℤ, gridCurl ωH ωV s = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro s
    rw [← Complex.exp_eq_one_iff]
    unfold gridCurl
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, hexp_ωH, hexp_ωV, hexp_ωH, hexp_ωV]
    have h00 := hFtilde_ne (s.1, s.2)
    have h10 := hFtilde_ne (s.1 + 1, s.2)
    have h11 := hFtilde_ne (s.1 + 1, s.2 + 1)
    have h01 := hFtilde_ne (s.1, s.2 + 1)
    field_simp [h00, h10, h11, h01]
  let k : ℤ × ℤ → ℤ := fun s => Classical.choose (hcurl_int s)
  have hk_spec : ∀ s : ℤ × ℤ, gridCurl ωH ωV s = (k s : ℂ) * (2 * Real.pi * Complex.I) :=
    fun s => Classical.choose_spec (hcurl_int s)
  have hcurl_filled : ∀ s ∈ Filled, gridCurl ωH ωV s = 0 := by
    intro s hs
    obtain ⟨u, hu, hpos⟩ := hFilled_halfPlane s hs
    have hv00 : gridVert h (s.1, s.2) ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 0) (dy := 0) (Or.inl rfl) (Or.inl rfl)
    have hv10 : gridVert h (s.1 + 1, s.2) ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 1) (dy := 0) (Or.inr rfl) (Or.inl rfl)
    have hv11 : gridVert h (s.1 + 1, s.2 + 1) ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 1) (dy := 1) (Or.inr rfl) (Or.inr rfl)
    have hv01 : gridVert h (s.1, s.2 + 1) ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 0) (dy := 1) (Or.inl rfl) (Or.inr rfl)
    unfold gridCurl ωH ωV
    rw [hFtilde_eq_F s hs _ hv00, hFtilde_eq_F s hs _ hv10, hFtilde_eq_F s hs _ hv11,
      hFtilde_eq_F s hs _ hv01]
    rw [(log_div_of_rotated_re_pos hu (hpos _ hv10).1 (hpos _ hv00).1).2,
        (log_div_of_rotated_re_pos hu (hpos _ hv11).1 (hpos _ hv10).1).2,
        (log_div_of_rotated_re_pos hu (hpos _ hv11).1 (hpos _ hv01).1).2,
        (log_div_of_rotated_re_pos hu (hpos _ hv01).1 (hpos _ hv00).1).2]
    ring
  let ωtH : ℤ × ℤ → ℂ := fun e => ωH e - ∑ s' ∈ Empty, (k s' : ℂ) * poleEtaH h s' e
  let ωtV : ℤ × ℤ → ℂ := fun e => ωV e - ∑ s' ∈ Empty, (k s' : ℂ) * poleEtaV h s' e
  have hcurl_zero : ∀ a b : ℤ, -(M : ℤ) ≤ a → a < (M : ℤ) → -(M : ℤ) ≤ b → b < (M : ℤ) →
      gridCurl ωtH ωtV (a, b) = 0 := by
    intro a b ha1 ha2 hb1 hb2
    have hs_grid : (a, b) ∈ Grid :=
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨ha1, ha2⟩, Finset.mem_Ico.mpr ⟨hb1, hb2⟩⟩
    rw [gridCurl_sub, gridCurl_finsetSum]
    by_cases hs_filled : (a, b) ∈ Filled
    · rw [hcurl_filled (a, b) hs_filled, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun s' hs' => ?_
      have hne : (a, b) ≠ s' := fun heq => (Finset.mem_sdiff.mp hs').2 (heq ▸ hs_filled)
      rw [pole_curl_ne hh_pos hne, mul_zero]
    · have hs_empty : (a, b) ∈ Empty := Finset.mem_sdiff.mpr ⟨hs_grid, hs_filled⟩
      have hsum : ∑ s' ∈ Empty, (k s' : ℂ) * gridCurl (poleEtaH h s') (poleEtaV h s') (a, b) =
          (k (a, b) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Finset.sum_eq_single (a, b)]
        · rw [pole_curl_self hh_pos]
        · intro s' _ hne
          rw [pole_curl_ne hh_pos hne.symm, mul_zero]
        · intro habs; exact absurd hs_empty habs
      rw [hsum, hk_spec (a, b), sub_self]
  -- Step 6: Vertex potential `Θ₀` on `[-M, M]²` with `exp (Θ₀ v) = Htilde v`
  let Htilde : ℤ × ℤ → ℂ := fun v =>
    Ftilde v * ∏ s' ∈ Empty, (gridVert h v - gridCenter h s') ^ (-k s')
  have hHtilde_ne : ∀ v : ℤ × ℤ, Htilde v ≠ 0 := fun v =>
    mul_ne_zero (hFtilde_ne v) (Finset.prod_ne_zero_iff.mpr fun s' _ =>
      zpow_ne_zero _ (sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos v s')))
  have hexp_ωtH : ∀ e : ℤ × ℤ, Complex.exp (ωtH e) = Htilde (e.1 + 1, e.2) / Htilde (e.1, e.2) := by
    intro e
    simp only [ωtH, Htilde]
    rw [Complex.exp_sub, hexp_ωH, Complex.exp_sum]
    have hprod_exp : (∏ s' ∈ Empty, Complex.exp ((k s' : ℂ) * poleEtaH h s' e))⁻¹ =
        ∏ s' ∈ Empty, ((gridVert h (e.1 + 1, e.2) - gridCenter h s') ^ (-k s') /
                       (gridVert h (e.1, e.2) - gridCenter h s') ^ (-k s')) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun s' _ => ?_
      rw [Complex.exp_int_mul, poleEtaH, Complex.exp_log
        (div_ne_zero (sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos _ _))
          (sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos _ _)))]
      rw [← zpow_neg, div_zpow]
    rw [div_eq_mul_inv, hprod_exp, Finset.prod_div_distrib]
    have h1 := hFtilde_ne (e.1, e.2)
    have h2 : (∏ s' ∈ Empty, (gridVert h (e.1, e.2) - gridCenter h s') ^ (-k s')) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s' _ =>
        zpow_ne_zero _ (sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos _ _))
    field_simp [h1, h2]
  have hexp_ωtV : ∀ e : ℤ × ℤ, Complex.exp (ωtV e) = Htilde (e.1, e.2 + 1) / Htilde (e.1, e.2) := by
    intro e
    simp only [ωtV, Htilde]
    rw [Complex.exp_sub, hexp_ωV, Complex.exp_sum]
    have hprod_exp : (∏ s' ∈ Empty, Complex.exp ((k s' : ℂ) * poleEtaV h s' e))⁻¹ =
        ∏ s' ∈ Empty, ((gridVert h (e.1, e.2 + 1) - gridCenter h s') ^ (-k s') /
                       (gridVert h (e.1, e.2) - gridCenter h s') ^ (-k s')) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun s' _ => ?_
      rw [Complex.exp_int_mul, poleEtaV, Complex.exp_log
        (div_ne_zero (sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos _ _))
          (sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos _ _)))]
      rw [← zpow_neg, div_zpow]
    rw [div_eq_mul_inv, hprod_exp, Finset.prod_div_distrib]
    have h1 := hFtilde_ne (e.1, e.2)
    have h2 : (∏ s' ∈ Empty, (gridVert h (e.1, e.2) - gridCenter h s') ^ (-k s')) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s' _ =>
        zpow_ne_zero _ (sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos _ _))
    field_simp [h1, h2]
  let c₀ : ℂ := Complex.log (Htilde (-(M : ℤ), -(M : ℤ)))
  let Θ₀ : ℤ × ℤ → ℂ := fun v => gridPotential M ωtH ωtV v + c₀
  have hΘ₀_exp : ∀ a b : ℤ, -(M : ℤ) ≤ a → a ≤ (M : ℤ) → -(M : ℤ) ≤ b → b ≤ (M : ℤ) →
      Complex.exp (Θ₀ (a, b)) = Htilde (a, b) := by
    -- First along bottom edge `b = -M`, then up column `a`
    have hbot : ∀ i : ℕ, i ≤ 2 * M →
        Complex.exp (Θ₀ (-(M : ℤ) + (i : ℤ), -(M : ℤ))) = Htilde (-(M : ℤ) + (i : ℤ), -(M : ℤ)) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [Nat.cast_zero, add_zero, Θ₀, gridPotential_origin, zero_add, c₀]
        exact Complex.exp_log (hHtilde_ne _)
      | succ i ih =>
        intro hi
        have hstep := gridPotential_stepH M hcurl_zero
          (a := -(M : ℤ) + (i : ℤ)) (b := -(M : ℤ)) (by omega) (by omega) le_rfl (by omega)
        have hcast : -(M : ℤ) + ((i + 1 : ℕ) : ℤ) = (-(M : ℤ) + (i : ℤ)) + 1 := by push_cast; ring
        rw [hcast]
        have hdiff : Θ₀ ((-(M : ℤ) + (i : ℤ)) + 1, -(M : ℤ)) =
            Θ₀ (-(M : ℤ) + (i : ℤ), -(M : ℤ)) + ωtH (-(M : ℤ) + (i : ℤ), -(M : ℤ)) := by
          simp only [Θ₀]; linear_combination hstep
        rw [hdiff, Complex.exp_add, ih (by omega), hexp_ωtH, mul_div_cancel₀ _ (hHtilde_ne _)]
    intro a b ha1 ha2 hb1 hb2
    have hcol : ∀ j : ℕ, j ≤ 2 * M →
        Complex.exp (Θ₀ (a, -(M : ℤ) + (j : ℤ))) = Htilde (a, -(M : ℤ) + (j : ℤ)) := by
      intro j
      induction j with
      | zero =>
        intro _
        have haeq : -(M : ℤ) + ((a + (M : ℤ)).toNat : ℤ) = a := by omega
        have hres := hbot (a + (M : ℤ)).toNat (by omega)
        rw [haeq] at hres
        simpa using hres
      | succ j ih =>
        intro hj
        have hstep := gridPotential_stepV M ωtH ωtV (a := a) (b := -(M : ℤ) + (j : ℤ)) (by omega)
        have hcast : -(M : ℤ) + ((j + 1 : ℕ) : ℤ) = (-(M : ℤ) + (j : ℤ)) + 1 := by push_cast; ring
        rw [hcast]
        have hdiff : Θ₀ (a, (-(M : ℤ) + (j : ℤ)) + 1) =
            Θ₀ (a, -(M : ℤ) + (j : ℤ)) + ωtV (a, -(M : ℤ) + (j : ℤ)) := by
          simp only [Θ₀]; linear_combination hstep
        rw [hdiff, Complex.exp_add, ih (by omega), hexp_ωtV, mul_div_cancel₀ _ (hHtilde_ne _)]
    have hbeq : -(M : ℤ) + ((b + (M : ℤ)).toNat : ℤ) = b := by omega
    have hres := hcol (b + (M : ℤ)).toNat (by omega)
    rwa [hbeq] at hres
  -- Step 7: Local continuous logarithms `g_loc s` on each `Filled` square `Q s`
  let g_loc : ℤ × ℤ → ℂ → ℂ := fun s z =>
    Θ₀ s + Complex.log (F z / F (gridVert h s)) -
      ∑ s' ∈ Empty, (k s' : ℂ) * Complex.log ((z - gridCenter h s') / (gridVert h s - gridCenter h s'))
  have hg_loc_cont : ∀ s ∈ Filled, ContinuousOn (g_loc s) (gridSquare h s) := by
    intro s hs
    obtain ⟨uF, huF, hposF⟩ := hFilled_halfPlane s hs
    have hv00 : gridVert h s ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 0) (dy := 0) (Or.inl rfl) (Or.inl rfl)
    have hterm1 : ContinuousOn (fun z => Complex.log (F z / F (gridVert h s))) (gridSquare h s) := by
      intro z hz
      have hsp : F z / F (gridVert h s) ∈ Complex.slitPlane :=
        (log_div_of_rotated_re_pos huF (hposF z hz).1 (hposF _ hv00).1).1
      exact continuousWithinAt_log_comp
        ((hF_cont.div_const (F (gridVert h s))).continuousOn z hz) hsp
    have hterm2 : ContinuousOn (fun z =>
        ∑ s' ∈ Empty, (k s' : ℂ) * Complex.log ((z - gridCenter h s') / (gridVert h s - gridCenter h s')))
        (gridSquare h s) := by
      refine continuousOn_finsetSum _ fun s' hs' => ?_
      have hne : s ≠ s' := fun heq => (Finset.mem_sdiff.mp hs').2 (heq ▸ hs)
      obtain ⟨u, hu, hpos⟩ := exists_halfPlane_of_ne_square hh_pos hne
      refine continuousOn_const.mul fun z hz => ?_
      have hsp : (z - gridCenter h s') / (gridVert h s - gridCenter h s') ∈ Complex.slitPlane :=
        (log_div_of_rotated_re_pos hu (hpos z hz) (hpos _ hv00)).1
      have hq_cont : Continuous (fun w : ℂ => (w - gridCenter h s') / (gridVert h s - gridCenter h s')) :=
        (continuous_id.sub continuous_const).div_const _
      exact continuousWithinAt_log_comp (hq_cont.continuousOn z hz) hsp
    exact (continuousOn_const.add hterm1).sub hterm2
  have hg_loc_exp : ∀ s ∈ Filled, ∀ z ∈ gridSquare h s,
      Complex.exp (g_loc s z) = F z * ∏ s' ∈ Empty, (z - gridCenter h s') ^ (-k s') := by
    intro s hs z hz
    have hs_grid := (Finset.mem_filter.mp hs).1
    simp only [Grid, Finset.mem_product, Finset.mem_Ico] at hs_grid
    obtain ⟨_, _, hposF⟩ := hFilled_halfPlane s hs
    have hv00 : gridVert h s ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 0) (dy := 0) (Or.inl rfl) (Or.inl rfl)
    have hFz_ne : F z ≠ 0 := (hposF z hz).2
    have hFv_ne : F (gridVert h s) ≠ 0 := (hposF _ hv00).2
    have hΘ : Complex.exp (Θ₀ s) = Htilde s :=
      hΘ₀_exp s.1 s.2 hs_grid.1.1 (le_of_lt hs_grid.1.2) hs_grid.2.1 (le_of_lt hs_grid.2.2)
    have hFt_eq : Ftilde s = F (gridVert h s) := hFtilde_eq_F s hs s hv00
    simp only [g_loc]
    rw [Complex.exp_sub, Complex.exp_add, hΘ, Complex.exp_log (div_ne_zero hFz_ne hFv_ne),
      Complex.exp_sum]
    have hprod_exp : (∏ s' ∈ Empty, Complex.exp ((k s' : ℂ) *
          Complex.log ((z - gridCenter h s') / (gridVert h s - gridCenter h s'))))⁻¹ =
        ∏ s' ∈ Empty, ((z - gridCenter h s') ^ (-k s') /
          (gridVert h s - gridCenter h s') ^ (-k s')) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun s' hs' => ?_
      have hne : s ≠ s' := fun heq => (Finset.mem_sdiff.mp hs').2 (heq ▸ hs)
      obtain ⟨u, _, hpos⟩ := exists_halfPlane_of_ne_square hh_pos hne
      have hz_ne : z - gridCenter h s' ≠ 0 := fun h0 => by
        have := hpos z hz; simp [h0] at this
      have hv_ne : gridVert h s - gridCenter h s' ≠ 0 :=
        sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos s s')
      rw [Complex.exp_int_mul, Complex.exp_log (div_ne_zero hz_ne hv_ne),
        ← zpow_neg, div_zpow]
    rw [div_eq_mul_inv, hprod_exp, Finset.prod_div_distrib]
    simp only [Htilde, hFt_eq]
    have hvp : (∏ s' ∈ Empty, (gridVert h s - gridCenter h s') ^ (-k s')) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s' _ =>
        zpow_ne_zero _ (sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos s s'))
    field_simp [hFv_ne, hvp]
  -- Step 8: `g_loc s` matches `Θ₀` at all 4 corners of `Q s`
  have hg_loc_corner : ∀ s ∈ Filled, ∀ dx dy : ℤ, (dx = 0 ∨ dx = 1) → (dy = 0 ∨ dy = 1) →
      g_loc s (gridVert h (s.1 + dx, s.2 + dy)) = Θ₀ (s.1 + dx, s.2 + dy) := by
    intro s hs dx dy hdx hdy
    have hs_grid := (Finset.mem_filter.mp hs).1
    simp only [Grid, Finset.mem_product, Finset.mem_Ico] at hs_grid
    obtain ⟨uF, huF, hposF⟩ := hFilled_halfPlane s hs
    have hv00 : gridVert h (s.1, s.2) ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 0) (dy := 0) (Or.inl rfl) (Or.inl rfl)
    have hv10 : gridVert h (s.1 + 1, s.2) ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 1) (dy := 0) (Or.inr rfl) (Or.inl rfl)
    have hv11 : gridVert h (s.1 + 1, s.2 + 1) ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 1) (dy := 1) (Or.inr rfl) (Or.inr rfl)
    have hv01 : gridVert h (s.1, s.2 + 1) ∈ gridSquare h s := by
      simpa using gridVert_mem_gridSquare hh_pos (s := s) (dx := 0) (dy := 1) (Or.inl rfl) (Or.inr rfl)
    rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl
    · -- (0, 0)
      simp only [add_zero, g_loc]
      rw [div_self (hposF _ hv00).2, Complex.log_one, add_zero]
      have hsum0 : ∑ s' ∈ Empty, (k s' : ℂ) *
          Complex.log ((gridVert h s - gridCenter h s') / (gridVert h s - gridCenter h s')) = 0 :=
        Finset.sum_eq_zero fun s' _ => by
          rw [div_self (sub_ne_zero.mpr (gridVert_ne_gridCenter hh_pos s s')), Complex.log_one, mul_zero]
      rw [hsum0, sub_zero]
    · -- (0, 1)
      have hstep := gridPotential_stepV M ωtH ωtV (a := s.1) (b := s.2) hs_grid.2.1
      have hFt0 : Ftilde (s.1, s.2) = F (gridVert h (s.1, s.2)) := hFtilde_eq_F s hs _ hv00
      have hFt1 : Ftilde (s.1, s.2 + 1) = F (gridVert h (s.1, s.2 + 1)) := hFtilde_eq_F s hs _ hv01
      simp only [add_zero, g_loc, Θ₀]
      have hωV_eq : Complex.log (F (gridVert h (s.1, s.2 + 1)) / F (gridVert h (s.1, s.2))) = ωV (s.1, s.2) := by
        simp [ωV, hFt0, hFt1]
      rw [hωV_eq]
      have hsum_eq : ∑ s' ∈ Empty, (k s' : ℂ) *
          Complex.log ((gridVert h (s.1, s.2 + 1) - gridCenter h s') / (gridVert h (s.1, s.2) - gridCenter h s')) =
          ∑ s' ∈ Empty, (k s' : ℂ) * poleEtaV h s' (s.1, s.2) := rfl
      rw [hsum_eq]
      have hωt : ωtV (s.1, s.2) = ωV (s.1, s.2) - ∑ s' ∈ Empty, (k s' : ℂ) * poleEtaV h s' (s.1, s.2) := rfl
      linear_combination -hstep + hωt
    · -- (1, 0)
      have hstep := gridPotential_stepH M hcurl_zero
        hs_grid.1.1 hs_grid.1.2 hs_grid.2.1 (le_of_lt hs_grid.2.2)
      have hFt0 : Ftilde (s.1, s.2) = F (gridVert h (s.1, s.2)) := hFtilde_eq_F s hs _ hv00
      have hFt1 : Ftilde (s.1 + 1, s.2) = F (gridVert h (s.1 + 1, s.2)) := hFtilde_eq_F s hs _ hv10
      simp only [add_zero, g_loc, Θ₀]
      have hωH_eq : Complex.log (F (gridVert h (s.1 + 1, s.2)) / F (gridVert h (s.1, s.2))) = ωH (s.1, s.2) := by
        simp [ωH, hFt0, hFt1]
      rw [hωH_eq]
      have hsum_eq : ∑ s' ∈ Empty, (k s' : ℂ) *
          Complex.log ((gridVert h (s.1 + 1, s.2) - gridCenter h s') / (gridVert h (s.1, s.2) - gridCenter h s')) =
          ∑ s' ∈ Empty, (k s' : ℂ) * poleEtaH h s' (s.1, s.2) := rfl
      rw [hsum_eq]
      have hωt : ωtH (s.1, s.2) = ωH (s.1, s.2) - ∑ s' ∈ Empty, (k s' : ℂ) * poleEtaH h s' (s.1, s.2) := rfl
      linear_combination -hstep + hωt
    · -- (1, 1)
      have hstepH := gridPotential_stepH M hcurl_zero
        hs_grid.1.1 hs_grid.1.2 hs_grid.2.1 (le_of_lt hs_grid.2.2)
      have hstepV := gridPotential_stepV M ωtH ωtV (a := s.1 + 1) (b := s.2) hs_grid.2.1
      have hFt00 : Ftilde (s.1, s.2) = F (gridVert h (s.1, s.2)) := hFtilde_eq_F s hs _ hv00
      have hFt10 : Ftilde (s.1 + 1, s.2) = F (gridVert h (s.1 + 1, s.2)) := hFtilde_eq_F s hs _ hv10
      have hFt11 : Ftilde (s.1 + 1, s.2 + 1) = F (gridVert h (s.1 + 1, s.2 + 1)) := hFtilde_eq_F s hs _ hv11
      have hF_add : Complex.log (F (gridVert h (s.1 + 1, s.2 + 1)) / F (gridVert h (s.1, s.2))) =
          ωH (s.1, s.2) + ωV (s.1 + 1, s.2) := by
        rw [← log_div_add_of_rotated_re_pos huF (hposF _ hv00).1 (hposF _ hv10).1 (hposF _ hv11).1]
        simp [ωH, ωV, hFt00, hFt10, hFt11]
      have hS_add : ∑ s' ∈ Empty, (k s' : ℂ) *
            Complex.log ((gridVert h (s.1 + 1, s.2 + 1) - gridCenter h s') / (gridVert h (s.1, s.2) - gridCenter h s')) =
          (∑ s' ∈ Empty, (k s' : ℂ) * poleEtaH h s' (s.1, s.2)) +
          (∑ s' ∈ Empty, (k s' : ℂ) * poleEtaV h s' (s.1 + 1, s.2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' hs' => ?_
        have hne : s ≠ s' := fun heq => (Finset.mem_sdiff.mp hs').2 (heq ▸ hs)
        obtain ⟨u, hu, hpos⟩ := exists_halfPlane_of_ne_square hh_pos hne
        rw [← log_div_add_of_rotated_re_pos hu (hpos _ hv00) (hpos _ hv10) (hpos _ hv11)]
        simp [poleEtaH, poleEtaV, mul_add]
      simp only [g_loc, Θ₀]
      rw [hF_add, hS_add]
      have hωtH : ωtH (s.1, s.2) = ωH (s.1, s.2) - ∑ s' ∈ Empty, (k s' : ℂ) * poleEtaH h s' (s.1, s.2) := rfl
      have hωtV : ωtV (s.1 + 1, s.2) = ωV (s.1 + 1, s.2) - ∑ s' ∈ Empty, (k s' : ℂ) * poleEtaV h s' (s.1 + 1, s.2) := rfl
      linear_combination -hstepH - hstepV + hωtH + hωtV
  -- Step 9: Overlap agreement on `Q s₁ ∩ Q s₂` for any `s₁, s₂ ∈ Filled`
  have hg_loc_agree : ∀ s₁ ∈ Filled, ∀ s₂ ∈ Filled, ∀ z ∈ gridSquare h s₁ ∩ gridSquare h s₂,
      g_loc s₁ z = g_loc s₂ z := by
    intro s₁ hs₁ s₂ hs₂ z ⟨hz₁, hz₂⟩
    -- Shared corner `v* = (max s₁.1 s₂.1, max s₁.2 s₂.2)`
    let vx : ℤ := max s₁.1 s₂.1
    let vy : ℤ := max s₁.2 s₂.2
    have hvx1 : vx = s₁.1 ∨ vx = s₁.1 + 1 := by
      have hle : (vx : ℝ) ≤ (s₁.1 : ℝ) + 1 := by
        have h1 : (s₁.1 : ℝ) * h ≤ z.re := hz₁.1
        have h2 : (s₂.1 : ℝ) * h ≤ z.re := hz₂.1
        have h3 : z.re ≤ ((s₁.1 : ℝ) + 1) * h := hz₁.2.1
        have hmax : (vx : ℝ) * h ≤ z.re := by
          simp only [vx, Int.cast_max, max_mul_of_nonneg _ _ hh_pos.le]; exact max_le h1 h2
        nlinarith
      have hleZ : vx ≤ s₁.1 + 1 := by exact_mod_cast hle
      have hgeZ : s₁.1 ≤ vx := le_max_left _ _
      omega
    have hvx2 : vx = s₂.1 ∨ vx = s₂.1 + 1 := by
      have hle : (vx : ℝ) ≤ (s₂.1 : ℝ) + 1 := by
        have h1 : (s₁.1 : ℝ) * h ≤ z.re := hz₁.1
        have h2 : (s₂.1 : ℝ) * h ≤ z.re := hz₂.1
        have h3 : z.re ≤ ((s₂.1 : ℝ) + 1) * h := hz₂.2.1
        have hmax : (vx : ℝ) * h ≤ z.re := by
          simp only [vx, Int.cast_max, max_mul_of_nonneg _ _ hh_pos.le]; exact max_le h1 h2
        nlinarith
      have hleZ : vx ≤ s₂.1 + 1 := by exact_mod_cast hle
      have hgeZ : s₂.1 ≤ vx := le_max_right _ _
      omega
    have hvy1 : vy = s₁.2 ∨ vy = s₁.2 + 1 := by
      have hle : (vy : ℝ) ≤ (s₁.2 : ℝ) + 1 := by
        have h1 : (s₁.2 : ℝ) * h ≤ z.im := hz₁.2.2.1
        have h2 : (s₂.2 : ℝ) * h ≤ z.im := hz₂.2.2.1
        have h3 : z.im ≤ ((s₁.2 : ℝ) + 1) * h := hz₁.2.2.2
        have hmax : (vy : ℝ) * h ≤ z.im := by
          simp only [vy, Int.cast_max, max_mul_of_nonneg _ _ hh_pos.le]; exact max_le h1 h2
        nlinarith
      have hleZ : vy ≤ s₁.2 + 1 := by exact_mod_cast hle
      have hgeZ : s₁.2 ≤ vy := le_max_left _ _
      omega
    have hvy2 : vy = s₂.2 ∨ vy = s₂.2 + 1 := by
      have hle : (vy : ℝ) ≤ (s₂.2 : ℝ) + 1 := by
        have h1 : (s₁.2 : ℝ) * h ≤ z.im := hz₁.2.2.1
        have h2 : (s₂.2 : ℝ) * h ≤ z.im := hz₂.2.2.1
        have h3 : z.im ≤ ((s₂.2 : ℝ) + 1) * h := hz₂.2.2.2
        have hmax : (vy : ℝ) * h ≤ z.im := by
          simp only [vy, Int.cast_max, max_mul_of_nonneg _ _ hh_pos.le]; exact max_le h1 h2
        nlinarith
      have hleZ : vy ≤ s₂.2 + 1 := by exact_mod_cast hle
      have hgeZ : s₂.2 ≤ vy := le_max_right _ _
      omega
    have hv_in_1 : gridVert h (vx, vy) ∈ gridSquare h s₁ := by
      have hdx : vx - s₁.1 = 0 ∨ vx - s₁.1 = 1 := by omega
      have hdy : vy - s₁.2 = 0 ∨ vy - s₁.2 = 1 := by omega
      simpa using gridVert_mem_gridSquare hh_pos (s := s₁) hdx hdy
    have hv_in_2 : gridVert h (vx, vy) ∈ gridSquare h s₂ := by
      have hdx : vx - s₂.1 = 0 ∨ vx - s₂.1 = 1 := by omega
      have hdy : vy - s₂.2 = 0 ∨ vy - s₂.2 = 1 := by omega
      simpa using gridVert_mem_gridSquare hh_pos (s := s₂) hdx hdy
    have hg_at_v : g_loc s₁ (gridVert h (vx, vy)) = g_loc s₂ (gridVert h (vx, vy)) := by
      have h1 : g_loc s₁ (gridVert h (vx, vy)) = Θ₀ (vx, vy) := by
        have hdx : vx - s₁.1 = 0 ∨ vx - s₁.1 = 1 := by omega
        have hdy : vy - s₁.2 = 0 ∨ vy - s₁.2 = 1 := by omega
        simpa using hg_loc_corner s₁ hs₁ (vx - s₁.1) (vy - s₁.2) hdx hdy
      have h2 : g_loc s₂ (gridVert h (vx, vy)) = Θ₀ (vx, vy) := by
        have hdx : vx - s₂.1 = 0 ∨ vx - s₂.1 = 1 := by omega
        have hdy : vy - s₂.2 = 0 ∨ vy - s₂.2 = 1 := by omega
        simpa using hg_loc_corner s₂ hs₂ (vx - s₂.1) (vy - s₂.2) hdx hdy
      rw [h1, h2]
    -- Straight-line segment `γ(t) = (1 - t) * v* + t * z` stays in `Q s₁ ∩ Q s₂`
    let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * gridVert h (vx, vy) + (t : ℂ) * z
    have hγ_sub : ∀ s, gridVert h (vx, vy) ∈ gridSquare h s → z ∈ gridSquare h s →
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ gridSquare h s := by
      intro s hv_s hz_s t ht
      have hre : (γ t).re = (1 - t) * (gridVert h (vx, vy)).re + t * z.re := by simp [γ]
      have him : (γ t).im = (1 - t) * (gridVert h (vx, vy)).im + t * z.im := by simp [γ]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hre]; rw [hre]; rw [him]; rw [him]]
      · nlinarith [ht.1, ht.2, hv_s.1, hz_s.1]
      · nlinarith [ht.1, ht.2, hv_s.2.1, hz_s.2.1]
      · nlinarith [ht.1, ht.2, hv_s.2.2.1, hz_s.2.2.1]
      · nlinarith [ht.1, ht.2, hv_s.2.2.2, hz_s.2.2.2]
    have hγ_cont : Continuous γ := by unfold γ; fun_prop
    have hdiff_cont : ContinuousOn (fun t => g_loc s₁ (γ t) - g_loc s₂ (γ t)) (Icc 0 1) :=
      ((hg_loc_cont s₁ hs₁).comp hγ_cont.continuousOn (hγ_sub s₁ hv_in_1 hz₁)).sub
      ((hg_loc_cont s₂ hs₂).comp hγ_cont.continuousOn (hγ_sub s₂ hv_in_2 hz₂))
    have hdiff_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (g_loc s₁ (γ t) - g_loc s₂ (γ t)) = 1 := by
      intro t ht
      rw [Complex.exp_sub, hg_loc_exp s₁ hs₁ _ (hγ_sub s₁ hv_in_1 hz₁ t ht),
        hg_loc_exp s₂ hs₂ _ (hγ_sub s₂ hv_in_2 hz₂ t ht)]
      obtain ⟨_, _, hposF⟩ := hFilled_halfPlane s₁ hs₁
      have hF_ne := (hposF _ (hγ_sub s₁ hv_in_1 hz₁ t ht)).2
      have hP_ne : (∏ s' ∈ Empty, (γ t - gridCenter h s') ^ (-k s')) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun s' hs' => zpow_ne_zero _ ?_
        have hne : s₁ ≠ s' := fun heq => (Finset.mem_sdiff.mp hs').2 (heq ▸ hs₁)
        obtain ⟨_, _, hpos⟩ := exists_halfPlane_of_ne_square hh_pos hne
        intro h0; have := hpos _ (hγ_sub s₁ hv_in_1 hz₁ t ht); simp [h0] at this
      exact div_self (mul_ne_zero hF_ne hP_ne)
    have h01 := eq_of_continuousOn_Icc_exp_eq_one hdiff_cont hdiff_exp
    have hγ0 : γ 0 = gridVert h (vx, vy) := by simp [γ]
    have hγ1 : γ 1 = z := by simp [γ]
    rw [hγ0, hγ1, hg_at_v, sub_self] at h01
    exact sub_eq_zero.mp h01.symm
  -- Step 10: Paste `g_loc s` over the finite closed cover `{Q s | s ∈ Filled}`
  let g : ℂ → ℂ := fun z =>
    if hex : ∃ s ∈ Filled, z ∈ gridSquare h s then g_loc (Classical.choose hex) z else 0
  have hg_eq : ∀ s ∈ Filled, ∀ z ∈ gridSquare h s, g z = g_loc s z := by
    intro s hs z hz
    have hex : ∃ s' ∈ Filled, z ∈ gridSquare h s' := ⟨s, hs, hz⟩
    simp only [g, dif_pos hex]
    have hspec := Classical.choose_spec hex
    exact hg_loc_agree _ hspec.1 s hs z ⟨hspec.2, hz⟩
  have hg_cont_union : ContinuousOn g (⋃ s ∈ Filled, gridSquare h s) :=
    continuousOn_biUnion_of_isClosed (fun s _ => isClosed_gridSquare h s) fun s hs =>
      (hg_loc_cont s hs).congr fun z hz => hg_eq s hs z hz
  -- Assemble the conclusion!
  refine ⟨Empty, gridCenter h, k, ?_, ?_⟩
  · intro s hs hmem
    have hnot : ¬ (gridSquare h s ∩ α).Nonempty := by
      intro hne
      exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1, hne⟩)
    exact hnot ⟨gridCenter h s, gridCenter_mem_gridSquare hh_pos s, hmem⟩
  · refine ⟨fun z : ↥α => g z.1,
      hg_cont_union.comp_continuous continuous_subtype_val (fun z => hα_cover z.2), fun z => ?_⟩
    obtain ⟨s, hs, hz_s⟩ := mem_iUnion₂.mp (hα_cover z.2)
    dsimp only
    rw [hg_eq s hs z.1 hz_s, hg_loc_exp s hs z.1 hz_s, hF_ext z]



/-! ## Module 3: Eilenberg–Bruschlinsky Equivalence and Main Theorem -/

/-- Two points in `↥(αᶜ)` have the same `ConnectedComponents` class iff one lies in `connectedComponentIn (αᶜ)` of the other. -/
lemma connectedComponents_mk_eq_iff_mem_connectedComponentIn {α : Set ℂ}
    (x y : ↥(αᶜ)) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      y.1 ∈ connectedComponentIn (αᶜ) x.1 := by
  rw [ConnectedComponents.coe_eq_coe]
  constructor
  · intro h
    have hy : y ∈ connectedComponent x := h ▸ mem_connectedComponent
    have hpre : IsPreconnected ((Subtype.val : ↥(αᶜ) → ℂ) '' connectedComponent x) :=
      isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hsub : (Subtype.val : ↥(αᶜ) → ℂ) '' connectedComponent x ⊆ connectedComponentIn (αᶜ) x.1 :=
      hpre.subset_connectedComponentIn ⟨x, mem_connectedComponent, rfl⟩
        (by rintro _ ⟨z, _, rfl⟩; exact z.2)
    exact hsub ⟨y, hy, rfl⟩
  · intro h
    let S : Set ↥(αᶜ) := (Subtype.val : ↥(αᶜ) → ℂ) ⁻¹' connectedComponentIn (αᶜ) x.1
    have himg : (Subtype.val : ↥(αᶜ) → ℂ) '' S = connectedComponentIn (αᶜ) x.1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz
        exact ⟨⟨z, connectedComponentIn_subset (αᶜ) x.1 hz⟩, hz, rfl⟩
    have hS_pre : IsPreconnected S := by
      have hpre : IsPreconnected ((Subtype.val : ↥(αᶜ) → ℂ) '' S) := by
        rw [himg]; exact isPreconnected_connectedComponentIn
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp hpre
    have hxS : x ∈ S := mem_connectedComponentIn x.2
    have hS_sub : S ⊆ connectedComponent x := hS_pre.subset_connectedComponent hxS
    have hy_in : y ∈ connectedComponent x := hS_sub h
    exact connectedComponent_eq hy_in

/-- For compact `α ⊆ ℂ`, there is a unique unbounded component `U_∞ = connectedComponentIn (αᶜ) p_∞` of `αᶜ`,
and every other component is bounded. -/
lemma exists_unbounded_component {α : Set ℂ} (hα : IsCompact α) :
    ∃ (p_inf : ℂ) (_ : p_inf ∈ αᶜ),
      ¬ Bornology.IsBounded (connectedComponentIn (αᶜ) p_inf) ∧
      ∀ q : ℂ, q ∈ αᶜ →
        (q ∈ connectedComponentIn (αᶜ) p_inf ↔
          ¬ Bornology.IsBounded (connectedComponentIn (αᶜ) q)) := by
  obtain ⟨R₀, hR₀⟩ := hα.isBounded.subset_ball 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hα_ball : α ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hout_sub : (Metric.ball (0 : ℂ) R)ᶜ ⊆ αᶜ := compl_subset_compl.mpr hα_ball
  have hout_conn : IsConnected (Metric.ball (0 : ℂ) R)ᶜ := isConnected_compl_ball_complex hR_pos
  have hp_out : (R : ℂ) ∈ (Metric.ball (0 : ℂ) R)ᶜ := by simp [Metric.mem_ball, abs_of_pos hR_pos]
  have hp_inf : (R : ℂ) ∈ αᶜ := hout_sub hp_out
  have hout_in_U : (Metric.ball (0 : ℂ) R)ᶜ ⊆ connectedComponentIn (αᶜ) (R : ℂ) :=
    hout_conn.isPreconnected.subset_connectedComponentIn hp_out hout_sub
  have hunb_U : ¬ Bornology.IsBounded (connectedComponentIn (αᶜ) (R : ℂ)) := by
    intro hbdd
    obtain ⟨B, hB⟩ := hbdd.subset_ball 0
    let M : ℝ := max R (B + 1)
    have hM_out : (M : ℂ) ∈ (Metric.ball (0 : ℂ) R)ᶜ := by
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs, not_lt]
      rw [abs_of_pos (lt_of_lt_of_le hR_pos (le_max_left _ _))]
      exact le_max_left _ _
    have hM_ball := Metric.mem_ball.mp (hB (hout_in_U hM_out))
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le hR_pos (le_max_left _ _))] at hM_ball
    linarith [le_max_right R (B + 1)]
  refine ⟨(R : ℂ), hp_inf, hunb_U, fun q hq => ?_⟩
  constructor
  · intro hqU
    rwa [← connectedComponentIn_eq hqU]
  · intro hqunb
    have hmeet : ∃ w ∈ connectedComponentIn (αᶜ) q, w ∈ (Metric.ball (0 : ℂ) R)ᶜ := by
      by_contra hnot
      push Not at hnot
      exact hqunb ((Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset fun w hw => by
        simpa [Metric.mem_ball, dist_zero_right] using hnot w hw)
    obtain ⟨w, hw_q, hw_out⟩ := hmeet
    have hw_R : w ∈ connectedComponentIn (αᶜ) (R : ℂ) := hout_in_U hw_out
    have heq : connectedComponentIn (αᶜ) q = connectedComponentIn (αᶜ) (R : ℂ) :=
      (connectedComponentIn_eq hw_q).trans (connectedComponentIn_eq hw_R).symm
    exact heq ▸ mem_connectedComponentIn hq

/-- Cardinality `2` characterization for a type with a distinguished basepoint `c₀`. -/
lemma natCard_eq_two_iff {ι : Type*} (c₀ : ι) :
    Nat.card ι = 2 ↔ ∃ c₁ : ι, c₁ ≠ c₀ ∧ ∀ c : ι, c = c₀ ∨ c = c₁ := by
  constructor
  · intro hcard
    have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype ι := Fintype.ofFinite ι
    have hfc : Fintype.card ι = 2 := by simpa [Nat.card_eq_fintype_card] using hcard
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨c₁, hc₁⟩ := exists_ne c₀
    refine ⟨c₁, hc₁, fun c => ?_⟩
    by_contra hneither
    push Not at hneither
    have hsub : ({c₀, c₁, c} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
    have h3 : ({c₀, c₁, c} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hneither.2.symm]
      · simp [hc₁.symm, hneither.1.symm]
    omega
  · rintro ⟨c₁, hc₁, hall⟩
    let e : ι ≃ Bool :=
      { toFun := fun c => if c = c₀ then false else true
        invFun := fun b => if b then c₁ else c₀
        left_inv := fun c => by
          rcases hall c with rfl | rfl
          · simp
          · simp [hc₁]
        right_inv := fun b => by
          cases b <;> simp [hc₁] }
    rw [Nat.card_congr e]
    simp

/-- **Eilenberg–Bruschlinsky Equivalence (n = 2):** For compact `α ⊆ ℂ`, `αᶜ` has exactly `2`
connected components iff `↥α` satisfies `RankOne`. -/
theorem card_connectedComponents_eq_two_iff_rankOne {α : Set ℂ} (hα : IsCompact α) :
    Nat.card (ConnectedComponents ↥(αᶜ)) = 2 ↔ RankOne ↥α := by
  obtain ⟨p_inf, hp_inf, hunb_inf, hunb_iff⟩ := exists_unbounded_component hα
  set U_inf := connectedComponentIn (αᶜ) p_inf
  let c_inf : ConnectedComponents ↥(αᶜ) := ConnectedComponents.mk ⟨p_inf, hp_inf⟩
  rw [natCard_eq_two_iff c_inf]
  constructor
  · -- Forward: `∃ c₁ ≠ c_inf, ∀ c, c = c_inf ∨ c = c₁` ⇒ `RankOne ↥α`
    rintro ⟨c₁, hc₁_ne, hall⟩
    obtain ⟨⟨p₁, hp₁⟩, hc₁_eq⟩ := ConnectedComponents.surjective_coe c₁
    set U₁ := connectedComponentIn (αᶜ) p₁
    have hp₁_not_Uinf : p₁ ∉ U_inf := by
      intro hmem
      apply hc₁_ne
      rw [← hc₁_eq]
      exact ((connectedComponents_mk_eq_iff_mem_connectedComponentIn ⟨p_inf, hp_inf⟩ ⟨p₁, hp₁⟩).mpr hmem).symm
    have hU₁_bdd : Bornology.IsBounded U₁ := by
      by_contra hunb
      exact hp₁_not_Uinf ((hunb_iff p₁ hp₁).mpr hunb)
    have hp_inf_not_clU₁ : p_inf ∉ closure U₁ := by
      have hUinf_open : IsOpen U_inf := hα.isClosed.isOpen_compl.connectedComponentIn
      intro hcl
      obtain ⟨w, hw_inf, hw_1⟩ := mem_closure_iff.mp hcl U_inf hUinf_open (mem_connectedComponentIn hp_inf)
      have heq : U₁ = U_inf := (connectedComponentIn_eq hw_1).trans (connectedComponentIn_eq hw_inf).symm
      exact hp₁_not_Uinf (heq ▸ mem_connectedComponentIn hp₁)
    -- Candidate generator `f₀ z = z - p₁`
    refine ⟨fun z : ↥α => z.1 - p₁, continuous_subtype_val.sub continuous_const,
      fun z => sub_ne_zero.mpr fun (h : z.1 = p₁) => hp₁ (h ▸ z.2), ?_, ?_⟩
    · -- `¬ HasContLog (fun z => z - p₁)` by Core Lemma 1 with `(m, n) = (1, 0)`
      intro hlog
      have hlog' : HasContLog (fun z : ↥α => (z.1 - p₁) ^ (1 : ℤ) * (z.1 - p_inf) ^ (0 : ℤ)) := by
        simpa using hlog
      have h10 := pole_exp_eq_zero_of_hasContLog hα hp₁ hU₁_bdd hp_inf_not_clU₁ hlog'
      omega
    · -- Every continuous nowhere-zero `f : ↥α → ℂ` reduces to a power of `z - p₁`
      intro f hf_cont hf_ne
      obtain ⟨S, q, k, hq_out, hdecomp⟩ := exists_pole_decomp hα hf_cont hf_ne
      let S₁ : Finset (ℤ × ℤ) := S.filter (fun s => q s ∈ U₁)
      let S_inf : Finset (ℤ × ℤ) := S \ S₁
      have hS_inf_mem : ∀ s ∈ S_inf, q s ∈ U_inf := by
        intro s hs
        have hsS : s ∈ S := (Finset.mem_sdiff.mp hs).1
        have hsnot : q s ∉ U₁ := fun h => (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨hsS, h⟩)
        have hcs := hall (ConnectedComponents.mk ⟨q s, hq_out s hsS⟩)
        rcases hcs with h_inf | h_1
        · exact (connectedComponents_mk_eq_iff_mem_connectedComponentIn
            ⟨p_inf, hp_inf⟩ ⟨q s, hq_out s hsS⟩).mp h_inf.symm
        · rw [← hc₁_eq] at h_1
          exact absurd ((connectedComponents_mk_eq_iff_mem_connectedComponentIn
            ⟨p₁, hp₁⟩ ⟨q s, hq_out s hsS⟩).mp h_1.symm) hsnot
      -- Trivial poles in `S_inf`
      have hlog_inf : HasContLog (fun z : ↥α => ∏ s ∈ S_inf, (z.1 - q s) ^ (k s)) := by
        refine hasContLog_prod S_inf (fun s (z : ↥α) => (z.1 - q s) ^ (k s)) fun s hs => ?_
        have hsS : s ∈ S := (Finset.mem_sdiff.mp hs).1
        have hqs_unb : ¬ Bornology.IsBounded (connectedComponentIn (αᶜ) (q s)) :=
          (hunb_iff (q s) (hq_out s hsS)).mp (hS_inf_mem s hs)
        exact hasContLog_zpow (hasContLog_pole_of_unbounded hα (hq_out s hsS) hqs_unb) (k s)
      -- Poles in `S₁` reduce to `p₁`
      have hlog_1 : HasContLog (fun z : ↥α => ∏ s ∈ S₁, ((z.1 - q s) * (z.1 - p₁)⁻¹) ^ (k s)) := by
        refine hasContLog_prod S₁ (fun s (z : ↥α) => ((z.1 - q s) * (z.1 - p₁)⁻¹) ^ (k s)) fun s hs => ?_
        have hqs_U1 : q s ∈ U₁ := (Finset.mem_filter.mp hs).2
        have hdiv := hasContLog_pole_div_of_same_component hα hp₁ hqs_U1
        have hinv := hasContLog_inv hdiv
        have hrew : (fun z : ↥α => ((z.1 - p₁) * (z.1 - q s)⁻¹)⁻¹) =
            fun z : ↥α => (z.1 - q s) * (z.1 - p₁)⁻¹ := by
          ext z; rw [mul_inv, inv_inv, mul_comm]
        rw [hrew] at hinv
        exact hasContLog_zpow hinv (k s)
      let K : ℤ := ∑ s ∈ S₁, k s
      refine ⟨K, ?_⟩
      have hprod := hasContLog_mul hdecomp (hasContLog_mul hlog_inf hlog_1)
      have heq : (fun z : ↥α =>
            (f z * ∏ s ∈ S, (z.1 - q s) ^ (-k s)) *
            ((∏ s ∈ S_inf, (z.1 - q s) ^ (k s)) *
             (∏ s ∈ S₁, ((z.1 - q s) * (z.1 - p₁)⁻¹) ^ (k s)))) =
          fun z : ↥α => f z * (z.1 - p₁) ^ (-K) := by
        ext z
        have hS_split : ∏ s ∈ S, (z.1 - q s) ^ (-k s) =
            (∏ s ∈ S_inf, (z.1 - q s) ^ (-k s)) * (∏ s ∈ S₁, (z.1 - q s) ^ (-k s)) := by
          have hun : S_inf ∪ S₁ = S := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
          have hdisj : Disjoint S_inf S₁ := disjoint_sdiff_self_left
          rw [← hun, Finset.prod_union hdisj]
        have hS1_split : ∏ s ∈ S₁, ((z.1 - q s) * (z.1 - p₁)⁻¹) ^ (k s) =
            (∏ s ∈ S₁, (z.1 - q s) ^ (k s)) * (z.1 - p₁) ^ (-K) := by
          have h1 : ∀ s ∈ S₁, ((z.1 - q s) * (z.1 - p₁)⁻¹) ^ (k s) =
              (z.1 - q s) ^ (k s) * (z.1 - p₁) ^ (-k s) := fun s _ => by
            rw [mul_zpow, inv_zpow', zpow_neg]
          rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
          congr 1
          have hz_ne : z.1 - p₁ ≠ 0 := sub_ne_zero.mpr fun (h : z.1 = p₁) => hp₁ (h ▸ z.2)
          rw [show -K = ∑ s ∈ S₁, (-k s) by simp [K, Finset.sum_neg_distrib]]
          clear h1 hS_split
          induction S₁ using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hz_ne, ih]
        have hcancel_inf : (∏ s ∈ S_inf, (z.1 - q s) ^ (-k s)) * (∏ s ∈ S_inf, (z.1 - q s) ^ (k s)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun s hs => ?_
          have hsS : s ∈ S := (Finset.mem_sdiff.mp hs).1
          have hne : z.1 - q s ≠ 0 := sub_ne_zero.mpr fun (h : z.1 = q s) => hq_out s hsS (h ▸ z.2)
          rw [← zpow_add₀ hne, neg_add_cancel, zpow_zero]
        have hcancel_1 : (∏ s ∈ S₁, (z.1 - q s) ^ (-k s)) * (∏ s ∈ S₁, (z.1 - q s) ^ (k s)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun s hs => ?_
          have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
          have hne : z.1 - q s ≠ 0 := sub_ne_zero.mpr fun (h : z.1 = q s) => hq_out s hsS (h ▸ z.2)
          rw [← zpow_add₀ hne, neg_add_cancel, zpow_zero]
        rw [hS_split, hS1_split]
        calc (f z * ((∏ s ∈ S_inf, (z.1 - q s) ^ (-k s)) * ∏ s ∈ S₁, (z.1 - q s) ^ (-k s))) *
              ((∏ s ∈ S_inf, (z.1 - q s) ^ (k s)) * ((∏ s ∈ S₁, (z.1 - q s) ^ (k s)) * (z.1 - p₁) ^ (-K)))
            = f z * ((∏ s ∈ S_inf, (z.1 - q s) ^ (-k s)) * (∏ s ∈ S_inf, (z.1 - q s) ^ (k s))) *
              ((∏ s ∈ S₁, (z.1 - q s) ^ (-k s)) * (∏ s ∈ S₁, (z.1 - q s) ^ (k s))) * (z.1 - p₁) ^ (-K) := by ring
          _ = f z * 1 * 1 * (z.1 - p₁) ^ (-K) := by rw [hcancel_inf, hcancel_1]
          _ = f z * (z.1 - p₁) ^ (-K) := by ring
      rwa [heq] at hprod
  · -- Backward: `RankOne ↥α` ⇒ `∃ c₁ ≠ c_inf, ∀ c, c = c_inf ∨ c = c₁`
    rintro ⟨f₀, hf₀_cont, hf₀_ne, hf₀_nlog, hgen⟩
    -- Step A: Must have at least one component `c₁ ≠ c_inf`
    have hex1 : ∃ c₁ : ConnectedComponents ↥(αᶜ), c₁ ≠ c_inf := by
      by_contra hall_inf
      push Not at hall_inf
      obtain ⟨S, q, k, hq_out, hdecomp⟩ := exists_pole_decomp hα hf₀_cont hf₀_ne
      have hlog_S : HasContLog (fun z : ↥α => ∏ s ∈ S, (z.1 - q s) ^ (k s)) := by
        refine hasContLog_prod S (fun s (z : ↥α) => (z.1 - q s) ^ (k s)) fun s hs => ?_
        have hc_eq : ConnectedComponents.mk ⟨q s, hq_out s hs⟩ = c_inf := hall_inf _
        have hqs_Uinf : q s ∈ U_inf :=
          (connectedComponents_mk_eq_iff_mem_connectedComponentIn
            ⟨p_inf, hp_inf⟩ ⟨q s, hq_out s hs⟩).mp hc_eq.symm
        have hqs_unb : ¬ Bornology.IsBounded (connectedComponentIn (αᶜ) (q s)) :=
          (hunb_iff (q s) (hq_out s hs)).mp hqs_Uinf
        exact hasContLog_zpow (hasContLog_pole_of_unbounded hα (hq_out s hs) hqs_unb) (k s)
      have hmul := hasContLog_mul hdecomp hlog_S
      have heq : (fun z : ↥α => (f₀ z * ∏ s ∈ S, (z.1 - q s) ^ (-k s)) * ∏ s ∈ S, (z.1 - q s) ^ (k s)) = f₀ := by
        ext z
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        have h1 : ∏ s ∈ S, (z.1 - q s) ^ (-k s) * (z.1 - q s) ^ (k s) = 1 :=
          Finset.prod_eq_one fun s hs => by
            have hne : z.1 - q s ≠ 0 := sub_ne_zero.mpr fun (h : z.1 = q s) => hq_out s hs (h ▸ z.2)
            rw [← zpow_add₀ hne, neg_add_cancel, zpow_zero]
        rw [h1, mul_one]
      rw [heq] at hmul
      exact hf₀_nlog hmul
    obtain ⟨c₁, hc₁_ne⟩ := hex1
    refine ⟨c₁, hc₁_ne, fun c₂ => ?_⟩
    by_contra hneither
    push Not at hneither
    obtain ⟨hc₂_inf, hc₂_1⟩ := hneither
    obtain ⟨⟨p₁, hp₁⟩, hc₁_eq⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨⟨p₂, hp₂⟩, hc₂_eq⟩ := ConnectedComponents.surjective_coe c₂
    set U₁ := connectedComponentIn (αᶜ) p₁
    set U₂ := connectedComponentIn (αᶜ) p₂
    have hU₁_bdd : Bornology.IsBounded U₁ := by
      by_contra hunb
      apply hc₁_ne
      rw [← hc₁_eq]
      exact ((connectedComponents_mk_eq_iff_mem_connectedComponentIn ⟨p_inf, hp_inf⟩ ⟨p₁, hp₁⟩).mpr
        ((hunb_iff p₁ hp₁).mpr hunb)).symm
    have hU₂_bdd : Bornology.IsBounded U₂ := by
      by_contra hunb
      apply hc₂_inf
      rw [← hc₂_eq]
      exact ((connectedComponents_mk_eq_iff_mem_connectedComponentIn ⟨p_inf, hp_inf⟩ ⟨p₂, hp₂⟩).mpr
        ((hunb_iff p₂ hp₂).mpr hunb)).symm
    have hU1_ne_U2 : p₁ ∉ closure U₂ ∧ p₂ ∉ closure U₁ := by
      have hU₁_open : IsOpen U₁ := hα.isClosed.isOpen_compl.connectedComponentIn
      have hU₂_open : IsOpen U₂ := hα.isClosed.isOpen_compl.connectedComponentIn
      have hdisj : ∀ w, w ∈ U₁ → w ∈ U₂ → False := fun w hw1 hw2 => by
        have heq : U₂ = U₁ := (connectedComponentIn_eq hw2).trans (connectedComponentIn_eq hw1).symm
        have hp2_in : p₂ ∈ U₁ := heq ▸ mem_connectedComponentIn hp₂
        apply hc₂_1
        rw [← hc₁_eq, ← hc₂_eq]
        exact ((connectedComponents_mk_eq_iff_mem_connectedComponentIn ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩).mpr hp2_in).symm
      constructor
      · intro hcl
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hcl U₁ hU₁_open (mem_connectedComponentIn hp₁)
        exact hdisj w hw1 hw2
      · intro hcl
        obtain ⟨w, hw2, hw1⟩ := mem_closure_iff.mp hcl U₂ hU₂_open (mem_connectedComponentIn hp₂)
        exact hdisj w hw1 hw2
    -- Express `z - p₁` and `z - p₂` in terms of `f₀`
    obtain ⟨k₁, hk₁⟩ := hgen (fun z : ↥α => z.1 - p₁)
      (continuous_subtype_val.sub continuous_const)
      (fun z => sub_ne_zero.mpr fun (h : z.1 = p₁) => hp₁ (h ▸ z.2))
    obtain ⟨k₂, hk₂⟩ := hgen (fun z : ↥α => z.1 - p₂)
      (continuous_subtype_val.sub continuous_const)
      (fun z => sub_ne_zero.mpr fun (h : z.1 = p₂) => hp₂ (h ▸ z.2))
    have hk₁_ne : k₁ ≠ 0 := by
      intro hk0
      rw [hk0] at hk₁
      have hlog1 : HasContLog (fun z : ↥α => (z.1 - p₁) ^ (1 : ℤ) * (z.1 - p₂) ^ (0 : ℤ)) := by
        simpa using hk₁
      have h10 := pole_exp_eq_zero_of_hasContLog hα hp₁ hU₁_bdd hU1_ne_U2.2 hlog1
      omega
    -- Eliminate `f₀`: `(z - p₂)^(-k₁) * (z - p₁)^k₂` has a continuous log!
    have helim := hasContLog_mul (hasContLog_zpow hk₂ (-k₁)) (hasContLog_zpow hk₁ k₂)
    have heq_elim : (fun z : ↥α =>
          ((z.1 - p₂) * (f₀ z) ^ (-k₂)) ^ (-k₁) * ((z.1 - p₁) * (f₀ z) ^ (-k₁)) ^ k₂) =
        fun z : ↥α => (z.1 - p₂) ^ (-k₁) * (z.1 - p₁) ^ k₂ := by
      ext z
      rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
      have hpow : (f₀ z) ^ (-k₂ * -k₁) * (f₀ z) ^ (-k₁ * k₂) = 1 := by
        rw [← zpow_add₀ (hf₀_ne z), show -k₂ * -k₁ + -k₁ * k₂ = 0 by ring, zpow_zero]
      calc (z.1 - p₂) ^ (-k₁) * (f₀ z) ^ (-k₂ * -k₁) * ((z.1 - p₁) ^ k₂ * (f₀ z) ^ (-k₁ * k₂))
          = (z.1 - p₂) ^ (-k₁) * (z.1 - p₁) ^ k₂ * ((f₀ z) ^ (-k₂ * -k₁) * (f₀ z) ^ (-k₁ * k₂)) := by ring
        _ = (z.1 - p₂) ^ (-k₁) * (z.1 - p₁) ^ k₂ := by rw [hpow, mul_one]
    rw [heq_elim] at helim
    have hneg_k1_zero := pole_exp_eq_zero_of_hasContLog hα hp₂ hU₂_bdd hU1_ne_U2.1 helim
    omega

/-! ### Homeomorphism transfer `ℝ × ℝ ≃ₜ ℂ` -/

def mapConnectedComponents {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Continuous f) :
    ConnectedComponents A → ConnectedComponents B :=
  Quotient.lift (fun a => ConnectedComponents.mk (f a)) fun a b hab => by
    rw [ConnectedComponents.coe_eq_coe]
    have hb : b ∈ connectedComponent a := hab ▸ mem_connectedComponent
    have hsub : f '' connectedComponent a ⊆ connectedComponent (f a) :=
      (isPreconnected_connectedComponent.image f hf.continuousOn).subset_connectedComponent
        ⟨a, mem_connectedComponent, rfl⟩
    exact connectedComponent_eq (hsub ⟨b, hb, rfl⟩)

lemma natCard_connectedComponents_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  let eqv : ConnectedComponents X ≃ ConnectedComponents Y :=
    { toFun := mapConnectedComponents e e.continuous
      invFun := mapConnectedComponents e.symm e.symm.continuous
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
        simp
      right_inv := fun c => by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
        change ConnectedComponents.mk (e (e.symm y)) = ConnectedComponents.mk y
        simp }
  exact Nat.card_congr eqv

def homeomorphSubtypeImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set X) : ↥s ≃ₜ ↥(e '' s) where
  toFun x := ⟨e x.1, mem_image_of_mem e x.2⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma card_connectedComponents_eq_two_iff_rankOne_prod {α : Set (ℝ × ℝ)} (hα : IsCompact α) :
    Nat.card (ConnectedComponents ↥(αᶜ)) = 2 ↔ RankOne ↥α := by
  let e : (ℝ × ℝ) ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.symm
  have hcompl_eq : e '' (αᶜ) = (e '' α)ᶜ := e.toEquiv.image_compl α
  have he_compl : ↥(αᶜ) ≃ₜ ↥((e '' α)ᶜ) :=
    (homeomorphSubtypeImage e (αᶜ)).trans (Homeomorph.setCongr hcompl_eq)
  have he_α : ↥α ≃ₜ ↥(e '' α) := homeomorphSubtypeImage e α
  rw [natCard_connectedComponents_congr he_compl,
      card_connectedComponents_eq_two_iff_rankOne (hα.image e.continuous),
      ← rankOne_iff_of_homeomorph he_α]

end MO188420

theorem OMA.solution : type_of% @OMA.S_mo_188420.main := by
  intro α β hα_comp _ hβ_comp _ ⟨e⟩
  rw [MO188420.card_connectedComponents_eq_two_iff_rankOne_prod hα_comp,
      MO188420.card_connectedComponents_eq_two_iff_rankOne_prod hβ_comp]
  exact MO188420.rankOne_iff_of_homeomorph e
