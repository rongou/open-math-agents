import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1
import Mathlib

-- Step Erdos504.erdos_504.variants.sendov.R1.H2: Sendov (1995) lower bound for > 2^(n-1) points.
-- Credit: @dynamicwebpaige

/-!
# Sendov (1995) Lower Bound for More Than `2 ^ (n - 1)` Points

Proof of `Erdos504.erdos_504.variants.sendov.R1.H2`: any finite set `S` of more than `2 ^ (n - 1)`
complex numbers (`n >= 3`) contains three distinct points with angle at least
`(1 - 2 / (2 * n - 1)) * pi`.

Outline (`theta = 2 * pi / (2 * n - 1)`, assuming all distinct angles `< pi - theta`):
1. Sine-wave crossing graph on `V = {(p, q) in S x S : p != q}` with curve
   `f_p(t) = Re(p * exp(-i * t))` and crossing angle `ang(p, q) = arg(q - p) - pi / 2`.
2. Sine-Wave Uncrossing Theorem: every closed walk `C` of winding number `k >= 1` has
   `wt(C) <= (2 * n - 2) * k`, proved by strong induction on `k` via IVT self-intersection.
3. Non-negative cycle costs yield a Bellman-Ford integer potential `dp` on `V`, symmetrized to
   an integer potential `h` mod `(4 * n - 4)`.
4. Bucketing `h` mod `(4 * n - 4)` into pairs `{2 * r, 2 * r + 1}` forbids two-paths in any
   bucket `r < n - 1`, giving an injection `S -> (Fin (n - 1) -> Bool)` and `|S| <= 2 ^ (n - 1)`.
-/

namespace OMA.SendovH2

open Real

section BasicAngles

def Cong2Pi (a b : ℝ) : Prop :=
  ∃ m : ℤ, a - b = (m : ℝ) * (2 * π)

lemma cong2Pi_refl (a : ℝ) : Cong2Pi a a := ⟨0, by simp⟩

lemma cong2Pi_symm {a b : ℝ} (h : Cong2Pi a b) : Cong2Pi b a := by
  obtain ⟨m, hm⟩ := h
  refine ⟨-m, ?_⟩
  push_cast
  linarith

lemma cong2Pi_trans {a b c : ℝ} (h1 : Cong2Pi a b) (h2 : Cong2Pi b c) : Cong2Pi a c := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  refine ⟨m1 + m2, ?_⟩
  push_cast
  linarith

lemma cong2Pi_add {a b c d : ℝ} (h1 : Cong2Pi a b) (h2 : Cong2Pi c d) :
    Cong2Pi (a + c) (b + d) := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  refine ⟨m1 + m2, ?_⟩
  push_cast
  linarith

lemma cong2Pi_sub {a b c d : ℝ} (h1 : Cong2Pi a b) (h2 : Cong2Pi c d) :
    Cong2Pi (a - c) (b - d) := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  refine ⟨m1 - m2, ?_⟩
  push_cast
  linarith

lemma cong2Pi_iff_exp_eq {a b : ℝ} :
    Cong2Pi a b ↔ Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : (a : ℂ) = (b : ℂ) + (m : ℂ) * (2 * (π : ℂ)) := by
      exact_mod_cast (by linarith : a = b + (m : ℝ) * (2 * π))
    rw [h1]
    ring
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith

lemma cong2Pi_toIcoMod (a x : ℝ) : Cong2Pi (toIcoMod Real.two_pi_pos a x) x := by
  refine ⟨-(toIcoDiv Real.two_pi_pos a x), ?_⟩
  rw [toIcoMod]
  simp only [zsmul_eq_mul, Int.cast_neg]
  ring

lemma eq_of_cong2Pi_of_abs_lt {a b : ℝ} (h : Cong2Pi a b) (hab : |a - b| < 2 * π) : a = b := by
  obtain ⟨m, hm⟩ := h
  rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have hm1 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hm2 : |m| < 1 := by exact_mod_cast hm1
  rw [abs_lt] at hm2
  have hm0 : m = 0 := by omega
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul] at hm
  linarith

lemma toIcoMod_eq_of_cong2Pi {a x y : ℝ} (h : Cong2Pi x y)
    (hx1 : a ≤ x) (hx2 : x < a + 2 * π) : toIcoMod Real.two_pi_pos a y = x := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos a y
  have hc := cong2Pi_trans (cong2Pi_toIcoMod a y) (cong2Pi_symm h)
  apply eq_of_cong2Pi_of_abs_lt hc
  rw [abs_lt]
  constructor <;> linarith [hmem.1, hmem.2]

lemma toIcoMod_eq_of_cong2Pi_eq {a x y : ℝ} (h : Cong2Pi x y) :
    toIcoMod Real.two_pi_pos a x = toIcoMod Real.two_pi_pos a y := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos a x
  exact (toIcoMod_eq_of_cong2Pi (cong2Pi_trans (cong2Pi_toIcoMod a x) h) hmem.1 hmem.2).symm

lemma cos_eq_of_cong2Pi {a b : ℝ} (h : Cong2Pi a b) : Real.cos a = Real.cos b := by
  have he := cong2Pi_iff_exp_eq.mp h
  have hre := congrArg Complex.re he
  simpa [Complex.exp_ofReal_mul_I_re] using hre

lemma sin_eq_of_cong2Pi {a b : ℝ} (h : Cong2Pi a b) : Real.sin a = Real.sin b := by
  have he := cong2Pi_iff_exp_eq.mp h
  have him := congrArg Complex.im he
  simpa [Complex.exp_ofReal_mul_I_im] using him

noncomputable def sw (p : ℂ) (φ : ℝ) : ℝ := p.re * Real.cos φ + p.im * Real.sin φ

lemma sw_congr (p : ℂ) {a b : ℝ} (h : Cong2Pi a b) : sw p a = sw p b := by
  unfold sw
  rw [cos_eq_of_cong2Pi h, sin_eq_of_cong2Pi h]

lemma sw_continuous (p : ℂ) : Continuous (sw p) := by
  unfold sw
  fun_prop

lemma sw_sub (p q : ℂ) (φ : ℝ) : sw q φ - sw p φ = sw (q - p) φ := by
  simp only [sw, Complex.sub_re, Complex.sub_im]
  ring

lemma sw_eq_norm_mul_cos (w : ℂ) (φ : ℝ) :
    sw w φ = ‖w‖ * Real.cos (Complex.arg w - φ) := by
  have hw := Complex.norm_mul_exp_arg_mul_I w
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hre him
  unfold sw
  rw [← hre, ← him, Real.cos_sub]
  ring

lemma cong2Pi_arg_neg {w : ℂ} (hw : w ≠ 0) :
    Cong2Pi (Complex.arg (-w)) (Complex.arg w + π) := by
  rw [cong2Pi_iff_exp_eq]
  have h1 := Complex.norm_mul_exp_arg_mul_I w
  have h2 := Complex.norm_mul_exp_arg_mul_I (-w)
  rw [norm_neg] at h2
  have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hw).ne'
  apply mul_left_cancel₀ hn
  rw [h2]
  have he : Complex.exp (((Complex.arg w + π : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [he, mul_neg, h1]

lemma angle_eq_of_cong2Pi {p q r : ℂ} (hpq : p ≠ q) (hrq : r ≠ q) {δ : ℝ}
    (hδ1 : 0 ≤ δ) (hδ2 : δ ≤ π)
    (hc : Cong2Pi (Complex.arg (r - q) - Complex.arg (p - q)) δ ∨
          Cong2Pi (Complex.arg (p - q) - Complex.arg (r - q)) δ) :
    EuclideanGeometry.angle p q r = δ := by
  have hp0 : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hr0 : r - q ≠ 0 := sub_ne_zero.mpr hrq
  have hnp : 0 < ‖p - q‖ := norm_pos_iff.mpr hp0
  have hnr : 0 < ‖r - q‖ := norm_pos_iff.mpr hr0
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  have e1 : p - q = ‖p - q‖ • Complex.exp ((Complex.arg (p - q) : ℂ) * Complex.I) := by
    simp [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have e2 : r - q = ‖r - q‖ • Complex.exp ((Complex.arg (r - q) : ℂ) * Complex.I) := by
    simp [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  rw [e1, e2, InnerProductGeometry.angle_smul_left_of_pos _ _ hnp,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hnr]
  unfold InnerProductGeometry.angle
  have hin : inner ℝ (Complex.exp ((Complex.arg (p - q) : ℂ) * Complex.I))
      (Complex.exp ((Complex.arg (r - q) : ℂ) * Complex.I)) = Real.cos δ := by
    have hbase : inner ℝ (Complex.exp ((Complex.arg (p - q) : ℂ) * Complex.I))
        (Complex.exp ((Complex.arg (r - q) : ℂ) * Complex.I)) =
        Real.cos (Complex.arg (r - q) - Complex.arg (p - q)) := by
      rw [Real.cos_sub, Complex.inner]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    rw [hbase]
    rcases hc with h | h
    · exact cos_eq_of_cong2Pi h
    · rw [← Real.cos_neg, neg_sub]
      exact cos_eq_of_cong2Pi h
  rw [hin, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  simp only [mul_one, div_one]
  exact Real.arccos_cos hδ1 hδ2

lemma continuousOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ContinuousOn f (Set.Icc a b)) (h2 : ContinuousOn f (Set.Icc b c)) :
    ContinuousOn f (Set.Icc a c) := by
  have hu : Set.Icc a b ∪ Set.Icc b c = Set.Icc a c := Set.Icc_union_Icc_eq_Icc hab hbc
  rw [← hu]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

end BasicAngles

section CrossingGraph

variable {n : ℕ} {S : Finset ℂ}

abbrev V (S : Finset ℂ) := {v : S × S // v.1 ≠ v.2}

def bar (v : V S) : V S := ⟨(v.1.2, v.1.1), v.2.symm⟩

lemma bar_bar (v : V S) : bar (bar v) = v := by
  rcases v with ⟨⟨a, b⟩, h⟩
  rfl

lemma bar_ne (v : V S) : bar v ≠ v := by
  intro h
  have := congrArg (fun x : V S => x.1.1) h
  exact v.2.symm this

noncomputable def ang (v : V S) : ℝ :=
  Complex.arg ((v.1.2 : ℂ) - (v.1.1 : ℂ)) - π / 2

lemma v_sub_ne_zero (v : V S) : (v.1.2 : ℂ) - (v.1.1 : ℂ) ≠ 0 := by
  intro h
  apply v.2
  exact Subtype.ext (sub_eq_zero.mp h).symm

lemma cong2Pi_ang_bar (v : V S) : Cong2Pi (ang (bar v)) (ang v + π) := by
  unfold ang bar
  have h1 : ((v.1.1 : ℂ) - (v.1.2 : ℂ)) = -((v.1.2 : ℂ) - (v.1.1 : ℂ)) := by ring
  rw [h1]
  have hc := cong2Pi_arg_neg (v_sub_ne_zero v)
  obtain ⟨m, hm⟩ := hc
  refine ⟨m, ?_⟩
  linarith

lemma sw_eq_at_ang (v : V S) : sw (v.1.1 : ℂ) (ang v) = sw (v.1.2 : ℂ) (ang v) := by
  have h := sw_sub (v.1.1 : ℂ) (v.1.2 : ℂ) (ang v)
  rw [sw_eq_norm_mul_cos ((v.1.2 : ℂ) - (v.1.1 : ℂ))] at h
  have ha : Complex.arg ((v.1.2 : ℂ) - (v.1.1 : ℂ)) - ang v = π / 2 := by
    unfold ang; ring
  rw [ha, Real.cos_pi_div_two, mul_zero] at h
  linarith

lemma sw_eq_iff_ang {p q : S} (hpq : p ≠ q) (t : ℝ) :
    sw (p : ℂ) t = sw (q : ℂ) t ↔
      Cong2Pi t (ang (⟨(p, q), hpq⟩ : V S)) ∨ Cong2Pi t (ang (⟨(q, p), hpq.symm⟩ : V S)) := by
  have hsub : (q : ℂ) - (p : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => hpq (Subtype.ext h.symm))
  have hn : ‖(q : ℂ) - (p : ℂ)‖ ≠ 0 := (norm_pos_iff.mpr hsub).ne'
  have hdiff : sw (p : ℂ) t = sw (q : ℂ) t ↔ Real.cos (Complex.arg ((q : ℂ) - (p : ℂ)) - t) = 0 := by
    have hs := sw_sub (p : ℂ) (q : ℂ) t
    rw [sw_eq_norm_mul_cos ((q : ℂ) - (p : ℂ))] at hs
    constructor
    · intro heq
      have : ‖(q : ℂ) - (p : ℂ)‖ * Real.cos (Complex.arg ((q : ℂ) - (p : ℂ)) - t) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hn
    · intro hcos
      rw [hcos, mul_zero] at hs
      linarith
  rw [hdiff, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      refine ⟨-m, ?_⟩
      unfold ang
      rw [hm] at hk
      push_cast at hk ⊢
      linarith
    · right
      have hbar := cong2Pi_ang_bar (⟨(p, q), hpq⟩ : V S)
      have h1 : Cong2Pi t (ang (⟨(p, q), hpq⟩ : V S) + π) := by
        refine ⟨-(m + 1), ?_⟩
        unfold ang
        rw [hm] at hk
        push_cast at hk ⊢
        linarith
      exact cong2Pi_trans h1 (cong2Pi_symm hbar)
  · rintro (h | h)
    · obtain ⟨m, hm⟩ := h
      refine ⟨-2 * m, ?_⟩
      unfold ang at hm
      push_cast
      linarith
    · have hbar := cong2Pi_ang_bar (⟨(p, q), hpq⟩ : V S)
      have h1 := cong2Pi_trans h hbar
      obtain ⟨m, hm⟩ := h1
      refine ⟨-2 * m - 1, ?_⟩
      unfold ang at hm
      push_cast
      linarith

noncomputable def dphi (u v : V S) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (ang v - ang u)

lemma dphi_nonneg (u v : V S) : 0 ≤ dphi u v :=
  (toIcoMod_mem_Ico Real.two_pi_pos 0 _).1

lemma dphi_lt_two_pi (u v : V S) : dphi u v < 2 * π := by
  have h := (toIcoMod_mem_Ico Real.two_pi_pos 0 (ang v - ang u)).2
  unfold dphi
  linarith

lemma cong2Pi_dphi (u v : V S) : Cong2Pi (dphi u v) (ang v - ang u) :=
  cong2Pi_toIcoMod 0 (ang v - ang u)

lemma dphi_self (u : V S) : dphi u u = 0 := by
  apply toIcoMod_eq_of_cong2Pi
  · simp [cong2Pi_refl]
  · linarith
  · linarith [Real.pi_pos]

lemma dphi_to_bar (u : V S) : dphi u (bar u) = π := by
  apply toIcoMod_eq_of_cong2Pi
  · have hb := cong2Pi_ang_bar u
    have h1 := cong2Pi_sub (cong2Pi_symm hb) (cong2Pi_refl (ang u))
    simpa [add_sub_cancel_left] using h1
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

lemma dphi_bar (u v : V S) : dphi (bar u) (bar v) = dphi u v := by
  apply toIcoMod_eq_of_cong2Pi_eq
  have h1 := cong2Pi_sub (cong2Pi_ang_bar v) (cong2Pi_ang_bar u)
  have h2 : (ang v + π) - (ang u + π) = ang v - ang u := by ring
  rwa [h2] at h1

lemma dphi_eq_of_cong2Pi {u v : V S} {δ : ℝ} (hδ1 : 0 ≤ δ) (hδ2 : δ < 2 * π)
    (hc : Cong2Pi δ (ang v - ang u)) : dphi u v = δ :=
  toIcoMod_eq_of_cong2Pi hc hδ1 (by linarith)

lemma dphi_to_bar_of_lt_pi {u v : V S} (h1 : 0 < dphi u v) (h2 : dphi u v < π) :
    dphi v (bar u) = π - dphi u v := by
  apply dphi_eq_of_cong2Pi (by linarith) (by linarith [Real.pi_pos])
  have hc1 := cong2Pi_ang_bar u
  have hc2 := cong2Pi_dphi u v
  obtain ⟨m1, hm1⟩ := hc1
  obtain ⟨m2, hm2⟩ := hc2
  refine ⟨-(m1 + m2), ?_⟩
  push_cast
  linarith

lemma dphi_swap_of_gt_pi {u v : V S} (h1 : π < dphi u v) :
    dphi v u = 2 * π - dphi u v := by
  have h2 := dphi_lt_two_pi u v
  apply dphi_eq_of_cong2Pi (by linarith) (by linarith [Real.pi_pos])
  have hc := cong2Pi_dphi u v
  obtain ⟨m, hm⟩ := hc
  refine ⟨1 - m, ?_⟩
  push_cast
  linarith

def Inc (p : S) (v : V S) : Prop := v.1.1 = p ∨ v.1.2 = p

noncomputable def sgn (p : S) (v : V S) : Bool := decide (v.1.2 = p)

lemma inc_bar {p : S} {v : V S} (h : Inc p v) : Inc p (bar v) := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma sgn_bar {p : S} {v : V S} (h : Inc p v) : sgn p (bar v) = !sgn p v := by
  unfold sgn bar
  rcases h with h1 | h2
  · have hne : v.1.2 ≠ p := fun h => v.2 (h1.trans h.symm)
    simp [h1, hne]
  · have hne : v.1.1 ≠ p := fun h => v.2 (h.trans h2.symm)
    simp [h2, hne]

lemma sw_eq_of_inc {p q : S} {v : V S} (hp : Inc p v) (hq : Inc q v) :
    sw (p : ℂ) (ang v) = sw (q : ℂ) (ang v) := by
  have h1 := sw_eq_at_ang v
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> subst hp <;> subst hq <;> simp [h1]

def EdgeOn (p : S) (u v : V S) : Prop :=
  Inc p u ∧ Inc p v ∧ 0 < dphi u v ∧ dphi u v < π

def Edge (u v : V S) : Prop :=
  ∃ p : S, EdgeOn p u v

lemma edge_bar {u v : V S} (h : Edge u v) : Edge (bar u) (bar v) := by
  obtain ⟨p, hp1, hp2, h3, h4⟩ := h
  exact ⟨p, inc_bar hp1, inc_bar hp2, by rwa [dphi_bar], by rwa [dphi_bar]⟩

lemma edgeOn_unique {p q : S} {u v : V S} (hp : EdgeOn p u v) (hq : EdgeOn q u v) : p = q := by
  by_contra hpq
  have hu : (u.1.1 = p ∧ u.1.2 = q) ∨ (u.1.1 = q ∧ u.1.2 = p) := by
    rcases hp.1 with h1 | h1 <;> rcases hq.1 with h2 | h2
    · exact absurd (h1.symm.trans h2) hpq
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hpq
  have hv : (v.1.1 = p ∧ v.1.2 = q) ∨ (v.1.1 = q ∧ v.1.2 = p) := by
    rcases hp.2.1 with h1 | h1 <;> rcases hq.2.1 with h2 | h2
    · exact absurd (h1.symm.trans h2) hpq
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (h1.symm.trans h2) hpq
  have hne : v = u ∨ v = bar u := by
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;> rcases hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
    · left; exact Subtype.ext (Prod.ext (hv1.trans hu1.symm) (hv2.trans hu2.symm))
    · right; exact Subtype.ext (Prod.ext (hv1.trans hu2.symm) (hv2.trans hu1.symm))
    · right; exact Subtype.ext (Prod.ext (hv1.trans hu2.symm) (hv2.trans hu1.symm))
    · left; exact Subtype.ext (Prod.ext (hv1.trans hu1.symm) (hv2.trans hu2.symm))
  rcases hne with rfl | rfl
  · have h1 := hp.2.2.1; rw [dphi_self] at h1; linarith
  · have h2 := hp.2.2.2; rw [dphi_to_bar] at h2; linarith

noncomputable def edgePt {u v : V S} (h : Edge u v) : S :=
  Classical.choose h

lemma edgePt_spec {u v : V S} (h : Edge u v) : EdgeOn (edgePt h) u v :=
  Classical.choose_spec h

lemma edgePt_eq_of_edgeOn {p : S} {u v : V S} (h : Edge u v) (hp : EdgeOn p u v) :
    edgePt h = p :=
  edgeOn_unique (edgePt_spec h) hp

open Classical in
noncomputable def wt (u v : V S) : ℤ :=
  if h : Edge u v then
    if sgn (edgePt h) u = sgn (edgePt h) v then 0 else 1
  else 0

lemma wt_of_edgeOn {p : S} {u v : V S} (hp : EdgeOn p u v) :
    wt u v = if sgn p u = sgn p v then 0 else 1 := by
  have h : Edge u v := ⟨p, hp⟩
  unfold wt
  rw [dif_pos h, edgePt_eq_of_edgeOn h hp]

lemma wt_nonneg (u v : V S) : 0 ≤ wt u v := by
  unfold wt
  split_ifs <;> omega

lemma wt_bar {u v : V S} (h : Edge u v) : wt (bar u) (bar v) = wt u v := by
  obtain ⟨p, hp⟩ := h
  have hpb : EdgeOn p (bar u) (bar v) :=
    ⟨inc_bar hp.1, inc_bar hp.2.1, by rw [dphi_bar]; exact hp.2.2.1, by rw [dphi_bar]; exact hp.2.2.2⟩
  rw [wt_of_edgeOn hp, wt_of_edgeOn hpb, sgn_bar hp.1, sgn_bar hp.2.1]
  cases sgn p u <;> cases sgn p v <;> rfl

lemma wt_tri {p : S} {a b c : V S} (h1 : EdgeOn p a b) (h2 : EdgeOn p b c) (h3 : EdgeOn p a c) :
    wt a c ≤ wt a b + wt b c := by
  rw [wt_of_edgeOn h1, wt_of_edgeOn h2, wt_of_edgeOn h3]
  cases sgn p a <;> cases sgn p b <;> cases sgn p c <;> decide

structure NoBigAngle (n : ℕ) (S : Finset ℂ) : Prop where
  hn : 2 ≤ n
  hangle : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
    EuclideanGeometry.angle x z y < (1 - 2 / (2 * (n : ℝ) - 1)) * π

lemma theta_pos (hn : 2 ≤ n) : 0 < 2 * π / (2 * (n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  exact div_pos Real.two_pi_pos hden

lemma target_eq_pi_sub :
    (1 - 2 / (2 * (n : ℝ) - 1)) * π = π - 2 * π / (2 * (n : ℝ) - 1) := by
  ring

lemma angle_lt_pi (G : NoBigAngle n S) {x z y : ℂ}
    (hx : x ∈ S) (hz : z ∈ S) (hy : y ∈ S) (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) :
    EuclideanGeometry.angle x z y < π := by
  have h := G.hangle x hx z hz y hy hxz hyz hxy
  rw [target_eq_pi_sub] at h
  linarith [theta_pos G.hn]

lemma not_collinear_same_ray (G : NoBigAngle n S) {p x y : S}
    (hxp : x ≠ p) (hyp : y ≠ p) (hxy : x ≠ y)
    (hc : Cong2Pi (Complex.arg ((x : ℂ) - (p : ℂ))) (Complex.arg ((y : ℂ) - (p : ℂ)))) :
    False := by
  have hxpC : (x : ℂ) ≠ (p : ℂ) := fun h => hxp (Subtype.ext h)
  have hypC : (y : ℂ) ≠ (p : ℂ) := fun h => hyp (Subtype.ext h)
  have hxyC : (x : ℂ) ≠ (y : ℂ) := fun h => hxy (Subtype.ext h)
  have he : Complex.exp ((Complex.arg ((x : ℂ) - (p : ℂ)) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg ((y : ℂ) - (p : ℂ)) : ℂ) * Complex.I) :=
    cong2Pi_iff_exp_eq.mp hc
  set u := Complex.exp ((Complex.arg ((x : ℂ) - (p : ℂ)) : ℂ) * Complex.I)
  have ex : (x : ℂ) - (p : ℂ) = (‖(x : ℂ) - (p : ℂ)‖ : ℂ) * u :=
    (Complex.norm_mul_exp_arg_mul_I _).symm
  have ey : (y : ℂ) - (p : ℂ) = (‖(y : ℂ) - (p : ℂ)‖ : ℂ) * u := by
    rw [he]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have hneq : ‖(x : ℂ) - (p : ℂ)‖ ≠ ‖(y : ℂ) - (p : ℂ)‖ := by
    intro heq
    have : (x : ℂ) - (p : ℂ) = (y : ℂ) - (p : ℂ) := by rw [ex, ey, heq]
    exact hxyC (by linear_combination this)
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have hpx : (p : ℂ) - (x : ℂ) = -((x : ℂ) - (p : ℂ)) := by ring
    have hyx : (y : ℂ) - (x : ℂ) = ((‖(y : ℂ) - (p : ℂ)‖ - ‖(x : ℂ) - (p : ℂ)‖ : ℝ) : ℂ) * u := by
      push_cast; linear_combination ey - ex
    have hpos : 0 < ‖(y : ℂ) - (p : ℂ)‖ - ‖(x : ℂ) - (p : ℂ)‖ := by linarith
    have hang_yx : Cong2Pi (Complex.arg ((y : ℂ) - (x : ℂ))) (Complex.arg ((x : ℂ) - (p : ℂ))) := by
      rw [cong2Pi_iff_exp_eq]
      have h1 := Complex.norm_mul_exp_arg_mul_I ((y : ℂ) - (x : ℂ))
      have hnyx : ‖(y : ℂ) - (x : ℂ)‖ = ‖(y : ℂ) - (p : ℂ)‖ - ‖(x : ℂ) - (p : ℂ)‖ := by
        rw [hyx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnyx] at h1
      have hne0 : (((‖(y : ℂ) - (p : ℂ)‖ - ‖(x : ℂ) - (p : ℂ)‖ : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast hpos.ne'
      exact mul_left_cancel₀ hne0 (h1.trans hyx)
    have hang_px : Cong2Pi (Complex.arg ((p : ℂ) - (x : ℂ))) (Complex.arg ((x : ℂ) - (p : ℂ)) + π) := by
      rw [hpx]; exact cong2Pi_arg_neg (sub_ne_zero.mpr hxpC)
    have hpi_eq : EuclideanGeometry.angle (p : ℂ) (x : ℂ) (y : ℂ) = π := by
      apply angle_eq_of_cong2Pi hxpC.symm hxyC.symm Real.pi_pos.le (le_refl _)
      right
      have hsub := cong2Pi_sub hang_px hang_yx
      simpa [add_sub_cancel_left] using hsub
    have hlt_pi := angle_lt_pi G p.2 x.2 y.2 hxpC.symm hxyC.symm hypC.symm
    linarith
  · have hpy : (p : ℂ) - (y : ℂ) = -((y : ℂ) - (p : ℂ)) := by ring
    have hxyv : (x : ℂ) - (y : ℂ) = ((‖(x : ℂ) - (p : ℂ)‖ - ‖(y : ℂ) - (p : ℂ)‖ : ℝ) : ℂ) * u := by
      push_cast; linear_combination ex - ey
    have hpos : 0 < ‖(x : ℂ) - (p : ℂ)‖ - ‖(y : ℂ) - (p : ℂ)‖ := by linarith
    have hang_xy : Cong2Pi (Complex.arg ((x : ℂ) - (y : ℂ))) (Complex.arg ((x : ℂ) - (p : ℂ))) := by
      rw [cong2Pi_iff_exp_eq]
      have h1 := Complex.norm_mul_exp_arg_mul_I ((x : ℂ) - (y : ℂ))
      have hnxy : ‖(x : ℂ) - (y : ℂ)‖ = ‖(x : ℂ) - (p : ℂ)‖ - ‖(y : ℂ) - (p : ℂ)‖ := by
        rw [hxyv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnxy] at h1
      have hne0 : (((‖(x : ℂ) - (p : ℂ)‖ - ‖(y : ℂ) - (p : ℂ)‖ : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast hpos.ne'
      exact mul_left_cancel₀ hne0 (h1.trans hxyv)
    have hang_py : Cong2Pi (Complex.arg ((p : ℂ) - (y : ℂ))) (Complex.arg ((x : ℂ) - (p : ℂ)) + π) := by
      rw [hpy]
      exact cong2Pi_trans (cong2Pi_arg_neg (sub_ne_zero.mpr hypC))
        (cong2Pi_add (cong2Pi_symm hc) (cong2Pi_refl π))
    have hpi_eq : EuclideanGeometry.angle (p : ℂ) (y : ℂ) (x : ℂ) = π := by
      apply angle_eq_of_cong2Pi hypC.symm hxyC Real.pi_pos.le (le_refl _)
      right
      have hsub := cong2Pi_sub hang_py hang_xy
      simpa [add_sub_cancel_left] using hsub
    have hlt_pi := angle_lt_pi G p.2 y.2 x.2 hypC.symm hxyC hxpC.symm
    linarith

lemma inc_ang_unique (G : NoBigAngle n S) {p : S} {u v : V S}
    (hu : Inc p u) (hv : Inc p v) (hc : Cong2Pi (ang u) (ang v)) : u = v := by
  by_contra huv
  rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
  · have hxy : u.1.2 ≠ v.1.2 := fun h => huv (Subtype.ext (Prod.ext (hu1.trans hv1.symm) h))
    have hxp : u.1.2 ≠ p := fun h => u.2 (hu1.trans h.symm)
    have hyp : v.1.2 ≠ p := fun h => v.2 (hv1.trans h.symm)
    have harg : Cong2Pi (Complex.arg ((u.1.2 : ℂ) - (p : ℂ))) (Complex.arg ((v.1.2 : ℂ) - (p : ℂ))) := by
      unfold ang at hc
      rw [hu1, hv1] at hc
      obtain ⟨m, hm⟩ := hc
      exact ⟨m, by linarith⟩
    exact not_collinear_same_ray G hxp hyp hxy harg
  · have hxp : u.1.2 ≠ p := fun h => u.2 (hu1.trans h.symm)
    have hyp : v.1.1 ≠ p := fun h => v.2 (h.trans hv2.symm)
    by_cases hxy : u.1.2 = v.1.1
    · have hvb : v = bar u := Subtype.ext (Prod.ext hxy.symm (hv2.trans hu1.symm))
      rw [hvb] at hc
      have hbar := cong2Pi_ang_bar u
      have hc0 := cong2Pi_trans hc hbar
      obtain ⟨m, hm⟩ := hc0
      have : (2 * m + 1 : ℤ) = 0 := by
        have h1 : ((2 * m + 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
        have h2 := (mul_eq_zero.mp h1).resolve_right Real.pi_pos.ne'
        exact_mod_cast h2
      omega
    · have hxpC : (u.1.2 : ℂ) ≠ (p : ℂ) := fun h => hxp (Subtype.ext h)
      have hypC : (v.1.1 : ℂ) ≠ (p : ℂ) := fun h => hyp (Subtype.ext h)
      have hxyC : (u.1.2 : ℂ) ≠ (v.1.1 : ℂ) := fun h => hxy (Subtype.ext h)
      have hneg : Cong2Pi (Complex.arg ((p : ℂ) - (v.1.1 : ℂ))) (Complex.arg ((v.1.1 : ℂ) - (p : ℂ)) + π) := by
        have e : (p : ℂ) - (v.1.1 : ℂ) = -((v.1.1 : ℂ) - (p : ℂ)) := by ring
        rw [e]; exact cong2Pi_arg_neg (sub_ne_zero.mpr hypC)
      have harg : Cong2Pi (Complex.arg ((u.1.2 : ℂ) - (p : ℂ)) - Complex.arg ((v.1.1 : ℂ) - (p : ℂ))) π := by
        unfold ang at hc
        rw [hu1, hv2] at hc
        obtain ⟨m1, hm1⟩ := hc
        obtain ⟨m2, hm2⟩ := hneg
        refine ⟨m1 + m2, ?_⟩
        push_cast; linarith
      have hpi_eq : EuclideanGeometry.angle (v.1.1 : ℂ) (p : ℂ) (u.1.2 : ℂ) = π :=
        angle_eq_of_cong2Pi hypC hxpC Real.pi_pos.le (le_refl _) (Or.inl harg)
      have hlt_pi := angle_lt_pi G v.1.1.2 p.2 u.1.2.2 hypC hxpC hxyC.symm
      linarith
  · have hxp : u.1.1 ≠ p := fun h => u.2 (h.trans hu2.symm)
    have hyp : v.1.2 ≠ p := fun h => v.2 (hv1.trans h.symm)
    by_cases hxy : u.1.1 = v.1.2
    · have hvb : v = bar u := Subtype.ext (Prod.ext (hv1.trans hu2.symm) hxy.symm)
      rw [hvb] at hc
      have hbar := cong2Pi_ang_bar u
      have hc0 := cong2Pi_trans hc hbar
      obtain ⟨m, hm⟩ := hc0
      have : (2 * m + 1 : ℤ) = 0 := by
        have h1 : ((2 * m + 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
        have h2 := (mul_eq_zero.mp h1).resolve_right Real.pi_pos.ne'
        exact_mod_cast h2
      omega
    · have hxpC : (u.1.1 : ℂ) ≠ (p : ℂ) := fun h => hxp (Subtype.ext h)
      have hypC : (v.1.2 : ℂ) ≠ (p : ℂ) := fun h => hyp (Subtype.ext h)
      have hxyC : (u.1.1 : ℂ) ≠ (v.1.2 : ℂ) := fun h => hxy (Subtype.ext h)
      have hneg : Cong2Pi (Complex.arg ((p : ℂ) - (u.1.1 : ℂ))) (Complex.arg ((u.1.1 : ℂ) - (p : ℂ)) + π) := by
        have e : (p : ℂ) - (u.1.1 : ℂ) = -((u.1.1 : ℂ) - (p : ℂ)) := by ring
        rw [e]; exact cong2Pi_arg_neg (sub_ne_zero.mpr hxpC)
      have harg : Cong2Pi (Complex.arg ((u.1.1 : ℂ) - (p : ℂ)) - Complex.arg ((v.1.2 : ℂ) - (p : ℂ))) (-π) := by
        unfold ang at hc
        rw [hu2, hv1] at hc
        obtain ⟨m1, hm1⟩ := hc
        obtain ⟨m2, hm2⟩ := hneg
        refine ⟨m1 - m2, ?_⟩
        push_cast; linarith
      have harg' : Cong2Pi (Complex.arg ((v.1.2 : ℂ) - (p : ℂ)) - Complex.arg ((u.1.1 : ℂ) - (p : ℂ))) π := by
        obtain ⟨m, hm⟩ := harg
        refine ⟨-m, ?_⟩
        push_cast; linarith
      have hpi_eq : EuclideanGeometry.angle (u.1.1 : ℂ) (p : ℂ) (v.1.2 : ℂ) = π :=
        angle_eq_of_cong2Pi hxpC hypC Real.pi_pos.le (le_refl _) (Or.inl harg')
      have hlt_pi := angle_lt_pi G u.1.1.2 p.2 v.1.2.2 hxpC hypC hxyC
      linarith
  · have hxy : u.1.1 ≠ v.1.1 := fun h => huv (Subtype.ext (Prod.ext h (hu2.trans hv2.symm)))
    have hxp : u.1.1 ≠ p := fun h => u.2 (h.trans hu2.symm)
    have hyp : v.1.1 ≠ p := fun h => v.2 (h.trans hv2.symm)
    have hxpC : (u.1.1 : ℂ) ≠ (p : ℂ) := fun h => hxp (Subtype.ext h)
    have hypC : (v.1.1 : ℂ) ≠ (p : ℂ) := fun h => hyp (Subtype.ext h)
    have hneg1 : Cong2Pi (Complex.arg ((p : ℂ) - (u.1.1 : ℂ))) (Complex.arg ((u.1.1 : ℂ) - (p : ℂ)) + π) := by
      have e : (p : ℂ) - (u.1.1 : ℂ) = -((u.1.1 : ℂ) - (p : ℂ)) := by ring
      rw [e]; exact cong2Pi_arg_neg (sub_ne_zero.mpr hxpC)
    have hneg2 : Cong2Pi (Complex.arg ((p : ℂ) - (v.1.1 : ℂ))) (Complex.arg ((v.1.1 : ℂ) - (p : ℂ)) + π) := by
      have e : (p : ℂ) - (v.1.1 : ℂ) = -((v.1.1 : ℂ) - (p : ℂ)) := by ring
      rw [e]; exact cong2Pi_arg_neg (sub_ne_zero.mpr hypC)
    have harg : Cong2Pi (Complex.arg ((u.1.1 : ℂ) - (p : ℂ))) (Complex.arg ((v.1.1 : ℂ) - (p : ℂ))) := by
      unfold ang at hc
      rw [hu2, hv2] at hc
      obtain ⟨m1, hm1⟩ := hc
      obtain ⟨m2, hm2⟩ := hneg1
      obtain ⟨m3, hm3⟩ := hneg2
      refine ⟨m1 - m2 + m3, ?_⟩
      push_cast; linarith
    exact not_collinear_same_ray G hxp hyp hxy harg

lemma dphi_gt_theta_of_wt_one (G : NoBigAngle n S) {u v : V S} (he : Edge u v) (hw : wt u v = 1) :
    2 * π / (2 * (n : ℝ) - 1) < dphi u v := by
  obtain ⟨p, hp⟩ := he
  rw [wt_of_edgeOn hp] at hw
  have hsgn : sgn p u ≠ sgn p v := by
    intro heq; simp [heq] at hw
  have hd1 : 0 < dphi u v := hp.2.2.1
  have hd2 : dphi u v < π := hp.2.2.2
  have hcd := cong2Pi_dphi u v
  rcases hp.1 with hu1 | hu2 <;> rcases hp.2.1 with hv1 | hv2
  · exfalso; apply hsgn; unfold sgn
    have h1 : u.1.2 ≠ p := fun h => u.2 (hu1.trans h.symm)
    have h2 : v.1.2 ≠ p := fun h => v.2 (hv1.trans h.symm)
    simp [h1, h2]
  · have hxp : u.1.2 ≠ p := fun h => u.2 (hu1.trans h.symm)
    have hyp : v.1.1 ≠ p := fun h => v.2 (h.trans hv2.symm)
    have hxy : u.1.2 ≠ v.1.1 := by
      intro h
      have hvb : v = bar u := Subtype.ext (Prod.ext h.symm (hv2.trans hu1.symm))
      rw [hvb, dphi_to_bar] at hd2
      linarith
    have hxpC : (u.1.2 : ℂ) ≠ (p : ℂ) := fun h => hxp (Subtype.ext h)
    have hypC : (v.1.1 : ℂ) ≠ (p : ℂ) := fun h => hyp (Subtype.ext h)
    have hxyC : (u.1.2 : ℂ) ≠ (v.1.1 : ℂ) := fun h => hxy (Subtype.ext h)
    have hneg : Cong2Pi (Complex.arg ((p : ℂ) - (v.1.1 : ℂ))) (Complex.arg ((v.1.1 : ℂ) - (p : ℂ)) + π) := by
      have e : (p : ℂ) - (v.1.1 : ℂ) = -((v.1.1 : ℂ) - (p : ℂ)) := by ring
      rw [e]; exact cong2Pi_arg_neg (sub_ne_zero.mpr hypC)
    have harg : Cong2Pi (Complex.arg ((u.1.2 : ℂ) - (p : ℂ)) - Complex.arg ((v.1.1 : ℂ) - (p : ℂ)))
        (π - dphi u v) := by
      unfold ang at hcd
      rw [hu1, hv2] at hcd
      obtain ⟨m1, hm1⟩ := hcd
      obtain ⟨m2, hm2⟩ := hneg
      refine ⟨m1 + m2, ?_⟩
      push_cast; linarith
    have hang : EuclideanGeometry.angle (v.1.1 : ℂ) (p : ℂ) (u.1.2 : ℂ) = π - dphi u v :=
      angle_eq_of_cong2Pi hypC hxpC (by linarith) (by linarith) (Or.inl harg)
    have hlt := G.hangle v.1.1.1 v.1.1.2 p.1 p.2 u.1.2.1 u.1.2.2 hypC hxpC hxyC.symm
    rw [hang, target_eq_pi_sub] at hlt
    linarith
  · have hxp : u.1.1 ≠ p := fun h => u.2 (h.trans hu2.symm)
    have hyp : v.1.2 ≠ p := fun h => v.2 (hv1.trans h.symm)
    have hxy : u.1.1 ≠ v.1.2 := by
      intro h
      have hvb : v = bar u := Subtype.ext (Prod.ext (hv1.trans hu2.symm) h.symm)
      rw [hvb, dphi_to_bar] at hd2
      linarith
    have hxpC : (u.1.1 : ℂ) ≠ (p : ℂ) := fun h => hxp (Subtype.ext h)
    have hypC : (v.1.2 : ℂ) ≠ (p : ℂ) := fun h => hyp (Subtype.ext h)
    have hxyC : (u.1.1 : ℂ) ≠ (v.1.2 : ℂ) := fun h => hxy (Subtype.ext h)
    have hneg : Cong2Pi (Complex.arg ((p : ℂ) - (u.1.1 : ℂ))) (Complex.arg ((u.1.1 : ℂ) - (p : ℂ)) + π) := by
      have e : (p : ℂ) - (u.1.1 : ℂ) = -((u.1.1 : ℂ) - (p : ℂ)) := by ring
      rw [e]; exact cong2Pi_arg_neg (sub_ne_zero.mpr hxpC)
    have harg : Cong2Pi (Complex.arg ((u.1.1 : ℂ) - (p : ℂ)) - Complex.arg ((v.1.2 : ℂ) - (p : ℂ)))
        (π - dphi u v) := by
      unfold ang at hcd
      rw [hu2, hv1] at hcd
      obtain ⟨m1, hm1⟩ := hcd
      obtain ⟨m2, hm2⟩ := hneg
      refine ⟨m1 - m2 - 1, ?_⟩
      push_cast; linarith
    have hang : EuclideanGeometry.angle (v.1.2 : ℂ) (p : ℂ) (u.1.1 : ℂ) = π - dphi u v :=
      angle_eq_of_cong2Pi hypC hxpC (by linarith) (by linarith) (Or.inl harg)
    have hlt := G.hangle v.1.2.1 v.1.2.2 p.1 p.2 u.1.1.1 u.1.1.2 hypC hxpC hxyC.symm
    rw [hang, target_eq_pi_sub] at hlt
    linarith
  · exfalso; apply hsgn; unfold sgn; simp [hu2, hv2]

end CrossingGraph

section WalksAndUncrossing

variable {n : ℕ} {S : Finset ℂ}

inductive Walk (S : Finset ℂ) : V S → V S → Type
  | nil (v : V S) : Walk S v v
  | cons {u v w : V S} (h : Edge u v) (rest : Walk S v w) : Walk S u w

def Walk.len : {u w : V S} → Walk S u w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => 1 + rest.len

def Walk.append : {u v w : V S} → Walk S u v → Walk S v w → Walk S u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h rest, q => .cons h (rest.append q)

def Walk.single {u v : V S} (h : Edge u v) : Walk S u v :=
  .cons h (.nil v)

noncomputable def Walk.dphiSum : {u w : V S} → Walk S u w → ℝ
  | _, _, .nil _ => 0
  | u, _, .cons (v := v) _ rest => dphi u v + rest.dphiSum

noncomputable def Walk.wtSum : {u w : V S} → Walk S u w → ℤ
  | _, _, .nil _ => 0
  | u, _, .cons (v := v) _ rest => wt u v + rest.wtSum

lemma Walk.len_append {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).len = p.len + q.len := by
  induction p with
  | nil _ => simp [Walk.append, Walk.len]
  | cons h rest ih => simp [Walk.append, Walk.len, ih, Nat.add_assoc]

lemma Walk.dphiSum_append {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).dphiSum = p.dphiSum + q.dphiSum := by
  induction p with
  | nil _ => simp [Walk.append, Walk.dphiSum]
  | cons h rest ih => simp [Walk.append, Walk.dphiSum, ih, add_assoc]

lemma Walk.wtSum_append {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).wtSum = p.wtSum + q.wtSum := by
  induction p with
  | nil _ => simp [Walk.append, Walk.wtSum]
  | cons h rest ih => simp [Walk.append, Walk.wtSum, ih, add_assoc]

lemma Walk.dphiSum_nonneg {u w : V S} (p : Walk S u w) : 0 ≤ p.dphiSum := by
  induction p with
  | nil _ => simp [Walk.dphiSum]
  | cons h rest ih =>
    rename_i a b c
    simp only [Walk.dphiSum]
    linarith [dphi_nonneg a b, ih]

lemma Walk.dphiSum_pos_of_len_pos {u w : V S} (p : Walk S u w) (hl : 0 < p.len) :
    0 < p.dphiSum := by
  cases p with
  | nil _ => simp [Walk.len] at hl
  | cons h rest =>
    obtain ⟨_, hp⟩ := h
    simp only [Walk.dphiSum]
    linarith [hp.2.2.1, rest.dphiSum_nonneg]

lemma Walk.wtSum_nonneg {u w : V S} (p : Walk S u w) : 0 ≤ p.wtSum := by
  induction p with
  | nil _ => simp [Walk.wtSum]
  | cons h rest ih =>
    rename_i a b c
    simp only [Walk.wtSum]
    linarith [wt_nonneg a b, ih]

lemma Walk.cong2Pi_dphiSum {u w : V S} (p : Walk S u w) :
    Cong2Pi p.dphiSum (ang w - ang u) := by
  induction p with
  | nil v => simp [Walk.dphiSum, cong2Pi_refl]
  | cons h rest ih =>
    rename_i a b c
    simp only [Walk.dphiSum]
    have hc := cong2Pi_add (cong2Pi_dphi a b) ih
    have he : (ang b - ang a) + (ang c - ang b) = ang c - ang a := by ring
    rwa [he] at hc

lemma Walk.closed_dphiSum_eq_nat_mul_two_pi {v0 : V S} (p : Walk S v0 v0) (hl : 0 < p.len) :
    ∃ k : ℕ, 0 < k ∧ p.dphiSum = (k : ℝ) * (2 * π) := by
  have hc := p.cong2Pi_dphiSum
  rw [sub_self] at hc
  obtain ⟨m, hm⟩ := hc
  rw [sub_zero] at hm
  have hpos := p.dphiSum_pos_of_len_pos hl
  have hmpos : (0 : ℝ) < m := by nlinarith [Real.two_pi_pos]
  have hmposZ : (0 : ℤ) < m := by exact_mod_cast hmpos
  refine ⟨m.toNat, by omega, ?_⟩
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast, hm]

lemma Walk.dphiSum_ge_wtSum_mul_theta (G : NoBigAngle n S) {u w : V S} (p : Walk S u w) :
    (p.wtSum : ℝ) * (2 * π / (2 * (n : ℝ) - 1)) ≤ p.dphiSum ∧
    (0 < p.wtSum → (p.wtSum : ℝ) * (2 * π / (2 * (n : ℝ) - 1)) < p.dphiSum) := by
  set θ := 2 * π / (2 * (n : ℝ) - 1)
  induction p with
  | nil _ =>
    simp [Walk.wtSum, Walk.dphiSum]
  | cons h rest ih =>
    rename_i a b c
    simp only [Walk.wtSum, Walk.dphiSum]
    have hwt01 : wt a b = 0 ∨ wt a b = 1 := by
      unfold wt; split_ifs <;> simp
    have ⟨_, hp⟩ := h
    have hdpos : 0 < dphi a b := hp.2.2.1
    rcases hwt01 with hw0 | hw1
    · rw [hw0, zero_add]
      constructor
      · linarith [ih.1]
      · intro hpos
        linarith [ih.2 hpos]
    · have hdgt : θ < dphi a b := dphi_gt_theta_of_wt_one G h hw1
      rw [hw1]
      push_cast
      constructor
      · linarith [ih.1]
      · intro _
        linarith [ih.1]

lemma Walk.base_winding_one (G : NoBigAngle n S) {v0 : V S} (p : Walk S v0 v0)
    (hk : p.dphiSum = 2 * π) : p.wtSum ≤ 2 * (n : ℤ) - 2 := by
  by_cases h0 : p.wtSum = 0
  · have := G.hn; omega
  · have hpos : 0 < p.wtSum := lt_of_le_of_ne p.wtSum_nonneg (Ne.symm h0)
    have hlt := (p.dphiSum_ge_wtSum_mul_theta G).2 hpos
    rw [hk] at hlt
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast G.hn
    have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have h1 : (p.wtSum : ℝ) * (2 * π) < (2 * π) * (2 * (n : ℝ) - 1) := by
      have := mul_lt_mul_of_pos_right hlt hden
      have hsimp : (p.wtSum : ℝ) * (2 * π / (2 * (n : ℝ) - 1)) * (2 * (n : ℝ) - 1) =
          (p.wtSum : ℝ) * (2 * π) := by field_simp
      linarith
    have h2 : (p.wtSum : ℝ) < 2 * (n : ℝ) - 1 := by nlinarith [Real.two_pi_pos]
    have h3 : p.wtSum < 2 * (n : ℤ) - 1 := by exact_mod_cast h2
    omega

noncomputable def Walk.evalY : {u w : V S} → Walk S u w → ℝ → ℝ → ℝ
  | _, _, .nil v, _, t => sw (v.1.1 : ℂ) t
  | u, _, .cons (v := v) h rest, φ0, t =>
    if t ≤ φ0 + dphi u v then sw (edgePt h : ℂ) t
    else rest.evalY (φ0 + dphi u v) t

lemma Walk.evalY_start {u w : V S} (p : Walk S u w) (φ0 : ℝ)
    (hφ : Cong2Pi φ0 (ang u)) :
    p.evalY φ0 φ0 = sw (u.1.1 : ℂ) (ang u) := by
  cases p with
  | nil v =>
    simp only [Walk.evalY]
    exact sw_congr _ hφ
  | cons h rest =>
    rename_i v
    simp only [Walk.evalY]
    have hd := dphi_nonneg u v
    rw [if_pos (by linarith)]
    rw [sw_congr _ hφ]
    exact sw_eq_of_inc (edgePt_spec h).1 (Or.inl rfl)

lemma Walk.evalY_end {u w : V S} (p : Walk S u w) (φ0 : ℝ)
    (hφ : Cong2Pi φ0 (ang u)) :
    p.evalY φ0 (φ0 + p.dphiSum) = sw (w.1.1 : ℂ) (ang w) := by
  induction p generalizing φ0 with
  | nil v =>
    simp only [Walk.dphiSum, add_zero, Walk.evalY]
    exact sw_congr _ hφ
  | cons h rest ih =>
    rename_i u v w
    have hφ1 : Cong2Pi (φ0 + dphi u v) (ang v) := by
      have hc := cong2Pi_add hφ (cong2Pi_dphi u v)
      have he : ang u + (ang v - ang u) = ang v := by ring
      rwa [he] at hc
    by_cases hrest : rest.len = 0
    · cases rest with
      | nil _ =>
        simp only [Walk.dphiSum, add_zero, Walk.evalY]
        rw [if_pos (le_refl _)]
        rw [sw_congr _ hφ1]
        exact sw_eq_of_inc (edgePt_spec h).2.1 (Or.inl rfl)
      | cons _ _ => simp [Walk.len] at hrest
    · have hpos := rest.dphiSum_pos_of_len_pos (Nat.pos_of_ne_zero hrest)
      have hd_eq : (Walk.cons h rest).dphiSum = dphi u v + rest.dphiSum := rfl
      rw [hd_eq]
      unfold Walk.evalY
      rw [if_neg (by linarith)]
      have he : φ0 + (dphi u v + rest.dphiSum) = (φ0 + dphi u v) + rest.dphiSum := by ring
      rw [he]
      exact ih (φ0 + dphi u v) hφ1

lemma Walk.evalY_continuousOn {u w : V S} (p : Walk S u w) (φ0 : ℝ)
    (hφ : Cong2Pi φ0 (ang u)) :
    ContinuousOn (p.evalY φ0) (Set.Icc φ0 (φ0 + p.dphiSum)) := by
  induction p generalizing φ0 with
  | nil v =>
    simp only [Walk.dphiSum, add_zero, Walk.evalY]
    exact (sw_continuous _).continuousOn
  | cons h rest ih =>
    rename_i u v w
    set φ1 := φ0 + dphi u v
    have hφ1 : Cong2Pi φ1 (ang v) := by
      have hc := cong2Pi_add hφ (cong2Pi_dphi u v)
      have he : ang u + (ang v - ang u) = ang v := by ring
      rwa [he] at hc
    have hd : 0 ≤ dphi u v := dphi_nonneg u v
    have hrest_nn : 0 ≤ rest.dphiSum := rest.dphiSum_nonneg
    have h1 : ContinuousOn (fun t => (Walk.cons h rest).evalY φ0 t) (Set.Icc φ0 φ1) := by
      apply (sw_continuous (edgePt h : ℂ)).continuousOn.congr
      intro t ht
      simp only [Walk.evalY]
      rw [if_pos ht.2]
    have h2 : ContinuousOn (fun t => (Walk.cons h rest).evalY φ0 t) (Set.Icc φ1 (φ1 + rest.dphiSum)) := by
      apply (ih φ1 hφ1).congr
      intro t ht
      simp only [Walk.evalY]
      by_cases hle : t ≤ φ1
      · have hteq : t = φ1 := le_antisymm hle ht.1
        subst hteq
        rw [if_pos (le_refl _), rest.evalY_start φ1 hφ1, sw_congr _ hφ1]
        exact sw_eq_of_inc (edgePt_spec h).2.1 (Or.inl rfl)
      · rw [if_neg hle]
    have hcomb := continuousOn_Icc_union (a := φ0) (b := φ1) (c := φ1 + rest.dphiSum)
      (by linarith) (by linarith) h1 h2
    have he : φ1 + rest.dphiSum = φ0 + (Walk.cons h rest).dphiSum := by
      simp [φ1, Walk.dphiSum, add_assoc]
    rwa [he] at hcomb

lemma Walk.split_at {u w : V S} (p : Walk S u w) (φ0 t : ℝ)
    (hφ : Cong2Pi φ0 (ang u)) (ht1 : φ0 ≤ t) (ht2 : t < φ0 + p.dphiSum) :
    ∃ (a b : V S) (h : Edge a b) (p1 : Walk S u a) (p2 : Walk S b w),
      p1.dphiSum + dphi a b + p2.dphiSum = p.dphiSum ∧
      p1.wtSum + wt a b + p2.wtSum = p.wtSum ∧
      φ0 + p1.dphiSum ≤ t ∧ t < φ0 + p1.dphiSum + dphi a b ∧
      p.evalY φ0 t = sw (edgePt h : ℂ) t ∧
      (∀ t', φ0 + p1.dphiSum + dphi a b < t' →
        p.evalY φ0 t' = p2.evalY (φ0 + p1.dphiSum + dphi a b) t') := by
  induction p generalizing φ0 with
  | nil v =>
    simp [Walk.dphiSum] at ht2
    linarith
  | cons h rest ih =>
    rename_i u v w
    simp only [Walk.dphiSum] at ht2
    have hφ1 : Cong2Pi (φ0 + dphi u v) (ang v) := by
      have hc := cong2Pi_add hφ (cong2Pi_dphi u v)
      have he : ang u + (ang v - ang u) = ang v := by ring
      rwa [he] at hc
    by_cases hlt : t < φ0 + dphi u v
    · refine ⟨u, v, h, .nil u, rest, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Walk.dphiSum]
      · simp [Walk.wtSum]
      · simp [Walk.dphiSum, ht1]
      · simp [Walk.dphiSum, hlt]
      · simp only [Walk.evalY]
        rw [if_pos hlt.le]
      · intro t' ht'
        simp only [Walk.dphiSum, add_zero] at ht' ⊢
        simp only [Walk.evalY]
        rw [if_neg (not_le.mpr ht')]
    · rw [not_lt] at hlt
      obtain ⟨a, b, hab, p1, p2, hd, hw, ha1, ha2, hy, hy_gt⟩ :=
        ih (φ0 + dphi u v) hφ1 hlt (by linarith)
      refine ⟨a, b, hab, .cons h p1, p2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Walk.dphiSum]; linarith
      · simp [Walk.wtSum]; linarith
      · simp [Walk.dphiSum]; linarith
      · simp [Walk.dphiSum]; linarith
      · simp only [Walk.evalY]
        by_cases heq : t = φ0 + dphi u v
        · subst heq
          rw [if_pos (le_refl _), ← hy, rest.evalY_start _ hφ1, sw_congr _ hφ1]
          exact sw_eq_of_inc (edgePt_spec h).2.1 (Or.inl rfl)
        · rw [if_neg (by linarith [lt_of_le_of_ne hlt (Ne.symm heq)])]
          exact hy
      · intro t' ht'
        simp only [Walk.dphiSum] at ht' ⊢
        have he_t : φ0 + (dphi u v + p1.dphiSum) + dphi a b =
            (φ0 + dphi u v) + p1.dphiSum + dphi a b := by ring
        rw [he_t] at ht' ⊢
        have ht'_gt : φ0 + dphi u v < t' := by
          linarith [p1.dphiSum_nonneg, dphi_nonneg a b]
        simp only [Walk.evalY]
        rw [if_neg (not_le.mpr ht'_gt)]
        exact hy_gt t' ht'

lemma ivt_self_intersection {Y : ℝ → ℝ} {φ0 : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hcont : ContinuousOn Y (Set.Icc φ0 (φ0 + (k : ℝ) * (2 * π))))
    (hend : Y (φ0 + (k : ℝ) * (2 * π)) = Y φ0) :
    ∃ (t1 t2 : ℝ) (m : ℕ), 1 ≤ m ∧ m < k ∧
      φ0 ≤ t1 ∧ t1 < t2 ∧ t2 < φ0 + (k : ℝ) * (2 * π) ∧
      t2 - t1 = (m : ℝ) * (2 * π) ∧ Y t1 = Y t2 := by
  have h2pi := Real.two_pi_pos
  by_cases hinj : Function.Injective (fun j : Fin k => Y (φ0 + (j.val : ℝ) * (2 * π)))
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      have : 0 < k := by omega
      exact ⟨⟨0, this⟩, Finset.mem_univ _⟩
    obtain ⟨j0, -, hmin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin k))
        (fun j => Y (φ0 + (j.val : ℝ) * (2 * π))) hne
    have hlt_min : ∀ j : Fin k, j ≠ j0 →
        Y (φ0 + (j0.val : ℝ) * (2 * π)) < Y (φ0 + (j.val : ℝ) * (2 * π)) := by
      intro j hj
      exact lt_of_le_of_ne (hmin j (Finset.mem_univ j)) (fun h => hj (hinj h.symm))
    let i0 : Fin k := ⟨(j0.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let j1 : Fin k := ⟨(j0.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hi0_ne : i0 ≠ j0 := by
      intro h
      have hv : (j0.val + k - 1) % k = j0.val := congrArg Fin.val h
      by_cases hj0 : j0.val = 0
      · rw [hj0] at hv; simp at hv
        have : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : j0.val + k - 1 = k + (j0.val - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv
        omega
    have hj1_ne : j1 ≠ j0 := by
      intro h
      have hv : (j0.val + 1) % k = j0.val := congrArg Fin.val h
      by_cases hj0 : j0.val + 1 < k
      · rw [Nat.mod_eq_of_lt hj0] at hv; omega
      · have h1 : j0.val + 1 = k := by omega
        rw [h1, Nat.mod_self] at hv; omega
    have hi0_end : Y (φ0 + (i0.val : ℝ) * (2 * π) + 2 * π) = Y (φ0 + (j0.val : ℝ) * (2 * π)) := by
      by_cases hj0 : j0.val = 0
      · have hi : i0.val = k - 1 := by
          show (j0.val + k - 1) % k = k - 1
          rw [hj0]; simp
        rw [hi, hj0]
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
        rw [hcast]
        have he1 : φ0 + ((k : ℝ) - 1) * (2 * π) + 2 * π = φ0 + (k : ℝ) * (2 * π) := by ring
        rw [he1, hend]; simp
      · have hi : i0.val = j0.val - 1 := by
          show (j0.val + k - 1) % k = j0.val - 1
          have h1 : j0.val + k - 1 = k + (j0.val - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hi]
        have hcast : ((j0.val - 1 : ℕ) : ℝ) = (j0.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ j0.val)]; simp
        rw [hcast]
        congr 1; ring
    have hj0_end : Y (φ0 + (j0.val : ℝ) * (2 * π) + 2 * π) = Y (φ0 + (j1.val : ℝ) * (2 * π)) := by
      by_cases hj0 : j0.val + 1 < k
      · have hj : j1.val = j0.val + 1 := Nat.mod_eq_of_lt hj0
        rw [hj]; push_cast; congr 1; ring
      · have h1 : j0.val + 1 = k := by omega
        have hj : j1.val = 0 := by
          show (j0.val + 1) % k = 0; rw [h1, Nat.mod_self]
        rw [hj]
        have h2 : (j0.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast h1
        have he1 : φ0 + (j0.val : ℝ) * (2 * π) + 2 * π = φ0 + (k : ℝ) * (2 * π) := by nlinarith
        rw [he1, hend]; simp
    let g : ℝ → ℝ := fun x =>
      Y (φ0 + (i0.val : ℝ) * (2 * π) + x) - Y (φ0 + (j0.val : ℝ) * (2 * π) + x)
    have hg_cont : ContinuousOn g (Set.Icc 0 (2 * π)) := by
      have hshift : ∀ j : Fin k, ContinuousOn (fun x => Y (φ0 + (j.val : ℝ) * (2 * π) + x))
          (Set.Icc 0 (2 * π)) := by
        intro j
        apply hcont.comp (by fun_prop : Continuous (fun x => φ0 + (j.val : ℝ) * (2 * π) + x)).continuousOn
        intro x hx
        have hj1 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
        have hj2 : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
        exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      exact (hshift i0).sub (hshift j0)
    have hg0 : 0 < g 0 := by
      change 0 < Y (φ0 + (i0.val : ℝ) * (2 * π) + 0) - Y (φ0 + (j0.val : ℝ) * (2 * π) + 0)
      rw [add_zero, add_zero]
      linarith [hlt_min i0 hi0_ne]
    have hg2pi : g (2 * π) < 0 := by
      change Y (φ0 + (i0.val : ℝ) * (2 * π) + 2 * π) - Y (φ0 + (j0.val : ℝ) * (2 * π) + 2 * π) < 0
      rw [hi0_end, hj0_end]
      linarith [hlt_min j1 hj1_ne]
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (g (2 * π)) (g 0) := ⟨hg2pi.le, hg0.le⟩
    obtain ⟨x, hxmem, hgx⟩ := intermediate_value_Icc' h2pi.le hg_cont hzero_mem
    have hxpos : 0 < x := lt_of_le_of_ne hxmem.1 (by rintro rfl; linarith)
    have hxlt : x < 2 * π := lt_of_le_of_ne hxmem.2 (by rintro rfl; linarith)
    have hYeq : Y (φ0 + (i0.val : ℝ) * (2 * π) + x) = Y (φ0 + (j0.val : ℝ) * (2 * π) + x) := by
      change Y (φ0 + (i0.val : ℝ) * (2 * π) + x) - Y (φ0 + (j0.val : ℝ) * (2 * π) + x) = 0 at hgx
      linarith
    have hne_val : i0.val ≠ j0.val := fun h => hi0_ne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · refine ⟨φ0 + (i0.val : ℝ) * (2 * π) + x, φ0 + (j0.val : ℝ) * (2 * π) + x,
        j0.val - i0.val, by omega, by omega, ?_, ?_, ?_, ?_, hYeq⟩
      · have : (0 : ℝ) ≤ (i0.val : ℝ) := by positivity
        nlinarith
      · have : (i0.val : ℝ) < (j0.val : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have : (j0.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j0.isLt
        nlinarith
      · rw [Nat.cast_sub hlt.le]; ring
    · refine ⟨φ0 + (j0.val : ℝ) * (2 * π) + x, φ0 + (i0.val : ℝ) * (2 * π) + x,
        i0.val - j0.val, by omega, by omega, ?_, ?_, ?_, ?_, hYeq.symm⟩
      · have : (0 : ℝ) ≤ (j0.val : ℝ) := by positivity
        nlinarith
      · have : (j0.val : ℝ) < (i0.val : ℝ) := by exact_mod_cast hgt
        nlinarith
      · have : (i0.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i0.isLt
        nlinarith
      · rw [Nat.cast_sub hgt.le]; ring
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i, j, hYeq, hij⟩ := hinj
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨φ0 + (i.val : ℝ) * (2 * π), φ0 + (j.val : ℝ) * (2 * π),
        j.val - i.val, by omega, by omega, ?_, ?_, ?_, ?_, hYeq⟩
      · have : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
        nlinarith
      · have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have : (j.val : ℝ) < (k : ℝ) := by exact_mod_cast j.isLt
        nlinarith
      · rw [Nat.cast_sub hlt.le]; ring
    · refine ⟨φ0 + (j.val : ℝ) * (2 * π), φ0 + (i.val : ℝ) * (2 * π),
        i.val - j.val, by omega, by omega, ?_, ?_, ?_, ?_, hYeq.symm⟩
      · have : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
        nlinarith
      · have : (j.val : ℝ) < (i.val : ℝ) := by exact_mod_cast hgt
        nlinarith
      · have : (i.val : ℝ) < (k : ℝ) := by exact_mod_cast i.isLt
        nlinarith
      · rw [Nat.cast_sub hgt.le]; ring

lemma split_edge_at (G : NoBigAngle n S) {a b X : V S} {φ t : ℝ}
    (h : Edge a b) (hφ : Cong2Pi φ (ang a)) (ht1 : φ ≤ t) (ht2 : t < φ + dphi a b)
    (hX_inc : Inc (edgePt h) X) (hX_ang : Cong2Pi t (ang X)) :
    ∃ (q1 : Walk S a X) (q2 : Walk S X b),
      q1.dphiSum = t - φ ∧ q2.dphiSum = φ + dphi a b - t ∧
      wt a b ≤ q1.wtSum + q2.wtSum := by
  have hp := edgePt_spec h
  by_cases hteq : t = φ
  · subst hteq
    have hXa : X = a := inc_ang_unique G hX_inc hp.1 (cong2Pi_trans (cong2Pi_symm hX_ang) hφ)
    subst hXa
    refine ⟨.nil X, .single h, ?_, ?_, ?_⟩
    · simp [Walk.dphiSum]
    · simp [Walk.single, Walk.dphiSum]
    · simp [Walk.single, Walk.wtSum]
  · have hlt : φ < t := lt_of_le_of_ne ht1 (Ne.symm hteq)
    have hd1 : dphi a X = t - φ := by
      apply dphi_eq_of_cong2Pi (by linarith) (by linarith [hp.2.2.2, Real.pi_pos])
      exact cong2Pi_sub hX_ang hφ
    have hd2 : dphi X b = φ + dphi a b - t := by
      apply dphi_eq_of_cong2Pi (by linarith) (by linarith [hp.2.2.2, Real.pi_pos])
      have hφb : Cong2Pi (φ + dphi a b) (ang b) := by
        have hc := cong2Pi_add hφ (cong2Pi_dphi a b)
        have he : ang a + (ang b - ang a) = ang b := by ring
        rwa [he] at hc
      exact cong2Pi_sub hφb hX_ang
    have he1 : EdgeOn (edgePt h) a X :=
      ⟨hp.1, hX_inc, by linarith, by linarith [hp.2.2.2]⟩
    have he2 : EdgeOn (edgePt h) X b :=
      ⟨hX_inc, hp.2.1, by linarith, by linarith [hp.2.2.2]⟩
    refine ⟨.single ⟨_, he1⟩, .single ⟨_, he2⟩, ?_, ?_, ?_⟩
    · simp [Walk.single, Walk.dphiSum, hd1]
    · simp [Walk.single, Walk.dphiSum, hd2]
    · simp only [Walk.single, Walk.wtSum, add_zero]
      exact wt_tri he1 he2 hp

theorem Walk.uncross (G : NoBigAngle n S) :
    ∀ k : ℕ, 1 ≤ k → ∀ {v0 : V S} (p : Walk S v0 v0),
      p.dphiSum = (k : ℝ) * (2 * π) → p.wtSum ≤ (2 * (n : ℤ) - 2) * (k : ℤ) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk v0 p hp_dphi
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.cast_one, one_mul, mul_one] at hp_dphi ⊢
      exact p.base_winding_one G hp_dphi
    · have hk2 : 2 ≤ k := by omega
      have hcont := p.evalY_continuousOn (ang v0) (cong2Pi_refl _)
      rw [hp_dphi] at hcont
      have hend : p.evalY (ang v0) (ang v0 + (k : ℝ) * (2 * π)) = p.evalY (ang v0) (ang v0) := by
        rw [← hp_dphi, p.evalY_end (ang v0) (cong2Pi_refl _), p.evalY_start (ang v0) (cong2Pi_refl _)]
      obtain ⟨t1, t2, m, hm1, hmk, ht1_ge, ht1_lt, ht2_lt, ht_diff, hYeq⟩ :=
        ivt_self_intersection hk2 hcont hend
      obtain ⟨a1, b1, h1, p1, prest, hd_all1, hw_all1, ht1_lo, ht1_hi, hy1, hy1_gt⟩ :=
        p.split_at (ang v0) t1 (cong2Pi_refl _) ht1_ge (by linarith)
      set φ_r := ang v0 + p1.dphiSum
      have hφ_r : Cong2Pi φ_r (ang a1) := by
        have hc := cong2Pi_add (cong2Pi_refl (ang v0)) p1.cong2Pi_dphiSum
        have he : ang v0 + (ang a1 - ang v0) = ang a1 := by ring
        rwa [he] at hc
      have hφ_b1 : Cong2Pi (φ_r + dphi a1 b1) (ang b1) := by
        have hc := cong2Pi_add hφ_r (cong2Pi_dphi a1 b1)
        have he : ang a1 + (ang b1 - ang a1) = ang b1 := by ring
        rwa [he] at hc
      have hd1_lt_pi : dphi a1 b1 < π := (edgePt_spec h1).2.2.2
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have ht2_gt_b1 : φ_r + dphi a1 b1 < t2 := by nlinarith [Real.pi_pos]
      have ht2_lt_end : t2 < (φ_r + dphi a1 b1) + prest.dphiSum := by linarith
      obtain ⟨a2, b2, h2, p2, p3, hd_all2, hw_all2, ht2_lo, ht2_hi, hy2_rest, -⟩ :=
        prest.split_at (φ_r + dphi a1 b1) t2 hφ_b1 ht2_gt_b1.le ht2_lt_end
      have hy2 : p.evalY (ang v0) t2 = sw (edgePt h2 : ℂ) t2 := by
        rw [hy1_gt t2 ht2_gt_b1, hy2_rest]
      set φ_s := φ_r + dphi a1 b1 + p2.dphiSum
      have hφ_s : Cong2Pi φ_s (ang a2) := by
        have hc := cong2Pi_add hφ_b1 p2.cong2Pi_dphiSum
        have he : ang b1 + (ang a2 - ang b1) = ang a2 := by ring
        rwa [he] at hc
      have hct21 : Cong2Pi t2 t1 := ⟨(m : ℤ), by push_cast; exact ht_diff⟩
      have hsw_eq : sw (edgePt h1 : ℂ) t1 = sw (edgePt h2 : ℂ) t1 := by
        rw [← hy1, hYeq, hy2]
        exact sw_congr _ hct21
      set p_wrap : Walk S b2 a1 := p3.append p1
      have hd_wrap : p_wrap.dphiSum = p3.dphiSum + p1.dphiSum := p3.dphiSum_append p1
      have hw_wrap : p_wrap.wtSum = p3.wtSum + p1.wtSum := p3.wtSum_append p1
      have hm_lt_k : m < k := hmk
      have hkm_ge1 : 1 ≤ k - m := by omega
      have hkm_lt_k : k - m < k := by omega
      have hkm_cast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub (by omega : m ≤ k)]
      have hkm_castZ : ((k - m : ℕ) : ℤ) = (k : ℤ) - (m : ℤ) := by
        rw [Nat.cast_sub (by omega : m ≤ k)]
      by_cases hpq : edgePt h1 = edgePt h2
      · -- Case 1: same sine wave
        set a2_shift := φ_s - (m : ℝ) * (2 * π)
        have ha2_shift_ang : Cong2Pi a2_shift (ang a2) := by
          obtain ⟨z, hz⟩ := hφ_s
          refine ⟨z - (m : ℤ), ?_⟩
          push_cast; linarith
        have ha2_shift_le_t1 : a2_shift ≤ t1 := by linarith
        have ht1_lt_b2_shift : t1 < a2_shift + dphi a2 b2 := by linarith
        by_cases hcmp : φ_r ≤ a2_shift
        · -- Subcase 1a/1b: split h1 at a2_shift with vertex a2
          have ha2_inc1 : Inc (edgePt h1) a2 := by rw [hpq]; exact (edgePt_spec h2).1
          obtain ⟨q1a, q1b, hq1a_d, hq1b_d, hq1_w⟩ :=
            split_edge_at G h1 hφ_r hcmp (by linarith) ha2_inc1 ha2_shift_ang
          let C1 : Walk S a2 a2 := q1b.append p2
          let C2 : Walk S a2 a2 := (Walk.single h2).append (p_wrap.append q1a)
          have hC1_d : C1.dphiSum = (m : ℝ) * (2 * π) := by
            rw [Walk.dphiSum_append, hq1b_d]; linarith
          have hC2_d : C2.dphiSum = ((k - m : ℕ) : ℝ) * (2 * π) := by
            rw [Walk.dphiSum_append, Walk.dphiSum_append, hkm_cast]
            simp only [Walk.single, Walk.dphiSum, add_zero]
            linarith
          have hC1_w := ih m hm_lt_k hm1 C1 hC1_d
          have hC2_w := ih (k - m) hkm_lt_k hkm_ge1 C2 hC2_d
          have hsum_w : p.wtSum ≤ C1.wtSum + C2.wtSum := by
            have e1 : C1.wtSum = q1b.wtSum + p2.wtSum := Walk.wtSum_append _ _
            have e2 : C2.wtSum = wt a2 b2 + (p_wrap.wtSum + q1a.wtSum) := by
              rw [Walk.wtSum_append, Walk.wtSum_append]; simp [Walk.single, Walk.wtSum]
            linarith
          rw [hkm_castZ] at hC2_w
          linarith
        · -- Subcase 1c: a2_shift < φ_r, split h2 at φ_r + m * 2π with vertex a1
          rw [not_le] at hcmp
          have ha1_inc2 : Inc (edgePt h2) a1 := by rw [← hpq]; exact (edgePt_spec h1).1
          have hφ_r_shift_ang : Cong2Pi (φ_r + (m : ℝ) * (2 * π)) (ang a1) := by
            obtain ⟨z, hz⟩ := hφ_r
            refine ⟨z + (m : ℤ), ?_⟩
            push_cast; linarith
          obtain ⟨q2a, q2b, hq2a_d, hq2b_d, hq2_w⟩ :=
            split_edge_at G h2 hφ_s (by linarith) (by linarith) ha1_inc2 hφ_r_shift_ang
          let C1 : Walk S a1 a1 := ((Walk.single h1).append p2).append q2a
          let C2 : Walk S a1 a1 := q2b.append p_wrap
          have hC1_d : C1.dphiSum = (m : ℝ) * (2 * π) := by
            rw [Walk.dphiSum_append, Walk.dphiSum_append, hq2a_d]
            simp only [Walk.single, Walk.dphiSum, add_zero]
            linarith
          have hC2_d : C2.dphiSum = ((k - m : ℕ) : ℝ) * (2 * π) := by
            rw [Walk.dphiSum_append, hq2b_d, hkm_cast]
            linarith
          have hC1_w := ih m hm_lt_k hm1 C1 hC1_d
          have hC2_w := ih (k - m) hkm_lt_k hkm_ge1 C2 hC2_d
          have hsum_w : p.wtSum ≤ C1.wtSum + C2.wtSum := by
            have e1 : C1.wtSum = (wt a1 b1 + p2.wtSum) + q2a.wtSum := by
              rw [Walk.wtSum_append, Walk.wtSum_append]; simp [Walk.single, Walk.wtSum]
            have e2 : C2.wtSum = q2b.wtSum + p_wrap.wtSum := Walk.wtSum_append _ _
            linarith
          rw [hkm_castZ] at hC2_w
          linarith
      · -- Case 2: distinct sine waves, intersect at crossing X in {(p, q), (q, p)}
        have hX_exists : ∃ X : V S, Inc (edgePt h1) X ∧ Inc (edgePt h2) X ∧ Cong2Pi t1 (ang X) := by
          rcases (sw_eq_iff_ang hpq t1).mp hsw_eq with hc1 | hc2
          · exact ⟨⟨(edgePt h1, edgePt h2), hpq⟩, Or.inl rfl, Or.inr rfl, hc1⟩
          · exact ⟨⟨(edgePt h2, edgePt h1), Ne.symm hpq⟩, Or.inr rfl, Or.inl rfl, hc2⟩
        obtain ⟨X, hX1, hX2, hX_ang1⟩ := hX_exists
        have hX_ang2 : Cong2Pi t2 (ang X) := cong2Pi_trans hct21 hX_ang1
        obtain ⟨q1a, q1b, hq1a_d, hq1b_d, hq1_w⟩ :=
          split_edge_at G h1 hφ_r ht1_lo ht1_hi hX1 hX_ang1
        obtain ⟨q2a, q2b, hq2a_d, hq2b_d, hq2_w⟩ :=
          split_edge_at G h2 hφ_s ht2_lo ht2_hi hX2 hX_ang2
        let C1 : Walk S X X := (q1b.append p2).append q2a
        let C2 : Walk S X X := (q2b.append p_wrap).append q1a
        have hC1_d : C1.dphiSum = (m : ℝ) * (2 * π) := by
          rw [Walk.dphiSum_append, Walk.dphiSum_append, hq1b_d, hq2a_d]
          linarith
        have hC2_d : C2.dphiSum = ((k - m : ℕ) : ℝ) * (2 * π) := by
          rw [Walk.dphiSum_append, Walk.dphiSum_append, hq2b_d, hq1a_d, hkm_cast]
          linarith
        have hC1_w := ih m hm_lt_k hm1 C1 hC1_d
        have hC2_w := ih (k - m) hkm_lt_k hkm_ge1 C2 hC2_d
        have hsum_w : p.wtSum ≤ C1.wtSum + C2.wtSum := by
          have e1 : C1.wtSum = (q1b.wtSum + p2.wtSum) + q2a.wtSum := by
            rw [Walk.wtSum_append, Walk.wtSum_append]
          have e2 : C2.wtSum = (q2b.wtSum + p_wrap.wtSum) + q1a.wtSum := by
            rw [Walk.wtSum_append, Walk.wtSum_append]
          linarith
        rw [hkm_castZ] at hC2_w
        linarith

end WalksAndUncrossing

section PotentialAndInjection

variable {n : ℕ} {S : Finset ℂ}

lemma exists_generic_base (S : Finset ℂ) :
    ∃ φ0 : ℝ, 0 < φ0 ∧ φ0 < π ∧ ∀ v : V S, toIcoMod Real.pi_pos 0 (ang v) ≠ φ0 := by
  have hinf : (Set.Ioo (0 : ℝ) π).Infinite := Set.Ioo_infinite Real.pi_pos
  have hfin : (Set.range (fun v : V S => toIcoMod Real.pi_pos 0 (ang v))).Finite :=
    Set.finite_range _
  obtain ⟨φ0, hmem, hnot⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨φ0, hmem.1, hmem.2, ?_⟩
  intro v heq
  exact hnot ⟨v, heq⟩

noncomputable def phiTilde (φ0 : ℝ) (v : V S) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (ang v - φ0)

noncomputable def sBit (φ0 : ℝ) (v : V S) : ℤ :=
  if π < phiTilde φ0 v then 1 else 0

noncomputable def wrap (φ0 : ℝ) (u v : V S) : ℤ :=
  if phiTilde φ0 v < phiTilde φ0 u then 1 else 0

lemma phiTilde_bounds {φ0 : ℝ} (hφ1 : 0 < φ0) (hφ2 : φ0 < π)
    (hgen : ∀ v : V S, toIcoMod Real.pi_pos 0 (ang v) ≠ φ0) (v : V S) :
    0 < phiTilde φ0 v ∧ phiTilde φ0 v < 2 * π ∧ phiTilde φ0 v ≠ π := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (ang v - φ0)
  have hne_pi_mul : ∀ k : ℤ, phiTilde φ0 v ≠ (k : ℝ) * π := by
    intro k hk
    have hc := cong2Pi_toIcoMod 0 (ang v - φ0)
    obtain ⟨m, hm⟩ := hc
    change phiTilde φ0 v - (ang v - φ0) = (m : ℝ) * (2 * π) at hm
    have heq : ang v = φ0 + ((k - 2 * m : ℤ) : ℝ) * π := by
      push_cast; linarith
    have hmod : toIcoMod Real.pi_pos 0 (ang v) = φ0 := by
      have h1 : ang v = φ0 + (k - 2 * m) • π := by simpa [zsmul_eq_mul] using heq
      rw [h1, toIcoMod_add_zsmul]
      exact toIcoMod_eq_self Real.pi_pos |>.mpr ⟨hφ1.le, by linarith⟩
    exact hgen v hmod
  have hlt2 : phiTilde φ0 v < 2 * π := by
    have h2 := hmem.2
    change phiTilde φ0 v < 0 + 2 * π at h2
    linarith
  refine ⟨lt_of_le_of_ne hmem.1 (by intro h; exact hne_pi_mul 0 (by simpa using h.symm)),
    hlt2, ?_⟩
  simpa using hne_pi_mul 1

lemma dphi_eq_phiTilde_sub_add_wrap {φ0 : ℝ} {u v : V S} (h : Edge u v) :
    dphi u v = phiTilde φ0 v - phiTilde φ0 u + (wrap φ0 u v : ℝ) * (2 * π) := by
  obtain ⟨_, hp⟩ := h
  have hd1 : 0 < dphi u v := hp.2.2.1
  have hd2 : dphi u v < π := hp.2.2.2
  have hu := toIcoMod_mem_Ico Real.two_pi_pos 0 (ang u - φ0)
  have hv := toIcoMod_mem_Ico Real.two_pi_pos 0 (ang v - φ0)
  have hu1 : 0 ≤ phiTilde φ0 u := hu.1
  have hu2 : phiTilde φ0 u < 2 * π := by
    have h2 := hu.2; change phiTilde φ0 u < 0 + 2 * π at h2; linarith
  have hv1 : 0 ≤ phiTilde φ0 v := hv.1
  have hv2 : phiTilde φ0 v < 2 * π := by
    have h2 := hv.2; change phiTilde φ0 v < 0 + 2 * π at h2; linarith
  have hc1 := cong2Pi_dphi u v
  have hc2 := cong2Pi_sub (cong2Pi_toIcoMod 0 (ang v - φ0)) (cong2Pi_toIcoMod 0 (ang u - φ0))
  have hsub : (ang v - φ0) - (ang u - φ0) = ang v - ang u := by ring
  rw [hsub] at hc2
  have hc : Cong2Pi (dphi u v) (phiTilde φ0 v - phiTilde φ0 u + (wrap φ0 u v : ℝ) * (2 * π)) := by
    have hbase := cong2Pi_trans hc1 (cong2Pi_symm hc2)
    obtain ⟨m, hm⟩ := hbase
    change dphi u v - (phiTilde φ0 v - phiTilde φ0 u) = (m : ℝ) * (2 * π) at hm
    refine ⟨m - wrap φ0 u v, ?_⟩
    push_cast; linarith
  have hlt_abs : |dphi u v - (phiTilde φ0 v - phiTilde φ0 u + (wrap φ0 u v : ℝ) * (2 * π))| < 2 * π := by
    unfold wrap
    split_ifs with hlt
    · push_cast; rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
    · push_cast; rw [not_lt] at hlt; rw [abs_lt]
      constructor <;> linarith [Real.pi_pos]
  exact eq_of_cong2Pi_of_abs_lt hc hlt_abs

lemma phiTilde_bar {φ0 : ℝ} (hφ1 : 0 < φ0) (hφ2 : φ0 < π)
    (hgen : ∀ v : V S, toIcoMod Real.pi_pos 0 (ang v) ≠ φ0) (v : V S) :
    phiTilde φ0 (bar v) = phiTilde φ0 v + π - (sBit φ0 v : ℝ) * (2 * π) ∧
    sBit φ0 (bar v) = 1 - sBit φ0 v := by
  have hb := phiTilde_bounds hφ1 hφ2 hgen v
  have hc1 := cong2Pi_ang_bar v
  have hc2 := cong2Pi_toIcoMod 0 (ang v - φ0)
  have hc_bar : Cong2Pi (phiTilde φ0 v + π - (sBit φ0 v : ℝ) * (2 * π)) (ang (bar v) - φ0) := by
    obtain ⟨m1, hm1⟩ := hc1
    obtain ⟨m2, hm2⟩ := hc2
    change phiTilde φ0 v - (ang v - φ0) = (m2 : ℝ) * (2 * π) at hm2
    refine ⟨m2 - m1 - sBit φ0 v, ?_⟩
    push_cast; linarith
  by_cases hgt : π < phiTilde φ0 v
  · have hs : sBit φ0 v = 1 := if_pos hgt
    rw [hs] at hc_bar ⊢
    have hval : phiTilde φ0 (bar v) = phiTilde φ0 v + π - ((1 : ℤ) : ℝ) * (2 * π) := by
      apply toIcoMod_eq_of_cong2Pi hc_bar
      · push_cast; linarith [hb.1, hb.2.1]
      · push_cast; linarith [hb.1, hb.2.1, Real.pi_pos]
    refine ⟨hval, ?_⟩
    have hle : ¬ (π < phiTilde φ0 (bar v)) := by push_cast at hval; linarith [hb.2.1]
    unfold sBit; rw [if_neg hle]; ring
  · have hs : sBit φ0 v = 0 := if_neg hgt
    rw [hs] at hc_bar ⊢
    have hlt_pi : phiTilde φ0 v < π := lt_of_le_of_ne (not_lt.mp hgt) hb.2.2
    have hval : phiTilde φ0 (bar v) = phiTilde φ0 v + π - ((0 : ℤ) : ℝ) * (2 * π) := by
      apply toIcoMod_eq_of_cong2Pi hc_bar
      · push_cast; linarith [hb.1, Real.pi_pos]
      · push_cast; linarith [hb.1, hlt_pi]
    refine ⟨hval, ?_⟩
    have hgt' : π < phiTilde φ0 (bar v) := by push_cast at hval; linarith [hb.1]
    unfold sBit; rw [if_pos hgt']; ring

lemma wrap_bar {φ0 : ℝ} (hφ1 : 0 < φ0) (hφ2 : φ0 < π)
    (hgen : ∀ v : V S, toIcoMod Real.pi_pos 0 (ang v) ≠ φ0) {u v : V S} (h : Edge u v) :
    wrap φ0 (bar u) (bar v) = wrap φ0 u v + sBit φ0 v - sBit φ0 u := by
  have h1 := dphi_eq_phiTilde_sub_add_wrap (φ0 := φ0) h
  have h2 := dphi_eq_phiTilde_sub_add_wrap (φ0 := φ0) (edge_bar h)
  rw [dphi_bar] at h2
  have hbu := (phiTilde_bar hφ1 hφ2 hgen u).1
  have hbv := (phiTilde_bar hφ1 hφ2 hgen v).1
  rw [hbu, hbv] at h2
  have hreal : ((wrap φ0 (bar u) (bar v) : ℤ) : ℝ) * (2 * π) =
      ((wrap φ0 u v + sBit φ0 v - sBit φ0 u : ℤ) : ℝ) * (2 * π) := by
    push_cast; linarith
  have hreal' : (wrap φ0 (bar u) (bar v) : ℝ) = ((wrap φ0 u v + sBit φ0 v - sBit φ0 u : ℤ) : ℝ) :=
    mul_right_cancel₀ Real.two_pi_pos.ne' hreal
  exact_mod_cast hreal'

lemma wrap_add_bar {φ0 : ℝ} (hφ1 : 0 < φ0) (hφ2 : φ0 < π)
    (hgen : ∀ v : V S, toIcoMod Real.pi_pos 0 (ang v) ≠ φ0) {u v : V S}
    (h1 : Edge u v) (h2 : Edge v (bar u)) :
    wrap φ0 u v + wrap φ0 v (bar u) = sBit φ0 u := by
  have hd1 := dphi_eq_phiTilde_sub_add_wrap (φ0 := φ0) h1
  have hd2 := dphi_eq_phiTilde_sub_add_wrap (φ0 := φ0) h2
  have hsum : dphi u v + dphi v (bar u) = π := by
    obtain ⟨_, hp⟩ := h1
    rw [dphi_to_bar_of_lt_pi hp.2.2.1 hp.2.2.2]; ring
  have hbu := (phiTilde_bar hφ1 hφ2 hgen u).1
  have hreal : ((wrap φ0 u v + wrap φ0 v (bar u) : ℤ) : ℝ) * (2 * π) =
      ((sBit φ0 u : ℤ) : ℝ) * (2 * π) := by
    push_cast; linarith
  have hreal' : ((wrap φ0 u v + wrap φ0 v (bar u) : ℤ) : ℝ) = (sBit φ0 u : ℝ) :=
    mul_right_cancel₀ Real.two_pi_pos.ne' hreal
  exact_mod_cast hreal'

noncomputable def edgeCost (n : ℕ) (φ0 : ℝ) (u v : V S) : ℤ :=
  (2 * (n : ℤ) - 2) * wrap φ0 u v - wt u v

noncomputable def Walk.wrapSum (φ0 : ℝ) : {u w : V S} → Walk S u w → ℤ
  | _, _, .nil _ => 0
  | u, _, .cons (v := v) _ rest => wrap φ0 u v + rest.wrapSum φ0

noncomputable def Walk.costSum (n : ℕ) (φ0 : ℝ) : {u w : V S} → Walk S u w → ℤ
  | _, _, .nil _ => 0
  | u, _, .cons (v := v) _ rest => edgeCost n φ0 u v + rest.costSum n φ0

lemma Walk.costSum_append (n : ℕ) (φ0 : ℝ) {u v w : V S} (p : Walk S u v) (q : Walk S v w) :
    (p.append q).costSum n φ0 = p.costSum n φ0 + q.costSum n φ0 := by
  induction p with
  | nil _ => simp [Walk.append, Walk.costSum]
  | cons _ rest ih => simp [Walk.append, Walk.costSum, ih, add_assoc]

lemma Walk.costSum_eq (n : ℕ) (φ0 : ℝ) {u w : V S} (p : Walk S u w) :
    p.costSum n φ0 = (2 * (n : ℤ) - 2) * p.wrapSum φ0 - p.wtSum := by
  induction p with
  | nil _ => simp [Walk.costSum, Walk.wrapSum, Walk.wtSum]
  | cons _ rest ih =>
    simp only [Walk.costSum, Walk.wrapSum, Walk.wtSum, edgeCost, ih]
    ring

lemma Walk.dphiSum_eq_phiTilde_wrapSum (φ0 : ℝ) {u w : V S} (p : Walk S u w) :
    p.dphiSum = phiTilde φ0 w - phiTilde φ0 u + (p.wrapSum φ0 : ℝ) * (2 * π) := by
  induction p with
  | nil _ => simp [Walk.dphiSum, Walk.wrapSum]
  | cons h rest ih =>
    simp only [Walk.dphiSum, Walk.wrapSum]
    rw [dphi_eq_phiTilde_sub_add_wrap (φ0 := φ0) h, ih]
    push_cast; ring

lemma Walk.closed_costSum_nonneg (G : NoBigAngle n S) (φ0 : ℝ) {v0 : V S} (p : Walk S v0 v0) :
    0 ≤ p.costSum n φ0 := by
  by_cases hl : p.len = 0
  · cases p with
    | nil _ => simp [Walk.costSum]
    | cons _ _ => simp [Walk.len] at hl
  · obtain ⟨k, hkpos, hkd⟩ := p.closed_dphiSum_eq_nat_mul_two_pi (Nat.pos_of_ne_zero hl)
    have hdw := p.dphiSum_eq_phiTilde_wrapSum φ0
    rw [sub_self, zero_add] at hdw
    have hwkR : (p.wrapSum φ0 : ℝ) = (k : ℝ) :=
      mul_right_cancel₀ Real.two_pi_pos.ne' (hdw.symm.trans hkd)
    have hwk : p.wrapSum φ0 = (k : ℤ) := by exact_mod_cast hwkR
    have hunc := Walk.uncross G k hkpos p hkd
    rw [p.costSum_eq, hwk]
    linarith

def Walk.toList : {u w : V S} → Walk S u w → List (V S)
  | _, _, .nil v => [v]
  | u, _, .cons _ rest => u :: rest.toList

lemma Walk.toList_length {u w : V S} (p : Walk S u w) : p.toList.length = p.len + 1 := by
  induction p with
  | nil _ => simp [Walk.toList, Walk.len]
  | cons _ rest ih => simp [Walk.toList, Walk.len, ih]; omega

lemma Walk.split_at_idx (n : ℕ) (φ0 : ℝ) {u w : V S} (p : Walk S u w) :
    ∀ (i : ℕ) (hi : i ≤ p.len),
      ∃ (x : V S) (p1 : Walk S u x) (p2 : Walk S x w),
        x = p.toList[i]'(by rw [p.toList_length]; omega) ∧
        p1.len = i ∧ p2.len = p.len - i ∧
        p1.costSum n φ0 + p2.costSum n φ0 = p.costSum n φ0 ∧
        (∀ j (hj : j ≤ p2.len) (hij : i + j ≤ p.len),
          p2.toList[j]'(by rw [p2.toList_length]; omega) =
          p.toList[i + j]'(by rw [p.toList_length]; omega)) := by
  induction p with
  | nil v =>
    intro i hi
    simp only [Walk.len] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨v, .nil v, .nil v, rfl, rfl, rfl, by simp [Walk.costSum], ?_⟩
    intro j hj _
    simp only [Walk.len] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | cons h rest ih =>
    rename_i u v w
    intro i hi
    cases i with
    | zero =>
      refine ⟨u, .nil u, .cons h rest, rfl, rfl, by simp [Walk.len], by simp [Walk.costSum], ?_⟩
      intro j _ _
      simp
    | succ i' =>
      have hi' : i' ≤ rest.len := by simp [Walk.len] at hi; omega
      obtain ⟨x, p1, p2, hx, hl1, hl2, hc, hlist⟩ := ih i' hi'
      refine ⟨x, .cons h p1, p2, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [Walk.toList] using hx
      · simp [Walk.len, hl1]; omega
      · simp [Walk.len] at hl2 ⊢; omega
      · simp only [Walk.costSum]; linarith
      · intro j hj hij
        have hij' : i' + j ≤ rest.len := by simp [Walk.len] at hij; omega
        have hstep := hlist j hj hij'
        have hidx : i' + 1 + j = (i' + j) + 1 := by omega
        simpa [Walk.toList, hidx] using hstep

lemma Walk.shorten_to_card (G : NoBigAngle n S) (φ0 : ℝ) :
    ∀ L : ℕ, ∀ {u w : V S} (p : Walk S u w), p.len = L →
      ∃ q : Walk S u w, q.len ≤ Fintype.card (V S) ∧ q.costSum n φ0 ≤ p.costSum n φ0 := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro u w p hp_len
    by_cases hle : p.len ≤ Fintype.card (V S)
    · exact ⟨p, hle, le_refl _⟩
    · rw [not_le] at hle
      have hcard : Fintype.card (V S) < Fintype.card (Fin (p.len + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨i, j, hij_ne, hveq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt
          (fun idx : Fin (p.len + 1) => p.toList[idx.val]'(by rw [p.toList_length]; exact idx.isLt))
          hcard
      have hne_val : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
      have hpair : ∃ (a b : ℕ) (_ : a < b) (_ : b ≤ p.len),
          p.toList[a]'(by rw [p.toList_length]; omega) =
          p.toList[b]'(by rw [p.toList_length]; omega) := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact ⟨i.val, j.val, hlt, by omega, hveq⟩
        · exact ⟨j.val, i.val, hgt, by omega, hveq.symm⟩
      obtain ⟨a, b, hab, hblen, hveq'⟩ := hpair
      obtain ⟨x, p1, prest, hx, hl1, hlrest, hc1, hlist1⟩ :=
        p.split_at_idx n φ0 a (by omega)
      obtain ⟨y, c, p2, hy, hlc, hl2, hc2, -⟩ :=
        prest.split_at_idx n φ0 (b - a) (by omega)
      have hxy : y = x := by
        have hstep := hlist1 (b - a) (by omega) (by omega)
        have hba : a + (b - a) = b := by omega
        calc y = prest.toList[b - a]'(by rw [prest.toList_length]; omega) := hy
          _ = p.toList[a + (b - a)]'(by rw [p.toList_length]; omega) := hstep
          _ = p.toList[b]'(by rw [p.toList_length]; omega) := by congr 1
          _ = p.toList[a]'(by rw [p.toList_length]; omega) := hveq'.symm
          _ = x := hx.symm
      subst hxy
      have hc_nn : 0 ≤ c.costSum n φ0 := c.closed_costSum_nonneg G φ0
      let q0 : Walk S u w := p1.append p2
      have hq0_len : q0.len < L := by
        rw [Walk.len_append]; omega
      have hq0_cost : q0.costSum n φ0 ≤ p.costSum n φ0 := by
        rw [Walk.costSum_append]; linarith
      obtain ⟨q, hq_len, hq_cost⟩ := ih q0.len hq0_len q0 rfl
      exact ⟨q, hq_len, le_trans hq_cost hq0_cost⟩

open Classical in
noncomputable def bfDP (n : ℕ) (φ0 : ℝ) (hne : (Finset.univ : Finset (V S)).Nonempty) :
    ℕ → V S → ℤ
  | 0, _ => 0
  | k + 1, u =>
    min (bfDP n φ0 hne k u)
      (Finset.univ.inf' hne fun v =>
        if Edge u v then edgeCost n φ0 u v + bfDP n φ0 hne k v else bfDP n φ0 hne k u)

lemma bfDP_anti (n : ℕ) (φ0 : ℝ) (hne : (Finset.univ : Finset (V S)).Nonempty)
    (k : ℕ) (u : V S) : bfDP n φ0 hne (k + 1) u ≤ bfDP n φ0 hne k u :=
  min_le_left _ _

lemma bfDP_nonpos (n : ℕ) (φ0 : ℝ) (hne : (Finset.univ : Finset (V S)).Nonempty) :
    ∀ k : ℕ, ∀ u : V S, bfDP n φ0 hne k u ≤ 0
  | 0, _ => le_refl 0
  | k + 1, u => le_trans (bfDP_anti n φ0 hne k u) (bfDP_nonpos n φ0 hne k u)

open Classical in
lemma bfDP_step_le (n : ℕ) (φ0 : ℝ) (hne : (Finset.univ : Finset (V S)).Nonempty)
    (k : ℕ) {u v : V S} (h : Edge u v) :
    bfDP n φ0 hne (k + 1) u ≤ edgeCost n φ0 u v + bfDP n φ0 hne k v := by
  have h1 : bfDP n φ0 hne (k + 1) u ≤
      Finset.univ.inf' hne (fun v' =>
        if Edge u v' then edgeCost n φ0 u v' + bfDP n φ0 hne k v' else bfDP n φ0 hne k u) :=
    min_le_right _ _
  have h2 := Finset.inf'_le (f := fun v' =>
    if Edge u v' then edgeCost n φ0 u v' + bfDP n φ0 hne k v' else bfDP n φ0 hne k u)
    (Finset.mem_univ v)
  rw [if_pos h] at h2
  exact le_trans h1 h2

lemma bfDP_le_walk (n : ℕ) (φ0 : ℝ) (hne : (Finset.univ : Finset (V S)).Nonempty) :
    ∀ {u w : V S} (p : Walk S u w) (k : ℕ), p.len ≤ k → bfDP n φ0 hne k u ≤ p.costSum n φ0 := by
  intro u w p
  induction p with
  | nil v =>
    intro k _
    simp only [Walk.costSum]
    exact bfDP_nonpos n φ0 hne k v
  | cons h rest ih =>
    intro k hk
    cases k with
    | zero => simp [Walk.len] at hk
    | succ k' =>
      have hk' : rest.len ≤ k' := by simp [Walk.len] at hk; omega
      simp only [Walk.costSum]
      have h1 := bfDP_step_le n φ0 hne k' h
      have h2 := ih k' hk'
      linarith

open Classical in
lemma bfDP_exists_walk (n : ℕ) (φ0 : ℝ) (hne : (Finset.univ : Finset (V S)).Nonempty) :
    ∀ (k : ℕ) (u : V S), ∃ (w : V S) (p : Walk S u w), p.len ≤ k ∧ p.costSum n φ0 = bfDP n φ0 hne k u := by
  intro k
  induction k with
  | zero =>
    intro u
    exact ⟨u, .nil u, le_refl 0, rfl⟩
  | succ k ih =>
    intro u
    simp only [bfDP]
    rcases min_cases (bfDP n φ0 hne k u)
        (Finset.univ.inf' hne fun v =>
          if Edge u v then edgeCost n φ0 u v + bfDP n φ0 hne k v else bfDP n φ0 hne k u) with
      ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]
      obtain ⟨w, p, hlen, hcost⟩ := ih u
      exact ⟨w, p, by omega, hcost⟩
    · rw [heq]
      obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_inf' hne
        (fun v => if Edge u v then edgeCost n φ0 u v + bfDP n φ0 hne k v else bfDP n φ0 hne k u)
      rw [hv]
      by_cases hedge : Edge u v
      · rw [if_pos hedge]
        obtain ⟨w, p, hlen, hcost⟩ := ih v
        exact ⟨w, .cons hedge p, by simp [Walk.len]; omega, by simp [Walk.costSum, hcost]⟩
      · rw [if_neg hedge]
        obtain ⟨w, p, hlen, hcost⟩ := ih u
        exact ⟨w, p, by omega, hcost⟩

lemma bfDP_stable (G : NoBigAngle n S) (φ0 : ℝ)
    (hne : (Finset.univ : Finset (V S)).Nonempty) (u : V S) :
    bfDP n φ0 hne (Fintype.card (V S) + 1) u = bfDP n φ0 hne (Fintype.card (V S)) u := by
  apply le_antisymm (bfDP_anti n φ0 hne _ u)
  obtain ⟨w, p, -, hcost⟩ := bfDP_exists_walk n φ0 hne (Fintype.card (V S) + 1) u
  obtain ⟨q, hq_len, hq_cost⟩ := Walk.shorten_to_card G φ0 p.len p rfl
  have hle := bfDP_le_walk n φ0 hne q (Fintype.card (V S)) hq_len
  linarith

lemma main_card_bound (G : NoBigAngle n S) : S.card ≤ 2 ^ (n - 1) := by
  by_cases hsmall : S.card ≤ 1
  · have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  · have htwo : 2 ≤ S.card := by omega
    obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hVne : (Finset.univ : Finset (V S)).Nonempty :=
      ⟨⟨(⟨p0, hp0⟩, ⟨q0, hq0⟩), fun h => hpq0 (congrArg Subtype.val h)⟩, Finset.mem_univ _⟩
    obtain ⟨φ0, hφ1, hφ2, hgen⟩ := exists_generic_base S
    set N := Fintype.card (V S)
    let ψ : V S → ℤ := fun v => bfDP n φ0 hVne N v
    have hψ_edge : ∀ {u v : V S}, Edge u v →
        ψ v - ψ u + (2 * (n : ℤ) - 2) * wrap φ0 u v ≥ wt u v := by
      intro u v huv
      have h1 := bfDP_step_le n φ0 hVne N huv
      rw [bfDP_stable G φ0 hVne u] at h1
      change ψ u ≤ (2 * (n : ℤ) - 2) * wrap φ0 u v - wt u v + ψ v at h1
      linarith
    set M : ℤ := 2 * (n : ℤ) - 2
    have hM_pos : 0 < M := by have := G.hn; omega
    let hpot : V S → ℤ := fun v => ψ v + ψ (bar v) + M * sBit φ0 v
    have hh_bar : ∀ v : V S, hpot (bar v) - hpot v = M * (1 - 2 * sBit φ0 v) := by
      intro v
      have hs := (phiTilde_bar hφ1 hφ2 hgen v).2
      dsimp only [hpot]
      rw [bar_bar, hs]
      ring
    have hh_edge : ∀ {u v : V S}, Edge u v →
        hpot v - hpot u + 2 * M * wrap φ0 u v ≥ 2 * wt u v := by
      intro u v huv
      have h1 := hψ_edge huv
      have h2 := hψ_edge (edge_bar huv)
      rw [wt_bar huv, wrap_bar hφ1 hφ2 hgen huv] at h2
      dsimp only [hpot]
      linarith
    let eVal : V S → ℤ := fun v => hpot v % (2 * M)
    let rVal : V S → ℤ := fun v => eVal v / 2
    have he_bounds : ∀ v : V S, 0 ≤ eVal v ∧ eVal v < 2 * M := by
      intro v
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hr_bar : ∀ v : V S,
        (rVal v < (n : ℤ) - 1 ∧ rVal (bar v) = rVal v + ((n : ℤ) - 1)) ∨
        ((n : ℤ) - 1 ≤ rVal v ∧ rVal (bar v) = rVal v - ((n : ℤ) - 1)) := by
      intro v
      have hb := hh_bar v
      have hev := he_bounds v
      have hevb := he_bounds (bar v)
      have hmod_eq : eVal (bar v) = (eVal v + M) % (2 * M) := by
        dsimp only [eVal]
        have hdiff : hpot (bar v) = hpot v + M + (-sBit φ0 v) * (2 * M) := by linarith
        rw [hdiff, Int.add_mul_emod_self_right, Int.emod_add_emod]
      by_cases hlt : eVal v < M
      · left
        have heq : eVal (bar v) = eVal v + M := by
          rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
        dsimp only [rVal]
        rw [heq]
        have hM2 : M = 2 * ((n : ℤ) - 1) := by omega
        omega
      · right
        have heq : eVal (bar v) = eVal v - M := by
          rw [hmod_eq]
          have h1 : eVal v + M = (eVal v - M) + 1 * (2 * M) := by ring
          rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        dsimp only [rVal]
        rw [heq]
        have hM2 : M = 2 * ((n : ℤ) - 1) := by omega
        omega
    -- Core No-2-Path lemma in any bucket r
    have hno2path : ∀ (p : S) (c c' : V S),
        c.1.1 = p → c'.1.2 = p → rVal c = rVal c' → False := by
      intro p c c' hc1 hc2 hreq
      have hne_bar : c' ≠ bar c := by
        intro heq
        rw [heq] at hreq
        rcases hr_bar c with ⟨_, hrb⟩ | ⟨_, hrb⟩ <;> omega
      have hne : c' ≠ c := by
        intro heq
        rw [heq] at hc2
        exact c.2 (hc1.trans hc2.symm)
      have hd_ne0 : dphi c c' ≠ 0 := by
        intro h0
        have hca := cong2Pi_dphi c c'
        rw [h0] at hca
        have hcang : Cong2Pi (ang c) (ang c') := by
          obtain ⟨m, hm⟩ := hca
          refine ⟨m, ?_⟩; linarith
        exact hne (inc_ang_unique G (Or.inl hc1) (Or.inr hc2) hcang).symm
      have hd_ne_pi : dphi c c' ≠ π := by
        intro hpi
        have hca := cong2Pi_dphi c c'
        rw [hpi] at hca
        have hcb := cong2Pi_ang_bar c
        have hcang : Cong2Pi (ang (bar c)) (ang c') := by
          obtain ⟨m1, hm1⟩ := hca
          obtain ⟨m2, hm2⟩ := hcb
          refine ⟨m1 + m2, ?_⟩; push_cast; linarith
        exact hne_bar (inc_ang_unique G (inc_bar (Or.inl hc1)) (Or.inr hc2) hcang).symm
      have hcontra_pair : ∀ (u v : V S), Edge u v → wt u v = 1 → Edge v (bar u) →
          rVal u = rVal v → False := by
        intro u v huv hwt1 hvbu hruv
        set D1 : ℤ := hpot v - hpot u + 2 * M * wrap φ0 u v
        set D2 : ℤ := hpot (bar u) - hpot v + 2 * M * wrap φ0 v (bar u)
        have hD1_ge : 2 ≤ D1 := by
          have := hh_edge huv; rw [hwt1] at this; linarith
        have hD2_ge : 0 ≤ D2 := by
          have := hh_edge hvbu; have hw0 := wt_nonneg v (bar u); linarith
        have hwrap_sum := wrap_add_bar hφ1 hφ2 hgen huv hvbu
        have hD_sum : D1 + D2 = M := by
          have hbu := hh_bar u
          have : D1 + D2 = (hpot (bar u) - hpot u) + 2 * M * (wrap φ0 u v + wrap φ0 v (bar u)) := by
            dsimp only [D1, D2]; ring
          rw [this, hbu, hwrap_sum]; ring
        have hD1_le : D1 ≤ M := by linarith
        have hD1_mod : D1 % (2 * M) = (eVal v - eVal u) % (2 * M) := by
          dsimp only [D1, eVal]
          rw [Int.add_mul_emod_self_left, Int.sub_emod, Int.sub_emod (hpot v % (2 * M)),
            Int.emod_emod, Int.emod_emod]
        have hD1_eq_mod : D1 % (2 * M) = D1 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        have he_diff : -1 ≤ eVal v - eVal u ∧ eVal v - eVal u ≤ 1 := by
          have he1 := he_bounds u
          have he2 := he_bounds v
          dsimp only [rVal] at hruv
          omega
        have hM_ge2 : 2 ≤ M := by have := G.hn; omega
        by_cases hneg : eVal v - eVal u = -1
        · rw [hneg] at hD1_mod
          have hmod_neg : (-1 : ℤ) % (2 * M) = 2 * M - 1 := by
            have h1 : (-1 : ℤ) = (2 * M - 1) + (-1) * (2 * M) := by ring
            rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod_neg, hD1_eq_mod] at hD1_mod
          omega
        · have hmod_nn : (eVal v - eVal u) % (2 * M) = eVal v - eVal u :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod_nn, hD1_eq_mod] at hD1_mod
          omega
      have hd_nn := dphi_nonneg c c'
      have hd_lt := dphi_lt_two_pi c c'
      rcases lt_or_gt_of_ne hd_ne_pi with hlt_pi | hgt_pi
      · have hpos : 0 < dphi c c' := lt_of_le_of_ne hd_nn (Ne.symm hd_ne0)
        have he1 : EdgeOn p c c' := ⟨Or.inl hc1, Or.inr hc2, hpos, hlt_pi⟩
        have hwt1 : wt c c' = 1 := by
          rw [wt_of_edgeOn he1]
          have h1 : c.1.2 ≠ p := fun h => c.2 (hc1.trans h.symm)
          simp [sgn, h1, hc2]
        have hd_bar : dphi c' (bar c) = π - dphi c c' := dphi_to_bar_of_lt_pi hpos hlt_pi
        have he2 : EdgeOn p c' (bar c) :=
          ⟨Or.inr hc2, inc_bar (Or.inl hc1), by linarith, by linarith⟩
        exact hcontra_pair c c' ⟨p, he1⟩ hwt1 ⟨p, he2⟩ hreq
      · have hd_sw : dphi c' c = 2 * π - dphi c c' := dphi_swap_of_gt_pi hgt_pi
        have he1 : EdgeOn p c' c := ⟨Or.inr hc2, Or.inl hc1, by linarith, by linarith⟩
        have hwt1 : wt c' c = 1 := by
          rw [wt_of_edgeOn he1]
          have h1 : c.1.2 ≠ p := fun h => c.2 (hc1.trans h.symm)
          simp [sgn, h1, hc2]
        have hd_bar : dphi c (bar c') = π - dphi c' c :=
          dphi_to_bar_of_lt_pi (by linarith) (by linarith)
        have he2 : EdgeOn p c (bar c') :=
          ⟨Or.inl hc1, inc_bar (Or.inr hc2), by linarith, by linarith⟩
        exact hcontra_pair c' c ⟨p, he1⟩ hwt1 ⟨p, he2⟩ hreq.symm
    let b : S → (Fin (n - 1) → Bool) := fun p i =>
      decide (∃ x : S, ∃ hne : p ≠ x, rVal ⟨(p, x), hne⟩ = (i.val : ℤ))
    have hb_inj : Function.Injective b := by
      intro p q hpq
      by_contra hne
      let v : V S := ⟨(p, q), hne⟩
      have hrv_nn : 0 ≤ rVal v := by
        have := (he_bounds v).1; dsimp only [rVal]; omega
      have hrvb_nn : 0 ≤ rVal (bar v) := by
        have := (he_bounds (bar v)).1; dsimp only [rVal]; omega
      rcases hr_bar v with ⟨hlt, _⟩ | ⟨hge, hrb⟩
      · have hlt_nat : rVal v < ((n - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by have := G.hn; omega)]; simpa using hlt
        let idx : Fin (n - 1) := ⟨(rVal v).toNat, by omega⟩
        have hidx_eq : (idx.val : ℤ) = rVal v := Int.toNat_of_nonneg hrv_nn
        have hbp : b p idx = true := by
          dsimp only [b]
          rw [decide_eq_true_eq]
          exact ⟨q, hne, hidx_eq.symm⟩
        have hbq : b q idx = true := by rw [← hpq]; exact hbp
        dsimp only [b] at hbq
        rw [decide_eq_true_eq] at hbq
        obtain ⟨z, hqz, hz_eq⟩ := hbq
        exact hno2path q ⟨(q, z), hqz⟩ v rfl rfl (hz_eq.trans hidx_eq)
      · have hrv_lt : rVal v < M := by
          have := (he_bounds v).2; dsimp only [rVal]; omega
        have hlt_bar : rVal (bar v) < ((n - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by have := G.hn; omega)]; omega
        let idx : Fin (n - 1) := ⟨(rVal (bar v)).toNat, by omega⟩
        have hidx_eq : (idx.val : ℤ) = rVal (bar v) := Int.toNat_of_nonneg hrvb_nn
        have hbq : b q idx = true := by
          dsimp only [b]
          rw [decide_eq_true_eq]
          exact ⟨p, Ne.symm hne, hidx_eq.symm⟩
        have hbp : b p idx = true := by rw [hpq]; exact hbq
        dsimp only [b] at hbp
        rw [decide_eq_true_eq] at hbp
        obtain ⟨z, hpz, hz_eq⟩ := hbp
        exact hno2path p ⟨(p, z), hpz⟩ (bar v) rfl rfl (hz_eq.trans hidx_eq)
    have hcard := Fintype.card_le_of_injective b hb_inj
    simpa [Fintype.card_coe, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using hcard

end PotentialAndInjection

end OMA.SendovH2

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1.H2 := by
  intro n hn S hcard
  by_contra hcon
  push Not at hcon
  have hG : OMA.SendovH2.NoBigAngle n S := ⟨by omega, fun x hx z hz y hy hxz hyz hxy =>
    hcon x hx z hz y hy hxz hyz hxy⟩
  have hle := OMA.SendovH2.main_card_bound hG
  omega

