import OMAStatements.S_mo_377032

namespace OMA.S_mo_377032.Aux

open Complex Set Filter Topology intervalIntegral MeasureTheory Function
open scoped Interval

/-- Counterclockwise integral over the boundary of the rectangle `[a1,a2] × [c1,c2]`. -/
noncomputable def rectInt (f : ℂ → ℂ) (a1 a2 c1 c2 : ℝ) : ℂ :=
  (∫ t in a1..a2, f (t + c1 * I)) - (∫ t in a1..a2, f (t + c2 * I)) +
    I * (∫ y in c1..c2, f (a2 + y * I)) - I * (∫ y in c1..c2, f (a1 + y * I))

/-- `T` lies on the boundary of the rectangle. -/
def InB (a1 a2 c1 c2 : ℝ) (T : ℂ) : Prop :=
  (T.re ∈ uIcc a1 a2 ∧ (T.im = c1 ∨ T.im = c2)) ∨ (T.im ∈ uIcc c1 c2 ∧ (T.re = a1 ∨ T.re = a2))

lemma inB_h1 {a1 a2 c1 c2 t : ℝ} (ht : t ∈ uIcc a1 a2) : InB a1 a2 c1 c2 (t + c1 * I) :=
  Or.inl ⟨by simpa using ht, Or.inl (by simp)⟩

lemma inB_h2 {a1 a2 c1 c2 t : ℝ} (ht : t ∈ uIcc a1 a2) : InB a1 a2 c1 c2 (t + c2 * I) :=
  Or.inl ⟨by simpa using ht, Or.inr (by simp)⟩

lemma inB_v1 {a1 a2 c1 c2 y : ℝ} (hy : y ∈ uIcc c1 c2) : InB a1 a2 c1 c2 (a1 + y * I) :=
  Or.inr ⟨by simpa using hy, Or.inl (by simp)⟩

lemma inB_v2 {a1 a2 c1 c2 y : ℝ} (hy : y ∈ uIcc c1 c2) : InB a1 a2 c1 c2 (a2 + y * I) :=
  Or.inr ⟨by simpa using hy, Or.inr (by simp)⟩

lemma intInt_h {f : ℂ → ℂ} {a1 a2 c : ℝ} (hc : ∀ t ∈ uIcc a1 a2, ContinuousAt f (t + c * I)) :
    IntervalIntegrable (fun t : ℝ => f (t + c * I)) volume a1 a2 := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have h2 : ContinuousAt (fun t : ℝ => (t : ℂ) + c * I) t := by fun_prop
  exact (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + c * I) (hc t ht) h2).continuousWithinAt

lemma intInt_v {f : ℂ → ℂ} {a c1 c2 : ℝ} (hc : ∀ y ∈ uIcc c1 c2, ContinuousAt f (a + y * I)) :
    IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c1 c2 := by
  apply ContinuousOn.intervalIntegrable
  intro y hy
  have h2 : ContinuousAt (fun y : ℝ => (a : ℂ) + y * I) y := by fun_prop
  exact (ContinuousAt.comp (f := fun y : ℝ => (a : ℂ) + y * I) (hc y hy) h2).continuousWithinAt

lemma side_h (F f : ℂ → ℂ) (a1 a2 c : ℝ)
    (hF : ∀ t ∈ uIcc a1 a2, HasDerivAt F (f (t + c * I)) (t + c * I))
    (hc : ∀ t ∈ uIcc a1 a2, ContinuousAt f (t + c * I)) :
    ∫ t in a1..a2, f (t + c * I) = F (a2 + c * I) - F (a1 + c * I) := by
  refine integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => F (t + c * I))
    (f' := fun t : ℝ => f (t + c * I)) (fun t ht => ?_) (intInt_h hc)
  have h1 : HasDerivAt (fun u : ℂ => F (u + c * I)) (f (t + c * I)) (t : ℂ) :=
    HasDerivAt.comp_add_const (t : ℂ) _ (hF t ht)
  exact h1.comp_ofReal

lemma side_v (F f : ℂ → ℂ) (a c1 c2 : ℝ)
    (hF : ∀ y ∈ uIcc c1 c2, HasDerivAt F (f (a + y * I)) (a + y * I))
    (hc : ∀ y ∈ uIcc c1 c2, ContinuousAt f (a + y * I)) :
    I * ∫ y in c1..c2, f (a + y * I) = F (a + c2 * I) - F (a + c1 * I) := by
  rw [mul_comm, ← intervalIntegral.integral_mul_const]
  refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => F (a + y * I))
    (f' := fun y : ℝ => f (a + y * I) * I) (fun y hy => ?_) ((intInt_v hc).mul_const I)
  have h0 : HasDerivAt (fun u : ℂ => (a : ℂ) + u * I) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (a : ℂ)
  have h1 : HasDerivAt (fun u : ℂ => F (a + u * I)) (f (a + y * I) * I) (y : ℂ) :=
    (hF y hy).comp (y : ℂ) h0
  exact h1.comp_ofReal

lemma rectInt_eq_zero_of_hasDerivAt (F f : ℂ → ℂ) (a1 a2 c1 c2 : ℝ)
    (hF : ∀ T, InB a1 a2 c1 c2 T → HasDerivAt F (f T) T)
    (hc : ∀ T, InB a1 a2 c1 c2 T → ContinuousAt f T) : rectInt f a1 a2 c1 c2 = 0 := by
  unfold rectInt
  rw [side_h F f a1 a2 c1 (fun t ht => hF _ (inB_h1 ht)) (fun t ht => hc _ (inB_h1 ht)),
    side_h F f a1 a2 c2 (fun t ht => hF _ (inB_h2 ht)) (fun t ht => hc _ (inB_h2 ht)),
    side_v F f a2 c1 c2 (fun t ht => hF _ (inB_v2 ht)) (fun t ht => hc _ (inB_v2 ht)),
    side_v F f a1 c1 c2 (fun t ht => hF _ (inB_v1 ht)) (fun t ht => hc _ (inB_v1 ht))]
  ring

lemma rectInt_congr {f g : ℂ → ℂ} {a1 a2 c1 c2 : ℝ} (h : ∀ T, InB a1 a2 c1 c2 T → f T = g T) :
    rectInt f a1 a2 c1 c2 = rectInt g a1 a2 c1 c2 := by
  unfold rectInt
  rw [integral_congr (fun t ht => h _ (inB_h1 ht)), integral_congr (fun t ht => h _ (inB_h2 ht)),
    integral_congr (fun t ht => h _ (inB_v2 ht)), integral_congr (fun t ht => h _ (inB_v1 ht))]

lemma rectInt_add {f g : ℂ → ℂ} {a1 a2 c1 c2 : ℝ}
    (hf : ∀ T, InB a1 a2 c1 c2 T → ContinuousAt f T)
    (hg : ∀ T, InB a1 a2 c1 c2 T → ContinuousAt g T) :
    rectInt (fun T => f T + g T) a1 a2 c1 c2 = rectInt f a1 a2 c1 c2 + rectInt g a1 a2 c1 c2 := by
  simp only [rectInt]
  rw [integral_add (intInt_h fun t ht => hf _ (inB_h1 ht)) (intInt_h fun t ht => hg _ (inB_h1 ht)),
    integral_add (intInt_h fun t ht => hf _ (inB_h2 ht)) (intInt_h fun t ht => hg _ (inB_h2 ht)),
    integral_add (intInt_v fun t ht => hf _ (inB_v2 ht)) (intInt_v fun t ht => hg _ (inB_v2 ht)),
    integral_add (intInt_v fun t ht => hf _ (inB_v1 ht)) (intInt_v fun t ht => hg _ (inB_v1 ht))]
  ring

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (a1 a2 c1 c2 : ℝ) :
    rectInt (fun T => c * f T) a1 a2 c1 c2 = c * rectInt f a1 a2 c1 c2 := by
  simp only [rectInt, intervalIntegral.integral_const_mul]
  ring

lemma rectInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {a1 a2 c1 c2 : ℝ}
    (hf : ∀ i ∈ s, ∀ T, InB a1 a2 c1 c2 T → DifferentiableAt ℂ (f i) T) :
    rectInt (fun T => ∑ i ∈ s, f i T) a1 a2 c1 c2 = ∑ i ∈ s, rectInt (f i) a1 a2 c1 c2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectInt]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [rectInt_add (fun T hT => (hf i (Finset.mem_insert_self _ _) T hT).continuousAt)
      (fun T hT => (DifferentiableAt.fun_sum fun k hk =>
        hf k (Finset.mem_insert_of_mem hk) T hT).continuousAt),
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

lemma log_sub_log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log z - Complex.log (-z) = Real.pi * I := by
  apply Complex.ext <;>
    simp [Complex.log_re, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]

lemma log_sub_log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log z - Complex.log (-z) = -(Real.pi * I) := by
  apply Complex.ext <;>
    simp [Complex.log_re, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]

lemma rectInt_inv_sub (p : ℂ) {a1 a2 c1 c2 : ℝ} (h1 : a1 < p.re) (h2 : p.re < a2)
    (h3 : c1 < p.im) (h4 : p.im < c2) :
    rectInt (fun T => (T - p)⁻¹) a1 a2 c1 c2 = 2 * Real.pi * I := by
  have hc : ∀ T : ℂ, T ≠ p → ContinuousAt (fun T => (T - p)⁻¹) T := fun T hT =>
    (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hT)
  have hd1 : ∀ T : ℂ, T - p ∈ slitPlane →
      HasDerivAt (fun T => Complex.log (T - p)) (T - p)⁻¹ T := by
    intro T hT
    simpa using ((hasDerivAt_id T).sub_const p).clog hT
  have hd2 : ∀ T : ℂ, p - T ∈ slitPlane →
      HasDerivAt (fun T => Complex.log (p - T)) (T - p)⁻¹ T := by
    intro T hT
    have hne : p - T ≠ 0 := slitPlane_ne_zero hT
    have hne' : T - p ≠ 0 := fun h => hne (by rw [← neg_sub, h, neg_zero])
    have h := ((hasDerivAt_id T).const_sub p).clog hT
    simp only [id] at h
    convert h using 1
    rw [neg_div, ← div_neg, neg_sub, one_div]
  unfold rectInt
  rw [side_h (fun T => Complex.log (T - p)) _ a1 a2 c1
      (fun t _ => hd1 _ (mem_slitPlane_iff.2 (Or.inr (by simp; linarith))))
      (fun t _ => hc _ (fun h => by have := congrArg Complex.im h; simp at this; linarith)),
    side_h (fun T => Complex.log (T - p)) _ a1 a2 c2
      (fun t _ => hd1 _ (mem_slitPlane_iff.2 (Or.inr (by simp; linarith))))
      (fun t _ => hc _ (fun h => by have := congrArg Complex.im h; simp at this; linarith)),
    side_v (fun T => Complex.log (T - p)) _ a2 c1 c2
      (fun y _ => hd1 _ (mem_slitPlane_iff.2 (Or.inl (by simp; linarith))))
      (fun y _ => hc _ (fun h => by have := congrArg Complex.re h; simp at this; linarith)),
    side_v (fun T => Complex.log (p - T)) _ a1 c1 c2
      (fun y _ => hd2 _ (mem_slitPlane_iff.2 (Or.inl (by simp; linarith))))
      (fun y _ => hc _ (fun h => by have := congrArg Complex.re h; simp at this; linarith))]
  have e1 := log_sub_log_neg_of_im_pos (z := (a1 : ℂ) + c2 * I - p) (by simp; linarith)
  have e2 := log_sub_log_neg_of_im_neg (z := (a1 : ℂ) + c1 * I - p) (by simp; linarith)
  rw [neg_sub] at e1 e2
  linear_combination e1 - e2

lemma rectInt_zpow (k : ℤ) (hk : k ≠ -1) {a1 a2 c1 c2 : ℝ}
    (h0 : ∀ T, InB a1 a2 c1 c2 T → T ≠ 0) : rectInt (fun T => T ^ k) a1 a2 c1 c2 = 0 := by
  have hk' : ((k : ℂ) + 1) ≠ 0 := by
    have : k + 1 ≠ 0 := by omega
    exact_mod_cast this
  apply rectInt_eq_zero_of_hasDerivAt (fun T => T ^ (k + 1) / ((k : ℂ) + 1))
  · intro T hT
    have := (hasDerivAt_zpow (k + 1) T (Or.inl (h0 T hT))).div_const ((k : ℂ) + 1)
    refine this.congr_deriv ?_
    rw [show k + 1 - 1 = k by ring]
    push_cast
    field_simp
  · intro T hT
    exact (hasDerivAt_zpow k T (Or.inl (h0 T hT))).continuousAt

lemma rect_residue (f : ℂ → ℂ) (a1 a2 c1 c2 : ℝ) (P : Finset ℂ) (r : ℂ → ℂ)
    (hP : ∀ p ∈ P, a1 < p.re ∧ p.re < a2 ∧ c1 < p.im ∧ p.im < c2)
    (hd : ∀ T ∈ [[a1, a2]] ×ℂ [[c1, c2]], T ∉ P → DifferentiableAt ℂ f T)
    (hl : ∀ p ∈ P, ∃ L : ℂ → ℂ, ContinuousAt L p ∧
      ∀ᶠ T in 𝓝[≠] p, f T = L T + r p * (T - p)⁻¹) :
    rectInt f a1 a2 c1 c2 = 2 * Real.pi * I * ∑ p ∈ P, r p := by
  classical
  set g : ℂ → ℂ := fun T => f T - ∑ p ∈ P, r p * (T - p)⁻¹ with hg
  set g' : ℂ → ℂ := fun T => if T ∈ P then limUnder (𝓝[≠] T) g else g T with hg'
  have hB : ∀ T, InB a1 a2 c1 c2 T → T ∉ P := by
    intro T hT hTP
    obtain ⟨q1, q2, q3, q4⟩ := hP T hTP
    rcases hT with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> linarith
  have hBK : ∀ T, InB a1 a2 c1 c2 T → T ∈ [[a1, a2]] ×ℂ [[c1, c2]] := by
    intro T hT
    rw [mem_reProdIm]
    rcases hT with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2 ▸ left_mem_uIcc⟩
    · exact ⟨h1, h2 ▸ right_mem_uIcc⟩
    · exact ⟨h2 ▸ left_mem_uIcc, h1⟩
    · exact ⟨h2 ▸ right_mem_uIcc, h1⟩
  have hsumd : ∀ T, T ∉ P → DifferentiableAt ℂ (fun T => ∑ p ∈ P, r p * (T - p)⁻¹) T := by
    intro T hTP
    apply DifferentiableAt.fun_sum
    intro p hp
    have : T - p ≠ 0 := sub_ne_zero.2 (fun h => hTP (h ▸ hp))
    exact ((differentiableAt_id.sub_const p).inv this).const_mul _
  have hgd : ∀ T ∈ [[a1, a2]] ×ℂ [[c1, c2]], T ∉ P → DifferentiableAt ℂ g' T := by
    intro T hT hTP
    have hev : g' =ᶠ[𝓝 T] g := by
      have : ∀ᶠ z in 𝓝 T, z ∉ P :=
        (P.finite_toSet.isClosed.isOpen_compl).mem_nhds hTP
      filter_upwards [this] with z hz
      simp [hg', hz]
    exact ((hd T hT hTP).sub (hsumd T hTP)).congr_of_eventuallyEq hev
  have hgc : ∀ p ∈ P, ContinuousAt g' p := by
    intro p hp
    obtain ⟨L, hL, hfL⟩ := hl p hp
    set M : ℂ → ℂ := fun T => L T - ∑ q ∈ P.erase p, r q * (T - q)⁻¹ with hM
    have hMc : ContinuousAt M p := by
      refine hL.sub (DifferentiableAt.fun_sum (𝕜 := ℂ) fun q hq => ?_).continuousAt
      have : p - q ≠ 0 := sub_ne_zero.2 (fun h => (Finset.mem_erase.1 hq).1 h.symm)
      exact ((differentiableAt_id.sub_const q).inv this).const_mul _
    have hgM : ∀ᶠ T in 𝓝[≠] p, g T = M T := by
      filter_upwards [hfL] with T hT
      simp only [hg, hM]
      rw [hT, ← Finset.add_sum_erase P (fun q => r q * (T - q)⁻¹) hp]
      ring
    have hnot : ∀ᶠ T in 𝓝[≠] p, T ∉ P := by
      have hopen : ∀ᶠ T in 𝓝 p, T ∉ P.erase p :=
        ((P.erase p).finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with T hT hTp
      intro hTP
      exact hT (Finset.mem_erase.2 ⟨hTp, hTP⟩)
    have hlim : Tendsto g (𝓝[≠] p) (𝓝 (M p)) :=
      (hMc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hgM.mono fun T h => h.symm)
    have hval : g' p = M p := by
      simp only [hg', if_pos hp]
      exact hlim.limUnder_eq
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hval]
    refine hlim.congr' ?_
    filter_upwards [hnot] with T hT
    simp [hg', hT]
  have hcont : ContinuousOn g' ([[a1, a2]] ×ℂ [[c1, c2]]) := by
    intro T hT
    by_cases hTP : T ∈ P
    · exact (hgc T hTP).continuousWithinAt
    · exact (hgd T hT hTP).continuousAt.continuousWithinAt
  have hcauchy := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g'
    ⟨a1, c1⟩ ⟨a2, c2⟩ (P : Set ℂ) P.countable_toSet hcont (fun T hT => by
      refine hgd T ?_ hT.2
      have h1 := hT.1
      rw [mem_reProdIm] at h1 ⊢
      exact ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩)
  have h0 : rectInt g' a1 a2 c1 c2 = 0 := hcauchy
  have hfg : rectInt f a1 a2 c1 c2 =
      rectInt (fun T => g' T + ∑ p ∈ P, r p * (T - p)⁻¹) a1 a2 c1 c2 := by
    apply rectInt_congr
    intro T hT
    simp [hg', hB T hT, hg]
  rw [hfg, rectInt_add (fun T hT => (hgd T (hBK T hT) (hB T hT)).continuousAt)
      (fun T hT => (hsumd T (hB T hT)).continuousAt), h0, zero_add,
    rectInt_sum P (fun p T => r p * (T - p)⁻¹) (fun p hp T hT => ?_)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨q1, q2, q3, q4⟩ := hP p hp
    have e := rectInt_const_mul (r p) (fun T => (T - p)⁻¹) a1 a2 c1 c2
    rw [rectInt_inv_sub p q1 q2 q3 q4] at e
    exact e.trans (by ring)
  · have : T - p ≠ 0 := sub_ne_zero.2 (fun h => hB T hT (h ▸ hp))
    exact ((differentiableAt_id.sub_const p).inv this).const_mul _


noncomputable def Dfun (x : ℝ) (T : ℂ) : ℂ := x * Complex.exp (-T) - T
noncomputable def Gfun (x : ℝ) (T : ℂ) : ℂ := (1 + T) / Dfun x T
noncomputable def phiF (x : ℝ) (j : ℕ) (T : ℂ) : ℂ := Gfun x T / T ^ j
noncomputable def coef (x : ℝ) (n : ℕ) : ℂ := (swap dslope 0)^[n] (Gfun x) 0
noncomputable def PPhigh (x : ℝ) (j : ℕ) (T : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (j - 1), coef x n * T ^ ((n : ℤ) - j)
noncomputable def Kfun (x : ℝ) (j : ℕ) (w : ℂ) (T : ℂ) : ℂ :=
  (1 + T) / (T ^ j * dslope (Dfun x) w T)

lemma Dfun_eq_zero_iff (x : ℝ) (w : ℂ) : Dfun x w = 0 ↔ w * Complex.exp w = x := by
  unfold Dfun
  have he : Complex.exp (-w) * Complex.exp w = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  constructor
  · intro h
    have h1 : (x : ℂ) * Complex.exp (-w) = w := by linear_combination h
    calc w * Complex.exp w = x * Complex.exp (-w) * Complex.exp w := by rw [h1]
      _ = x := by rw [mul_assoc, he, mul_one]
  · intro h
    rw [← h]
    linear_combination w * he

lemma Dfun_hasDerivAt (x : ℝ) (T : ℂ) :
    HasDerivAt (Dfun x) (-(x * Complex.exp (-T)) - 1) T := by
  have h1 := (((hasDerivAt_id T).neg).cexp).const_mul (x : ℂ)
  have h2 := h1.sub (hasDerivAt_id T)
  have e : Dfun x = fun y => (x : ℂ) * Complex.exp (-id y) - id y := by
    funext y; simp [Dfun]
  rw [e]
  exact h2.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)

lemma Dfun_differentiable (x : ℝ) : Differentiable ℂ (Dfun x) := fun T =>
  (Dfun_hasDerivAt x T).differentiableAt

lemma Dfun_zero (x : ℝ) : Dfun x 0 = x := by simp [Dfun]

lemma one_add_ne_zero_of_root {x : ℝ} (hx1 : -Real.exp (-1) < x) {w : ℂ} (hw : Dfun x w = 0) :
    1 + w ≠ 0 := by
  intro h
  have hw' := (Dfun_eq_zero_iff x w).1 hw
  have h2 : w = -1 := by linear_combination h
  rw [h2] at hw'
  have h3 : (x : ℂ) = ((-Real.exp (-1) : ℝ) : ℂ) := by
    rw [← hw']; push_cast; ring
  have := Complex.ofReal_injective h3
  linarith

lemma ne_zero_of_root {x : ℝ} (hx2 : x < 0) {w : ℂ} (hw : Dfun x w = 0) : w ≠ 0 := by
  intro h
  rw [h, Dfun_zero] at hw
  have : x = 0 := by exact_mod_cast hw
  linarith

lemma zeros_finite (x : ℝ) (hx1 : -Real.exp (-1) < x) (B : ℝ) :
    {w : ℂ | Dfun x w = 0 ∧ |w.re| ≤ B ∧ |w.im| ≤ B}.Finite := by
  have hS : {w : ℂ | Dfun x w = 0 ∧ |w.re| ≤ B ∧ |w.im| ≤ B} =
      (Icc (-B) B ×ℂ Icc (-B) B) ∩ (Dfun x ⁻¹' {0}) := by
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_reProdIm, mem_Icc, mem_preimage,
      mem_singleton_iff, abs_le]
    tauto
  apply IsCompact.finite
  · rw [hS]
    exact (isCompact_Icc.reProdIm isCompact_Icc).inter_right
      (isClosed_singleton.preimage (Dfun_differentiable x).continuous)
  · rw [isDiscrete_iff_nhdsNE]
    intro z hz
    rw [Filter.inf_principal_eq_bot]
    have hd := Dfun_hasDerivAt x z
    have hne : (-((x : ℂ) * Complex.exp (-z)) - 1) ≠ 0 := by
      have h1 : (x : ℂ) * Complex.exp (-z) = z := by
        have := hz.1
        unfold Dfun at this
        linear_combination this
      rw [h1]
      intro h
      exact one_add_ne_zero_of_root hx1 hz.1 (by linear_combination -h)
    filter_upwards [hd.eventually_ne (c := 0) hne] with y hy hyS
    exact hy hyS.1

lemma expand (g : ℂ → ℂ) (j : ℕ) (T : ℂ) :
    g T = ∑ n ∈ Finset.range j, (swap dslope (0:ℂ))^[n] g 0 * T ^ n +
      T ^ j * (swap dslope (0:ℂ))^[j] g T := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : T * swap dslope (0:ℂ) ((swap dslope (0:ℂ))^[j] g) T =
        (swap dslope (0:ℂ))^[j] g T - (swap dslope (0:ℂ))^[j] g 0 := by
      have := sub_smul_dslope ((swap dslope (0:ℂ))^[j] g) 0 T
      rw [sub_zero, smul_eq_mul] at this
      exact this
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    linear_combination ih - T ^ j * h

lemma iteratedDeriv_eq (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    iteratedDeriv n g 0 = n.factorial * (swap dslope (0:ℂ))^[n] g 0 := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨r, hr⟩ := id hp
  have h1 := hr.factorial_smul 1 n
  have e1 : (swap dslope (0:ℂ))^[n] g 0 = p.coeff n := by
    rw [← (hp.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1]
    show (FormalMultilinearSeries.fslope^[n] p).coeff 0 = p.coeff n
    rw [FormalMultilinearSeries.coeff_iterate_fslope, zero_add]
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h1, nsmul_eq_mul, e1]
  rfl

lemma Gfun_differentiableAt (x : ℝ) {T : ℂ} (hT : Dfun x T ≠ 0) :
    DifferentiableAt ℂ (Gfun x) T := by
  have h1 : DifferentiableAt ℂ (fun T : ℂ => 1 + T) T := by fun_prop
  exact h1.div ((Dfun_differentiable x) T) hT

lemma Gfun_analyticAt (x : ℝ) (hx : x ≠ 0) : AnalyticAt ℂ (Gfun x) 0 := by
  have hU : {T : ℂ | Dfun x T ≠ 0} ∈ 𝓝 (0:ℂ) :=
    (isOpen_ne_fun (Dfun_differentiable x).continuous continuous_const).mem_nhds
      (by simp [Dfun_zero, hx])
  exact DifferentiableOn.analyticAt
    (fun T hT => (Gfun_differentiableAt x hT).differentiableWithinAt) hU

lemma phiF_differentiableAt (x : ℝ) (j : ℕ) {T : ℂ} (hD : Dfun x T ≠ 0) (hT : T ≠ 0) :
    DifferentiableAt ℂ (phiF x j) T :=
  (Gfun_differentiableAt x hD).div (differentiableAt_pow j) (pow_ne_zero j hT)

lemma PPhigh_differentiableAt (x : ℝ) (j : ℕ) {T : ℂ} (hT : T ≠ 0) :
    DifferentiableAt ℂ (PPhigh x j) T := by
  unfold PPhigh
  apply DifferentiableAt.fun_sum
  intro n _
  exact (differentiableAt_const _).mul ((hasDerivAt_zpow _ T (Or.inl hT)).differentiableAt)

lemma dslope_D_self (x : ℝ) {w : ℂ} (hw : Dfun x w = 0) : dslope (Dfun x) w w = -(1 + w) := by
  rw [dslope_same, (Dfun_hasDerivAt x w).deriv]
  have : (x : ℂ) * Complex.exp (-w) = w := by unfold Dfun at hw; linear_combination hw
  rw [this]; ring

lemma Kfun_self (x : ℝ) (j : ℕ) {w : ℂ} (hw : Dfun x w = 0) (hw1 : 1 + w ≠ 0) (hw0 : w ≠ 0) :
    Kfun x j w w = -(1 / w ^ j) := by
  unfold Kfun
  rw [dslope_D_self x hw]
  have : w ^ j ≠ 0 := pow_ne_zero _ hw0
  field_simp

lemma phi_eq_K (x : ℝ) (j : ℕ) {w : ℂ} (hw : Dfun x w = 0) {T : ℂ} (hT : T ≠ w) :
    phiF x j T = dslope (Kfun x j w) w T + Kfun x j w w * (T - w)⁻¹ := by
  have hD : Dfun x T = (T - w) * dslope (Dfun x) w T := by
    have := sub_smul_dslope (Dfun x) w T
    rw [hw, sub_zero, smul_eq_mul] at this
    exact this.symm
  rw [dslope_of_ne _ hT, slope_def_field]
  simp only [phiF, Gfun, Kfun, hD, div_eq_mul_inv, mul_inv]
  ring

lemma phi_eq_expand (x : ℝ) (j : ℕ) (hj : 1 ≤ j) {T : ℂ} (hT : T ≠ 0) :
    phiF x j T = PPhigh x j T + coef x (j - 1) * (T - 0)⁻¹ + (swap dslope (0:ℂ))^[j] (Gfun x) T := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [phiF, PPhigh, Nat.add_sub_cancel, coef]
  rw [expand (Gfun x) (k + 1) T, Finset.sum_range_succ]
  have hz : ∀ n : ℕ, T ^ ((n : ℤ) - ((k + 1 : ℕ) : ℤ)) = T ^ n / T ^ (k + 1) := by
    intro n
    rw [zpow_sub₀ hT, zpow_natCast, zpow_natCast]
  simp only [hz]
  have hs : ∑ n ∈ Finset.range k, (swap dslope (0:ℂ))^[n] (Gfun x) 0 * (T ^ n / T ^ (k + 1)) =
      (∑ n ∈ Finset.range k, (swap dslope (0:ℂ))^[n] (Gfun x) 0 * T ^ n) / T ^ (k + 1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hs]
  have : T ^ (k + 1) ≠ 0 := pow_ne_zero _ hT
  field_simp
  ring


lemma inB_sq {b : ℝ} (hb : 0 < b) {T : ℂ} (hT : InB (-b) b (-b) b T) :
    |T.re| ≤ b ∧ |T.im| ≤ b ∧ (|T.re| = b ∨ |T.im| = b) := by
  rw [InB, uIcc_of_le (by linarith : -b ≤ b)] at hT
  rcases hT with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
  · exact ⟨abs_le.2 ⟨h1, h2⟩, by rw [h3, abs_neg, abs_of_pos hb],
      Or.inr (by rw [h3, abs_neg, abs_of_pos hb])⟩
  · exact ⟨abs_le.2 ⟨h1, h2⟩, by rw [h3, abs_of_pos hb], Or.inr (by rw [h3, abs_of_pos hb])⟩
  · exact ⟨by rw [h3, abs_neg, abs_of_pos hb], abs_le.2 ⟨h1, h2⟩,
      Or.inl (by rw [h3, abs_neg, abs_of_pos hb])⟩
  · exact ⟨by rw [h3, abs_of_pos hb], abs_le.2 ⟨h1, h2⟩, Or.inl (by rw [h3, abs_of_pos hb])⟩

lemma residue_square (x : ℝ) (hx1 : -Real.exp (-1) < x) (hx2 : x < 0) (j : ℕ) (hj : 1 ≤ j)
    (b : ℝ) (hb : 0 < b)
    (hbd : ∀ T : ℂ, |T.re| ≤ b → |T.im| ≤ b → (|T.re| = b ∨ |T.im| = b) →
      Dfun x T ≠ 0 ∧ T ≠ 0)
    (F : Finset ℂ) (hF : ∀ w, w ∈ F ↔ (Dfun x w = 0 ∧ |w.re| < b ∧ |w.im| < b)) :
    rectInt (phiF x j) (-b) b (-b) b = 2 * Real.pi * I * (coef x (j - 1) - ∑ w ∈ F, 1 / w ^ j) := by
  classical
  have hx0 : x ≠ 0 := hx2.ne
  have hbd' : ∀ T, InB (-b) b (-b) b T → Dfun x T ≠ 0 ∧ T ≠ 0 := fun T hT => by
    obtain ⟨h1, h2, h3⟩ := inB_sq hb hT
    exact hbd T h1 h2 h3
  have hF0 : ∀ w ∈ F, w ≠ 0 := fun w hw => ne_zero_of_root hx2 ((hF w).1 hw).1
  have h0F : (0:ℂ) ∉ F := fun h => hF0 0 h rfl
  set psi : ℂ → ℂ := fun T => phiF x j T - PPhigh x j T with hpsi
  have hsplit : rectInt (phiF x j) (-b) b (-b) b =
      rectInt psi (-b) b (-b) b + rectInt (PPhigh x j) (-b) b (-b) b := by
    rw [← rectInt_add (f := psi) (g := PPhigh x j)
      (fun T hT => ((phiF_differentiableAt x j (hbd' T hT).1 (hbd' T hT).2).sub
        (PPhigh_differentiableAt x j (hbd' T hT).2)).continuousAt)
      (fun T hT => (PPhigh_differentiableAt x j (hbd' T hT).2).continuousAt)]
    congr 1
    funext T
    simp [hpsi]
  have hPP : rectInt (PPhigh x j) (-b) b (-b) b = 0 := by
    have e0 : PPhigh x j = fun T => ∑ n ∈ Finset.range (j - 1), coef x n * T ^ ((n:ℤ) - j) := rfl
    rw [e0, rectInt_sum _ (fun n T => coef x n * T ^ ((n:ℤ) - j))]
    · apply Finset.sum_eq_zero
      intro n hn
      have hn' : n < j - 1 := Finset.mem_range.1 hn
      have e := rectInt_const_mul (coef x n) (fun T => T ^ ((n:ℤ) - j)) (-b) b (-b) b
      rw [rectInt_zpow _ (by omega) (fun T hT => (hbd' T hT).2), mul_zero] at e
      exact e
    · intro n _ T hT
      exact (differentiableAt_const _).mul
        ((hasDerivAt_zpow _ T (Or.inl (hbd' T hT).2)).differentiableAt)
  have hres := rect_residue psi (-b) b (-b) b (insert 0 F)
    (fun p => if p = 0 then coef x (j - 1) else -(1 / p ^ j)) ?hP ?hd ?hl
  · have hsum : ∑ p ∈ insert 0 F, (if p = 0 then coef x (j - 1) else -(1 / p ^ j)) =
        coef x (j - 1) - ∑ w ∈ F, 1 / w ^ j := by
      rw [Finset.sum_insert h0F, if_pos rfl, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun w hw => if_neg (hF0 w hw)
    rw [hsplit, hPP, add_zero, hres, hsum]
  case hP =>
    intro p hp
    rcases Finset.mem_insert.1 hp with h | h
    · subst h; simp [hb]
    · obtain ⟨_, h1, h2⟩ := (hF p).1 h
      obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
      obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
      exact ⟨h1a, h1b, h2a, h2b⟩
  case hd =>
    intro T hT hTP
    have hT0 : T ≠ 0 := fun h => hTP (h ▸ Finset.mem_insert_self _ _)
    rw [mem_reProdIm, uIcc_of_le (by linarith : -b ≤ b)] at hT
    have hre : |T.re| ≤ b := abs_le.2 hT.1
    have him : |T.im| ≤ b := abs_le.2 hT.2
    have hDT : Dfun x T ≠ 0 := by
      intro hD
      by_cases hlt : |T.re| < b ∧ |T.im| < b
      · exact hTP (Finset.mem_insert_of_mem ((hF T).2 ⟨hD, hlt⟩))
      · have h3 : |T.re| = b ∨ |T.im| = b := by
          by_contra hc
          push_neg at hc
          exact hlt ⟨lt_of_le_of_ne hre hc.1, lt_of_le_of_ne him hc.2⟩
        exact (hbd T hre him h3).1 hD
    exact (phiF_differentiableAt x j hDT hT0).sub (PPhigh_differentiableAt x j hT0)
  case hl =>
    intro p hp
    rcases Finset.mem_insert.1 hp with h | h
    · subst h
      obtain ⟨q, hq⟩ := Gfun_analyticAt x hx0
      refine ⟨(swap dslope (0:ℂ))^[j] (Gfun x),
        (hq.has_fpower_series_iterate_dslope_fslope j).continuousAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with T hT
      have hT0 : T ≠ 0 := hT
      simp only [hpsi]
      rw [phi_eq_expand x j hj hT0]
      show _ = _ + coef x (j - 1) * (T - 0)⁻¹
      ring
    · have hw := ((hF p).1 h).1
      have hw0 := hF0 p h
      have hw1 := one_add_ne_zero_of_root hx1 hw
      have hE : DifferentiableAt ℂ (dslope (Dfun x) p) p :=
        ((Complex.differentiableOn_dslope Filter.univ_mem).2
          (Dfun_differentiable x).differentiableOn).differentiableAt Filter.univ_mem
      have hK : DifferentiableAt ℂ (Kfun x j p) p := by
        have h1 : DifferentiableAt ℂ (fun T : ℂ => 1 + T) p := by fun_prop
        refine h1.div ((differentiableAt_pow j).mul hE) ?_
        rw [dslope_D_self x hw]
        exact mul_ne_zero (pow_ne_zero _ hw0) (neg_ne_zero.2 hw1)
      refine ⟨fun T => dslope (Kfun x j p) p T - PPhigh x j T,
        (continuousAt_dslope_same.2 hK).sub (PPhigh_differentiableAt x j hw0).continuousAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with T hT
      have hTp : T ≠ p := hT
      simp only [hpsi, if_neg hw0]
      rw [phi_eq_K x j hw hTp, Kfun_self x j hw hw1 hw0]
      ring


lemma norm_h_ge (t c : ℝ) : |c| ≤ ‖(t : ℂ) + c * I‖ := by
  have h : ((t : ℂ) + c * I).im = c := by simp
  calc |c| = |((t : ℂ) + c * I).im| := by rw [h]
    _ ≤ _ := Complex.abs_im_le_norm _

lemma norm_v_ge (a y : ℝ) : |a| ≤ ‖(a : ℂ) + y * I‖ := by
  have h : ((a : ℂ) + y * I).re = a := by simp
  calc |a| = |((a : ℂ) + y * I).re| := by rw [h]
    _ ≤ _ := Complex.abs_re_le_norm _

lemma norm_v_le (a y : ℝ) : ‖(a : ℂ) + y * I‖ ≤ |a| + |y| := by
  have h := Complex.norm_le_abs_re_add_abs_im ((a : ℂ) + y * I)
  have h1 : ((a : ℂ) + y * I).re = a := by simp
  have h2 : ((a : ℂ) + y * I).im = y := by simp
  rwa [h1, h2] at h

lemma norm_xexp (x : ℝ) (hx2 : x < 0) (T : ℂ) :
    ‖(x : ℂ) * Complex.exp (-T)‖ = -x * Real.exp (-T.re) := by
  rw [norm_mul, Complex.norm_real, Complex.norm_exp, Complex.neg_re, Real.norm_eq_abs,
    abs_of_neg hx2]

lemma norm_xexp_le_one (x : ℝ) (hx1 : -Real.exp (-1) < x) (hx2 : x < 0) (T : ℂ)
    (hT : 0 ≤ T.re) : ‖(x : ℂ) * Complex.exp (-T)‖ ≤ 1 := by
  rw [norm_xexp x hx2]
  have h1 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  have h2 : Real.exp (-T.re) ≤ 1 := by
    have := Real.exp_le_exp.2 (show -T.re ≤ 0 by linarith)
    rwa [Real.exp_zero] at this
  have h3 : 0 < Real.exp (-T.re) := Real.exp_pos _
  nlinarith

lemma normD_top (x : ℝ) (b : ℝ) (hI : Complex.exp (-(b * I)) = I) (t : ℝ) :
    b - x * Real.exp (-t) ≤ ‖Dfun x (t + b * I)‖ := by
  have hE : Complex.exp (-((t : ℂ) + b * I)) = Real.exp (-t) * I := by
    rw [neg_add, Complex.exp_add, hI, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have hD : Dfun x (t + b * I) = ((x * Real.exp (-t) : ℝ) : ℂ) * I - t - b * I := by
    simp only [Dfun, hE]; push_cast; ring
  rw [hD]
  have him : (((x * Real.exp (-t) : ℝ) : ℂ) * I - t - b * I).im = x * Real.exp (-t) - b := by
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  calc b - x * Real.exp (-t) = -((((x * Real.exp (-t) : ℝ) : ℂ) * I - t - b * I).im) := by
        rw [him]; ring
    _ ≤ |(((x * Real.exp (-t) : ℝ) : ℂ) * I - t - b * I).im| := neg_le_abs _
    _ ≤ _ := Complex.abs_im_le_norm _

lemma normD_bot (x : ℝ) (b : ℝ) (hI : Complex.exp (-(b * I)) = I) (t : ℝ) :
    b - x * Real.exp (-t) ≤ ‖Dfun x (t + ((-b : ℝ) : ℂ) * I)‖ := by
  have hI' : Complex.exp (b * I) = -I := by
    have h := Complex.exp_neg (-((b : ℂ) * I))
    rw [neg_neg, hI, Complex.inv_I] at h
    exact h
  have hE : Complex.exp (-((t : ℂ) + ((-b : ℝ) : ℂ) * I)) = -(Real.exp (-t) * I) := by
    rw [show -((t : ℂ) + ((-b : ℝ) : ℂ) * I) = ((-t : ℝ) : ℂ) + b * I by push_cast; ring,
      Complex.exp_add, hI', ← Complex.ofReal_exp]
    ring
  have hD : Dfun x (t + ((-b : ℝ) : ℂ) * I) =
      -(((x * Real.exp (-t) : ℝ) : ℂ) * I) - t + b * I := by
    simp only [Dfun, hE]; push_cast; ring
  rw [hD]
  have him : (-(((x * Real.exp (-t) : ℝ) : ℂ) * I) - t + b * I).im = -(x * Real.exp (-t)) + b := by
    simp only [sub_im, add_im, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  calc b - x * Real.exp (-t) = (-(((x * Real.exp (-t) : ℝ) : ℂ) * I) - t + b * I).im := by
        rw [him]; ring
    _ ≤ |(-(((x * Real.exp (-t) : ℝ) : ℂ) * I) - t + b * I).im| := le_abs_self _
    _ ≤ _ := Complex.abs_im_le_norm _

lemma normD_re_nonneg (x : ℝ) (hx1 : -Real.exp (-1) < x) (hx2 : x < 0) (T : ℂ) (hT : 0 ≤ T.re) :
    ‖T‖ - 1 ≤ ‖Dfun x T‖ := by
  have h2 := norm_xexp_le_one x hx1 hx2 T hT
  have h3 := norm_sub_norm_le T ((x : ℂ) * Complex.exp (-T))
  rw [norm_sub_rev] at h3
  show ‖T‖ - 1 ≤ ‖(x : ℂ) * Complex.exp (-T) - T‖
  linarith

lemma normD_left (x : ℝ) (hx2 : x < 0) (b y : ℝ) :
    -x * Real.exp b - ‖((-b : ℝ) : ℂ) + y * I‖ ≤ ‖Dfun x (((-b : ℝ) : ℂ) + y * I)‖ := by
  have h := norm_sub_norm_le ((x : ℂ) * Complex.exp (-(((-b : ℝ) : ℂ) + y * I)))
    (((-b : ℝ) : ℂ) + y * I)
  rw [norm_xexp x hx2] at h
  have hre : ((((-b : ℝ) : ℂ) + y * I)).re = -b := by simp
  rw [hre, neg_neg] at h
  exact h

lemma norm_phi_le (x : ℝ) (j : ℕ) (hj : 1 ≤ j) {T : ℂ} (hT : 1 ≤ ‖T‖)
    (hD : 0 < ‖Dfun x T‖) : ‖phiF x j T‖ ≤ 2 / ‖Dfun x T‖ := by
  have hTj : ‖T‖ ≤ ‖T‖ ^ j := le_self_pow₀ hT (by omega)
  have h1 : ‖1 + T‖ ≤ 2 * ‖T‖ := by
    have := norm_add_le (1 : ℂ) T
    rw [norm_one] at this
    linarith
  rw [phiF, Gfun, norm_div, norm_div, norm_pow, div_div,
    div_le_div_iff₀ (mul_pos hD (pow_pos (by linarith) j)) hD]
  have h2 : 0 ≤ ‖Dfun x T‖ := hD.le
  nlinarith

lemma norm_rho_le (x : ℝ) (hx1 : -Real.exp (-1) < x) (hx2 : x < 0) (j : ℕ) (hj : 1 ≤ j)
    (b : ℝ) (hb : 2 ≤ b) (T : ℂ) (hT : 0 ≤ T.re) (hTb : b ≤ ‖T‖) :
    ‖(1 + x * Complex.exp (-T)) / (T ^ j * Dfun x T)‖ ≤ 4 / b ^ 2 := by
  have hD := normD_re_nonneg x hx1 hx2 T hT
  have hDb : b / 2 ≤ ‖Dfun x T‖ := by linarith
  have hT1 : 1 ≤ ‖T‖ := by linarith
  have hTj : b ≤ ‖T‖ ^ j := hTb.trans (le_self_pow₀ hT1 (by omega))
  have hnum : ‖1 + (x : ℂ) * Complex.exp (-T)‖ ≤ 2 := by
    have h1 := norm_add_le (1 : ℂ) ((x : ℂ) * Complex.exp (-T))
    have h2 := norm_xexp_le_one x hx1 hx2 T hT
    rw [norm_one] at h1
    linarith
  have hprod : b * (b / 2) ≤ ‖T‖ ^ j * ‖Dfun x T‖ :=
    mul_le_mul hTj hDb (by positivity) (by positivity)
  have hpos : 0 < ‖T‖ ^ j * ‖Dfun x T‖ := lt_of_lt_of_le (by positivity) hprod
  rw [norm_div, norm_mul, norm_pow, div_le_div_iff₀ hpos (by positivity)]
  have := mul_le_mul_of_nonneg_right hnum (sq_nonneg b)
  nlinarith

lemma tri9 (a b c d e1 e2 f1 f2 g : ℂ) :
    ‖a - b + I * c - d + ((e1 + e2) - (f1 + f2) - I * g)‖ ≤
      ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e1‖ + ‖e2‖ + ‖f1‖ + ‖f2‖ + ‖g‖ := by
  have hc : ‖I * c‖ = ‖c‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have hg : ‖I * g‖ = ‖g‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have h1 := norm_add_le (a - b + I * c - d) ((e1 + e2) - (f1 + f2) - I * g)
  have h2 := norm_sub_le (a - b + I * c) d
  have h3 := norm_add_le (a - b) (I * c)
  have h4 := norm_sub_le a b
  have h5 := norm_sub_le ((e1 + e2) - (f1 + f2)) (I * g)
  have h6 := norm_sub_le (e1 + e2) (f1 + f2)
  have h7 := norm_add_le e1 e2
  have h8 := norm_add_le f1 f2
  linarith

lemma norm_int_le {f : ℝ → ℂ} {p q C : ℝ} (hpq : p ≤ q) (h : ∀ t, p < t → t ≤ q → ‖f t‖ ≤ C) :
    ‖∫ t in p..q, f t‖ ≤ C * (q - p) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (f := f) (C := C)
    (fun t ht => by rw [uIoc_of_le hpq] at ht; exact h t ht.1 ht.2)
  rwa [abs_of_nonneg (by linarith)] at this

lemma antideriv (j : ℕ) (hj : 1 ≤ j) (b : ℝ) (hb : 1 ≤ b) :
    ∃ Fj : ℂ → ℂ, (∀ T ∈ slitPlane, HasDerivAt Fj ((T ^ j)⁻¹) T) ∧
      ‖Fj (((0 : ℝ) : ℂ) + b * I) - Fj (((0 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I) -
        (if j = 1 then (Real.pi : ℂ) * I else 0)‖ ≤ 2 / b := by
  have hb0 : 0 < b := by linarith
  by_cases hj1 : j = 1
  · refine ⟨Complex.log, fun T hT => ?_, ?_⟩
    · rw [hj1, pow_one]
      exact Complex.hasDerivAt_log hT
    · have e1 := log_sub_log_neg_of_im_pos (z := ((0 : ℝ) : ℂ) + b * I) (by simp; linarith)
      have e2 : -(((0 : ℝ) : ℂ) + b * I) = ((0 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I := by push_cast; ring
      rw [e2] at e1
      rw [if_pos hj1, e1, sub_self, norm_zero]
      positivity
  · have hj2 : 2 ≤ j := by omega
    have hjc : ((1 : ℂ) - j) ≠ 0 := by
      intro h
      apply hj1
      have : (j : ℂ) = 1 := by linear_combination -h
      exact_mod_cast this
    refine ⟨fun T => T ^ ((1 : ℤ) - j) / ((1 : ℂ) - j), fun T hT => ?_, ?_⟩
    · have hT0 : T ≠ 0 := slitPlane_ne_zero hT
      have := (hasDerivAt_zpow ((1 : ℤ) - j) T (Or.inl hT0)).div_const ((1 : ℂ) - j)
      refine this.congr_deriv ?_
      rw [show (1 : ℤ) - j - 1 = -(j : ℤ) by ring, zpow_neg, zpow_natCast]
      push_cast
      field_simp
    · rw [if_neg hj1, sub_zero]
      have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
      have hn : ‖(1 : ℂ) - j‖ = (j : ℝ) - 1 := by
        rw [show (1 : ℂ) - j = ((1 - j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      have hj1' : (1 : ℝ) ≤ (j : ℝ) - 1 := by linarith
      have key : ∀ T : ℂ, ‖T‖ = b → ‖T ^ ((1 : ℤ) - j) / ((1 : ℂ) - j)‖ ≤ 1 / b := by
        intro T hT
        rw [norm_div, norm_zpow, hT, hn]
        have h1 : b ^ ((1 : ℤ) - j) ≤ b ^ (-1 : ℤ) := zpow_le_zpow_right₀ hb (by omega)
        rw [zpow_neg_one] at h1
        have h2 : 0 ≤ b ^ ((1 : ℤ) - j) := by positivity
        calc b ^ ((1 : ℤ) - j) / ((j : ℝ) - 1) ≤ b ^ ((1 : ℤ) - j) := div_le_self h2 hj1'
          _ ≤ b⁻¹ := h1
          _ = 1 / b := (one_div b).symm
      have n1 : ‖((0 : ℝ) : ℂ) + b * I‖ = b := by
        simp [abs_of_pos hb0]
      have n2 : ‖((0 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I‖ = b := by
        simp [abs_of_pos hb0]
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ 1 / b + 1 / b := add_le_add (key _ n1) (key _ n2)
        _ = 2 / b := by ring


lemma main_bound (x : ℝ) (hx1 : -Real.exp (-1) < x) (hx2 : x < 0) (j : ℕ) (hj : 1 ≤ j)
    (b : ℝ) (hb : 2 ≤ b) (hbx : 4 * b ≤ -x * Real.exp b) (hI : Complex.exp (-(b * I)) = I) :
    ‖rectInt (phiF x j) (-b) b (-b) b + (if j = 1 then (Real.pi : ℂ) * I else 0)‖ ≤
      18 / b + 4 * Real.sqrt b / b + 4 * b / (-x * Real.exp (Real.sqrt b)) +
        8 * b / (-x * Real.exp b) := by
  have hb0 : 0 < b := by linarith
  have hs0 : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hss : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
  have hs1 : 1 ≤ Real.sqrt b := by nlinarith
  have hsb : Real.sqrt b ≤ b := by nlinarith
  set s := Real.sqrt b with hs
  have hxpos : 0 < -x := by linarith
  have heb : 0 < -x * Real.exp b := by positivity
  have hes : 0 < -x * Real.exp s := by positivity
  set ρ : ℂ → ℂ := fun T => (1 + x * Complex.exp (-T)) / (T ^ j * Dfun x T) with hρ
  set ι : ℂ → ℂ := fun T => (T ^ j)⁻¹ with hι
  have hφρ : ∀ T, Dfun x T ≠ 0 → T ≠ 0 → phiF x j T = ρ T - ι T := by
    intro T hD hT
    have hD' : (x : ℂ) * Complex.exp (-T) - T ≠ 0 := hD
    have hTj : T ^ j ≠ 0 := pow_ne_zero j hT
    simp only [phiF, Gfun, hρ, hι]
    unfold Dfun
    field_simp
    ring
  have hφc : ∀ T, Dfun x T ≠ 0 → T ≠ 0 → ContinuousAt (phiF x j) T := fun T hD hT =>
    (phiF_differentiableAt x j hD hT).continuousAt
  have hρc : ∀ T, Dfun x T ≠ 0 → T ≠ 0 → ContinuousAt ρ T := by
    intro T hD hT
    have h1 : ContinuousAt (fun T : ℂ => 1 + (x : ℂ) * Complex.exp (-T)) T := by fun_prop
    exact h1.div (((continuous_pow j).continuousAt).mul (Dfun_differentiable x).continuous.continuousAt)
      (mul_ne_zero (pow_ne_zero j hT) hD)
  have hιc : ∀ T : ℂ, T ≠ 0 → ContinuousAt ι T := fun T hT =>
    ((continuous_pow j).continuousAt).inv₀ (pow_ne_zero j hT)
  -- the four lines
  have hBD : ∀ t : ℝ, b ≤ ‖Dfun x ((t : ℂ) + ((-b : ℝ) : ℂ) * I)‖ := fun t => by
    have h1 := normD_bot x b hI t
    have h2 : 0 < Real.exp (-t) := Real.exp_pos _
    nlinarith
  have hTD : ∀ t : ℝ, b ≤ ‖Dfun x ((t : ℂ) + (b : ℂ) * I)‖ := fun t => by
    have h1 := normD_top x b hI t
    have h2 : 0 < Real.exp (-t) := Real.exp_pos _
    nlinarith
  have hBN : ∀ t : ℝ, b ≤ ‖(t : ℂ) + ((-b : ℝ) : ℂ) * I‖ := fun t => by
    have := norm_h_ge t (-b); rwa [abs_neg, abs_of_pos hb0] at this
  have hTN : ∀ t : ℝ, b ≤ ‖(t : ℂ) + (b : ℂ) * I‖ := fun t => by
    have := norm_h_ge t b; rwa [abs_of_pos hb0] at this
  have hRN : ∀ y : ℝ, b ≤ ‖(b : ℂ) + y * I‖ := fun y => by
    have := norm_v_ge b y; rwa [abs_of_pos hb0] at this
  have hLN : ∀ y : ℝ, b ≤ ‖((-b : ℝ) : ℂ) + y * I‖ := fun y => by
    have := norm_v_ge (-b) y; rwa [abs_neg, abs_of_pos hb0] at this
  have hRD : ∀ y : ℝ, b - 1 ≤ ‖Dfun x ((b : ℂ) + y * I)‖ := fun y => by
    have h1 := normD_re_nonneg x hx1 hx2 ((b : ℂ) + y * I) (by simp; linarith)
    have h2 := hRN y
    linarith
  have hLD : ∀ y : ℝ, |y| ≤ b → (-x * Real.exp b) / 2 ≤ ‖Dfun x (((-b : ℝ) : ℂ) + y * I)‖ := by
    intro y hy
    have h1 := normD_left x hx2 b y
    have h2 := norm_v_le (-b) y
    rw [abs_neg, abs_of_pos hb0] at h2
    linarith
  have hBne : ∀ t : ℝ, Dfun x ((t : ℂ) + ((-b : ℝ) : ℂ) * I) ≠ 0 ∧
      (t : ℂ) + ((-b : ℝ) : ℂ) * I ≠ 0 := fun t =>
    ⟨norm_pos_iff.1 (by linarith [hBD t]), norm_pos_iff.1 (by linarith [hBN t])⟩
  have hTne : ∀ t : ℝ, Dfun x ((t : ℂ) + (b : ℂ) * I) ≠ 0 ∧ (t : ℂ) + (b : ℂ) * I ≠ 0 := fun t =>
    ⟨norm_pos_iff.1 (by linarith [hTD t]), norm_pos_iff.1 (by linarith [hTN t])⟩
  have hRne : ∀ y : ℝ, Dfun x ((b : ℂ) + y * I) ≠ 0 ∧ (b : ℂ) + y * I ≠ 0 := fun y =>
    ⟨norm_pos_iff.1 (by linarith [hRD y]), norm_pos_iff.1 (by linarith [hRN y])⟩
  -- integrability
  have iB : ∀ p q : ℝ, IntervalIntegrable
      (fun t : ℝ => phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I)) volume p q := fun p q =>
    intInt_h (fun t _ => hφc _ (hBne t).1 (hBne t).2)
  have iT : ∀ p q : ℝ, IntervalIntegrable
      (fun t : ℝ => phiF x j ((t : ℂ) + (b : ℂ) * I)) volume p q := fun p q =>
    intInt_h (fun t _ => hφc _ (hTne t).1 (hTne t).2)
  -- splitting the horizontal sides
  have eB : ∫ t in (-b)..b, phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I) =
      ((∫ t in (-b)..(-s), phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I)) +
        (∫ t in (-s)..0, phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I))) +
        ∫ t in (0 : ℝ)..b, phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I) := by
    rw [integral_add_adjacent_intervals (iB _ _) (iB _ _),
      integral_add_adjacent_intervals (iB _ _) (iB _ _)]
  have eT : ∫ t in (-b)..b, phiF x j ((t : ℂ) + (b : ℂ) * I) =
      ((∫ t in (-b)..(-s), phiF x j ((t : ℂ) + (b : ℂ) * I)) +
        (∫ t in (-s)..0, phiF x j ((t : ℂ) + (b : ℂ) * I))) +
        ∫ t in (0 : ℝ)..b, phiF x j ((t : ℂ) + (b : ℂ) * I) := by
    rw [integral_add_adjacent_intervals (iT _ _) (iT _ _),
      integral_add_adjacent_intervals (iT _ _) (iT _ _)]
  -- right half: phi = rho - iota
  have eBR : ∫ t in (0 : ℝ)..b, phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I) =
      (∫ t in (0 : ℝ)..b, ρ ((t : ℂ) + ((-b : ℝ) : ℂ) * I)) -
        ∫ t in (0 : ℝ)..b, ι ((t : ℂ) + ((-b : ℝ) : ℂ) * I) := by
    rw [← integral_sub (intInt_h (fun t _ => hρc _ (hBne t).1 (hBne t).2))
      (intInt_h (fun t _ => hιc _ (hBne t).2))]
    exact integral_congr (fun t _ => hφρ _ (hBne t).1 (hBne t).2)
  have eTR : ∫ t in (0 : ℝ)..b, phiF x j ((t : ℂ) + (b : ℂ) * I) =
      (∫ t in (0 : ℝ)..b, ρ ((t : ℂ) + (b : ℂ) * I)) -
        ∫ t in (0 : ℝ)..b, ι ((t : ℂ) + (b : ℂ) * I) := by
    rw [← integral_sub (intInt_h (fun t _ => hρc _ (hTne t).1 (hTne t).2))
      (intInt_h (fun t _ => hιc _ (hTne t).2))]
    exact integral_congr (fun t _ => hφρ _ (hTne t).1 (hTne t).2)
  have eR : ∫ y in (-b)..b, phiF x j ((b : ℂ) + y * I) =
      (∫ y in (-b)..b, ρ ((b : ℂ) + y * I)) - ∫ y in (-b)..b, ι ((b : ℂ) + y * I) := by
    rw [← integral_sub (intInt_v (fun y _ => hρc _ (hRne y).1 (hRne y).2))
      (intInt_v (fun y _ => hιc _ (hRne y).2))]
    exact integral_congr (fun y _ => hφρ _ (hRne y).1 (hRne y).2)
  obtain ⟨Fj, hFd, hFv⟩ := antideriv j hj b (by linarith)
  have eInv : (∫ t in (0 : ℝ)..b, ι ((t : ℂ) + ((-b : ℝ) : ℂ) * I)) -
      (∫ t in (0 : ℝ)..b, ι ((t : ℂ) + (b : ℂ) * I)) + I * (∫ y in (-b)..b, ι ((b : ℂ) + y * I)) =
      Fj (((0 : ℝ) : ℂ) + b * I) - Fj (((0 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I) := by
    rw [side_h Fj ι 0 b (-b)
        (fun t _ => hFd _ (mem_slitPlane_iff.2 (Or.inr (by simp [hb0.ne']))))
        (fun t _ => hιc _ (hBne t).2),
      side_h Fj ι 0 b b
        (fun t _ => hFd _ (mem_slitPlane_iff.2 (Or.inr (by simp [hb0.ne']))))
        (fun t _ => hιc _ (hTne t).2),
      side_v Fj ι b (-b) b
        (fun y _ => hFd _ (mem_slitPlane_iff.2 (Or.inl (by simp; linarith))))
        (fun y _ => hιc _ (hRne y).2)]
    ring
  set c : ℂ := if j = 1 then (Real.pi : ℂ) * I else 0 with hc
  have hR : rectInt (phiF x j) (-b) b (-b) b + c =
      (∫ t in (0 : ℝ)..b, ρ ((t : ℂ) + ((-b : ℝ) : ℂ) * I)) -
        (∫ t in (0 : ℝ)..b, ρ ((t : ℂ) + (b : ℂ) * I)) +
        I * (∫ y in (-b)..b, ρ ((b : ℂ) + y * I)) -
        (Fj (((0 : ℝ) : ℂ) + b * I) - Fj (((0 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I) - c) +
        (((∫ t in (-b)..(-s), phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I)) +
          (∫ t in (-s)..0, phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I))) -
          ((∫ t in (-b)..(-s), phiF x j ((t : ℂ) + (b : ℂ) * I)) +
          (∫ t in (-s)..0, phiF x j ((t : ℂ) + (b : ℂ) * I))) -
          I * ∫ y in (-b)..b, phiF x j (((-b : ℝ) : ℂ) + y * I)) := by
    unfold rectInt
    rw [eB, eT, eR, eBR, eTR]
    linear_combination (-1 : ℂ) * eInv
  -- the bounds
  have b1 : ‖∫ t in (0 : ℝ)..b, ρ ((t : ℂ) + ((-b : ℝ) : ℂ) * I)‖ ≤ 4 / b ^ 2 * (b - 0) :=
    norm_int_le hb0.le (fun t ht1 _ =>
      norm_rho_le x hx1 hx2 j hj b hb _ (by simp; linarith) (hBN t))
  have b2 : ‖∫ t in (0 : ℝ)..b, ρ ((t : ℂ) + (b : ℂ) * I)‖ ≤ 4 / b ^ 2 * (b - 0) :=
    norm_int_le hb0.le (fun t ht1 _ =>
      norm_rho_le x hx1 hx2 j hj b hb _ (by simp; linarith) (hTN t))
  have b3 : ‖∫ y in (-b)..b, ρ ((b : ℂ) + y * I)‖ ≤ 4 / b ^ 2 * (b - -b) :=
    norm_int_le (by linarith) (fun y _ _ =>
      norm_rho_le x hx1 hx2 j hj b hb _ (by simp; linarith) (hRN y))
  have hphiB : ∀ t : ℝ, ‖phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I)‖ ≤
      2 / ‖Dfun x ((t : ℂ) + ((-b : ℝ) : ℂ) * I)‖ := fun t =>
    norm_phi_le x j hj (by linarith [hBN t]) (by linarith [hBD t])
  have hphiT : ∀ t : ℝ, ‖phiF x j ((t : ℂ) + (b : ℂ) * I)‖ ≤
      2 / ‖Dfun x ((t : ℂ) + (b : ℂ) * I)‖ := fun t =>
    norm_phi_le x j hj (by linarith [hTN t]) (by linarith [hTD t])
  have hexps : ∀ t : ℝ, t ≤ -s → -x * Real.exp s ≤ b - x * Real.exp (-t) := by
    intro t ht
    have h1 : Real.exp s ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    nlinarith
  have b5 : ‖∫ t in (-b)..(-s), phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I)‖ ≤
      2 / (-x * Real.exp s) * (-s - -b) :=
    norm_int_le (by linarith) (fun t _ ht2 => (hphiB t).trans
      (div_le_div_of_nonneg_left (by norm_num) hes ((hexps t ht2).trans (normD_bot x b hI t))))
  have b6 : ‖∫ t in (-s)..0, phiF x j ((t : ℂ) + ((-b : ℝ) : ℂ) * I)‖ ≤ 2 / b * (0 - -s) :=
    norm_int_le (by linarith) (fun t _ _ => (hphiB t).trans
      (div_le_div_of_nonneg_left (by norm_num) hb0 (hBD t)))
  have b7 : ‖∫ t in (-b)..(-s), phiF x j ((t : ℂ) + (b : ℂ) * I)‖ ≤
      2 / (-x * Real.exp s) * (-s - -b) :=
    norm_int_le (by linarith) (fun t _ ht2 => (hphiT t).trans
      (div_le_div_of_nonneg_left (by norm_num) hes ((hexps t ht2).trans (normD_top x b hI t))))
  have b8 : ‖∫ t in (-s)..0, phiF x j ((t : ℂ) + (b : ℂ) * I)‖ ≤ 2 / b * (0 - -s) :=
    norm_int_le (by linarith) (fun t _ _ => (hphiT t).trans
      (div_le_div_of_nonneg_left (by norm_num) hb0 (hTD t)))
  have b9 : ‖∫ y in (-b)..b, phiF x j (((-b : ℝ) : ℂ) + y * I)‖ ≤
      4 / (-x * Real.exp b) * (b - -b) := by
    refine norm_int_le (by linarith) (fun y hy1 hy2 => ?_)
    have hy : |y| ≤ b := abs_le.2 ⟨hy1.le, hy2⟩
    have hD := hLD y hy
    have hpos : 0 < (-x * Real.exp b) / 2 := by positivity
    calc ‖phiF x j (((-b : ℝ) : ℂ) + y * I)‖ ≤ 2 / ‖Dfun x (((-b : ℝ) : ℂ) + y * I)‖ :=
          norm_phi_le x j hj (by linarith [hLN y]) (by linarith)
      _ ≤ 2 / ((-x * Real.exp b) / 2) := div_le_div_of_nonneg_left (by norm_num) hpos hD
      _ = 4 / (-x * Real.exp b) := by field_simp; ring
  have k1 : 4 / b ^ 2 * (b - 0) = 4 / b := by rw [sub_zero]; field_simp
  have k2 : 4 / b ^ 2 * (b - -b) = 8 / b := by field_simp; ring
  have k3 : 2 / (-x * Real.exp s) * (-s - -b) ≤ 2 * b / (-x * Real.exp s) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hes.le
  have k4 : 2 / b * (0 - -s) = 2 * s / b := by ring
  have k5 : 4 / (-x * Real.exp b) * (b - -b) = 8 * b / (-x * Real.exp b) := by ring
  have k6 : 4 * s / b = 2 * (2 * s / b) := by ring
  have k7 : 4 * b / (-x * Real.exp s) = 2 * (2 * b / (-x * Real.exp s)) := by ring
  have k8 : (18 : ℝ) / b = 4 / b + 4 / b + 8 / b + 2 / b := by ring
  rw [hR]
  refine (tri9 _ _ _ _ _ _ _ _ _).trans ?_
  linarith


lemma exp_side (N : ℕ) : Complex.exp (-((side N : ℂ) * I)) = I := by
  have h : -((side N : ℂ) * I) = (Real.pi : ℂ) / 2 * I - (N : ℂ) * (2 * Real.pi * I) := by
    simp only [side]; push_cast; ring
  rw [h, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, Complex.exp_nat_mul_two_pi_mul_I, div_one]

lemma side_tendsto : Tendsto (fun N : ℕ => side N) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun M => ⟨⌈M⌉₊ + 1, fun N hN => ?_⟩
  have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h2 : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at h2
  have h0 : (0 : ℝ) ≤ (⌈M⌉₊ : ℝ) := Nat.cast_nonneg _
  have h3 := Real.pi_gt_three
  have h4 := mul_le_mul_of_nonneg_left h3.le (show (0 : ℝ) ≤ 2 * N - 1 / 2 by linarith)
  simp only [side]
  nlinarith

lemma boundary_ok (x : ℝ) (hx1 : -Real.exp (-1) < x) (hx2 : x < 0) (b : ℝ) (hb : 2 ≤ b)
    (hbx : 4 * b ≤ -x * Real.exp b) (hI : Complex.exp (-(b * I)) = I) (T : ℂ)
    (hre : |T.re| ≤ b) (him : |T.im| ≤ b) (h : |T.re| = b ∨ |T.im| = b) :
    Dfun x T ≠ 0 ∧ T ≠ 0 := by
  have hb0 : 0 < b := by linarith
  have hT : T = (T.re : ℂ) + (T.im : ℂ) * I := (Complex.re_add_im T).symm
  have hTn : b ≤ ‖T‖ := by
    rcases h with h | h
    · rw [← h]; exact Complex.abs_re_le_norm T
    · rw [← h]; exact Complex.abs_im_le_norm T
  refine ⟨?_, norm_pos_iff.1 (by linarith)⟩
  apply norm_pos_iff.1
  rcases h with h | h
  · rcases (abs_eq hb0.le).1 h with h1 | h1
    · have h2 := normD_re_nonneg x hx1 hx2 T (by linarith)
      linarith
    · have h2 := normD_left x hx2 b T.im
      have h3 := norm_v_le (-b) T.im
      rw [abs_neg, abs_of_pos hb0] at h3
      rw [← h1, ← hT] at h2 h3
      linarith
  · rcases (abs_eq hb0.le).1 h with h1 | h1
    · have h2 := normD_top x b hI T.re
      rw [← h1, ← hT] at h2
      have h3 : 0 < Real.exp (-T.re) := Real.exp_pos _
      nlinarith
    · have h2 := normD_bot x b hI T.re
      rw [← h1, ← hT] at h2
      have h3 : 0 < Real.exp (-T.re) := Real.exp_pos _
      nlinarith

lemma finite_branch (x : ℝ) (hx1 : -Real.exp (-1) < x) (N : ℕ) : (branchValuesIn x N).Finite := by
  refine (zeros_finite x hx1 (side N)).subset ?_
  intro w hw
  exact ⟨(Dfun_eq_zero_iff x w).2 hw.1, hw.2.1.le, hw.2.2.le⟩

lemma coef_value (x : ℝ) (hx2 : x < 0) (j : ℕ) (hj : 1 ≤ j) :
    iteratedDeriv (j - 1) (fun T : ℂ => 1 / 2 + (1 / x) * (1 + T) / (Complex.exp (-T) - T / x)) 0
      / (j - 1).factorial = coef x (j - 1) + (if j = 1 then 1 / 2 else 0) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx2.ne
  have hf : (fun T : ℂ => 1 / 2 + (1 / x) * (1 + T) / (Complex.exp (-T) - T / x)) =
      fun T => 1 / 2 + Gfun x T := by
    funext T
    simp only [Gfun, Dfun]
    rw [show (x : ℂ) * Complex.exp (-T) - T = x * (Complex.exp (-T) - T / x) by field_simp]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hf]
  by_cases hj1 : j = 1
  · subst hj1
    simp [coef]
    ring
  · have hpos : 0 < j - 1 := by omega
    rw [iteratedDeriv_const_add hpos, iteratedDeriv_eq (Gfun x) (Gfun_analyticAt x hx2.ne) (j - 1),
      if_neg hj1, add_zero, coef]
    have : ((j - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    field_simp

lemma final (x : ℝ) (hx1 : -Real.exp (-1) < x) (hx2 : x < 0) (j : ℕ) (hj : 1 ≤ j) :
    (∀ N : ℕ, (branchValuesIn x N).Finite) ∧
      Filter.Tendsto (fun N : ℕ => ∑ᶠ w ∈ branchValuesIn x N, 1 / w ^ j) Filter.atTop
        (nhds (iteratedDeriv (j - 1)
          (fun T : ℂ => 1 / 2 + (1 / x) * (1 + T) / (Complex.exp (-T) - T / x)) 0
            / (j - 1).factorial)) := by
  refine ⟨finite_branch x hx1, ?_⟩
  rw [coef_value x hx2 j hj]
  set d : ℂ := if j = 1 then 1 / 2 else 0 with hd
  set c : ℂ := if j = 1 then (Real.pi : ℂ) * I else 0 with hc
  have hcd : c = 2 * Real.pi * I * d := by
    rw [hc, hd]; split_ifs <;> ring
  have hxpos : 0 < -x := by linarith
  have hx0' : -x ≠ 0 := hxpos.ne'
  set B : ℝ → ℝ := fun b => 18 / b + 4 * Real.sqrt b / b +
    4 * b / (-x * Real.exp (Real.sqrt b)) + 8 * b / (-x * Real.exp b) with hB
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have t1 : Tendsto (fun b : ℝ => 18 / b) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have t2 : Tendsto (fun b : ℝ => 4 * Real.sqrt b / b) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (4 : ℝ))).div_atTop Real.tendsto_sqrt_atTop
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with b hb
      rw [div_eq_div_iff (Real.sqrt_pos.2 hb).ne' hb.ne', mul_assoc, Real.mul_self_sqrt hb.le]
    have t3 : Tendsto (fun b : ℝ => 4 * b / (-x * Real.exp (Real.sqrt b))) atTop (𝓝 0) := by
      have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        Real.tendsto_sqrt_atTop).const_mul (4 / -x)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with b hb
      simp only [Function.comp_apply, Real.exp_neg, Real.sq_sqrt hb]
      field_simp
    have t4 : Tendsto (fun b : ℝ => 8 * b / (-x * Real.exp b)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (8 / -x)
      rw [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun b => ?_)
      simp only [pow_one, Real.exp_neg]
      field_simp
    have := ((t1.add t2).add t3).add t4
    simp only [add_zero] at this
    exact this
  have hside := side_tendsto
  have ev1 : ∀ᶠ N : ℕ in atTop, 2 ≤ side N := hside.eventually_ge_atTop 2
  have ev2 : ∀ᶠ N : ℕ in atTop, 4 * side N ≤ -x * Real.exp (side N) := by
    have hl : Tendsto (fun N : ℕ => side N ^ 1 * Real.exp (-side N)) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hside
    filter_upwards [hl.eventually (eventually_lt_nhds (show (0 : ℝ) < -x / 4 by linarith))]
      with N hN
    rw [pow_one, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at hN
    linarith
  have hg : Tendsto (fun N : ℕ => B (side N) / (2 * Real.pi)) atTop (𝓝 0) := by
    have := (hBlim.comp hside).div_const (2 * Real.pi)
    rw [zero_div] at this
    exact this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hg
  filter_upwards [ev1, ev2] with N h1 h2
  have hI := exp_side N
  have hfin := finite_branch x hx1 N
  have hF : ∀ w, w ∈ hfin.toFinset ↔ (Dfun x w = 0 ∧ |w.re| < side N ∧ |w.im| < side N) := by
    intro w
    rw [Set.Finite.mem_toFinset, Dfun_eq_zero_iff]
    rfl
  have hres := residue_square x hx1 hx2 j hj (side N) (by linarith)
    (boundary_ok x hx1 hx2 (side N) h1 h2 hI) hfin.toFinset hF
  have hbnd := main_bound x hx1 hx2 j hj (side N) h1 h2 hI
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero
  have key : (∑ w ∈ hfin.toFinset, 1 / w ^ j) - (coef x (j - 1) + d) =
      -(rectInt (phiF x j) (-side N) (side N) (-side N) (side N) + c) / (2 * Real.pi * I) := by
    rw [hres, hcd, ← mul_add, neg_div, mul_div_cancel_left₀ _ h2pi]
    ring
  rw [key, norm_div, norm_neg]
  have hn : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
    norm_num
  rw [hn]
  exact div_le_div_of_nonneg_right hbnd (by positivity)

end OMA.S_mo_377032.Aux

theorem OMA.solution : type_of% @OMA.S_mo_377032.main :=
  fun x hx1 hx2 j hj => OMA.S_mo_377032.Aux.final x hx1 hx2 j hj
