import OMAStatements.S_mo_178695

open OMA.S_mo_178695 MulOpposite
open scoped CStarAlgebra

namespace OMA
section
variable {D F E : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra F]
  [AddCommGroup E] [Module ℂ E]
variable {s : D →ₙₐ[ℂ] Module.End ℂ E} {t : F →ₙₐ[ℂ] Module.End ℂ E}
  {p : E → E → D} {q : E → E → F}

lemma oma_zero (h : IsLeftCStarPairing (fun d x => s d x) p) (x : E) : p 0 x = 0 := by
  have h0 := h.2.1 (0 : E) 0 x
  rw [zero_add] at h0
  exact add_left_cancel (h0.symm.trans (add_zero _).symm)

lemma oma_second (h : IsLeftCStarPairing (fun d x => s d x) p) (b : D) (x y : E) :
    p x (s b y) = p x y * star b := by
  rw [← h.1 (s b y) x, h.2.2.2.1, star_mul, h.1]

lemma oma_sep (h : IsLeftCStarPairing (fun d x => s d x) p) {x y : E}
    (e : ∀ z, p x z = p y z) : x = y := by
  have hs (z : E) : p (x - y) z = 0 := by
    have he := h.2.1 (x - y) y z
    rw [sub_add_cancel, e] at he
    exact add_right_cancel (he.symm.trans (zero_add _).symm)
  exact sub_eq_zero.mp (h.2.2.2.2.2 _ (hs _))

lemma oma_apply_mul (b c : D) (x : E) : s (b * c) x = s b (s c x) := by
  rw [map_mul]; rfl

lemma oma_cross (hp : IsLeftCStarPairing (fun d x => s d x) p)
    (hq : IsLeftCStarPairing (fun d x => t d x) q)
    (hx : ∀ x y z, s (p x y) z = t (q z y) x) (a : F) (x y : E) :
    p (t a x) y = p x (t (star a) y) := by
  let d := p (t a x) y - p x (t (star a) y)
  have hd (z : E) : s d z = 0 := by
    simp only [d, map_sub, LinearMap.sub_apply, hx, oma_second hq, star_star,
      oma_apply_mul, sub_self]
  have hk (u v : E) : d * p u v = 0 := by
    rw [← hp.2.2.2.1]
    change p (s d u) v = 0
    rw [hd, oma_zero hp]
  have hh : d * star d = 0 := by
    have he : star d = p y (t a x) - p (t (star a) y) x := by
      simp only [d, star_sub, hp.1]
    rw [he, mul_sub, hk, hk, sub_self]
  have hzero : d = 0 := by
    have hz := congrArg norm hh
    rw [CStarRing.norm_self_mul_star, norm_zero, mul_eq_zero] at hz
    exact norm_eq_zero.mp (hz.elim id id)
  exact sub_eq_zero.mp hzero

lemma oma_comm (hp : IsLeftCStarPairing (fun d x => s d x) p)
    (hq : IsLeftCStarPairing (fun d x => t d x) q)
    (hx : ∀ x y z, s (p x y) z = t (q z y) x) (b : D) (a : F) (x : E) :
    s b (t a x) = t a (s b x) := by
  apply oma_sep hp
  intro z
  rw [hp.2.2.2.1, oma_cross hp hq hx, oma_cross hp hq hx, hp.2.2.2.1]

lemma oma_unit_sqrt (b : D) : ∃ c : Unitization ℂ D,
    star c * c = algebraMap ℝ (Unitization ℂ D) (‖b‖ ^ 2) - star (b : Unitization ℂ D) * b := by
  have h : star (b : Unitization ℂ D) * b ≤ algebraMap ℝ (Unitization ℂ D) (‖(b : Unitization ℂ D)‖ ^ 2) := CStarAlgebra.star_mul_le_algebraMap_norm_sq
  rw [Unitization.norm_inr] at h
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h) |>.imp (fun _ hc => hc.symm)

lemma oma_ext_adj (hp : IsLeftCStarPairing (fun d x => s d x) p)
    (hadj : ∀ a x y, p (t a x) y = p x (t (star a) y))
    (a : Unitization ℂ F) (x y : E) :
    p (t.toAlgHom a x) y = p x (t.toAlgHom (star a) y) := by
  have add₂ (u v w : E) : p u (v + w) = p u v + p u w := by
    rw [← hp.1 (v + w) u, hp.2.1, star_add, hp.1, hp.1]
  have smul₂ (c : ℂ) (u v : E) : p u (c • v) = star c • p u v := by
    rw [← hp.1 (c • v) u, hp.2.2.1, star_smul, hp.1]
  change p (a.toProd.1 • x + t a.toProd.2 x) y =
    p x (star a.toProd.1 • y + t (star a.toProd.2) y)
  simp only [hp.2.1, add₂, hp.2.2.1, smul₂, hadj, star_star]

lemma oma_bound_sq (hp : IsLeftCStarPairing (fun d x => s d x) p)
    (hadj : ∀ a x y, p (t a x) y = p x (t (star a) y)) (b : F) (x : E) :
    ‖p (t b x) (t b x)‖ ≤ ‖b‖ ^ 2 * ‖p x x‖ := by
  let _ : PartialOrder D := CStarAlgebra.spectralOrder D
  let _ : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  obtain ⟨c, hc⟩ := oma_unit_sqrt b
  have pos (x : E) : 0 ≤ p x x := by
    obtain ⟨d, hd⟩ := hp.2.2.2.2.1 x
    rw [hd]; exact star_mul_self_nonneg _
  have ef (f : F) : t.toAlgHom (f : Unitization ℂ F) = t f := by
    simp [NonUnitalAlgHom.toAlgHom_apply]
  have esc (z : ℝ) : t.toAlgHom (algebraMap ℝ (Unitization ℂ F) z) x = (z : ℂ) • x := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ, AlgHom.commutes]
    rfl
  have hpair : p (t.toAlgHom c x) (t.toAlgHom c x) =
      (‖b‖ ^ 2 : ℝ) • p x x - p (t b x) (t b x) := by
    have sub₁ (u v w : E) : p (u - v) w = p u w - p v w := by
      have e := hp.2.1 (u - v) v w
      rw [sub_add_cancel] at e
      exact eq_sub_of_add_eq e.symm
    calc
      _ = p (t.toAlgHom (star c * c) x) x := by
        rw [map_mul]
        change _ = p (t.toAlgHom (star c) (t.toAlgHom c x)) x
        rw [oma_ext_adj hp hadj (star c), star_star]
      _ = _ := by
        rw [hc, map_sub, LinearMap.sub_apply, sub₁, esc, hp.2.2.1, map_mul, ef]
        rw [← Unitization.inr_star, ef]
        change _ - p (t (star b) (t b x)) x = _
        rw [hadj, star_star]
        rfl
  have hle := sub_nonneg.mp (hpair ▸ pos (t.toAlgHom c x))
  calc
    _ ≤ ‖(‖b‖ ^ 2 : ℝ) • p x x‖ := CStarAlgebra.norm_le_norm_of_nonneg_of_le (pos _) hle
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

lemma oma_cube (a : D) (ha : IsSelfAdjoint a) : ‖a * (a * a)‖ = ‖a‖ ^ 3 := by
  have h1 := ha.norm_mul_self
  have ha' : IsSelfAdjoint (a * a) := by
    change star (a * a) = a * a
    rw [star_mul, ha.star_eq]
  have h2 := ha'.norm_mul_self
  have h3 : ‖a * a‖ ^ 2 ≤ ‖a‖ * ‖a * (a * a)‖ := by
    rw [← h2, mul_assoc]
    exact norm_mul_le _ _
  have h4 := norm_mul_le a (a * a)
  rw [h1] at h3 h4
  apply le_antisymm (by nlinarith)
  by_cases hz : ‖a‖ = 0
  · simp [hz]
  · have hpos := lt_of_le_of_ne (norm_nonneg a) (Ne.symm hz)
    apply le_of_mul_le_mul_left _ hpos
    calc
      ‖a‖ * ‖a‖ ^ 3 = (‖a‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := h3

lemma oma_norm_one (hp : IsLeftCStarPairing (fun d x => s d x) p)
    (hq : IsLeftCStarPairing (fun d x => t d x) q)
    (hx : ∀ x y z, s (p x y) z = t (q z y) x) (x : E) : ‖p x x‖ ≤ ‖q x x‖ := by
  have ha : IsSelfAdjoint (p x x) := hp.1 x x
  have hh : p (s (p x x) x) (s (p x x) x) = p x x * (p x x * p x x) := by
    rw [hp.2.2.2.1, oma_second hp, ha.star_eq]
  have h := oma_bound_sq hp (oma_cross hp hq hx) (q x x) x
  rw [← hx x x x, hh, oma_cube _ ha] at h
  by_cases hz : ‖p x x‖ = 0
  · simp [hz]
  · have pp := lt_of_le_of_ne (norm_nonneg (p x x)) (Ne.symm hz)
    by_contra! hbad
    have hsq : ‖q x x‖ ^ 2 < ‖p x x‖ ^ 2 := by nlinarith [norm_nonneg (q x x)]
    have := mul_lt_mul_of_pos_right hsq pp
    nlinarith
end

lemma oma_faithful_norm {B H : Type*} [NonUnitalCStarAlgebra B]
    [NonUnitalNormedRing H] [Module ℂ H]
    (f : B →ₙₐ[ℂ] H) (hb : ∀ b, ‖f b‖ ≤ ‖b‖)
    (hi : Function.Injective f) (a : B) (ha : IsSelfAdjoint a) : ‖f a‖ = ‖a‖ := by
  apply le_antisymm (hb a)
  by_contra! h
  obtain ⟨c, hc, hca⟩ := exists_between h
  have cp : 0 < c := (norm_nonneg _).trans_lt hc
  let u : ℝ → ℝ := fun x => max (|x| - c) 0
  let v : ℝ → ℝ := fun x => x / (max |x| c)^2
  have uv : Continuous u := (continuous_abs.sub continuous_const).max continuous_const
  have vmax (x : ℝ) : 0 < max |x| c := cp.trans_le (le_max_right _ _)
  have vv : Continuous v := continuous_id.div ((continuous_abs.max continuous_const).pow _) (fun x => pow_ne_zero _ (vmax x).ne')
  have u0 : u 0 = 0 := by simp [u, cp.le]
  have v0 : v 0 = 0 := by simp [v]
  have hv (x : ℝ) : ‖v x‖ ≤ 1 / c := by
    rw [Real.norm_eq_abs]
    change |x / (max |x| c)^2| ≤ 1 / c
    rw [abs_div, abs_of_nonneg (sq_nonneg (max |x| c))]
    apply (div_le_div_iff₀ (sq_pos_of_pos (vmax x)) cp).2
    have h1 := mul_le_mul (le_max_left |x| c) (le_max_right |x| c) cp.le (vmax x).le
    nlinarith
  have hu (x : ℝ) : x * v x * u x = u x := by
    by_cases hh : |x| ≤ c
    · simp [u, max_eq_right (sub_nonpos.mpr hh)]
    · have hp : 0 < |x| := cp.trans (lt_of_not_ge hh)
      have hx : x ≠ 0 := abs_pos.mp hp
      dsimp [v]
      rw [max_eq_left (le_of_lt (lt_of_not_ge hh)), sq_abs]
      have hh' : x * (x / x^2) = 1 := by field_simp
      rw [hh', one_mul]
  have hu' : a * cfcₙ v a * cfcₙ u a = cfcₙ u a := by
    have h1 := cfcₙ_mul id v a continuous_id.continuousOn rfl vv.continuousOn v0
    rw [cfcₙ_id ℝ a ha] at h1
    have h2 := cfcₙ_mul (fun x => x * v x) u a (continuous_id.mul vv).continuousOn (by simp) uv.continuousOn u0
    calc
      _ = cfcₙ (fun x => x * v x) a * cfcₙ u a := congrArg (· * cfcₙ u a) h1.symm
      _ = cfcₙ (fun x => x * v x * u x) a := h2.symm
      _ = _ := congrArg (fun w : ℝ → ℝ => cfcₙ w a) (funext hu)
  have hnv : ‖cfcₙ v a‖ ≤ 1 / c := norm_cfcₙ_le (fun x _ => hv x)
  have hsmall : ‖f a‖ * ‖f (cfcₙ v a)‖ < 1 := calc
    _ ≤ ‖f a‖ * (1/c) := mul_le_mul_of_nonneg_left ((hb _).trans hnv) (norm_nonneg _)
    _ < 1 := by rw [mul_one_div, div_lt_one cp]; exact hc
  have he := congrArg (fun b : B => ‖f b‖) hu'
  simp only [map_mul] at he
  have hle := (norm_mul_le (f a * f (cfcₙ v a)) (f (cfcₙ u a))).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  rw [he] at hle
  have hz : f (cfcₙ u a) = 0 := by
    apply norm_eq_zero.mp
    have hpos := norm_nonneg (f (cfcₙ u a))
    by_contra! hh
    have ht := mul_lt_mul_of_pos_right hsmall (lt_of_le_of_ne hpos (Ne.symm hh))
    linarith
  have hz' : cfcₙ u a = 0 := hi (hz.trans (map_zero f).symm)
  obtain ⟨w, hw, hwa⟩ := (NonUnitalIsometricContinuousFunctionalCalculus.isGreatest_norm_quasispectrum (𝕜 := ℝ) a ha).1
  have hh := norm_apply_le_norm_cfcₙ u a hw uv.continuousOn u0 ha
  rw [hz', norm_zero, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)] at hh
  change max (|w| - c) 0 ≤ 0 at hh
  change ‖w‖ = ‖a‖ at hwa
  rw [Real.norm_eq_abs] at hwa
  linarith [le_max_left (|w| - c) 0]

lemma oma_iso {B H : Type*} [NonUnitalCStarAlgebra B]
    [NonUnitalNormedRing H] [Module ℂ H]
    (f : B →ₙₐ[ℂ] H) (hb : ∀ b, ‖f b‖ ≤ ‖b‖)
    (hi : Function.Injective f) : Isometry f := by
  have h (b : B) : ‖f b‖ = ‖b‖ := by
    apply le_antisymm (hb b)
    have h1 := oma_faithful_norm f hb hi (star b * b) (IsSelfAdjoint.star_mul_self b)
    rw [map_mul, CStarRing.norm_star_mul_self] at h1
    have h2 := (norm_mul_le (f (star b)) (f b)).trans
      (mul_le_mul_of_nonneg_right (hb (star b)) (norm_nonneg _))
    rw [h1, norm_star] at h2
    by_cases hz : ‖b‖ = 0
    · simp [hz]
    · exact le_of_mul_le_mul_left h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, h]

section
variable {A B E : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [AddCommGroup E] [Module ℂ E]
variable {l : B →ₙₐ[ℂ] Module.End ℂ E} {r : Aᵐᵒᵖ →ₙₐ[ℂ] Module.End ℂ E} {R : E → E → A}

lemma oma_rmul (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (a : A) (y z : E) : R y (r (op a) z) = R y z * a :=
  congrArg unop (hR.2.2.2.1 (op a) z y)

lemma oma_rstar (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (y z : E) : star (R y z) = R z y := congrArg unop (hR.1 z y)

lemma oma_rzero (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (y : E) : R y 0 = 0 := congrArg unop (oma_zero hR y)

lemma oma_pos_reflect (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (hadj : ∀ b x y, R (l b x) y = R x (l (star b) y))
    (hi : Function.Injective l) (d : B) (hd : IsSelfAdjoint d)
    (x : E) (hx : ∀ y, l d y = r (op (R x y)) x) : ∃ b, d = star b * b := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
  apply (CFC.negPart_eq_zero_iff d hd).mp
  let n := d⁻
  have hn : 0 ≤ n := CFC.negPart_nonneg _
  have hnd : d * n = -(n*n) := by
    change d * d⁻ = -(d⁻ * d⁻)
    nth_rw 1 [← CFC.posPart_sub_negPart d hd]
    rw [sub_mul, CFC.posPart_mul_negPart, zero_sub]
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hn
  have hself (y : E) : 0 ≤ R y y := by
    obtain ⟨v, hv⟩ := hR.2.2.2.2.1 y
    rw [show R y y = unop v * star (unop v) from congrArg unop hv]
    exact mul_star_self_nonneg _
  have hneg (y z : E) : R y (-z) = - R y z := by
    have hs (v w : E) : R y (v+w) = R y v + R y w := congrArg unop (hR.2.1 v w y)
    apply eq_neg_of_add_eq_zero_left
    rw [← hs, neg_add_cancel, oma_rzero hR]
  have hdpos (y : E) : 0 ≤ R y (l d y) := by
    rw [hx, oma_rmul hR, ← oma_rstar hR x y]
    exact star_mul_self_nonneg _
  have hcn (y : E) : R y (l n y) = R (l c y) (l c y) := by
    rw [hc, oma_apply_mul, hadj c y (l c y)]
  have hz (z : E) : l n z = 0 := by
    let y := l n z
    have hdy : l d y = -(l n y) := by
      change l d (l n z) = -(l n (l n z))
      rw [← oma_apply_mul, hnd, map_neg, LinearMap.neg_apply, oma_apply_mul]
    have hp := hdpos y
    rw [hdy, hneg, hcn] at hp
    have hzero := le_antisymm (neg_nonneg.mp hp) (hself (l c y))
    have hcy := hR.2.2.2.2.2 (l c y) (congrArg op hzero)
    have hny : l n y = 0 := by rw [hc, oma_apply_mul, hcy, map_zero]
    have hyy : R y y = 0 := by
      change R (l n z) y = 0
      rw [hadj, hn.star_eq, hny, oma_rzero hR]
    exact hR.2.2.2.2.2 y (congrArg op hyy)
  apply hi
  ext z
  simpa using hz z

lemma oma_construct (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (hc : ActionsCommute (fun b x => l b x) (fun a x => r a x))
    (hadj : ∀ b x y, R (l b x) y = R x (l (star b) y))
    (hi : Function.Injective l) (L : E → E → B)
    (hx : ∀ x y z, l (L x y) z = r (op (R y z)) x) :
    IsLeftCStarPairing (fun b x => l b x) L := by
  have hr (a : A) (v w : E) : R (r (op a) v) w = star a * R v w :=
    congrArg unop (oma_second hR (op a) w v)
  have herm (x y : E) : star (L x y) = L y x := by
    apply hi
    ext w
    change l (star (L x y)) w = l (L y x) w
    apply oma_sep hR
    intro z
    apply congrArg op
    rw [← hadj (L x y), hx, hx, oma_rmul hR, hr, oma_rstar hR]
  refine ⟨herm, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    apply hi
    ext w
    simp only [map_add, LinearMap.add_apply, hx]
  · intro c x y
    apply hi
    ext w
    simp only [map_smul, LinearMap.smul_apply, hx]
  · intro b x y
    apply hi
    ext w
    change l (L (l b x) y) w = l (b * L x y) w
    rw [hx, oma_apply_mul, hx]
    exact (hc b x (R y w)).symm
  · intro x
    exact oma_pos_reflect hR hadj hi _ (herm x x) x (hx x x)
  · intro x hz
    have h := hx x x x
    rw [hz, map_zero] at h
    have he : r (op (R x x)) x = 0 := h.symm
    have hm : star (R x x) * R x x = 0 := by
      rw [oma_rstar hR, ← oma_rmul hR, he, oma_rzero hR]
    have hm' := congrArg norm hm
    rw [CStarRing.norm_star_mul_self, norm_zero, mul_eq_zero] at hm'
    have := norm_eq_zero.mp (hm'.elim id id)
    exact hR.2.2.2.2.2 x (congrArg op this)

lemma oma_full_inj {L : E → E → B}
    (hL : IsLeftCStarPairing (fun b x => l b x) L) (hf : IsFull L) : Function.Injective l := by
  have hk (b : B) (hb : l b = 0) : b = 0 := by
    have hv (x y : E) : b * L x y = 0 := by
      have h := hL.2.2.2.1 b x y
      change L (l b x) y = b * L x y at h
      rw [hb, LinearMap.zero_apply, oma_zero hL] at h
      exact h.symm
    have hs : (↑(Submodule.span ℂ {d | ∃ x y, L x y = d}) : Set B) ⊆ {d | b*d = 0} := by
      intro d hd
      change b*d = 0
      induction hd using Submodule.span_induction with
      | mem d hd => obtain ⟨x,y,rfl⟩ := hd; exact hv x y
      | zero => exact mul_zero _
      | add v w _ _ hv hw => rw [mul_add, hv, hw, add_zero]
      | smul c v _ hv => rw [mul_smul_comm, hv, smul_zero]
    have hc : IsClosed {d : B | b*d = 0} := isClosed_eq (continuous_const.mul continuous_id) continuous_const
    have hz : b * star b = 0 := closure_minimal hs hc (hf (star b))
    have hn := congrArg norm hz
    rw [CStarRing.norm_self_mul_star, norm_zero, mul_eq_zero] at hn
    exact norm_eq_zero.mp (hn.elim id id)
  intro a b h
  apply sub_eq_zero.mp
  apply hk
  rw [map_sub, h, sub_self]
end

section
variable {A B E : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {l : B →ₙₐ[ℂ] Module.End ℂ E} {r : Aᵐᵒᵖ →ₙₐ[ℂ] Module.End ℂ E} {R : E → E → A}

lemma oma_cs (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (hn : ∀ x, ‖x‖ = Real.sqrt ‖R x x‖) (x y : E) : ‖R x y‖ ≤ ‖x‖ * ‖y‖ := by
  let _ : PartialOrder Aᵐᵒᵖ := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing Aᵐᵒᵖ := CStarAlgebra.spectralOrderedRing _
  let _ : SMul Aᵐᵒᵖ E := ⟨fun a x => r a x⟩
  let _ : CStarModule Aᵐᵒᵖ E := {
    inner := fun x y => op (R x y)
    inner_add_right := fun {x y z} => hR.2.1 y z x
    inner_self_nonneg := fun {x} => by
      obtain ⟨d, hd⟩ := hR.2.2.2.2.1 x
      change op (R x x) = _ at hd
      rw [hd]; exact star_mul_self_nonneg _
    inner_self := fun {x} => ⟨hR.2.2.2.2.2 x, fun h => by subst x; exact oma_zero hR 0⟩
    inner_op_smul_right := fun {a x y} => hR.2.2.2.1 a y x
    inner_smul_right_complex := fun {c x y} => hR.2.2.1 c y x
    star_inner := fun x y => hR.1 y x
    norm_eq_sqrt_norm_inner_self := hn }
  exact CStarModule.norm_inner_le (A := Aᵐᵒᵖ) E (x := x) (y := y)

lemma oma_bound (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (hn : ∀ x, ‖x‖ = Real.sqrt ‖R x x‖)
    (hadj : ∀ b x y, R (l b x) y = R x (l (star b) y)) (b : B) (x : E) :
    ‖l b x‖ ≤ ‖b‖ * ‖x‖ := by
  have hs (y : E) : ‖y‖ ^ 2 = ‖R y y‖ := by rw [hn, Real.sq_sqrt (norm_nonneg _)]
  have ha (b : B) (u v : E) : op (R v (l b u)) = op (R (l (star b) v) u) := by
    rw [hadj, star_star]
  have h := oma_bound_sq hR ha b x
  change ‖R (l b x) (l b x)‖ ≤ ‖b‖ ^ 2 * ‖R x x‖ at h
  rw [← hs, ← hs] at h
  have hh : ‖l b x‖ ^ 2 ≤ (‖b‖ * ‖x‖) ^ 2 := by simpa only [mul_pow] using h
  nlinarith [norm_nonneg (l b x), mul_nonneg (norm_nonneg b) (norm_nonneg x)]

lemma oma_right_bound (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (hn : ∀ x, ‖x‖ = Real.sqrt ‖R x x‖) (a : Aᵐᵒᵖ) (x : E) : ‖r a x‖ ≤ ‖a‖ * ‖x‖ := by
  have hs (y : E) : ‖y‖ ^ 2 = ‖op (R y y)‖ := by rw [hn, Real.sq_sqrt (norm_nonneg _)]; rfl
  let p := fun x y => op (R y x)
  have ha : p (r a x) (r a x) = a * (p x x * star a) :=
    (hR.2.2.2.1 a x (r a x)).trans (congrArg (a * ·) (oma_second hR a x x))
  have hh : ‖r a x‖ ^ 2 ≤ (‖a‖ * ‖x‖) ^ 2 := calc
    _ = ‖a * (op (R x x) * star a)‖ := (hs _).trans (congrArg norm ha)
    _ ≤ ‖a‖ * (‖op (R x x)‖ * ‖star a‖) := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by rw [← hs, norm_star]; ring
  nlinarith [norm_nonneg (r a x), mul_nonneg (norm_nonneg a) (norm_nonneg x)]

lemma oma_rank (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (hn : ∀ x, ‖x‖ = Real.sqrt ‖R x x‖)
    (x y : E) : ∃ T : E →L[ℂ] E, ∀ z, T z = r (op (R y z)) x := by
  let T : E →ₗ[ℂ] E := {
    toFun := fun z => r (op (R y z)) x
    map_add' := fun z w => by
      change r (op (R y (z+w))) x = _
      have h : op (R y (z+w)) = op (R y z) + op (R y w) := hR.2.1 z w y
      rw [h, map_add, LinearMap.add_apply]
    map_smul' := fun c z => by
      change r (op (R y (c • z))) x = _
      have h : op (R y (c • z)) = c • op (R y z) := hR.2.2.1 c z y
      rw [h, map_smul, LinearMap.smul_apply]
      rfl }
  refine ⟨T.mkContinuous (‖y‖ * ‖x‖) ?_, fun _ => rfl⟩
  intro z
  change ‖r (op (R y z)) x‖ ≤ _
  calc
    _ ≤ ‖R y z‖ * ‖x‖ := oma_right_bound hR hn _ _
    _ ≤ (‖y‖ * ‖z‖) * ‖x‖ := mul_le_mul_of_nonneg_right (oma_cs hR hn y z) (norm_nonneg _)
    _ = _ := by ring

def oma_clm (l : B →ₙₐ[ℂ] Module.End ℂ E)
    (h : ∀ b x, ‖l b x‖ ≤ ‖b‖ * ‖x‖) : B →ₙₐ[ℂ] (E →L[ℂ] E) where
  toFun b := (l b).mkContinuous ‖b‖ (h b)
  map_zero' := by ext x; change l 0 x = 0; simp
  map_add' b c := by ext x; change l (b+c) x = l b x + l c x; rw [map_add, LinearMap.add_apply]
  map_mul' b c := by ext x; exact oma_apply_mul b c x
  map_smul' a b := by ext x; change l (a • b) x = a • l b x; rw [map_smul, LinearMap.smul_apply]

lemma oma_closed_span (f : B →ₙₐ[ℂ] (E →L[ℂ] E)) (hi : Isometry f)
    (L : E → E → B) (hx : ∀ x y z, f (L x y) z = r (op (R y z)) x) :
    HilbertModuleCompacts (fun a x => r a x) R =
      f '' closure (↑(Submodule.span ℂ {d | ∃ x y, L x y = d}) : Set B) := by
  let S : Set B := {d | ∃ x y, L x y = d}
  have he : f '' S = {T : E →L[ℂ] E | ∃ x y, ∀ z, T z = r (op (R y z)) x} := by
    ext T
    constructor
    · rintro ⟨_, ⟨x,y,rfl⟩, rfl⟩
      exact ⟨x,y,hx x y⟩
    · rintro ⟨x,y,h⟩
      exact ⟨L x y, ⟨x,y,rfl⟩, ContinuousLinearMap.ext (fun z => (hx x y z).trans (h z).symm)⟩
  rw [← hi.isClosedEmbedding.closure_image_eq]
  unfold HilbertModuleCompacts
  rw [← he]
  let g : B →ₗ[ℂ] (E →L[ℂ] E) := { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
  change closure (↑(Submodule.span ℂ (g '' S)) : Set (E →L[ℂ] E)) = _
  rw [← Submodule.map_span]
  rfl

lemma oma_equiv (hR : IsLeftCStarPairing (fun a x => r a x) (fun x y => op (R y x)))
    (hn : ∀ x, ‖x‖ = Real.sqrt ‖R x x‖)
    (hc : IsCorrespondenceAction (fun b x => l b x) (fun a x => r a x) R) :
    (∃ L, (IsLeftCStarPairing (fun b x => l b x) L ∧ Exchange (fun b x => l b x) (fun a x => r a x) L R) ∧ IsFull L) ↔
    Function.Injective l ∧ {T : E →L[ℂ] E | ∃ b, ∀ x, T x = l b x} =
      HilbertModuleCompacts (fun a x => r a x) R := by
  classical
  let hb := oma_bound hR hn hc.2.2
  let f := oma_clm l hb
  have hnorm (b : B) : ‖f b‖ ≤ ‖b‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) (hb b)
  have hrange : {T : E →L[ℂ] E | ∃ b, ∀ x, T x = l b x} = Set.range f := by
    ext T
    constructor
    · rintro ⟨b,h⟩
      exact ⟨b, ContinuousLinearMap.ext (fun x => (h x).symm)⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b, fun _ => rfl⟩
  have hinj (h : Function.Injective l) : Function.Injective f := by
    intro b c he
    apply h
    ext x
    exact congrArg (fun T : E →L[ℂ] E => T x) he
  rw [hrange]
  constructor
  · rintro ⟨L, ⟨hL,hx⟩, hfull⟩
    have hi := oma_full_inj hL hfull
    refine ⟨hi, ?_⟩
    rw [oma_closed_span f (oma_iso f hnorm (hinj hi)) L hx, hfull.closure_eq, Set.image_univ]
  · rintro ⟨hi, he⟩
    have hL (x y : E) : ∃ b, ∀ z, l b z = r (op (R y z)) x := by
      obtain ⟨T, hT⟩ := oma_rank hR hn x y
      have ht : T ∈ HilbertModuleCompacts (fun a x => r a x) R :=
        subset_closure (Submodule.subset_span ⟨x,y,hT⟩)
      rw [← he] at ht
      obtain ⟨b, rfl⟩ := ht
      exact ⟨b,hT⟩
    let L := fun x y => (hL x y).choose
    have hx (x y z : E) : l (L x y) z = r (op (R y z)) x := (hL x y).choose_spec z
    refine ⟨L, ⟨oma_construct hR hc.1 hc.2.2 hi L hx, hx⟩, ?_⟩
    rw [oma_closed_span f (oma_iso f hnorm (hinj hi)) L hx] at he
    intro b
    have ht : f b ∈ Set.range f := ⟨b,rfl⟩
    rw [he] at ht
    obtain ⟨c,hc',hcb⟩ := ht
    rwa [hinj hi hcb] at hc'
end

lemma oma_eucl : (let E := EuclideanSpace ℂ (Fin 2)
     let R : E → E → ℂ := inner ℂ
     ∃ (l : ℂ →ₙₐ[ℂ] Module.End ℂ E)
       (r : MulOpposite ℂ →ₙₐ[ℂ] Module.End ℂ E),
       let lb : ℂ → E → E := fun b x => l b x
       let ra : MulOpposite ℂ → E → E := fun a x => r a x
       (∀ (c : ℂ) (x : E), lb c x = c • x ∧ ra (op c) x = c • x) ∧
       IsLeftCStarPairing ra (fun x y => op (R y x)) ∧
       (∀ x : E, ‖x‖ = Real.sqrt ‖R x x‖) ∧
       IsCorrespondenceAction lb ra R ∧
       ¬ (∃ L : E → E → ℂ, Exchange lb ra L R)) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let l : ℂ →ₙₐ[ℂ] Module.End ℂ E := (Algebra.ofId ℂ (Module.End ℂ E)).toNonUnitalAlgHom
  let r : ℂᵐᵒᵖ →ₙₐ[ℂ] Module.End ℂ E :=
    l.comp (show ℂᵐᵒᵖ →ₙₐ[ℂ] ℂ from
      { toFun := unop
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => mul_comm _ _
        map_smul' := fun _ _ => rfl })
  refine ⟨l, r, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y; exact congrArg op (inner_conj_symm x y)
    · intro x y z; exact congrArg op (inner_add_right z x y)
    · intro c x y; exact congrArg op (inner_smul_right y x c)
    · intro c x y
      change op (inner ℂ y (unop c • x)) = op (inner ℂ y x * unop c)
      rw [inner_smul_right]
      exact congrArg op (mul_comm _ _)
    · intro x
      refine ⟨op (‖x‖ : ℂ), ?_⟩
      change op (inner ℂ x x) = op ((‖x‖ : ℂ) * star (‖x‖ : ℂ))
      rw [inner_self_eq_norm_sq_to_K]
      simp [pow_two]
    · intro x hx
      exact inner_self_eq_zero.mp (op_injective hx)
  · intro x
    rw [inner_self_eq_norm_sq_to_K]
    simp [Real.sqrt_sq (norm_nonneg x)]
  · refine ⟨?_, ?_, ?_⟩
    · intro b x a; exact smul_comm b a x
    · intro b; exact continuous_const.smul continuous_id
    · intro b x y
      change inner ℂ (b • x) y = inner ℂ x (star b • y)
      rw [inner_smul_left, inner_smul_right]
      rfl
  · rintro ⟨L, h⟩
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    have h01 : inner ℂ (e 0) (e 1) = 0 := by rw [OrthonormalBasis.inner_eq_ite]; simp
    have h00 : inner ℂ (e 0) (e 0) = 1 := by rw [OrthonormalBasis.inner_eq_ite]; simp
    have h1 := h (e 0) (e 0) (e 1)
    have h0 := h (e 0) (e 0) (e 0)
    change L (e 0) (e 0) • e 1 = inner ℂ (e 0) (e 1) • e 0 at h1
    change L (e 0) (e 0) • e 0 = inner ℂ (e 0) (e 0) • e 0 at h0
    rw [h01, zero_smul] at h1
    rw [(smul_eq_zero.mp h1).resolve_right (e.toBasis.ne_zero _), zero_smul, h00, one_smul] at h0
    exact e.toBasis.ne_zero 0 h0.symm
end OMA

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_178695.main := by
  refine ⟨?_, ?_, OMA.oma_eucl⟩
  · intro A B E _ _ _ _ l r L R
    dsimp only
    intro hL hR h
    have hx : ∀ x y z, l (L x y) z = r (op (R y z)) x := h
    have hy (x y z : E) : r (op (R y x)) z = l (L z y) x := (hx z y x).symm
    refine ⟨fun b x a => OMA.oma_comm hL hR hx b (op a) x, fun x => congrArg Real.sqrt ?_⟩
    exact le_antisymm (OMA.oma_norm_one hL hR hx x) (OMA.oma_norm_one hR hL hy x)
  · intro A B E _ _ _ _ _ l r R
    dsimp only
    intro hR hn
    constructor
    · rintro L ⟨hL,hx⟩
      have hy (x y z : E) : r (op (R y x)) z = l (L z y) x := (hx z y x).symm
      have hadj (b : B) (x y : E) : R (l b x) y = R x (l (star b) y) := by
        have h := congrArg unop (OMA.oma_cross hR hL hy (star b) y x)
        change R x (l (star b) y) = R (l (star (star b)) x) y at h
        simpa only [star_star] using h.symm
      exact ⟨fun b x a => OMA.oma_comm hL hR hx b (op a) x,
        fun b => ((l b).mkContinuous _ (OMA.oma_bound hR hn hadj b)).continuous, hadj⟩
    · intro hc
      exact and_congr_right (fun _ => OMA.oma_equiv hR hn hc)
