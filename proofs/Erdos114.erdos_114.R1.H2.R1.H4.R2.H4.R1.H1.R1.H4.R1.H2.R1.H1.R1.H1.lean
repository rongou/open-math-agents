import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @chaselario
/-
Lift (t, 1) through the polynomial map (t,y) ↦ (t, q_t(y)), where q_t
scales the roots of q by t. This includes t = 0, so the branch based at 1
has no monodromy issue. Properness follows from factorization and the
Jacobian is invertible over the disk because critical values have norm one.
Differentiating the unscaled equation rules out zeros of g - t g′; take
the continuous square root on the disk and prove it is analytic.
-/

open Polynomial Complex MeasureTheory Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace ScaledInverse

private def family (q : ℂ[X]) (z : ℂ × ℂ) := (z.1, (q.scaleRoots z.1).eval z.2)

private lemma smooth_family (q : ℂ[X]) : ContDiff ℂ 1 (family q) := by
  have he : family q = fun z : ℂ × ℂ => (z.1,
      ∑ i ∈ Finset.range (q.natDegree+1), q.coeff i * z.1 ^ (q.natDegree-i) * z.2 ^ i) := by
    funext z
    simp only [family, ← coeff_scaleRoots]
    rw [← eval_eq_sum_range' (show (q.scaleRoots z.1).natDegree < q.natDegree+1 by
      rw [natDegree_scaleRoots]; omega)]
  rw [he]
  fun_prop

private lemma prod_gt {B : ℝ} (hb : 1 ≤ B) (y : ℂ) (m : Multiset ℂ)
    (h : ∀ r ∈ m, B < ‖y-r‖) : m = 0 ∨ B < ‖(m.map (fun r => y-r)).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a m ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hm : 1 ≤ ‖(m.map (fun r => y-r)).prod‖ := by
      rcases ih (fun r hr => h r (Multiset.mem_cons_of_mem hr)) with h0 | ht
      · simp [h0]
      · exact hb.trans ht.le
    right
    rw [Multiset.map_cons, Multiset.prod_cons,norm_mul]
    exact ha.trans_le (le_mul_of_one_le_right (norm_nonneg _) hm)

/-- Bounded parameters and values imply a uniform bound on the variable:
the roots in the fiber over value zero move linearly in the parameter. -/
private lemma proper_family {q : ℂ[X]} (hm : q.Monic) (hd : 0 < q.natDegree) :
    IsProperMap (family q) := by
  classical
  have hcont := (smooth_family q).continuous
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, ?_⟩
  intro K hK
  obtain ⟨B₀,hB₀⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨C₀,hC₀⟩ := q.roots.toFinset.finite_toSet.isCompact.exists_bound_of_continuousOn
    (f := id) continuousOn_id
  let B := max 1 B₀
  let C₀' := max 0 C₀
  have hb : 1 ≤ B := le_max_left _ _
  have hb' : 0 ≤ B := zero_le_one.trans hb
  have hc : 0 ≤ C₀' := le_max_left _ _
  refine isCompact_iff_isClosed_bounded.mpr ⟨hK.isClosed.preimage hcont,
    (isBounded_iff_forall_norm_le).mpr ⟨B+B*C₀',?_⟩⟩
  rintro ⟨t,y⟩ ht
  have hpair : ‖family q (t,y)‖ ≤ B := (hB₀ _ ht).trans (le_max_right _ _)
  rw [Prod.norm_def] at hpair
  have ht' : ‖t‖ ≤ B := (max_le_iff.mp hpair).1
  have hy : ‖(q.scaleRoots t).eval y‖ ≤ B := (max_le_iff.mp hpair).2
  rw [Prod.norm_def]
  refine max_le (ht'.trans (le_add_of_nonneg_right (mul_nonneg hb' hc))) ?_
  change ‖y‖ ≤ _
  by_contra! h
  have hbnd : ∀ a ∈ (q.scaleRoots t).roots, ‖a‖ ≤ B*C₀' := by
    intro a ha
    by_cases ht0 : t = 0
    · have hz := (mem_roots ((monic_scaleRoots_iff t).mpr hm).ne_zero).mp ha
      have hpow : a ^ q.natDegree = 0 := by
        simpa [ht0, hm.leadingCoeff, Polynomial.IsRoot] using hz
      rw [eq_zero_of_pow_eq_zero hpow,norm_zero]
      exact mul_nonneg hb' hc
    rw [roots_scaleRoots q (isUnit_iff_ne_zero.mpr ht0)] at ha
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp ha
    rw [norm_mul]
    exact mul_le_mul ht' ((hC₀ _ (Multiset.mem_toFinset.mpr hr)).trans
       (le_max_right _ _)) (norm_nonneg _) hb'
  have hgt : ∀ a ∈ (q.scaleRoots t).roots, B < ‖y-a‖ := by
    intro a ha
    linarith [norm_sub_norm_le y a, hbnd a ha]
  rcases prod_gt hb y _ hgt with h0 | h1
  · have he := (IsAlgClosed.splits (q.scaleRoots t)).natDegree_eq_card_roots
    rw [natDegree_scaleRoots,h0,Multiset.card_zero] at he
    exact hd.ne' he
  · rw [← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic
      ((monic_scaleRoots_iff t).mpr hm)] at h1
    exact (not_lt.mpr hy) h1

/-- Every scaled root above 1 is simple in the open unit disk. -/
private lemma vertical {q : ℂ[X]} (hm : q.Monic) (hd : 0 < q.natDegree)
    (hu : ∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1)
    {t y : ℂ} (ht : ‖t‖ < 1) (hy : (q.scaleRoots t).eval y = 1) :
    (q.scaleRoots t).derivative.eval y ≠ 0 := by
  by_cases h : t = 0
  · subst t
    rw [scaleRoots_zero, hm.leadingCoeff, one_smul] at hy ⊢
    have hy0 : y ≠ 0 := by
      intro h
      simp [h,zero_pow hd.ne'] at hy
    simp [derivative_X_pow,hd.ne',hy0]
  let x := y / t
  have he : t * x = y := mul_div_cancel₀ y h
  have hv : t ^ q.natDegree * q.eval x = 1 := by
    rw [← scaleRoots_eval_mul,he,hy]
  have hn : q.derivative.eval x ≠ 0 := by
    intro hx
    have h' := congrArg norm hv
    rw [norm_mul, norm_pow, hu x hx, mul_one,norm_one] at h'
    exact (pow_lt_one₀ (norm_nonneg t) ht hd.ne').ne h'
  have hd₁ := ((q.scaleRoots t).hasDerivAt (t*x)).comp x
    ((hasDerivAt_id' x).const_mul t)
  have hd₂ := (q.hasDerivAt x).const_mul (t ^ q.natDegree)
  have he' : (fun z => (q.scaleRoots t).eval (t*z)) = fun z => t ^ q.natDegree * q.eval z :=
    funext (fun z => scaleRoots_eval_mul q z t)
  have h' := hd₁.unique (he'.symm ▸ hd₂)
  rw [he] at h'
  intro h0
  rw [h0,zero_mul] at h'
  exact (mul_ne_zero (pow_ne_zero _ h) hn) h'.symm

private lemma regular_family {q : ℂ[X]} (hm : q.Monic) (hd : 0 < q.natDegree)
    (hu : ∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1)
    (a : ℂ × ℂ) (ht : ‖a.1‖ < 1) (hy : (q.scaleRoots a.1).eval a.2 = 1) :
    ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      HasStrictFDerivAt (family q) (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) a := by
  let L := fderiv ℂ (family q) a
  have hl : HasStrictFDerivAt (family q) L a :=
    (smooth_family q).contDiffAt.hasStrictFDerivAt (by norm_num)
  have hf : (ContinuousLinearMap.fst ℂ ℂ ℂ).comp L = ContinuousLinearMap.fst ℂ ℂ ℂ :=
    ((hasFDerivAt_fst (𝕜 := ℂ) (p := family q a)).comp a hl.hasFDerivAt).unique
      (hasFDerivAt_fst (p := a))
  have hv : L (0,1) = (0,(q.scaleRoots a.1).derivative.eval a.2) := by
    have hline := (hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2)
    exact (HasFDerivAt.comp_hasDerivAt (l := family q) (l' := L) a.2 hl.hasFDerivAt hline).unique
      ((hasDerivAt_const a.2 a.1).prodMk ((q.scaleRoots a.1).hasDerivAt a.2))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    have h1 : z.1 = 0 := calc
      z.1 = (L z).1 := (congrArg (fun M : (ℂ × ℂ) →L[ℂ] ℂ => M z) hf).symm
      _ = 0 := by rw [hz];rfl
    have h2 : z = z.2 • ((0,1) : ℂ × ℂ) := by ext <;> simp [h1]
    rw [h2, map_smul, hv] at hz
    have h3 : z.2 * (q.scaleRoots a.1).derivative.eval a.2 = 0 := congrArg Prod.snd hz
    exact Prod.ext h1 ((mul_eq_zero.mp h3).resolve_right (vertical hm hd hu ht hy))
  have hinj : Function.Injective L.toLinearMap := hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)), hl⟩

private abbrev D := ball (0 : ℂ) 1

private lemma disk_connected : IsSimplyConnected D := by
  have : ContractibleSpace D := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩
  exact (inferInstance : SimplyConnectedSpace D)

/-- Lift the horizontal disk t ↦ (t,1) through the family, starting at (0,1).
The vertical derivative is nonzero above the entire disk, so a continuous
lift is automatically holomorphic. -/
private lemma analytic_branch {q : ℂ[X]} (hm : q.Monic) (hd : 0 < q.natDegree)
    (hu : ∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g D ∧
      ∀ t ∈ D, (q.scaleRoots t).eval (g t) = 1 := by
  classical
  let S := D ×ˢ ({1} : Set ℂ)
  have hcov : IsCoveringMapOn (family q) S := by
    refine (proper_family hm hd).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_ ?_
    · rintro ⟨t,w⟩ _
      have hw : q.scaleRoots t - C w ≠ 0 :=
        ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_sub_C, natDegree_scaleRoots]; exact hd)
      refine ((finite_setOfPred_isRoot hw).image (fun y => (t,y))).subset ?_
      rintro ⟨s,y⟩ he
      change (s, (q.scaleRoots s).eval y) = (t,w) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨y, by simp [Polynomial.IsRoot], rfl⟩
    · intro a ha
      obtain ⟨e,he⟩ := regular_family hm hd hu a
        (by simpa using (show a.1 ∈ ball (0:ℂ) 1 from ha.1)) ha.2
      exact ⟨_, he.mem_toOpenPartialHomeomorph_source, by simp⟩
  let j : C(D, ℂ × ℂ) := ⟨fun t => (t.val,1), continuous_subtype_val.prodMk continuous_const⟩
  have : SimplyConnectedSpace D := disk_connected.simplyConnectedSpace
  have : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  let t₀ : D := ⟨0,by simp [D]⟩
  have he : family q (0,1) = j t₀ := by simp [family,hm.leadingCoeff,j,t₀]
  obtain ⟨G,⟨hg0,hg⟩,_⟩ := hcov.existsUnique_continuousMap_lifts j he
    (fun t => ⟨t.property,rfl⟩)
  let g : ℂ → ℂ := fun t => if ht : t ∈ D then (G ⟨t,ht⟩).2 else 0
  have hval (t : D) : g t = (G t).2 := by simp only [g,dif_pos t.property]
  have hg1 (t : D) : (G t).1 = t.val := congrArg Prod.fst (congrFun hg t)
  have h0 : g 0 = 1 := (hval t₀).trans (congrArg Prod.snd hg0)
  have hroot (t : ℂ) (ht : t ∈ D) : (q.scaleRoots t).eval (g t) = 1 := by
    let z : D := ⟨t,ht⟩
    have hh : (q.scaleRoots (G z).1).eval (G z).2 = 1 := congrArg Prod.snd (congrFun hg z)
    rw [hg1, ← hval] at hh
    exact hh
  have hc : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (G.continuous.snd).congr (fun t => (hval t).symm)
  refine ⟨g,h0,DifferentiableOn.analyticOnNhd ?_ isOpen_ball,hroot⟩
  intro t ht
  let k := fun x : ℂ => (x,g x)
  obtain ⟨e,he⟩ := regular_family hm hd hu (k t)
    (by simpa [D,k] using ht) (hroot t ht)
  have hkc : ContinuousAt k t := continuousAt_id.prodMk
    (hc.continuousAt (isOpen_ball.mem_nhds ht))
  have hcomp : family q ∘ k =ᶠ[𝓝 t] fun x => (x,1) := by
    filter_upwards [isOpen_ball.mem_nhds ht] with x hx
    exact Prod.ext rfl (hroot x hx)
  have hder := he.hasFDerivAt.of_comp_of_leftInverse hkc
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (1:ℂ))).hasFDerivAt
    hcomp (f'symm := e.symm.toContinuousLinearMap) e.left_inv
  exact hder.differentiableAt.snd.differentiableWithinAt

/-- Away from zero the defining equation reads tⁿ q(g(t)/t) = 1.
If g - t g' vanished, the derivative of g(t)/t would vanish and the
nonzero derivative of tⁿ could not be cancelled. -/
private lemma nonvanishing {q : ℂ[X]} (hd : 0 < q.natDegree) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g D) (h0 : g 0 = 1)
    (he : ∀ t ∈ D, (q.scaleRoots t).eval (g t) = 1) :
    ∀ t ∈ D, g t - t * deriv g t ≠ 0 := by
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0,h0]
  let w := fun x => g x / x
  have hinv (x : ℂ) (hx : x ∈ D) (hx0 : x ≠ 0) :
      x ^ q.natDegree * q.eval (w x) = 1 := by
    rw [← scaleRoots_eval_mul, show x * w x = g x from mul_div_cancel₀ _ hx0, he x hx]
  have hq : q.eval (w t) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv t ht ht0)
  intro hz
  have hw : HasDerivAt w 0 t := by
    have h := (hg t ht).differentiableAt.hasDerivAt.div (hasDerivAt_id' t) ht0
    rw [mul_one, mul_comm (deriv g t), ← sub_eq_zero.mp hz, sub_self, zero_div] at h
    exact h
  have hder := ((hasDerivAt_id' t).pow q.natDegree).mul
    ((q.hasDerivAt (w t)).comp t hw)
  have hc : (fun x => x ^ q.natDegree * (q.eval ∘ w) x) =ᶠ[𝓝 t] fun _ => (1:ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds ht, eventually_ne_nhds ht0] with x hx hx0
    exact hinv x hx hx0
  have heq := hder.unique ((hasDerivAt_const t (1:ℂ)).congr_of_eventuallyEq hc)
  have hn : (q.natDegree : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [Function.comp_apply,hn,ht0,hq] at heq

private lemma analytic_sqrt {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (hf0 : f 0 = 1)
    (hne : ∀ z ∈ D, f z ≠ 0) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H D ∧ ∀ z ∈ D, H z ^ 2 = f z := by
  have hn : 0 ∉ f '' D := by
    rintro ⟨z,hz,h⟩
    exact hne z hz h
  obtain ⟨h,hc,hh⟩ := Complex.exists_continuousOn_pow_eq disk_connected isOpen_ball
    hf.continuousOn hn (n := 2) (by norm_num)
  have ha : AnalyticOnNhd ℂ h D := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
    intro z hz
    have h0 : h z ≠ 0 := fun e => hne z hz (by rw [← hh, e]; norm_num)
    have hpow := (hasDerivAt_id' (h z)).pow 2
    have hcomp : (fun x : ℂ => x ^ 2) ∘ h =ᶠ[𝓝 z] f := Eventually.of_forall hh
    have hd := HasDerivAt.of_comp_left (hc.continuousAt (isOpen_ball.mem_nhds hz))
      hpow (hf z hz).differentiableAt.hasDerivAt (by simp [h0]) hcomp
    exact hd.differentiableAt.differentiableWithinAt
  refine ⟨fun t => h 0 * h t, ?_, analyticOnNhd_const.mul ha, ?_⟩
  · exact (pow_two (h 0)).symm.trans ((hh 0).trans hf0)
  · intro t _
    rw [mul_pow, hh, hh, hf0, one_mul]

end ScaledInverse

open ScaledInverse

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro n hn q hm hd hu
  have hn' : 0 < q.natDegree := by omega
  obtain ⟨g,h0,hg,he⟩ := analytic_branch hm hn' hu
  have ha : AnalyticOnNhd ℂ (fun t => g t - t * deriv g t) D :=
    hg.sub (analyticOnNhd_id.mul hg.deriv)
  obtain ⟨H,hH0,hH,hHsq⟩ := analytic_sqrt ha (by simp [h0])
    (nonvanishing hn' hg h0 he)
  exact ⟨g,H,h0,hg,he,hH0,hH,hHsq⟩

end
