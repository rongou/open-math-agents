import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @chaselario
/-
To bound the mass on the exceptional arcs, it suffices that monic degree-n
lemniscates have uniformly bounded length. We prove the elementary bound
24 n² directly: each regular point has a local Lipschitz projection chart,
and every horizontal or vertical line meets the curve at most 2n times.
Counting chart multiplicities in a disk gives a bound linear in its radius.
This also controls the unit-circle arcs around the finite exceptional set.
The resulting power of 1 - r² is 1 - 1/n, strictly positive for n ≥ 2.
-/

open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section

namespace ArcMass

/-- The polarized difference quotient is continuous even on the diagonal. -/
private lemma secant (p : ℂ[X]) : ∃ Q : ℂ × ℂ → ℂ, Continuous Q ∧
    (∀ x y, p.eval x - p.eval y = Q (x,y) * (x-y)) ∧
    ∀ x, Q (x,x) = p.derivative.eval x := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨fun _ => 0, continuous_const, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨P,cp,ep,dp⟩ := hp
    obtain ⟨Q,cq,eq,dq⟩ := hq
    refine ⟨P + Q,cp.add cq,?_,?_⟩
    · intro x y
      simp only [eval_add, Pi.add_apply]
      linear_combination ep x y + eq x y
    · simp [dp,dq]
  | monomial n a ih =>
    obtain ⟨P,cp,ep,dp⟩ := ih
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = q at ep dp ⊢
    refine ⟨fun z => P z * z.1 + q.eval z.2, ?_, ?_, ?_⟩
    · exact (cp.mul continuous_fst).add (q.continuous.comp continuous_snd)
    · intro x y
      rw [eval_mul, eval_mul, eval_X, eval_X]
      linear_combination x * ep x y
    · intro x
      simp [derivative_mul,dp]

private lemma unit_prod {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, h]
  norm_num

/-- At a regular point the two coefficients of the real secant equation do not
vanish simultaneously. Use the larger one to choose a projection chart. -/
private lemma local_chart (p : ℂ[X]) (z : ℂ) (hz : ‖p.eval z‖ = 1)
    (hd : p.derivative.eval z ≠ 0) :
    ∃ u : Set ℂ, IsOpen u ∧ z ∈ u ∧
    ((∀ x ∈ u, ∀ y ∈ u, ‖p.eval x‖ = 1 → ‖p.eval y‖ = 1 →
        dist x y ≤ 3 * dist x.re y.re) ∨
     (∀ x ∈ u, ∀ y ∈ u, ‖p.eval x‖ = 1 → ‖p.eval y‖ = 1 →
        dist x y ≤ 3 * dist x.im y.im)) := by
  obtain ⟨Q,hQ,he,hdiag⟩ := secant p
  let A := fun t : ℂ × ℂ => Q t * conj (p.eval t.1)
  let B := fun t : ℂ × ℂ => conj (Q t) * p.eval t.2
  let C₁ := fun t => A t + B t
  let C₂ := fun t => (A t - B t) * I
  have hA : Continuous A := hQ.mul (p.continuous.comp continuous_fst).star
  have hB : Continuous B := hQ.star.mul (p.continuous.comp continuous_snd)
  have hc₁ : Continuous C₁ := hA.add hB
  have hc₂ : Continuous C₂ := (hA.sub hB).mul continuous_const
  have ha : 0 < ‖C₁ (z,z)‖ + ‖C₂ (z,z)‖ := by
    by_contra! h
    have h1 : A (z,z) + B (z,z) = 0 := norm_eq_zero.mp
      (le_antisymm (by change ‖C₁ (z,z)‖ ≤ 0; linarith [norm_nonneg (C₂ (z,z))]) (norm_nonneg _))
    have h2 : A (z,z) - B (z,z) = 0 := (mul_eq_zero.mp (norm_eq_zero.mp
      (show ‖C₂ (z,z)‖ = 0 by linarith [norm_nonneg (C₁ (z,z)),norm_nonneg (C₂ (z,z))]))).resolve_right I_ne_zero
    have h3 : A (z,z) = 0 := by linear_combination h1 / 2 + h2 / 2
    have hn : p.eval z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    exact (mul_ne_zero (show Q (z,z) ≠ 0 by rw [hdiag]; exact hd) (show conj (p.eval z) ≠ 0 by simp [hn])) h3
  have hsec (x y : ℂ) (hx : ‖p.eval x‖ = 1) (hy : ‖p.eval y‖ = 1) :
      ‖C₁ (x,y)‖ * |x.re-y.re| = ‖C₂ (x,y)‖ * |x.im-y.im| := by
    have h : A (x,y) * (x-y) + B (x,y) * conj (x-y) = 0 := by
      calc
        _ = (p.eval x - p.eval y) * conj (p.eval x) +
            conj (p.eval x - p.eval y) * p.eval y := by
              rw [he, map_mul]; unfold A B; ring
        _ = 0 := by rw [map_sub]; linear_combination unit_prod hx - unit_prod hy
    have heq : C₁ (x,y) * ↑(x.re-y.re) = -(C₂ (x,y) * ↑(x.im-y.im)) := by
      have hxy : x-y = ↑(x.re-y.re) + ↑(x.im-y.im)*I := (Complex.re_add_im (x-y)).symm
      rw [hxy, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I] at h
      unfold C₁ C₂
      linear_combination h
    simpa only [norm_mul, norm_neg, norm_real, Real.norm_eq_abs] using congrArg norm heq
  have hsub (v : Set (ℂ × ℂ)) (hv : v ∈ 𝓝 (z,z)) :
      ∃ u : Set ℂ, IsOpen u ∧ z ∈ u ∧ ∀ x ∈ u, ∀ y ∈ u, (x,y) ∈ v := by
    obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp hv
    obtain ⟨u,hu,ho,hz⟩ := _root_.mem_nhds_iff.mp (inter_mem hs ht)
    exact ⟨u,ho,hz,fun x hx y hy => h ⟨(hu hx).1,(hu hy).2⟩⟩
  rcases le_total ‖C₁ (z,z)‖ ‖C₂ (z,z)‖ with h|h
  · obtain ⟨u,ho,hu,hv⟩ := hsub {t | ‖C₁ t‖ < 2 * ‖C₂ t‖}
      ((isOpen_lt hc₁.norm (continuous_const.mul hc₂.norm)).mem_nhds (by change ‖C₁ (z,z)‖ < 2 * ‖C₂ (z,z)‖; linarith))
    refine ⟨u,ho,hu,Or.inl ?_⟩
    intro x hx y hy px py
    have hh : ‖C₁ (x,y)‖ < 2 * ‖C₂ (x,y)‖ := hv x hx y hy
    have ht : |x.im-y.im| ≤ 2 * |x.re-y.re| := by
      apply le_of_mul_le_mul_left _ (show 0 < ‖C₂ (x,y)‖ by linarith [norm_nonneg (C₁ (x,y))])
      rw [← hsec x y px py]
      nlinarith [mul_le_mul_of_nonneg_right hh.le (abs_nonneg (x.re-y.re))]
    rw [dist_eq_norm, Real.dist_eq]
    exact (norm_le_abs_re_add_abs_im _).trans (by rw [sub_re,sub_im];linarith)
  · obtain ⟨u,ho,hu,hv⟩ := hsub {t | ‖C₂ t‖ < 2 * ‖C₁ t‖}
      ((isOpen_lt hc₂.norm (continuous_const.mul hc₁.norm)).mem_nhds (by change ‖C₂ (z,z)‖ < 2 * ‖C₁ (z,z)‖; linarith))
    refine ⟨u,ho,hu,Or.inr ?_⟩
    intro x hx y hy px py
    have hh : ‖C₂ (x,y)‖ < 2 * ‖C₁ (x,y)‖ := hv x hx y hy
    have ht : |x.re-y.re| ≤ 2 * |x.im-y.im| := by
      apply le_of_mul_le_mul_left _ (show 0 < ‖C₁ (x,y)‖ by linarith [norm_nonneg (C₂ (x,y))])
      rw [hsec x y px py]
      nlinarith [mul_le_mul_of_nonneg_right hh.le (abs_nonneg (x.im-y.im))]
    rw [dist_eq_norm, Real.dist_eq]
    exact (norm_le_abs_re_add_abs_im _).trans (by rw [sub_re,sub_im];linarith)

/-- On any real affine line, the defining equation is a nonzero polynomial
of degree twice the degree of p. -/
private lemma line_bound {p : ℂ[X]} (hd : 0 < p.natDegree) {u : ℂ} (hu : u ≠ 0) (c : ℂ) :
    ∃ K : Finset ℂ, K.card ≤ 2 * p.natDegree ∧
      ∀ s : ℝ, ‖p.eval (u * (s:ℂ) + c)‖ = 1 → u * (s:ℂ) + c ∈ K := by
  classical
  let q := p.comp (C u * X + C c)
  let w := q * q.map (starRingEnd ℂ) - C 1
  have hq : q.natDegree = p.natDegree := by
    simp [q, natDegree_comp, natDegree_add_C, natDegree_C_mul hu]
  have hw : w.natDegree = 2 * p.natDegree := by
    rw [show w = q * q.map (starRingEnd ℂ) - C 1 from rfl, natDegree_sub_C,
        natDegree_mul (ne_zero_of_natDegree_gt (n := 0) (by omega)) (ne_zero_of_natDegree_gt (n := 0)
          (by rw [natDegree_map]; omega)), natDegree_map, hq, two_mul]
  have hw0 : w ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  refine ⟨w.roots.toFinset.image (fun x => u*x+c),
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' w).trans hw.le)), ?_⟩
  intro s hs
  refine Finset.mem_image.mpr ⟨(s:ℂ), Multiset.mem_toFinset.mpr ((mem_roots hw0).mpr ?_), rfl⟩
  have he : (q.map (starRingEnd ℂ)).eval (s:ℂ) = conj (q.eval (s:ℂ)) := by
    simpa using (Polynomial.eval_map_apply (p := q) (starRingEnd ℂ) (s:ℂ))
  have hq1 : ‖q.eval (s:ℂ)‖ = 1 := by simpa [q, eval_comp] using hs
  rw [Polynomial.IsRoot, show w = q * q.map (starRingEnd ℂ) - C 1 from rfl,
    eval_sub, eval_mul, he, unit_prod hq1, eval_C, sub_self]

private lemma cross_bound {p : ℂ[X]} (hd : 0 < p.natDegree) (c : ℂ) (s : ℝ) :
    ∃ K : Finset ℂ, K.card ≤ 4 * p.natDegree ∧
      ∀ z : ℂ, ‖p.eval z‖ = 1 → z.re - c.re = s ∨ z.im - c.im = s → z ∈ K := by
  classical
  obtain ⟨V,hV,v⟩ := line_bound hd I_ne_zero ((s+c.re : ℝ) : ℂ)
  obtain ⟨H,hH,h⟩ := line_bound hd one_ne_zero (I * ((s+c.im : ℝ) : ℂ))
  refine ⟨V ∪ H, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  intro z hz ht
  rcases ht with hx | hy
  · have he : I * (z.im : ℂ) + ((s+c.re : ℝ) : ℂ) = z := by
      apply Complex.ext <;> simp
      linarith
    exact Finset.mem_union.mpr (Or.inl (he ▸ v z.im (by rw [he]; exact hz)))
  · have he : 1 * (z.re : ℂ) + I * ((s+c.im : ℝ) : ℂ) = z := by
      apply Complex.ext <;> simp
      linarith
    exact Finset.mem_union.mpr (Or.inr (he ▸ h z.re (by rw [he]; exact hz)))

private lemma chart_measure {S : Set ℂ} {f : ℂ → ℝ} (hm : MeasurableSet S)
    (hc : Continuous f) (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 3 * dist (f x) (f y)) :
    MeasurableSet (f '' S) ∧ μH[1] S ≤ 3 * volume (f '' S) := by
  have hi : InjOn f S := by
    intro x hx y hy hxy
    have h' := h x hx y hy
    rw [hxy,dist_self,mul_zero] at h'
    exact dist_le_zero.mp h'
  refine ⟨hm.image_of_continuousOn_injOn hc.continuousOn hi, ?_⟩
  let g := Function.invFunOn f S
  have hg : LeftInvOn g f S := hi.leftInvOn_invFunOn
  have hl : LipschitzOnWith 3 g (f '' S) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg hx, hg hy]
    simpa using h x hx y hy
  have hu : S ⊆ g '' (f '' S) := fun x hx => ⟨f x, ⟨x,hx,rfl⟩, hg hx⟩
  apply (measure_mono hu).trans
  simpa [hausdorffMeasure_real] using hl.hausdorffMeasure_image_le (d := 1) (by norm_num)

/-- Multiplicity of the projection intervals of disjoint chart pieces. -/
private lemma overlap {p : ℂ[X]} (hd : 0 < p.natDegree) (c : ℂ)
    (S : ℕ → Set ℂ) (f : ℕ → ℂ → ℝ) (hdj : Pairwise (Function.onFun Disjoint S))
    (hp : ∀ i, ∀ z ∈ S i, ‖p.eval z‖ = 1)
    (hf : ∀ i z, z.re - c.re = f i z ∨ z.im - c.im = f i z)
    (J : Finset ℕ) (t : ℝ) :
    ∑ i ∈ J, (f i '' S i).indicator (1 : ℝ → ℝ≥0∞) t ≤ ↑(4 * p.natDegree) := by
  classical
  obtain ⟨K,hK,h⟩ := cross_bound hd c t
  let A := J.filter (fun i => t ∈ f i '' S i)
  have hx : ∀ i : A, ∃ z ∈ S i, f i z = t := fun i => (Finset.mem_filter.mp i.property).2
  choose g hg he using hx
  let G : A → K := fun i => ⟨g i, h _ (hp i _ (hg i)) (by rw [← he i]; exact hf i _)⟩
  have hi : Function.Injective G := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have h' : g i = g j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdj hne) (hg i) (h' ▸ hg j)
  have hcard : A.card ≤ 4 * p.natDegree := (Finset.card_le_card_of_injective hi).trans hK
  have hsum : ∑ i ∈ J, (f i '' S i).indicator (1 : ℝ → ℝ≥0∞) t = ↑A.card := by
    simp only [Set.indicator, Pi.one_apply, Finset.sum_boole, A]
  rw [hsum]
  exact_mod_cast hcard

private lemma chart_sum {p : ℂ[X]} (hd : 0 < p.natDegree) (c : ℂ) (r : ℝ)
    (S : ℕ → Set ℂ) (f : ℕ → ℂ → ℝ) (hdj : Pairwise (Function.onFun Disjoint S))
    (hm : ∀ i, MeasurableSet (S i)) (hc : ∀ i, Continuous (f i))
    (hp : ∀ i, ∀ z ∈ S i, ‖p.eval z‖ = 1)
    (hf : ∀ i z, z.re - c.re = f i z ∨ z.im - c.im = f i z)
    (hb : ∀ i, ∀ z ∈ S i, dist z c ≤ r)
    (hl : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist x y ≤ 3 * dist (f i x) (f i y)) :
    μH[1] (⋃ i, S i) ≤ 3 * (↑(4 * p.natDegree) * ENNReal.ofReal (2*r)) := by
  classical
  have hmc (i : ℕ) := chart_measure (hm i) (hc i) (hl i)
  apply (measure_iUnion_le S).trans
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun J => ?_
  refine (Finset.sum_le_sum (fun i _ => (hmc i).2)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_right
  let V := fun i => f i '' S i
  let I₀ := Icc (-r) r
  have hsub : ∀ i, V i ⊆ I₀ := by
    rintro i _ ⟨z,hz,rfl⟩
    have hd' := hb i z hz
    rw [dist_eq_norm] at hd'
    apply abs_le.mp
    rcases hf i z with h|h
    · rw [← h]; exact (abs_re_le_norm (z-c)).trans hd'
    · rw [← h]; exact (abs_im_le_norm (z-c)).trans hd'
  have hi (i : ℕ) : volume (V i) = ∫⁻ t, (V i).indicator (1 : ℝ → ℝ≥0∞) t :=
    (lintegral_indicator_one (hmc i).1).symm
  change ∑ i ∈ J, volume (V i) ≤ _
  simp_rw [hi]
  rw [← lintegral_finsetSum J (fun i _ => measurable_one.indicator (hmc i).1)]
  calc
    _ ≤ ∫⁻ t, I₀.indicator (fun _ => (↑(4 * p.natDegree) : ℝ≥0∞)) t := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ I₀
      · rw [indicator_of_mem ht]
        exact overlap hd c S f hdj hp hf J t
      · rw [indicator_of_notMem ht]
        exact le_of_eq (Finset.sum_eq_zero fun i _ =>
          indicator_of_notMem (fun h => ht (hsub i h)) _)
    _ = _ := by
      rw [lintegral_indicator (show MeasurableSet I₀ from measurableSet_Icc),
        setLIntegral_const, Real.volume_Icc, show r - -r = 2*r by ring]

/-- Uniform linear length bound inside a disk. Remove the finitely many
critical points and cover the rest by disjoint pieces of secant charts. -/
private lemma disk_length {p : ℂ[X]} (hd : 0 < p.natDegree) (c : ℂ) {r : ℝ} (_hr : 0 ≤ r) :
    μH[1] (Erdos114.lemniscate p ∩ closedBall c r) ≤
      ENNReal.ofReal (24 * (p.natDegree : ℝ) * r) := by
  classical
  let T := Erdos114.lemniscate p ∩ closedBall c r
  let Z := {x | p.derivative.IsRoot x}
  let A := T \ Z
  have hz : Z.Finite := finite_setOfPred_isRoot (derivative_ne_zero.mpr hd.ne')
  let _ := Measure.nullSingletonClass_hausdorff ℂ (d := 1) (by norm_num)
  have hle : μH[1] T ≤ μH[1] A := by
    have ht : T ⊆ A ∪ Z := fun x hx => or_iff_not_imp_right.mpr (fun h => ⟨hx,h⟩)
    exact (measure_mono ht).trans ((measure_union_le _ _).trans (by rw [hz.measure_zero,add_zero]))
  apply hle.trans
  by_cases h : A.Nonempty
  case neg => rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]; exact bot_le
  have hA : MeasurableSet A :=
    (((isClosed_eq p.continuous.norm continuous_const).inter isClosed_closedBall).measurableSet).diff
      hz.measurableSet
  have hm : ∀ z : A, ∃ (u : Set ℂ) (f : ℂ → ℝ), IsOpen u ∧ z.val ∈ u ∧ Continuous f ∧
      (∀ x : ℂ, x.re - c.re = f x ∨ x.im - c.im = f x) ∧
      ∀ x ∈ A ∩ u, ∀ y ∈ A ∩ u, dist x y ≤ 3 * dist (f x) (f y) := by
    intro z
    obtain ⟨u,ho,hzu,hf⟩ := local_chart p z.val z.property.1.1 z.property.2
    rcases hf with hf|hf
    · refine ⟨u,fun x => x.re - c.re,ho,hzu,continuous_re.sub continuous_const,
        fun x => Or.inl rfl, ?_⟩
      intro x hx y hy
      rw [dist_sub_right]
      exact hf _ hx.2 _ hy.2 hx.1.1.1 hy.1.1.1
    · refine ⟨u,fun x => x.im - c.im,ho,hzu,continuous_im.sub continuous_const,
        fun x => Or.inr rfl, ?_⟩
      intro x hx y hy
      rw [dist_sub_right]
      exact hf _ hx.2 _ hy.2 hx.1.1.1 hy.1.1.1
  choose U f ho hu hc hf hl using hm
  have : Nonempty A := h.to_subtype
  obtain ⟨g,hg⟩ := (HereditarilyLindelofSpace.isLindelof A).indexed_countable_subcover U ho
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hu _⟩)
  let B : ℕ → Set ℂ := fun i => A ∩ U (g i)
  have hb : ∀ i, MeasurableSet (B i) := fun i => hA.inter (ho _).measurableSet
  have hsub : A ⊆ ⋃ i, disjointed B i := by
    rw [iUnion_disjointed]
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hg hx)
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  apply (measure_mono hsub).trans
  have hB (i : ℕ) (z : ℂ) (hz : z ∈ disjointed B i) : z ∈ A ∩ U (g i) :=
    disjointed_subset B i hz
  refine (chart_sum hd c r (disjointed B) (fun i => f (g i))
    (disjoint_disjointed B) (MeasurableSet.disjointed hb) (fun i => hc _)
    (fun i z hz => (hB i z hz).1.1.1) (fun i => hf _)
    (fun i z hz => (hB i z hz).1.1.2)
    (fun i x hx y hy => hl _ _ (hB i x hx) _ (hB i y hy))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  norm_num
  exact le_of_eq (by ring)

private lemma prod_bound (z : ℂ) (s : Multiset ℂ) (h : ∀ x ∈ s, 1 < ‖z-x‖) :
    s = 0 ∨ 1 < ‖(s.map (fun x => z-x)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs : 1 ≤ ‖(s.map (fun x => z-x)).prod‖ := by
      rcases ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)) with e | h
      · simp [e]
      · exact h.le
    right
    rw [Multiset.map_cons, Multiset.prod_cons,norm_mul]
    exact one_lt_mul_of_lt_of_le ha hs

/-- A monic lemniscate is covered by the unit disks centered at the roots. -/
private lemma total_length {p : ℂ[X]} (hm : p.Monic) (hd : 0 < p.natDegree) :
    Erdos114.lemniscateLength p ≤ ENNReal.ofReal (24 * (p.natDegree : ℝ)^2) := by
  classical
  let K := p.roots.toFinset
  have hK : K.card ≤ p.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
  have hsub : Erdos114.lemniscate p ⊆ ⋃ x ∈ K, Erdos114.lemniscate p ∩ closedBall x 1 := by
    intro z hz
    have he : ∃ x ∈ p.roots, ‖z-x‖ ≤ 1 := by
      by_contra! hh
      rcases prod_bound z p.roots hh with h|h
      · rw [(IsAlgClosed.splits p).natDegree_eq_card_roots,h,Multiset.card_zero] at hd
        exact lt_irrefl _ hd
      · rw [← (IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm] at h
        exact h.ne (show ‖p.eval z‖ = 1 from hz).symm
    obtain ⟨x,hx,h⟩ := he
    exact mem_biUnion (Multiset.mem_toFinset.mpr hx : x ∈ K)
      ⟨hz,mem_closedBall.mpr (by rw [dist_eq_norm];exact h)⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun x _ => disk_length hd x zero_le_one)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_left (show (K.card : ℝ≥0∞) ≤ ↑p.natDegree by exact_mod_cast hK) _).trans
  rw [mul_one,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (by positivity)]
  norm_num
  exact le_of_eq (by ring)

/-- The unit circle is the lemniscate of X, so the same disk estimate
bounds the arclength of the exceptional directions. No measurability of
the deficit is needed for this upper estimate. -/
private lemma localized_mass {f : ℂ → ℝ} {D r : ℝ} (hr : 0 ≤ r)
    (K : Finset ℂ) (hbound : ∀ z : ℂ, ‖z‖ = 1 → f z ≤ D)
    (hsupp : ∀ z : ℂ, ‖z‖ = 1 → 0 < f z → ∃ c ∈ K, dist z c ≤ r) :
    (∫⁻ z in sphere (0:ℂ) 1, ENNReal.ofReal (f z) ∂μH[1]) ≤
      ENNReal.ofReal D * (K.card * ENNReal.ofReal (24*r)) := by
  classical
  let U := ⋃ c ∈ K, closedBall c r
  have hu : MeasurableSet U :=
    K.finite_toSet.measurableSet_biUnion (fun _ _ => isClosed_closedBall.measurableSet)
  let S := sphere (0:ℂ) 1
  have hX : S = Erdos114.lemniscate X := by ext z; simp [S, Erdos114.lemniscate]
  have hlen : μH[1] (U ∩ S) ≤ K.card * ENNReal.ofReal (24*r) := by
    have hsub : U ∩ S ⊆ ⋃ c ∈ K, Erdos114.lemniscate X ∩ closedBall c r := by
      rintro z ⟨hz,hz'⟩
      obtain ⟨c,hc,h⟩ := mem_iUnion₂.mp hz
      exact mem_biUnion hc ⟨hX ▸ hz',h⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have h (c : ℂ) : μH[1] (Erdos114.lemniscate X ∩ closedBall c r) ≤
        ENNReal.ofReal (24*r) := by
      simpa using disk_length (p := X) (by simp) c hr
    exact (Finset.sum_le_sum (fun c _ => h c)).trans (by rw [Finset.sum_const, nsmul_eq_mul])
  calc
    _ ≤ ∫⁻ z in S, U.indicator (fun _ => ENNReal.ofReal D) z ∂μH[1] := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet S from isClosed_sphere.measurableSet)] with z hz
      have hz' : ‖z‖ = 1 := by simpa [S] using hz
      by_cases hf : 0 < f z
      · obtain ⟨c,hc,h⟩ := hsupp z hz' hf
        have hzu : z ∈ U := mem_biUnion hc (mem_closedBall.mpr h)
        rw [indicator_of_mem hzu]
        exact ENNReal.ofReal_le_ofReal (hbound z hz')
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hf)]
        exact bot_le
    _ ≤ _ := by
      rw [setLIntegral_indicator hu,setLIntegral_const]
      exact mul_le_mul_right hlen _

private lemma scaled_length {p : ℂ[X]} (hm : p.Monic) (hd : 0 < p.natDegree)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    (Erdos114.lemniscateLength (C (a ^ p.natDegree)⁻¹ *
      p.comp (C a * X + C 0) - C b)).toReal ≤ 24 * (p.natDegree : ℝ)^2 := by
  let q := C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C 0) - C b
  have hq : q.natDegree = p.natDegree := by
    unfold q
    rw [natDegree_sub_C, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
      natDegree_comp, natDegree_add_C, natDegree_C_mul ha, natDegree_X, mul_one]
  have hmon : q.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one _ hq.le
    simp only [q, map_zero, add_zero, coeff_sub, coeff_C_mul, comp_C_mul_X_coeff,
      coeff_C, if_neg hd.ne', hm.coeff_natDegree, one_mul, sub_zero]
    exact inv_mul_cancel₀ (pow_ne_zero _ ha)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (total_length hmon (by omega))
  rw [hq, ENNReal.toReal_ofReal (by positivity)] at h
  exact h

private lemma asymptotic_mass {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (R : ℝ) :
    Tendsto (fun r : ℝ => ENNReal.ofReal ((1 - r ^ 2) ^ (-(n:ℝ)⁻¹) * (24 * (n:ℝ)^2)) *
      (m * ENNReal.ofReal (24 * (R * (1-r^2)))))
      (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0) := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have ht : 0 < -(n:ℝ)⁻¹ + 1 := by linarith [inv_lt_one_of_one_lt₀ hn']
  have hh : Tendsto (fun r : ℝ => 1-r^2) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_nhdsWithin_of_tendsto_nhds (a := (1:ℝ)) (s := Ioo (0:ℝ) 1) tendsto_id).pow 2)
  have h' := ((Real.continuousAt_rpow_const 0 _ (Or.inr ht.le)).tendsto.comp hh).mul_const
    (24 * (n:ℝ)^2 * (m:ℝ) * 24 * R)
  rw [Real.zero_rpow ht.ne', zero_mul] at h'
  apply (show Tendsto _ _ (𝓝 (0:ℝ≥0∞)) from (by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h')).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  dsimp only [Function.comp_apply]
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_add h, Real.rpow_one]
  congr 1
  ring

end ArcMass

open ArcMass

set_option maxHeartbeats 700000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  intro n hn F hF _ _ N hN R hR hs
  have h0 : (F 0).natDegree = n := (hF 0 (by simp)).2.1
  have hd : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  let K := (F 0).derivative.roots.toFinset.image (fun x => conj ((F 0).eval x))
  let a := (ENNReal.ofReal (2 * Real.pi))⁻¹
  have ha : a ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have ht := (ENNReal.continuous_const_mul ha).continuousAt.tendsto.comp
    (asymptotic_mass hn K.card R)
  rw [mul_zero] at ht
  refine tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h1 : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  rw [lintegral_smul_measure,smul_eq_mul]
  apply mul_le_mul_right
  apply localized_mass (mul_nonneg hR h1.le)
  · intro z hz
    have hzr : ‖(r:ℂ)*z‖ = r := by rw [norm_mul, hz, mul_one, Complex.norm_of_nonneg hr.1.le]
    obtain ⟨hm,he,_⟩ := hF ((r:ℂ)*z) (by rw [mem_ball,dist_zero_right,hzr];exact hr.2)
    have hd' : 0 < (F ((r:ℂ)*z)).natDegree := by omega
    have hs' : (((1 - ‖(r:ℂ) * z‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ≠ 0 := by
      rw [hzr]
      exact inv_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos h1 ((n:ℝ)⁻¹)).ne')
    have hh := scaled_length hm hd' hs' (star ((r:ℂ)*z))
    rw [he] at hh
    rw [hN, ← mul_neg, he]
    exact mul_le_mul_of_nonneg_left (by
      rw [neg_sub]
      exact (sub_le_self _ ENNReal.toReal_nonneg).trans hh)
      (Real.rpow_pos_of_pos h1 _).le
  · intro z hz h
    obtain ⟨x,hx,hdist⟩ := hs r hr.1.le hr.2 z hz (neg_pos.mp h)
    exact ⟨_,Finset.mem_image.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hd).mpr hx),rfl⟩,
      hdist⟩

end
