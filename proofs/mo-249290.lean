import OMAStatements.S_mo_249290

/- Crux.
∀ (f : ℕ → ℝ[X]) (N : ℕ),
  (∀ j : ℕ, j ≤ N → f j ≠ 0 ∧ (f j).natDegree = j) →
  (∀ z w : ℂ, 0 < z.im → 0 < w.im →
    (∑ j ∈ Finset.range (N + 1), (f j).eval₂ Complex.ofRealHom z * w ^ j) ≠ 0) →
  ∀ (j : ℕ) (z : ℂ), j < N → 0 < z.im →
    ((f (j + 1)).eval₂ Complex.ofRealHom z / (f j).eval₂ Complex.ofRealHom z).im < 0.

For each fixed z in the upper half-plane, every successive derivative of
the section in w is either zero or has all roots in the closed lower half-plane. -/

open Polynomial OMA.S_mo_249290
open scoped BigOperators

namespace OMA

private theorem derivative_stable_or_zero {p : ℂ[X]}
    (hp : p = 0 ∨ ∀ w : ℂ, 0 < w.im → p.eval w ≠ 0) :
    p.derivative = 0 ∨ ∀ w : ℂ, 0 < w.im → p.derivative.eval w ≠ 0 := by
  rcases hp with rfl | hp
  · simp
  by_cases hd : p.natDegree = 0
  · exact Or.inl (derivative_of_natDegree_zero hd)
  right
  intro w hw hz
  have hm : w ∈ p.derivative.rootSet ℂ := by
    classical
    simp only [mem_rootSet, coe_aeval_eq_eval]
    refine ⟨?_, hz⟩
    exact fun h => hd (derivative_eq_zero.mp h)
  have hh := rootSet_derivative_subset_convexHull_rootSet
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)) hm
  have hs : p.rootSet ℂ ⊆ {v : ℂ | v.im ≤ 0} := by
    intro v hv
    simp only [mem_rootSet, coe_aeval_eq_eval] at hv
    exact le_of_not_gt fun hv' => hp v hv' hv.2
  have : w.im ≤ 0 := convexHull_min hs (convex_halfSpace_im_le 0) hh
  exact (not_lt_of_ge this) hw

private theorem iterates_stable {p : ℂ[X]}
    (hp : ∀ w : ℂ, 0 < w.im → p.eval w ≠ 0) (j : ℕ) :
    derivative^[j] p = 0 ∨ ∀ w : ℂ, 0 < w.im → (derivative^[j] p).eval w ≠ 0 := by
  induction j with
  | zero => exact Or.inr hp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact derivative_stable_or_zero ih

private theorem log_derivative_at_zero {p : ℂ[X]}
    (hp : p = 0 ∨ ∀ w : ℂ, 0 < w.im → p.eval w ≠ 0) :
    (p.derivative.eval 0 / p.eval 0).im ≤ 0 := by
  by_cases h0 : p.eval 0 = 0
  · simp [h0]
  rcases hp with rfl | hp
  · simp at h0
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero h0]
  have hs : ∀ w ∈ p.roots, (1 / ((0 : ℂ) - w)).im ≤ 0 := by
    intro w hw
    have hw' : w.im ≤ 0 := le_of_not_gt fun h => hp w h (isRoot_of_mem_roots hw)
    rw [one_div, Complex.inv_im, Complex.sub_im, Complex.zero_im]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
  let g : ℂ → ℂ := fun w => 1 / (0 - w)
  change ((p.roots.map g).sum).im ≤ 0
  generalize p.roots = roots at hs ⊢
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons w roots ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    exact add_nonpos (hs w (Multiset.mem_cons_self _ _))
      (ih fun v hv => hs v (Multiset.mem_cons_of_mem hv))

private noncomputable def sectionAt (f : ℕ → ℝ[X]) (N : ℕ) (z : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (N + 1), C ((f j).eval₂ Complex.ofRealHom z) * X ^ j

private theorem sectionAt_coeff (f : ℕ → ℝ[X]) (N : ℕ) (z : ℂ)
    {j : ℕ} (hj : j ≤ N) :
    (sectionAt f N z).coeff j = (f j).eval₂ Complex.ofRealHom z := by
  classical
  simp [sectionAt, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)]

private theorem coefficient_ratio_nonpos {f : ℕ → ℝ[X]} {N : ℕ}
    (h : StableSection f N) {j : ℕ} (hj : j < N) (z : ℂ) (hz : 0 < z.im) :
    ((f (j + 1)).eval₂ Complex.ofRealHom z / (f j).eval₂ Complex.ofRealHom z).im ≤ 0 := by
  let p := sectionAt f N z
  have hp : ∀ w : ℂ, 0 < w.im → p.eval w ≠ 0 := by
    intro w hw
    simpa [p, sectionAt, eval_finsetSum] using h z w hz hw
  have hev (k : ℕ) (hk : k ≤ N) :
      (derivative^[k] p).eval 0 = (k.factorial : ℂ) * (f k).eval₂ Complex.ofRealHom z := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, sectionAt_coeff f N z hk]
  have hlog := log_derivative_at_zero (iterates_stable hp j)
  rw [← Function.iterate_succ_apply' (f := (derivative : ℂ[X] → ℂ[X])) j p] at hlog
  rw [hev _ (Nat.succ_le_of_lt hj), hev _ hj.le,
    Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero j),
    Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] at hlog
  exact nonpos_of_mul_nonpos_right hlog (by positivity)

-- The degree gap excludes the constant case of the open mapping theorem.
private theorem strict_ratio {p q : ℂ[X]}
    (hdeg : p.natDegree < q.natDegree)
    (hp : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0)
    (h : ∀ z : ℂ, 0 < z.im → (q.eval z / p.eval z).im ≤ 0) :
    ∀ z : ℂ, 0 < z.im → (q.eval z / p.eval z).im < 0 := by
  let U : Set ℂ := {z | 0 < z.im}
  let g : ℂ → ℂ := fun z => q.eval z / p.eval z
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hg : AnalyticOnNhd ℂ g U := by
    intro z hz
    exact (AnalyticOnNhd.eval_polynomial q z (Set.mem_univ _)).div
      (AnalyticOnNhd.eval_polynomial p z (Set.mem_univ _)) (hp z hz)
  have hopen := hg.is_constant_or_isOpen (convex_halfSpace_im_gt 0).isPreconnected
  rcases hopen with ⟨c, hc⟩ | hopen
  · have heq : q - C c * p = 0 := by
      apply eq_zero_of_infinite_isRoot
      have hinj : Function.Injective (fun x : ℝ => (x : ℂ) + Complex.I) :=
        fun x y e => Complex.ofReal_injective (add_right_cancel e)
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨x, rfl⟩
      have hx : (x : ℂ) + Complex.I ∈ U := by simp [U, Complex.add_im]
      have he := (div_eq_iff (hp _ hx)).mp (hc _ hx)
      simp [IsRoot, eval_sub, eval_mul, he]
    have hh : q.natDegree ≤ p.natDegree := by
      rw [sub_eq_zero.mp heq]
      exact natDegree_C_mul_le c p
    exact False.elim ((not_lt_of_ge hh) hdeg)
  · intro z hz
    by_contra! hn
    have hzU : z ∈ U := hz
    have hz0 : (g z).im = 0 := le_antisymm (h z hz) hn
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hopen U (Set.Subset.rfl) hU)
      (g z) ⟨z, hzU, rfl⟩
    have hh : g z + (↑(ε / 2) : ℂ) * Complex.I ∈ Metric.ball (g z) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    obtain ⟨w, hw, he⟩ := hb hh
    have hw' := h w hw
    change (g w).im ≤ 0 at hw'
    rw [he, Complex.add_im, hz0, Complex.mul_im] at hw'
    simp only [Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, zero_mul,
      add_zero, zero_add] at hw'
    linarith

private theorem eval_and_ratio {f : ℕ → ℝ[X]} {N : ℕ}
    (hd : ∀ j, j ≤ N → f j ≠ 0 ∧ (f j).natDegree = j)
    (hs : StableSection f N) :
    (∀ j, j ≤ N → ∀ z : ℂ, 0 < z.im → (f j).eval₂ Complex.ofRealHom z ≠ 0) ∧
    (∀ j, j < N → ∀ z : ℂ, 0 < z.im →
      ((f (j + 1)).eval₂ Complex.ofRealHom z / (f j).eval₂ Complex.ofRealHom z).im < 0) := by
  have step (j : ℕ) (hj : j < N)
      (hp : ∀ z : ℂ, 0 < z.im → (f j).eval₂ Complex.ofRealHom z ≠ 0) :
      ∀ z : ℂ, 0 < z.im →
        ((f (j + 1)).eval₂ Complex.ofRealHom z / (f j).eval₂ Complex.ofRealHom z).im < 0 := by
    simp_rw [← eval_map] at hp ⊢
    have hdeg : ((f j).map Complex.ofRealHom).natDegree <
        ((f (j + 1)).map Complex.ofRealHom).natDegree := by
      simpa only [natDegree_map, (hd j hj.le).2, (hd (j + 1) hj).2] using Nat.lt_succ_self j
    exact strict_ratio hdeg hp
      (by simpa only [eval_map] using coefficient_ratio_nonpos hs hj)
  have hn (j : ℕ) (hj : j ≤ N) :
      ∀ z : ℂ, 0 < z.im → (f j).eval₂ Complex.ofRealHom z ≠ 0 := by
    induction j with
    | zero =>
      obtain ⟨h0, hd0⟩ := hd 0 (Nat.zero_le N)
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hd0
      have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by simpa using hc.symm)
      simp [← hc, hc0]
    | succ j ih =>
      intro z hz he
      simpa [he] using step j hj (ih (Nat.le_of_succ_le hj)) z hz
  exact ⟨hn, fun j hj => step j hj (hn j hj.le)⟩

private theorem splits_of_upper_nonzero {p : ℝ[X]}
    (hp : ∀ z : ℂ, 0 < z.im → p.eval₂ Complex.ofRealHom z ≠ 0) : p.Splits := by
  apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have he : p.eval₂ Complex.ofRealHom z = 0 := by
    rw [← eval_map]
    exact isRoot_of_mem_roots hz
  have hle : z.im ≤ 0 := le_of_not_gt fun h => hp z h he
  have hc : p.eval₂ Complex.ofRealHom (star z) = 0 := by
    change aeval ((starRingEnd ℂ) z) p = 0
    rw [Polynomial.aeval_conj]
    change star (p.eval₂ Complex.ofRealHom z) = 0
    rw [he, star_zero]
  have hge : 0 ≤ z.im := by
    by_contra! hn
    exact hp (star z) (by simpa using hn) hc
  refine ⟨z.re, ?_⟩
  exact Complex.ext (by simp) (by simp [le_antisymm hle hge])

private theorem ordered_roots {p : ℝ[X]} {n : ℕ}
    (hp : p.Splits) (hd : p.natDegree = n) :
    ∃ r : Fin n → ℝ, HasOrderedRoots p r := by
  subst n
  let l := p.roots.sort (· ≤ ·)
  have hl : l.length = p.natDegree := (Multiset.length_sort _).trans
    hp.natDegree_eq_card_roots.symm
  rw [← hl]
  refine ⟨l.get, ?_, ?_⟩
  · exact (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)).monotone_get
  · have hl' : (↑l : Multiset ℝ) = p.roots := Multiset.sort_eq _ _
    calc
      p = C p.leadingCoeff * (p.roots.map fun x => X - C x).prod := hp.eq_prod_roots
      _ = C p.leadingCoeff * (l.map fun x => X - C x).prod := by
        rw [← hl', Multiset.map_coe, Multiset.prod_coe]
      _ = _ := by
        rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
        rfl

-- For 0 < t < 1, this is t times the factor at z = x + ((1 - t) / t) I.
private noncomputable def scaledFactor (x a t : ℝ) : ℂ :=
  (↑(t * (x - a)) : ℂ) + (↑(1 - t) : ℂ) * Complex.I

private noncomputable def factorAngle (x a t : ℝ) : ℝ :=
  Real.arccos ((scaledFactor x a t).re / ‖scaledFactor x a t‖)

private theorem scaledFactor_im (x a t : ℝ) : (scaledFactor x a t).im = 1 - t := by
  simp [scaledFactor, Complex.add_im, Complex.mul_im]

private theorem continuous_factorAngle {x a : ℝ} (h : x ≠ a) :
    ContinuousOn (factorAngle x a) (Set.Icc 0 1) := by
  have hc : Continuous (scaledFactor x a) := by
    unfold scaledFactor
    fun_prop
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : scaledFactor x a t ≠ 0 := by
    intro hz
    have hi := congrArg Complex.im hz
    rw [scaledFactor_im, Complex.zero_im] at hi
    have ht' : t = 1 := by linarith
    subst t
    exact h (Complex.ofReal_injective (sub_eq_zero.mp (by simpa [scaledFactor] using hz)))
  exact Real.continuous_arccos.comp_continuousOn
    ((Complex.continuous_re.comp hc).continuousOn.div hc.norm.continuousOn
      fun t ht => norm_ne_zero_iff.mpr (hn t ht))

private theorem factorAngle_zero (x a : ℝ) : factorAngle x a 0 = Real.pi / 2 := by
  simp [factorAngle, scaledFactor]

private theorem factorAngle_one {x a : ℝ} (h : x ≠ a) :
    factorAngle x a 1 = if x < a then Real.pi else 0 := by
  have hn : ((x - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
  have ha := Complex.arg_of_im_nonneg_of_ne_zero (by simp : 0 ≤ ((x - a : ℝ) : ℂ).im) hn
  have he : factorAngle x a 1 = Complex.arg ((x - a : ℝ) : ℂ) := by
    simpa [factorAngle, scaledFactor] using ha.symm
  rw [he]
  split_ifs with ha
  · exact Complex.arg_ofReal_of_neg (sub_neg.mpr ha)
  · exact Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr (le_of_not_gt ha))

private theorem arg_prod_coe {ι : Type*} (s : Finset ι) (v : ι → ℂ)
    (hv : ∀ i ∈ s, v i ≠ 0) :
    (Complex.arg (∏ i ∈ s, v i) : Real.Angle) = ∑ i ∈ s, (Complex.arg (v i) : Real.Angle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, v j ≠ 0 := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Complex.arg_mul_coe_angle (hv i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr hs), ih hs]

private theorem eval_ordered {p : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (hr : HasOrderedRoots p r) (z : ℂ) :
    p.eval₂ Complex.ofRealHom z = (↑p.leadingCoeff : ℂ) *
      ∏ i, (z - (r i : ℂ)) := by
  conv_lhs => rw [hr.2]
  simp [eval₂_mul, eval₂_finsetProd, eval₂_sub]

private theorem angle_diff_mem {D : ℝ → ℝ}
    (hD : ContinuousOn D (Set.Icc 0 1))
    (hzero : D 0 = Real.pi / 2)
    (hi : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Real.sin (D t) ≠ 0) :
    D 1 ∈ Set.Icc 0 Real.pi := by
  have hp := Real.pi_pos
  constructor
  · by_contra! hn
    have hm : 0 ∈ Set.Icc (D 1) (D 0) := ⟨hn.le, by rw [hzero]; positivity⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hD hm
    have h₀ : 0 < t := ht.1.lt_of_ne (by rintro rfl; rw [hzero] at he; linarith)
    have h₁ : t < 1 := ht.2.lt_of_ne (by rintro rfl; linarith)
    exact hi t ⟨h₀, h₁⟩ (by rw [he, Real.sin_zero])
  · by_contra! hn
    have hm : Real.pi ∈ Set.Icc (D 0) (D 1) := ⟨by rw [hzero]; linarith, hn.le⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hD hm
    have h₀ : 0 < t := ht.1.lt_of_ne (by rintro rfl; rw [hzero] at he; linarith)
    have h₁ : t < 1 := ht.2.lt_of_ne (by rintro rfl; linarith)
    exact hi t ⟨h₀, h₁⟩ (by rw [he, Real.sin_pi])

private theorem root_counts {p q : ℝ[X]} {n : ℕ}
    {r : Fin n → ℝ} {s : Fin (n + 1) → ℝ}
    (hr : HasOrderedRoots p r) (hs : HasOrderedRoots q s)
    (h : ∀ z : ℂ, 0 < z.im →
      (q.eval₂ Complex.ofRealHom z / p.eval₂ Complex.ofRealHom z).im < 0)
    {x : ℝ} (hxr : ∀ i, x ≠ r i) (hxs : ∀ i, x ≠ s i) :
    let R := (Finset.univ.filter fun i => x < r i).card
    let S := (Finset.univ.filter fun i => x < s i).card
    R ≤ S ∧ S ≤ R + 1 := by
  classical
  let D : ℝ → ℝ := fun t => (∑ i, factorAngle x (s i) t) -
    (∑ i, factorAngle x (r i) t)
  have hD : ContinuousOn D (Set.Icc 0 1) :=
    (continuousOn_finsetSum _ fun i _ => continuous_factorAngle (hxs i)).sub
      (continuousOn_finsetSum _ fun i _ => continuous_factorAngle (hxr i))
  have hzero : D 0 = Real.pi / 2 := by
    simp [D, factorAngle_zero, Nat.cast_add, add_mul]
  have hi (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Real.sin (D t) ≠ 0 := by
    let z : ℂ := (x : ℂ) + (↑((1 - t) / t) : ℂ) * Complex.I
    have hz : 0 < z.im := by
      simpa [z, Complex.add_im, Complex.mul_im] using div_pos (sub_pos.mpr ht.2) ht.1
    have hv (a : ℝ) : z - (a : ℂ) ≠ 0 := by
      intro he
      have him := congrArg Complex.im he
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, sub_zero] at him
      exact hz.ne' him
    have ha (a : ℝ) : factorAngle x a t = Complex.arg (z - (a : ℂ)) := by
      have he : scaledFactor x a t = (t : ℂ) * (z - (a : ℂ)) := by
        simp only [scaledFactor, z, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_div]
        have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
        field_simp; ring
      rw [factorAngle, ← Complex.arg_of_im_pos (by rw [scaledFactor_im]; exact sub_pos.mpr ht.2),
        he, Complex.arg_real_mul _ ht.1]
    let A : ℂ := ∏ i, (z - (s i : ℂ))
    let B : ℂ := ∏ i, (z - (r i : ℂ))
    have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hv (s i)
    have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hv (r i)
    have harg : (Complex.arg (A / B) : Real.Angle) = (D t : Real.Angle) := by
      rw [Complex.arg_div_coe_angle hA hB, arg_prod_coe _ _ (fun i _ => hv (s i)),
        arg_prod_coe _ _ (fun i _ => hv (r i))]
      simp only [D, ha, Real.Angle.coe_sub]
      congr 1 <;> exact (map_sum Real.Angle.coeHom _ _).symm
    intro hsin
    have hsin' := congrArg Real.Angle.sin harg
    simp only [Real.Angle.sin_coe, hsin, Complex.sin_arg, div_eq_zero_iff, norm_eq_zero] at hsin'
    have him := hsin'.resolve_right (by simp [hA, hB])
    have hneg := h z hz
    rw [eval_ordered hr, eval_ordered hs] at hneg
    change (((q.leadingCoeff : ℂ) * A) / ((p.leadingCoeff : ℂ) * B)).im < 0 at hneg
    rw [mul_div_mul_comm, ← Complex.ofReal_div, Complex.mul_im, him] at hneg
    simp at hneg
  have hb := angle_diff_mem hD hzero hi
  have endpoint {m : ℕ} (v : Fin m → ℝ) (hv : ∀ i, x ≠ v i) :
      (∑ i, factorAngle x (v i) 1) =
        ((Finset.univ.filter fun i => x < v i).card : ℝ) * Real.pi := by
    simp only [factorAngle_one (hv _)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change 0 ≤ D 1 ∧ D 1 ≤ Real.pi at hb
  simp only [D, endpoint _ hxr, endpoint _ hxs] at hb
  dsimp only
  constructor
  · have hh := le_of_mul_le_mul_right (sub_nonneg.mp hb.1) Real.pi_pos
    exact_mod_cast hh
  · have hh : ((Finset.univ.filter fun i => x < s i).card : ℝ) ≤
        ((Finset.univ.filter fun i => x < r i).card : ℝ) + 1 := by
      apply le_of_mul_le_mul_right _ Real.pi_pos
      rw [add_mul, one_mul]
      linarith only [hb.2]
    exact_mod_cast hh

private theorem ordered_interlace {p q : ℝ[X]} {n : ℕ}
    {r : Fin n → ℝ} {s : Fin (n + 1) → ℝ}
    (hr : HasOrderedRoots p r) (hs : HasOrderedRoots q s)
    (h : ∀ z : ℂ, 0 < z.im →
      (q.eval₂ Complex.ofRealHom z / p.eval₂ Complex.ofRealHom z).im < 0) :
    ∀ i : Fin n, s i.castSucc ≤ r i ∧ r i ≤ s i.succ := by
  classical
  have choose_x {a b : ℝ} (hab : a < b) :
      ∃ x ∈ Set.Ioo a b, (∀ i, x ≠ r i) ∧ (∀ i, x ≠ s i) := by
    obtain ⟨x, hx, hn⟩ := (Set.Ioo_infinite hab).exists_notMem_finite
      ((Set.finite_range r).union (Set.finite_range s))
    exact ⟨x, hx, fun i e => hn (Or.inl ⟨i, e.symm⟩), fun i e => hn (Or.inr ⟨i, e.symm⟩)⟩
  intro i
  constructor
  · by_contra! he
    obtain ⟨x, hx, hxr, hxs⟩ := choose_x he
    have hcount := (root_counts hr hs h hxr hxs).2
    have hR : (Finset.univ.filter fun k => x < r k) ⊆ Finset.Ioi i := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      apply Finset.mem_Ioi.mpr
      by_contra! hle
      exact (not_lt_of_ge ((hr.1 hle).trans hx.1.le)) hk'
    have hS : Finset.Ici i.castSucc ⊆ (Finset.univ.filter fun k => x < s k) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.trans_le (hs.1 (Finset.mem_Ici.mp hk))⟩
    have hR' := Finset.card_le_card hR
    have hS' := Finset.card_le_card hS
    simp only [Fin.card_Ioi, Fin.card_Ici, Fin.val_castSucc] at hR' hS'
    omega
  · by_contra! he
    obtain ⟨x, hx, hxr, hxs⟩ := choose_x he
    have hcount := (root_counts hr hs h hxr hxs).1
    have hR : Finset.Ici i ⊆ (Finset.univ.filter fun k => x < r k) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.trans_le (hr.1 (Finset.mem_Ici.mp hk))⟩
    have hS : (Finset.univ.filter fun k => x < s k) ⊆ Finset.Ioi i.succ := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      apply Finset.mem_Ioi.mpr
      by_contra! hle
      exact (not_lt_of_ge ((hs.1 hle).trans hx.1.le)) hk'
    have hR' := Finset.card_le_card hR
    have hS' := Finset.card_le_card hS
    simp only [Fin.card_Ici, Fin.card_Ioi, Fin.val_succ] at hR' hS'
    omega

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_249290.main := by
  intro f N hd hs
  obtain ⟨hn, hr⟩ := OMA.eval_and_ratio hd hs
  have hh (j : ℕ) (hj : j ≤ N) := OMA.splits_of_upper_nonzero (hn j hj)
  refine ⟨hh, fun j hj => ?_⟩
  obtain ⟨r, h₁⟩ := OMA.ordered_roots (hh j hj.le) (hd j hj.le).2
  obtain ⟨s, h₂⟩ := OMA.ordered_roots (hh _ hj) (hd _ hj).2
  exact ⟨r, s, h₁, h₂, OMA.ordered_interlace h₁ h₂ (hr j hj)⟩
