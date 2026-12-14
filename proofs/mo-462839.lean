import OMAStatements.S_mo_462839

/-!
A finite-type sublevel estimate on the real parameter interval controls the length of the
curve inside each annulus. The finite type follows from the real analytic identity theorem.
-/
namespace OMA.MO462839
open Set Filter MeasureTheory
open scoped Topology ENNReal

private abbrev I := Icc (0 : ℝ) 1

/-- An ordered list of well separated sample points, or a bound on outer measure. -/
private theorem samples (n : ℕ) {d : ℝ} (hd : 0 < d) (S : Set ℝ) (hb : BddBelow S) :
    volume S ≤ ENNReal.ofReal (2 * n * d) ∨
    ∃ x : ℕ → ℝ, (∀ i < n, x i ∈ S) ∧
      ∀ i j, i < j → j < n → x i + d ≤ x j := by
  induction n generalizing S with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    obtain ⟨a, ha, hmin⟩ := exists_lt_of_csInf_lt hS (show sInf S < sInf S + d by linarith)
    let T := S ∩ Ioi (a + d)
    rcases ih T (hb.mono inter_subset_left) with hT | ⟨x, hx, hxgap⟩
    · left
      have hsub : S ⊆ Icc (a - d) (a + d) ∪ T := by
        intro t ht
        by_cases h : t ≤ a + d
        · exact Or.inl ⟨by linarith [csInf_le hb ht], h⟩
        · exact Or.inr ⟨ht, lt_of_not_ge h⟩
      calc volume S ≤ _ := measure_mono hsub
           _ ≤ _ := measure_union_le _ _
           _ ≤ volume (Icc (a-d) (a+d)) + ENNReal.ofReal (2 * n * d) := add_le_add le_rfl hT
           _ = _ := by
             rw [Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by positivity)]
             congr 1
             push_cast
             ring
    · right
      refine ⟨Nat.rec a (fun i _ => x i), ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact ha
        | succ i => exact (hx i (by omega)).1
      · intro i j hij hj
        cases j with
        | zero => omega
        | succ j =>
          cases i with
          | zero => exact (hx j (by omega)).2.le
          | succ i => exact hxgap i j (by omega) (by omega)

/-- Repeated applications of the mean value theorem to consecutive pairs. -/
private theorem repeated_mvt (k : ℕ) {J : Set ℝ} (hJ : OrdConnected J)
    (f : ℝ → ℝ) (hf : ∀ i t, t ∈ J → DifferentiableAt ℝ (iteratedDeriv i f) t)
    {d e : ℝ} (hd : 0 < d) (he : 0 ≤ e) (x : ℕ → ℝ)
    (hx : ∀ i < 2^k, x i ∈ J ∧ |f (x i)| ≤ e)
    (hs : ∀ i j, i < j → j < 2^k → x i + d ≤ x j) :
    ∃ t ∈ J, |iteratedDeriv k f t| * d^k ≤ 2^k * e := by
  induction k generalizing f e x with
  | zero =>
    obtain ⟨h, h'⟩ := hx 0 (by simp)
    exact ⟨x 0, h, by simpa using h'⟩
  | succ k ih =>
    have pair (i : ℕ) (hi : i < 2^k) :
        ∃ t ∈ Ioo (x (2*i)) (x (2*i+1)), t ∈ J ∧ |deriv f t| ≤ 2*e/d := by
      have hb : 2*i+1 < 2^(k+1) := by rw [pow_succ]; omega
      have ⟨haJ,hae⟩ := hx (2*i) (by omega)
      have ⟨hbJ,hbe⟩ := hx (2*i+1) hb
      have gap := hs (2*i) (2*i+1) (by omega) hb
      have hab : x (2*i) < x (2*i+1) := by linarith
      have sub := hJ.out haJ hbJ
      have df : ∀ u ∈ Icc (x (2*i)) (x (2*i+1)), DifferentiableAt ℝ f u :=
        fun u hu => by simpa using hf 0 u (sub hu)
      obtain ⟨t, ht, hm⟩ := exists_deriv_eq_slope f hab
        (fun u hu => (df u hu).continuousAt.continuousWithinAt)
        (fun u hu => (df u (Ioo_subset_Icc_self hu)).differentiableWithinAt)
      refine ⟨t, ht, sub (Ioo_subset_Icc_self ht), ?_⟩
      rw [hm, abs_div, abs_of_pos (sub_pos.mpr hab)]
      apply div_le_div₀ (by positivity) _ hd (by linarith)
      exact (abs_sub _ _).trans (by linarith)
    let y (i : ℕ) := if h : i < 2^k then (pair i h).choose else 0
    have hy i (hi : i < 2^k) := (pair i hi).choose_spec
    have yy i (hi : i < 2^k) : y i ∈ Ioo (x (2*i)) (x (2*i+1)) ∧
        y i ∈ J ∧ |deriv f (y i)| ≤ 2*e/d := by simpa [y,hi] using hy i hi
    obtain ⟨t,ht,hm⟩ := ih (deriv f)
      (fun i t h => by rw [← iteratedDeriv_succ']; exact hf _ _ h)
      (div_nonneg (by positivity) hd.le) y (fun i hi => (yy i hi).2) (by
        intro i j hij hj
        have hi := yy i (hij.trans hj)
        have hh := yy j hj
        have hv := hs (2*i+1) (2*j) (by omega) (by rw [pow_succ]; omega)
        linarith [hi.1.2,hh.1.1])
    refine ⟨t,ht,?_⟩
    rw [iteratedDeriv_succ', pow_succ, pow_succ, ← mul_assoc]
    have h := mul_le_mul_of_nonneg_right hm hd.le
    calc _ ≤ _ := h
         _ = _ := by field_simp


private theorem analytic_jet {f : ℝ → ℝ} {t : ℝ} (h : AnalyticAt ℝ f t) (k : ℕ) :
    AnalyticAt ℝ (iteratedDeriv k f) t := by
  induction k with
  | zero => simpa using h
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem sublevel {k : ℕ} (hk : 0 < k) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Set ℝ) (f : ℝ → ℝ) (m ρ : ℝ),
      OrdConnected J → J ⊆ I → (∀ t ∈ J, AnalyticAt ℝ f t) →
      (∀ t ∈ J, a ≤ |iteratedDeriv k f t|) → 0 < ρ →
      volume {t ∈ J | |f t - m| ≤ B*ρ} ≤ ENNReal.ofReal (C * ρ^(1/(k:ℝ))) := by
  let A : ℝ := ((2:ℝ)^k * B + 1)/a
  have hA : 0 < A := by dsimp [A]; positivity
  let δ : ℝ := 1/(k:ℝ)
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨2 * (2:ℝ)^k * A^δ, by positivity, ?_⟩
  intro J f m ρ hJ hJI hf hl hρ
  let d := (A*ρ)^δ
  have hd : 0 < d := Real.rpow_pos_of_pos (mul_pos hA hρ) _
  have hd' : d^k = A*ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hA.le hρ.le)]
    simp [δ,hk']
  let S := {t ∈ J | |f t-m| ≤ B*ρ}
  obtain hsmall | ⟨x,hx,hsep⟩ := samples (2^k) hd S
    (show BddBelow S from ⟨0,fun t ht => (hJI ht.1).1⟩)
  · convert hsmall using 2
    push_cast
    dsimp [d]
    rw [Real.mul_rpow hA.le hρ.le]
    ring
  · let v := fun t => -m + f t
    obtain ⟨t,ht,hupper⟩ := repeated_mvt k hJ v
      (fun i t ht => (analytic_jet (analyticAt_const.add (hf t ht)) i).differentiableAt)
      hd (mul_nonneg hB.le hρ.le) x (fun i hi => ⟨(hx i hi).1,by
        simpa [v,sub_eq_add_neg,add_comm] using (hx i hi).2⟩) hsep
    rw [show iteratedDeriv k v t = iteratedDeriv k f t from iteratedDeriv_const_add hk (-m),
      hd'] at hupper
    have hlow := mul_le_mul_of_nonneg_right (hl t ht) (mul_nonneg hA.le hρ.le)
    have heq : a*(A*ρ) = ((2:ℝ)^k*B+1)*ρ := by dsimp [A]; field_simp
    linarith

/-- Differentiating a jointly analytic function in the second coordinate preserves joint
analyticity. In particular its vertical derivatives vary continuously with the center. -/
private noncomputable def jet (F : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv k (fun t => F (p.1,t)) p.2

private theorem jet_analytic {F : ℝ × ℝ → ℝ} (k : ℕ) {p : ℝ × ℝ}
    (h : AnalyticAt ℝ F p) : AnalyticAt ℝ (jet F k) p := by
  induction k generalizing p with
  | zero =>
    have e : jet F 0 = F := by ext q; simp [jet]
    rwa [e]
  | succ k ih =>
    let D (q : ℝ × ℝ) := fderiv ℝ (jet F k) q (0,1)
    have hD : AnalyticAt ℝ D p :=
      (((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).analyticAt _).comp (ih h).fderiv)
    apply hD.congr
    filter_upwards [h.eventually_analyticAt] with q hq
    have hp : HasDerivAt (fun t : ℝ => (q.1,t)) ((0,1) : ℝ × ℝ) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have hv := (ih hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hp
    simpa [D,jet,iteratedDeriv_succ,Function.comp_def] using hv.deriv.symm

private theorem finite_type {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f I)
    (hn : ¬ ∃ c, ∀ t ∈ I, f t = c) {t : ℝ} (ht : t ∈ I) :
    ∃ k : ℕ, 0 < k ∧ iteratedDeriv k f t ≠ 0 := by
  let v := fun y => -f t + f y
  have hv : AnalyticOnNhd ℝ v I := fun y hy => analyticAt_const.add (hf y hy)
  have ho : analyticOrderAt v t ≠ ⊤ := by
    intro he
    have hz := hv.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc ht
      (analyticOrderAt_eq_top.mp he)
    exact hn ⟨f t, fun y hy => by have := hz hy; dsimp [v] at this; linarith⟩
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp ho
  have hh := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hv t ht)).mp hk.symm
  have hpos : 0 < k := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst k
    simpa [v] using hh.2
  refine ⟨k,hpos,?_⟩
  simpa only [v, iteratedDeriv_const_add hpos] using hh.2


private def slice (F : ℝ × ℝ → ℝ) (Q : Set (ℝ × ℝ)) (s m e : ℝ) : Set ℝ :=
  {t | (s,t) ∈ Q ∧ |F (s,t) - m| ≤ e}

private def controlled (F : ℝ × ℝ → ℝ) (B : ℝ) (Q : Set (ℝ × ℝ)) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s m ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    volume (slice F Q s m (B*ρ)) ≤ ENNReal.ofReal (C*ρ^δ)

private theorem compact_bound {F : ℝ × ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ F (I ×ˢ I))
    (hn : ∀ s ∈ I, ¬ ∃ c, ∀ t ∈ I, F (s,t) = c) {B : ℝ} (hB : 0 < B) :
    controlled F B (I ×ˢ I) := by
  apply (isCompact_Icc.prod isCompact_Icc).induction_on (p := controlled F B)
  · exact ⟨1,1,one_pos,one_pos,fun s m ρ _ _ => by simp [slice]⟩
  · rintro S T hST ⟨C,δ,hC,hδ,hT⟩
    exact ⟨C,δ,hC,hδ,fun s m ρ hρ hρ' =>
      (measure_mono (fun _ h => ⟨hST h.1,h.2⟩ : slice F S s m (B*ρ) ⊆ slice F T s m (B*ρ))).trans
        (hT s m ρ hρ hρ')⟩
  · rintro S T ⟨C,δ,hC,hδ,hS⟩ ⟨D,γ,hD,hγ,hT⟩
    refine ⟨C+D,min δ γ,add_pos hC hD,lt_min hδ hγ,?_⟩
    intro s m ρ hρ hρ'
    have eqn : slice F (S ∪ T) s m (B*ρ) = slice F S s m (B*ρ) ∪ slice F T s m (B*ρ) := by
      ext t
      simp only [slice,mem_ofPred_eq,mem_union]
      tauto
    rw [eqn]
    refine (measure_union_le _ _).trans ((add_le_add (hS s m ρ hρ hρ') (hT s m ρ hρ hρ')).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    apply ENNReal.ofReal_le_ofReal
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ' (min_le_left _ _)) hC.le)
      (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ' (min_le_right _ _)) hD.le)
  · rintro ⟨s,t⟩ ⟨hs,ht⟩
    have hslice (x : ℝ) (hx : x ∈ I) : AnalyticAt ℝ (fun y => F (s,y)) x :=
      (hf (s,x) ⟨hs,hx⟩).comp (analyticAt_const.prod analyticAt_id)
    obtain ⟨k,hk,hne⟩ := finite_type hslice (hn s hs) ht
    let a := |jet F k (s,t)|/2
    have ha : 0 < a := half_pos (abs_pos.mpr hne)
    have hl : a < |jet F k (s,t)| := by dsimp [a] at *; linarith
    have hnb : {q | a < |jet F k q|} ∈ 𝓝 (s,t) :=
      ((jet_analytic k (hf (s,t) ⟨hs,ht⟩)).continuousAt.abs).preimage_mem_nhds (Ioi_mem_nhds hl)
    obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp hnb
    let U := Metric.ball s b
    let V := Metric.ball t b
    let Q := (I ×ˢ I) ∩ (U ×ˢ V)
    refine ⟨Q,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_),?_⟩
    · rw [show U ×ˢ V = Metric.ball (s,t) b from ball_prod_same _ _ _]
      exact Metric.ball_mem_nhds _ hb
    obtain ⟨C,hC,hbound⟩ := sublevel hk ha hB
    refine ⟨C,1/(k:ℝ),hC,by positivity,?_⟩
    intro s' m ρ hρ _
    by_cases hsu : s' ∈ I ∩ U
    · have hV : OrdConnected (I ∩ V) := by
        dsimp [I,V]
        rw [Real.ball_eq_Ioo]
        infer_instance
      have heq : slice F Q s' m (B*ρ) = {x ∈ I ∩ V | |F (s',x) - m| ≤ B*ρ} := by
        ext x
        change (((s' ∈ I ∧ x ∈ I) ∧ s' ∈ U ∧ x ∈ V) ∧ _) ↔ (x ∈ I ∧ x ∈ V) ∧ _
        have h1 := hsu.1
        have h2 := hsu.2
        tauto
      rw [heq]
      apply hbound _ _ _ _ hV inter_subset_left _ _ hρ
      · intro x hx
        exact (hf (s',x) ⟨hsu.1,hx.1⟩).comp (analyticAt_const.prod analyticAt_id)
      · intro x hx
        have hbx : (s',x) ∈ Metric.ball (s,t) b := by
          rw [← ball_prod_same]
          exact ⟨hsu.2,hx.2⟩
        exact (hball hbx).le
    · have he : slice F Q s' m (B*ρ) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun x hx => hsu ⟨hx.1.1.1,hx.1.2.1⟩
      simp [he]


end OMA.MO462839

open Set MeasureTheory Filter OMA.MO462839
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_462839.main := by
  intro Ω g hΩ _ hseg hg hd
  let u := fun t : ℝ => g (t:ℂ)
  have hga (t : ℝ) (ht : t ∈ I) : AnalyticAt ℂ g (t:ℂ) :=
    (hg.analyticOnNhd hΩ) _ (hseg t ht)
  have hu (t : ℝ) (ht : t ∈ I) : AnalyticAt ℝ u t :=
    (hga t ht).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
  have hcd : ContDiffOn ℝ 1 u I := fun t ht => (hu t ht).contDiffAt.contDiffWithinAt
  obtain ⟨L,hL⟩ := hcd.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  let F (p : ℝ × ℝ) := dist (u p.2) (u p.1)^2
  have hF : AnalyticOnNhd ℝ F (I ×ˢ I) := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    have hz : AnalyticAt ℝ (fun p : ℝ × ℝ => u p.2 - u p.1) (s,t) :=
      ((hu t ht).fun_comp_of_eq (analyticAt_snd (p := (s,t))) rfl).fun_sub
        ((hu s hs).fun_comp_of_eq (analyticAt_fst (p := (s,t))) rfl)
    have hRe := (Complex.reCLM.analyticAt _).comp hz
    have hIm := (Complex.imCLM.analyticAt _).comp hz
    simpa [F,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Function.comp_def]
      using (hRe.fun_mul hRe).fun_add (hIm.fun_mul hIm)
  have hn (s : ℝ) (hs : s ∈ I) : ¬ ∃ c, ∀ t ∈ I, F (s,t) = c := by
    rintro ⟨c,h⟩
    have hc := h s hs
    simp [F] at hc
    have heq (t : ℝ) (ht : t ∈ I) : u t = u s := by
      apply dist_eq_zero.mp
      have hh := h t ht
      dsimp [F] at hh
      nlinarith
    let t : ℝ := 1/2
    have ht : t ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num [t]
    have ht' := Ioo_subset_Icc_self ht
    have he : u =ᶠ[𝓝 t] fun _ => u s := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv using heq v hv
    have hdu : HasDerivAt u (deriv g (t:ℂ)) t :=
      ((hg (t:ℂ) (hseg t ht')).differentiableAt (hΩ.mem_nhds (hseg t ht'))).hasDerivAt.comp_ofReal
    exact hd _ (hseg t ht') (by rw [← hdu.deriv, he.deriv_eq, deriv_const])
  let B : ℝ := 2*L+1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨C,δ,hC,hδ,hbound⟩ := compact_bound hF hn hB
  let K : ℝ := (L+1)*(C+1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,δ,hK,hδ,?_⟩
  rintro z ⟨s,hs,rfl⟩ r ρ hr hρ
  change Measure.hausdorffMeasure 1 ((u '' I) ∩
    (Metric.ball (u s) (r+ρ) \ Metric.ball (u s) (r-ρ))) ≤ _
  have imageBound (T : Set ℝ) (hT : T ⊆ I) :
      Measure.hausdorffMeasure 1 (u '' T) ≤ ENNReal.ofReal (L:ℝ) * volume T := by
    simpa using (hL.mono hT).hausdorffMeasure_image_le (d:=1) (by norm_num)
  by_cases hρ' : ρ ≤ 1
  · let T := slice F (I ×ˢ I) s (r^2) (B*ρ)
    have hsub : (u '' I) ∩ (Metric.ball (u s) (r+ρ) \ Metric.ball (u s) (r-ρ)) ⊆ u '' T := by
      rintro _ ⟨⟨t,ht,rfl⟩,hin,hout⟩
      refine ⟨t,⟨⟨hs,ht⟩,?_⟩,rfl⟩
      let d := dist (u t) (u s)
      have h1 : d < r+ρ := hin
      have h2 : r-ρ ≤ d := le_of_not_gt hout
      have h3 : dist t s ≤ 1 := by
        rw [Real.dist_eq,abs_le]
        exact ⟨by linarith [ht.1,hs.2], by linarith [ht.2,hs.1]⟩
      have h4 : d ≤ L := (hL.dist_le_mul t ht s hs).trans (by simpa using mul_le_mul_of_nonneg_left h3 L.2)
      change |d^2-r^2| ≤ B*ρ
      rw [sq_sub_sq,abs_mul,abs_of_pos (show 0 < d+r from add_pos_of_nonneg_of_pos dist_nonneg hr)]
      exact mul_le_mul (show d+r ≤ B by dsimp [B]; linarith)
        (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) hB.le
    refine (measure_mono hsub).trans ((imageBound T (fun _ ht => ht.1.2)).trans ?_)
    calc ENNReal.ofReal (L:ℝ) * volume T ≤ ENNReal.ofReal (L:ℝ) * ENNReal.ofReal (C*ρ^δ) :=
           mul_le_mul_right (hbound s (r^2) ρ hρ hρ') _
         _ = ENNReal.ofReal ((L:ℝ)*(C*ρ^δ)) := (ENNReal.ofReal_mul L.2).symm
         _ ≤ _ := ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hρ.le _)
    dsimp [K]
    nlinarith [L.2]
  · refine (measure_mono inter_subset_left).trans ((imageBound I Subset.rfl).trans ?_)
    rw [show volume I = 1 by simp [I,Real.volume_Icc],mul_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 ≤ ρ^δ := Real.one_le_rpow (le_of_not_ge hρ') hδ.le
    have h2 : (L:ℝ) ≤ K := by dsimp [K]; nlinarith [L.2,mul_nonneg L.2 hC.le]
    exact h2.trans (by simpa using mul_le_mul_of_nonneg_left h1 hK.le)
