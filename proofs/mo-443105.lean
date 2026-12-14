import OMAStatements.S_mo_443105

/-
Crux. Let A and B be complex normed unital algebras with A complete and ‖1_A‖ ≤ 1.
For every contractive unital complex algebra homomorphism ι : B → A, every K ∈ A,
every F : ℂ → B, and every family c : ℝ → A, assume:
* For each real a > 0 and each x ∈ A, c(a)x = xc(a), and ‖c(a)‖ ≤ 1/a.
* For every pair of positive real numbers a,b,
  c(a) - c(b) = (b-a)c(a)c(b).
* For each z ∈ ℂ with Re z ≥ 0 and each real ε > 0, there exist natural numbers n,m
  and families a : Fin n × Fin m → ℝ and b : Fin n × Fin m → B such that each a(j) > 0,
  ‖K - ∑ j ι(b(j))c(a(j))‖ < ε, and ‖F(z) - ∑ j (a(j)+z)⁻¹ b(j)‖ < ε.
* For every z ∈ ℂ with Re z ≥ 0, 1_B - F(z) is a unit.
Then there exists D ∈ A with D(1_A - K) = 1_A.

The numerical check used a sum of three decaying exponentials with noncommuting
2-by-2 coefficients and verified the resolvent identity and an 800-step Volterra
convolution recurrence.
-/

open Set Filter

namespace VolterraProof

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem isClosed_maximal (M : Ideal A) (hM : M.IsMaximal) :
    IsClosed (M : Set A) := by
  rcases M.isClosed_or_dense_of_isCoatom hM.1 with h | h
  · exact h
  · obtain ⟨a, hua, ha⟩ := h.inter_open_nonempty {x | IsUnit x} Units.isOpen ⟨1, isUnit_one⟩
    exact False.elim <| hM.ne_top <| (Ideal.eq_top_iff_one M).2 <| by
      obtain ⟨u, rfl⟩ := hua
      simpa using M.mul_mem_left (↑u⁻¹ : A) ha

private def quotientRight (M : Ideal A) (c : A) (hc : ∀ x : A, Commute c x) :
    (A ⧸ M) →ₗ[A] (A ⧸ M) :=
  M.liftQ
    { toFun := fun x => M.mkQ (x * c)
      map_add' := fun x y => by simp [add_mul]
      map_smul' := fun a x => by rw [← map_smul]; change M.mkQ ((a * x) * c) = M.mkQ (a * (x * c)); rw [mul_assoc] }
    (fun x hx => by
      change M.mkQ (x * c) = 0
      rw [M.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← (hc x).eq]
      exact M.mul_mem_left c hx)

private theorem quotientRight_apply (M : Ideal A) (c : A) (hc : ∀ x : A, Commute c x)
    (x : A) :
    quotientRight M c hc (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x * c) := rfl

private noncomputable def quotientRightCLM (M : Ideal A) [IsClosed (M : Set A)]
    (c : A) (hc : ∀ x : A, Commute c x) : (A ⧸ M) →L[ℂ] (A ⧸ M) :=
  (quotientRight M c hc).restrictScalars ℂ |>.mkContinuous ‖c‖ fun q => by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨x, rfl, hx⟩ := Submodule.Quotient.norm_mk_lt q (show 0 < ε / (‖c‖ + 1) by positivity)
    change ‖quotientRight M c hc (Submodule.Quotient.mk x)‖ ≤ _
    rw [quotientRight_apply]
    refine (Submodule.Quotient.norm_mk_le M _).trans ((norm_mul_le x c).trans ?_)
    have haux : ε / (‖c‖ + 1) * ‖c‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx.le (norm_nonneg c)]

private theorem central_scalar_mod_maximal (M : Ideal A) (hM : M.IsMaximal)
    (c : A) (hc : ∀ x : A, Commute c x) :
    ∃ w : ℂ, c - algebraMap ℂ A w ∈ M := by
  letI : IsClosed (M : Set A) := isClosed_maximal M hM
  letI : IsSimpleModule A (A ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM.1
  letI : Nontrivial (A ⧸ M) := IsSimpleModule.nontrivial A (A ⧸ M)
  obtain ⟨w, hw⟩ := spectrum.nonempty (quotientRightCLM M c hc)
  let d : A := algebraMap ℂ A w - c
  have hd (x : A) : Commute d x :=
    (Algebra.commute_algebraMap_left w x).sub_left (hc x)
  have heq : quotientRightCLM M d hd =
      algebraMap ℂ ((A ⧸ M) →L[ℂ] (A ⧸ M)) w - quotientRightCLM M c hc := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change Submodule.Quotient.mk (x * d) =
        w • (Submodule.Quotient.mk x : A ⧸ M) - Submodule.Quotient.mk (x * c)
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
      congr 1
      rw [show d = algebraMap ℂ A w - c from rfl, mul_sub, Algebra.smul_def,
        (Algebra.commute_algebraMap_left w x).eq]
  have hz : quotientRight M d hd = 0 := by
    by_contra h
    have hbij := LinearMap.bijective_of_ne_zero h
    exact (spectrum.mem_iff.mp hw) (heq ▸ ContinuousLinearMap.isUnit_iff_bijective.mpr hbij)
  have hm : d ∈ M := by
    have h := LinearMap.congr_fun hz (Submodule.Quotient.mk (1 : A))
    rw [quotientRight_apply, one_mul, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at h
    exact h
  exact ⟨w, by simpa [d, neg_sub] using M.neg_mem hm⟩

end VolterraProof

namespace VolterraProof

open Set Filter
open scoped BigOperators

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [CompleteSpace A] [NormedRing B] [NormedAlgebra ℂ B]

private theorem scalar_mem_maximal {M : Ideal A} (hM : M.IsMaximal)
    {w : ℂ} (hw : algebraMap ℂ A w ∈ M) : w = 0 := by
  by_contra hn
  apply hM.ne_top
  apply (Ideal.eq_top_iff_one M).2
  have h := M.mul_mem_left (algebraMap ℂ A w⁻¹) hw
  rwa [← map_mul, inv_mul_cancel₀ hn, map_one] at h

private theorem eval_resolvent {M : Ideal A} (hM : M.IsMaximal)
    (hone : ‖(1 : A)‖ ≤ 1) (c : ℝ → A) (val : ℝ → ℂ)
    (hval : ∀ a > 0, c a - algebraMap ℂ A (val a) ∈ M)
    (hnorm : ∀ a > 0, ‖c a‖ ≤ a⁻¹)
    (hres : ∀ a b : ℝ, 0 < a → 0 < b →
      c a - c b = ((b - a : ℝ) : ℂ) • (c a * c b)) :
    (∀ a > 0, val a = 0) ∨
      ∃ z : ℂ, 0 ≤ z.re ∧ ∀ a > 0, val a = ((a : ℂ) + z)⁻¹ := by
  have hnormval (a : ℝ) (ha : 0 < a) : ‖val a‖ ≤ a⁻¹ := by
    apply (spectrum.norm_le_norm_mul_of_mem (a := c a) ?_).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hone).trans (hnorm a ha))
    rw [spectrum.mem_iff]
    intro hu
    obtain ⟨u, hu⟩ := hu
    have hm : (u : A) ∈ M := by
      rw [hu]
      simpa only [neg_sub] using M.neg_mem (hval a ha)
    exact hM.ne_top ((Ideal.eq_top_iff_one M).2 (by
      simpa using M.mul_mem_left (↑u⁻¹ : A) hm))
  have hrel (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      val a - val b = ((b - a : ℝ) : ℂ) * (val a * val b) := by
    have hprod : c a * c b - algebraMap ℂ A (val a * val b) ∈ M := by
      have h₁ := M.mul_mem_left (c a) (hval b hb)
      have h₂ := M.mul_mem_left (algebraMap ℂ A (val b)) (hval a ha)
      convert M.add_mem h₁ h₂ using 1
      rw [map_mul, mul_sub, mul_sub,
        ← (Algebra.commute_algebraMap_left (val b) (c a)).eq,
        (Algebra.commute_algebraMap_left (val b) (algebraMap ℂ A (val a))).eq]
      abel
    apply sub_eq_zero.mp
    apply scalar_mem_maximal hM
    rw [map_sub, map_sub, map_mul]
    have hprod' := M.mul_mem_left (algebraMap ℂ A (((b - a : ℝ) : ℂ))) hprod
    convert M.sub_mem hprod' (M.sub_mem (hval a ha) (hval b hb)) using 1
    rw [mul_sub]
    have hm : algebraMap ℂ A (((b - a : ℝ) : ℂ)) * (c a * c b) = c a - c b :=
      (Algebra.smul_def _ _).symm.trans (hres a b ha hb).symm
    rw [hm]
    abel
  by_cases hv : val 1 = 0
  · exact Or.inl fun a ha => by simpa [hv] using hrel a 1 ha zero_lt_one
  · right
    let z : ℂ := (val 1)⁻¹ - 1
    have hid (a : ℝ) (ha : 0 < a) : val a * ((a : ℂ) + z) = 1 := by
      have h := hrel 1 a zero_lt_one ha
      push_cast at h
      apply (mul_right_cancel₀ hv)
      rw [one_mul, mul_assoc]
      have he : ((a : ℂ) + z) * val 1 = 1 + ((a : ℂ) - 1) * val 1 := by
        rw [show (a : ℂ) + z = (val 1)⁻¹ + ((a : ℂ) - 1) by dsimp [z]; ring,
          add_mul, inv_mul_cancel₀ hv]
      rw [he]
      linear_combination -h
    have heval (a : ℝ) (ha : 0 < a) : val a = ((a : ℂ) + z)⁻¹ := by
      have hne : (a : ℂ) + z ≠ 0 := by
        intro h
        simpa [h] using hid a ha
      apply mul_right_cancel₀ hne
      rw [hid a ha, inv_mul_cancel₀ hne]
    refine ⟨z, ?_, heval⟩
    by_contra! hz
    let a : ℝ := (‖z‖ ^ 2 + 1) / (-(2 * z.re))
    have hp : 0 < -(2 * z.re) := by nlinarith
    have ha : 0 < a := div_pos (by positivity) hp
    have haeq : 2 * a * z.re = -(‖z‖ ^ 2 + 1) := by
      dsimp [a]
      field_simp [ne_of_lt hz]
      <;> ring
    have hineq : a ≤ ‖(a : ℂ) + z‖ := by
      have hi := hnormval a ha
      rw [heval a ha, norm_inv] at hi
      have hpos : 0 < ‖(a : ℂ) + z‖ := by
        apply norm_pos_iff.mpr
        intro h
        simpa [h] using hid a ha
      exact (inv_le_inv₀ hpos ha).mp hi
    have hs : ‖(a : ℂ) + z‖ ^ 2 = a ^ 2 + 2 * a * z.re + ‖z‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add]
      ring
    nlinarith [sq_le_sq' (by linarith [norm_nonneg ((a : ℂ) + z)]) hineq]

private theorem left_inverse_of_resolvent_family
    (hone : ‖(1 : A)‖ ≤ 1) (ι : B →ₐ[ℂ] A) (hι : ∀ b : B, ‖ι b‖ ≤ ‖b‖) (K : A) (F : ℂ → B)
    (c : ℝ → A)
    (hc : ∀ a > 0, ∀ x : A, Commute (c a) x)
    (hnorm : ∀ a > 0, ‖c a‖ ≤ a⁻¹)
    (hres : ∀ a b : ℝ, 0 < a → 0 < b →
      c a - c b = ((b - a : ℝ) : ℂ) • (c a * c b))
    (happrox : ∀ z : ℂ, 0 ≤ z.re → ∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (a : Fin n × Fin m → ℝ) (b : Fin n × Fin m → B), (∀ j, 0 < a j) ∧
        ‖K - ∑ j, ι (b j) * c (a j)‖ < ε ∧
        ‖F z - ∑ j, ((a j : ℂ) + z)⁻¹ • b j‖ < ε)
    (hunit : ∀ z : ℂ, 0 ≤ z.re → IsUnit (1 - F z)) :
    ∃ D : A, D * (1 - K) = 1 := by
  classical
  by_contra! h
  let L : Ideal A := Ideal.span {1 - K}
  have hL : L ≠ ⊤ := by
    intro htop
    exact (Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one L).mp htop)).elim h
  obtain ⟨M, hM, hLM⟩ := L.exists_le_maximal hL
  have hK : 1 - K ∈ M := hLM (Ideal.subset_span (Set.mem_singleton _))
  have hclosed := isClosed_maximal M hM
  have hsc (a : ℝ) (ha : 0 < a) :=
    central_scalar_mod_maximal M hM (c a) (hc a ha)
  choose v hv using hsc
  let val (a : ℝ) := if ha : 0 < a then v a ha else 0
  have hval (a : ℝ) (ha : 0 < a) : c a - algebraMap ℂ A (val a) ∈ M := by
    simpa [val, ha] using hv a ha
  have hsum (n m : ℕ) (a : Fin n × Fin m → ℝ) (b : Fin n × Fin m → B) (ha : ∀ j, 0 < a j) :
      (∑ j, ι (b j) * c (a j)) - ι (∑ j, val (a j) • b j) ∈ M := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply M.sum_mem
    intro j hj
    rw [map_smul, Algebra.smul_def, (Algebra.commute_algebraMap_left _ _).eq, ← mul_sub]
    exact M.mul_mem_left _ (hval _ (ha j))
  rcases eval_resolvent hM hone c val hval hnorm hres with hz | ⟨z, hz, he⟩
  · have hKM : K ∈ M := by
      apply hclosed.closure_subset
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n, m, a, b, ha, hnear, -⟩ := happrox 0 (by simp) ε hε
      refine ⟨∑ j, ι (b j) * c (a j), ?_, by rwa [dist_eq_norm]⟩
      have hv0 (j : Fin n × Fin m) := hz (a j) (ha j)
      change (∑ j, ι (b j) * c (a j)) ∈ M
      simpa only [hv0, zero_smul, Finset.sum_const_zero, map_zero, sub_zero] using hsum n m a b ha
    exact hM.ne_top ((Ideal.eq_top_iff_one M).2 (by simpa using M.add_mem hK hKM))
  · have hKM : K - ι (F z) ∈ M := by
      apply hclosed.closure_subset
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n, m, a, b, ha, hnear, hF⟩ := happrox z hz (ε / 2) (by positivity)
      let P : A := ∑ j, ι (b j) * c (a j)
      let Q : B := ∑ j, ((a j : ℂ) + z)⁻¹ • b j
      refine ⟨P - ι Q, ?_, ?_⟩
      · have hvz (j : Fin n × Fin m) := he (a j) (ha j)
        change P - ι Q ∈ M
        simpa only [P, Q, hvz] using hsum n m a b ha
      · rw [dist_eq_norm, show K - ι (F z) - (P - ι Q) = (K - P) - (ι (F z) - ι Q) by abel,
          ← map_sub]
        exact (norm_sub_le _ _).trans_lt (by linarith [hι (F z - Q)])
    have h1 : 1 - ι (F z) ∈ M := by
      convert M.add_mem hK hKM using 1 <;> abel
    have hu : IsUnit (1 - ι (F z)) := by
      simpa using (hunit z hz).map ι.toMonoidHom
    obtain ⟨u, hu⟩ := hu
    exact hM.ne_top ((Ideal.eq_top_iff_one M).2 (by
      rw [← hu] at h1
      simpa using M.mul_mem_left (↑u⁻¹ : A) h1))

end VolterraProof

open MeasureTheory Set Filter
open scoped Convolution

namespace VolterraProof

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private noncomputable abbrev Space (B : Type*) [NormedAddCommGroup B] := Lp B 1 (volume : Measure ℝ)

private noncomputable def convolutionProduct (f g : Space B) : Space B :=
  ((L1.integrable_coeFn f).integrable_convolution (ContinuousLinearMap.mul ℂ B)
    (L1.integrable_coeFn g)).toL1 _

private theorem convolutionProduct_ae (f g : Space B) :
    convolutionProduct f g =ᵐ[volume]
      (f : ℝ → B) ⋆[ContinuousLinearMap.mul ℂ B, volume] (g : ℝ → B) :=
  Integrable.coeFn_toL1 _

private theorem norm_toL1_integral (f : ℝ → B) (hf : Integrable f) :
    ‖hf.toL1 f‖ = ∫ t, ‖f t‖ := by
  rw [Integrable.norm_toL1_eq_lintegral_enorm,
    integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]

private theorem norm_L1_integral (f : Space B) : ‖f‖ = ∫ t, ‖f t‖ := by
  rw [← norm_toL1_integral _ (L1.integrable_coeFn f)]
  congr 1
  exact (Lp.ext (Integrable.coeFn_toL1 _)).symm

private theorem convolutionProduct_norm_le (f g : Space B) :
    ‖convolutionProduct f g‖ ≤ ‖f‖ * ‖g‖ := by
  let L := ContinuousLinearMap.mul ℂ B
  let R := ContinuousLinearMap.mul ℝ ℝ
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  have hg' := hf.norm.integrable_convolution R hg.norm
  have hm : ∀ᵐ x ∂(volume : Measure ℝ),
      ‖((f : ℝ → B) ⋆[L, volume] (g : ℝ → B)) x‖ ≤
      (((fun t => ‖f t‖) : ℝ → ℝ) ⋆[R, volume] fun t => ‖g t‖) x := by
    filter_upwards [hf.norm.ae_convolution_exists R hg.norm] with x hx
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg
    · exact .of_forall fun _ => norm_nonneg _
    · exact hx
    · exact .of_forall fun t => norm_mul_le (f t) (g (x - t))
  rw [norm_L1_integral f, norm_L1_integral g]
  change _ ≤ R _ _
  rw [← integral_convolution R hf.norm hg.norm]
  unfold convolutionProduct
  rw [norm_toL1_integral]
  exact integral_mono_ae (hf.integrable_convolution L hg).norm hg' hm

private theorem convolutionProduct_add_right (f g h : Space B) :
    convolutionProduct f (g + h) = convolutionProduct f g + convolutionProduct f h := by
  let L := ContinuousLinearMap.mul ℂ B
  apply Lp.ext
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  have hh := L1.integrable_coeFn h
  have hcong := convolution_congr L (μ := (volume : Measure ℝ)) (EventuallyEq.rfl (f := ⇑f)) (Lp.coeFn_add g h)
  filter_upwards [convolutionProduct_ae f (g + h), convolutionProduct_ae f g,
    convolutionProduct_ae f h, Lp.coeFn_add (convolutionProduct f g) (convolutionProduct f h),
    hf.ae_convolution_exists L hg, hf.ae_convolution_exists L hh] with x hx hfg hfh ha hgx hhx
  rw [hx, congrFun hcong x, ha, Pi.add_apply, hfg, hfh]
  exact hgx.distrib_add hhx

private theorem convolutionProduct_smul_right (f g : Space B) (z : ℂ) :
    convolutionProduct f (z • g) = z • convolutionProduct f g := by
  let L := ContinuousLinearMap.mul ℂ B
  apply Lp.ext
  have hcong := convolution_congr L (μ := (volume : Measure ℝ)) (EventuallyEq.rfl (f := ⇑f))
    (Lp.coeFn_smul z g)
  filter_upwards [convolutionProduct_ae f (z • g), convolutionProduct_ae f g,
    Lp.coeFn_smul z (convolutionProduct f g)] with x hx hg hs
  rw [hx, congrFun hcong x, hs, Pi.smul_apply, hg]
  exact congrFun convolution_smul x

private noncomputable def convolutionOperator (f : Space B) : Space B →L[ℂ] Space B :=
  LinearMap.mkContinuous
    { toFun := convolutionProduct f
      map_add' := convolutionProduct_add_right f
      map_smul' := fun z g => convolutionProduct_smul_right f g z }
    ‖f‖ (convolutionProduct_norm_le f)

private theorem convolutionOperator_norm_le (f : Space B) :
    ‖convolutionOperator f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

private theorem convolutionOperator_apply (f g : Space B) :
    convolutionOperator f g = convolutionProduct f g := rfl

private theorem convolutionOperator_add (f g : Space B) :
    convolutionOperator (f + g) = convolutionOperator f + convolutionOperator g := by
  let L := ContinuousLinearMap.mul ℂ B
  ext h : 1
  simp only [ContinuousLinearMap.add_apply, convolutionOperator_apply]
  apply Lp.ext
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  have hh := L1.integrable_coeFn h
  have hcong := convolution_congr L (μ := (volume : Measure ℝ)) (Lp.coeFn_add f g) (EventuallyEq.rfl (f := ⇑h))
  filter_upwards [convolutionProduct_ae (f + g) h, convolutionProduct_ae f h,
    convolutionProduct_ae g h, Lp.coeFn_add (convolutionProduct f h) (convolutionProduct g h),
    hf.ae_convolution_exists L hh, hg.ae_convolution_exists L hh] with x hx hfh hgh ha hfx hgx
  rw [hx, congrFun hcong x, ha, Pi.add_apply, hfh, hgh]
  exact hfx.add_distrib hgx

private theorem convolutionOperator_smul (z : ℂ) (f : Space B) :
    convolutionOperator (z • f) = z • convolutionOperator f := by
  let L := ContinuousLinearMap.mul ℂ B
  ext h : 1
  simp only [ContinuousLinearMap.smul_apply, convolutionOperator_apply]
  apply Lp.ext
  have hcong := convolution_congr L (μ := (volume : Measure ℝ)) (Lp.coeFn_smul z f) (EventuallyEq.rfl (f := ⇑h))
  filter_upwards [convolutionProduct_ae (z • f) h, convolutionProduct_ae f h,
    Lp.coeFn_smul z (convolutionProduct f h)] with x hx hf hs
  rw [hx, congrFun hcong x, hs, Pi.smul_apply, hf]
  exact congrFun smul_convolution x

private noncomputable def convolutionLinear :
    Space B →ₗ[ℂ] (Space B →L[ℂ] Space B) where
  toFun := convolutionOperator
  map_add' := convolutionOperator_add
  map_smul' := convolutionOperator_smul

private theorem convolutionProduct_assoc (f g h : Space B) :
    convolutionProduct (convolutionProduct f g) h =
      convolutionProduct f (convolutionProduct g h) := by
  let L := ContinuousLinearMap.mul ℂ B
  let R := ContinuousLinearMap.mul ℝ ℝ
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  have hh := L1.integrable_coeFn h
  have hleft := convolution_congr L (convolutionProduct_ae f g) (EventuallyEq.rfl (f := ⇑h))
  have hright := convolution_congr L (EventuallyEq.rfl (f := ⇑f)) (convolutionProduct_ae g h)
  apply Lp.ext
  filter_upwards [convolutionProduct_ae (convolutionProduct f g) h,
    convolutionProduct_ae f (convolutionProduct g h),
    hf.norm.ae_convolution_exists R (hg.norm.integrable_convolution R hh.norm)] with x hl hr hx
  rw [hl, congrFun hleft x, hr, congrFun hright x]
  exact convolution_assoc L L L L mul_assoc hf.aestronglyMeasurable hg.aestronglyMeasurable
    hh.aestronglyMeasurable (hf.ae_convolution_exists L hg)
    (hg.norm.ae_convolution_exists R hh.norm) hx

private theorem convolutionOperator_mul (f g : Space B) :
    convolutionOperator (convolutionProduct f g) =
      convolutionOperator f * convolutionOperator g := by
  ext h : 1
  simp only [ContinuousLinearMap.mul_apply, convolutionOperator_apply, convolutionProduct_assoc]

end VolterraProof

namespace VolterraProof

open MeasureTheory Set Filter
open scoped Convolution

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private noncomputable def restrictTimeFun (T : ℝ) (f : Space B) :
    Lp B 1 (volume.restrict (Iic T)) :=
  (L1.integrable_coeFn f).restrict.toL1 f

private theorem restrictTimeFun_ae (T : ℝ) (f : Space B) :
    restrictTimeFun T f =ᵐ[volume.restrict (Iic T)] f := Integrable.coeFn_toL1 _

private noncomputable def restrictTime (T : ℝ) :
    Space B →L[ℂ] Lp B 1 (volume.restrict (Iic T)) := by
  refine LinearMap.mkContinuous
    { toFun := restrictTimeFun T
      map_add' := fun f g => ?_
      map_smul' := fun z f => ?_ }
    1 (fun f => ?_)
  · apply Lp.ext
    filter_upwards [restrictTimeFun_ae T (f + g), restrictTimeFun_ae T f, restrictTimeFun_ae T g,
      Lp.coeFn_add (restrictTimeFun T f) (restrictTimeFun T g),
      ae_mono Measure.restrict_le_self (Lp.coeFn_add f g)] with x hfg hf hg hs hr
    rw [hfg, hs, hr, Pi.add_apply, Pi.add_apply, hf, hg]
  · apply Lp.ext
    filter_upwards [restrictTimeFun_ae T (z • f), restrictTimeFun_ae T f,
      Lp.coeFn_smul z (restrictTimeFun T f),
      ae_mono Measure.restrict_le_self (Lp.coeFn_smul z f)] with x hzf hf hs hr
    simp only [RingHom.id_apply]
    rw [hzf, hs, hr, Pi.smul_apply, Pi.smul_apply, hf]
  · simp only [one_mul]
    rw [norm_L1_integral f]
    change ‖((L1.integrable_coeFn f).restrict (s := Iic T)).toL1 f‖ ≤ _
    rw [Integrable.norm_toL1_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm
      ((L1.integrable_coeFn f).restrict (s := Iic T)).aestronglyMeasurable]
    exact integral_mono_measure Measure.restrict_le_self
      (.of_forall fun x => norm_nonneg _) (L1.integrable_coeFn f).norm

private noncomputable def tail (T : ℝ) : Submodule ℂ (Space B) :=
  (restrictTime T).ker

private theorem mem_tail (T : ℝ) (f : Space B) :
    f ∈ tail T ↔ ∀ᵐ x ∂volume.restrict (Iic T), f x = 0 := by
  change restrictTimeFun T f = 0 ↔ _
  constructor
  · intro h
    exact (restrictTimeFun_ae T f).symm.trans (h ▸ Lp.coeFn_zero _ _ _)
  · intro h
    exact Lp.ext ((restrictTimeFun_ae T f).trans ((show ⇑f =ᵐ[_] (0 : ℝ → B) from h).trans
      (Lp.coeFn_zero _ _ _).symm))

private noncomputable def causal (B : Type*) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] :
    Subalgebra ℂ (Space B →L[ℂ] Space B) where
  carrier := {F | ∀ T : ℝ, ∀ f ∈ tail (B := B) T, F f ∈ tail T}
  zero_mem' T f hf := (tail T).zero_mem
  one_mem' T f hf := hf
  add_mem' hF hG T f hf := (tail T).add_mem (hF T f hf) (hG T f hf)
  mul_mem' hF hG T f hf := hF T _ (hG T f hf)
  algebraMap_mem' z T f hf := (tail T).smul_mem z hf

private theorem isClosed_causal : IsClosed (causal B : Set (Space B →L[ℂ] Space B)) := by
  change IsClosed {F : Space B →L[ℂ] Space B | ∀ T : ℝ, ∀ f ∈ tail (B := B) T, F f ∈ tail T}
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun T => isClosed_iInter fun f => isClosed_iInter fun hf => ?_
  exact (isClosed_singleton.preimage (restrictTime T).continuous).preimage
    ((ContinuousLinearMap.apply ℂ _ f).continuous)

private theorem convolutionOperator_causal (f : Space B)
    (hf : ∀ᵐ x ∂volume.restrict (Iic 0), f x = 0) :
    convolutionOperator f ∈ causal B := by
  intro T g hg
  rw [mem_tail] at hg ⊢
  have hf' := (ae_restrict_iff' measurableSet_Iic).mp hf
  have hg' := (ae_restrict_iff' measurableSet_Iic).mp hg
  have hconv (x : ℝ) (hx : x ≤ T) :
      ((f : ℝ → B) ⋆[ContinuousLinearMap.mul ℂ B, volume] (g : ℝ → B)) x = 0 := by
    rw [convolution_def, ← integral_zero ℝ B]
    apply integral_congr_ae
    have ht := (quasiMeasurePreserving_sub_left_of_right_invariant
      (volume : Measure ℝ) x).ae hg'
    filter_upwards [hf', ht] with t hft hgt
    change f t * g (x - t) = 0
    by_cases h : t ≤ 0
    · rw [hft h, zero_mul]
    · rw [hgt (show x - t ≤ T by linarith), mul_zero]
  filter_upwards [ae_mono Measure.restrict_le_self (convolutionProduct_ae f g),
    ae_restrict_mem (μ := volume) (s := Iic T) measurableSet_Iic] with x hfx hx
  rw [convolutionOperator_apply, hfx, hconv x hx]

private noncomputable def coefficientOperator (b : B) : Space B →L[ℂ] Space B :=
  (ContinuousLinearMap.mul ℂ B b).compLpL 1 volume

private theorem coefficientOperator_ae (b : B) (f : Space B) :
    coefficientOperator b f =ᵐ[volume] fun t => b * f t :=
  (ContinuousLinearMap.mul ℂ B b).coeFn_compLpL f

private theorem coefficientOperator_causal (b : B) :
    coefficientOperator b ∈ causal B := by
  intro T f hf
  rw [mem_tail] at hf ⊢
  filter_upwards [ae_mono Measure.restrict_le_self (coefficientOperator_ae b f), hf] with t h₁ h₂
  rw [h₁, h₂, mul_zero]

private theorem coefficientOperator_norm_le (b : B) :
    ‖coefficientOperator b‖ ≤ ‖b‖ :=
  (ContinuousLinearMap.norm_compLpL_le _).trans (ContinuousLinearMap.opNorm_mul_apply_le _ _ _)

private noncomputable def coefficientAlgHom : B →ₐ[ℂ] (Space B →L[ℂ] Space B) where
  toFun := coefficientOperator
  map_one' := by
    ext f : 1
    apply Lp.ext
    filter_upwards [coefficientOperator_ae (1 : B) f] with t h
    simpa only [one_mul, ContinuousLinearMap.one_apply] using h
  map_mul' b c := by
    ext f : 1
    apply Lp.ext
    filter_upwards [coefficientOperator_ae (b * c) f, coefficientOperator_ae c f,
      coefficientOperator_ae b (coefficientOperator c f)] with t hbc hc hb
    simpa only [ContinuousLinearMap.mul_apply, hbc, hc, hb, mul_assoc]
  map_zero' := by
    ext f : 1
    apply Lp.ext
    filter_upwards [coefficientOperator_ae (0 : B) f, Lp.coeFn_zero B 1 (volume : Measure ℝ)]
      with t h₁ h₂
    simpa only [ContinuousLinearMap.zero_apply, h₁, h₂, zero_mul, Pi.zero_apply]
  map_add' b c := by
    ext f : 1
    apply Lp.ext
    filter_upwards [coefficientOperator_ae (b + c) f, coefficientOperator_ae c f,
      coefficientOperator_ae b f, Lp.coeFn_add (coefficientOperator b f) (coefficientOperator c f)]
      with t hbc hc hb ha
    simpa only [ContinuousLinearMap.add_apply, hbc, hc, hb, ha, Pi.add_apply, add_mul]
  commutes' z := by
    ext f : 1
    apply Lp.ext
    filter_upwards [coefficientOperator_ae (algebraMap ℂ B z) f, Lp.coeFn_smul z f] with t h₁ h₂
    change coefficientOperator (algebraMap ℂ B z) f t = (z • f) t
    rw [h₁, h₂, Pi.smul_apply, Algebra.smul_def]

end VolterraProof

namespace VolterraProof

open MeasureTheory Set Filter
open scoped Convolution

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private noncomputable def expFunction (a : ℝ) (b : B) (t : ℝ) : B :=
  Real.exp (-a * t) • b

private theorem expFunction_integrableOn (a : ℝ) (ha : 0 < a) (b : B) :
    IntegrableOn (expFunction a b) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).smul_const b

private theorem expFunction_integrable (a : ℝ) (ha : 0 < a) (b : B) :
    Integrable ((Ioi 0).indicator (expFunction a b)) :=
  (expFunction_integrableOn a ha b).integrable_indicator measurableSet_Ioi

private noncomputable def expLp (a : ℝ) (ha : 0 < a) (b : B) : Space B :=
  (expFunction_integrable a ha b).toL1 _

private theorem expLp_ae (a : ℝ) (ha : 0 < a) (b : B) :
    expLp a ha b =ᵐ[volume] (Ioi 0).indicator (expFunction a b) :=
  Integrable.coeFn_toL1 _

private theorem expLp_norm (a : ℝ) (ha : 0 < a) (b : B) :
    ‖expLp a ha b‖ = a⁻¹ * ‖b‖ := by
  rw [expLp, norm_toL1_integral]
  simp_rw [norm_indicator_eq_indicator_norm, expFunction, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [integral_indicator measurableSet_Ioi, integral_mul_const,
    integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp

private theorem expLp_causal (a : ℝ) (ha : 0 < a) (b : B) :
    convolutionOperator (expLp a ha b) ∈ causal B := by
  apply convolutionOperator_causal
  filter_upwards [ae_mono Measure.restrict_le_self (expLp_ae a ha b),
    ae_restrict_mem (μ := volume) (s := Iic (0 : ℝ)) measurableSet_Iic] with x h hx
  rw [h, indicator_of_notMem (notMem_Ioi.mpr hx)]

private theorem expLp_mul_comm (a : ℝ) (ha : 0 < a)
    (f : Space B) :
    convolutionProduct (expLp a ha (1 : B)) f =
      convolutionProduct f (expLp a ha (1 : B)) := by
  let L := ContinuousLinearMap.mul ℂ B
  let h := (Ioi 0).indicator (expFunction a (1 : B))
  have h₁ := convolution_congr L (expLp_ae a ha (1 : B)) (EventuallyEq.rfl (f := ⇑f))
  have h₂ := convolution_congr L (EventuallyEq.rfl (f := ⇑f)) (expLp_ae a ha (1 : B))
  apply Lp.ext
  filter_upwards [convolutionProduct_ae (expLp a ha (1 : B)) f,
    convolutionProduct_ae f (expLp a ha (1 : B))] with x hleft hright
  rw [hleft, congrFun h₁ x, hright, congrFun h₂ x, convolution_eq_swap (f := h), convolution_def]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change h (x - t) * f t = f t * h (x - t)
  by_cases ht : 0 < x - t
  · simp [h, ht, expFunction, smul_mul_assoc, ← mul_smul_comm]
  · simp [h, ht]

private theorem expOperator_commute (a : ℝ) (ha : 0 < a) (f : Space B) :
    Commute (convolutionOperator (expLp a ha (1 : B))) (convolutionOperator f) := by
  change _ * _ = _ * _
  rw [← convolutionOperator_mul, ← convolutionOperator_mul, expLp_mul_comm]

private theorem coefficientOperator_convolutionOperator (b : B) (f : Space B) :
    coefficientOperator b * convolutionOperator f = convolutionOperator (coefficientOperator b f) := by
  let L := ContinuousLinearMap.mul ℂ B
  ext g : 1
  simp only [ContinuousLinearMap.mul_apply, convolutionOperator_apply]
  have hc := convolution_congr L (coefficientOperator_ae b f) (EventuallyEq.rfl (f := ⇑g))
  apply Lp.ext
  filter_upwards [convolutionProduct_ae f g, coefficientOperator_ae b (convolutionProduct f g),
    convolutionProduct_ae (coefficientOperator b f) g,
    (L1.integrable_coeFn f).ae_convolution_exists L (L1.integrable_coeFn g)]
    with x hfg hb hbf hi
  rw [hb, hfg, hbf, congrFun hc x]
  change L b (∫ t, L (f t) (g (x - t))) = ∫ t, L (b * f t) (g (x - t))
  rw [← (L b).integral_comp_comm hi]
  congr 1
  funext t
  exact (mul_assoc b (f t) (g (x - t))).symm

private theorem coefficientOperator_expLp (b : B) (a : ℝ) (ha : 0 < a) :
    coefficientOperator b (expLp a ha 1) = expLp a ha b := by
  apply Lp.ext
  filter_upwards [coefficientOperator_ae b (expLp a ha 1), expLp_ae a ha (1 : B),
    expLp_ae a ha b] with x hb hx hy
  rw [hb, hx, hy]
  by_cases ht : 0 < x
  · simp [ht, expFunction, ← mul_smul_comm]
  · simp [ht]

private theorem expOperator_coefficient_commute (a : ℝ) (ha : 0 < a) (b : B) :
    Commute (convolutionOperator (expLp a ha (1 : B))) (coefficientOperator b) := by
  let L := ContinuousLinearMap.mul ℂ B
  let e := expLp a ha (1 : B)
  change convolutionOperator e * coefficientOperator b = coefficientOperator b * convolutionOperator e
  rw [coefficientOperator_convolutionOperator]
  ext f : 1
  simp only [ContinuousLinearMap.mul_apply, convolutionOperator_apply]
  have hc := convolution_congr L (EventuallyEq.rfl (f := ⇑e)) (coefficientOperator_ae b f)
  have hd := convolution_congr L (coefficientOperator_ae b e) (EventuallyEq.rfl (f := ⇑f))
  apply Lp.ext
  filter_upwards [convolutionProduct_ae e (coefficientOperator b f),
    convolutionProduct_ae (coefficientOperator b e) f] with x h₁ h₂
  rw [h₁, congrFun hc x, h₂, congrFun hd x]
  apply integral_congr_ae
  filter_upwards [expLp_ae a ha (1 : B)] with t ht
  change e t * (b * f (x - t)) = (b * e t) * f (x - t)
  rw [← mul_assoc, ht]
  by_cases ht' : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht')]
    change ((Real.exp (-a * t) • (1 : B)) * b) * f (x - t) =
      (b * (Real.exp (-a * t) • (1 : B))) * f (x - t)
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · simp [ht']

private theorem real_smul_eq_complex (d : ℝ) (x : B) :
    d • x = (d : ℂ) • x :=
  (algebraMap_smul ℂ d x).symm

private theorem integral_exp_mul_real (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    (∫ t in 0..x, Real.exp (c * t)) = (Real.exp (c * x) - 1) / c := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp]
  simp [div_eq_mul_inv, mul_comm]

private theorem expLp_resolvent (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    expLp a ha (1 : B) - expLp b hb (1 : B) =
      ((b - a : ℝ) : ℂ) • convolutionProduct (expLp a ha (1 : B)) (expLp b hb (1 : B)) := by
  let L := ContinuousLinearMap.mul ℂ B
  let LR := L.bilinearRestrictScalars ℝ
  have hconv := convolution_congr L (expLp_ae a ha (1 : B)) (expLp_ae b hb (1 : B))
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (expLp a ha (1 : B)) (expLp b hb (1 : B)),
    expLp_ae a ha (1 : B), expLp_ae b hb (1 : B),
    Lp.coeFn_smul (((b - a : ℝ) : ℂ)) (convolutionProduct (expLp a ha (1 : B)) (expLp b hb (1 : B))),
    convolutionProduct_ae (expLp a ha (1 : B)) (expLp b hb (1 : B))] with x hdiff h₁ h₂ hsm hc
  rw [hdiff, Pi.sub_apply, h₁, h₂, hsm, Pi.smul_apply, hc, congrFun hconv x]
  change _ = ((b - a : ℝ) : ℂ) •
    (convolution ((Ioi 0).indicator (expFunction a (1 : B)))
      ((Ioi 0).indicator (expFunction b (1 : B))) LR volume x)
  rw [← posConvolution_eq_convolution_indicator (expFunction a (1 : B))
    (expFunction b (1 : B)) LR volume]
  by_cases hx : 0 < x
  · simp only [hx, mem_Ioi, indicator_of_mem, posConvolution, expFunction]
    rw [← real_smul_eq_complex]
    by_cases hab : b = a
    · simp [hab]
    · have he : ∀ t : ℝ, (Real.exp (-a * t) • (1 : B)) *
          (Real.exp (-b * (x - t)) • (1 : B)) =
          (Real.exp (-b * x) * Real.exp ((b - a) * t)) • (1 : B) := by
        intro t
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      change _ = (b - a) • (∫ t in 0..x,
        (Real.exp (-a * t) • (1 : B)) * (Real.exp (-b * (x - t)) • (1 : B)))
      simp_rw [he]
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
        integral_exp_mul_real (b-a) (sub_ne_zero.mpr hab), ← sub_smul, smul_smul]
      have hh : Real.exp (-a * x) = Real.exp (-b * x) * Real.exp ((b - a) * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      congr 1
      rw [hh]
      field_simp [sub_ne_zero.mpr hab]
  · simp [posConvolution, hx]

end VolterraProof

namespace VolterraProof

open MeasureTheory Set Filter
open scoped Convolution

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private noncomputable def positiveKernel (k : ℝ → B)
    (hk : IntegrableOn k (Ioi (0 : ℝ))) : Space B :=
  (hk.integrable_indicator measurableSet_Ioi).toL1 ((Ioi 0).indicator k)

private theorem truncated_convolution (k r : ℝ → B) (T x : ℝ) (hxT : x ≤ T) :
    (((Ioi 0).indicator k) ⋆[ContinuousLinearMap.mul ℂ B, volume]
      ((Ioc 0 T).indicator r)) x =
      if 0 < x then ∫ s in 0..x, k (x - s) * r s else 0 := by
  rw [convolution_eq_swap]
  by_cases hx : 0 < x
  · rw [if_pos hx, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro s
    change (Ioi (0 : ℝ)).indicator k (x - s) * (Ioc 0 T).indicator r s = _
    by_cases hs : s ∈ Ioo (0 : ℝ) x
    · rw [indicator_of_mem hs, indicator_of_mem (show x - s ∈ Ioi (0 : ℝ) from by show 0 < x - s; linarith [hs.2]),
        indicator_of_mem (show s ∈ Ioc 0 T from ⟨hs.1, hs.2.le.trans hxT⟩)]
    · rw [indicator_of_notMem hs]
      by_cases h : 0 < s
      · rw [indicator_of_notMem (show x - s ∉ Ioi (0 : ℝ) from
          fun ht => hs ⟨h, by linarith [show 0 < x - s from ht]⟩), zero_mul]
      · rw [indicator_of_notMem (show s ∉ Ioc (0 : ℝ) T from fun ht => h ht.1), mul_zero]
  · rw [if_neg hx, ← integral_zero ℝ B]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro s
    change (Ioi (0 : ℝ)).indicator k (x - s) * (Ioc 0 T).indicator r s = _
    by_cases h : 0 < s
    · rw [indicator_of_notMem (show x - s ∉ Ioi (0 : ℝ) from
        fun ht => hx (by linarith [show 0 < x - s from ht])), zero_mul]
    · rw [indicator_of_notMem (show s ∉ Ioc (0 : ℝ) T from fun ht => h ht.1), mul_zero]

private theorem integrable_of_causal_inverse (k r : ℝ → B)
    (hk : IntegrableOn k (Ioi (0 : ℝ)))
    (hr : ∀ T ≥ 0, IntegrableOn r (Icc 0 T))
    (heq : ∀ x > 0, r x = k x + ∫ s in 0..x, k (x - s) * r s)
    (D : causal B)
    (hD : (D : Space B →L[ℂ] Space B) * (1 - convolutionOperator (positiveKernel k hk)) = 1) :
    IntegrableOn r (Ioi (0 : ℝ)) := by
  let f := positiveKernel k hk
  let d : Space B := D.val f
  have hf : ⇑f =ᵐ[volume] (Ioi 0).indicator k := Integrable.coeFn_toL1 _
  have hloc (T : ℝ) (hT : 0 ≤ T) : ⇑d =ᵐ[volume.restrict (Ioc 0 T)] r := by
    have hir : Integrable ((Ioc 0 T).indicator r) volume :=
      ((hr T hT).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
    let g : Space B := hir.toL1 _
    have hg : ⇑g =ᵐ[volume] (Ioc 0 T).indicator r := Integrable.coeFn_toL1 _
    have hconv := convolution_congr (ContinuousLinearMap.mul ℂ B) hf hg
    have ht : g - convolutionOperator f g - f ∈ tail T := by
      rw [mem_tail]
      filter_upwards [ae_mono Measure.restrict_le_self hf, ae_mono Measure.restrict_le_self hg, ae_restrict_mem (μ := volume) (s := Iic T) measurableSet_Iic,
        ae_mono Measure.restrict_le_self (Lp.coeFn_sub (g - convolutionOperator f g) f),
        ae_mono Measure.restrict_le_self (Lp.coeFn_sub g (convolutionOperator f g)),
        ae_mono Measure.restrict_le_self (convolutionProduct_ae f g)] with x hfx hgx hx h₁ h₂ h₃
      change x ≤ T at hx
      change convolutionOperator f g x = _ at h₃
      rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, hgx, h₃, congrFun hconv x,
        truncated_convolution k r T x hx, hfx]
      by_cases h : 0 < x
      · rw [if_pos h, indicator_of_mem (show x ∈ Ioc 0 T from ⟨h, hx⟩),
          indicator_of_mem (show x ∈ Ioi 0 from h), heq x h]
        abel
      · rw [if_neg h, indicator_of_notMem (show x ∉ Ioc 0 T from fun hx => h hx.1),
          indicator_of_notMem (show x ∉ Ioi 0 from h), sub_zero, sub_zero]
    have hDt := D.property T _ ht
    have hDg := congrArg (fun F : Space B →L[ℂ] Space B => F g) hD
    change D.val (g - convolutionOperator f g) = g at hDg
    change D.val (g - convolutionOperator f g - f) ∈ tail T at hDt
    rw [map_sub, hDg] at hDt
    change g - d ∈ tail T at hDt
    rw [mem_tail] at hDt
    have hrle : volume.restrict (Ioc 0 T) ≤ volume.restrict (Iic T) :=
      Measure.restrict_mono (fun _ hx => hx.2) le_rfl
    filter_upwards [ae_mono hrle hDt,
      ae_mono Measure.restrict_le_self (Lp.coeFn_sub g d),
      ae_mono Measure.restrict_le_self hg,
      ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with x hz hs hgx hx
    rw [hs, Pi.sub_apply, hgx, indicator_of_mem hx, sub_eq_zero] at hz
    exact hz.symm
  have hcover : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, h, hn⟩⟩
  have hae : ⇑d =ᵐ[volume.restrict (Ioi 0)] r := by
    rw [← hcover, ae_eq_restrict_iUnion_iff]
    exact fun n => hloc n (Nat.cast_nonneg n)
  exact (L1.integrable_coeFn d).restrict.congr hae

end VolterraProof

namespace VolterraProof

open MeasureTheory Set Filter
open scoped BigOperators Convolution

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private noncomputable def laplaceOn (k : ℝ → B) (z : ℂ) : B :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) • k t

private theorem laplace_integrable (k : ℝ → B) (hk : IntegrableOn k (Ioi (0 : ℝ)))
    (z : ℂ) (hz : 0 ≤ z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • k t) (Ioi (0 : ℝ)) := by
  refine hk.norm.mono' ((by fun_prop : Continuous
    (fun t : ℝ => Complex.exp (-z * (t : ℂ)))).aestronglyMeasurable.smul hk.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
  rw [norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, mul_zero, sub_zero, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hz ht.le)

private theorem laplaceOn_norm_le (k : ℝ → B) (hk : IntegrableOn k (Ioi (0 : ℝ)))
    (z : ℂ) (hz : 0 ≤ z.re) :
    ‖laplaceOn k z‖ ≤ ∫ t in Ioi (0 : ℝ), ‖k t‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (laplace_integrable k hk z hz).norm hk.norm
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
  rw [norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, mul_zero, sub_zero, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hz ht.le)

private theorem laplaceOn_exp (a : ℝ) (ha : 0 < a) (b : B) (z : ℂ) (hz : 0 ≤ z.re) :
    laplaceOn (expFunction a b) z = ((a : ℂ) + z)⁻¹ • b := by
  have hneg : (-((a : ℂ) + z)).re < 0 := by
    rw [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith
  unfold laplaceOn
  calc
    _ = ∫ t in Ioi (0 : ℝ), Complex.exp (-((a : ℂ) + z) * (t : ℂ)) • b := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      change Complex.exp (-z * (t : ℂ)) • (Real.exp (-a * t) • b) = _
      rw [real_smul_eq_complex, smul_smul, Complex.ofReal_exp,
        Complex.ofReal_mul, Complex.ofReal_neg, ← Complex.exp_add]
      congr 2
      ring
    _ = ((a : ℂ) + z)⁻¹ • b := by
      rw [integral_smul_const, integral_exp_mul_complex_Ioi hneg]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

private theorem laplaceOn_sub (k p : ℝ → B) (hk : IntegrableOn k (Ioi (0 : ℝ)))
    (hp : IntegrableOn p (Ioi (0 : ℝ))) (z : ℂ) (hz : 0 ≤ z.re) :
    laplaceOn (fun t => k t - p t) z = laplaceOn k z - laplaceOn p z := by
  unfold laplaceOn
  simp_rw [smul_sub]
  exact integral_sub (laplace_integrable k hk z hz) (laplace_integrable p hp z hz)

private noncomputable def expCentralizer (B : Type*) [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] : Subalgebra ℂ (Space B →L[ℂ] Space B) :=
  causal B ⊓ Subalgebra.centralizer ℂ
    (range fun a : {a : ℝ // 0 < a} => convolutionOperator (expLp a.1 a.2 (1 : B)))


private theorem mem_expCentralizer (F : Space B →L[ℂ] Space B) :
    F ∈ expCentralizer B ↔ F ∈ causal B ∧
      ∀ a : ℝ, ∀ ha : 0 < a, Commute (convolutionOperator (expLp a ha (1 : B))) F := by
  change F ∈ causal B ∧ F ∈ Subalgebra.centralizer ℂ _ ↔ _
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro ⟨h, h'⟩
    exact ⟨h, fun a ha => h' _ ⟨⟨a, ha⟩, rfl⟩⟩
  · intro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rintro x ⟨⟨a, ha⟩, rfl⟩
    exact h' a ha

private theorem isClosed_expCentralizer :
    IsClosed (expCentralizer B : Set (Space B →L[ℂ] Space B)) := by
  change IsClosed {F : Space B →L[ℂ] Space B | F ∈ expCentralizer B}
  simp only [mem_expCentralizer, Commute, SemiconjBy, Set.setOf_and, Set.setOf_forall]
  refine isClosed_causal.inter (isClosed_iInter fun a => isClosed_iInter fun ha => ?_)
  let L := ContinuousLinearMap.mul ℂ (Space B →L[ℂ] Space B)
  exact isClosed_eq (L (convolutionOperator (expLp a ha (1 : B)))).continuous
    (L.flip (convolutionOperator (expLp a ha (1 : B)))).continuous

private noncomputable def centralExp (a : ℝ) : expCentralizer B :=
  if ha : 0 < a then
    ⟨convolutionOperator (expLp a ha 1), (mem_expCentralizer _).2
      ⟨expLp_causal a ha 1, fun b hb => expOperator_commute b hb _⟩⟩
  else 0

private theorem centralExp_val (a : ℝ) (ha : 0 < a) :
    (centralExp (B := B) a).val = convolutionOperator (expLp a ha 1) := by
  simp [centralExp, ha]

private noncomputable def centralCoefficient : B →ₐ[ℂ] expCentralizer B :=
  coefficientAlgHom.codRestrict _ fun b =>
    (mem_expCentralizer _).2 ⟨coefficientOperator_causal b, fun a ha =>
      expOperator_coefficient_commute a ha b⟩

private theorem centralExp_resolvent (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    centralExp (B := B) a - centralExp b =
       ((b - a : ℝ) : ℂ) • (centralExp a * centralExp b) := by
  apply Subtype.ext
  change (centralExp (B := B) a).val - (centralExp (B := B) b).val =
    ((b - a : ℝ) : ℂ) • ((centralExp (B := B) a).val * (centralExp (B := B) b).val)
  rw [centralExp_val a ha, centralExp_val b hb, ← convolutionOperator_mul]
  have h := congrArg (convolutionLinear (B := B)) (expLp_resolvent (B := B) a b ha hb)
  rw [map_sub, map_smul] at h
  exact h

private theorem exponential_approximation (k : ℝ → B)
    (hk : IntegrableOn k (Ioi (0 : ℝ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n m : ℕ) (a : Fin n × Fin m → ℝ) (b : Fin n × Fin m → B), (∀ j, 0 < a j) ∧
    (∫ t in Ioi (0 : ℝ), ‖k t - ∑ j, expFunction (a j) (b j) t‖) < ε := by
  classical
  let η := ε / 3
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨g, hg, hkg, hgc, hgi⟩ :=
    (hk.integrable_indicator measurableSet_Ioi).exists_hasCompactSupport_integral_sub_le hη
  obtain ⟨M, hM⟩ := hg.isCompact.bddAbove
  let R := max M 0 + 1
  have hg0 (t : ℝ) (ht : R ≤ t) : g t = 0 := by
    by_contra hn
    have he := hM (subset_tsupport g (show t ∈ Function.support g from hn))
    have := le_max_left M (0 : ℝ)
    dsimp [R] at ht
    linarith
  let δ := Real.exp (-R)
  let X (u : unitInterval) : ℝ := max (u : ℝ) δ
  have hXpos (u : unitInterval) : 0 < X u :=
    (Real.exp_pos _).trans_le (le_max_right _ _)
  have hX : Continuous X := continuous_subtype_val.max continuous_const
  have hlog : Continuous (fun u => Real.log (X u)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (Real.continuousAt_log (hXpos u).ne').comp hX.continuousAt
  let F : C(unitInterval, B) :=
    ⟨fun u => (X u)⁻¹ • g (-Real.log (X u)),
     (hX.inv₀ fun u => (hXpos u).ne').smul (hgc.comp hlog.neg)⟩
  let U (t : ℝ) (ht : 0 < t) : unitInterval :=
    ⟨Real.exp (-t), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)⟩
  have hF (t : ℝ) (ht : 0 < t) : Real.exp (-t) • F (U t ht) = g t := by
    change Real.exp (-t) • ((max (Real.exp (-t)) δ)⁻¹ •
      g (-Real.log (max (Real.exp (-t)) δ))) = g t
    by_cases htR : t ≤ R
    · have hh : δ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      rw [max_eq_left hh, Real.log_exp, neg_neg, smul_smul,
        mul_inv_cancel₀ (Real.exp_pos _).ne', one_smul]
    · have hh : Real.exp (-t) ≤ δ := Real.exp_le_exp.mpr (by linarith)
      rw [max_eq_right hh, show Real.log δ = -R from Real.log_exp _, neg_neg,
        hg0 R le_rfl, hg0 t (le_of_not_ge htR), smul_zero, smul_zero]
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp (bernsteinApproximation_uniform F)) η hη
  have hBern (u : unitInterval) : ‖F u - bernsteinApproximation n F u‖ ≤ η := by
    have hu := (bernsteinApproximation n F - F).norm_coe_le_norm u
    have hn' := hn n le_rfl
    rw [dist_eq_norm] at hn'
    exact (by simpa only [ContinuousMap.sub_apply, norm_sub_rev] using
      hu.trans hn'.le)
  let P (j : Fin (n + 1)) := bernsteinPolynomial ℝ n j
  let m := (Finset.univ.sup fun j => (P j).natDegree) + 1
  let a (j : Fin (n + 1) × Fin m) : ℝ := (j.2.val : ℝ) + 1
  let b (j : Fin (n + 1) × Fin m) : B := (P j.1).coeff j.2 • F (bernstein.z j.1)
  have ha (j : Fin (n + 1) × Fin m) : 0 < a j := by dsimp [a]; positivity
  let p : ℝ → B := fun t => ∑ j, expFunction (a j) (b j) t
  have hP (t : ℝ) (ht : 0 < t) : p t = Real.exp (-t) • bernsteinApproximation n F (U t ht) := by
    rw [bernsteinApproximation, ContinuousMap.sum_apply, Finset.smul_sum]
    change (∑ j, expFunction (a j) (b j) t) =
      ∑ j : Fin (n + 1), Real.exp (-t) •
        ((P j).eval (Real.exp (-t)) • F (bernstein.z j))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j hj
    have hdeg : (P j).natDegree < m :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (P j).natDegree) hj)
    rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range,
      Finset.sum_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [expFunction, a, b, smul_smul]
    congr 1
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    ring_nf
  have hp : IntegrableOn p (Ioi (0 : ℝ)) :=
    integrable_finset_sum _ fun j _ => expFunction_integrableOn _ (ha j) _
  have hkg' : (∫ t in Ioi (0 : ℝ), ‖k t - g t‖) ≤ η := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), ‖(Ioi (0 : ℝ)).indicator k t - g t‖ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change ‖k t - g t‖ = ‖(Ioi 0).indicator k t - g t‖
        rw [indicator_of_mem ht]
      _ ≤ ∫ t, ‖(Ioi (0 : ℝ)).indicator k t - g t‖ :=
        integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => norm_nonneg _)
          ((hk.integrable_indicator measurableSet_Ioi).sub hgi).norm
      _ ≤ η := hkg
  have hExp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi (0 : ℝ)) := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hgp : (∫ t in Ioi (0 : ℝ), ‖g t - p t‖) ≤ η := by
    calc
      _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * η := by
        apply integral_mono_ae (hgi.restrict.sub hp).norm (hExp.mul_const η)
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
          with t ht
        change ‖g t - p t‖ ≤ _
        rw [hP t ht, ← hF t ht, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hBern _) (Real.exp_pos _).le
      _ = η := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  refine ⟨n + 1, m, a, b, ha, ?_⟩
  change (∫ t in Ioi (0 : ℝ), ‖k t - p t‖) < ε
  have hkgI := (hk.sub hgi.restrict).norm
  have hgpI := (hgi.restrict.sub hp).norm
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), (‖k t - g t‖ + ‖g t - p t‖) :=
      integral_mono (hk.sub hp).norm (hkgI.add hgpI)
        (fun t => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ η + η := by
      change (∫ t in Ioi (0 : ℝ), (‖(k - g) t‖ + ‖(g - p) t‖)) ≤ _
      rw [integral_add hkgI hgpI]
      exact add_le_add hkg' hgp
    _ < ε := by dsimp [η]; linarith

private theorem convolution_approximation (k : ℝ → B)
    (hk : IntegrableOn k (Ioi (0 : ℝ))) (ε : ℝ) {n m : ℕ}
    (a : Fin n × Fin m → ℝ) (b : Fin n × Fin m → B) (ha : ∀ j, 0 < a j)
    (herr : (∫ t in Ioi (0 : ℝ), ‖k t - ∑ j, expFunction (a j) (b j) t‖) < ε) :
    ‖convolutionOperator (positiveKernel k hk) -
      (∑ j, centralCoefficient (b j) * centralExp (a j) : expCentralizer B).val‖ < ε := by
  classical
  let f := positiveKernel k hk
  have hf : ⇑f =ᵐ[volume] (Ioi 0).indicator k := Integrable.coeFn_toL1 _
  let s : Space B := ∑ j, expLp (a j) (ha j) (b j)
  have hsum : ⇑s =ᵐ[volume] fun t => ((Ioi 0).indicator
      (fun t => ∑ j, expFunction (a j) (b j) t)) t := by
    change ⇑(∑ j ∈ Finset.univ, expLp (a j) (ha j) (b j)) =ᵐ[volume] _
    have hs (u : Finset (Fin n × Fin m)) :
        ⇑(∑ j ∈ u, expLp (a j) (ha j) (b j)) =ᵐ[volume]
          fun t => ∑ j ∈ u, expLp (a j) (ha j) (b j) t := by
      induction u using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero B 1 (volume : Measure ℝ)
      | @insert j u hj ih =>
        simp only [Finset.sum_insert hj]
        filter_upwards [Lp.coeFn_add (expLp (a j) (ha j) (b j))
          (∑ l ∈ u, expLp (a l) (ha l) (b l)), ih] with t hadd hu
        rw [hadd, Pi.add_apply, hu]
    refine (hs Finset.univ).trans ?_
    have he : ∀ᵐ t ∂volume, ∀ j, expLp (a j) (ha j) (b j) t =
        (Ioi (0 : ℝ)).indicator (expFunction (a j) (b j)) t :=
      ae_all_iff.mpr fun j => expLp_ae _ _ _
    filter_upwards [he] with t ht
    simp only [ht]
    by_cases h : 0 < t <;> simp [h]
  have hdist : ‖f - s‖ < ε := by
    rw [norm_L1_integral]
    convert herr using 1
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hf, hsum, Lp.coeFn_sub f s] with t ht hs hd
    rw [hd, Pi.sub_apply, ht, hs]
    by_cases h : 0 < t <;> simp [h]
  have hS : ((∑ j, centralCoefficient (b j) * centralExp (a j) :
      expCentralizer B)).val = convolutionOperator s := by
    change (expCentralizer B).val (∑ j, _) = _
    rw [map_sum]
    change _ = convolutionLinear s
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change coefficientOperator (b j) * (centralExp (B := B) (a j)).val =
      convolutionOperator (expLp (a j) (ha j) (b j))
    rw [centralExp_val _ (ha j), coefficientOperator_convolutionOperator,
      coefficientOperator_expLp]
  change ‖convolutionOperator f - _‖ < ε
  rw [hS]
  change ‖convolutionLinear f - convolutionLinear s‖ < ε
  rw [← map_sub]
  exact (convolutionOperator_norm_le (f - s)).trans_lt hdist

private theorem laplace_approximation (k : ℝ → B)
    (hk : IntegrableOn k (Ioi (0 : ℝ))) (z : ℂ) (hz : 0 ≤ z.re) (ε : ℝ) {n m : ℕ}
    (a : Fin n × Fin m → ℝ) (b : Fin n × Fin m → B) (ha : ∀ j, 0 < a j)
    (herr : (∫ t in Ioi (0 : ℝ), ‖k t - ∑ j, expFunction (a j) (b j) t‖) < ε) :
    ‖laplaceOn k z - ∑ j, ((a j : ℂ) + z)⁻¹ • b j‖ < ε := by
  let p : ℝ → B := fun t => ∑ j, expFunction (a j) (b j) t
  have hp : IntegrableOn p (Ioi (0 : ℝ)) :=
    integrable_finset_sum _ fun j _ => expFunction_integrableOn _ (ha j) _
  have hL : laplaceOn p z = ∑ j, ((a j : ℂ) + z)⁻¹ • b j := by
    unfold laplaceOn
    simp only [p, Finset.smul_sum]
    have hi (j : Fin n × Fin m) : Integrable
        (fun t : ℝ => Complex.exp (-z * (t : ℂ)) • expFunction (a j) (b j) t)
        (volume.restrict (Ioi 0)) :=
      laplace_integrable _ (expFunction_integrableOn _ (ha j) _) z hz
    rw [integral_finset_sum _ (fun j _ => hi j)]
    exact Finset.sum_congr rfl fun j _ => laplaceOn_exp _ (ha j) _ z hz
  rw [← hL, ← laplaceOn_sub k p hk hp z hz]
  exact (laplaceOn_norm_le _ (hk.sub hp) z hz).trans_lt herr

private theorem positiveKernel_support (k : ℝ → B)
    (hk : IntegrableOn k (Ioi (0 : ℝ))) :
    ∀ᵐ x ∂volume.restrict (Iic (0 : ℝ)), positiveKernel k hk x = 0 := by
  have hf : ⇑(positiveKernel k hk) =ᵐ[volume] (Ioi 0).indicator k :=
    Integrable.coeFn_toL1 _
  filter_upwards [ae_mono Measure.restrict_le_self hf,
    ae_restrict_mem (μ := volume) (s := Iic (0 : ℝ)) measurableSet_Iic] with x hx h
  rw [hx, indicator_of_notMem (notMem_Ioi.mpr h)]

private noncomputable def centralKernel (k : ℝ → B)
    (hk : IntegrableOn k (Ioi (0 : ℝ))) : expCentralizer B :=
  ⟨convolutionOperator (positiveKernel k hk), (mem_expCentralizer _).2
    ⟨convolutionOperator_causal _ (positiveKernel_support k hk),
      fun a ha => expOperator_commute a ha _⟩⟩

private theorem centralExp_commute (a : ℝ) (ha : 0 < a) (F : expCentralizer B) :
    Commute (centralExp a) F := by
  apply Subtype.ext
  change (centralExp a).val * F.val = F.val * (centralExp a).val
  rw [centralExp_val a ha]
  exact ((mem_expCentralizer _).1 F.property).2 a ha

private theorem centralExp_norm (hone : ‖(1 : B)‖ ≤ 1) (a : ℝ) (ha : 0 < a) :
    ‖centralExp (B := B) a‖ ≤ a⁻¹ := by
  change ‖(centralExp (B := B) a).val‖ ≤ _
  rw [centralExp_val a ha]
  refine (convolutionOperator_norm_le _).trans ?_
  rw [expLp_norm]
  exact mul_le_of_le_one_right (inv_nonneg.mpr ha.le) hone

private theorem centralKernel_approximation (k : ℝ → B) (hk : IntegrableOn k (Ioi (0 : ℝ)))
    (z : ℂ) (hz : 0 ≤ z.re) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n m : ℕ) (a : Fin n × Fin m → ℝ) (b : Fin n × Fin m → B), (∀ j, 0 < a j) ∧
      ‖centralKernel k hk - ∑ j, centralCoefficient (b j) * centralExp (a j)‖ < ε ∧
      ‖laplaceOn k z - ∑ j, ((a j : ℂ) + z)⁻¹ • b j‖ < ε := by
  obtain ⟨n, m, a, b, ha, herr⟩ := exponential_approximation k hk ε hε
  refine ⟨n, m, a, b, ha, ?_, ?_⟩
  · exact convolution_approximation k hk ε a b ha herr
  · exact laplace_approximation k hk z hz ε a b ha herr

private theorem left_inverse_centralKernel (k : ℝ → B)
    (hk : IntegrableOn k (Ioi (0 : ℝ))) (hone : ‖(1 : B)‖ ≤ 1)
    (hunit : ∀ z : ℂ, 0 ≤ z.re → IsUnit (1 - laplaceOn k z)) :
    ∃ D : expCentralizer B, D * (1 - centralKernel k hk) = 1 := by
  letI : CompleteSpace (expCentralizer B) := isClosed_expCentralizer.completeSpace_coe
  have h1 : ‖(1 : expCentralizer B)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hcoeff (b : B) : ‖centralCoefficient b‖ ≤ ‖b‖ := coefficientOperator_norm_le b
  refine left_inverse_of_resolvent_family (A := expCentralizer B) (B := B)
    h1 (centralCoefficient (B := B)) hcoeff (centralKernel k hk) (laplaceOn k)
    (centralExp (B := B)) ?_ ?_ ?_ ?_ hunit
  · exact centralExp_commute (B := B)
  · exact centralExp_norm (B := B) hone
  · exact centralExp_resolvent (B := B)
  · exact centralKernel_approximation k hk

private theorem left_inverse_positiveKernel (k : ℝ → B)
    (hk : IntegrableOn k (Ioi (0 : ℝ))) (hone : ‖(1 : B)‖ ≤ 1)
    (hunit : ∀ z : ℂ, 0 ≤ z.re → IsUnit (1 - laplaceOn k z)) :
    ∃ D : causal B,
      (D : Space B →L[ℂ] Space B) * (1 - convolutionOperator (positiveKernel k hk)) = 1 := by
  obtain ⟨D, hD⟩ := left_inverse_centralKernel k hk hone hunit
  refine ⟨⟨D.val, ((mem_expCentralizer _).1 D.property).1⟩, ?_⟩
  have hval := congrArg (fun x : expCentralizer B => x.val) hD
  change D.val * (1 - convolutionOperator (positiveKernel k hk)) = 1 at hval
  exact hval

end VolterraProof

theorem OMA.solution : type_of% @OMA.S_mo_443105.main := by
  intro E _ _ _ k r _ hk hr _ heq hunit
  have hk' := (integrableOn_Ici_iff_integrableOn_Ioi (f := k) (b := (0 : ℝ))
    (μ := volume) (by finiteness)).mp hk
  have hunit' (z : ℂ) (hz : 0 ≤ z.re) : IsUnit (1 - VolterraProof.laplaceOn k z) := by
    simpa only [OMA.S_mo_443105.laplaceTransform, VolterraProof.laplaceOn,
      MeasureTheory.integral_Ici_eq_integral_Ioi] using hunit z hz
  obtain ⟨D, hD⟩ := VolterraProof.left_inverse_positiveKernel k hk'
    ContinuousLinearMap.norm_id_le hunit'
  apply (integrableOn_Ici_iff_integrableOn_Ioi (f := r) (b := (0 : ℝ))
    (μ := volume) (by finiteness)).mpr
  apply VolterraProof.integrable_of_causal_inverse k r hk' hr _ D hD
  intro x hx
  exact heq x hx.le
