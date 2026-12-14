import OMAStatements.S_mo_440761

/-
Crux: holomorphic one-forms on a compact Kähler manifold are closed.

For every p k : ℕ and X : Type*, let E = Model p k and assume TopologicalSpace X,
T2Space X, SecondCountableTopology X, CompactSpace X, ChartedSpace E X, and
IsManifold 𝓘(ℂ, E) ω X. Suppose HasKahlerMetric E X. For each a : X write
e_a = chartAt E a. For every α : X → E → (E →L[ℂ] Coordinates k), suppose
  ∀ a : X, AnalyticOnNhd ℂ (α a) e_a.target
and
  ∀ (a b : X) (z : E), z ∈ e_a.target → e_a.symm z ∈ e_b.source →
    let f : E → E := e_b ∘ e_a.symm
    α a z = (α b (f z)).comp (fderiv ℂ f z).
Then
  ∀ (a : X) (z : E), z ∈ e_a.target → ∀ u v : E,
    fderiv ℂ (α a) z u v = fderiv ℂ (α a) z v u.
-/

open OMA.S_mo_440761
open Filter Set Function MeasureTheory
open scoped ContDiff Manifold Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

private theorem kahlerLinearSkew (B : E →L[ℝ] E →L[ℝ] ℝ)
    (inv : ∀ u v, B (Complex.I • u) (Complex.I • v) = B u v) (u v : E) :
    B (Complex.I • u) v = -B u (Complex.I • v) := by
  have h := inv u (Complex.I • v)
  simpa only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_eq_iff_eq_neg] using h

private theorem kahlerKoszul (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (sym : ∀ r u v, D r u v = D r v u)
    (inv : ∀ r u v, D r (Complex.I • u) (Complex.I • v) = D r u v)
    (closed : ∀ u v w, D u (Complex.I • v) w + D v (Complex.I • w) u +
      D w (Complex.I • u) v = 0) (u v w : E) :
    D u (Complex.I • v) w + D (Complex.I • v) u w - D w u (Complex.I • v) =
      -(D u v (Complex.I • w) + D v u (Complex.I • w) - D (Complex.I • w) u v) := by
  have h₁ := closed (Complex.I • v) u (Complex.I • w)
  have h₂ := closed v u w
  simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
    ContinuousLinearMap.neg_apply, inv] at h₁
  linarith only [h₁, h₂, kahlerLinearSkew (D u) (inv u) v w,
    kahlerLinearSkew (D v) (inv v) u w, sym u w (Complex.I • v),
    sym u (Complex.I • w) v, sym (Complex.I • w) v u, sym w (Complex.I • v) u,
    sym v (Complex.I • u) w]

private theorem fderivMetricEval {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hg : DifferentiableAt ℝ g z) (u v w : E) :
    fderiv ℝ (fun y => g y v w) z u = fderiv ℝ g z u v w := by
  let A : E → E →L[ℝ] ℝ := fun y => g y v
  have hA : DifferentiableAt ℝ A z :=
    hg.clm_apply (differentiableAt_const v)
  have hA' : fderiv ℝ A z = (fderiv ℝ g z).flip v := by
    simpa [A] using fderiv_clm_apply hg (differentiableAt_const (c := v))
  have hB : fderiv ℝ (fun y => A y w) z = (fderiv ℝ A z).flip w := by
    simpa using fderiv_clm_apply hA (differentiableAt_const (c := w))
  change fderiv ℝ (fun y => A y w) z u = _
  rw [hB, hA']
  rfl

private theorem differentiateHermitian
    {s : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hs : s ∈ 𝓝 z) (hg : DifferentiableAt ℝ g z)
    (hHerm : ∀ y ∈ s, ∀ u v, g y u v = g y v u ∧
      g y (Complex.I • u) (Complex.I • v) = g y u v) :
    (∀ r u v, fderiv ℝ g z r u v = fderiv ℝ g z r v u) ∧
    ∀ r u v, fderiv ℝ g z r (Complex.I • u) (Complex.I • v) = fderiv ℝ g z r u v := by
  constructor
  · intro r u v
    have h : (fun y => g y u v) =ᶠ[𝓝 z] fun y => g y v u := by
      filter_upwards [hs] with y hy using (hHerm y hy u v).1
    rw [← fderivMetricEval hg r u v, ← fderivMetricEval hg r v u, h.fderiv_eq]
  · intro r u v
    have h : (fun y => g y (Complex.I • u) (Complex.I • v)) =ᶠ[𝓝 z] fun y => g y u v := by
      filter_upwards [hs] with y hy using (hHerm y hy u v).2
    rw [← fderivMetricEval hg r (Complex.I • u) (Complex.I • v),
      ← fderivMetricEval hg r u v, h.fderiv_eq]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private noncomputable def complexStructure : E ≃ₗ[ℝ] E :=
  (((LinearEquiv.smulOfNeZero ℂ E Complex.I Complex.I_ne_zero)).restrictScalars ℝ)

private theorem trace_antilinear (T : E →ₗ[ℝ] E)
    (hT : ∀ u, T (Complex.I • u) = -(Complex.I • T u)) :
    LinearMap.trace ℝ E T = 0 := by
  let J : E ≃ₗ[ℝ] E := complexStructure
  have hJ (u : E) : J u = Complex.I • u := rfl
  have he : J.symm.conj T = -T := by
    apply LinearMap.ext
    intro u
    change J.symm (T (J u)) = -T u
    rw [hJ, hT, ← hJ, map_neg, LinearEquiv.symm_apply_apply]
  have ht := LinearMap.trace_conj' T J.symm
  rw [he, map_neg] at ht
  linarith

private theorem repr_eq_metric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (orth : ∀ ⦃i j : ι⦄, i ≠ j → g (b i) (b j) = 0) (u : E) (i : ι) :
    g u (b i) = b.repr u i * g (b i) (b i) := by
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    rw [orth hji, mul_zero]
  · simp

-- The complex-antilinear part has zero trace. Pair the remaining terms with their transposes in
-- a metric-orthogonal basis to express the trace as a sum of squares.
private theorem divergence_square
    (g : E →L[ℝ] E →L[ℝ] ℝ) (gPos : ∀ u ≠ 0, 0 < g u u)
    (gSymm : ∀ u v, g u v = g v u)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (BAlt : ∀ u v, B u v = -B v u)
    (T S : E →ₗ[ℝ] E) (Santi : ∀ u, S (Complex.I • u) = -(Complex.I • S u))
    (P : E →ₗ[ℝ] E)
    (hT : ∀ u v, g (T u) v = g (S u) v + B v (P u))
    (hP : ∀ u v, g (P u) v - g (P v) u = B u v) :
    0 ≤ LinearMap.trace ℝ E T ∧ (LinearMap.trace ℝ E T = 0 → B = 0) := by
  classical
  let G : LinearMap.BilinForm ℝ E :=
    (ContinuousLinearMap.coeLM ℝ).comp g.toLinearMap
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := G) ⟨fun u v => gSymm u v⟩
  let W (i : Fin (Module.finrank ℝ E)) := g (b i) (b i)
  have hW (i) : 0 < W i := gPos (b i) (b.ne_zero i)
  have hR (u : E) (i) : g u (b i) = b.repr u i * W i :=
    repr_eq_metric b g (fun {i j} hij => hb hij) u i
  have htr (R : E →ₗ[ℝ] E) :
      LinearMap.trace ℝ E R = ∑ i, g (R (b i)) (b i) / W i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hR, mul_div_cancel_right₀ _ (hW i).ne']
  let N (i j : Fin (Module.finrank ℝ E)) :=
    B (b i) (b j) * g (P (b i)) (b j) / (W i * W j)
  let Q (i j : Fin (Module.finrank ℝ E)) :=
    B (b i) (b j) ^ 2 / (W i * W j)
  have hsplit : LinearMap.trace ℝ E T = (∑ i, ∑ j, N i j) := by
    rw [htr, ← add_zero (∑ i, ∑ j, N i j), ← trace_antilinear S Santi, htr, add_comm,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hT, add_div]
    apply congrArg (fun x => g (S (b i)) (b i) / W i + x)
    conv_lhs => lhs; arg 2; rw [← b.sum_repr (P (b i))]
    rw [map_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul]
    unfold N
    rw [hR]
    field_simp [(hW i).ne', (hW j).ne'] <;> ring
  have hQ (i j) : N i j + N j i = Q i j := by
    unfold N Q
    rw [BAlt (b j) (b i), mul_comm (W j) (W i), ← add_div, pow_two, ← hP]
    ring
  have hexact : 2 * LinearMap.trace ℝ E T = ∑ i, ∑ j, Q i j := by
    rw [hsplit, two_mul]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib, hQ]
  have hQnonneg (i j) : 0 ≤ Q i j := div_nonneg (sq_nonneg _) (mul_nonneg (hW i).le (hW j).le)
  have htotal : 0 ≤ ∑ i, ∑ j, Q i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hQnonneg i j
  refine ⟨by linarith, ?_⟩
  intro hzero
  have hzsum : ∑ i, ∑ j, Q i j = 0 := by rw [← hexact, hzero, mul_zero]
  have hB (i j) : B (b i) (b j) = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => hQnonneg i j)).mp hzsum i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hQnonneg i j)).mp hi j (Finset.mem_univ j)
    have hsq := (div_eq_zero_iff.mp hij).resolve_right (mul_ne_zero (hW i).ne' (hW j).ne')
    simpa using hsq
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change B u v = 0
  rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  simp [hB]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private theorem metricBijective (g : E →L[ℝ] E →L[ℝ] ℝ)
    (pos : ∀ u ≠ 0, 0 < g u u) : Function.Bijective g := by
  have hk : LinearMap.ker g.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    have hp := pos u hne
    have hg : g u = 0 := hu
    rw [hg] at hp
    simpa using hp
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq, Subspace.dual_finrank_eq]
  have hr := (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfin).mp hk
  exact ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩

private noncomputable def lowerConnection (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let flip := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  letI : Sub (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.sub (R := ℝ) (R₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
      (M := E) (M₂ := E →L[ℝ] E →L[ℝ] ℝ)
  (1 / 2 : ℝ) • (D - (-1 : ℝ) • D.flip - flip.comp D.flip)

private theorem lowerConnection_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    lowerConnection D u v w = (D u v w + D v u w - D w u v) / 2 := by
  change (1 / 2 : ℝ) * (D u v w - (-1 : ℝ) * D v u w - D w u v) = _
  ring

-- The Koszul formula gives the metric and torsion identities. Closedness of the Kähler form
-- makes the resulting connection complex linear.
private theorem connectionExists (g : E →L[ℝ] E →L[ℝ] ℝ)
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (gPos : ∀ u ≠ 0, 0 < g u u)
    (gSymm : ∀ u v, g u v = g v u)
    (gHerm : ∀ u v, g (Complex.I • u) (Complex.I • v) = g u v)
    (dSymm : ∀ r u v, D r u v = D r v u)
    (dHerm : ∀ r u v, D r (Complex.I • u) (Complex.I • v) = D r u v)
    (closed : ∀ u v w, D u (Complex.I • v) w + D v (Complex.I • w) u +
      D w (Complex.I • u) v = 0) :
    ∃ Γ : E →L[ℝ] E →L[ℝ] E,
      (∀ u v, Γ u v = Γ v u) ∧
      (∀ u v w, D u v w = g (Γ u v) w + g v (Γ u w)) ∧
      (∀ u v, Γ u (Complex.I • v) = Complex.I • Γ u v) := by
  let e : E ≃L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearEquiv.ofBijective g
    (LinearMap.ker_eq_bot.mpr (metricBijective g gPos).1)
    (LinearMap.range_eq_top.mpr (metricBijective g gPos).2)
  let Γ := ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) e.symm.toContinuousLinearMap).comp
    (lowerConnection D)
  have hΓ (u v w) : g (Γ u v) w = lowerConnection D u v w := by
    have hg : g (Γ u v) = lowerConnection D u v := e.apply_symm_apply _
    exact congrArg (fun L : E →L[ℝ] ℝ => L w) hg
  refine ⟨Γ, ?_, ?_, ?_⟩
  · intro u v
    apply (metricBijective g gPos).1
    apply ContinuousLinearMap.ext
    intro w
    rw [hΓ, hΓ, lowerConnection_apply, lowerConnection_apply, dSymm w u v]
    ring
  · intro u v w
    rw [gSymm v, hΓ, hΓ, lowerConnection_apply, lowerConnection_apply, dSymm u v w]
    ring
  · intro u v
    apply (metricBijective g gPos).1
    apply ContinuousLinearMap.ext
    intro w
    rw [hΓ, kahlerLinearSkew g gHerm, hΓ, lowerConnection_apply, lowerConnection_apply]
    linarith only [kahlerKoszul D dSymm dHerm closed u v w]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private theorem derivativeApplyConst {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {D : E → F →L[ℝ] G} {z : E}
    (hD : DifferentiableAt ℝ D z) (v : F) :
    fderiv ℝ (fun x => D x v) z = (fderiv ℝ D z).flip v := by
  simpa using fderiv_clm_apply hD (differentiableAt_const (c := v))

private theorem derivativeTensorValue {D : E → E →L[ℝ] E →L[ℝ] ℝ} {W : E → E} {z : E}
    (hD : DifferentiableAt ℝ D z) (hW : DifferentiableAt ℝ W z) (u v : E) :
    fderiv ℝ (fun x => D x (W x) v) z u =
      D z (fderiv ℝ W z u) v + fderiv ℝ D z u (W z) v := by
  rw [derivativeApplyConst (hD.clm_apply hW), fderiv_clm_apply hD hW]
  rfl

private theorem derivativeTensorTranspose {D : E → E →L[ℝ] E →L[ℝ] ℝ} {W : E → E} {z : E}
    (hD : DifferentiableAt ℝ D z) (hW : DifferentiableAt ℝ W z) (u v : E) :
    fderiv ℝ (fun x => D x v (W x)) z u =
      D z v (fderiv ℝ W z u) + fderiv ℝ D z u v (W z) := by
  have h : DifferentiableAt ℝ (fun _ : E => v) z := differentiableAt_const v
  rw [fderiv_clm_apply (𝕜 := ℝ) (hD.clm_apply h) hW, derivativeApplyConst hD]
  rfl

private theorem localDivergence
    {g B : E → E →L[ℝ] E →L[ℝ] ℝ} {α : E → E →L[ℝ] ℝ}
    {b V : E → E} {z : E}
    (hg : DifferentiableAt ℝ g z) (hB : DifferentiableAt ℝ B z)
    (hα : DifferentiableAt ℝ α z) (hb : DifferentiableAt ℝ b z) (hV : DifferentiableAt ℝ V z)
    (pos : ∀ u ≠ 0, 0 < g z u u) (sym : ∀ u v, g z u v = g z v u)
    (herm : ∀ u v, g z (Complex.I • u) (Complex.I • v) = g z u v)
    (alt : ∀ u v, B z u v = -B z v u)
    (antiB : ∀ u v, B z (Complex.I • u) (Complex.I • v) = -B z u v)
    (antidB : ∀ u v w, fderiv ℝ B z (Complex.I • u) (Complex.I • v) w = -fderiv ℝ B z u v w)
    (dα : ∀ u v, fderiv ℝ α z u v - fderiv ℝ α z v u = B z u v)
    (eb : ∀ᶠ x in 𝓝 z, ∀ v, g x (b x) v = α x v)
    (eV : ∀ᶠ x in 𝓝 z, ∀ v, g x (V x) v = B x v (b x))
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (torsion : ∀ u v, Γ u v = Γ v u)
    (metric : ∀ u v w, fderiv ℝ g z u v w = g z (Γ u v) w + g z v (Γ u w))
    (complex : ∀ u v, Γ u (Complex.I • v) = Complex.I • Γ u v) :
    let T := fderiv ℝ V z + (Γ.flip (V z))
    0 ≤ LinearMap.trace ℝ E T.toLinearMap ∧
      (LinearMap.trace ℝ E T.toLinearMap = 0 → B z = 0) := by
  let T : E →L[ℝ] E := fderiv ℝ V z + Γ.flip (V z)
  let P : E →L[ℝ] E := fderiv ℝ b z + Γ.flip (b z)
  let S : E →L[ℝ] E := T - (g z).inverse.comp ((B z).flip.comp P)
  let e : E ≃L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearEquiv.ofBijective (g z)
    (LinearMap.ker_eq_bot.mpr (metricBijective (g z) pos).1)
    (LinearMap.range_eq_top.mpr (metricBijective (g z) pos).2)
  have hs (u v) : g z (S u) v = g z (T u) v - B z v (P u) := by
    have hi : g z ((g z).inverse ((B z).flip (P u))) = (B z).flip (P u) := by
      change e ((e : E →L[ℝ] E →L[ℝ] ℝ).inverse _) = _
      rw [ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply _
    simp only [S, sub_apply, ContinuousLinearMap.comp_apply, map_sub, hi,
      ContinuousLinearMap.flip_apply]
  have hbder (u v) : g z (P u) v = fderiv ℝ α z u v - α z (Γ u v) := by
    have he : (fun x => g x (b x) v) =ᶠ[𝓝 z] fun x => α x v := by
      filter_upwards [eb] with x hx using hx v
    have hd := congrArg (fun f : E →L[ℝ] ℝ => f u) (he.fderiv_eq (𝕜 := ℝ))
    rw [derivativeTensorValue hg hb, derivativeApplyConst hα, metric] at hd
    have hval := (eb.self_of_nhds (Γ u v))
    simp only [P, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply]
    rw [map_add, add_apply, ← hval]
    simp only [ContinuousLinearMap.flip_apply] at hd
    linarith only [hd]
  have hvder (u v) : g z (S u) v = fderiv ℝ B z u v (b z) -
      B z (Γ u v) (b z) - B z v (Γ u (b z)) := by
    have he : (fun x => g x (V x) v) =ᶠ[𝓝 z] fun x => B x v (b x) := by
      filter_upwards [eV] with x hx using hx v
    have hd := congrArg (fun f : E →L[ℝ] ℝ => f u) (he.fderiv_eq (𝕜 := ℝ))
    rw [derivativeTensorValue hg hV, derivativeTensorTranspose hB hb, metric] at hd
    have hval := (eV.self_of_nhds (Γ u v))
    rw [hs]
    simp only [T, P, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply]
    rw [map_add, add_apply, map_add, ← hval]
    linarith only [hd]
  have hΓ (u v) : Γ (Complex.I • u) v = Complex.I • Γ u v := by
    rw [torsion (Complex.I • u), complex, torsion v]
  have ha (u v) : g z (S (Complex.I • u)) (Complex.I • v) = -g z (S u) v := by
    rw [hvder, hvder, antidB, complex, hΓ, hΓ]
    simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_apply, antiB]
    ring
  have hsanti (u : E) : S (Complex.I • u) = -(Complex.I • S u) := by
    apply (metricBijective (g z) pos).1
    apply ContinuousLinearMap.ext
    intro w
    have hw : Complex.I • (-(Complex.I • w)) = w := by
      simp [smul_smul, Complex.I_mul_I]
    have ha' := ha u (-(Complex.I • w))
    rw [hw, map_neg, neg_neg] at ha'
    rw [ha', map_neg, neg_apply, kahlerLinearSkew (g z) herm, neg_neg]
  exact divergence_square (g z) pos sym (B z) alt T.toLinearMap S.toLinearMap hsanti
    P.toLinearMap (fun u v => by
      change g z (T u) v = g z (S u) v + B z v (P u)
      linarith only [hs u v]) fun u v => by
      change g z (P u) v - g z (P v) u = B z u v
      rw [hbder, hbder, torsion v u]
      linarith only [dα u v]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

private noncomputable def oneRe : (E →L[ℂ] ℂ) →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.reCLM).comp
    (ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ)

private noncomputable def twoRe : (E →L[ℂ] E →L[ℂ] ℂ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℂ] ℂ) (E →L[ℝ] ℝ) oneRe).comp
    (ContinuousLinearMap.restrictScalarsL ℂ E (E →L[ℂ] ℂ) ℝ ℝ)

private noncomputable def exteriorC (α : E → E →L[ℂ] ℂ) (z : E) :
    E →L[ℂ] E →L[ℂ] ℂ :=
  fderiv ℂ α z - (fderiv ℂ α z).flip

private theorem analyticExterior (α : E → E →L[ℂ] ℂ) {z : E}
    (hα : AnalyticAt ℂ α z) : AnalyticAt ℂ (exteriorC α) z := by
  let L : (E →L[ℂ] E →L[ℂ] ℂ) →L[ℂ] E →L[ℂ] E →L[ℂ] ℂ := (ContinuousLinearMap.flipₗᵢ ℂ E E ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : AnalyticAt ℂ (⇑L) (fderiv ℂ α z) := ContinuousLinearMap.analyticAt (𝕜 := ℂ)
    (E := E →L[ℂ] E →L[ℂ] ℂ) (F := E →L[ℂ] E →L[ℂ] ℂ) L (fderiv ℂ α z)
  have h : AnalyticAt ℂ (L ∘ fderiv ℂ α) z := hL.comp hα.fderiv
  exact hα.fderiv.sub h

private theorem fderivOneRe (α : E → E →L[ℂ] ℂ) {z : E}
    (hα : DifferentiableAt ℂ α z) (u v : E) :
    fderiv ℝ (oneRe ∘ α) z u v = (fderiv ℂ α z u v).re := by
  have h := (oneRe (E := E)).hasFDerivAt.comp z (hα.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]
  rfl

private theorem fderivTwoRe (β : E → E →L[ℂ] E →L[ℂ] ℂ) {z : E}
    (hβ : DifferentiableAt ℂ β z) (r u v : E) :
    fderiv ℝ (twoRe ∘ β) z r u v = (fderiv ℂ β z r u v).re := by
  have hβC : HasFDerivAt β (fderiv ℂ β z) z := hβ.hasFDerivAt
  have hβR : HasFDerivAt β ((fderiv ℂ β z).restrictScalars ℝ) z := HasFDerivAt.restrictScalars ℝ (𝕜' := ℂ) (E := E) (F := E →L[ℂ] E →L[ℂ] ℂ) hβC
  have hL : HasFDerivAt (⇑(twoRe (E := E))) twoRe (β z) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E →L[ℂ] E →L[ℂ] ℂ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) twoRe
  have h := HasFDerivAt.comp (𝕜 := ℝ) (E := E)
    (F := E →L[ℂ] E →L[ℂ] ℂ) (G := E →L[ℝ] E →L[ℝ] ℝ) z hL hβR
  rw [h.fderiv]
  rfl

private theorem realExterior_eq (α : E → E →L[ℂ] ℂ) {z : E}
    (hα : DifferentiableAt ℂ α z) (u v : E) :
    twoRe (exteriorC α z) u v = fderiv ℝ (oneRe ∘ α) z u v - fderiv ℝ (oneRe ∘ α) z v u := by
  rw [fderivOneRe α hα, fderivOneRe α hα]
  rfl

private theorem exteriorC_pull {α : E → E →L[ℂ] ℂ} {f : E → E} [CompleteSpace E] {z : E}
    (hα : AnalyticAt ℂ α (f z)) (hf : AnalyticAt ℂ f z)
    (u v : E) :
    exteriorC (fun w => (α (f w)).comp (fderiv ℂ f w)) z u v =
      exteriorC α (f z) (fderiv ℂ f z u) (fderiv ℂ f z v) := by
  have hD := (hα.differentiableAt.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt).clm_comp
    hf.fderiv.differentiableAt.hasFDerivAt
  have hD' : HasFDerivAt (fun w => (α (f w)).comp (fderiv ℂ f w)) _ z := hD
  have hsym := (show ContDiffAt ℂ ω f z from hf.contDiffAt).isSymmSndFDerivAt (by simp)
  unfold exteriorC
  rw [hD'.fderiv]
  change
    α (f z) (fderiv ℂ (fderiv ℂ f) z u v) + fderiv ℂ α (f z) (fderiv ℂ f z u) (fderiv ℂ f z v) -
      (α (f z) (fderiv ℂ (fderiv ℂ f) z v u) + fderiv ℂ α (f z) (fderiv ℂ f z v) (fderiv ℂ f z u)) = _
  rw [hsym u v]
  change _ = fderiv ℂ α (f z) (fderiv ℂ f z u) (fderiv ℂ f z v) -
    fderiv ℂ α (f z) (fderiv ℂ f z v) (fderiv ℂ f z u)
  ring

private theorem exteriorC_eq_zero_of_real {β : E →L[ℂ] E →L[ℂ] ℂ} (hβ : twoRe β = 0) :
    β = 0 := by
  ext u v
  have hR (u v) : (β u v).re = 0 :=
    congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) hβ
  have hI := hR u (Complex.I • v)
  rw [map_smul] at hI
  simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    neg_eq_zero] at hI
  exact Complex.ext (hR u v) hI

end

section
open Matrix
open scoped Matrix Matrix.Norms.Elementwise Polynomial

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem contDiff_det (n : ℕ∞ω) : ContDiff ℝ n (Matrix.det : Matrix ι ι ℝ → ℝ) := by
  change ContDiff ℝ n (fun z : Matrix ι ι ℝ => z.det)
  simp only [Matrix.det_apply']
  fun_prop

private theorem hasDerivAt_det_add_smul (A : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  let P : Polynomial ℝ := (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C).det
  have hP : (fun t : ℝ => (1 + t • A).det) = fun t => P.eval t := by
    funext t
    unfold P
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> ring
  rw [hP]
  have h := P.hasDerivAt (0 : ℝ)
  unfold P at h
  rw [Matrix.derivative_det_one_add_X_smul] at h
  simpa using h

private theorem hasDerivAt_det_congr (G A : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (((1 + t • A).transpose * G) * (1 + t • A)).det)
      (2 * G.det * A.trace) 0 := by
  have h := (hasDerivAt_det_add_smul A).mul_const G.det
  have h' := h.mul (hasDerivAt_det_add_smul A)
  have he : (fun t : ℝ => (((1 + t • A).transpose * G) * (1 + t • A)).det) =
      fun t : ℝ => ((1 + t • A).det * G.det) * (1 + t • A).det := by
    funext t
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [he]
  convert h' using 1 <;> first | rfl | (try simp; ring)

private theorem posDetGram {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (gPos : ∀ u ≠ 0, 0 < g u u) (gSymm : ∀ u v, g u v = g v u) :
    0 < (Matrix.of fun i j => g (b i) (b j)).det := by
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.ext
    intro i j
    exact gSymm _ _
  · intro x hx
    have hne : ∑ i, x i • b i ≠ 0 := by
      rw [← b.equivFun_symm_apply]
      exact fun h => hx (b.equivFun.symm.injective (h.trans (map_zero _).symm))
    have hquad : star x ⬝ᵥ (Matrix.of fun i j => g (b i) (b j)) *ᵥ x =
        g (∑ i, x i • b i) (∑ i, x i • b i) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, map_sum, map_smul,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hquad]
    exact gPos _ hne

private theorem gramPull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis ι ℝ E) (g h : E →L[ℝ] E →L[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (glue : ∀ u v, g u v = h (L u) (L v)) :
    (Matrix.of fun i j => g (b i) (b j)) =
      (LinearMap.toMatrix b b L).transpose * (Matrix.of fun i j => h (b i) (b j)) *
        LinearMap.toMatrix b b L := by
  ext i j
  rw [Matrix.of_apply, glue]
  conv_lhs => rw [← b.sum_repr (L (b i)), ← b.sum_repr (L (b j))]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply, Matrix.of_apply,
    map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private noncomputable def metricDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  Real.sqrt ((Matrix.of fun i j => g (b i) (b j)).det)

private theorem metricDensity_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis ι ℝ E) (g h : E →L[ℝ] E →L[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (glue : ∀ u v, g u v = h (L u) (L v)) :
    metricDensity b g = |L.det| * metricDensity b h := by
  unfold metricDensity
  rw [gramPull b g h L glue, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp only [LinearMap.det_toMatrix]
  rw [show L.det * (Matrix.of fun i j => h (b i) (b j)).det * L.det =
    L.det ^ 2 * (Matrix.of fun i j => h (b i) (b j)).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end

section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def gramCLM (b : Module.Basis ι ℝ E) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Matrix ι ι ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (b j)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i))

private theorem contDiffAt_metricDensity (b : Module.Basis ι ℝ E)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E} {n : ℕ∞ω} (hg : ContDiffAt ℝ n g z)
    (pos : ∀ u ≠ 0, 0 < g z u u) (sym : ∀ u v, g z u v = g z v u) :
    ContDiffAt ℝ n (fun x => metricDensity b (g x)) z := by
  have h₀ : ContDiffAt ℝ n (⇑(gramCLM b) ∘ g) z :=
    ((gramCLM b).contDiff (n := n)).contDiffAt.comp z hg
  have h : ContDiffAt ℝ n (Matrix.det ∘ ⇑(gramCLM b) ∘ g) z :=
    (contDiff_det n).contDiffAt.comp z h₀
  exact h.sqrt (posDetGram b (g z) pos sym).ne'

-- Metric compatibility identifies the first-order variation of the Gram matrix with a change of
-- basis. Differentiate its determinant and then take the square root.
set_option maxHeartbeats 900000 in
private theorem fderiv_metricDensity (b : Module.Basis ι ℝ E)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hg : DifferentiableAt ℝ g z)
    (pos : ∀ u ≠ 0, 0 < g z u u) (sym : ∀ u v, g z u v = g z v u)
    (C : E →L[ℝ] E) (u : E)
    (compat : ∀ v w, fderiv ℝ g z u v w = g z (C v) w + g z v (C w)) :
    fderiv ℝ (fun x => metricDensity b (g x)) z u =
      metricDensity b (g z) * LinearMap.trace ℝ E C.toLinearMap := by
  let G := gramCLM b (g z)
  let A := LinearMap.toMatrix b b C.toLinearMap
  let line : ℝ → E := fun t => z + t • u
  have hl : HasDerivAt line u 0 := by
    simpa [line] using (hasDerivAt_id (0 : ℝ)).smul_const u |>.const_add z
  have hline : line 0 = z := by simp [line]
  have hg' : HasDerivAt (F := Matrix ι ι ℝ) (fun t => gramCLM b (g (line t)))
      (gramCLM b (fderiv ℝ g z u)) 0 := by
    have h₀ : HasFDerivAt (⇑(gramCLM b)) (gramCLM b) (g z) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
        (F := Matrix ι ι ℝ) (gramCLM b)
    have h : HasFDerivAt (⇑(gramCLM b) ∘ g) ((gramCLM b).comp (fderiv ℝ g z)) z :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
        (G := Matrix ι ι ℝ) z h₀ hg.hasFDerivAt
    exact h.comp_hasDerivAt_of_eq 0 hl hline.symm
  let path : ℝ → Matrix ι ι ℝ := fun t => gramCLM b (g (line t))
  let model : ℝ → Matrix ι ι ℝ := fun t => (1 + t • A).transpose * G * (1 + t • A)
  have hmodel : HasDerivAt model (gramCLM b (fderiv ℝ g z u)) 0 := by
    change HasDerivAt (fun t => fun i j => model t i j) _ 0
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    let L (t : ℝ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + t • C
    have he (t : ℝ) : model t i j = g z (L t (b i)) (L t (b j)) := by
      have hmat : LinearMap.toMatrix b b (L t).toLinearMap = 1 + t • A := by
        change LinearMap.toMatrix b b (LinearMap.id + t • C.toLinearMap) = _
        rw [map_add, map_smul, LinearMap.toMatrix_id]
      have hq : (Matrix.of fun i j => g z (L t (b i)) (L t (b j))) = model t := by
        let h := ((ContinuousLinearMap.compL ℝ E E ℝ).flip (L t)).comp
          ((g z).comp (L t))
        have hh : ∀ v w, h v w = g z (L t v) (L t w) := fun _ _ => rfl
        have hG : G = Matrix.of (fun i j => g z (b i) (b j)) := by
          ext i j
          rfl
        simpa only [hh, hmat, model, hG] using gramPull b h (g z) (L t).toLinearMap hh
      exact (congrArg (fun M : Matrix ι ι ℝ => M i j) hq).symm
    have hL (v : E) : HasDerivAt (fun t => L t v) (C v) 0 :=
      by simpa [L] using (hasDerivAt_id (0 : ℝ)).smul_const (C v) |>.const_add v
    have hest := ((g z).hasFDerivAt.comp_hasDerivAt 0 (hL (b i))).clm_apply (hL (b j))
    have hval (v : E) : L 0 v = v := by simp [L]
    have hd : (gramCLM b (fderiv ℝ g z u)) i j =
        g z (C (b i)) (b j) + g z (b i) (C (b j)) := compat (b i) (b j)
    rw [hd]
    simpa only [he, hval, Function.comp_apply, add_comm] using hest
  have hdet : HasDerivAt (fun t => (path t).det) (2 * G.det * A.trace) 0 := by
    have hh : path 0 = model 0 := by simp [path, model, hline, G]
    have hd := (contDiff_det (1 : ℕ∞ω)).differentiable (by simp) (path 0)
    have h₁ := hd.hasFDerivAt.comp_hasDerivAt 0 hg'
    have h₂ := (show HasFDerivAt Matrix.det _ (path 0) from hd.hasFDerivAt)
    rw [hh] at h₂
    have h₃ := h₂.comp_hasDerivAt 0 hmodel
    have he := h₃.unique (hasDerivAt_det_congr G A)
    rw [← he]
    rw [hh] at h₁
    exact h₁
  have hpos : 0 < G.det := posDetGram b (g z) pos sym
  have hp0 : path 0 = G := by simp [path, hline, G]
  have hsqrt := hdet.sqrt (show (path 0).det ≠ 0 by rw [hp0]; exact hpos.ne')
  have hdiff : DifferentiableAt ℝ (fun x => metricDensity b (g x)) z := by
    have h := (contDiff_det (1 : ℕ∞ω)).differentiable (by simp) G
    have h₀ : DifferentiableAt ℝ (⇑(gramCLM b) ∘ g) z :=
      ((gramCLM b).differentiableAt (x := g z)).comp z hg
    have h₁ : DifferentiableAt ℝ (Matrix.det ∘ ⇑(gramCLM b) ∘ g) z := h.comp z h₀
    exact h₁.sqrt hpos.ne'
  have hcom := hdiff.hasFDerivAt
  rw [← hline] at hcom
  have hc := hcom.comp_hasDerivAt 0 hl
  have he := hc.unique hsqrt
  change fderiv ℝ (fun x => metricDensity b (g x)) (line 0) u = _ at he
  rw [hline, hp0] at he
  rw [he, LinearMap.trace_eq_matrix_trace ℝ b]
  change 2 * G.det * A.trace / (2 * Real.sqrt G.det) = Real.sqrt G.det * A.trace
  have hs := Real.sq_sqrt hpos.le
  apply (div_eq_iff (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hpos).ne')).mpr
  calc
    2 * G.det * A.trace = 2 * (Real.sqrt G.det)^2 * A.trace := by rw [hs]
    _ = _ := by ring

end

end

private theorem realManifold {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] :
    IsManifold 𝓘(ℝ, E) ∞ X := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := StructureGroupoid.compatible (contDiffGroupoid ω 𝓘(ℂ, E)) he he'
  have hC := h.1
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    id_comp, comp_id, preimage_id_eq, range_id, inter_univ] using
    (hC.of_le (show (∞ : ℕ∞ω) ≤ ω by simp)).restrict_scalars ℝ

private theorem integral_trace_pi (n : ℕ) (V : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (hV : ContDiff ℝ 1 V) (hcV : HasCompactSupport V) :
    (∫ z, LinearMap.trace ℝ (Fin (n + 1) → ℝ) (fderiv ℝ V z).toLinearMap) = 0 := by
  classical
  let E := Fin (n + 1) → ℝ
  let dV : E → E →L[ℝ] E := fderiv ℝ V
  let divV : E → ℝ := fun z => ∑ i, dV z (Pi.single i 1) i
  have htr (z) : LinearMap.trace ℝ E (dV z).toLinearMap = divV z := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ _), Matrix.trace]
    simp [divV, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  change (∫ z, LinearMap.trace ℝ E (dV z).toLinearMap) = 0
  simp only [htr]
  obtain ⟨R, hR, hball⟩ := hcV.isBounded.subset_ball_lt 0 0
  let a : E := fun _ => -R
  let b : E := fun _ => R
  have hsmall {z : E} (hz : z ∈ tsupport V) (i : Fin (n + 1)) : |z i| < R := by
    have hzR : ‖z‖ < R := by simpa using hball hz
    exact (norm_le_pi_norm z i).trans_lt hzR
  have hbox : tsupport V ⊆ Icc a b := by
    intro z hz
    exact ⟨fun i => (abs_lt.mp (hsmall hz i)).1.le, fun i => (abs_lt.mp (hsmall hz i)).2.le⟩
  have hdivc : Continuous divV :=
    continuous_finset_sum _ fun i _ => continuous_pi_iff.mp
      ((hV.continuous_fderiv (by simp)).clm_apply continuous_const) i
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)
    (f := divV) (fun z hz => ?_)]
  · have hd := integral_divergence_of_hasFDerivAt_off_countable (a := a) (b := b)
      (fun i => show -R ≤ R by linarith) V dV ∅ countable_empty hV.continuous.continuousOn
      (fun z _ => (hV.differentiable (by simp) z).hasFDerivAt)
      (hdivc.continuousOn.integrableOn_compact isCompact_Icc)
    change (∫ z in Icc a b, divV z) = 0
    rw [show (∫ z in Icc a b, divV z) = _ from hd]
    apply Finset.sum_eq_zero
    intro i _
    have hf (r : ℝ) (hr : |r| = R) (x : Fin n → ℝ) :
        V (i.insertNth r x) i = 0 := by
      have hn : i.insertNth r x ∉ tsupport V := by
        intro H
        have hi := hsmall H i
        simpa [hr] using hi
      rw [image_eq_zero_of_notMem_tsupport hn]
      rfl
    have ha (x : Fin n → ℝ) : V (i.insertNth (a i) x) i = 0 :=
      hf (-R) (by rw [abs_neg, abs_of_pos hR]) x
    have hb (x : Fin n → ℝ) : V (i.insertNth (b i) x) i = 0 :=
      hf R (abs_of_pos hR) x
    simp only [ha, hb, integral_zero, sub_self]
  · have hz' : z ∉ tsupport V := fun h => hz (hbox h)
    have he : dV z = 0 := by
      apply notMem_support.mp
      exact fun h => hz' (support_fderiv_subset ℝ h)
    unfold divV
    apply Finset.sum_eq_zero
    intro i _
    rw [he, ContinuousLinearMap.zero_apply]
    rfl

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def basisVolume {n : ℕ} (basis : Module.Basis (Fin n) ℝ E) : Measure E :=
  Measure.map basis.equivFun.symm volume

private theorem isHaarBasisVolume {n : ℕ} (basis : Module.Basis (Fin n) ℝ E) :
    (basisVolume basis).IsAddHaarMeasure :=
  Measure.MapLinearEquiv.isAddHaarMeasure volume basis.equivFun.symm

private theorem integral_trace_basis {n : ℕ} (basis : Module.Basis (Fin n) ℝ E)
    (V : E → E) (hV : ContDiff ℝ 1 V) (hcV : HasCompactSupport V) :
    (∫ z, LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap ∂basisVolume basis) = 0 := by
  classical
  cases n with
  | zero =>
    letI : Subsingleton E := basis.equivFun.injective.subsingleton
    have h (z : E) : fderiv ℝ V z = 0 := Subsingleton.elim _ _
    simp [h]
  | succ n =>
    let e : E ≃L[ℝ] (Fin (n + 1) → ℝ) := basis.equivFun.toContinuousLinearEquiv
    let W : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := e ∘ V ∘ e.symm
    have hW : ContDiff ℝ 1 W := e.contDiff.comp (hV.comp e.symm.contDiff)
    have hcW : HasCompactSupport W := by
      apply IsCompact.of_isClosed_subset (hcV.image e.continuous) (isClosed_tsupport W)
      unfold tsupport
      apply closure_minimal _ (hcV.image e.continuous).isClosed
      intro z hz
      refine ⟨e.symm z, subset_tsupport _ ?_, e.apply_symm_apply z⟩
      intro hv
      exact hz (by simp [W, hv])
    have htr (z : Fin (n + 1) → ℝ) :
        LinearMap.trace ℝ (Fin (n + 1) → ℝ) (fderiv ℝ W z).toLinearMap =
          LinearMap.trace ℝ E (fderiv ℝ V (e.symm z)).toLinearMap := by
      have h := e.toContinuousLinearMap.hasFDerivAt.comp z
        (((hV.differentiable (by simp) (e.symm z)).hasFDerivAt).comp z
          e.symm.toContinuousLinearMap.hasFDerivAt)
      have hf : HasFDerivAt W _ z := h
      rw [hf.fderiv]
      exact LinearMap.trace_conj' _ e.toLinearEquiv
    change (∫ z, _ ∂Measure.map e.symm volume) = 0
    have hm : MeasurableEmbedding (⇑e.symm) := e.symm.toHomeomorph.measurableEmbedding
    rw [hm.integral_map]
    simpa only [htr] using integral_trace_pi n W hW hcW

end

section

variable {E X G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace X] [CompactSpace X]

private theorem chartExtend {e : OpenPartialHomeomorph X E} {K : Set X} {f : E → G}
    {n : ℕ∞ω} (hK : IsCompact K) (hs : K ⊆ e.source)
    (hf : ContDiffOn ℝ n f e.target)
    (hzero : ∀ z ∈ e.target, e.symm z ∉ K → f z = 0) :
    ContDiff ℝ n (e.target.indicator f) ∧ HasCompactSupport (e.target.indicator f) := by
  classical
  let H := e.target.indicator f
  have hc : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hs)
  have hH : support H ⊆ e '' K := by
    intro z hz
    have hzt : z ∈ e.target := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    have hzK : e.symm z ∈ K := by
      by_contra he
      exact hz (by simp [H, hzt, hzero z hzt he])
    exact ⟨e.symm z, hzK, e.right_inv hzt⟩
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, hc.of_isClosed_subset (isClosed_tsupport H)
    (closure_minimal hH hc.isClosed)⟩
  by_cases hz : z ∈ e.target
  · exact (hf.contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq <| by
      filter_upwards [e.open_target.mem_nhds hz] with y hy
      exact indicator_of_mem hy _
  · have hzK : z ∉ e '' K := by
      rintro ⟨x, hx, rfl⟩
      exact hz (e.map_source (hs hx))
    apply (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    exact notMem_support.mp (fun h => hy (hH h))

end

private theorem zero_of_total_divergence {ι E : Type*} [Fintype ι]
    [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E} [Measure.IsOpenPosMeasure μ]
    (A : ι → E → ℝ) (C : ι → ι → ℝ)
    (hA : ∀ i, Continuous (A i) ∧ Integrable (A i) μ ∧ 0 ≤ A i)
    (hdiv : ∀ i, (∫ z, A i z ∂μ) + ∑ j, C i j = 0)
    (hcancel : ∀ j, ∑ i, C i j = 0) :
    ∀ i z, A i z = 0 := by
  have hsum : (∑ i, ((∫ z, A i z ∂μ) + ∑ j, C i j)) = ∑ _i : ι, 0 :=
    Finset.sum_congr rfl (fun i _ => hdiv i)
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := C)] at hsum
  simp only [hcancel, Finset.sum_const_zero, add_zero] at hsum
  have hnonneg (i : ι) : 0 ≤ ∫ z, A i z ∂μ := integral_nonneg (hA i).2.2
  intro i z
  by_contra h
  have hpos := integral_pos_of_integrable_nonneg_nonzero (hA i).1 (hA i).2.1 (hA i).2.2 h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hsum i (Finset.mem_univ i)
  exact (ne_of_gt hpos) hz

section

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]

private theorem trace_continuous : Continuous (fun D : E →L[ℝ] E => LinearMap.trace ℝ E D.toLinearMap) := by
  let L : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun D => LinearMap.trace ℝ E D.toLinearMap
      map_add' := fun _ _ => map_add (LinearMap.trace ℝ E) _ _
      map_smul' := fun _ _ => map_smul (LinearMap.trace ℝ E) _ _ }
  exact L.continuous_of_finiteDimensional

omit [MeasurableSpace E] [BorelSpace E] in
private theorem trace_fderiv_smul {r : E → ℝ} {V : E → E} {z : E}
    (hr : DifferentiableAt ℝ r z) (hV : DifferentiableAt ℝ V z) :
    LinearMap.trace ℝ E (fderiv ℝ (fun z => r z • V z) z).toLinearMap =
      r z * LinearMap.trace ℝ E (fderiv ℝ V z).toLinearMap + fderiv ℝ r z (V z) := by
  change LinearMap.trace ℝ E (fderiv ℝ (r • V) z).toLinearMap = _
  rw [(hr.hasFDerivAt.smul hV.hasFDerivAt).fderiv]
  change LinearMap.trace ℝ E
    (r z • (fderiv ℝ V z).toLinearMap + (fderiv ℝ r z).toLinearMap.smulRight (V z)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

private theorem chartRestrictionIntegral {a b : OpenPartialHomeomorph X E} {μ : Measure E}
    [μ.IsAddHaarMeasure] {g h : E → ℝ}
    (hder : ∀ z ∈ (a.symm.trans b).source, DifferentiableAt ℝ (a.symm.trans b : E → E) z)
    (hg : ∀ z ∈ a.target, a.symm z ∉ b.source → g z = 0)
    (hh : ∀ w ∈ b.target, b.symm w ∉ a.source → h w = 0)
    (cov : ∀ z ∈ (a.symm.trans b).source,
      g z = |(fderiv ℝ (a.symm.trans b : E → E) z).det| * h ((a.symm.trans b) z)) :
    (∫ z in a.target, g z ∂μ) = ∫ z in b.target, h z ∂μ := by
  let f := a.symm.trans b
  have hs : f.source ⊆ a.target := by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_subset_left
  have ht : f.target ⊆ b.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_subset_left
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero a.open_target.measurableSet hs
    (fun z hz => hg z hz.1 (fun hb => hz.2 (by simpa [f, OpenPartialHomeomorph.trans_source] using ⟨hz.1, hb⟩))),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero b.open_target.measurableSet ht
    (fun z hz => hh z hz.1 (fun ha => hz.2 (by simpa [f, OpenPartialHomeomorph.trans_target] using ⟨hz.1, ha⟩)))]
  rw [integral_target_eq_integral_abs_det_fderiv_smul μ (f := f)
    (fun z hz => (hder z hz).hasFDerivAt) h]
  exact setIntegral_congr_fun f.open_source.measurableSet cov

private theorem chartCutoffDeriv_zero {e : OpenPartialHomeomorph X E} {ρ : X → ℝ} {z : E}
    (hz : z ∈ e.target) (hc : e.symm z ∉ tsupport ρ) :
    fderiv ℝ (ρ ∘ e.symm) z = 0 := by
  have h : ρ ∘ e.symm =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [(e.symm.continuousAt hz).preimage_mem_nhds
      ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hc)] with w hw
    exact image_eq_zero_of_notMem_tsupport (f := ρ) hw
  rw [h.fderiv_eq]
  exact fderiv_const_apply (0 : ℝ)

-- Integrate the divergence of each cutoff field in its chart. The derivatives of the cutoffs
-- cancel after changing variables on overlaps.
set_option maxHeartbeats 1000000 in
private theorem compactCoordinatesDivergence {n : ℕ} (basis : Module.Basis (Fin n) ℝ E)
    (V : X → E → E) (d : X → E → ℝ)
    (hV : ∀ a, ContDiffOn ℝ ∞ (V a) (chartAt E a).target)
    (hd : ∀ a, ContDiffOn ℝ ∞ (d a) (chartAt E a).target)
    (hVglue : ∀ a b z, z ∈ ((chartAt E a).symm.trans (chartAt E b)).source →
      let f := (chartAt E a).symm.trans (chartAt E b)
      fderiv ℝ (f : E → E) z (V a z) = V b (f z))
    (hdglue : ∀ a b z, z ∈ ((chartAt E a).symm.trans (chartAt E b)).source →
      let f := (chartAt E a).symm.trans (chartAt E b)
      d a z = |(fderiv ℝ (f : E → E) z).det| * d b (f z))
    (hnonneg : ∀ a z, z ∈ (chartAt E a).target →
      0 ≤ LinearMap.trace ℝ E (fderiv ℝ (fun w => d a w • V a w) z).toLinearMap) :
    ∀ x : X, ∃ a : X, x ∈ (chartAt E a).source ∧
      LinearMap.trace ℝ E
        (fderiv ℝ (fun w => d a w • V a w) (chartAt E a x)).toLinearMap = 0 := by
  classical
  obtain ⟨ι, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, E)
    isClosed_univ (U := fun x : X => (chartAt E x).source)
    (fun x _ => (chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  letI := fs.fintype
  let e (i : ι) := chartAt E (fs.c i)
  let ρ := fs.toSmoothPartitionOfUnity
  have hρ (i : ι) : tsupport (ρ i) ⊆ (e i).source := hfs.toSmoothPartitionOfUnity i
  have hsum (x : X) : ∑ i, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  let μ := basisVolume basis
  letI : μ.IsAddHaarMeasure := isHaarBasisVolume basis
  let r (i j : ι) : E → ℝ := ρ i ∘ (e j).symm
  have hr (i j : ι) : ContDiffOn ℝ ∞ (r i j) (e j).target := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (ρ i).contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞))
  let W (i : ι) (z : E) : E := d (fs.c i) z • V (fs.c i) z
  let L (i : ι) (z : E) : ℝ := LinearMap.trace ℝ E (fderiv ℝ (W i) z).toLinearMap
  let A (i : ι) : E → ℝ := (e i).target.indicator fun z => r i i z * L i z
  let G (i j : ι) (z : E) : ℝ := d (fs.c j) z * fderiv ℝ (r i j) z (V (fs.c j) z)
  -- C i j integrates the derivative of cutoff i against cutoff j in chart j.
  let C (i j : ι) : ℝ := ∫ z in (e j).target, r j j z * G i j z ∂μ
  have hW (i : ι) : ContDiffOn ℝ ∞ (W i) (e i).target := (hd _).smul (hV _)
  have hG (i j : ι) : ContDiffOn ℝ 0 (G i j) (e j).target := by
    have hD := (hr i j).fderiv_of_isOpen (e j).open_target (m := 0) (by simp)
    exact ((hd _).of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)).mul
      (hD.clm_apply ((hV _).of_le (by simp)))
  have hr0 (i j : ι) {z : E} (hz : z ∈ (e j).target) (h : (e j).symm z ∉ tsupport (ρ i)) :
      G i j z = 0 := by
    have he : fderiv ℝ (r i j) z = 0 := chartCutoffDeriv_zero hz h
    simp [G, he]
  have hcA (i : ι) : Continuous (A i) ∧ HasCompactSupport (A i) := by
    have hD := (hW i).fderiv_of_isOpen (e i).open_target (m := 0) (by simp)
    have hL : ContinuousOn (L i) (e i).target :=
      trace_continuous.comp_continuousOn hD.continuousOn
    have hh : ContDiffOn ℝ 0 (fun z => r i i z * L i z) (e i).target :=
      contDiffOn_zero.mpr ((hr i i).continuousOn.mul hL)
    obtain ⟨hc, hK⟩ := chartExtend (isClosed_tsupport (ρ i)).isCompact (hρ i) hh
      (fun z _ hz => by simp [r, image_eq_zero_of_notMem_tsupport hz])
    exact ⟨hc.continuous, hK⟩
  have hA (i : ι) : Continuous (A i) ∧ Integrable (A i) μ ∧ 0 ≤ A i := by
    refine ⟨(hcA i).1, (hcA i).1.integrable_of_hasCompactSupport (hcA i).2, fun z => ?_⟩
    by_cases hz : z ∈ (e i).target
    · rw [show A i z = r i i z * L i z from indicator_of_mem hz _]
      exact
        mul_nonneg (ρ.nonneg i ((e i).symm z)) (hnonneg (fs.c i) z hz)
    · simp [A, hz]
  have hiOn {i : ι} {g : E → ℝ} (hc : ContDiffOn ℝ 0 g (e i).target)
      (hv : ∀ z ∈ (e i).target, (e i).symm z ∉ tsupport (ρ i) → g z = 0) :
      IntegrableOn g (e i).target μ := by
    obtain ⟨h₁, h₂⟩ := chartExtend (isClosed_tsupport (ρ i)).isCompact (hρ i) hc hv
    exact (integrable_indicator_iff (e i).open_target.measurableSet).mp
      (h₁.continuous.integrable_of_hasCompactSupport h₂)
  have hC (i j : ι) : IntegrableOn (fun z => r j j z * G i j z) (e j).target μ :=
    hiOn (((hr j j).of_le (by simp)).mul (hG i j))
      (fun z _ hz => by simp [r, image_eq_zero_of_notMem_tsupport hz])
  have hC' (i j : ι) : IntegrableOn (fun z => r j i z * G i i z) (e i).target μ :=
    hiOn (((hr j i).of_le (by simp)).mul (hG i i))
      (fun z hz h => by simp [hr0 i i hz h])
  have htr (i j : ι) : C i j = ∫ z in (e i).target, r j i z * G i i z ∂μ := by
    symm
    let f := (e i).symm.trans (e j)
    have hDiff (z : E) (hz : z ∈ f.source) : DifferentiableAt ℝ (f : E → E) z := by
      have hCD : ContDiffOn ℝ ∞ (f : E → E) f.source := by
        apply contMDiffOn_iff_contDiffOn.mp
        apply (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := fs.c j)).comp
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := fs.c i)).mono ?_)
        · exact fun w hw => (show w ∈ (e i).target ∩ (e i).symm ⁻¹' (e j).source from hw).2
        · exact fun w hw => (show w ∈ (e i).target ∩ (e i).symm ⁻¹' (e j).source from hw).1
      exact (hCD.contDiffAt (f.open_source.mem_nhds hz)).differentiableAt (by simp)
    apply chartRestrictionIntegral hDiff
    · intro z _ hz
      have hn : (e i).symm z ∉ tsupport (ρ j) := fun h => hz (hρ j h)
      simp [r, image_eq_zero_of_notMem_tsupport hn]
    · intro w hw hw'
      simp [hr0 i j hw (fun h => hw' (hρ i h))]
    · intro z hz
      have hz₁ : z ∈ (e i).target := (show z ∈ (e i).target ∩ (e i).symm ⁻¹' (e j).source from hz).1
      have hz₂ : f z ∈ (e j).target := (show f z ∈ (e j).target ∩ (e j).symm ⁻¹' (e i).source from
        f.map_source hz).1
      have he (w : E) (hw : w ∈ f.source) : (e j).symm (f w) = (e i).symm w :=
        (e j).left_inv (show w ∈ (e i).target ∩ (e i).symm ⁻¹' (e j).source from hw).2
      have heq : r i i =ᶠ[𝓝 z] r i j ∘ f := by
        filter_upwards [f.open_source.mem_nhds hz] with w hw
        simp only [r, Function.comp_apply, he w hw]
      have hf := hDiff z hz
      have hdρ := (hr i j).differentiableOn (by simp) (f z) hz₂
      have hrD := heq.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp z (hdρ.differentiableAt ((e j).open_target.mem_nhds hz₂)) hf] at hrD
      have hv : fderiv ℝ (f : E → E) z (V (fs.c i) z) = V (fs.c j) (f z) :=
        hVglue (fs.c i) (fs.c j) z hz
      have hden : d (fs.c i) z = |(fderiv ℝ (f : E → E) z).det| * d (fs.c j) (f z) :=
        hdglue (fs.c i) (fs.c j) z hz
      change r j i z * G i i z = |(fderiv ℝ (f : E → E) z).det| * (r j j (f z) * G i j (f z))
      simp only [G, hrD, ContinuousLinearMap.comp_apply, hv, hden, r, Function.comp_apply, he z hz]
      ring
  have hcancel (j : ι) : ∑ i, C i j = 0 := by
    simp only [C]
    rw [← integral_finsetSum _ (fun i _ => hC i j)]
    calc
      _ = ∫ _z in (e j).target, (0 : ℝ) ∂μ := by
        apply setIntegral_congr_fun (e j).open_target.measurableSet
        intro z hz
        have hsum' : (fun w => ∑ i, r i j w) = fun _ => 1 :=
          funext fun w => hsum ((e j).symm w)
        have he := congrArg (fun f : E → ℝ => fderiv ℝ f z (V (fs.c j) z)) hsum'
        rw [fderiv_fun_sum (fun i _ => (hr i j).differentiableOn (by simp) z hz
          |>.differentiableAt ((e j).open_target.mem_nhds hz))] at he
        simp only [fderiv_const_apply, zero_apply] at he
        simp only [G, ← Finset.mul_sum, ← ContinuousLinearMap.sum_apply, he, mul_zero]
      _ = 0 := integral_zero _ _
  have hdiv (i : ι) : (∫ z, A i z ∂μ) + ∑ j, C i j = 0 := by
    let U : E → E := (e i).target.indicator fun z => r i i z • W i z
    have hU := chartExtend (isClosed_tsupport (ρ i)).isCompact (hρ i)
      (((hr i i).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).smul ((hW i).of_le (by simp)))
      (fun z _ hz => by simp [r, image_eq_zero_of_notMem_tsupport hz])
    have hInt := integral_trace_basis basis U hU.1 hU.2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (e i).target)
      (f := fun z => LinearMap.trace ℝ E (fderiv ℝ U z).toLinearMap)
      (μ := μ) (fun z hz => ?_)] at hInt
    · simp only [htr]
      rw [← integral_finsetSum _ (fun j _ => hC' i j), ← integral_indicator (e i).open_target.measurableSet]
      rw [← integral_add ((hA i).2.1) (integrable_indicator_iff (e i).open_target.measurableSet |>.2
        (integrable_finsetSum _ (fun j _ => hC' i j)))]
      convert hInt using 1
      rw [← integral_indicator (e i).open_target.measurableSet]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ (e i).target
      · have hEq : U =ᶠ[𝓝 z] fun w => r i i w • W i w := by
          filter_upwards [(e i).open_target.mem_nhds hz] with w hw using indicator_of_mem hw _
        simp only [A, indicator_of_mem hz, hEq.fderiv_eq]
        rw [trace_fderiv_smul ((hr i i).differentiableOn (by simp) z hz
          |>.differentiableAt ((e i).open_target.mem_nhds hz))
          ((hW i).differentiableOn (by simp) z hz |>.differentiableAt ((e i).open_target.mem_nhds hz)),
          ← Finset.sum_mul]
        change _ = r i i z * L i z + fderiv ℝ (r i i) z (W i z)
        rw [show (∑ j, r j i z) = 1 from hsum ((e i).symm z), one_mul]
        simp [G, W, smul_eq_mul]
      · simp [A, hz]
    · have hf : fderiv ℝ U z = 0 := by
        apply notMem_support.mp
        intro h
        have hU' : tsupport U ⊆ (e i) '' tsupport (ρ i) := by
          apply closure_minimal _ ((isClosed_tsupport (ρ i)).isCompact.image_of_continuousOn
            ((e i).continuousOn.mono (hρ i))).isClosed
          intro w hw
          have hwt : w ∈ (e i).target := by
            by_contra hh
            exact hw (indicator_of_notMem hh _)
          refine ⟨(e i).symm w, ?_, (e i).right_inv hwt⟩
          by_contra he
          exact hw (by simp [U, r, hwt, image_eq_zero_of_notMem_tsupport he])
        obtain ⟨x, hx, rfl⟩ := hU' (support_fderiv_subset ℝ h)
        exact hz ((e i).map_source (hρ i hx))
      simp [hf]
  have hAz := zero_of_total_divergence A C hA hdiv hcancel
  intro x
  have hex : ∃ i, 0 < ρ i x := by
    by_contra! h
    have hzero : ∑ i, ρ i x = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (ρ.nonneg i x)
    linarith [hsum x]
  obtain ⟨i, hi⟩ := hex
  have hx : x ∈ (e i).source := hρ i (subset_tsupport _ (ne_of_gt hi))
  refine ⟨fs.c i, hx, ?_⟩
  have hz := hAz i (e i x)
  rw [show A i (e i x) = ρ i x * L i (e i x) by
    simp [A, (e i).map_source hx, r, (e i).left_inv hx]] at hz
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hi)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private theorem metricInverse_apply (g : E →L[ℝ] E →L[ℝ] ℝ)
    (pos : ∀ u ≠ 0, 0 < g u u) (α : E →L[ℝ] ℝ) :
    g (g.inverse α) = α := by
  let e : E ≃L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearEquiv.ofBijective g
    (LinearMap.ker_eq_bot.mpr (metricBijective g pos).1)
    (LinearMap.range_eq_top.mpr (metricBijective g pos).2)
  change e ((e : E →L[ℝ] E →L[ℝ] ℝ).inverse α) = _
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply α

private noncomputable def kahlerVector (g : E →L[ℝ] E →L[ℝ] ℝ)
    (α : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) : E :=
  g.inverse (B.flip (g.inverse α))

private theorem contDiffAt_metricInverse {g : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    {n : ℕ∞ω} (hg : ContDiffAt ℝ n g z)
    (pos : ∀ u ≠ 0, 0 < g z u u) :
    ContDiffAt ℝ n (fun w => (g w).inverse) z := by
  let e : E ≃L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearEquiv.ofBijective (g z)
    (LinearMap.ker_eq_bot.mpr (metricBijective (g z) pos).1)
    (LinearMap.range_eq_top.mpr (metricBijective (g z) pos).2)
  have h : ContDiffAt ℝ n ContinuousLinearMap.inverse (g z) := contDiffAt_map_inverse e
  exact h.comp z hg

private theorem contDiffAt_kahlerVector {g B : E → E →L[ℝ] E →L[ℝ] ℝ}
    {α : E → E →L[ℝ] ℝ} {z : E} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g z) (hα : ContDiffAt ℝ n α z) (hB : ContDiffAt ℝ n B z)
    (pos : ∀ u ≠ 0, 0 < g z u u) :
    ContDiffAt ℝ n (fun w => kahlerVector (g w) (α w) (B w)) z := by
  have hi := contDiffAt_metricInverse hg pos
  let L := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffAt ℝ n (⇑L) (B z) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (n := n) L).contDiffAt
  have hh : ContDiffAt ℝ n (⇑L ∘ B) z :=
    ContDiffAt.comp (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (G := E →L[ℝ] E →L[ℝ] ℝ) z hL hB
  exact hi.clm_apply (hh.clm_apply (hi.clm_apply hα))

private theorem kahlerVector_glue {g h B C : E →L[ℝ] E →L[ℝ] ℝ}
    {α β : E →L[ℝ] ℝ} {D : E → E} (hD : Surjective D)
    (pg : ∀ u ≠ 0, 0 < g u u) (ph : ∀ u ≠ 0, 0 < h u u)
    (hg : ∀ u v, g u v = h (D u) (D v))
    (hα : ∀ u, α u = β (D u)) (hB : ∀ u v, B u v = C (D u) (D v)) :
    D (kahlerVector g α B) = kahlerVector h β C := by
  have e₁ : D (g.inverse α) = h.inverse β := by
    apply (metricBijective h ph).1
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hD w
    rw [← hg, metricInverse_apply g pg, metricInverse_apply h ph, hα]
  apply (metricBijective h ph).1
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := hD w
  rw [← hg]
  simp only [kahlerVector, metricInverse_apply g pg, metricInverse_apply h ph,
    ContinuousLinearMap.flip_apply, hB, e₁]

set_option maxHeartbeats 1000000 in
private theorem kahlerWeightedDivergence {n : ℕ} (basis : Module.Basis (Fin n) ℝ E)
    {s : Set E} (hs : IsOpen s) {z : E} (hz : z ∈ s)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {α : E → E →L[ℂ] ℂ}
    (hg : ContDiffOn ℝ ∞ g s) (hα : AnalyticOnNhd ℂ α s)
    (hmetric : ∀ w ∈ s, (∀ u ≠ 0, 0 < g w u u) ∧
      ∀ u v, g w u v = g w v u ∧ g w (Complex.I • u) (Complex.I • v) = g w u v)
    (closed : ∀ u v w, fderiv ℝ (fun t => g t (Complex.I • v) w) z u +
      fderiv ℝ (fun t => g t (Complex.I • w) u) z v +
      fderiv ℝ (fun t => g t (Complex.I • u) v) z w = 0) :
    let V (w : E) := kahlerVector (g w) (oneRe (α w)) (twoRe (exteriorC α w))
    let L := LinearMap.trace ℝ E
      (fderiv ℝ (fun w => metricDensity basis (g w) • V w) z).toLinearMap
    0 ≤ L ∧ (L = 0 → exteriorC α z = 0) := by
  let A : E → E →L[ℝ] ℝ := oneRe ∘ α
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := twoRe ∘ exteriorC α
  let b (w : E) := (g w).inverse (A w)
  let V (w : E) := kahlerVector (g w) (A w) (B w)
  let d (w : E) := metricDensity basis (g w)
  have hs' := hs.mem_nhds hz
  have hcG := (hg.contDiffAt hs')
  have hcA : ContDiffAt ℝ ∞ A z :=
    (oneRe (E := E)).contDiff.contDiffAt.comp z
      (((hα z hz).contDiffAt (n := ∞)).restrict_scalars ℝ)
  have hcB' : ContDiffAt ℝ ∞ (exteriorC α) z :=
    ((analyticExterior α (hα z hz)).contDiffAt (n := ∞)).restrict_scalars ℝ
  have hCL : ContDiffAt ℝ ∞ (⇑(twoRe (E := E))) (exteriorC α z) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℂ] E →L[ℂ] ℂ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (n := ∞) (twoRe (E := E))).contDiffAt
  have hcB : ContDiffAt ℝ ∞ B z :=
    ContDiffAt.comp (E := E) (F := E →L[ℂ] E →L[ℂ] ℂ)
      (G := E →L[ℝ] E →L[ℝ] ℝ) z hCL hcB'
  obtain ⟨pos, hHerm⟩ := hmetric z hz
  have sym (u v) := (hHerm u v).1
  have herm (u v) := (hHerm u v).2
  have hdG := hcG.differentiableAt (by simp)
  obtain ⟨dsym, dherm⟩ :=
    differentiateHermitian hs' hdG (fun w hw => (hmetric w hw).2)
  have hclosed (u v w : E) : fderiv ℝ g z u (Complex.I • v) w +
      fderiv ℝ g z v (Complex.I • w) u + fderiv ℝ g z w (Complex.I • u) v = 0 := by
    simpa only [fderivMetricEval hdG] using closed u v w
  obtain ⟨Γ, torsion, compat, complex⟩ :=
    connectionExists (g z) (fderiv ℝ g z) pos sym herm dsym dherm hclosed
  have hA := hcA.differentiableAt (by simp)
  have hB := hcB.differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b z :=
    ((contDiffAt_metricInverse hcG pos).clm_apply hcA).differentiableAt (by simp)
  have hV : DifferentiableAt ℝ V z :=
    (contDiffAt_kahlerVector hcG hcA hcB pos).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ d z :=
    (contDiffAt_metricDensity basis hcG pos sym).differentiableAt (by simp)
  have halt (u v : E) : B z u v = -B z v u := by
    change (fderiv ℂ α z u v - fderiv ℂ α z v u).re =
      -(fderiv ℂ α z v u - fderiv ℂ α z u v).re
    simp only [Complex.sub_re]
    ring
  have haB (u v : E) : B z (Complex.I • u) (Complex.I • v) = -B z u v := by
    change (exteriorC α z (Complex.I • u) (Complex.I • v)).re = -(exteriorC α z u v).re
    simp [map_smul, smul_smul, Complex.I_mul_I]
  have hadB (u v w : E) :
      fderiv ℝ B z (Complex.I • u) (Complex.I • v) w = -fderiv ℝ B z u v w := by
    simp only [B, fderivTwoRe _ (analyticExterior α (hα z hz)).differentiableAt]
    simp [map_smul, smul_smul, Complex.I_mul_I]
  have hreal (u v : E) : fderiv ℝ A z u v - fderiv ℝ A z v u = B z u v :=
    (realExterior_eq α (hα z hz).differentiableAt u v).symm
  have heb : ∀ᶠ w in 𝓝 z, ∀ v, g w (b w) v = A w v := by
    filter_upwards [hs'] with w hw v
    exact congrArg (fun L : E →L[ℝ] ℝ => L v)
      (metricInverse_apply (g w) (hmetric w hw).1 (A w))
  have heV : ∀ᶠ w in 𝓝 z, ∀ v, g w (V w) v = B w v (b w) := by
    filter_upwards [hs'] with w hw v
    exact congrArg (fun L : E →L[ℝ] ℝ => L v)
      (metricInverse_apply (g w) (hmetric w hw).1 ((B w).flip (b w)))
  have hD := localDivergence hdG hB hA hb hV pos sym herm halt haB hadB hreal
    heb heV Γ torsion compat complex
  let T := fderiv ℝ V z + Γ.flip (V z)
  have heq : LinearMap.trace ℝ E (fderiv ℝ (fun w => d w • V w) z).toLinearMap =
      d z * LinearMap.trace ℝ E T.toLinearMap := by
    rw [trace_fderiv_smul hd hV, fderiv_metricDensity basis hdG pos sym (Γ (V z)) (V z)
      (compat (V z))]
    have hh : Γ (V z) = Γ.flip (V z) := by ext u; exact torsion _ _
    rw [hh]
    change _ = d z * LinearMap.trace ℝ E ((fderiv ℝ V z).toLinearMap +
      (Γ.flip (V z)).toLinearMap)
    rw [map_add, mul_add]
  have hdp : 0 < d z := Real.sqrt_pos.2 (posDetGram basis (g z) pos sym)
  constructor
  · change 0 ≤ LinearMap.trace ℝ E (fderiv ℝ (fun w => d w • V w) z).toLinearMap
    rw [heq]
    exact mul_nonneg hdp.le hD.1
  · intro h
    change LinearMap.trace ℝ E (fderiv ℝ (fun w => d w • V w) z).toLinearMap = 0 at h
    rw [heq] at h
    exact exteriorC_eq_zero_of_real (hD.2 ((mul_eq_zero.mp h).resolve_left hdp.ne'))

end

section

variable {p k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model p k) X]
  [IsManifold 𝓘(ℂ, Model p k) ω X]

private theorem analyticChange {c d : OpenPartialHomeomorph X (Model p k)}
    (hc : ContMDiffOn 𝓘(ℂ, Model p k) 𝓘(ℂ, Model p k) ω c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℂ, Model p k) 𝓘(ℂ, Model p k) ω d d.source)
    {z : Model p k} (hz : z ∈ c.target) (hz' : c.symm z ∈ d.source) :
    AnalyticAt ℂ (d ∘ c.symm) z :=
  (contMDiffAt_iff_contDiffAt.mp
    ((hd.contMDiffAt (d.open_source.mem_nhds hz')).comp z
      (hc.contMDiffAt (c.open_target.mem_nhds hz)))).analyticAt

private theorem transitionDerivative {c d : FoliationChart p k X} {x : X}
    {h : Coordinates k → Coordinates k} (hh : c.IsTransverseChange d x h) :
    ∀ v : Model p k, (fderiv ℂ (d.chart ∘ c.chart.symm) (c.chart x) v).2 =
      fderiv ℂ h (c.chart x).2 v.2 := by
  rcases hh with ⟨hc, hd, hh, he⟩
  have ht := c.chart.map_source hc
  have hc' := c.chart.left_inv hc
  have hd' : c.chart.symm (c.chart x) ∈ d.chart.source := by rwa [hc']
  have ha := analyticChange c.holomorphic_inv d.holomorphic ht hd'
  let z := c.chart x
  have he' : (fun q : Model p k => (d.chart (c.chart.symm q)).2) =ᶠ[𝓝 z]
      (h ∘ Prod.snd) := by
    have hcont : Tendsto c.chart.symm (𝓝 z) (𝓝 x) := by
      rw [← hc']
      exact c.chart.symm.continuousAt ht
    filter_upwards [he.comp_tendsto hcont, c.chart.open_target.mem_nhds ht] with q hq hqt
    simpa only [Function.comp_apply, c.chart.right_inv hqt] using hq
  have hleft : HasFDerivAt (fun q => (d.chart (c.chart.symm q)).2) _ z :=
    ha.differentiableAt.hasFDerivAt.snd
  have hright := hh.differentiableAt.hasFDerivAt.comp z hasFDerivAt_snd
  intro v
  have hD := he'.fderiv_eq (𝕜 := ℂ)
  rw [hleft.fderiv, hright.fderiv] at hD
  exact congrArg (fun L => L v) hD

variable {F : HolomorphicFoliation p k X}
  {A : F.charts → Model p k → (Coordinates k →L[ℂ] Coordinates k)}

private abbrev OneForm (p k : ℕ) := Model p k → (Model p k →L[ℂ] Coordinates k)

private noncomputable def pullOne (α : OneForm p k) (f : Model p k → Model p k) :
    OneForm p k := fun z => (α (f z)).comp (fderiv ℂ f z)

private noncomputable def foliationOne (A : F.charts → Model p k → (Coordinates k →L[ℂ] Coordinates k))
    (c : F.charts) : OneForm p k :=
  fun z => (A c z).comp (ContinuousLinearMap.snd ℂ (Coordinates p) (Coordinates k))

private theorem analyticPullOne {α : OneForm p k} {f : Model p k → Model p k} {z : Model p k}
    (hα : AnalyticAt ℂ α (f z)) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (pullOne α f) z := by
  have hp : AnalyticAt ℂ (fun w => (α (f w), fderiv ℂ f w)) z :=
    (hα.comp hf).prod hf.fderiv
  exact ((ContinuousLinearMap.compL ℂ (Model p k) (Model p k) (Coordinates k)).analyticAt_bilinear
    (α (f z), fderiv ℂ f z)).comp_of_eq hp rfl

private theorem fderivChartComp (c b d : OpenPartialHomeomorph X (Model p k))
    {z : Model p k} (hz : z ∈ c.target) (hy : c.symm z ∈ b.source)
    (hf : DifferentiableAt ℂ (b ∘ c.symm) z)
    (hg : DifferentiableAt ℂ (d ∘ b.symm) (b (c.symm z))) :
    fderiv ℂ (d ∘ c.symm) z =
      (fderiv ℂ (d ∘ b.symm) (b (c.symm z))).comp (fderiv ℂ (b ∘ c.symm) z) := by
  have he : (d ∘ c.symm) =ᶠ[𝓝 z] (d ∘ b.symm) ∘ (b ∘ c.symm) := by
    filter_upwards [(c.symm.continuousAt hz).preimage_mem_nhds (b.open_source.mem_nhds hy)] with u hu
    simp only [Function.comp_apply, b.left_inv hu]
  rw [he.fderiv_eq, fderiv_comp z hg hf]
  rfl

private theorem analyticFoliationOne (c : F.charts)
    (hA : AnalyticOnNhd ℂ (A c) c.val.chart.target) :
    AnalyticOnNhd ℂ (foliationOne A c) c.val.chart.target := by
  intro z hz
  let L := (ContinuousLinearMap.compL ℂ (Model p k) (Coordinates k) (Coordinates k)).flip
    (ContinuousLinearMap.snd ℂ (Coordinates p) (Coordinates k))
  exact (L.analyticAt (A c z)).comp (hA z hz)

private theorem fderivFoliationOne (c : F.charts) {z : Model p k}
    (hA : AnalyticAt ℂ (A c) z) (u v : Model p k) :
    fderiv ℂ (foliationOne A c) z u v = fderiv ℂ (A c) z u v.2 := by
  let L := (ContinuousLinearMap.compL ℂ (Model p k) (Coordinates k) (Coordinates k)).flip
    (ContinuousLinearMap.snd ℂ (Coordinates p) (Coordinates k))
  have hD : HasFDerivAt (foliationOne A c) (L.comp (fderiv ℂ (A c) z)) z :=
    L.hasFDerivAt.comp z hA.differentiableAt.hasFDerivAt
  rw [hD.fderiv]
  rfl

private theorem foliationOneGlue
    (glue : ∀ (c d : F.charts) (x : X), x ∈ c.val.chart.source → x ∈ d.val.chart.source →
      ∀ v : Coordinates k, A c (c.val.chart x) v =
        A d (d.val.chart x) ((fderiv ℂ (d.val.chart ∘ c.val.chart.symm)
          (c.val.chart x) (0, v)).2))
    (c d : F.charts) (x : X) (hc : x ∈ c.val.chart.source) (hd : x ∈ d.val.chart.source) :
    foliationOne A c (c.val.chart x) =
      pullOne (foliationOne A d) (d.val.chart ∘ c.val.chart.symm) (c.val.chart x) := by
  obtain ⟨h, hh⟩ := F.compatible c d x hc hd
  apply ContinuousLinearMap.ext
  intro v
  have hs := (transitionDerivative hh (0, v.2)).trans (transitionDerivative hh v).symm
  have hcv := glue c d x hc hd v.2
  rw [hs] at hcv
  simpa [pullOne, foliationOne, Function.comp_apply, c.val.chart.left_inv hc] using hcv

private noncomputable def ambientOne (A : F.charts → Model p k → (Coordinates k →L[ℂ] Coordinates k))
    (a : X) : OneForm p k := fun z =>
  let x := (chartAt (Model p k) a).symm z
  let c := Classical.choose (F.covers x)
  pullOne (foliationOne A c) (c.val.chart ∘ (chartAt (Model p k) a).symm) z

private theorem ambientOneEq
    (glue : ∀ (c d : F.charts) (x : X), x ∈ c.val.chart.source → x ∈ d.val.chart.source →
      ∀ v : Coordinates k, A c (c.val.chart x) v =
        A d (d.val.chart x) ((fderiv ℂ (d.val.chart ∘ c.val.chart.symm)
          (c.val.chart x) (0, v)).2))
    (a : X) (c : F.charts) {z : Model p k} (hz : z ∈ (chartAt (Model p k) a).target)
    (hc : (chartAt (Model p k) a).symm z ∈ c.val.chart.source) :
    ambientOne A a z = pullOne (foliationOne A c)
      (c.val.chart ∘ (chartAt (Model p k) a).symm) z := by
  let e := chartAt (Model p k) a
  let x := e.symm z
  let d := Classical.choose (F.covers x)
  have hd : x ∈ d.val.chart.source := Classical.choose_spec (F.covers x)
  have ha₁ := analyticChange (contMDiffOn_chart_symm (I := 𝓘(ℂ, Model p k)) (n := ω) (x := a))
    d.val.holomorphic hz hd
  have hdx : d.val.chart.symm (d.val.chart x) ∈ c.val.chart.source := by
    rwa [d.val.chart.left_inv hd]
  have ha₂ := analyticChange d.val.holomorphic_inv c.val.holomorphic
    (d.val.chart.map_source hd) hdx
  have hD := fderivChartComp e d.val.chart c.val.chart hz hd ha₁.differentiableAt ha₂.differentiableAt
  have hG := foliationOneGlue glue d c x hd hc
  change (foliationOne A d (d.val.chart x)).comp (fderiv ℂ (d.val.chart ∘ e.symm) z) =
    (foliationOne A c (c.val.chart x)).comp (fderiv ℂ (c.val.chart ∘ e.symm) z)
  apply ContinuousLinearMap.ext
  intro v
  rw [hG, hD]
  simp only [pullOne, ContinuousLinearMap.comp_apply, Function.comp_apply, d.val.chart.left_inv hd]
  rfl

private theorem ambientOneAnalytic
    (hA : ∀ c, AnalyticOnNhd ℂ (A c) c.val.chart.target)
    (glue : ∀ (c d : F.charts) (x : X), x ∈ c.val.chart.source → x ∈ d.val.chart.source →
      ∀ v : Coordinates k, A c (c.val.chart x) v =
        A d (d.val.chart x) ((fderiv ℂ (d.val.chart ∘ c.val.chart.symm)
          (c.val.chart x) (0, v)).2))
    (a : X) : AnalyticOnNhd ℂ (ambientOne A a) (chartAt (Model p k) a).target := by
  intro z hz
  let e := chartAt (Model p k) a
  obtain ⟨c, hc⟩ := F.covers (e.symm z)
  have ht := analyticChange (contMDiffOn_chart_symm (I := 𝓘(ℂ, Model p k)) (n := ω) (x := a))
    c.val.holomorphic hz hc
  have hα := analyticFoliationOne c (hA c) _ (c.val.chart.map_source hc)
  refine (analyticPullOne hα ht).congr ?_
  filter_upwards [e.open_target.mem_nhds hz,
    (e.symm.continuousAt hz).preimage_mem_nhds (c.val.chart.open_source.mem_nhds hc)] with w hw hw'
  exact (ambientOneEq glue a c hw hw').symm

private theorem ambientOneGlue
    (glue : ∀ (c d : F.charts) (x : X), x ∈ c.val.chart.source → x ∈ d.val.chart.source →
      ∀ v : Coordinates k, A c (c.val.chart x) v =
        A d (d.val.chart x) ((fderiv ℂ (d.val.chart ∘ c.val.chart.symm)
          (c.val.chart x) (0, v)).2))
    (a b : X) (z : Model p k) (hz : z ∈ (chartAt (Model p k) a).target)
    (hx : (chartAt (Model p k) a).symm z ∈ (chartAt (Model p k) b).source) :
    ambientOne A a z =
      pullOne (ambientOne A b) (chartAt (Model p k) b ∘ (chartAt (Model p k) a).symm) z := by
  let e := chartAt (Model p k) a
  let e' := chartAt (Model p k) b
  let x := e.symm z
  obtain ⟨c, hc⟩ := F.covers x
  have hz' := e'.map_source hx
  have hc' : e'.symm (e' x) ∈ c.val.chart.source := by rwa [e'.left_inv hx]
  have ha₁ := analyticChange (contMDiffOn_chart_symm (I := 𝓘(ℂ, Model p k)) (n := ω) (x := a))
    (contMDiffOn_chart (I := 𝓘(ℂ, Model p k)) (n := ω) (x := b)) hz hx
  have ha₂ := analyticChange (contMDiffOn_chart_symm (I := 𝓘(ℂ, Model p k)) (n := ω) (x := b))
    c.val.holomorphic hz' hc'
  have hD := fderivChartComp e e' c.val.chart hz hx ha₁.differentiableAt ha₂.differentiableAt
  rw [ambientOneEq glue a c hz hc]
  change pullOne (foliationOne A c) (c.val.chart ∘ e.symm) z =
    pullOne (ambientOne A b) (e' ∘ e.symm) z
  simp only [pullOne, Function.comp_apply]
  rw [ambientOneEq glue b c hz' hc', hD]
  apply ContinuousLinearMap.ext
  intro v
  have hbase : (chartAt (Model p k) b).symm (e' ((chartAt (Model p k) a).symm z)) = e.symm z :=
    e'.left_inv hx
  simp only [pullOne, ContinuousLinearMap.comp_apply, Function.comp_apply, hbase]
  rfl

private theorem closedPullOne {α : OneForm p k} {f : Model p k → Model p k} {z : Model p k}
    (hα : AnalyticAt ℂ α (f z)) (hf : AnalyticAt ℂ f z)
    (hclosed : ∀ u v, fderiv ℂ α (f z) u v = fderiv ℂ α (f z) v u) :
    ∀ u v, fderiv ℂ (pullOne α f) z u v = fderiv ℂ (pullOne α f) z v u := by
  have hD := (hα.differentiableAt.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt).clm_comp
    hf.fderiv.differentiableAt.hasFDerivAt
  have hsym := (show ContDiffAt ℂ ω f z from hf.contDiffAt).isSymmSndFDerivAt (by simp)
  have hD' : HasFDerivAt (pullOne α f) _ z := hD
  intro u v
  rw [hD'.fderiv]
  change α (f z) (fderiv ℂ (fderiv ℂ f) z u v) + fderiv ℂ α (f z) (fderiv ℂ f z u) (fderiv ℂ f z v) =
    α (f z) (fderiv ℂ (fderiv ℂ f) z v u) + fderiv ℂ α (f z) (fderiv ℂ f z v) (fderiv ℂ f z u)
  rw [hsym u v, hclosed (fderiv ℂ f z u) (fderiv ℂ f z v)]

private theorem standardChangeAnalytic (a b : X) (z : Model p k)
    (hz : z ∈ (chartAt (Model p k) a).target)
    (hx : (chartAt (Model p k) a).symm z ∈ (chartAt (Model p k) b).source) :
    AnalyticAt ℂ (chartAt (Model p k) b ∘ (chartAt (Model p k) a).symm) z :=
  analyticChange (contMDiffOn_chart_symm (I := 𝓘(ℂ, Model p k)) (n := ω))
    (contMDiffOn_chart (I := 𝓘(ℂ, Model p k)) (n := ω)) hz hx

private theorem standardChangeSurj (a b : X) (z : Model p k)
    (hz : z ∈ (chartAt (Model p k) a).target)
    (hx : (chartAt (Model p k) a).symm z ∈ (chartAt (Model p k) b).source) :
    Surjective (fderiv ℂ (chartAt (Model p k) b ∘ (chartAt (Model p k) a).symm) z) := by
  let e := chartAt (Model p k) a
  let c := chartAt (Model p k) b
  let w := c (e.symm z)
  have hw : w ∈ c.target := c.map_source hx
  have hw' : c.symm w ∈ e.source := by
    rw [show c.symm w = e.symm z from c.left_inv hx]
    exact e.map_target hz
  have hD := fderivChartComp c e c hw hw'
    (standardChangeAnalytic b a w hw hw').differentiableAt
    (standardChangeAnalytic a b (e (c.symm w)) (e.map_source hw') (by
      rw [e.left_inv hw']
      exact c.map_target hw)).differentiableAt
  have hid : (c ∘ c.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [c.open_target.mem_nhds hw] with y hy
    exact c.right_inv hy
  rw [hid.fderiv_eq, fderiv_id] at hD
  have he : e (c.symm w) = z := (congrArg e (c.left_inv hx)).trans (e.right_inv hz)
  rw [he] at hD
  intro v
  exact ⟨fderiv ℂ (e ∘ c.symm) w v, (congrArg (fun L : Model p k →L[ℂ] Model p k => L v) hD).symm⟩

private theorem standardExteriorGlue
    (α : X → Model p k → Model p k →L[ℂ] ℂ)
    (hα : ∀ a, AnalyticOnNhd ℂ (α a) (chartAt (Model p k) a).target)
    (glue : ∀ (a b : X) (z : Model p k), z ∈ (chartAt (Model p k) a).target →
      (chartAt (Model p k) a).symm z ∈ (chartAt (Model p k) b).source →
      let f := chartAt (Model p k) b ∘ (chartAt (Model p k) a).symm
      α a z = (α b (f z)).comp (fderiv ℂ f z))
    (a b : X) (z : Model p k) (hz : z ∈ (chartAt (Model p k) a).target)
    (hx : (chartAt (Model p k) a).symm z ∈ (chartAt (Model p k) b).source) :
    let f := chartAt (Model p k) b ∘ (chartAt (Model p k) a).symm
    ∀ u v, exteriorC (α a) z u v =
      exteriorC (α b) (f z) (fderiv ℂ f z u) (fderiv ℂ f z v) := by
  let e := chartAt (Model p k) a
  let c := chartAt (Model p k) b
  let f := c ∘ e.symm
  have he : α a =ᶠ[𝓝 z] fun w => (α b (f w)).comp (fderiv ℂ f w) := by
    filter_upwards [e.open_target.mem_nhds hz,
      (e.symm.continuousAt hz).preimage_mem_nhds (c.open_source.mem_nhds hx)] with w hw hw'
    exact glue a b w hw hw'
  have h := exteriorC_pull (hα b (f z) (c.map_source hx)) (standardChangeAnalytic a b z hz hx)
  change ∀ u v : Model p k, exteriorC (α a) z u v =
    exteriorC (α b) (f z) (fderiv ℂ f z u) (fderiv ℂ f z v)
  intro u v
  simpa only [exteriorC, ← he.fderiv_eq (𝕜 := ℂ)] using h u v

set_option maxHeartbeats 1300000 in
private theorem scalarClosed [T2Space X] [CompactSpace X]
    (metric : HasKahlerMetric (Model p k) X)
    (α : X → Model p k → Model p k →L[ℂ] ℂ)
    (hα : ∀ a, AnalyticOnNhd ℂ (α a) (chartAt (Model p k) a).target)
    (glue : ∀ (a b : X) (z : Model p k), z ∈ (chartAt (Model p k) a).target →
      (chartAt (Model p k) a).symm z ∈ (chartAt (Model p k) b).source →
      let f := chartAt (Model p k) b ∘ (chartAt (Model p k) a).symm
      α a z = (α b (f z)).comp (fderiv ℂ f z)) :
    ∀ (a : X) (z : Model p k), z ∈ (chartAt (Model p k) a).target →
      ∀ u v, fderiv ℂ (α a) z u v = fderiv ℂ (α a) z v u := by
  classical
  let E := Model p k
  let e : X → OpenPartialHomeomorph X E := chartAt E
  letI : IsManifold 𝓘(ℝ, E) ∞ X := realManifold
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨g, hg, hmetric, hglue, hclosed⟩ := metric
  let b := Module.finBasis ℝ E
  let d (a : X) (z : E) := metricDensity b (g a z)
  let V (a : X) (z : E) := kahlerVector (g a z) (oneRe (α a z)) (twoRe (exteriorC (α a) z))
  have hd (a : X) : ContDiffOn ℝ ∞ (d a) (e a).target := by
    intro z hz
    exact (contDiffAt_metricDensity b ((hg a).contDiffAt ((e a).open_target.mem_nhds hz))
      (hmetric a z hz).1 (fun u v => ((hmetric a z hz).2 u v).1)).contDiffWithinAt
  have hV (a : X) : ContDiffOn ℝ ∞ (V a) (e a).target := by
    intro z hz
    have hA : ContDiffAt ℝ ∞ (oneRe ∘ α a) z :=
      (oneRe (E := E)).contDiff.contDiffAt.comp z
        (((hα a z hz).contDiffAt (n := ∞)).restrict_scalars ℝ)
    have hcB : ContDiffAt ℝ ∞ (exteriorC (α a)) z :=
      ((analyticExterior (α a) (hα a z hz)).contDiffAt (n := ∞)).restrict_scalars ℝ
    have hCL : ContDiffAt ℝ ∞ (⇑(twoRe (E := E))) (exteriorC (α a) z) :=
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℂ] E →L[ℂ] ℂ)
        (F := E →L[ℝ] E →L[ℝ] ℝ) (n := ∞) (twoRe (E := E))).contDiffAt
    have hB : ContDiffAt ℝ ∞ (twoRe ∘ exteriorC (α a)) z :=
      ContDiffAt.comp (E := E) (F := E →L[ℂ] E →L[ℂ] ℂ)
        (G := E →L[ℝ] E →L[ℝ] ℝ) z hCL hcB
    exact (contDiffAt_kahlerVector ((hg a).contDiffAt ((e a).open_target.mem_nhds hz))
      hA hB (hmetric a z hz).1).contDiffWithinAt
  have hVglue (a c : X) (z : E) (hz : z ∈ ((e a).symm.trans (e c)).source) :
      let f := (e a).symm.trans (e c)
      fderiv ℝ (f : E → E) z (V a z) = V c (f z) := by
    let f := e c ∘ (e a).symm
    have hz₁ : z ∈ (e a).target := (show z ∈ (e a).target ∩ (e a).symm ⁻¹' (e c).source from hz).1
    have hz₂ : (e a).symm z ∈ (e c).source :=
      (show z ∈ (e a).target ∩ (e a).symm ⁻¹' (e c).source from hz).2
    change fderiv ℝ f z (V a z) = V c (f z)
    rw [((standardChangeAnalytic a c z hz₁ hz₂).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    change fderiv ℂ f z (V a z) = V c (f z)
    apply kahlerVector_glue (standardChangeSurj a c z hz₁ hz₂) (hmetric a z hz₁).1
      (hmetric c (f z) ((e c).map_source hz₂)).1 (hglue a c z hz₁ hz₂)
    · intro u
      change (α a z u).re = (α c (f z) (fderiv ℂ f z u)).re
      rw [glue a c z hz₁ hz₂]
      rfl
    · intro u v
      exact congrArg Complex.re (standardExteriorGlue α hα glue a c z hz₁ hz₂ u v)
  have hdglue (a c : X) (z : E) (hz : z ∈ ((e a).symm.trans (e c)).source) :
      let f := (e a).symm.trans (e c)
      d a z = |(fderiv ℝ (f : E → E) z).det| * d c (f z) := by
    let f := e c ∘ (e a).symm
    have hz₁ : z ∈ (e a).target := (show z ∈ (e a).target ∩ (e a).symm ⁻¹' (e c).source from hz).1
    have hz₂ : (e a).symm z ∈ (e c).source :=
      (show z ∈ (e a).target ∩ (e a).symm ⁻¹' (e c).source from hz).2
    change d a z = |(fderiv ℝ f z).det| * d c (f z)
    apply metricDensity_pull
    rw [((standardChangeAnalytic a c z hz₁ hz₂).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact hglue a c z hz₁ hz₂
  have hlocal (a : X) (z : E) (hz : z ∈ (e a).target) :=
    kahlerWeightedDivergence b (e a).open_target hz (hg a) (hα a)
      (hmetric a) (hclosed a z hz)
  have hc := compactCoordinatesDivergence b V d hV hd hVglue hdglue
    (fun a z hz => (hlocal a z hz).1)
  intro a z hz u v
  let x := (e a).symm z
  obtain ⟨c, hcx, hcz⟩ := hc x
  have hzero : exteriorC (α c) (e c x) = 0 :=
    (hlocal c (e c x) ((e c).map_source hcx)).2 hcz
  have h := standardExteriorGlue α hα glue a c z hz hcx u v
  rw [show (e c ∘ (e a).symm) z = e c x from rfl, hzero] at h
  exact sub_eq_zero.mp (by simpa [exteriorC] using h)

private theorem ambientClosed [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (metric : HasKahlerMetric (Model p k) X)
    (α : X → OneForm p k)
    (hα : ∀ a, AnalyticOnNhd ℂ (α a) (chartAt (Model p k) a).target)
    (glue : ∀ (a b : X) (z : Model p k), z ∈ (chartAt (Model p k) a).target →
      (chartAt (Model p k) a).symm z ∈ (chartAt (Model p k) b).source →
      let f : Model p k → Model p k := chartAt (Model p k) b ∘ (chartAt (Model p k) a).symm
      α a z = pullOne (α b) f z) :
    ∀ (a : X) (z : Model p k), z ∈ (chartAt (Model p k) a).target →
      ∀ u v : Model p k, fderiv ℂ (α a) z u v = fderiv ℂ (α a) z v u := by
  intro a z hz u v
  funext i
  let P : Coordinates k →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let Q := ContinuousLinearMap.compL ℂ (Model p k) (Coordinates k) ℂ P
  let β : X → Model p k → Model p k →L[ℂ] ℂ := fun b => Q ∘ α b
  have hb (b : X) (w : Model p k) (hw : w ∈ (chartAt (Model p k) b).target) :
      AnalyticAt ℂ (β b) w := (Q.analyticAt (α b w)).comp (hα b w hw)
  have hg (a b : X) (w : Model p k) (hw : w ∈ (chartAt (Model p k) a).target)
      (hs : (chartAt (Model p k) a).symm w ∈ (chartAt (Model p k) b).source) :
      let f := chartAt (Model p k) b ∘ (chartAt (Model p k) a).symm
      β a w = (β b (f w)).comp (fderiv ℂ f w) := by
    dsimp [β, Q]
    rw [glue a b w hw hs]
    rfl
  have hD : fderiv ℂ (β a) z = Q.comp (fderiv ℂ (α a) z) :=
    (Q.hasFDerivAt.comp z (hα a z hz).differentiableAt.hasFDerivAt).fderiv
  have h := scalarClosed metric β hb hg a z hz u v
  rw [hD] at h
  exact h

private theorem conormalClosed [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (metric : HasKahlerMetric (Model p k) X)
    (hA : ∀ c, AnalyticOnNhd ℂ (A c) c.val.chart.target)
    (glue : ∀ (c d : F.charts) (x : X), x ∈ c.val.chart.source → x ∈ d.val.chart.source →
      ∀ v : Coordinates k, A c (c.val.chart x) v =
        A d (d.val.chart x) ((fderiv ℂ (d.val.chart ∘ c.val.chart.symm)
          (c.val.chart x) (0, v)).2)) :
    ∀ c z, z ∈ c.val.chart.target → ∀ u v : Model p k,
      fderiv ℂ (A c) z u v.2 = fderiv ℂ (A c) z v u.2 := by
  have hω := ambientClosed metric (ambientOne A) (ambientOneAnalytic hA glue) (ambientOneGlue glue)
  intro c z hz u v
  let e := c.val.chart
  let x := e.symm z
  let d := chartAt (Model p k) x
  let f : Model p k → Model p k := d ∘ e.symm
  have hx : x ∈ d.source := mem_chart_source (Model p k) x
  have hz' := d.map_source hx
  have hf := analyticChange c.val.holomorphic_inv
    (contMDiffOn_chart (I := 𝓘(ℂ, Model p k)) (n := ω) (x := x)) hz hx
  have he : foliationOne A c =ᶠ[𝓝 z] pullOne (ambientOne A x) f := by
    filter_upwards [e.open_target.mem_nhds hz,
      (e.symm.continuousAt hz).preimage_mem_nhds (d.open_source.mem_nhds hx)] with w hw hw'
    have hy : d.symm (d (e.symm w)) ∈ e.source := by
      rw [d.left_inv hw']
      exact e.map_target hw
    have ha₁ := analyticChange c.val.holomorphic_inv
      (contMDiffOn_chart (I := 𝓘(ℂ, Model p k)) (n := ω) (x := x)) hw hw'
    have ha₂ := analyticChange (contMDiffOn_chart_symm (I := 𝓘(ℂ, Model p k)) (n := ω) (x := x))
      c.val.holomorphic (d.map_source hw') hy
    have hD := fderivChartComp e d e hw hw' ha₁.differentiableAt ha₂.differentiableAt
    have hD' : fderiv ℂ (e ∘ e.symm) w = ContinuousLinearMap.id ℂ (Model p k) := by
      have hEq : (e ∘ e.symm) =ᶠ[𝓝 w] id := by
        filter_upwards [e.open_target.mem_nhds hw] with q hq using e.right_inv hq
      rw [hEq.fderiv_eq, fderiv_id]
    change foliationOne A c w = pullOne (ambientOne A x) (d ∘ e.symm) w
    simp only [pullOne, Function.comp_apply]
    rw [ambientOneEq glue x c (d.map_source hw') hy]
    apply ContinuousLinearMap.ext
    intro v
    have hbase : (chartAt (Model p k) x).symm (d (e.symm w)) = e.symm w := d.left_inv hw'
    have hbase' : c.val.chart (e.symm w) = w := e.right_inv hw
    simp only [pullOne, ContinuousLinearMap.comp_apply, Function.comp_apply, hbase, hbase']
    have hDv := congrArg (fun L : Model p k →L[ℂ] Model p k => L v) (hD.symm.trans hD')
    exact (congrArg (foliationOne A c w) hDv).symm
  rw [← fderivFoliationOne c (hA c z hz), ← fderivFoliationOne c (hA c z hz), he.fderiv_eq]
  exact closedPullOne (ambientOneAnalytic hA glue x _ hz') hf (hω x _ hz') u v

private theorem horizontalConst (c : F.charts)
    (hA : AnalyticOnNhd ℂ (A c) c.val.chart.target)
    (closed : ∀ z, z ∈ c.val.chart.target → ∀ u v : Model p k,
      fderiv ℂ (A c) z u v.2 = fderiv ℂ (A c) z v u.2)
    {s s' : Coordinates p} {t : Coordinates k}
    (hs : (s,t) ∈ c.val.chart.target) (hs' : (s',t) ∈ c.val.chart.target) :
    A c (s,t) = A c (s',t) := by
  have ht : t ∈ c.val.transverse := by
    rw [c.val.target_eq] at hs
    exact hs.2
  let φ : Coordinates p → Model p k := fun r => (r,t)
  have hpre : φ ⁻¹' c.val.chart.target = c.val.horizontal := by
    ext r
    simp [φ, c.val.target_eq, ht]
  have hop : IsOpen c.val.horizontal := hpre ▸
    c.val.chart.open_target.preimage (continuous_id.prodMk continuous_const)
  have hd (r) (hr : r ∈ c.val.horizontal) :
      HasFDerivAt (A c ∘ φ)
        ((fderiv ℂ (A c) (r,t)).comp (ContinuousLinearMap.inl ℂ (Coordinates p) (Coordinates k))) r := by
    have hrt : (r,t) ∈ c.val.chart.target := by rw [c.val.target_eq]; exact ⟨hr, ht⟩
    exact (hA _ hrt).differentiableAt.hasFDerivAt.comp r (hasFDerivAt_prodMk_left r t)
  have hzero : c.val.horizontal.EqOn (fderiv ℂ (A c ∘ φ)) 0 := by
    intro r hr
    rw [(hd r hr).fderiv]
    ext u v i
    have hrt : (r,t) ∈ c.val.chart.target := by rw [c.val.target_eq]; exact ⟨hr, ht⟩
    simpa using congrFun (closed (r,t) hrt (u,0) (0,v)) i
  exact hop.is_const_of_fderiv_eq_zero c.val.horizontal_convex.isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) hzero
    (by rwa [← hpre]) (by rwa [← hpre])

private theorem transportInvariant
    (hA : ∀ c, AnalyticOnNhd ℂ (A c) c.val.chart.target)
    (closed : ∀ c z, z ∈ c.val.chart.target → ∀ u v : Model p k,
      fderiv ℂ (A c) z u v.2 = fderiv ℂ (A c) z v u.2)
    (glue : ∀ (c d : F.charts) (x : X), x ∈ c.val.chart.source → x ∈ d.val.chart.source →
      ∀ v : Coordinates k, A c (c.val.chart x) v =
        A d (d.val.chart x) ((fderiv ℂ (d.val.chart ∘ c.val.chart.symm)
          (c.val.chart x) (0, v)).2))
    {c d : F.charts} {x y : X} {h : Coordinates k → Coordinates k}
    (transport : HolonomyTransport F c x d y h) :
    x ∈ c.val.chart.source ∧ y ∈ d.val.chart.source ∧
    AnalyticAt ℂ h (c.val.chart x).2 ∧ h (c.val.chart x).2 = (d.val.chart y).2 ∧
    ∀ᶠ t in 𝓝 (c.val.chart x).2,
      A c ((c.val.chart x).1,t) =
        (A d ((d.val.chart y).1,h t)).comp (fderiv ℂ h t) := by
  induction transport with
  | alongPlaque c t x y hx hy =>
    rcases hx with ⟨hx, hxt⟩
    rcases hy with ⟨hy, hyt⟩
    refine ⟨hx, hy, analyticAt_id, hxt.trans hyt.symm, ?_⟩
    have hm (q : X) (hq : q ∈ c.val.chart.source) (hq' : (c.val.chart q).2 = t) :
        ∀ᶠ r in 𝓝 t, ((c.val.chart q).1,r) ∈ c.val.chart.target := by
      have hc : Continuous (fun r : Coordinates k => ((c.val.chart q).1,r)) :=
        continuous_const.prodMk continuous_id
      apply hc.continuousAt.preimage_mem_nhds
      apply c.val.chart.open_target.mem_nhds
      rw [← hq']
      exact c.val.chart.map_source hq
    rw [hxt]
    filter_upwards [hm x hx hxt, hm y hy hyt] with r hxr hyr
    simpa using horizontalConst c (hA c) (closed c) hxr hyr
  | changeChart c d x h hh =>
    rcases hh with ⟨hc, hd, ha, he⟩
    have hv := he.eq_of_nhds
    refine ⟨hc, hd, ha, hv.symm, ?_⟩
    let z := c.val.chart x
    let φ : Coordinates k → Model p k := fun r => (z.1,r)
    have hφ : Continuous φ := continuous_const.prodMk continuous_id
    have hφz : φ z.2 = z := rfl
    have hz := c.val.chart.map_source hc
    have htarg : ∀ᶠ t in 𝓝 z.2, φ t ∈ c.val.chart.target :=
      hφ.continuousAt.preimage_mem_nhds (hφz ▸ c.val.chart.open_target.mem_nhds hz)
    let ψ := c.val.chart.symm ∘ φ
    have hψx : ψ z.2 = x := c.val.chart.left_inv hc
    have hψ : Tendsto ψ (𝓝 z.2) (𝓝 x) := by
      have ht' : φ z.2 ∈ c.val.chart.target := by rwa [hφz]
      have hsym : ContinuousAt c.val.chart.symm (φ z.2) := c.val.chart.symm.continuousAt ht'
      have hcont : Tendsto ψ (𝓝 z.2) (𝓝 (ψ z.2)) :=
        hsym.comp (show ContinuousAt φ z.2 from hφ.continuousAt)
      rwa [hψx] at hcont
    have hdr : ∀ᶠ t in 𝓝 z.2, ψ t ∈ d.val.chart.source :=
      hψ.eventually (d.val.chart.open_source.mem_nhds hd)
    have hb : ∀ᶠ t in 𝓝 z.2, ((d.val.chart x).1, h t) ∈ d.val.chart.target := by
      have hcont : ContinuousAt (fun r => ((d.val.chart x).1, h r)) z.2 :=
        continuousAt_const.prodMk ha.continuousAt
      apply hcont.preimage_mem_nhds
      apply d.val.chart.open_target.mem_nhds
      rw [← hv]
      exact d.val.chart.map_source hd
    filter_upwards [htarg, hdr, hψ.eventually he.eventually_nhds,
      ha.eventually_analyticAt, hb] with r hr hrd her har hbr
    have hrc : ψ r ∈ c.val.chart.source := c.val.chart.map_target hr
    have hright : c.val.chart (ψ r) = φ r := c.val.chart.right_inv hr
    have htrans : c.val.IsTransverseChange d.val (ψ r) h := by
      refine ⟨hrc, hrd, ?_, her⟩
      simpa [hright, φ] using har
    have hu := (show (fun y => (d.val.chart y).2) =ᶠ[𝓝 (ψ r)]
      (fun y => h (c.val.chart y).2) from her).eq_of_nhds
    have hdest : d.val.chart (ψ r) = ((d.val.chart (ψ r)).1, h r) := by
      have hu' : (d.val.chart (ψ r)).2 = h r := by simpa [hright, φ] using hu
      exact Prod.ext (by rfl) hu'
    have hconst := horizontalConst d (hA d) (closed d)
      (s := (d.val.chart (ψ r)).1) (t := h r)
      (hdest ▸ d.val.chart.map_source hrd) hbr
    apply ContinuousLinearMap.ext
    intro v
    have hgl := glue c d (ψ r) hrc hrd v
    rw [transitionDerivative htrans] at hgl
    rw [hright, hdest, hconst] at hgl
    simpa [φ] using hgl
  | @comp c d e x y z h₁ h₂ first second ih₁ ih₂ =>
    rcases ih₁ with ⟨hx, hy, ha₁, hv₁, he₁⟩
    rcases ih₂ with ⟨_, hz, ha₂, hv₂, he₂⟩
    have ht : Tendsto h₁ (𝓝 (c.val.chart x).2) (𝓝 (d.val.chart y).2) :=
      hv₁ ▸ ha₁.continuousAt
    refine ⟨hx, hz, ha₂.comp_of_eq ha₁ hv₁, by exact (congrArg h₂ hv₁).trans hv₂, ?_⟩
    filter_upwards [he₁, ht.eventually he₂, ha₁.eventually_analyticAt,
      ht.eventually ha₂.eventually_analyticAt] with r hr₁ hr₂ h₁r h₂r
    rw [hr₁, hr₂, fderiv_comp r h₂r.differentiableAt h₁r.differentiableAt,
      ContinuousLinearMap.comp_assoc]
    rfl

private theorem germIdentity {t₀ : Coordinates k}
    {B : Coordinates k → (Coordinates k →L[ℂ] Coordinates k)}
    {h : Coordinates k → Coordinates k}
    (hB : AnalyticAt ℂ B t₀) (bij : Function.Bijective (B t₀))
    (closed : ∀ᶠ t in 𝓝 t₀, ∀ u v, fderiv ℂ B t u v = fderiv ℂ B t v u)
    (ha : AnalyticAt ℂ h t₀) (hv : h t₀ = t₀)
    (he : ∀ᶠ t in 𝓝 t₀, B t = (B (h t)).comp (fderiv ℂ h t)) :
    h =ᶠ[𝓝 t₀] id := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp (hB.eventually_analyticAt.and closed)
  let U := Metric.ball t₀ r
  have hU : U ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hr
  have hBU : ∀ t ∈ U, AnalyticAt ℂ B t := fun t ht => (hr' ht).1
  obtain ⟨P, hP⟩ := (convex_ball t₀ r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball
    (fun t ht => ((hBU t ht).differentiableAt.restrictScalars ℝ).differentiableWithinAt)
    (fun t ht u v => by
      rw [((hBU t ht).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
      exact (hr' ht).2 u v)
  have hcont : ContDiffAt ℂ 1 P t₀ := contDiffAt_one_iff.mpr
    ⟨B, U, hU, fun t ht => (hBU t ht).continuousAt.continuousWithinAt, hP⟩
  let L : Coordinates k ≃L[ℂ] Coordinates k := ContinuousLinearEquiv.ofBijective (B t₀)
    (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2)
  have hstrict : HasStrictFDerivAt P (L : Coordinates k →L[ℂ] Coordinates k) t₀ :=
    hcont.hasStrictFDerivAt' (hP t₀ (Metric.mem_ball_self hr)) (by norm_num)
  have ht : Tendsto h (𝓝 t₀) (𝓝 t₀) := by
    have hc : Tendsto h (𝓝 t₀) (𝓝 (h t₀)) := ha.continuousAt
    rwa [hv] at hc
  have ht' : ∀ᶠ t in 𝓝 t₀, h t ∈ U := ht.eventually hU
  have hboth : ∀ᶠ t in 𝓝 t₀, t ∈ U ∧ h t ∈ U ∧ AnalyticAt ℂ h t ∧
      B t = (B (h t)).comp (fderiv ℂ h t) :=
    (show ∀ᶠ t in 𝓝 t₀, t ∈ U from hU).and (ht'.and (ha.eventually_analyticAt.and he))
  obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff.mp hboth
  have hdiff (t) (ht' : t ∈ Metric.ball t₀ s) :
      HasFDerivAt P (B t) t ∧ HasFDerivAt (P ∘ h) (B t) t := by
    rcases hs' ht' with ⟨ht₁, ht₂, ht₃, ht₄⟩
    exact ⟨hP t ht₁, ht₄ ▸ (hP (h t) ht₂).comp t ht₃.differentiableAt.hasFDerivAt⟩
  have heq : Set.EqOn (P ∘ h) P (Metric.ball t₀ s) :=
    Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball t₀ s).isPreconnected
      (fun t ht' => (hdiff t ht').2.differentiableAt.differentiableWithinAt)
      (fun t ht' => (hdiff t ht').1.differentiableAt.differentiableWithinAt)
      (fun t ht' => (hdiff t ht').2.fderiv.trans (hdiff t ht').1.fderiv.symm)
      (Metric.mem_ball_self hs) (congrArg P hv)
  filter_upwards [Metric.ball_mem_nhds t₀ hs, hstrict.eventually_left_inverse,
    ht.eventually hstrict.eventually_left_inverse] with t hts h₁ h₂
  calc
    h t = hstrict.localInverse P L t₀ (P (h t)) := h₂.symm
    _ = hstrict.localInverse P L t₀ (P t) := congrArg _ (heq hts)
    _ = id t := h₁

private theorem holonomyOfClosed
    (hA : ∀ c, AnalyticOnNhd ℂ (A c) c.val.chart.target)
    (bij : ∀ c z, z ∈ c.val.chart.target → Function.Bijective (A c z))
    (closed : ∀ c z, z ∈ c.val.chart.target → ∀ u v : Model p k,
      fderiv ℂ (A c) z u v.2 = fderiv ℂ (A c) z v u.2)
    (glue : ∀ (c d : F.charts) (x : X), x ∈ c.val.chart.source → x ∈ d.val.chart.source →
      ∀ v : Coordinates k, A c (c.val.chart x) v =
        A d (d.val.chart x) ((fderiv ℂ (d.val.chart ∘ c.val.chart.symm)
          (c.val.chart x) (0, v)).2))
    (x : X) : F.HasTrivialHolonomyAt x := by
  intro c h hh
  obtain ⟨hx, _, ha, hv, he⟩ := transportInvariant hA closed glue hh
  let z := c.val.chart x
  let φ : Coordinates k → Model p k := fun t => (z.1,t)
  have hφ : Continuous φ := continuous_const.prodMk continuous_id
  have hφan : AnalyticAt ℂ φ z.2 := analyticAt_const.prod analyticAt_id
  have hz : z ∈ c.val.chart.target := c.val.chart.map_source hx
  have hB : AnalyticAt ℂ (A c ∘ φ) z.2 := (hA c z hz).comp_of_eq hφan rfl
  refine germIdentity hB (bij c z hz) ?_ ha hv he
  have ht : ∀ᶠ t in 𝓝 z.2, φ t ∈ c.val.chart.target :=
    hφ.continuousAt.preimage_mem_nhds (c.val.chart.open_target.mem_nhds hz)
  filter_upwards [ht] with t ht
  have hd := (hA c _ ht).differentiableAt.hasFDerivAt.comp t (hasFDerivAt_prodMk_right z.1 t)
  intro u v
  change fderiv ℂ (A c ∘ φ) t u v = fderiv ℂ (A c ∘ φ) t v u
  rw [hd.fderiv]
  exact closed c (φ t) ht (0,u) (0,v)

end

theorem OMA.solution : type_of% @OMA.S_mo_440761.main := by
  intro p k X _ _ _ _ _ _ metric F hF x _
  obtain ⟨A, hA, bij, glue⟩ := hF
  exact holonomyOfClosed hA bij (conormalClosed metric hA glue) glue x
