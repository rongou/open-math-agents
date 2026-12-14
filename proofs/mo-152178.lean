import OMAStatements.S_mo_152178

-- Crux: For every f : TotalCoordinates 1 ≃ TotalCoordinates 1 with
-- ContDiff ℝ ⊤ f and ContDiff ℝ ⊤ f.symm, if for all p u v : TotalCoordinates 1,
-- productMetric (f p) (fderiv ℝ f p u) (fderiv ℝ f p v) = sasakiMetric p u v,
-- then for every u : TotalCoordinates 1, (fderiv ℝ f 0 u).2.1 = 0.

open scoped BigOperators
open OMA.S_mo_152178

namespace OMA
namespace HyperbolicSasaki

noncomputable section

private abbrev X := Coordinates 1
private abbrev T := TotalCoordinates 1

private def q0 : T →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.fst ℝ X X)

private def q1 : T →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ ℝ _)).comp (ContinuousLinearMap.fst ℝ X X)

private def q2 : T →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ X X)

private def q3 : T →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ ℝ _)).comp (ContinuousLinearMap.snd ℝ X X)

@[simp] private lemma q0_apply (p : T) : q0 p = p.1.1 := rfl
@[simp] private lemma q1_apply (p : T) : q1 p = p.1.2 0 := rfl
@[simp] private lemma q2_apply (p : T) : q2 p = p.2.1 := rfl
@[simp] private lemma q3_apply (p : T) : q3 p = p.2.2 0 := rfl

private def vec (a b c d : ℝ) : T := ((a, fun _ => b), (c, fun _ => d))

private lemma ext_coord {u v : T}
    (h0 : q0 u = q0 v) (h1 : q1 u = q1 v) (h2 : q2 u = q2 v) (h3 : q3 u = q3 v) :
    u = v := by
  apply Prod.ext
  · exact Prod.ext h0 (funext fun i => by fin_cases i; exact h1)
  · exact Prod.ext h2 (funext fun i => by fin_cases i; exact h3)

private abbrev D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : T → E) (p u : T) : E := fderiv ℝ f p u

private lemma d_coord (q : T →L[ℝ] ℝ) {g : T → T} {p u : T}
    (hg : DifferentiableAt ℝ g p) :
    D (fun x => q (g x)) p u = q (D g p u) := by
  change fderiv ℝ (q ∘ g) p u = _
  rw [(q.hasFDerivAt.comp p hg.hasFDerivAt).fderiv]
  rfl

private lemma d_mul {g h : T → ℝ} {p u : T}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    D (fun x => g x * h x) p u = D g p u * h p + g p * D h p u := by
  change fderiv ℝ (g * h) p u = _
  rw [(hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

private lemma d_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : T → E} {p u : T} (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    D (fun x => g x + h x) p u = D g p u + D h p u := by
  change fderiv ℝ (g + h) p u = _
  rw [(hg.hasFDerivAt.add hh.hasFDerivAt).fderiv]
  rfl

private lemma d_neg {g : T → ℝ} {p u : T} (hg : DifferentiableAt ℝ g p) :
    D (fun x => -g x) p u = -D g p u := by
  change fderiv ℝ (-g) p u = _
  rw [hg.hasFDerivAt.neg.fderiv]
  rfl

private lemma d_const (c : ℝ) (p u : T) : D (fun _ => c) p u = 0 := by
  unfold D
  rw [(hasFDerivAt_const (𝕜 := ℝ) c p).fderiv]
  rfl

private lemma d_clm (q : T →L[ℝ] ℝ) (p u : T) : D q p u = q u :=
  congrArg (fun L : T →L[ℝ] ℝ => L u) q.hasFDerivAt.fderiv

private lemma four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

private def s (p : T) := Real.exp (q0 p)
private def r (p : T) := Real.exp (-q0 p)
private def A (p : T) := q2 p
private def B (p : T) := s p * q3 p

private lemma r_inv (p : T) : r p = (s p)⁻¹ := Real.exp_neg _

private lemma s_ne (p : T) : s p ≠ 0 := Real.exp_ne_zero _

private lemma smooth_s : ContDiff ℝ ⊤ s := q0.contDiff.exp
private lemma smooth_r : ContDiff ℝ ⊤ r := q0.contDiff.neg.exp
private lemma smooth_A : ContDiff ℝ ⊤ A := q2.contDiff
private lemma smooth_B : ContDiff ℝ ⊤ B := smooth_s.mul q3.contDiff

private lemma ds (p u : T) : D s p u = s p * q0 u := by
  unfold D
  rw [show fderiv ℝ s p = s p • q0 from q0.hasFDerivAt.exp.fderiv]
  rfl

private lemma dr (p u : T) : D r p u = -(r p * q0 u) := by
  unfold D
  rw [show fderiv ℝ r p = r p • -q0 from q0.hasFDerivAt.neg.exp.fderiv]
  simp [mul_neg]

private lemma dA (p u : T) : D A p u = q2 u := by
  unfold D
  rw [show fderiv ℝ A p = q2 from q2.hasFDerivAt.fderiv]

private lemma dB (p u : T) : D B p u = s p * q0 u * q3 p + s p * q3 u := by
  unfold B
  rw [d_mul ((smooth_s.differentiable (by simp)) p) (q3.differentiableAt), ds,
    d_clm]

private lemma smooth_vec {a b c d : T → ℝ}
    (ha : ContDiff ℝ ⊤ a) (hb : ContDiff ℝ ⊤ b) (hc : ContDiff ℝ ⊤ c)
    (hd : ContDiff ℝ ⊤ d) : ContDiff ℝ ⊤ (fun p => vec (a p) (b p) (c p) (d p)) := by
  exact (ha.prodMk (contDiff_pi.mpr fun _ => hb)).prodMk
    (hc.prodMk (contDiff_pi.mpr fun _ => hd))

-- The first two frame vectors are horizontal lifts. The last two are vertical.
private def frame (p : T) : Fin 4 → T :=
  ![vec 1 0 0 (-q3 p), vec 0 (r p) (B p) (-r p * A p),
    vec 0 0 1 0, vec 0 0 0 (r p)]

private lemma smooth_frame (i : Fin 4) : ContDiff ℝ ⊤ (fun p => frame p i) := by
  rcases four_cases i with rfl | rfl | rfl | rfl
  · exact smooth_vec contDiff_const contDiff_const contDiff_const q3.contDiff.neg
  · exact smooth_vec contDiff_const smooth_r smooth_B (smooth_r.neg.mul smooth_A)
  · exact smooth_vec contDiff_const contDiff_const contDiff_const contDiff_const
  · exact smooth_vec contDiff_const contDiff_const contDiff_const smooth_r

private lemma d_frame (i : Fin 4) (p u : T) :
    D (fun x => frame x i) p u =
      ![vec 0 0 0 (-q3 u),
        vec 0 (-(r p * q0 u)) (s p * q0 u * q3 p + s p * q3 u)
          (r p * q0 u * A p - r p * q2 u),
        vec 0 0 0 0, vec 0 0 0 (-(r p * q0 u))] i := by
  have hd := (smooth_frame i).differentiable (by simp) p
  apply ext_coord <;> rw [← d_coord _ hd] <;>
    rcases four_cases i with rfl | rfl | rfl | rfl <;>
    simp [frame, vec, d_const] <;>
    first
    | exact dr p u
    | exact dB p u
    | change D (fun x => -q3 x) p u = _
      rw [d_neg q3.differentiableAt, d_clm]
      rfl
    | change D (fun x => -(r x * A x)) p u = _
      have hr := smooth_r.differentiable (by simp) p
      rw [d_neg (g := fun x => r x * A x) (hr.mul (smooth_A.differentiable (by simp) p)),
        d_mul hr (smooth_A.differentiable (by simp) p), dr, dA]
      simp only [q0_apply, q2_apply]
      ring

private def bracket (p : T) (i j : Fin 4) : T :=
  D (fun x => frame x j) p (frame p i) - D (fun x => frame x i) p (frame p j)

private def structureConstants (a b : ℝ) (i j : Fin 4) : Fin 4 → ℝ :=
  ![![![0,0,0,0], ![0,-1,b,-a], ![0,0,0,0], ![0,0,0,0]],
    ![![0,1,-b,a], ![0,0,0,0], ![0,0,0,1], ![0,0,-1,0]],
    ![![0,0,0,0], ![0,0,0,-1], ![0,0,0,0], ![0,0,0,0]],
    ![![0,0,0,0], ![0,0,1,0], ![0,0,0,0], ![0,0,0,0]]] i j

private lemma bracket_eq (p : T) (i j : Fin 4) :
    bracket p i j = ∑ k, structureConstants (A p) (B p) i j k • frame p k := by
  rw [bracket, d_frame, d_frame, Fin.sum_univ_four]
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    rcases four_cases j with rfl | rfl | rfl | rfl <;>
    apply ext_coord <;>
    simp [frame, structureConstants, vec, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, A, B] <;>
    try ring <;> rw [r_inv] <;> field_simp [s_ne] <;> try simp <;> ring

private lemma sasaki_frame (p : T) (i j : Fin 4) :
    sasakiMetric p (frame p i) (frame p j) = if i = j then 1 else 0 := by
  have h : Real.exp (2 * p.1.1) = s p ^ 2 := by
    rw [s, two_mul, Real.exp_add, pow_two, q0_apply]
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    rcases four_cases j with rfl | rfl | rfl | rfl <;>
    simp [sasakiMetric, hyperbolicMetric, connectionComponent, christoffel,
      horizontalDot, Fin.sum_univ_one, frame, vec, A, B, h, r_inv, s_ne] <;>
    field_simp [s_ne] <;> simp [s_ne] <;> ring

private def productPairing (p v : T) : T →L[ℝ] ℝ :=
  q0 v • q0 + (s p * s p * q1 v) • q1 + q2 v • q2 + q3 v • q3

private abbrev g (p u v : T) : ℝ := productPairing p v u

private lemma g_formula (p u v : T) :
    g p u v = q0 u * q0 v + s p * s p * q1 u * q1 v + q2 u * q2 v + q3 u * q3 v := by
  simp [g, productPairing]
  ring

private lemma g_symm (p u v : T) : g p u v = g p v u := by
  simp only [g_formula]
  ring

private lemma product_eq_g (p u v : T) : productMetric p u v = g p u v := by
  rw [g_formula]
  simp [productMetric, hyperbolicMetric, horizontalDot, Fin.sum_univ_one, s,
    two_mul, Real.exp_add]
  ring

private def productChristoffel (p u v : T) : T :=
  vec (-s p * s p * q1 u * q1 v) (q0 u * q1 v + q0 v * q1 u) 0 0

private lemma productChristoffel_symm (p u v : T) :
    productChristoffel p u v = productChristoffel p v u := by
  unfold productChristoffel
  congr 1 <;> ring

private lemma d_productMetric {f U V : T → T} {p z : T}
    (hf : DifferentiableAt ℝ f p) (hU : DifferentiableAt ℝ U p)
    (hV : DifferentiableAt ℝ V p) :
    D (fun x => g (f x) (U x) (V x)) p z =
      g (f p) (D U p z + productChristoffel (f p) (D f p z) (U p)) (V p) +
      g (f p) (U p) (D V p z + productChristoffel (f p) (D f p z) (V p)) := by
  have hs := (smooth_s.differentiable (by simp)) (f p)
  have hS : DifferentiableAt ℝ (fun x => s (f x)) p := hs.comp p hf
  have dS : D (fun x => s (f x)) p z = s (f p) * q0 (D f p z) := by
    change D (s ∘ f) p z = _
    exact (congrArg (fun L : T →L[ℝ] ℝ => L z)
      (hs.hasFDerivAt.comp p hf.hasFDerivAt).fderiv).trans (ds _ _)
  simp only [g_formula]
  simp (disch := fun_prop) only [d_add, d_mul, d_coord, dS]
  simp [productChristoffel, vec]
  ring

private lemma frame_spans (p u : T) :
    ∃ c : Fin 4 → ℝ, u = ∑ k, c k • frame p k := by
  refine ⟨![q0 u, s p * q1 u, q2 u - s p * q1 u * B p,
    s p * q3 u + B p * q0 u + s p * q1 u * A p], ?_⟩
  rw [Fin.sum_univ_four]
  apply ext_coord <;>
    simp [vec, frame, A, B, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;>
    try ring <;> rw [r_inv] <;> field_simp [s_ne] <;> try simp <;> ring

private lemma derivative_inverse (f : T ≃ T) (hf : ContDiff ℝ ⊤ f)
    (hi : ContDiff ℝ ⊤ f.symm) (p v : T) :
    D f p (D f.symm (f p) v) = v := by
  have h1 := hf.differentiable (by simp) p
  have h2 := hi.differentiable (by simp) (f p)
  have h1' : HasFDerivAt f (fderiv ℝ f p) (f.symm (f p)) := by
    simpa only [f.symm_apply_apply] using h1.hasFDerivAt
  have h := h1'.comp (f p) h2.hasFDerivAt
  have e : (f : T → T) ∘ f.symm = id := funext fun x => f.apply_symm_apply x
  rw [e] at h
  exact congrArg (fun L : T →L[ℝ] T => L v) (h.unique (hasFDerivAt_id (f p)))

private def pushed (f : T → T) (i : Fin 4) (p : T) : T :=
  D f p (frame p i)

private lemma smooth_pushed {f : T → T} (hf : ContDiff ℝ ⊤ f) (i : Fin 4) :
    ContDiff ℝ ⊤ (pushed f i) :=
  (hf.fderiv_right (by simp)).clm_apply (smooth_frame i)

private lemma d_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : T → E} (hf : ContDiff ℝ ⊤ f) (p u : T) (j : Fin 4) :
    D (fun x => D f x (frame x j)) p u =
      D (fderiv ℝ f) p u (frame p j) + D f p (D (fun x => frame x j) p u) := by
  have hd := (hf.fderiv_right (m := ⊤) (by simp)).differentiable (by simp) p
  have hj := (smooth_frame j).differentiable (by simp) p
  change fderiv ℝ (fun x => fderiv ℝ f x (frame x j)) p u = _
  rw [fderiv_clm_apply hd hj]
  exact add_comm _ _

private lemma d_pushed {f : T → T} (hf : ContDiff ℝ ⊤ f) (p u : T) (j : Fin 4) :
    D (pushed f j) p u =
      D (fderiv ℝ f) p u (frame p j) + D f p (D (fun x => frame x j) p u) :=
  d_along hf p u j

private def covariant (f : T → T) (p : T) (i j : Fin 4) : T :=
  D (pushed f j) p (frame p i) +
    productChristoffel (f p) (pushed f i p) (pushed f j p)

private lemma torsion {f : T → T} (hf : ContDiff ℝ ⊤ f) (p : T) (i j : Fin 4) :
    covariant f p i j - covariant f p j i = D f p (bracket p i j) := by
  have h := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
    (frame p i) (frame p j)
  simp only [covariant, d_pushed hf, h, productChristoffel_symm _ (pushed f i p),
    bracket, map_sub]
  abel

private def gammaProfile (x : ℝ × ℝ) (i j k : Fin 4) : ℝ :=
  (structureConstants x.1 x.2 i j k - structureConstants x.1 x.2 j k i +
    structureConstants x.1 x.2 k i j) / 2

private def gamma (p : T) (i j k : Fin 4) : ℝ := gammaProfile (A p, B p) i j k

private lemma smooth_gammaProfile (i j k : Fin 4) :
    ContDiff ℝ ⊤ (fun x => gammaProfile x i j k) := by
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    rcases four_cases j with rfl | rfl | rfl | rfl <;>
    rcases four_cases k with rfl | rfl | rfl | rfl <;>
    simp only [gammaProfile, structureConstants, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
    fun_prop

private lemma smooth_gamma (i j k : Fin 4) : ContDiff ℝ ⊤ (fun p => gamma p i j k) :=
  (smooth_gammaProfile i j k).comp (smooth_A.prodMk smooth_B)

private lemma pushed_spans (f : T ≃ T) (hf : ContDiff ℝ ⊤ f)
    (hi : ContDiff ℝ ⊤ f.symm) (p v : T) :
    ∃ c : Fin 4 → ℝ, v = ∑ k, c k • pushed f k p := by
  obtain ⟨c, hc⟩ := frame_spans p (D f.symm (f p) v)
  refine ⟨c, ?_⟩
  calc
    v = D f p (D f.symm (f p) v) := (derivative_inverse f hf hi p v).symm
    _ = ∑ k, c k • pushed f k p := by
      rw [hc]
      change fderiv ℝ f p (∑ k, c k • frame p k) = _
      simp only [map_sum, map_smul, pushed]

private lemma orthogonal_component (v : T) (Y : Fin 4 → T) (p : T)
    (hY : ∀ j k, g p (Y j) (Y k) = if j = k then 1 else 0)
    (c : Fin 4 → ℝ) (hc : v = ∑ j, c j • Y j) (k : Fin 4) :
    g p v (Y k) = c k := by
  rw [hc]
  change productPairing p (Y k) (∑ j, c j • Y j) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ j, c j * g p (Y j) (Y k)) = _
  simp [hY, mul_ite, Finset.sum_ite_eq']

-- Metric compatibility and the bracket determine the orthonormal frame coefficients.
private lemma frame_connection {f : T → T} (hf : ContDiff ℝ ⊤ f)
    (ho : ∀ p j k, g (f p) (pushed f j p) (pushed f k p) = if j = k then 1 else 0)
    (p : T) (i j k : Fin 4) :
    g (f p) (covariant f p i j) (pushed f k p) = gamma p i j k := by
  let coeff (i j k : Fin 4) := g (f p) (covariant f p i j) (pushed f k p)
  have hskew (i j k : Fin 4) : coeff i j k + coeff i k j = 0 := by
    have h := d_productMetric (z := frame p i) (hf.differentiable (by simp) p)
      ((smooth_pushed hf j).differentiable (by simp) p)
      ((smooth_pushed hf k).differentiable (by simp) p)
    change D (fun x => g (f x) (pushed f j x) (pushed f k x)) p (frame p i) =
      coeff i j k + g (f p) (pushed f j p) (covariant f p i k) at h
    have he : (fun x => g (f x) (pushed f j x) (pushed f k x)) =
        fun _ => if j = k then 1 else 0 := funext fun x => ho x j k
    rw [he, d_const, g_symm (f p) (pushed f j p) (covariant f p i k)] at h
    exact h.symm
  have htors (i j k : Fin 4) :
      coeff i j k - coeff j i k = structureConstants (A p) (B p) i j k := by
    calc
      _ = g (f p) (covariant f p i j - covariant f p j i) (pushed f k p) :=
        (map_sub (productPairing (f p) (pushed f k p)) _ _).symm
      _ = g (f p) (D f p (bracket p i j)) (pushed f k p) := by rw [torsion hf]
      _ = _ := by
        unfold D
        rw [bracket_eq, map_sum]
        simp only [map_smul]
        exact orthogonal_component _ (fun j => pushed f j p) _ (ho p) _ rfl k
  change coeff i j k = _
  unfold gamma gammaProfile
  linarith [hskew i j k, hskew j i k, hskew k i j,
    htors i j k, htors j k i, htors k i j]

private lemma fiber_equations (f : T ≃ T) (hf : ContDiff ℝ ⊤ f)
    (hi : ContDiff ℝ ⊤ f.symm)
    (h : ∀ p u v, productMetric (f p) (D f p u) (D f p v) = sasakiMetric p u v)
    (p : T) (i j : Fin 4) :
    D (fun x => q2 (pushed f j x)) p (frame p i) =
      ∑ k, gamma p i j k * q2 (pushed f k p) := by
  have ho (p : T) (j k : Fin 4) :
      g (f p) (pushed f j p) (pushed f k p) = if j = k then 1 else 0 := by
    rw [← product_eq_g]
    exact (h p (frame p j) (frame p k)).trans (sasaki_frame p j k)
  obtain ⟨c, hc⟩ := pushed_spans f hf hi p (covariant f p i j)
  have hg (k : Fin 4) : gamma p i j k = c k :=
    (frame_connection hf ho p i j k).symm.trans
      (orthogonal_component _ _ _ (ho p) c hc k)
  calc
    _ = q2 (covariant f p i j) := by
      rw [d_coord q2 ((smooth_pushed hf j).differentiable (by simp) p)]
      simp [covariant, productChristoffel, vec, Prod.fst_add, Prod.snd_add]
    _ = _ := by
      have hc' := congrArg (fun v : T => q2 v) hc
      rw [hc']
      simp only [map_sum, map_smul, smul_eq_mul, hg]

private lemma scalar_commutator {w : T → ℝ} (hw : ContDiff ℝ ⊤ w) (p : T)
    (i j : Fin 4) :
    D (fun x => D w x (frame x j)) p (frame p i) -
      D (fun x => D w x (frame x i)) p (frame p j) = D w p (bracket p i j) := by
  have hs := (hw.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
    (frame p i) (frame p j)
  simp only [d_along hw, hs, bracket, map_sub]
  ring

private lemma bracket_origin : bracket (0 : T) 0 1 = -frame 0 1 := by
  rw [bracket_eq, Fin.sum_univ_four]
  simp [structureConstants, A, B]

private lemma gamma_zero_t (j k : Fin 4) : gamma (0 : T) 0 j k = 0 := by
  rcases four_cases j with rfl | rfl | rfl | rfl <;>
    rcases four_cases k with rfl | rfl | rfl | rfl <;>
    simp [gamma, gammaProfile, structureConstants, A, B, s] <;> norm_num

private lemma d_gamma_zero (i j k l : Fin 4) (hl : l = 0 ∨ l = 1) :
    D (fun p => gamma p i j k) 0 (frame 0 l) = 0 := by
  have h1 := (smooth_A.differentiable (by simp) (0 : T)).hasFDerivAt
  have h2 := (smooth_B.differentiable (by simp) (0 : T)).hasFDerivAt
  have h3 := ((smooth_gammaProfile i j k).differentiable (by simp) (A 0, B 0)).hasFDerivAt
  change D ((fun x => gammaProfile x i j k) ∘ (fun p => (A p, B p))) 0 (frame 0 l) = _
  unfold D
  rw [(h3.comp 0 (h1.prodMk h2)).fderiv]
  change fderiv ℝ (fun x => gammaProfile x i j k) (A 0, B 0)
    (D A 0 (frame 0 l), D B 0 (frame 0 l)) = 0
  rw [dA, dB]
  rcases hl with rfl | rfl <;> simp [frame, vec, A, B, s, r] <;> exact map_zero _

private lemma d_weighted_zero (w : Fin 4 → T → ℝ)
    (hw : ∀ k, ContDiff ℝ ⊤ (w k)) (i j l : Fin 4) (hl : l = 0 ∨ l = 1) :
    D (fun p => ∑ k, gamma p i j k * w k p) 0 (frame 0 l) =
      ∑ k, gamma 0 i j k * D (w k) 0 (frame 0 l) := by
  have hg (k : Fin 4) : DifferentiableAt ℝ (fun p => gamma p i j k) 0 :=
    (smooth_gamma i j k).differentiable (by simp) 0
  have hW (k : Fin 4) : DifferentiableAt ℝ (w k) 0 := (hw k).differentiable (by simp) 0
  have hd (k : Fin 4) : DifferentiableAt ℝ (fun p => gamma p i j k * w k p) 0 :=
    (hg k).mul (hW k)
  unfold D
  rw [fderiv_fun_sum (fun k _ => hd k), ContinuousLinearMap.sum_apply]
  change (∑ k, D (fun p => gamma p i j k * w k p) 0 (frame 0 l)) = _
  simp only [d_mul (hg _) (hW _), d_gamma_zero i j _ l hl, zero_mul, zero_add]

private lemma fiber_derivative_zero (f : T ≃ T)
    (hf : ContDiff ℝ ⊤ f) (hi : ContDiff ℝ ⊤ f.symm)
    (hm : ∀ p u v, productMetric (f p) (D f p u) (D f p v) = sasakiMetric p u v)
    (u : T) : q2 (D f 0 u) = 0 := by
  let w (j : Fin 4) (p : T) := q2 (pushed f j p)
  have hw (j : Fin 4) : ContDiff ℝ ⊤ (w j) := q2.contDiff.comp (smooth_pushed hf j)
  have he (p : T) (i j : Fin 4) :
      D (w j) p (frame p i) = ∑ k, gamma p i j k * w k p :=
    fiber_equations f hf hi hm p i j
  have h0 (j : Fin 4) : D (w j) 0 (frame 0 0) = 0 := by
    simp [he, gamma_zero_t]
  have hdiff (i j l : Fin 4) (hl : l = 0 ∨ l = 1) :
      D (fun p => D (w j) p (frame p i)) 0 (frame 0 l) =
        ∑ k, gamma 0 i j k * D (w k) 0 (frame 0 l) := by
    rw [show (fun p => D (w j) p (frame p i)) = _ from funext fun p => he p i j]
    exact d_weighted_zero w hw i j l hl
  -- Both second derivatives vanish at zero. Their commutator is minus the
  -- derivative along the second horizontal frame vector.
  have h1 (j : Fin 4) : D (w j) 0 (frame 0 1) = 0 := by
    have hh := scalar_commutator (hw j) 0 0 1
    rw [hdiff 1 j 0 (Or.inl rfl), hdiff 0 j 1 (Or.inr rfl), bracket_origin,
      show D (w j) 0 (-frame 0 1) = -D (w j) 0 (frame 0 1) from map_neg _ _] at hh
    simpa [h0, gamma_zero_t, eq_comm] using hh
  have hz (j : Fin 4) : ∑ k, gamma 0 1 j k * w k 0 = 0 :=
    (he 0 1 j).symm.trans (h1 j)
  -- The remaining connection matrix acts by a quarter-turn in each plane.
  have hwzero (k : Fin 4) : w k 0 = 0 := by
    have hz0 := hz 0
    have hz1 := hz 1
    have hz2 := hz 2
    have hz3 := hz 3
    simp [Fin.sum_univ_four, gamma, gammaProfile, structureConstants, A, B, s]
      at hz0 hz1 hz2 hz3
    norm_num at hz0 hz1 hz2 hz3
    rcases four_cases k with rfl | rfl | rfl | rfl <;> linarith
  obtain ⟨c, hc⟩ := frame_spans 0 u
  rw [hc]
  change q2 (fderiv ℝ f 0 (∑ k, c k • frame 0 k)) = 0
  simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ k, c k * w k 0) = 0
  simp [hwzero]

end
end HyperbolicSasaki
end OMA

open OMA.HyperbolicSasaki

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152178.main) := by
  intro h
  obtain ⟨f, hf, hi, hm⟩ := h 1
  have hc := fiber_derivative_zero f hf hi hm (D f.symm (f 0) (vec 0 0 1 0))
  rw [derivative_inverse f hf hi] at hc
  norm_num [vec] at hc
