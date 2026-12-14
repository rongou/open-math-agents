import OMAStatements.S_mo_219179

/-
Crux (two-point uniqueness for linearized geodesic variations).
For every finite-dimensional real normed space E, Hausdorff smooth E-manifold M,
smooth globally symmetric metric g and symmetry multiplication s, and all smooth
geodesics c : ℝ → M for s, there is ε > 0 such that for every real d with
0 < d < ε and every two smooth variations a, b : ℝ × ℝ → M whose slices
a(r, ·) and b(r, ·) are geodesics for every real r and whose central slices
are both c, equality of their variational vectors at 0 and d implies equality
of their variational vectors at every real t.

The closed geodesic yields a finite-order transvection for each step 1 / m.
We average the variational field over a sufficiently small step. The average
is the variation of a family of point symmetries composed with a fixed
symmetry, and its difference from the original field comes from the averaging
construction itself.
-/

open scoped ContDiff Manifold Topology
open Bundle Set Filter Function

open OMA.S_mo_219179

namespace OMA
namespace SymmetricGeodesic

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

variable (E) in
private noncomputable abbrev vel (a : ℝ → M) : E :=
  mfderiv 𝓘(ℝ) (Model E) a 0 1

variable (E) in
private noncomputable abbrev D (f : M → M) (p : M) : E →L[ℝ] E :=
  mfderiv (Model E) (Model E) f p

private theorem D_comp {f h : M → M}
    (hf : ContMDiff (Model E) (Model E) ∞ f)
    (hh : ContMDiff (Model E) (Model E) ∞ h) (p : M) (v : E) :
    D E (f ∘ h) p v = D E f (h p) (D E h p v) :=
  mfderiv_comp_apply p ((hf (h p)).mdifferentiableAt (by simp))
    ((hh p).mdifferentiableAt (by simp)) v

private theorem smooth_slice {a : ℝ × ℝ → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model E) ∞ a) (t : ℝ) :
    ContMDiff 𝓘(ℝ) (Model E) ∞ (fun r : ℝ => a (r, t)) := by
  exact ha.comp (contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const))

private theorem vel_const (p : M) : vel E (fun _ : ℝ => p) = (0 : E) := by
  simp only [vel, mfderiv_const, ContinuousLinearMap.zero_apply] <;> rfl

private theorem vel_post {f : M → M} {a : ℝ → M}
    (hf : ContMDiff (Model E) (Model E) ∞ f)
    (ha : ContMDiff 𝓘(ℝ) (Model E) ∞ a) :
    vel E (fun r => f (a r)) = D E f (a 0) (vel E a) := by
  exact mfderiv_comp_apply (I := 𝓘(ℝ)) (I' := Model E) (I'' := Model E)
    0 ((hf (a 0)).mdifferentiableAt (by simp)) ((ha 0).mdifferentiableAt (by simp)) 1

private theorem vel_scale {a : ℝ → M}
    (ha : ContMDiff 𝓘(ℝ) (Model E) ∞ a) (k : ℝ) :
    vel E (fun r => a (k * r)) = k • (vel E a : E) := by
  let f : ℝ → ℝ := fun r => k * r
  have H : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) f 0 (k • ContinuousLinearMap.id ℝ ℝ) := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_smul k).hasMFDerivAt
  have h := (ha (f 0)).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ) (Model E) (a ∘ f) 0 1 = _
  rw [mfderiv_comp_apply 0 h H.mdifferentiableAt, H.mfderiv]
  change mfderiv 𝓘(ℝ) (Model E) a (k * 0) (k • (1 : ℝ)) = _
  rw [mul_zero]
  let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) (Model E) a 0
  change L (k • 1) = k • L 1
  exact map_smul L k 1

private theorem vel_binary {F : M × M → M} {a b : ℝ → M}
    (hF : ContMDiff ((Model E).prod (Model E)) (Model E) ∞ F)
    (ha : ContMDiff 𝓘(ℝ) (Model E) ∞ a)
    (hb : ContMDiff 𝓘(ℝ) (Model E) ∞ b) :
    vel E (fun r => F (a r, b r)) =
      D E (fun x => F (x, b 0)) (a 0) (vel E a) +
      D E (fun x => F (a 0, x)) (b 0) (vel E b) := by
  have ha' := (ha 0).mdifferentiableAt (by simp)
  have hb' := (hb 0).mdifferentiableAt (by simp)
  have h := (ha'.hasMFDerivAt).prodMk (hb'.hasMFDerivAt)
  change vel E (F ∘ fun r => (a r, b r)) = _
  have hF' := (hF (a 0, b 0)).mdifferentiableAt (by simp)
  rw [vel, mfderiv_comp_apply 0 hF' h.mdifferentiableAt, h.mfderiv]
  exact mfderiv_prod_eq_add_apply hF'

private theorem vel_family {F : ℝ × M → M} {a : ℝ → M}
    (hF : ContMDiff (𝓘(ℝ).prod (Model E)) (Model E) ∞ F)
    (ha : ContMDiff 𝓘(ℝ) (Model E) ∞ a)
    (h₀ : ∀ p, F (0, p) = p) :
    vel E (fun r => F (r, a r)) = vel E (fun r => F (r, a 0)) + (vel E a : E) := by
  have h := ((ha 0).mdifferentiableAt (by simp)).hasMFDerivAt
  have hpair := (hasMFDerivAt_id (I := 𝓘(ℝ)) (0 : ℝ)).prodMk h
  change mfderiv 𝓘(ℝ) (Model E) (F ∘ fun r => (id r, a r)) 0 1 = _
  have hF' := (hF (0, a 0)).mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply 0 hF' hpair.mdifferentiableAt, hpair.mfderiv]
  change mfderiv (𝓘(ℝ).prod (Model E)) (Model E) F (0, a 0) (1, vel E a) = _
  calc
    _ = vel E (fun r => F (r, a 0)) + D E (fun p => F (0, p)) (a 0) (vel E a) :=
      mfderiv_prod_eq_add_apply hF'
    _ = _ := by
      have hid : (fun p => F (0, p)) = id := funext h₀
      rw [hid, D, mfderiv_id] <;> rfl

variable [IsManifold (Model E) ∞ M]
variable {g : Metric (E := E) (M := M)} {s : M → M → M}

private theorem isometry_id : IsRiemannianIsometry g id := by
  refine ⟨bijective_id, contMDiff_id, ?_⟩
  intro p u v
  simp [mfderiv_id]

private theorem isometry_comp {f h : M → M}
    (hf : IsRiemannianIsometry g f) (hh : IsRiemannianIsometry g h) :
    IsRiemannianIsometry g (f ∘ h) := by
  refine ⟨hf.1.comp hh.1, hf.2.1.comp hh.2.1, ?_⟩
  intro p u v
  rw [mfderiv_comp p ((hf.2.1 (h p)).mdifferentiableAt (by simp))
    ((hh.2.1 p).mdifferentiableAt (by simp))]
  exact (hf.2.2 _ _ _).trans (hh.2.2 _ _ _)

private structure Motion (g : Metric (E := E) (M := M)) (s : M → M → M) where
  run : ℝ × M → M
  smooth : ContMDiff (𝓘(ℝ).prod (Model E)) (Model E) ∞ run
  isometry (r : ℝ) : IsRiemannianIsometry g (fun p => run (r, p))
  equivariant (r : ℝ) (p q : M) : run (r, s p q) = s (run (r, p)) (run (r, q))

private def Motion.identity : Motion g s where
  run := Prod.snd
  smooth := contMDiff_snd
  isometry _ := isometry_id
  equivariant _ _ _ := rfl

private def Motion.comp (A B : Motion g s) : Motion g s where
  run x := A.run (x.1, B.run x)
  smooth := A.smooth.comp (contMDiff_fst.prodMk B.smooth)
  isometry r := isometry_comp (A.isometry r) (B.isometry r)
  equivariant r p q := by simp only [A.equivariant, B.equivariant]

private def Motion.rescale (A : Motion g s) (k : ℝ) : Motion g s where
  run x := A.run (k * x.1, x.2)
  smooth := A.smooth.comp
    ((contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)).comp
      contMDiff_fst |>.prodMk contMDiff_snd)
  isometry r := A.isometry (k * r)
  equivariant r p q := A.equivariant (k * r) p q

private def Motion.symmetry (hs : IsGlobalSymmetry g s) (a : ℝ → M)
    (ha : ContMDiff 𝓘(ℝ) (Model E) ∞ a) : Motion g s where
  run x := s (a x.1) x.2
  smooth := hs.smooth.comp ((ha.comp contMDiff_fst).prodMk contMDiff_snd)
  isometry r := hs.isometry (a r)
  equivariant r p q := hs.conjugates_symmetries (a r) p q

private theorem Motion.slice (A : Motion g s) (p : M) :
    ContMDiff 𝓘(ℝ) (Model E) ∞ (fun r => A.run (r, p)) :=
  A.smooth.comp (contMDiff_id.prodMk contMDiff_const)

private theorem Motion.geodesic (A : Motion g s) (r : ℝ) {c : ℝ → M}
    (hc : IsGeodesic (E := E) s c) :
    IsGeodesic (E := E) s (fun t => A.run (r, c t)) := by
  refine ⟨(A.isometry r).2.1.comp hc.1, ?_⟩
  intro t u
  rw [← A.equivariant, hc.2]

private def Motion.iterate (A : Motion g s) : ℕ → Motion g s
  | 0 => Motion.identity
  | n + 1 => A.comp (A.iterate n)

private theorem Motion.run_iterate (A : Motion g s) (r : ℝ) (n : ℕ) (p : M) :
    (A.iterate n).run (r, p) = (fun q => A.run (r, q))^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change A.run (r, (A.iterate n).run (r, p)) = _
    rw [ih, Function.iterate_succ_apply']

private def Motion.accumulate (A : ℕ → Motion g s) : ℕ → Motion g s
  | 0 => Motion.identity
  | n + 1 => (A n).comp (Motion.accumulate A n)

private theorem Motion.accumulate_zero (A : ℕ → Motion g s)
    (h : ∀ i p, (A i).run (0, p) = p) (n : ℕ) (p : M) :
    (Motion.accumulate A n).run (0, p) = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (A n).run (0, (Motion.accumulate A n).run (0, p)) = p
    rw [h, ih]

private theorem Motion.vel_accumulate (A : ℕ → Motion g s)
    (h : ∀ i p, (A i).run (0, p) = p) (n : ℕ) (p : M) :
    vel E (fun r => (Motion.accumulate A n).run (r, p)) =
      ∑ i ∈ Finset.range n, vel E (fun r => (A i).run (r, p)) := by
  induction n with
  | zero =>
    simpa only [Motion.accumulate, Motion.identity, Finset.range_zero, Finset.sum_empty] using
      vel_const (E := E) p
  | succ n ih =>
    change vel E (fun r => (A n).run (r, (Motion.accumulate A n).run (r, p))) = _
    rw [vel_family (A n).smooth ((Motion.accumulate A n).slice p) (h n),
      Motion.accumulate_zero A h, ih, Finset.sum_range_succ, add_comm]

private theorem geodesic_reverse {c : ℝ → M} (hc : IsGeodesic (E := E) s c) :
    IsGeodesic (E := E) s (fun t => c (-t)) := by
  refine ⟨hc.1.comp (contMDiff_iff_contDiff.mpr contDiff_id.neg), ?_⟩
  intro t u
  rw [hc.2]
  congr 1
  ring

private theorem forward_step {c : ℝ → M} (hc : IsGeodesic (E := E) s c) (d t : ℝ) :
    s (c (d / 2)) (s (c 0) (c t)) = c (t + d) := by
  rw [hc.2, hc.2]
  congr 1
  ring

private theorem backward_step {c : ℝ → M} (hc : IsGeodesic (E := E) s c) (d t : ℝ) :
    s (c 0) (s (c (d / 2)) (c t)) = c (t - d) := by
  rw [hc.2, hc.2]
  congr 1
  ring

private theorem shift_iterate {A : M → M} {c : ℝ → M} {d : ℝ}
    (h : ∀ t, A (c t) = c (t + d)) (n : ℕ) (t : ℝ) :
    A^[n] (c t) = c (t + n * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h]
    congr 1
    push_cast
    ring

private theorem symm_iterate {A : M → M}
    (h : ∀ p q, A (s p q) = s (A p) (A q)) (n : ℕ) (p q : M) :
    A^[n] (s p q) = s (A^[n] p) (A^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, h]

private theorem transvection_finite_order (hs : IsGlobalSymmetry g s)
    {c : ℝ → M} (hc : IsGeodesic (E := E) s c) (hp : Function.Periodic c 1)
    {m : ℕ} {d : ℝ} (hmd : (m : ℝ) * d = 1) :
    (s (c (d / 2)) ∘ s (c 0))^[m + m] = id := by
  let S := s (c 0)
  let H := s (c (d / 2))
  let A := H ∘ S
  let B := S ∘ H
  have hiS : Involutive S := hs.involutive _
  have hiH : Involutive H := hs.involutive _
  have hS : Semiconj S A B := fun _ => rfl
  have hA : ∀ p q, A (s p q) = s (A p) (A q) := by
    intro p q
    change H (S (s p q)) = s (H (S p)) (H (S q))
    rw [show S (s p q) = s (S p) (S q) from hs.conjugates_symmetries (c 0) p q]
    exact hs.conjugates_symmetries (c (d / 2)) (S p) (S q)
  have hfix : A^[m] (c 0) = c 0 := by
    rw [shift_iterate (forward_step hc d), hmd]
    exact hp 0
  -- Fixing the center makes this power commute with S, which conjugates A to B.
  have hpow (p : M) : A^[m] p = B^[m] p := by
    have he := hS.iterate_right m (S p)
    change S (A^[m] (S p)) = B^[m] (S (S p)) at he
    have hcomm : A^[m] (S p) = S (A^[m] p) := by
      change A^[m] (s (c 0) p) = s (c 0) (A^[m] p)
      rw [symm_iterate hA, hfix]
    rwa [hcomm, hiS, hiS] at he
  have hAB : LeftInverse A B := by
    intro p
    change H (S (S (H p))) = p
    rw [hiS, hiH]
  change A^[m + m] = id
  funext p
  rw [Function.iterate_add_apply, hpow p]
  exact hAB.iterate m p

private theorem velocity_continuous [T2Space M] {a : ℝ × ℝ → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model E) ∞ a) :
    Continuous (fun t : ℝ => velocityAtZero (E := E) (fun r : ℝ => a (r, t))) := by
  let I := 𝓘(ℝ, ℝ × ℝ)
  have hpair : Continuous (fun t : ℝ => (⟨(0, t), (1, 0)⟩ : TangentBundle I (ℝ × ℝ))) :=
    (tangentBundleModelSpaceHomeomorph I).symm.continuous.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hc := ((ha.contMDiff_tangentMap (m := 0) (by simp)).continuous).comp hpair
  apply hc.congr
  intro t
  have hd : HasFDerivAt (fun r : ℝ => (r, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const t 0)
  have hm := hd.hasMFDerivAt
  have ha' := (ha (0, t)).mdifferentiableAt (by simp)
  unfold velocityAtZero
  change (⟨a (0, t), mfderiv I (Model E) a (0, t) (1, 0)⟩ : TangentBundle (Model E) M) =
    ⟨a (0, t), mfderiv 𝓘(ℝ) (Model E) (a ∘ fun r : ℝ => (r, t)) 0 1⟩
  rw [mfderiv_comp_apply 0 ha' hm.mdifferentiableAt, hm.mfderiv]
  rfl

private theorem center_derivative_near [FiniteDimensional ℝ E] (hs : IsGlobalSymmetry g s)
    (q : M) :
    ∀ᶠ p in 𝓝 q, Function.Injective (D E (fun x => s x q) p) := by
  let f : M → M := fun x => s x q
  have hf : ContMDiff (Model E) (Model E) ∞ f :=
    hs.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  -- Differentiating s(x, x) = x leaves twice the identity in the first variable.
  have hD : D E f q = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    ext v
    have hpair := (hasMFDerivAt_id (I := Model E) q).prodMk
      (hasMFDerivAt_id (I := Model E) q)
    have hS := (hs.smooth (q, q)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply (f := fun x : M => (id x, id x))
      q hS hpair.mdifferentiableAt v
    rw [hpair.mfderiv] at h
    have hid : (Function.uncurry s ∘ fun x : M => (id x, id x)) = id :=
      funext hs.fixes_center
    change D E (Function.uncurry s ∘ fun x : M => (id x, id x)) q v =
      mfderiv ((Model E).prod (Model E)) (Model E) (Function.uncurry s) (q, q) (v, v) at h
    have h' : mfderiv ((Model E).prod (Model E)) (Model E) (Function.uncurry s)
        (q, q) (v, v) = D E f q v + D E (s q) q v := mfderiv_prod_eq_add_apply hS
    rw [hid, D, mfderiv_id] at h
    have hh : v = D E f q v + D E (s q) q v := h.trans h'
    have hneg : D E (s q) q v = -v := hs.derivative_at_center q v
    rw [hneg] at hh
    change D E f q v = (2 : ℝ) • v
    rw [two_smul]
    apply sub_eq_iff_eq_add.mp
    simpa only [sub_eq_add_neg] using hh.symm
  let L := inTangentCoordinates (Model E) (Model E) id f (D E f) q
  have hL : ContinuousAt L q := ((hf q).mfderiv_const (m := 0) (by simp)).continuousAt
  let U (p : M) : E →L[ℝ] E :=
    mfderiv (Model E) 𝓘(ℝ, E) (extChartAt (Model E) (f q)) (f p)
  let W (p : M) : E →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, E) (Model E) (extChartAt (Model E) q).symm
      (Set.range (Model E)) (extChartAt (Model E) q p)
  have hcoords (p : M) (hp : p ∈ (chartAt E q).source)
      (hfp : f p ∈ (chartAt E (f q)).source) :
      L p = (U p).comp ((D E f p).comp (W p)) :=
    inTangentCoordinates_eq_mfderiv_comp (I := Model E) (I' := Model E)
      (f := id) (g := f) (ϕ := D E f) (x₀ := q) (x := p) hp hfp
  have hLq : L q = D E f q := by
    have hU : U q = ContinuousLinearMap.id ℝ E := mfderiv_extChartAt_self
    have hW : W q = ContinuousLinearMap.id ℝ E := mfderivWithin_range_extChartAt_symm
    rw [hcoords q (mem_chart_source E q) (mem_chart_source E (f q)),
      hU, hW, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hunit : IsUnit (L q) := by
    rw [hLq, hD, ContinuousLinearMap.isUnit_iff_bijective]
    change Function.Bijective (fun v : E => (2 : ℝ) • v)
    exact ⟨smul_right_injective E (by norm_num), fun v =>
      ⟨(2 : ℝ)⁻¹ • v, by
        change (2 : ℝ) • ((2 : ℝ)⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]⟩⟩
  have hu : ∀ᶠ p in 𝓝 q, IsUnit (L p) := hL (Units.isOpen.mem_nhds hunit)
  have hx : ∀ᶠ p in 𝓝 q, p ∈ (chartAt E q).source :=
    (chartAt E q).open_source.mem_nhds (mem_chart_source E q)
  have hy : ∀ᶠ p in 𝓝 q, f p ∈ (chartAt E (f q)).source :=
    (hf q).continuousAt ((chartAt E (f q)).open_source.mem_nhds (mem_chart_source E (f q)))
  filter_upwards [hu, hx, hy] with p hp hxp hyp
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hp).injective
  change Function.Injective (D E f p)
  rw [hcoords p hxp hyp] at hinj
  have hr := isInvertible_mfderivWithin_extChartAt_symm
    (I := Model E) (x := q) ((extChartAt (Model E) q).map_source (by simpa using hxp))
  obtain ⟨e, he⟩ := hr
  let e' : E ≃L[ℝ] E := e
  have hem : (e' : E →L[ℝ] E) = W p := he
  have hright : Surjective (W p) := by
    rw [← hem]
    exact e'.surjective
  intro v w hvw
  obtain ⟨v', rfl⟩ := hright v
  obtain ⟨w', rfl⟩ := hright w
  exact congrArg (W p) (hinj (congrArg (U p) hvw))

private theorem variation_reflection (hs : IsGlobalSymmetry g s) {c : ℝ → M}
    {a : ℝ × ℝ → M} (ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model E) ∞ a)
    (hg : ∀ r, IsGeodesic (E := E) s (fun t => a (r, t)))
    (h₀ : ∀ t, a (0, t) = c t) (t u : ℝ) :
    vel E (fun r => a (r, 2 * t - u)) =
      D E (fun x => s x (c u)) (c t) (vel E (fun r => a (r, t))) +
      D E (s (c t)) (c u) (vel E (fun r => a (r, u))) := by
  have he : (fun r => a (r, 2 * t - u)) = fun r => s (a (r, t)) (a (r, u)) :=
    funext (fun r => ((hg r).2 t u).symm)
  rw [he]
  simpa only [Function.uncurry_apply_pair, h₀] using
    vel_binary hs.smooth (smooth_slice ha t) (smooth_slice ha u)

private theorem lattice_dense (d : ℝ) (hd : 0 < d) :
    Dense {x : ℝ | ∃ (k : ℤ) (n : ℕ), x = (k : ℝ) * ((1 / 2 : ℝ) ^ n * d)} := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr hd) (by norm_num : (1 / 2 : ℝ) < 1)
  let e := (1 / 2 : ℝ) ^ n * d
  have he : 0 < e := by dsimp [e]; positivity
  have her : e < r := (lt_div_iff₀ hd).mp hn
  let k := ⌊x / e⌋
  have hle : (k : ℝ) * e ≤ x := (le_div_iff₀ he).mp (Int.floor_le _)
  have hlt : x < ((k : ℝ) + 1) * e := (div_lt_iff₀ he).mp (Int.lt_floor_add_one _)
  refine ⟨(k : ℝ) * e, ?_, ⟨k, n, rfl⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

private theorem variation_unique [FiniteDimensional ℝ E] [T2Space M]
    (hs : IsGlobalSymmetry g s) {c : ℝ → M} (hc : IsGeodesic (E := E) s c) :
    ∃ ε > 0, ∀ d : ℝ, 0 < d → d < ε →
      ∀ (a b : ℝ × ℝ → M),
        ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model E) ∞ a →
        ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model E) ∞ b →
        (∀ r, IsGeodesic (E := E) s (fun t => a (r, t))) →
        (∀ r, IsGeodesic (E := E) s (fun t => b (r, t))) →
        (∀ t, a (0, t) = c t) → (∀ t, b (0, t) = c t) →
        vel E (fun r => a (r, 0)) = vel E (fun r => b (r, 0)) →
        vel E (fun r => a (r, d)) = vel E (fun r => b (r, d)) →
        ∀ t, vel E (fun r => a (r, t)) = vel E (fun r => b (r, t)) := by
  have hn := (hc.1 0).continuousAt.tendsto.eventually (center_derivative_near hs (c 0))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε, hε, ?_⟩
  intro d hd hde a b ha hb hag hbg ha₀ hb₀ hzero hd₀
  let P (t : ℝ) := vel E (fun r => a (r, t)) = vel E (fun r => b (r, t))
  have hstep (t u : ℝ) (ht : P t) (hu : P u) : P (2 * t - u) := by
    dsimp [P] at *
    rw [variation_reflection hs ha hag ha₀, variation_reflection hs hb hbg hb₀, ht, hu]
  -- Read the reflection equation backwards to recover equality at the midpoint.
  have hhalve (x : ℝ) (hx : 0 < x) (hxe : x < ε) (h : P x) : P (x / 2) := by
    have hmem : x / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hi := hsub hmem
    have ha' := variation_reflection hs ha hag ha₀ (x / 2) 0
    have hb' := variation_reflection hs hb hbg hb₀ (x / 2) 0
    rw [show 2 * (x / 2) - 0 = x by ring] at ha' hb'
    change Function.Injective (D E (fun p => s p (c 0)) (c (x / 2))) at hi
    apply hi
    apply add_right_cancel (b := D E (s (c (x / 2))) (c 0) (vel E (fun r => b (r, 0))))
    rw [← hb', ← hzero, ← ha']
    exact h
  have hsmall (n : ℕ) : P ((1 / 2 : ℝ) ^ n * d) ∧
      0 < (1 / 2 : ℝ) ^ n * d ∧ (1 / 2 : ℝ) ^ n * d < ε := by
    induction n with
    | zero => simpa using And.intro hd₀ (And.intro hd hde)
    | succ n ih =>
      rw [pow_succ, show (1 / 2 : ℝ) ^ n * (1 / 2) * d = ((1 / 2 : ℝ) ^ n * d) / 2 by ring]
      exact ⟨hhalve _ ih.2.1 ih.2.2 ih.1, by linarith [ih.2.1], by linarith [ih.2.1, ih.2.2]⟩
  have hnat (x : ℝ) (hx : P x) (k : ℕ) : P (k * x) ∧ P ((k + 1 : ℕ) * x) := by
    induction k with
    | zero => simpa using And.intro hzero hx
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      convert hstep _ _ ih.2 ih.1 using 1
      push_cast
      ring
  have hz (k : ℤ) (n : ℕ) : P ((k : ℝ) * ((1 / 2 : ℝ) ^ n * d)) := by
    cases k with
    | ofNat k => simpa using (hnat _ (hsmall n).1 k).1
    | negSucc k =>
      convert hstep 0 _ hzero (hnat _ (hsmall n).1 k).2 using 1
      push_cast
      ring
  have heq : {t : ℝ | ∃ (k : ℤ) (n : ℕ), t = (k : ℝ) * ((1 / 2 : ℝ) ^ n * d)}
      ⊆ {t : ℝ | velocityAtZero (E := E) (fun r => a (r, t)) =
        velocityAtZero (E := E) (fun r => b (r, t))} := by
    rintro t ⟨k, n, rfl⟩
    have h := hz k n
    dsimp [P] at h
    change (⟨a (0, _), _⟩ : TangentBundle (Model E) M) = ⟨b (0, _), _⟩
    rw [ha₀, hb₀]
    exact congrArg (fun x : E => (⟨c _, x⟩ : TangentBundle (Model E) M)) h
  let u (t : ℝ) := velocityAtZero (E := E) (fun r => a (r, t))
  let w (t : ℝ) := velocityAtZero (E := E) (fun r => b (r, t))
  have hclosed : IsClosed {t | u t = w t} := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    let e := FiberBundle.trivializationAt E (TangentSpace (Model E)) (c t)
    have hu : u t ∈ e.source := by
      apply e.mem_source.mpr
      change a (0, t) ∈ e.baseSet
      rw [ha₀]
      exact FiberBundle.mem_baseSet_trivializationAt' (c t)
    have hw : w t ∈ e.source := by
      apply e.mem_source.mpr
      change b (0, t) ∈ e.baseSet
      rw [hb₀]
      exact FiberBundle.mem_baseSet_trivializationAt' (c t)
    have hcu : ContinuousAt (fun x => e (u x)) t :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hu)).comp
        (velocity_continuous ha).continuousAt
    have hcw : ContinuousAt (fun x => e (w x)) t :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hw)).comp
        (velocity_continuous hb).continuousAt
    have hne : e (u t) ≠ e (w t) := fun h => ht (e.injOn hu hw h)
    have hn : ∀ᶠ x in 𝓝 t, e (u x) ≠ e (w x) :=
      (hcu.prodMk hcw).tendsto.eventually
        ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hne)
    filter_upwards [hn] with x hx
    exact fun eq => hx (congrArg e eq)
  have hall := closure_minimal heq hclosed
  rw [(lattice_dense d hd).closure_eq] at hall
  intro t
  have h := hall (mem_univ t)
  exact congrArg (fun x : TangentBundle (Model E) M => (x.2 : E)) h

private theorem periodic_variation_motion [FiniteDimensional ℝ E] [T2Space M]
    (hs : IsGlobalSymmetry g s) {c : ℝ → M} (hc : IsGeodesic (E := E) s c)
    (hcp : Function.Periodic c 1)
    {a : ℝ × ℝ → M} (ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model E) ∞ a)
    (hag : ∀ r, IsGeodesic (E := E) s (fun t => a (r, t)))
    (ha₀ : ∀ t, a (0, t) = c t)
    (hap : Function.Periodic (fun t => vel E (fun r => a (r, t))) 1) :
    ∃ A : Motion g s, (∀ p, A.run (0, p) = p) ∧
      ∀ t, vel E (fun r => A.run (r, c t)) = vel E (fun r => a (r, t)) := by
  obtain ⟨ε, hε, hunique⟩ := variation_unique hs hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let d : ℝ := 1 / (m + 1 : ℕ)
  let n := (m + 1) + (m + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hde : d < ε := by simpa [d] using hm
  have hmd : ((m + 1 : ℕ) : ℝ) * d = 1 := by dsimp [d]; field_simp
  have hnd : (n : ℝ) * d = 2 := by
    rw [show (n : ℝ) = ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) from Nat.cast_add _ _,
      add_mul, hmd]
    norm_num
  have hn : (n : ℝ) ≠ 0 := by positivity
  let S := Motion.symmetry hs (fun _ => c 0) contMDiff_const
  let H := Motion.symmetry hs (fun _ => c (d / 2)) contMDiff_const
  let A := H.comp S
  let T : M → M := fun p => A.run (0, p)
  let B := (Motion.symmetry hs (fun r => a (r, 0)) (smooth_slice ha 0)).comp
    (Motion.symmetry hs (fun r => a (r, d / 2)) (smooth_slice ha (d / 2)))
  have hTs : ContMDiff (Model E) (Model E) ∞ T := (A.isometry 0).2.1
  have hBs (r t : ℝ) : B.run (r, a (r, t)) = a (r, t - d) :=
    backward_step (hag r) d t
  have hT (t : ℝ) : T (c t) = c (t + d) := forward_step hc d t
  have hTn : T^[n] = id := transvection_finite_order hs hc hcp hmd
  -- The forward and backward iterates cancel at the central parameter.
  let F (i : ℕ) := (A.iterate i).comp (B.iterate i)
  have hF (i : ℕ) (r : ℝ) (p : M) :
      (F i).run (r, p) = T^[i] ((fun q => B.run (r, q))^[i] p) := by
    change (A.iterate i).run (r, (B.iterate i).run (r, p)) = _
    rw [Motion.run_iterate, Motion.run_iterate]
    rfl
  have hF₀ (i : ℕ) (p : M) : (F i).run (0, p) = p := by
    rw [hF]
    have hleft : LeftInverse T (fun q => B.run (0, q)) := by
      intro q
      change s (c (d / 2)) (s (c 0) (s (a (0, 0)) (s (a (0, d / 2)) q))) = q
      rw [ha₀, ha₀, hs.involutive, hs.involutive]
    exact hleft.iterate i p
  let Z (i : ℕ) (t : ℝ) : E := vel E (fun r => T^[i] (a (r, t - i * d)))
  let y (t : ℝ) : E := vel E (fun r => a (r, t))
  have hZ₀ (t : ℝ) : Z 0 t = y t := by simp [Z, y]
  have hZn (t : ℝ) : Z n t = Z 0 t := by
    rw [hZ₀]
    dsimp [Z, y]
    rw [hTn, hnd]
    exact show y (t - 2) = y t by
      calc
        y (t - 2) = y (t - 2 + 1) := (hap _).symm
        _ = y (t - 2 + 1 + 1) := (hap _).symm
        _ = y t := by congr 1; ring
  have hZshift (i : ℕ) (t : ℝ) : Z (i + 1) (t + d) = D E T (c t) (Z i t) := by
    have hiter (k : ℕ) : ContMDiff (Model E) (Model E) ∞ T^[k] := by
      induction k with
      | zero => exact contMDiff_id
      | succ k ih =>
        rw [Function.iterate_succ']
        exact hTs.comp ih
    change vel E (fun r => (T^[i + 1]) (a (r, t + d - ((i + 1 : ℕ) : ℝ) * d))) =
      D E T (c t) (Z i t)
    have hsuc : T^[i + 1] = T ∘ T^[i] := Function.iterate_succ' T i
    rw [hsuc,
      show t + d - ((i + 1 : ℕ) : ℝ) * d = t - i * d by push_cast; ring]
    change vel E (fun r => T (T^[i] (a (r, t - i * d)))) = _
    have hcurve : ContMDiff 𝓘(ℝ) (Model E) ∞ (fun r => T^[i] (a (r, t - i * d))) :=
      (hiter i).comp (smooth_slice ha _)
    rw [vel_post hTs hcurve, ha₀,
      shift_iterate (A := T) (c := c) hT i (t - i * d), sub_add_cancel]
  have hFvel (i : ℕ) (t : ℝ) :
      vel E (fun r => (F i).run (r, c t)) = Z i t - y t := by
    have he (r : ℝ) : (F i).run (r, a (r, t)) = T^[i] (a (r, t - i * d)) := by
      rw [hF, shift_iterate (A := fun q => B.run (r, q)) (c := fun u => a (r, u))
        (d := -d) (fun u => by simpa [sub_eq_add_neg] using hBs r u) i t]
      rw [show t + (i : ℝ) * (-d) = t - i * d by ring]
    have hv := congrArg (vel E) (funext he)
    rw [vel_family (F i).smooth (smooth_slice ha t) (hF₀ i), ha₀] at hv
    exact eq_sub_of_add_eq hv
  -- Add the velocity differences by composition and restore the original term.
  let G := Motion.accumulate F n
  have hG₀ : ∀ p, G.run (0, p) = p := Motion.accumulate_zero F hF₀ n
  let b : ℝ × ℝ → M := fun x => G.run (x.1, a ((n : ℝ) * x.1, x.2))
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model E) ∞ b := by
    apply G.smooth.comp
    refine (contMDiff_iff_contDiff.mpr contDiff_fst).prodMk (ha.comp ?_)
    exact contMDiff_iff_contDiff.mpr
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have hbg (r : ℝ) : IsGeodesic (E := E) s (fun t => b (r, t)) :=
    G.geodesic r (c := fun t => a ((n : ℝ) * r, t)) (hag ((n : ℝ) * r))
  have hb₀ (t : ℝ) : b (0, t) = c t := by
    change G.run (0, a ((n : ℝ) * 0, t)) = c t
    rw [mul_zero, hG₀, ha₀]
  let v (t : ℝ) : E := vel E (fun r => b (r, t))
  have hvG (t : ℝ) : v t = vel E (fun r => G.run (r, c t)) + (n : ℝ) • y t := by
    dsimp [v, b]
    have hsc : ContMDiff 𝓘(ℝ) (Model E) ∞ (fun r : ℝ => a ((n : ℝ) * r, t)) :=
      (smooth_slice ha t).comp (contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id))
    rw [vel_family G.smooth hsc hG₀, mul_zero, ha₀, vel_scale (smooth_slice ha t)]
  have hvsum (t : ℝ) : v t = ∑ i ∈ Finset.range n, Z i t := by
    rw [hvG, Motion.vel_accumulate F hF₀, Finset.sum_congr rfl (fun i _ => hFvel i t),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    abel
  have hinv (t : ℝ) : v (t + d) = D E T (c t) (v t) := by
    rw [hvsum, hvsum, map_sum]
    simp_rw [← hZshift]
    have hsum := Finset.sum_range_succ (fun i => Z i (t + d)) n
    rw [Finset.sum_range_succ' (fun i => Z i (t + d)), hZn] at hsum
    exact (add_right_cancel hsum).symm
  let R : M → M := s (c 0)
  -- Reverse time and the variation parameter, then reflect by R.
  let br : ℝ × ℝ → M := fun x => R (b (-x.1, -x.2))
  have hRs : ContMDiff (Model E) (Model E) ∞ R := (hs.isometry _).2.1
  have hbr : ContMDiff 𝓘(ℝ, ℝ × ℝ) (Model E) ∞ br :=
    hRs.comp (hb.comp (contMDiff_iff_contDiff.mpr (contDiff_fst.neg.prodMk contDiff_snd.neg)))
  have hbrg (r : ℝ) : IsGeodesic (E := E) s (fun t => br (r, t)) :=
    S.geodesic r (geodesic_reverse (hbg (-r)))
  have hbr₀ (t : ℝ) : br (0, t) = c t := by
    change s (c 0) (b (-0, -t)) = c t
    simpa only [neg_zero, hb₀, hc.2, mul_zero, zero_mul, zero_sub, neg_neg]
  have hvbr (t : ℝ) :
      vel E (fun r => br (r, t)) = -D E R (c (-t)) (v (-t)) := by
    have hslice := smooth_slice hb (-t)
    have hscl : ContMDiff 𝓘(ℝ) (Model E) ∞ (fun r : ℝ => b (-r, -t)) :=
      hslice.comp (contMDiff_iff_contDiff.mpr contDiff_id.neg)
    dsimp [br]
    rw [vel_post hRs hscl, neg_zero, hb₀]
    have hsc := vel_scale hslice (-1)
    simp only [neg_mul, one_mul, neg_smul, one_smul] at hsc
    rw [hsc, map_neg]
  have href0 : -D E R (c 0) (v 0) = v 0 := by
    have hneg : D E R (c 0) (v 0) = -v 0 := hs.derivative_at_center (c 0) (v 0)
    rw [hneg, neg_neg]
  have hrefd : -D E R (c (-d)) (v (-d)) = v d := by
    have hflip : R = T ∘ R ∘ T := by
      funext p
      change s (c 0) p =
        s (c (d / 2)) (s (c 0) (s (c 0) (s (c (d / 2)) (s (c 0) p))))
      rw [hs.involutive, hs.involutive]
    have hT0 : T (c (-d)) = c 0 := by simpa using hT (-d)
    have hR0 : R (c 0) = c 0 := hs.fixes_center _
    have hh₁ := hinv (-d)
    have hh₂ := hinv 0
    rw [neg_add_cancel] at hh₁
    rw [zero_add] at hh₂
    conv_lhs => rw [hflip]
    rw [D_comp hTs (hRs.comp hTs), D_comp hRs hTs]
    change -D E T (R (T (c (-d)))) (D E R (T (c (-d))) (D E T (c (-d)) (v (-d)))) = v d
    rw [hT0, hR0, ← hh₁, ← map_neg, href0, ← hh₂]
  have href (t : ℝ) : v t = -D E R (c (-t)) (v (-t)) := by
    have h0 : v 0 = vel E (fun r => br (r, 0)) := by
      rw [hvbr, neg_zero, href0]
    have hd' : v d = vel E (fun r => br (r, d)) := by rw [hvbr, hrefd]
    exact (hunique d hd hde b br hb hbr hbg hbrg hb₀ hbr₀ h0 hd' t).trans (hvbr t)
  let J := (Motion.symmetry hs (fun r => b (r, 0)) (smooth_slice hb 0)).comp S
  have hJ₀ (p : M) : J.run (0, p) = p := by
    change s (b (0, 0)) (s (c 0) p) = p
    rw [hb₀, hs.involutive]
  have hJ (t : ℝ) : vel E (fun r => J.run (r, c t)) = (2 : ℝ) • v t := by
    have hr : R (c t) = c (-t) := by simpa using hc.2 0 t
    have hvc := variation_reflection hs hb hbg hb₀ 0 (-t)
    simp only [mul_zero, zero_sub, neg_neg] at hvc
    change v t = D E (fun x => s x (c (-t))) (c 0) (v 0) + D E R (c (-t)) (v (-t)) at hvc
    change vel E (fun r => s (b (r, 0)) (R (c t))) = _
    rw [hr]
    have hpart := vel_binary hs.smooth (smooth_slice hb 0)
      (contMDiff_const (c := c (-t)) (I := 𝓘(ℝ)) (I' := Model E) (n := ∞))
    simp only [Function.uncurry_apply_pair, hb₀, vel_const, map_zero, add_zero] at hpart
    have hh : v t = vel E (fun r => s (b (r, 0)) (c (-t))) + D E R (c (-t)) (v (-t)) := by
      rw [hpart]
      exact hvc
    rw [two_smul]
    symm
    calc
      v t + v t = (vel E (fun r => s (b (r, 0)) (c (-t))) + D E R (c (-t)) (v (-t))) +
          (-D E R (c (-t)) (v (-t))) := congrArg₂ (· + ·) hh (href t)
      _ = _ := by abel
  -- The rescaled velocity of J minus that of G is the requested field.
  let K := (G.rescale (-(n : ℝ)⁻¹)).comp (J.rescale ((n : ℝ)⁻¹ / 2))
  have hK₀ (p : M) : K.run (0, p) = p := by
    change G.run (-(n : ℝ)⁻¹ * 0, J.run (((n : ℝ)⁻¹ / 2) * 0, p)) = p
    simp only [mul_zero, hJ₀, hG₀]
  refine ⟨K, hK₀, ?_⟩
  intro t
  change vel E (fun r => (G.rescale (-(n : ℝ)⁻¹)).run
    (r, (J.rescale ((n : ℝ)⁻¹ / 2)).run (r, c t))) = y t
  have hG' (p : M) : (G.rescale (-(n : ℝ)⁻¹)).run (0, p) = p := by
    change G.run (-(n : ℝ)⁻¹ * 0, p) = p
    rw [mul_zero, hG₀]
  rw [vel_family (G.rescale _).smooth ((J.rescale _).slice _) hG']
  change vel E (fun r => G.run (-(n : ℝ)⁻¹ * r, J.run (((n : ℝ)⁻¹ / 2) * 0, c t))) +
    vel E (fun r => J.run (((n : ℝ)⁻¹ / 2) * r, c t)) = y t
  rw [mul_zero, hJ₀, vel_scale (G.slice _), vel_scale (J.slice _), hJ, smul_smul,
    show (n : ℝ)⁻¹ / 2 * 2 = (n : ℝ)⁻¹ by ring, hvG, smul_add, smul_smul,
    inv_mul_cancel₀ hn, one_smul, neg_smul, neg_add_cancel_left]

end SymmetricGeodesic
end OMA

open OMA.SymmetricGeodesic in
theorem OMA.solution : type_of% @OMA.S_mo_219179.main := by
  intro E M _ _ _ _ _ _ _ _ _ g s hs c hc hcp Y hY hYp
  obtain ⟨a, ha, hag, havel⟩ := hY
  have hap : Function.Periodic (fun t => vel E (fun r => a (r, t))) 1 := by
    intro t
    have h := (havel (t + 1)).2.trans ((hYp t).trans ((havel t).2.symm))
    exact congrArg (fun x : TangentBundle (Model E) M => (x.2 : E)) h
  obtain ⟨A, hA₀, hA⟩ :=
    periodic_variation_motion hs hc hcp ha hag (fun t => (havel t).1) hap
  refine ⟨A.run, A.smooth, A.isometry, hA₀, ?_⟩
  intro t
  rw [← (havel t).2]
  change (⟨A.run (0, c t), vel E (fun r => A.run (r, c t))⟩ :
     TangentBundle (Model E) M) = ⟨a (0, t), vel E (fun r => a (r, t))⟩
  rw [hA₀, (havel t).1]
  exact congrArg (fun x : E => (⟨c t, x⟩ : TangentBundle (Model E) M)) (hA t)
