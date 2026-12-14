import OMAStatements.S_mo_277999

/- Crux. For every finite dimensional real normed space E, every open s ⊆ E,
every smooth map φ : E → E and every smooth Christoffel field Γ and
endomorphism fields I, J on s, assume the following for every y ∈ s.
The derivative D(y) of φ is invertible. The connection Γ is torsion free.
I(y) and J(y) square to minus the identity and anticommute, and the
covariant derivatives of I and J lie in spanℝ {I, J, IJ}.
For every real submodule L of E preserved by D(y) I(y) D(y)⁻¹ and
D(y) J(y) D(y)⁻¹ at every y ∈ s, for every x ∈ s and U, V, W ∈ E
with D(x)U, D(x)V, D(x)W ∈ L, we have D(x)RΓ(x)(U,V)W ∈ L. -/

open OMA.S_mo_277999
open scoped ContDiff Manifold Quaternion Topology

namespace OMA
namespace Mo277999

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem span_preserves
    (L : Submodule ℝ E) (I J : Endomorphism E)
    (hI : ∀ v ∈ L, I v ∈ L) (hJ : ∀ v ∈ L, J v ∈ L)
    (A : Endomorphism E) (hA : A ∈ quaternionicSpan I J) :
    ∀ v ∈ L, A v ∈ L := by
  intro v hv
  induction hA using Submodule.span_induction with
  | mem A hA =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact hI v hv
    · exact hJ v hv
    · exact hI _ (hJ v hv)
  | zero => simpa using L.zero_mem
  | add A B _ _ hA hB => exact L.add_mem hA hB
  | smul c A _ hA => exact L.smul_mem c hA

private theorem symmetric_bilinear_mem
    (P : Submodule ℝ E) (L : Submodule ℝ F)
    (I J : Endomorphism E) (i j : Endomorphism F)
    (B : E → E → F) (hs : ∀ u v, B u v = B v u)
    (hI : ∀ v ∈ P, I v ∈ P) (hJ : ∀ v ∈ P, J v ∈ P)
    (hi : ∀ v ∈ L, i v ∈ L) (hj : ∀ v ∈ L, j v ∈ L)
    (hii : ∀ v, i (i v) = -v) (hjj : ∀ v, j (j v) = -v)
    (hij : ∀ v, i (j v) = -j (i v))
    (hBI : ∀ u ∈ P, ∀ v ∈ P, B u (I v) - i (B u v) ∈ L)
    (hBJ : ∀ u ∈ P, ∀ v ∈ P, B u (J v) - j (B u v) ∈ L)
    {u v : E} (hu : u ∈ P) (hv : v ∈ P) : B u v ∈ L := by
  have h₁ : B (J u) (I v) - i (j (B u v)) ∈ L := by
    have ha := hBI (J u) (hJ u hu) v hv
    have hc := hBJ v hv u hu
    rw [hs v (J u), hs v u] at hc
    replace hc := hi _ hc
    rw [map_sub] at hc
    convert L.add_mem ha hc using 1 <;> abel
  have h₂ : B (J u) (I v) - j (i (B u v)) ∈ L := by
    have ha := hBJ (I v) (hI v hv) u hu
    have hb := hj _ (hBI u hu v hv)
    rw [hs (I v) (J u), hs (I v) u] at ha
    rw [map_sub] at hb
    convert L.add_mem ha hb using 1 <;> abel
  have h₃ : (2 : ℝ) • i (j (B u v)) ∈ L := by
    convert L.sub_mem h₂ h₁ using 1
    rw [two_smul, hij (B u v)]
    abel
  have h₄ : i (j (B u v)) ∈ L := by
    simpa [smul_smul, show (2 : ℝ) ≠ 0 by norm_num] using L.smul_mem (2 : ℝ)⁻¹ h₃
  have h₅ := hi _ h₄
  rw [hii] at h₅
  have h₆ := hj _ (L.neg_mem h₅)
  simpa [hjj] using L.neg_mem h₆

private theorem derivative_mem_submodule [FiniteDimensional ℝ F]
    (L : Submodule ℝ F) {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (hL : ∀ᶠ y in 𝓝 x, f y ∈ L) (u : E) :
    f' u ∈ L := by
  apply L.closed_of_finiteDimensional.mem_of_tendsto (hf.hasLineDerivAt u).tendsto_slope_zero
  have hcont : Continuous (fun t : ℝ => x + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Filter.Tendsto (fun t : ℝ => x + t • u) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  filter_upwards [ht.eventually hL] with t ht'
  simpa [slope_def_module] using L.smul_mem t⁻¹ (L.sub_mem ht' hL.self_of_nhds)

private noncomputable def covariant (Γ : E → Bilinear E E) (X Y : E → E) (x : E) : E :=
  fderiv ℝ Y x (X x) + Γ x (X x) (Y x)

private theorem curvature_covariant
    {Γ : E → Bilinear E E} {X Y Z : E → E} {x : E}
    (hΓ : DifferentiableAt ℝ Γ x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hZ : ContDiffAt ℝ 2 Z x) :
    curvature Γ x (X x) (Y x) (Z x) =
      covariant Γ X (covariant Γ Y Z) x - covariant Γ Y (covariant Γ X Z) x -
        covariant Γ (fun y => fderiv ℝ Y y (X y) - fderiv ℝ X y (Y y)) Z x := by
  have hZ₀ := hZ.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hZ₁ : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym := hZ.isSymmSndFDerivAt (n := 2) (by simp)
  have hd (V : E → E) (hV : DifferentiableAt ℝ V x) :=
    ((hZ₁.hasFDerivAt.clm_apply hV.hasFDerivAt).add
      ((hΓ.hasFDerivAt.clm_apply hV.hasFDerivAt).clm_apply hZ₀.hasFDerivAt)).fderiv
  unfold curvature
  change _ = fderiv ℝ (covariant Γ Y Z) x (X x) + _ -
    (fderiv ℝ (covariant Γ X Z) x (Y x) + _) - _
  rw [show fderiv ℝ (covariant Γ Y Z) x = _ from hd Y hY,
    show fderiv ℝ (covariant Γ X Z) x = _ from hd X hX]
  simp only [covariant, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    map_add, map_sub, hsym (X x) (Y x)]
  abel

private noncomputable def transported (D A : E → Endomorphism E) (y : E) :
    Endomorphism E :=
  (D y).comp ((A y).comp (D y).inverse)

private theorem transport_apply (D A : E → Endomorphism E) {y : E}
    (hD : (D y).IsInvertible) (v : E) :
    transported D A y (D y v) = D y (A y v) := by
  obtain ⟨e, he⟩ := hD
  have h := ContinuousLinearMap.inverse_equiv e
  simp only [transported, ContinuousLinearMap.comp_apply, ← he, h]
  simp

private theorem transport_contDiffAt [CompleteSpace E]
    {D A : E → Endomorphism E} {x : E} {r : ℕ∞ω}
    (hD : ContDiffAt ℝ r D x) (hA : ContDiffAt ℝ r A x)
    (hinv : (D x).IsInvertible) : ContDiffAt ℝ r (transported D A) x :=
  hD.clm_comp (hA.clm_comp (hinv.contDiffAt_map_inverse.comp x hD))

private theorem difference_compatibility [FiniteDimensional ℝ E]
    {D A : E → Endomorphism E} {Γ : E → Bilinear E E} {x : E}
    (hD : DifferentiableAt ℝ D x) (hA : DifferentiableAt ℝ A x)
    (hT : DifferentiableAt ℝ (transported D A) x)
    (hinv : ∀ᶠ y in 𝓝 x, (D y).IsInvertible)
    (L : Submodule ℝ E)
    (hL : ∀ᶠ y in 𝓝 x, ∀ v ∈ L, transported D A y v ∈ L)
    (hΓ : ∀ u v, D x v ∈ L →
      D x (fderiv ℝ A x u v + Γ x u (A x v) - A x (Γ x u v)) ∈ L)
    (u v : E) (hv : D x v ∈ L) :
    (D x (Γ x u (A x v)) - fderiv ℝ D x u (A x v)) -
      transported D A x (D x (Γ x u v) - fderiv ℝ D x u v) ∈ L := by
  have hleft := hD.hasFDerivAt.clm_apply (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have hright := hT.hasFDerivAt.clm_apply (hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have heq : (fun y => transported D A y (D y v)) =ᶠ[𝓝 x] fun y => D y (A y v) := by
    filter_upwards [hinv] with y hy using transport_apply D A hy v
  have h := DFunLike.congr_fun ((hleft.congr_of_eventuallyEq heq).unique hright) u
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
    add_zero] at h
  have ht : fderiv ℝ (transported D A) x u (D x v) ∈ L := by
    have hd := hT.hasFDerivAt.clm_apply (hasFDerivAt_const (D x v) x)
    have hm : ∀ᶠ y in 𝓝 x, transported D A y (D x v) ∈ L := by
      filter_upwards [hL] with y hy using hy _ hv
    simpa using derivative_mem_submodule L hd hm u
  have hp := L.sub_mem (hΓ u v hv) ht
  rw [map_sub, map_add] at hp
  rw [map_sub, transport_apply D A hinv.self_of_nhds]
  convert hp using 1
  rw [← sub_eq_iff_eq_add.mpr h]
  abel

private theorem covariant_contDiffOn {s : Set E} (hs : IsOpen s)
    {Γ : E → Bilinear E E} {X Y : E → E}
    (hΓ : ContDiffOn ℝ ∞ Γ s) (hX : ContDiffOn ℝ ∞ X s) (hY : ContDiffOn ℝ ∞ Y s) :
    ContDiffOn ℝ ∞ (covariant Γ X Y) s :=
  ((hY.fderiv_of_isOpen hs (by simp)).clm_apply hX).add ((hΓ.clm_apply hX).clm_apply hY)

private theorem two_le_smooth : (2 : ℕ∞ω) ≤ ∞ := by
  change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
  exact WithTop.coe_le_coe.mpr le_top

private theorem line_curvature [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsOpen s) {φ : E → E} (hφ : ContDiffOn ℝ ∞ φ s)
    {Γ : E → Bilinear E E} {I J : E → Endomorphism E}
    (hΓ : ContDiffOn ℝ ∞ Γ s) (hI : ContDiffOn ℝ ∞ I s) (hJ : ContDiffOn ℝ ∞ J s)
    (hinv : ∀ y ∈ s, (fderiv ℝ φ y).IsInvertible)
    (htorsion : ∀ y ∈ s, ∀ u v, Γ y u v = Γ y v u)
    (hII : ∀ y ∈ s, (I y).comp (I y) = -ContinuousLinearMap.id ℝ E)
    (hJJ : ∀ y ∈ s, (J y).comp (J y) = -ContinuousLinearMap.id ℝ E)
    (hIJ : ∀ y ∈ s, (I y).comp (J y) = -(J y).comp (I y))
    (hpI : ∀ y ∈ s, IsParallel Γ (fun z => quaternionicSpan (I z) (J z)) I y)
    (hpJ : ∀ y ∈ s, IsParallel Γ (fun z => quaternionicSpan (I z) (J z)) J y)
    (L : Submodule ℝ E)
    (hLI : ∀ y ∈ s, ∀ v ∈ L, transported (fderiv ℝ φ) I y v ∈ L)
    (hLJ : ∀ y ∈ s, ∀ v ∈ L, transported (fderiv ℝ φ) J y v ∈ L)
    {x : E} (hx : x ∈ s) {u v w : E}
    (hu : fderiv ℝ φ x u ∈ L) (hv : fderiv ℝ φ x v ∈ L)
    (hw : fderiv ℝ φ x w ∈ L) :
    fderiv ℝ φ x (curvature Γ x u v w) ∈ L := by
  let D := fderiv ℝ φ
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hD : ContDiffOn ℝ ∞ D s := hφ.fderiv_of_isOpen hs (by simp)
  have hb (y : E) (hy : y ∈ s) (a b : E) (ha : D y a ∈ L) (hb : D y b ∈ L) :
      D y (Γ y a b) - fderiv ℝ D y a b ∈ L := by
    let P := L.comap (D y).toLinearMap
    let B := fun a b => D y (Γ y a b) - fderiv ℝ D y a b
    have hy' := hs.mem_nhds hy
    have hinv' : ∀ᶠ z in 𝓝 y, (D z).IsInvertible := by
      filter_upwards [hy'] with z hz using hinv z hz
    have hpres (A : E → Endomorphism E)
        (hA : ∀ z ∈ s, ∀ v ∈ L, transported D A z v ∈ L) :
        ∀ v ∈ P, A y v ∈ P := by
      intro t ht
      change D y (A y t) ∈ L
      rw [← transport_apply D A (hinv y hy) t]
      exact hA y hy _ ht
    have hcompat (A : E → Endomorphism E) (hA : ContDiffOn ℝ ∞ A s)
        (hLA : ∀ z ∈ s, ∀ v ∈ L, transported D A z v ∈ L)
        (hpA : IsParallel Γ (fun z => quaternionicSpan (I z) (J z)) A y) :
        ∀ a ∈ P, ∀ b ∈ P, B a (A y b) - transported D A y (B a b) ∈ L := by
      intro a _ b hb
      have hd := hD.contDiffAt hy'
      have hA' := hA.contDiffAt hy'
      apply difference_compatibility (hd.differentiableAt (by simp))
        (hA'.differentiableAt (by simp))
        ((transport_contDiffAt hd hA' (hinv y hy)).differentiableAt (by simp))
        hinv'
      · filter_upwards [hy'] with z hz using hLA z hz
      · intro c t ht
        have h := span_preserves P (I y) (J y) (hpres I hLI) (hpres J hLJ) _
          (hpA c) t ht
        exact h
      · exact hb
    have hsurj : Function.Surjective (D y) := by
      obtain ⟨e, he⟩ := hinv y hy
      change (↑e : Endomorphism E) = D y at he
      rw [← he]
      exact e.surjective
    have hsq (A : E → Endomorphism E)
        (hA : (A y).comp (A y) = -ContinuousLinearMap.id ℝ E) :
        ∀ t, transported D A y (transported D A y t) = -t := by
      intro t
      obtain ⟨t, rfl⟩ := hsurj t
      have he : A y (A y t) = -t := DFunLike.congr_fun hA t
      simp only [transport_apply D A (hinv y hy), he, map_neg]
    have hanti (t : E) :
        transported D I y (transported D J y t) =
          -transported D J y (transported D I y t) := by
      obtain ⟨t, rfl⟩ := hsurj t
      have he : I y (J y t) = -J y (I y t) := DFunLike.congr_fun (hIJ y hy) t
      simp only [transport_apply D I (hinv y hy), transport_apply D J (hinv y hy), he, map_neg]
    have hsym := ((hφ.contDiffAt hy').of_le two_le_smooth).isSymmSndFDerivAt (n := 2) (by simp)
    have hB : ∀ a b, B a b = B b a := by
      intro a b
      simp only [B, D, htorsion y hy a b, hsym a b]
    exact symmetric_bilinear_mem P L (I y) (J y) _ _ B hB (hpres I hLI) (hpres J hLJ)
      (hLI y hy) (hLJ y hy) (hsq I (hII y hy)) (hsq J (hJJ y hy)) hanti
      (hcompat I hI hLI (hpI y hy)) (hcompat J hJ hLJ (hpJ y hy)) ha hb
  have hcov (X Y : E → E) (hY : ContDiffOn ℝ ∞ Y s)
      (hXL : ∀ y ∈ s, D y (X y) ∈ L) (hYL : ∀ y ∈ s, D y (Y y) ∈ L) :
      ∀ y ∈ s, D y (covariant Γ X Y y) ∈ L := by
    intro y hy
    have hy' := hs.mem_nhds hy
    have hd := ((hD.contDiffAt hy').differentiableAt (by simp)).hasFDerivAt.clm_apply
      ((hY.contDiffAt hy').differentiableAt (by simp)).hasFDerivAt
    have hl : ∀ᶠ z in 𝓝 y, D z (Y z) ∈ L := by
      filter_upwards [hy'] with z hz using hYL z hz
    have h₁ := derivative_mem_submodule L hd hl (X y)
    have h₂ := hb y hy (X y) (Y y) (hXL y hy) (hYL y hy)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at h₁
    rw [covariant, map_add]
    convert L.add_mem h₁ h₂ using 1 <;> abel
  let field (a : E) (y : E) := (D y).inverse a
  have hfield (a : E) : ContDiffOn ℝ ∞ (field a) s := by
    intro y hy
    exact (((hinv y hy).contDiffAt_map_inverse.comp y
      (hD.contDiffAt (hs.mem_nhds hy))).clm_apply contDiffAt_const).contDiffWithinAt
  have hval (a : E) {y : E} (hy : y ∈ s) : D y (field a y) = a := by
    obtain ⟨e, he⟩ := hinv y hy
    change (↑e : Endomorphism E) = D y at he
    simp only [field, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply a
  have hval' (a : E) : field (D x a) x = a := by
    obtain ⟨e, he⟩ := hinv x hx
    change (↑e : Endomorphism E) = D x at he
    simp only [field, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply a
  let X := field (D x u)
  let Y := field (D x v)
  let Z := field (D x w)
  have hX : ContDiffOn ℝ ∞ X s := hfield _
  have hY : ContDiffOn ℝ ∞ Y s := hfield _
  have hZ : ContDiffOn ℝ ∞ Z s := hfield _
  have hXL : ∀ y ∈ s, D y (X y) ∈ L := fun y hy => by simpa [X, hval _ hy] using hu
  have hYL : ∀ y ∈ s, D y (Y y) ∈ L := fun y hy => by simpa [Y, hval _ hy] using hv
  have hZL : ∀ y ∈ s, D y (Z y) ∈ L := fun y hy => by simpa [Z, hval _ hy] using hw
  have hbr : ∀ y ∈ s, D y (fderiv ℝ Y y (X y) - fderiv ℝ X y (Y y)) ∈ L := by
    intro y hy
    have h := L.sub_mem (hcov X Y hY hXL hYL y hy) (hcov Y X hX hYL hXL y hy)
    rw [← map_sub] at h
    simpa only [covariant, htorsion y hy (X y) (Y y), add_sub_add_right_eq_sub] using h
  have hcurv := curvature_covariant
    ((hΓ.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp))
    ((hX.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp))
    ((hY.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp))
    ((hZ.contDiffAt (hs.mem_nhds hx)).of_le two_le_smooth)
  have h : D x (curvature Γ x (X x) (Y x) (Z x)) ∈ L := by
    rw [hcurv, map_sub, map_sub]
    exact L.sub_mem (L.sub_mem
      (hcov X _ (covariant_contDiffOn hs hΓ hY hZ) hXL (hcov Y Z hZ hYL hZL) x hx)
      (hcov Y _ (covariant_contDiffOn hs hΓ hX hZ) hYL (hcov X Z hZ hXL hZL) x hx))
      (hcov _ Z hZ hbr hZL x hx)
  simpa only [X, Y, Z, hval'] using h

private theorem quaternionic_projection [FiniteDimensional ℝ E] {n : ℕ}
    (d : E →L[ℝ] Affine n) (hd : Function.Injective d)
    (hspan : ∀ (q : ℍ[ℝ]) (u : E), ∃ v : E, d v = q • d u) :
    ∃ p : Affine n →L[ℝ] E,
      (∀ u, p (d u) = u) ∧
      (∀ (q : ℍ[ℝ]) (z : Affine n), d (p (q • z)) = q • d (p z)) := by
  classical
  let R : Submodule ℝ (Affine n) := LinearMap.range d.toLinearMap
  let W : Submodule (ℍ[ℝ]) (Affine n) :=
    { carrier := R
      zero_mem' := R.zero_mem
      add_mem' := R.add_mem
      smul_mem' := by
        rintro q _ ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := hspan q u
        exact ⟨v, hv⟩ }
  obtain ⟨T, hT⟩ := exists_isCompl W
  let proj : Affine n →ₗ[ℍ[ℝ]] Affine n := W.subtype.comp (W.projectionOnto T hT)
  have hproj (z : Affine n) : proj z ∈ R := (W.projectionOnto T hT z).property
  have hproj_d (u : E) : proj (d u) = d u := by
    change (W.projectionOnto T hT (d u) : Affine n) = d u
    rw [Submodule.projectionOnto_apply_of_mem_left hT (show d u ∈ W from ⟨u, rfl⟩)]
  let e : E ≃ₗ[ℝ] R := LinearEquiv.ofInjective d.toLinearMap hd
  let p : Affine n →L[ℝ] E :=
    (e.symm.toLinearMap.comp ((proj.restrictScalars ℝ).codRestrict R hproj)).toContinuousLinearMap
  have hp (z : Affine n) : d (p z) = proj z := by
    change ((e (e.symm (⟨proj z, hproj z⟩ : R)) : R) : Affine n) = proj z
    rw [e.apply_symm_apply]
  refine ⟨p, fun u => hd ((hp (d u)).trans (hproj_d u)), fun q z => ?_⟩
  rw [hp, hp, map_smul]

private theorem lift_quaternion_action {n : ℕ}
    {d : E →L[ℝ] Affine n} {I J : Endomorphism E}
    (h : ∀ q : ℍ[ℝ], q.re = 0 →
      ∃ A ∈ quaternionicSpan I J, ∀ u, d (A u) = q • d u)
    (L : Submodule ℝ E)
    (hI : ∀ u ∈ L, I u ∈ L) (hJ : ∀ u ∈ L, J u ∈ L) :
    ∀ (q : ℍ[ℝ]) (u : E), u ∈ L → ∃ v ∈ L, d v = q • d u := by
  intro q u hu
  let q' := q - algebraMap ℝ (ℍ[ℝ]) q.re
  have hq' : q'.re = 0 := by simp [q']
  obtain ⟨A, hA, hq⟩ := h q' hq'
  refine ⟨q.re • u + A u, L.add_mem (L.smul_mem _ hu) (span_preserves L I J hI hJ A hA u hu), ?_⟩
  rw [map_add, map_smul, hq, ← IsScalarTower.algebraMap_smul (R := ℝ) (A := ℍ[ℝ]), ← add_smul]
  congr 1
  dsimp [q']
  abel

private theorem affine_curvature [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsOpen s) {n : ℕ}
    {ψ : E → Affine n} (hψ : ContDiffOn ℝ ∞ ψ s)
    {Γ : E → Bilinear E E} {I J : E → Endomorphism E}
    (hΓ : ContDiffOn ℝ ∞ Γ s) (hI : ContDiffOn ℝ ∞ I s) (hJ : ContDiffOn ℝ ∞ J s)
    (htorsion : ∀ y ∈ s, ∀ u v, Γ y u v = Γ y v u)
    (hII : ∀ y ∈ s, (I y).comp (I y) = -ContinuousLinearMap.id ℝ E)
    (hJJ : ∀ y ∈ s, (J y).comp (J y) = -ContinuousLinearMap.id ℝ E)
    (hIJ : ∀ y ∈ s, (I y).comp (J y) = -(J y).comp (I y))
    (hpI : ∀ y ∈ s, IsParallel Γ (fun z => quaternionicSpan (I z) (J z)) I y)
    (hpJ : ∀ y ∈ s, IsParallel Γ (fun z => quaternionicSpan (I z) (J z)) J y)
    (hforward : ∀ y ∈ s, ∀ A ∈ quaternionicSpan (I y) (J y),
      ∃ q : ℍ[ℝ], ∀ u, fderiv ℝ ψ y (A u) = q • fderiv ℝ ψ y u)
    {x : E} (hx : x ∈ s) (hd : Function.Injective (fderiv ℝ ψ x))
    (hback : ∀ q : ℍ[ℝ], q.re = 0 →
      ∃ A ∈ quaternionicSpan (I x) (J x), ∀ u, fderiv ℝ ψ x (A u) = q • fderiv ℝ ψ x u)
    (L : Submodule ℝ E)
    (hLI : ∀ u ∈ L, I x u ∈ L) (hLJ : ∀ u ∈ L, J x u ∈ L)
    {u v w : E} (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L) :
    curvature Γ x u v w ∈ L := by
  let H := fderiv ℝ ψ
  have hL := lift_quaternion_action hback L hLI hLJ
  have htop := lift_quaternion_action hback ⊤ (by simp) (by simp)
  obtain ⟨p, hp, hproj⟩ := quaternionic_projection (H x) hd
    (fun q u => (htop q u (Submodule.mem_top)).imp fun _ hz => hz.2)
  let φ := fun y => p (ψ y)
  let D := fderiv ℝ φ
  have hsmooth : ContDiffOn ℝ ∞ φ s := p.contDiff.comp_contDiffOn hψ
  have hD (y : E) (hy : y ∈ s) : D y = p.comp (H y) :=
    (p.hasFDerivAt.comp y
      (((hψ.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt)).fderiv
  have hDx : D x = ContinuousLinearMap.id ℝ E := by
    rw [hD x hx]
    exact ContinuousLinearMap.ext hp
  let t := s ∩ D ⁻¹' {a : Endomorphism E | IsUnit a}
  have ht : IsOpen t :=
    (hsmooth.continuousOn_fderiv_of_isOpen hs (by simp)).isOpen_inter_preimage hs Units.isOpen
  have ht_s : t ⊆ s := Set.inter_subset_left
  have hxt : x ∈ t := ⟨hx, by change IsUnit (D x); rw [hDx]; exact isUnit_one⟩
  have hinv (y : E) (hy : y ∈ t) : (D y).IsInvertible := by
    have hy' : IsUnit (D y) := hy.2
    obtain ⟨a, ha⟩ := hy'
    rw [← ha]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := ↑a⁻¹)
    · change (↑a : Endomorphism E) * ↑a⁻¹ = 1
      simp
    · change (↑a⁻¹ : Endomorphism E) * ↑a = 1
      simp
  have hpres (A : E → Endomorphism E)
      (hA : ∀ y ∈ s, A y ∈ quaternionicSpan (I y) (J y))
      (y : E) (hy : y ∈ t) (z : E) (hz : z ∈ L) :
      transported D A y z ∈ L := by
    have hsurj : Function.Surjective (D y) := by
      obtain ⟨e, he⟩ := hinv y hy
      rw [← he]
      exact e.surjective
    obtain ⟨b, rfl⟩ := hsurj z
    rw [transport_apply D A (hinv y hy), hD y (ht_s hy)]
    obtain ⟨q, hq⟩ := hforward y (ht_s hy) _ (hA y (ht_s hy))
    change p (H y (A y b)) ∈ L
    rw [hq]
    rw [hD y (ht_s hy)] at hz
    obtain ⟨b', hb', heq⟩ := hL q (p (H y b)) hz
    have he := hd ((hproj q (H y b)).trans heq.symm)
    rwa [he]
  have hu' : D x u ∈ L := by rwa [hDx]
  have hv' : D x v ∈ L := by rwa [hDx]
  have hw' : D x w ∈ L := by rwa [hDx]
  have hc := line_curvature ht (hsmooth.mono ht_s) (hΓ.mono ht_s) (hI.mono ht_s) (hJ.mono ht_s) hinv
    (fun y hy => htorsion y (ht_s hy)) (fun y hy => hII y (ht_s hy))
    (fun y hy => hJJ y (ht_s hy)) (fun y hy => hIJ y (ht_s hy))
    (fun y hy => hpI y (ht_s hy)) (fun y hy => hpJ y (ht_s hy)) L
    (hpres I (fun _ _ => Submodule.subset_span (by simp)))
    (hpres J (fun _ _ => Submodule.subset_span (by simp))) hxt hu' hv' hw'
  change D x (curvature Γ x u v w) ∈ L at hc
  simpa [hDx] using hc

private theorem curvature_under_frame
    {Θ : E → Endomorphism E} {Γ A : E → Bilinear E E} {x : E}
    (hΘ : ContDiffAt ℝ 2 Θ x)
    (hΓ : DifferentiableAt ℝ Γ x) (hA : DifferentiableAt ℝ A x)
    (hframe : ∀ᶠ y in 𝓝 x, ∀ v,
      (Θ y).comp (Γ y v) = fderiv ℝ Θ y v + (A y v).comp (Θ y))
    (u v w : E) :
    Θ x (curvature Γ x u v w) = curvature A x u v (Θ x w) := by
  have hΘd := hΘ.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hdΘ : DifferentiableAt ℝ (fderiv ℝ Θ) x :=
    (hΘ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym := hΘ.isSymmSndFDerivAt (n := 2) (by simp)
  have hf (a b : E) : Θ x (Γ x a b) = fderiv ℝ Θ x a b + A x a (Θ x b) :=
    DFunLike.congr_fun (hframe.self_of_nhds a) b
  have hd (a b c : E) :
      Θ x (fderiv ℝ Γ x a b c) =
        fderiv ℝ (fderiv ℝ Θ) x a b c + A x b (fderiv ℝ Θ x a c) +
          fderiv ℝ A x a b (Θ x c) - fderiv ℝ Θ x a (Γ x b c) := by
    have hΓb := hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
    have hAb := hA.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
    have hΘb := hdΘ.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
    have hl := hΘd.hasFDerivAt.clm_comp hΓb
    have hr := hΘb.add (hAb.clm_comp hΘd.hasFDerivAt)
    have he : (fun y => fderiv ℝ Θ y b + (A y b).comp (Θ y)) =ᶠ[𝓝 x]
        fun y => (Θ y).comp (Γ y b) := by
      filter_upwards [hframe] with y hy using (hy b).symm
    have h := DFunLike.congr_fun (DFunLike.congr_fun ((hl.congr_of_eventuallyEq he).unique hr) a) c
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
      zero_add, add_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] at h
    rw [eq_sub_iff_add_eq]
    simpa only [add_assoc] using h
  simp only [curvature, map_add, map_sub, hd u v w, hd v u w,
    hf u (Γ x v w), hf v (Γ x u w), hf v w, hf u w, hsym u v]
  abel

private theorem parallel_under_frame
    {Θ B : E → Endomorphism E} {Γ A : E → Bilinear E E} {x : E}
    (hΘ : DifferentiableAt ℝ Θ x) (hB : DifferentiableAt ℝ B x)
    (B₀ : Endomorphism E)
    (hB₀ : ∀ᶠ y in 𝓝 x, (Θ y).comp (B y) = B₀.comp (Θ y))
    (hframe : ∀ u, (Θ x).comp (Γ x u) = fderiv ℝ Θ x u + (A x u).comp (Θ x))
    (u v : E) :
    Θ x (fderiv ℝ B x u v + Γ x u (B x v) - B x (Γ x u v)) =
      A x u (B₀ (Θ x v)) - B₀ (A x u (Θ x v)) := by
  have hb (a : E) : Θ x (B x a) = B₀ (Θ x a) := DFunLike.congr_fun hB₀.self_of_nhds a
  have hf (a : E) : Θ x (Γ x u a) = fderiv ℝ Θ x u a + A x u (Θ x a) :=
    DFunLike.congr_fun (hframe u) a
  have hl := hΘ.hasFDerivAt.clm_comp hB.hasFDerivAt
  have hr := (hasFDerivAt_const B₀ x).clm_comp hΘ.hasFDerivAt
  have he : (fun y => B₀.comp (Θ y)) =ᶠ[𝓝 x] (fun y => (Θ y).comp (B y)) := by
    filter_upwards [hB₀] with y hy using hy.symm
  have h := DFunLike.congr_fun
    (DFunLike.congr_fun ((hl.congr_of_eventuallyEq he).unique hr) u) v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero] at h
  simp only [map_sub, map_add, hf, hb]
  rw [← add_assoc, h]
  abel

section GrassmannianMatrices

open scoped Matrix Matrix.Norms.Elementwise

private abbrev GrassMatrix := Matrix (Fin 2) (Fin 4) ℝ
private abbrev GrassEnd := Matrix (Fin 4) (Fin 4) ℝ

private def grassI : GrassEnd :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private def grassJ : GrassEnd :=
  !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

private theorem grassI_sq : grassI * grassI = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, grassI, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

private theorem grassJ_sq : grassJ * grassJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, grassJ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

private theorem grass_anti : grassI * grassJ = -(grassJ * grassI) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, grassI, grassJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem grassI_skew : grassIᵀ = -grassI := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, grassI]

private theorem grassJ_skew : grassJᵀ = -grassJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, grassJ]

private theorem grass_commutator_i (a : GrassEnd) (ha : aᵀ = -a) :
    a * grassI - grassI * a =
      (-(a 0 3 + a 1 2)) • grassJ + (-a 0 2 + a 1 3) • (grassI * grassJ) := by
  have h (i j : Fin 4) : a j i = -a i j := congr_fun (congr_fun ha i) j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_two, Matrix.cons_val_three, grassI, grassJ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
    linarith [h 0 0, h 1 1, h 2 2, h 3 3, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]

private theorem grass_commutator_j (a : GrassEnd) (ha : aᵀ = -a) :
    a * grassJ - grassJ * a =
      (a 0 3 + a 1 2) • grassI + (a 0 1 + a 2 3) • (grassI * grassJ) := by
  have h (i j : Fin 4) : a j i = -a i j := congr_fun (congr_fun ha i) j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_two, Matrix.cons_val_three, grassI, grassJ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
    linarith [h 0 0, h 1 1, h 2 2, h 3 3, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]

private def grassLine : Submodule ℝ GrassMatrix where
  carrier :=
    {a | a 1 0 = -2 * a 0 1 ∧ a 1 1 = 2 * a 0 0 ∧
      a 1 2 = 2 * a 0 3 ∧ a 1 3 = -2 * a 0 2}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha₀, ha₁, ha₂, ha₃⟩ ⟨hb₀, hb₁, hb₂, hb₃⟩
    simp [Matrix.cons_val_two, Matrix.cons_val_three, ha₀, ha₁, ha₂, ha₃, hb₀, hb₁, hb₂, hb₃, mul_add, add_comm]
  smul_mem' := by
    rintro r a ⟨ha₀, ha₁, ha₂, ha₃⟩
    simp [Matrix.cons_val_two, Matrix.cons_val_three, ha₀, ha₁, ha₂, ha₃, mul_left_comm]

private theorem grassLine_i (a : GrassMatrix) (ha : a ∈ grassLine) : a * grassI ∈ grassLine := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := ha
  change (_ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _) 
  simp [Matrix.cons_val_two, Matrix.cons_val_three, grassI, Matrix.mul_apply, Fin.sum_univ_four, h₀, h₁, h₂, h₃]

private theorem grassLine_j (a : GrassMatrix) (ha : a ∈ grassLine) : a * grassJ ∈ grassLine := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := ha
  change (_ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _) 
  simp [Matrix.cons_val_two, Matrix.cons_val_three, grassJ, Matrix.mul_apply, Fin.sum_univ_four, h₀, h₁, h₂, h₃]

private def grassU : GrassMatrix := !![1, 0, 0, 0; 0, 2, 0, 0]
private def grassV : GrassMatrix := !![0, 1, 0, 0; -2, 0, 0, 0]

private theorem grassU_mem : grassU ∈ grassLine := by
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, grassU, grassLine]

private theorem grassV_mem : grassV ∈ grassLine := by
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, grassV, grassLine]

private def grassR (a b c : GrassMatrix) : GrassMatrix :=
  a * bᵀ * c - b * aᵀ * c + (c * bᵀ * a - c * aᵀ * b)

private theorem grass_obstruction : grassR grassU grassV grassU ∉ grassLine := by
  intro h
  have he : grassR grassU grassV grassU 1 0 = -2 * grassR grassU grassV grassU 0 1 := h.1
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, grassR, grassU, grassV, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_four, Fin.sum_univ_two] at he

private def grassE (ij : Fin 2 × Fin 4) : GrassMatrix :=
  fun i j => if (i, j) = ij then 1 else 0

private def grassDot (a b : GrassMatrix) : ℝ :=
  ∑ i, ∑ j, a i j * b i j

private theorem grass_scalar :
    ∑ i, ∑ j, grassDot (grassR (grassE i) (grassE j) (grassE j)) (grassE i) = 32 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.ext_iff, grassDot, grassR,
    grassE, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply]


end GrassmannianMatrices
open scoped Matrix
section
open scoped Matrix.Norms.L2Operator
open NormedSpace

private noncomputable def grassIndex : Fin 2 × Fin 4 ≃ Fin 8 := finProdFinEquiv

private noncomputable def grassEquiv : Model 2 ≃ₗ[ℝ] GrassMatrix :=
  (WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).trans
    ({ toFun := fun v i j => v (grassIndex (i, j))
       invFun := fun a k => a (grassIndex.symm k).1 (grassIndex.symm k).2
       left_inv := by
         intro v
         funext k
         change v (grassIndex (grassIndex.symm k)) = v k
         rw [Equiv.apply_symm_apply]
       right_inv := by
         intro a
         funext i j
         change a (grassIndex.symm (grassIndex (i, j))).1 (grassIndex.symm (grassIndex (i, j))).2 = _
         rw [Equiv.symm_apply_apply]
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (Fin 8 → ℝ) ≃ₗ[ℝ] GrassMatrix)
private abbrev Rot := Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ

private noncomputable def offDiagonal : (Model 2) →L[ℝ] Rot :=
  ({ toFun := fun x => Matrix.fromBlocks 0 (-(grassEquiv x)ᵀ) (grassEquiv x) 0
     map_add' := by
       intro x y
       ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, neg_add, add_comm, map_add]
     map_smul' := by
       intro r x
       ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, map_smul] } :
     (Model 2) →ₗ[ℝ] Rot).toContinuousLinearMap

private theorem offDiagonal_skew (x : (Model 2)) : (offDiagonal x)ᵀ = -offDiagonal x := by
  change (Matrix.fromBlocks 0 (-(grassEquiv x)ᵀ) (grassEquiv x) 0)ᵀ = -Matrix.fromBlocks 0 (-(grassEquiv x)ᵀ) (grassEquiv x) 0
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]

private noncomputable def rot (x : (Model 2)) : Rot := exp (offDiagonal x)

private theorem rot_smooth : ContDiff ℝ ∞ rot :=
  (show ContDiff ℝ ∞ (exp : Rot → Rot) from
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt).comp
      offDiagonal.contDiff

private theorem rot_zero : rot 0 = 1 := by simp [rot]

private theorem rot_deriv_zero : fderiv ℝ rot 0 = offDiagonal := by
  have h : HasFDerivAt exp (ContinuousLinearMap.id ℝ Rot) (offDiagonal 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have hd := (h.comp 0 offDiagonal.hasFDerivAt).fderiv
  change fderiv ℝ rot 0 = ContinuousLinearMap.id ℝ Rot ∘SL offDiagonal at hd
  exact hd.trans (ContinuousLinearMap.id_comp _)

private theorem rot_transpose_mul (x : (Model 2)) : (rot x)ᵀ * rot x = 1 := by
  rw [rot, ← Matrix.exp_transpose, offDiagonal_skew]
  calc
    _ = exp (-offDiagonal x + offDiagonal x) :=
      (Matrix.exp_add_of_commute _ _ (Commute.refl (offDiagonal x)).neg_left).symm
    _ = 1 := by rw [neg_add_cancel, exp_zero]

private theorem rot_mul_transpose (x : (Model 2)) : rot x * (rot x)ᵀ = 1 := by
  rw [rot, ← Matrix.exp_transpose, offDiagonal_skew]
  calc
    _ = exp (offDiagonal x + -offDiagonal x) :=
      (Matrix.exp_add_of_commute _ _ (Commute.refl (offDiagonal x)).neg_right).symm
    _ = 1 := by rw [add_neg_cancel, exp_zero]

private noncomputable def transposeL : Rot →L[ℝ] Rot :=
  (Matrix.transposeLinearEquiv (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap

private noncomputable def rotationForm (x : (Model 2)) : (Model 2) →L[ℝ] Rot :=
  (ContinuousLinearMap.mul ℝ Rot (rot x)ᵀ).comp (fderiv ℝ rot x)

private theorem rotationForm_apply (x u : (Model 2)) :
    rotationForm x u = (rot x)ᵀ * fderiv ℝ rot x u := rfl

private theorem rotationForm_smooth : ContDiff ℝ ∞ rotationForm := by
  exact (((ContinuousLinearMap.mul ℝ Rot).contDiff.comp
    (transposeL.contDiff.comp rot_smooth)).clm_comp (rot_smooth.fderiv_right (by simp)))

private theorem rotationForm_zero (u : (Model 2)) : rotationForm 0 u = offDiagonal u := by
  rw [rotationForm_apply, rot_zero, rot_deriv_zero, Matrix.transpose_one, one_mul]

private theorem rotationForm_skew (x u : (Model 2)) :
    (rotationForm x u)ᵀ = -(rotationForm x u) := by
  have hd := (rot_smooth.differentiable (by simp) x).hasFDerivAt
  have hdt : HasFDerivAt (fun y => (rot y)ᵀ) (transposeL.comp (fderiv ℝ rot x)) x :=
    transposeL.hasFDerivAt.comp x hd
  have h := ((hasFDerivAt_const (ContinuousLinearMap.mul ℝ Rot) x).clm_apply hdt).clm_apply hd
  have hconst : (fun _ : (Model 2) => (1 : Rot)) =ᶠ[𝓝 x] (fun y => (rot y)ᵀ * rot y) :=
    Filter.Eventually.of_forall fun y => (rot_transpose_mul y).symm
  have he := DFunLike.congr_fun ((h.congr_of_eventuallyEq hconst).unique (hasFDerivAt_const 1 x)) u
  have he' : (fderiv ℝ rot x u)ᵀ * rot x + (rot x)ᵀ * fderiv ℝ rot x u = 0 := by
    simpa [add_comm, transposeL, ContinuousLinearMap.mul_apply] using he
  rw [rotationForm_apply, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left he'

private theorem rotationForm_structure (x u v : (Model 2)) :
    fderiv ℝ rotationForm x u v - fderiv ℝ rotationForm x v u =
      rotationForm x v * rotationForm x u - rotationForm x u * rotationForm x v := by
  have hr := rot_smooth.contDiffAt (x := x)
  have hd := (hr.differentiableAt (by simp)).hasFDerivAt
  have hdt : HasFDerivAt (fun y => (rot y)ᵀ) (transposeL.comp (fderiv ℝ rot x)) x :=
    transposeL.hasFDerivAt.comp x hd
  have hsmooth : (1 : ℕ∞ω) + 1 ≤ ∞ := by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have hd₂ := ((hr.fderiv_right (m := 1) hsmooth).differentiableAt
    (by norm_num : (1 : ℕ∞ω) ≠ 0)).hasFDerivAt
  have hf (a b : (Model 2)) :
      fderiv ℝ rotationForm x a b =
        (fderiv ℝ rot x a)ᵀ * fderiv ℝ rot x b +
          (rot x)ᵀ * fderiv ℝ (fderiv ℝ rot) x a b := by
    have h := ((hasFDerivAt_const (ContinuousLinearMap.mul ℝ Rot) x).clm_apply hdt).clm_apply
      (hd₂.clm_apply (hasFDerivAt_const b x))
    have h' := (rotationForm_smooth.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const b x)
    have he := DFunLike.congr_fun (h'.unique h) a
    simpa [transposeL, rotationForm_apply, add_comm, ContinuousLinearMap.mul_apply] using he
  have hsym := hr.isSymmSndFDerivAt (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  have hprod (a b : (Model 2)) :
      (fderiv ℝ rot x a)ᵀ * fderiv ℝ rot x b = -(rotationForm x a * rotationForm x b) := by
    have hEq (c : (Model 2)) : fderiv ℝ rot x c = rot x * rotationForm x c := by
      rw [rotationForm_apply, ← mul_assoc, rot_mul_transpose, one_mul]
    rw [hEq a, hEq b, Matrix.transpose_mul]
    calc
      _ = (rotationForm x a)ᵀ * ((rot x)ᵀ * rot x) * rotationForm x b := by
        simp only [mul_assoc]
      _ = _ := by rw [rot_transpose_mul, mul_one, rotationForm_skew, neg_mul]
  have hs : fderiv ℝ (fderiv ℝ rot) x u v = fderiv ℝ (fderiv ℝ rot) x v u := hsym u v
  rw [hf u v, hf v u, hs, hprod u v, hprod v u]
  abel

private noncomputable def extract21 : Rot →L[ℝ] Model 2 :=
  (grassEquiv.symm.toLinearMap.comp
    ({ toFun := Matrix.toBlocks₂₁
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Rot →ₗ[ℝ] GrassMatrix)).toContinuousLinearMap

private noncomputable def grassFrame (x : Model 2) : Endomorphism (Model 2) :=
  extract21.comp (rotationForm x)

private theorem grassFrame_smooth : ContDiff ℝ ∞ grassFrame :=
  contDiff_const.clm_comp rotationForm_smooth

private theorem grassFrame_apply (x u : Model 2) :
    grassEquiv (grassFrame x u) = (rotationForm x u).toBlocks₂₁ := by
  change grassEquiv (grassEquiv.symm _) = _
  exact grassEquiv.apply_symm_apply _

private theorem grassFrame_zero : grassFrame 0 = ContinuousLinearMap.id ℝ (Model 2) := by
  refine ContinuousLinearMap.ext fun u => ?_
  apply grassEquiv.injective
  rw [grassFrame_apply, rotationForm_zero]
  rfl

private noncomputable def grassSpinLinear : Rot →L[ℝ] Endomorphism (Model 2) :=
  (LinearMap.mk₂ ℝ
    (fun (z : Rot) (v : Model 2) =>
      grassEquiv.symm (z.toBlocks₂₂ * grassEquiv v - grassEquiv v * z.toBlocks₁₁))
    (by
      intro z t v
      change grassEquiv.symm ((z.toBlocks₂₂ + t.toBlocks₂₂) * grassEquiv v -
        grassEquiv v * (z.toBlocks₁₁ + t.toBlocks₁₁)) = _
      rw [Matrix.add_mul, Matrix.mul_add]
      simp only [map_sub, map_add]
      abel)
    (by
      intro r z v
      change grassEquiv.symm ((r • z.toBlocks₂₂) * grassEquiv v -
        grassEquiv v * (r • z.toBlocks₁₁)) = _
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, map_smul])
    (by
      intro z u v
      simp only [map_add, Matrix.mul_add, Matrix.add_mul, map_sub]
      abel)
    (by
      intro r z v
      rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, map_smul])).toContinuousBilinearMap

private noncomputable def grassSpin (x : Model 2) : Bilinear (Model 2) (Model 2) :=
  grassSpinLinear.comp (rotationForm x)

private theorem grassSpin_smooth : ContDiff ℝ ∞ grassSpin :=
  contDiff_const.clm_comp rotationForm_smooth

private theorem grassSpin_apply (x u v : Model 2) :
    grassEquiv (grassSpin x u v) =
      (rotationForm x u).toBlocks₂₂ * grassEquiv v -
        grassEquiv v * (rotationForm x u).toBlocks₁₁ := by
  change grassEquiv (grassEquiv.symm _) = _
  exact grassEquiv.apply_symm_apply _

private theorem grassSpin_zero : grassSpin 0 = 0 := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  apply grassEquiv.injective
  rw [grassSpin_apply, rotationForm_zero]
  change (0 : Matrix (Fin 2) (Fin 2) ℝ) * _ - _ * (0 : GrassEnd) = _
  simp

private theorem grassFrame_deriv (x u v : Model 2) :
    grassEquiv (fderiv ℝ grassFrame x u v) = (fderiv ℝ rotationForm x u v).toBlocks₂₁ := by
  have hd := (rotationForm_smooth.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)
  have hf := (grassFrame_smooth.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)
  have h := DFunLike.congr_fun (hf.unique (extract21.hasFDerivAt.comp x hd)) u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero] at h
  change fderiv ℝ grassFrame x u v = grassEquiv.symm _ at h
  rw [h, grassEquiv.apply_symm_apply]
  rfl

private theorem grassSpin_deriv (x u v w : Model 2) :
    fderiv ℝ grassSpin x u v w = grassSpinLinear (fderiv ℝ rotationForm x u v) w := by
  have hd := (rotationForm_smooth.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)
  have hf := (grassSpin_smooth.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)
  have h := DFunLike.congr_fun (hf.unique (grassSpinLinear.hasFDerivAt.comp x hd)) u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero] at h
  exact DFunLike.congr_fun h w

private theorem grassFrame_torsion (x u v : Model 2) :
    fderiv ℝ grassFrame x u v + grassSpin x u (grassFrame x v) =
      fderiv ℝ grassFrame x v u + grassSpin x v (grassFrame x u) := by
  apply grassEquiv.injective
  simp only [map_add, grassFrame_deriv, grassSpin_apply, grassFrame_apply]
  let a := rotationForm x u
  let b := rotationForm x v
  have hab := congrArg Matrix.toBlocks₂₁ (rotationForm_structure x u v)
  change (fderiv ℝ rotationForm x u v).toBlocks₂₁ -
    (fderiv ℝ rotationForm x v u).toBlocks₂₁ = (b * a).toBlocks₂₁ - (a * b).toBlocks₂₁ at hab
  have hmul (r t : Rot) :
      (r * t).toBlocks₂₁ = r.toBlocks₂₁ * t.toBlocks₁₁ + r.toBlocks₂₂ * t.toBlocks₂₁ := by
    conv_lhs =>
      rw [← Matrix.fromBlocks_toBlocks r, ← Matrix.fromBlocks_toBlocks t, Matrix.fromBlocks_multiply]
    rfl
  rw [hmul, hmul] at hab
  change _ + (a.toBlocks₂₂ * b.toBlocks₂₁ - b.toBlocks₂₁ * a.toBlocks₁₁) =
    _ + (b.toBlocks₂₂ * a.toBlocks₂₁ - a.toBlocks₂₁ * b.toBlocks₁₁)
  rw [← sub_eq_zero]
  calc
    _ = ((fderiv ℝ rotationForm x u v).toBlocks₂₁ -
        (fderiv ℝ rotationForm x v u).toBlocks₂₁) -
        ((b.toBlocks₂₁ * a.toBlocks₁₁ + b.toBlocks₂₂ * a.toBlocks₂₁) -
          (a.toBlocks₂₁ * b.toBlocks₁₁ + a.toBlocks₂₂ * b.toBlocks₂₁)) := by abel
    _ = 0 := by rw [hab, sub_self]

private theorem grassSpin_curvature_zero (u v w : Model 2) :
    grassEquiv (curvature grassSpin 0 u v w) =
      grassR (grassEquiv u) (grassEquiv v) (grassEquiv w) := by
  simp only [curvature, grassSpin_zero, ContinuousLinearMap.zero_apply, add_zero, sub_zero, grassSpin_deriv]
  rw [show ∀ a b, grassSpinLinear a w - grassSpinLinear b w = grassSpinLinear (a - b) w by
    intro a b
    rw [map_sub]
    rfl]
  rw [rotationForm_structure, rotationForm_zero, rotationForm_zero]
  let a := grassEquiv u
  let b := grassEquiv v
  let c := grassEquiv w
  change grassEquiv (grassEquiv.symm _) = _
  rw [grassEquiv.apply_symm_apply]
  change
    ((Matrix.fromBlocks 0 (-bᵀ) b 0 * Matrix.fromBlocks 0 (-aᵀ) a 0 -
      Matrix.fromBlocks 0 (-aᵀ) a 0 * Matrix.fromBlocks 0 (-bᵀ) b 0 : Rot).toBlocks₂₂) * c -
    c * ((Matrix.fromBlocks 0 (-bᵀ) b 0 * Matrix.fromBlocks 0 (-aᵀ) a 0 -
      Matrix.fromBlocks 0 (-aᵀ) a 0 * Matrix.fromBlocks 0 (-bᵀ) b 0 : Rot).toBlocks₁₁) =
    grassR a b c
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  change (b * (-aᵀ) - a * (-bᵀ)) * c - c * ((-bᵀ) * a - (-aᵀ) * b) = grassR a b c
  simp only [grassR, Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private theorem grassDot_left_skew {a : Matrix (Fin 2) (Fin 2) ℝ} (ha : aᵀ = -a)
    (u v : GrassMatrix) : grassDot (a * u) v + grassDot u (a * v) = 0 := by
  change Matrix.trace ((a * u) * vᵀ) + Matrix.trace (u * (a * v)ᵀ) = 0
  simp only [Matrix.transpose_mul, ha, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm a (u * vᵀ), Matrix.mul_assoc, add_neg_cancel]

private theorem grassDot_right_skew {a : GrassEnd} (ha : aᵀ = -a)
    (u v : GrassMatrix) : grassDot (u * a) v + grassDot u (v * a) = 0 := by
  change Matrix.trace ((u * a) * vᵀ) + Matrix.trace (u * (v * a)ᵀ) = 0
  simp only [Matrix.transpose_mul, ha, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg,
    Matrix.mul_assoc, add_neg_cancel]

private theorem rotationForm_diag_skew (x u : Model 2) :
    (rotationForm x u).toBlocks₁₁ᵀ = -(rotationForm x u).toBlocks₁₁ ∧
    (rotationForm x u).toBlocks₂₂ᵀ = -(rotationForm x u).toBlocks₂₂ := by
  exact ⟨congrArg Matrix.toBlocks₁₁ (rotationForm_skew x u),
    congrArg Matrix.toBlocks₂₂ (rotationForm_skew x u)⟩

private noncomputable def grassDotL : Bilinear (Model 2) ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : Model 2 => grassDot (grassEquiv u) (grassEquiv v))
    (by
      intro u v w
      simp [grassDot, add_mul, Finset.sum_add_distrib])
    (by
      intro r u v
      simp [grassDot, mul_assoc, ← Finset.mul_sum])
    (by
      intro u v w
      simp [grassDot, mul_add, Finset.sum_add_distrib])
    (by
      intro r u v
      simp [grassDot, mul_left_comm, ← Finset.mul_sum])).toContinuousBilinearMap

private theorem grassSpin_skew (x u v w : Model 2) :
    grassDotL (grassSpin x u v) w + grassDotL v (grassSpin x u w) = 0 := by
  let a := (rotationForm x u).toBlocks₁₁
  let b := (rotationForm x u).toBlocks₂₂
  let p := grassEquiv v
  let q := grassEquiv w
  change grassDot (grassEquiv (grassSpin x u v)) q +
    grassDot p (grassEquiv (grassSpin x u w)) = 0
  simp only [grassSpin_apply]
  change grassDot (b * p - p * a) q + grassDot p (b * q - q * a) = 0
  have hleft := grassDot_left_skew (rotationForm_diag_skew x u).2 p q
  have hright := grassDot_right_skew (rotationForm_diag_skew x u).1 p q
  simp only [grassDot, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib] at *
  linarith

private noncomputable def grassRight (a : GrassEnd) : Endomorphism (Model 2) :=
  ({ toFun := fun v => grassEquiv.symm (grassEquiv v * a)
     map_add' := by simp [Matrix.add_mul]
     map_smul' := by simp [Matrix.smul_mul] } : Model 2 →ₗ[ℝ] Model 2).toContinuousLinearMap

private theorem grassRight_apply (a : GrassEnd) (v : Model 2) :
    grassEquiv (grassRight a v) = grassEquiv v * a :=
  grassEquiv.apply_symm_apply _

private theorem grassRight_add (a b : GrassEnd) :
    grassRight (a + b) = grassRight a + grassRight b := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply grassEquiv.injective
  simp [grassRight_apply, Matrix.mul_add]

private theorem grassRight_smul (r : ℝ) (a : GrassEnd) :
    grassRight (r • a) = r • grassRight a := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply grassEquiv.injective
  simp [grassRight_apply, Matrix.mul_smul]

private theorem grassRight_mul (a b : GrassEnd) :
    grassRight (a * b) = (grassRight b).comp (grassRight a) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply grassEquiv.injective
  simp [grassRight_apply, Matrix.mul_assoc]

private theorem grassRight_sq {a : GrassEnd} (ha : a * a = -1) :
    (grassRight a).comp (grassRight a) = -ContinuousLinearMap.id ℝ (Model 2) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply grassEquiv.injective
  simp [grassRight_apply, Matrix.mul_assoc, ha]

private theorem grassRight_anti :
    (grassRight grassI).comp (grassRight grassJ) = -((grassRight grassJ).comp (grassRight grassI)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply grassEquiv.injective
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, grassRight_apply,
    Matrix.mul_assoc, map_neg, grass_anti, Matrix.mul_neg, neg_neg]

private theorem grassRight_skew {a : GrassEnd} (ha : aᵀ = -a) (v w : Model 2) :
    grassDotL (grassRight a v) w + grassDotL v (grassRight a w) = 0 := by
  change grassDot (grassEquiv (grassRight a v)) (grassEquiv w) +
    grassDot (grassEquiv v) (grassEquiv (grassRight a w)) = 0
  simp only [grassRight_apply]
  exact grassDot_right_skew ha _ _

private theorem grassSpin_commutator (x u : Model 2) (a : GrassEnd) :
    (grassSpin x u).comp (grassRight a) - (grassRight a).comp (grassSpin x u) =
      grassRight ((rotationForm x u).toBlocks₁₁ * a - a * (rotationForm x u).toBlocks₁₁) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply grassEquiv.injective
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub,
    grassSpin_apply, grassRight_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

private noncomputable abbrev grassBaseI := grassRight grassI
private noncomputable abbrev grassBaseJ := grassRight grassJ

private theorem grassSpin_parallel (x u : Model 2) :
    (∀ k ∈ ({grassBaseI, grassBaseJ} : Set (Endomorphism (Model 2))),
      (grassSpin x u).comp k - k.comp (grassSpin x u) ∈ quaternionicSpan grassBaseI grassBaseJ) := by
  let a := (rotationForm x u).toBlocks₁₁
  have ha : aᵀ = -a := (rotationForm_diag_skew x u).1
  let Q := quaternionicSpan grassBaseI grassBaseJ
  have hi : grassBaseI ∈ Q := Submodule.subset_span (by simp)
  have hj : grassBaseJ ∈ Q := Submodule.subset_span (by simp)
  have hk : (grassBaseJ.comp grassBaseI) ∈ Q := by
    rw [show grassBaseJ.comp grassBaseI = -(grassBaseI.comp grassBaseJ) by
      rw [grassRight_anti, neg_neg]]
    exact Q.neg_mem (Submodule.subset_span (by simp))
  intro k hk'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk'
  rcases hk' with rfl | rfl
  · rw [grassSpin_commutator, grass_commutator_i _ ha, grassRight_add,
      grassRight_smul, grassRight_smul, grassRight_mul]
    exact Q.add_mem (Q.smul_mem _ hj) (Q.smul_mem _ hk)
  · rw [grassSpin_commutator, grass_commutator_j _ ha, grassRight_add,
      grassRight_smul, grassRight_smul, grassRight_mul]
    exact Q.add_mem (Q.smul_mem _ hi) (Q.smul_mem _ hk)

private noncomputable def grassRegular : Set (Model 2) := {x | IsUnit (grassFrame x)}

private theorem grassRegular_open : IsOpen grassRegular :=
  Units.isOpen.preimage grassFrame_smooth.continuous

private theorem grassRegular_zero : (0 : Model 2) ∈ grassRegular := by
  change IsUnit (grassFrame 0)
  rw [grassFrame_zero]
  exact isUnit_one

private theorem grassFrame_invertible {x : Model 2} (hx : x ∈ grassRegular) :
    (grassFrame x).IsInvertible := by
  obtain ⟨a, ha⟩ := (show IsUnit (grassFrame x) from hx)
  rw [← ha]
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := ↑a⁻¹)
  · change (↑a : Endomorphism (Model 2)) * ↑a⁻¹ = 1
    simp
  · change (↑a⁻¹ : Endomorphism (Model 2)) * ↑a = 1
    simp

private theorem grassFrame_cancel {x : Model 2} (hx : x ∈ grassRegular) (v : Model 2) :
    grassFrame x ((grassFrame x).inverse v) = v := by
  obtain ⟨e, he⟩ := grassFrame_invertible hx
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply v

private theorem grassFrame_injective {x : Model 2} (hx : x ∈ grassRegular) :
    Function.Injective (grassFrame x) := by
  obtain ⟨e, he⟩ := grassFrame_invertible hx
  rw [← he]
  exact e.injective

private noncomputable def grassConj (k : Endomorphism (Model 2)) (x : Model 2) :
    Endomorphism (Model 2) :=
  (grassFrame x).inverse.comp (k.comp (grassFrame x))

private theorem grassConj_smooth (k : Endomorphism (Model 2)) :
    ContDiffOn ℝ ∞ (grassConj k) grassRegular := by
  intro x hx
  exact (((grassFrame_invertible hx).contDiffAt_map_inverse.comp x grassFrame_smooth.contDiffAt).clm_comp
    (contDiffAt_const.clm_comp grassFrame_smooth.contDiffAt)).contDiffWithinAt

private theorem grassConj_apply (k : Endomorphism (Model 2)) {x : Model 2} (hx : x ∈ grassRegular)
    (v : Model 2) : grassFrame x (grassConj k x v) = k (grassFrame x v) :=
  grassFrame_cancel hx _

private noncomputable def grassConnection (x : Model 2) : Bilinear (Model 2) (Model 2) :=
  (ContinuousLinearMap.compL ℝ (Model 2) (Model 2) (Model 2) (grassFrame x).inverse).comp
    (fderiv ℝ grassFrame x +
      ((ContinuousLinearMap.compL ℝ (Model 2) (Model 2) (Model 2)).flip (grassFrame x)).comp (grassSpin x))

private theorem grassConnection_smooth : ContDiffOn ℝ ∞ grassConnection grassRegular := by
  intro x hx
  have h := grassFrame_smooth.contDiffAt (x := x)
  have hi := (grassFrame_invertible hx).contDiffAt_map_inverse.comp x h
  have hd := grassFrame_smooth.fderiv_right (n := ∞) (m := ∞) (by simp)
  have hc : ContDiffAt ℝ ∞ (fun y => ContinuousLinearMap.compL ℝ (Model 2) (Model 2)
      (Model 2) (grassFrame y).inverse) x := contDiffAt_const.clm_apply hi
  exact (hc.clm_comp (hd.contDiffAt.add
    ((contDiffAt_const.clm_apply h).clm_comp grassSpin_smooth.contDiffAt))).contDiffWithinAt

private theorem grassConnection_apply {x : Model 2} (hx : x ∈ grassRegular) (u v : Model 2) :
    grassFrame x (grassConnection x u v) =
      fderiv ℝ grassFrame x u v + grassSpin x u (grassFrame x v) :=
  grassFrame_cancel hx _

private theorem grassConnection_torsion {x : Model 2} (hx : x ∈ grassRegular) (u v : Model 2) :
    grassConnection x u v = grassConnection x v u := by
  apply grassFrame_injective hx
  rw [grassConnection_apply hx, grassConnection_apply hx, grassFrame_torsion]

private noncomputable def grassMetric (x : Model 2) : Bilinear (Model 2) ℝ :=
  ((ContinuousLinearMap.compL ℝ (Model 2) (Model 2) ℝ).flip (grassFrame x)).comp
    (grassDotL.comp (grassFrame x))

private theorem grassMetric_smooth : ContDiff ℝ ∞ grassMetric :=
  (contDiff_const.clm_apply grassFrame_smooth).clm_comp (contDiff_const.clm_comp grassFrame_smooth)

private theorem grassMetric_apply (x u v : Model 2) :
    grassMetric x u v = grassDotL (grassFrame x u) (grassFrame x v) := rfl

set_option maxHeartbeats 800000 in
private theorem grassMetric_deriv (x u v w : Model 2) :
    fderiv ℝ grassMetric x u v w =
      grassDotL (fderiv ℝ grassFrame x u v) (grassFrame x w) +
        grassDotL (grassFrame x v) (fderiv ℝ grassFrame x u w) := by
  have h := (grassFrame_smooth.differentiable (by simp) x).hasFDerivAt
  have hm := (grassMetric_smooth.differentiable (by simp) x).hasFDerivAt
  have hv := h.clm_apply (hasFDerivAt_const v x)
  have hw := h.clm_apply (hasFDerivAt_const w x)
  have hr := ((hasFDerivAt_const grassDotL x).clm_apply hv).clm_apply hw
  have hl := (hm.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have he := DFunLike.congr_fun (hl.unique hr) u
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, map_zero, add_zero, zero_add,
    add_comm] using he

private theorem grassLeviCivita {x : Model 2} (hx : x ∈ grassRegular) :
    IsLeviCivitaAt grassMetric grassConnection x := by
  intro u v w
  refine ⟨grassConnection_torsion hx u v, ?_⟩
  simp only [grassMetric_apply, grassMetric_deriv, grassConnection_apply hx,
    map_add, ContinuousLinearMap.add_apply]
  linarith [grassSpin_skew x u (grassFrame x v) (grassFrame x w)]

end


section
open TopologicalSpace
private theorem affineDomain_open {n : ℕ} (i : Fin (n + 1)) :
    IsOpen (affineDomain i) := by
  let π := Projectivization.mk' (ℍ[ℝ]) (V := Fin (n + 1) → ℍ[ℝ])
  change IsOpen[TopologicalSpace.coinduced π inferInstance] (affineDomain i)
  apply isOpen_coinduced.mpr
  have he : π ⁻¹' affineDomain i = (fun v => v.val i) ⁻¹' ({0} : Set ℍ[ℝ])ᶜ := by
    ext v
    change (π v).rep i ≠ 0 ↔ v.val i ≠ 0
    let p := π v
    have h := p.mk_rep
    change Projectivization.mk (ℍ[ℝ]) p.rep p.rep_nonzero =
      Projectivization.mk (ℍ[ℝ]) v.val v.property at h
    obtain ⟨q, hq⟩ := (Projectivization.mk_eq_mk_iff (ℍ[ℝ]) _ _ _ _).mp h
    have hq₀ : (q : ℍ[ℝ]) ≠ 0 := q.ne_zero
    have hi : (q : ℍ[ℝ]) * v.val i = p.rep i := congr_fun hq i
    change (p.rep i ≠ 0) ↔ v.val i ≠ 0
    rw [← hi, mul_ne_zero_iff]
    simp [hq₀]
  rw [he]
  exact isOpen_compl_singleton.preimage ((continuous_apply i).comp continuous_subtype_val)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private theorem global_chart_symm_deriv [IsManifold 𝓘(ℝ, E) 1 M] (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) (hc : ∀ z, chartAt E p = chartAt E z) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E p).symm : E → M) y =
      ContinuousLinearMap.id ℝ E := by
  let z := (chartAt E p).symm y
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, E)) (x := z)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E z).symm : E → M) (chartAt E z z) =
    ContinuousLinearMap.id ℝ E at h
  rw [← hc z, show chartAt E p z = y from (chartAt E p).right_inv hy] at h
  exact h

section

variable {N : Type*} [TopologicalSpace N]

private theorem global_positive
    {m : ℕ} [ChartedSpace (Model m) N] [IsManifold 𝓘(ℝ, Model m) ∞ N]
    (s : Opens (Model m))
    (inc : N → Model m)
    (he : ∀ (p z : N), chartAt (Model m) p z = inc z)
    (ht : ∀ (p : N), (chartAt (Model m) p).target = (s : Set (Model m)))
    (hc : ∀ (p z : N), chartAt (Model m) p = chartAt (Model m) z)
    (g : Model m → Bilinear (Model m) ℝ) (Γ : Model m → Bilinear (Model m) (Model m))
    (I J : Model m → Endomorphism (Model m))
    (hg : ContDiffOn ℝ ∞ g s) (hΓ : ContDiffOn ℝ ∞ Γ s)
    (hI : ContDiffOn ℝ ∞ I s) (hJ : ContDiffOn ℝ ∞ J s)
    (hlocal : ∀ y ∈ s,
      (I y).comp (I y) = -ContinuousLinearMap.id ℝ (Model m) ∧
      (J y).comp (J y) = -ContinuousLinearMap.id ℝ (Model m) ∧
      (I y).comp (J y) = -(J y).comp (I y) ∧
      (∀ A ∈ quaternionicSpan (I y) (J y), ∀ U W, g y (A U) W + g y U (A W) = 0) ∧
      IsLeviCivitaAt g Γ y ∧
      IsParallel Γ (fun z => quaternionicSpan (I z) (J z)) I y ∧
      IsParallel Γ (fun z => quaternionicSpan (I z) (J z)) J y ∧
      PositiveScalarAt g Γ y) :
    IsPositiveQuaternionKahler (g ∘ inc)
      (fun z : N => quaternionicSpan (I (inc z)) (J (inc z))) := by
  intro p
  have hp : chartAt (Model m) p p ∈ s := by
    change chartAt (Model m) p p ∈ (s : Set (Model m))
    rw [← ht p]
    exact (chartAt (Model m) p).map_source (mem_chart_source _ _)
  refine ⟨s, s.isOpen, hp, ?_, g, Γ, I, J, hg, hΓ, hI, hJ, ?_⟩
  · rw [ht p]
  dsimp only
  intro y hy
  have hy' : y ∈ (chartAt (Model m) p).target := by rwa [ht p]
  have hval : inc ((chartAt (Model m) p).symm y) = y := by
    rw [← he p, (chartAt (Model m) p).right_inv hy']
  dsimp only [Function.comp_apply]
  rw [global_chart_symm_deriv p hy' (hc p), hval]
  exact ⟨fun _ _ => rfl, rfl, hlocal y hy⟩

private theorem global_embedding_affine
    {m n : ℕ} [ChartedSpace (Model m) N] [IsManifold 𝓘(ℝ, Model m) ∞ N]
    (s : Opens (Model m)) (inc : N → Model m)
    (he : ∀ (p z : N), chartAt (Model m) p z = inc z)
    (htarget : ∀ (p : N), (chartAt (Model m) p).target = (s : Set (Model m)))
    (hc : ∀ (p z : N), chartAt (Model m) p = chartAt (Model m) z)
    (I J : Model m → Endomorphism (Model m))
    {f : N → QuaternionicProjective n}
    (hf : IsQuaternionicEmbedding (fun x => quaternionicSpan (I (inc x)) (J (inc x))) f)
    (x : N) :
    ∃ (t : Set (Model m)) (ψ : Model m → Affine n), IsOpen t ∧ (inc x) ∈ t ∧
      t ⊆ s ∧ ContDiffOn ℝ ∞ ψ t ∧
      Function.Injective (fderiv ℝ ψ (inc x)) ∧
      (∀ y ∈ t, ∀ A ∈ quaternionicSpan (I y) (J y),
        ∃ q : ℍ[ℝ], ∀ u, fderiv ℝ ψ y (A u) = q • fderiv ℝ ψ y u) ∧
      (∀ q : ℍ[ℝ], q.re = 0 → ∃ A ∈ quaternionicSpan (I (inc x)) (J (inc x)),
        ∀ u, fderiv ℝ ψ (inc x) (A u) = q • fderiv ℝ ψ (inc x) u) := by
  have hi : ∃ i, (f x).rep i ≠ 0 := by
    by_contra! hi
    exact (f x).rep_nonzero (funext hi)
  obtain ⟨i, hi⟩ := hi
  let e := chartAt (Model m) x
  let U := f ⁻¹' affineDomain i
  have hU : IsOpen U := (affineDomain_open i).preimage hf.1.continuous
  let t := e.target ∩ e.symm ⁻¹' U
  let ψ := (affineCoordinates i ∘ f) ∘ (e.symm : Model m → N)
  have ht : IsOpen t := e.symm.continuousOn.isOpen_inter_preimage e.open_target hU
  have hts (y : Model m) (hy : y ∈ t) : y ∈ s := by
    have hye := hy.1
    rwa [htarget x] at hye
  have hxt : (inc x) ∈ t := by
    have hxe : (inc x) ∈ e.target := by rw [← he x]; exact e.map_source (mem_chart_source _ _)
    refine ⟨hxe, ?_⟩
    have h := e.left_inv (mem_chart_source _ _)
    rw [he x] at h
    change f (e.symm (inc x)) ∈ affineDomain i
    rw [h]
    exact hi
  have hg := (hf.2 i).1
  have he' : ContMDiffOn 𝓘(ℝ, Model m) 𝓘(ℝ, Model m) ∞ (e.symm : Model m → N) t :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Model m)) (x := x)).mono Set.inter_subset_left
  have hm : Set.MapsTo e.symm t U := fun _ hy => hy.2
  have hψ : ContDiffOn ℝ ∞ ψ t := contMDiffOn_iff_contDiffOn.mp (hg.comp he' hm)
  have hd (y : Model m) (hy : y ∈ t) : fderiv ℝ ψ y =
      mfderivWithin 𝓘(ℝ, Model m) 𝓘(ℝ, Affine n) (affineCoordinates i ∘ f) U (e.symm y) := by
    have hchain := mfderivWithin_comp y (hg.mdifferentiableOn (by simp) _ (hm hy))
      (he'.mdifferentiableOn (by simp) _ hy) hm (ht.uniqueMDiffOn _ hy)
    change mfderivWithin 𝓘(ℝ, Model m) 𝓘(ℝ, Affine n) ψ t y = _ at hchain
    rw [mfderivWithin_of_isOpen ht hy, mfderiv_eq_fderiv] at hchain
    have he'' : mfderivWithin 𝓘(ℝ, Model m) 𝓘(ℝ, Model m) (e.symm : Model m → N) t y =
        ContinuousLinearMap.id ℝ (Model m) := by
      rw [mfderivWithin_of_isOpen ht hy]
      exact global_chart_symm_deriv x hy.1 (hc x)
    rw [he''] at hchain
    exact hchain.trans (ContinuousLinearMap.comp_id _)
  have hpin (y : Model m) (hy : y ∈ t) := (hf.2 i).2 (e.symm y) (hm hy)
  have hq (y : Model m) (hy : y ∈ t) : inc (e.symm y) = y := (he x _).symm.trans (e.right_inv hy.1)
  refine ⟨t, ψ, ht, hxt, hts, hψ, ?_, ?_, ?_⟩
  · rw [hd _ hxt]
    exact (hpin _ hxt).1
  · intro y hy A hA
    let D := fderiv ℝ ψ y
    have hs := (hpin _ hy).2
    rw [← hd _ hy] at hs
    simp only [hq _ hy] at hs
    have hwith : D.comp A ∈ {F : Model m →L[ℝ] Affine n |
        ∃ q : ℍ[ℝ], q.re = 0 ∧ ∀ u j, F u j = q * D u j} := by
      rw [← hs]
      exact ⟨A, hA, rfl⟩
    obtain ⟨q, _, hq⟩ := hwith
    exact ⟨q, fun u => funext (hq u)⟩
  · intro q hq₀
    let D := fderiv ℝ ψ (inc x)
    let L : Affine n →L[ℝ] Affine n :=
      ({ toFun := fun z => q • z
         map_add' := fun a b => smul_add q a b
         map_smul' := fun r a => by simp [smul_comm q r a] } :
        Affine n →ₗ[ℝ] Affine n).toContinuousLinearMap
    have hs := (hpin _ hxt).2
    rw [← hd _ hxt] at hs
    simp only [hq _ hxt] at hs
    have hwith : L.comp D ∈ {F | ∃ A ∈ quaternionicSpan (I (inc x)) (J (inc x)), F = D.comp A} := by
      rw [hs]
      exact ⟨q, hq₀, fun _ _ => rfl⟩
    obtain ⟨A, hA, he⟩ := hwith
    exact ⟨A, hA, fun u => (DFunLike.congr_fun he u).symm⟩

end


end
open TopologicalSpace
universe u

private abbrev liftedInc {m : ℕ} {s : Opens (Model m)} (p : ULift.{u} s) : Model m :=
  p.down.val

private theorem liftedInc_open {m : ℕ} (s : Opens (Model m)) :
    Topology.IsOpenEmbedding (liftedInc : ULift.{u} s → Model m) :=
  s.isOpen.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding

private instance liftedSecondCountable {m : ℕ} (s : Opens (Model m)) :
    SecondCountableTopology (ULift.{u} s) :=
  (liftedInc_open s).isEmbedding.secondCountableTopology

private noncomputable instance liftedChartedSpace {m : ℕ} (s : Opens (Model m)) [Nonempty s] :
    ChartedSpace (Model m) (ULift.{u} s) :=
  (liftedInc_open s).singletonChartedSpace

private instance liftedManifold {m : ℕ} (s : Opens (Model m)) [Nonempty s] :
    IsManifold 𝓘(ℝ, Model m) ∞ (ULift.{u} s) :=
  (liftedInc_open s).isManifold_singleton

private theorem lifted_chart_apply {m : ℕ} (s : Opens (Model m)) [Nonempty s] (p z : ULift.{u} s) :
    chartAt (Model m) p z = liftedInc z := by
  rfl

private theorem lifted_chart_const {m : ℕ} (s : Opens (Model m)) [Nonempty s] (p z : ULift.{u} s) :
    chartAt (Model m) p = chartAt (Model m) z := by
  rfl

private theorem lifted_chart_target {m : ℕ} (s : Opens (Model m)) [Nonempty s] (p : ULift.{u} s) :
    (chartAt (Model m) p).target = (s : Set (Model m)) := by
  ext y
  constructor
  · intro hy
    have h := (chartAt (Model m) p).right_inv hy
    rw [lifted_chart_apply] at h
    exact h ▸ ((chartAt (Model m) p).symm y).down.property
  · intro hy
    let z : ULift.{u} s := ⟨⟨y, hy⟩⟩
    have hz : z ∈ (chartAt (Model m) p).source := by
      rw [lifted_chart_const s p z]
      exact mem_chart_source _ _
    have h := (chartAt (Model m) p).map_source hz
    rwa [lifted_chart_apply] at h

private noncomputable abbrev grassQ (x : Model 2) :=
  quaternionicSpan (grassConj grassBaseI x) (grassConj grassBaseJ x)

private theorem grassConj_comp {x : Model 2} (hx : x ∈ grassRegular)
    (a b : Endomorphism (Model 2)) :
    grassConj (a.comp b) x = (grassConj a x).comp (grassConj b x) := by
  refine ContinuousLinearMap.ext fun v => grassFrame_injective hx ?_
  simp only [ContinuousLinearMap.comp_apply, grassConj_apply _ hx]

private theorem grassConj_span {x : Model 2} (hx : x ∈ grassRegular)
    {B : Endomorphism (Model 2)} (hB : B ∈ quaternionicSpan grassBaseI grassBaseJ) :
    grassConj B x ∈ grassQ x := by
  induction hB using Submodule.span_induction with
  | mem A hA =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · rw [grassConj_comp hx]
      exact Submodule.subset_span (by simp)
  | zero =>
    simpa [grassConj] using (grassQ x).zero_mem
  | add A B _ _ ha hb =>
    have he : grassConj (A + B) x = grassConj A x + grassConj B x := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [grassConj, map_add]
    rw [he]
    exact (grassQ x).add_mem ha hb
  | smul r A _ ha =>
    have he : grassConj (r • A) x = r • grassConj A x := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [grassConj, map_smul]
    rw [he]
    exact (grassQ x).smul_mem r ha

private theorem grassStructure_sq {x : Model 2} (hx : x ∈ grassRegular)
    (k : Endomorphism (Model 2)) (hk : k.comp k = -ContinuousLinearMap.id ℝ (Model 2)) :
    (grassConj k x).comp (grassConj k x) = -ContinuousLinearMap.id ℝ (Model 2) := by
  refine ContinuousLinearMap.ext fun v => grassFrame_injective hx ?_
  simp only [ContinuousLinearMap.comp_apply, grassConj_apply _ hx, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply, map_neg]
  exact DFunLike.congr_fun hk _

private theorem grassStructure_anti {x : Model 2} (hx : x ∈ grassRegular) :
    (grassConj grassBaseI x).comp (grassConj grassBaseJ x) =
      -((grassConj grassBaseJ x).comp (grassConj grassBaseI x)) := by
  refine ContinuousLinearMap.ext fun v => grassFrame_injective hx ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    map_neg, grassConj_apply _ hx]
  exact DFunLike.congr_fun grassRight_anti _

private theorem grassStructure_skew {x : Model 2} (hx : x ∈ grassRegular)
    (A : Endomorphism (Model 2)) (hA : A ∈ grassQ x) (v w : Model 2) :
    grassMetric x (A v) w + grassMetric x v (A w) = 0 := by
  have hi (v w : Model 2) :
      grassMetric x (grassConj grassBaseI x v) w +
        grassMetric x v (grassConj grassBaseI x w) = 0 := by
    simp only [grassMetric_apply, grassConj_apply _ hx]
    exact grassRight_skew grassI_skew _ _
  have hj (v w : Model 2) :
      grassMetric x (grassConj grassBaseJ x v) w +
        grassMetric x v (grassConj grassBaseJ x w) = 0 := by
    simp only [grassMetric_apply, grassConj_apply _ hx]
    exact grassRight_skew grassJ_skew _ _
  induction hA using Submodule.span_induction with
  | mem A hA =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact hi v w
    · exact hj v w
    · let I := grassConj grassBaseI x
      let J := grassConj grassBaseJ x
      have hanti : I (J w) = -J (I w) := DFunLike.congr_fun (grassStructure_anti hx) w
      change grassMetric x (I (J v)) w + grassMetric x v (I (J w)) = 0
      rw [hanti, map_neg]
      linarith [hi (J v) w, hj v (I w)]
  | zero => simp
  | add A B _ _ ha hb =>
    simp only [ContinuousLinearMap.add_apply, map_add]
    linarith
  | smul r A _ ha =>
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [← mul_add, ha, mul_zero]

private theorem grassConnection_frame {x : Model 2} (hx : x ∈ grassRegular) :
    ∀ u, (grassFrame x).comp (grassConnection x u) =
      fderiv ℝ grassFrame x u + (grassSpin x u).comp (grassFrame x) :=
  fun u => ContinuousLinearMap.ext (grassConnection_apply hx u)

set_option maxHeartbeats 800000 in
private theorem grassStructure_parallel {x : Model 2} (hx : x ∈ grassRegular)
    (k : Endomorphism (Model 2)) (hk : k ∈ ({grassBaseI, grassBaseJ} : Set (Endomorphism (Model 2)))) :
    IsParallel grassConnection grassQ (grassConj k) x := by
  intro u
  have hn := grassRegular_open.mem_nhds hx
  have hconj : ∀ᶠ y in 𝓝 x, (grassFrame y).comp (grassConj k y) = k.comp (grassFrame y) := by
    filter_upwards [hn] with y hy
    apply ContinuousLinearMap.ext
    intro v
    change grassFrame y (grassConj k y v) = k (grassFrame y v)
    exact grassConj_apply k hy v
  have hp := parallel_under_frame (Θ := grassFrame) (B := grassConj k)
    (Γ := grassConnection) (A := grassSpin) (grassFrame_smooth.differentiable (by simp) x)
    (((grassConj_smooth k).contDiffAt hn).differentiableAt (by simp)) k hconj
    (grassConnection_frame hx) u
  have he : fderiv ℝ (grassConj k) x u + (grassConnection x u).comp (grassConj k x) -
      (grassConj k x).comp (grassConnection x u) =
      grassConj ((grassSpin x u).comp k - k.comp (grassSpin x u)) x := by
    refine ContinuousLinearMap.ext fun v => grassFrame_injective hx ?_
    refine (hp v).trans ?_
    rw [grassConj_apply _ hx]
    rfl
  rw [he]
  exact grassConj_span hx (grassSpin_parallel x u k hk)

private theorem grassCurvature_zero (u v w : Model 2) :
    grassEquiv (curvature grassConnection 0 u v w) =
      grassR (grassEquiv u) (grassEquiv v) (grassEquiv w) := by
  have hn := grassRegular_open.mem_nhds grassRegular_zero
  have hframe : ∀ᶠ y in 𝓝 (0 : Model 2), ∀ u,
      (grassFrame y).comp (grassConnection y u) =
        fderiv ℝ grassFrame y u + (grassSpin y u).comp (grassFrame y) := by
    filter_upwards [hn] with y hy using grassConnection_frame hy
  have h := curvature_under_frame (grassFrame_smooth.contDiffAt.of_le two_le_smooth)
    ((grassConnection_smooth.contDiffAt hn).differentiableAt (by simp))
    (grassSpin_smooth.differentiable (by simp) 0) hframe u v w
  simpa only [grassFrame_zero, ContinuousLinearMap.id_apply] using
    (congrArg grassEquiv h).trans (by
      rw [grassFrame_zero, ContinuousLinearMap.id_apply]
      exact grassSpin_curvature_zero u v w)

private noncomputable def grassFlatBasis : Module.Basis (Fin 8) ℝ (Model 2) :=
  (Pi.basisFun ℝ (Fin 8)).map (WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).symm

private theorem grassFlatBasis_apply (i : Fin 8) :
    grassEquiv (grassFlatBasis i) = grassE (grassIndex.symm i) := by
  ext r c
  change (((WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)) (grassFlatBasis i)) (grassIndex (r, c))) = _
  rw [grassFlatBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  by_cases h : (r, c) = grassIndex.symm i
  · have h' := congrArg grassIndex h
    rw [Equiv.apply_symm_apply] at h'
    simp [grassE, h, h']
  · have h' : grassIndex (r, c) ≠ i := fun he => h (grassIndex.eq_symm_apply.mpr he)
    simp [grassE, h, h']

private theorem grassDotL_basis (i j : Fin 8) :
    grassDotL (grassFlatBasis i) (grassFlatBasis j) = if i = j then 1 else 0 := by
  classical
  change grassDot (grassEquiv (grassFlatBasis i)) (grassEquiv (grassFlatBasis j)) = _
  simp only [grassFlatBasis_apply, grassDot]
  let g (p : Fin 2 × Fin 4) :=
    grassE (grassIndex.symm i) p.1 p.2 * grassE (grassIndex.symm j) p.1 p.2
  change (∑ a : Fin 2, ∑ b : Fin 4, g (a, b)) = _
  rw [← Fintype.sum_prod_type g]
  change (∑ p : Fin 2 × Fin 4, (if p = grassIndex.symm i then (1 : ℝ) else 0) *
    (if p = grassIndex.symm j then 1 else 0)) = _
  calc
    _ = ∑ p : Fin 2 × Fin 4, if p = grassIndex.symm i then (if i = j then (1 : ℝ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p = grassIndex.symm i
      · subst p
        simp [grassIndex.symm.injective.eq_iff]
      · simp [hp]
    _ = _ := by simp

private noncomputable def grassMovingBasis (i : Fin 8) (x : Model 2) : Model 2 :=
  (grassFrame x).inverse (grassFlatBasis i)

private noncomputable def grassScalar (x : Model 2) : ℝ :=
  ∑ i, ∑ j, grassMetric x (curvature grassConnection x
    (grassMovingBasis i x) (grassMovingBasis j x) (grassMovingBasis j x)) (grassMovingBasis i x)

private theorem grassMovingBasis_zero (i : Fin 8) : grassMovingBasis i 0 = grassFlatBasis i := by
  apply grassFrame_injective grassRegular_zero
  rw [grassMovingBasis, grassFrame_cancel grassRegular_zero, grassFrame_zero]
  rfl

private theorem grassScalar_zero : grassScalar 0 = 32 := by
  simp only [grassScalar, grassMovingBasis_zero, grassMetric_apply, grassFrame_zero,
    ContinuousLinearMap.id_apply]
  change ∑ i : Fin 8, ∑ j : Fin 8, grassDot
    (grassEquiv (curvature grassConnection 0 (grassFlatBasis i) (grassFlatBasis j) (grassFlatBasis j)))
    (grassEquiv (grassFlatBasis i)) = 32
  simp only [grassCurvature_zero, grassFlatBasis_apply]
  let r (a b : Fin 2 × Fin 4) := grassDot (grassR (grassE a) (grassE b) (grassE b)) (grassE a)
  change (∑ i : Fin 8, ∑ j : Fin 8, r (grassIndex.symm i) (grassIndex.symm j)) = 32
  calc
    _ = ∑ i : Fin 8, ∑ j : Fin 2 × Fin 4, r (grassIndex.symm i) j :=
      Finset.sum_congr rfl fun i _ => grassIndex.symm.sum_comp (r (grassIndex.symm i))
    _ = ∑ i : Fin 2 × Fin 4, ∑ j : Fin 2 × Fin 4, r i j :=
      grassIndex.symm.sum_comp (fun i => ∑ j, r i j)
    _ = 32 := grass_scalar

private theorem grassScalar_continuous : ContinuousOn grassScalar grassRegular := by
  intro x hx
  have hn := grassRegular_open.mem_nhds hx
  have hΓ := grassConnection_smooth.contDiffAt hn
  have hΓ' : ContinuousAt (fderiv ℝ grassConnection) x :=
    (hΓ.fderiv_right (m := 1) two_le_smooth).continuousAt
  have hi : ContDiffAt ℝ ∞ (fun y => (grassFrame y).inverse) x :=
    (grassFrame_invertible hx).contDiffAt_map_inverse.comp x grassFrame_smooth.contDiffAt
  have hb (i : Fin 8) : ContinuousAt (grassMovingBasis i) x :=
    hi.continuousAt.clm_apply continuousAt_const
  apply ContinuousAt.continuousWithinAt
  unfold grassScalar
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have ht (i j k : Fin 8) : ContinuousAt
      (fun y => fderiv ℝ grassConnection y (grassMovingBasis i y)
        (grassMovingBasis j y) (grassMovingBasis k y)) x :=
    ((hΓ'.clm_apply (hb i)).clm_apply (hb j)).clm_apply (hb k)
  have hc (i j : Fin 8) :
      ContinuousAt (fun y => grassConnection y (grassMovingBasis i y) (grassMovingBasis j y)) x :=
    (hΓ.continuousAt.clm_apply (hb i)).clm_apply (hb j)
  have hcc (i j k : Fin 8) : ContinuousAt (fun y => grassConnection y (grassMovingBasis i y)
      (grassConnection y (grassMovingBasis j y) (grassMovingBasis k y))) x :=
    (hΓ.continuousAt.clm_apply (hb i)).clm_apply (hc j k)
  exact (grassMetric_smooth.continuous.continuousAt.clm_apply
    (((ht i j j).sub (ht j i j)).add (hcc i j j) |>.sub (hcc j i j))).clm_apply (hb i)

private noncomputable def grassOpens : Opens (Model 2) :=
  ⟨grassRegular ∩ grassScalar ⁻¹' Set.Ioi 0,
    grassScalar_continuous.isOpen_inter_preimage grassRegular_open isOpen_Ioi⟩

private theorem grassOpens_zero : (0 : Model 2) ∈ grassOpens := by
  refine ⟨grassRegular_zero, ?_⟩
  change 0 < grassScalar 0
  rw [grassScalar_zero]
  norm_num

private instance grassOpens_nonempty : Nonempty grassOpens :=
  ⟨⟨0, grassOpens_zero⟩⟩

private theorem grassPositiveScalar {x : Model 2} (hx : x ∈ grassOpens) :
    PositiveScalarAt grassMetric grassConnection x := by
  obtain ⟨e, he⟩ := grassFrame_invertible hx.1
  let b := grassFlatBasis.map e.symm.toLinearEquiv
  have hb (i : Fin 8) : b i = grassMovingBasis i x := by
    rw [grassMovingBasis, ← he, ContinuousLinearMap.inverse_equiv]
    rfl
  refine ⟨b, ?_, ?_⟩
  · intro i j
    rw [grassMetric_apply, hb, hb, grassMovingBasis, grassMovingBasis,
      grassFrame_cancel hx.1, grassFrame_cancel hx.1]
    exact grassDotL_basis i j
  · simp only [hb]
    exact hx.2

private theorem grassManifold_positive :
    IsPositiveQuaternionKahler (fun z : ULift.{u} grassOpens => grassMetric z.down.val)
      (fun z => grassQ z.down.val) := by
  have hs : (grassOpens : Set (Model 2)) ⊆ grassRegular := Set.inter_subset_left
  apply global_positive grassOpens liftedInc (lifted_chart_apply grassOpens)
    (lifted_chart_target grassOpens) (lifted_chart_const grassOpens)
    grassMetric grassConnection (grassConj grassBaseI) (grassConj grassBaseJ)
    grassMetric_smooth.contDiffOn (grassConnection_smooth.mono hs)
    ((grassConj_smooth _).mono hs) ((grassConj_smooth _).mono hs)
  intro x hx
  exact ⟨grassStructure_sq (hs hx) grassBaseI (grassRight_sq grassI_sq),
    grassStructure_sq (hs hx) grassBaseJ (grassRight_sq grassJ_sq),
    grassStructure_anti (hs hx), grassStructure_skew (hs hx), grassLeviCivita (hs hx),
    grassStructure_parallel (hs hx) grassBaseI (by simp),
    grassStructure_parallel (hs hx) grassBaseJ (by simp), grassPositiveScalar hx⟩

private theorem grass_no_embedding {n : ℕ} {f : ULift.{u} grassOpens → QuaternionicProjective n}
    (hf : IsQuaternionicEmbedding (fun z => grassQ z.down.val) f) : False := by
  let p : ULift.{u} grassOpens := ⟨⟨0, grassOpens_zero⟩⟩
  obtain ⟨t, ψ, ht, hp, hts, hψ, hd, hfwd, hbwd⟩ :=
    global_embedding_affine grassOpens liftedInc (lifted_chart_apply grassOpens)
      (lifted_chart_target grassOpens) (lifted_chart_const grassOpens)
      (grassConj grassBaseI) (grassConj grassBaseJ) hf p
  let L := grassLine.comap grassEquiv.toLinearMap
  have hr : t ⊆ grassRegular := fun _ hy => (hts hy).1
  have hLI (a : GrassEnd) {u : Model 2}
      (ha : ∀ w ∈ grassLine, w * a ∈ grassLine) (hu : u ∈ L) :
      grassConj (grassRight a) 0 u ∈ L := by
    have he := grassConj_apply (grassRight a) grassRegular_zero u
    simp only [grassFrame_zero, ContinuousLinearMap.id_apply] at he
    change grassEquiv (grassConj (grassRight a) 0 u) ∈ grassLine
    rw [he, grassRight_apply]
    exact ha _ hu
  let U := grassEquiv.symm grassU
  let V := grassEquiv.symm grassV
  have hU : U ∈ L := by
    change grassEquiv (grassEquiv.symm grassU) ∈ grassLine
    simpa only [LinearEquiv.apply_symm_apply] using grassU_mem
  have hV : V ∈ L := by
    change grassEquiv (grassEquiv.symm grassV) ∈ grassLine
    simpa only [LinearEquiv.apply_symm_apply] using grassV_mem
  have h := affine_curvature ht hψ (grassConnection_smooth.mono hr)
    ((grassConj_smooth grassBaseI).mono hr) ((grassConj_smooth grassBaseJ).mono hr)
    (fun _ hy => grassConnection_torsion (hr hy))
    (fun _ hy => grassStructure_sq (hr hy) grassBaseI (grassRight_sq grassI_sq))
    (fun _ hy => grassStructure_sq (hr hy) grassBaseJ (grassRight_sq grassJ_sq))
    (fun _ hy => grassStructure_anti (hr hy))
    (fun _ hy => grassStructure_parallel (hr hy) grassBaseI (by simp))
    (fun _ hy => grassStructure_parallel (hr hy) grassBaseJ (by simp))
    hfwd hp hd hbwd L (fun _ => hLI grassI grassLine_i) (fun _ => hLI grassJ grassLine_j) hU hV hU
  change grassEquiv (curvature grassConnection 0 U V U) ∈ grassLine at h
  rw [grassCurvature_zero] at h
  exact grass_obstruction (by simpa only [U, V, LinearEquiv.apply_symm_apply] using h)

end Mo277999
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277999.main) := by
  intro h
  obtain ⟨n, f, hf⟩ := h 2 le_rfl (ULift OMA.Mo277999.grassOpens) _ _ OMA.Mo277999.grassManifold_positive
  exact OMA.Mo277999.grass_no_embedding hf
