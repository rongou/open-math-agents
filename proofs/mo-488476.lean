import OMAStatements.S_mo_488476

open scoped BigOperators ContDiff
open MeasureTheory

namespace OMA.S_mo_488476

variable {n : ℕ}

local instance : (phaseVolume n).IsAddHaarMeasure := by unfold phaseVolume; infer_instance

private theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

private theorem diffD {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (D f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private theorem jets {ψ : Phase n → Phase n} (hψ : ContDiff ℝ 2 ψ)
    {u : Phase n → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ) (z v w : Phase n) :
    D (fun p => c * u (ψ p)) z v = c * D u (ψ z) (D ψ z v) ∧
    D₂ (fun p => c * u (ψ p)) z v w =
      c * (D₂ u (ψ z) (D ψ z v) (D ψ z w) + D u (ψ z) (D₂ ψ z v w)) := by
  have hD (p : Phase n) : D (fun q => c * u (ψ q)) p =
      c • (D u (ψ p)).comp (D ψ p) :=
    (((hu.differentiable (by norm_num) (ψ p)).hasFDerivAt.comp p
      (hψ.differentiable (by norm_num) p).hasFDerivAt).const_smul c).fderiv
  constructor
  · rw [hD]
    rfl
  · have hleft := (diffD hu (ψ z)).hasFDerivAt.comp z
        (hψ.differentiable (by norm_num) z).hasFDerivAt
    have hright := (diffD hψ z).hasFDerivAt
    have h := (hleft.clm_comp hright).const_smul c
    rw [show D₂ (fun q => c * u (ψ q)) = D (fun p => c •
      (D u (ψ p)).comp (D ψ p)) from congrArg D (funext hD)]
    exact (DFunLike.congr_fun (DFunLike.congr_fun h.fderiv v) w).trans
      (by simp [D, D₂, add_comm]; ring)

private theorem heat_chain {ψ : Phase n → Phase n} (hψ : ContDiff ℝ 2 ψ)
    {u : Phase n → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ) (z : Phase n) :
    heat (fun p => c * u (ψ p)) z = c *
      (D u (ψ z) (heat ψ z) - ∑ i : Fin n, D₂ u (ψ z) (D ψ z (e i)) (D ψ z (e i))) := by
  unfold heat
  rw [(jets hψ hu c z et et).1]
  simp only [fun i => (jets hψ hu c z (e i) (e i)).2, ← Finset.mul_sum,
    Finset.sum_add_distrib, map_sub, map_sum]
  ring

private noncomputable def energy (a : Space n →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin n, (a (e i).1)^2

private noncomputable def phaseLinear (a : Space n →L[ℝ] ℝ) (r : ℝ) :
    Phase n →L[ℝ] ℝ :=
  r • a.comp (ContinuousLinearMap.fst ℝ _ _) +
    (r^2 * energy a) • ContinuousLinearMap.snd ℝ _ _

private theorem phaseLinear_apply (a : Space n →L[ℝ] ℝ) (r : ℝ) (z : Phase n) :
    phaseLinear a r z = r * a z.1 + r^2 * energy a * z.2 := rfl

private theorem expD (L : Phase n →L[ℝ] ℝ) (z : Phase n) :
    D (fun p => Real.exp (L p)) z = Real.exp (L z) • L :=
  L.hasFDerivAt.exp.fderiv

private theorem expD₂ (L : Phase n →L[ℝ] ℝ) (z v w : Phase n) :
    D₂ (fun p => Real.exp (L p)) z v w = Real.exp (L z) * (L v * L w) := by
  change D (D (fun p => Real.exp (L p))) z v w = _
  rw [show D (fun p => Real.exp (L p)) = _ from funext (expD L)]
  have h := (L.hasFDerivAt.exp.smul (hasFDerivAt_const L z)).fderiv
  exact (DFunLike.congr_fun (DFunLike.congr_fun h v) w).trans (by simp; ring)

private theorem expCaloric (a : Space n →L[ℝ] ℝ) (r : ℝ) (z : Phase n) :
    heat (fun p => Real.exp (phaseLinear a r p)) z = 0 := by
  simp only [heat, expD, expD₂, ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have h : phaseLinear a r (et : Phase n) =
      ∑ i : Fin n, phaseLinear a r (e i) * phaseLinear a r (e i) := by
    simp only [phaseLinear_apply, et, e, map_zero, mul_zero, zero_add, mul_one, add_zero, energy]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h, sub_self]

/-- A one-variable polynomial is recovered by testing four nonzero scalings of a heat exponential. -/
private theorem coefficients (a b d f g : ℝ)
    (h : ∀ r : ℝ, r * a + r^2 * b = r^2 * d + r^3 * f + r^4 * g) :
    a = 0 ∧ b = d ∧ g = 0 := by
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  have h₄ := h (-2)
  norm_num at h₁ h₂ h₃ h₄
  exact ⟨by linarith, by linarith, by linarith⟩

private noncomputable def coord (j : Fin n) : Space n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j

private theorem energy_coord (j : Fin n) : energy (coord j) = 1 := by
  simp [energy, coord, e, Pi.single_apply]

private theorem sum_sq_add {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    (∑ i, (x i + y i)^2) = (∑ i, (x i)^2) + (∑ i, (y i)^2) +
      2 * ∑ i, x i * y i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem exponential_test {ψ : Phase n → Phase n} (hψ : ContDiff ℝ 2 ψ)
    {c : ℝ} (hc : c ≠ 0) (hp : ∀ u : Phase n → ℝ, ContDiff ℝ 2 u →
    (∀ z, heat u z = 0) → ∀ z, heat (fun p => c * u (ψ p)) z = 0)
    (z : Phase n) (a : Space n →L[ℝ] ℝ) :
    a (heat ψ z).1 = 0 ∧
    energy a * (heat ψ z).2 = ∑ i : Fin n, (a (D ψ z (e i)).1)^2 ∧
    (∑ i : Fin n, (energy a * (D ψ z (e i)).2)^2) = 0 := by
  let v : Fin n → Phase n := fun i => D ψ z (e i)
  let b := heat ψ z
  change
      a b.1 = 0 ∧ energy a * b.2 = ∑ i, (a (v i).1)^2 ∧
        (∑ i, (energy a * (v i).2)^2) = 0
  apply coefficients (f := ∑ i, 2 * a (v i).1 * (energy a * (v i).2))
  intro r
  let L := phaseLinear a r
  let u : Phase n → ℝ := fun p => Real.exp (L p)
  have hu : ContDiff ℝ 2 u := L.contDiff.exp
  have h := hp u hu (expCaloric a r) z
  rw [heat_chain hψ hu, mul_eq_zero] at h
  replace h := h.resolve_left hc
  change D u (ψ z) b - ∑ i, D₂ u (ψ z) (v i) (v i) = 0 at h
  simp only [u, expD, expD₂, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, ← mul_sub, mul_eq_zero, Real.exp_ne_zero, false_or] at h
  have hh : r * a b.1 + r^2 * (energy a * b.2) =
      ∑ i, (r * a (v i).1 + r^2 * energy a * (v i).2)^2 := by
    simpa only [L, phaseLinear_apply, pow_two, mul_assoc] using sub_eq_zero.mp h
  rw [hh]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem heat_snd {ψ : Phase n → Phase n} (hψ : ContDiff ℝ 2 ψ)
    (ht : ∀ (w : Phase n) (i : Fin n), (D ψ w (e i)).2 = 0) (z : Phase n) :
    (heat ψ z).2 = (D ψ z et).2 := by
  have hz (i : Fin n) : (D₂ ψ z (e i) (e i)).2 = 0 := by
    let P := (ContinuousLinearMap.snd ℝ (Space n) ℝ).comp
      (ContinuousLinearMap.apply ℝ (Phase n) (e i))
    have hP : ⇑P ∘ D ψ = fun _ => (0 : ℝ) := funext (fun w => ht w i)
    have hd := P.hasFDerivAt.comp z (diffD hψ z).hasFDerivAt
    rw [hP] at hd
    exact DFunLike.congr_fun (hd.unique (hasFDerivAt_const (0 : ℝ) z)) (e i)
  let P := ContinuousLinearMap.snd ℝ (Space n) ℝ
  change P (D ψ z et - ∑ i : Fin n, D₂ ψ z (e i) (e i)) = P (D ψ z et)
  rw [map_sub, map_sum]
  simp [show ∀ i : Fin n, P (D₂ ψ z (e i) (e i)) = 0 from hz]

private theorem basis_dot (j k : Fin n) :
    (∑ i : Fin n, (e i).1 j * (e i).1 k) = (if j = k then 1 else 0) := by
  classical
  rw [Finset.sum_eq_single j]
  · by_cases h : j = k
    · subst k
      simp [e, Pi.single_apply]
    · simp [e, Pi.single_apply, Ne.symm h, h]
  · intro i _ hi
    simp [e, Pi.single_apply, Ne.symm hi]
  · simp

private theorem necessary (hn : 0 < n) {ψ : Phase n → Phase n} (hψ : ContDiff ℝ 2 ψ)
    {c : ℝ} (hc : c ≠ 0) (hp : ∀ u : Phase n → ℝ, ContDiff ℝ 2 u →
    (∀ z, heat u z = 0) → ∀ z, heat (fun p => c * u (ψ p)) z = 0) :
    HeatCoordinates ψ := by
  have hm := exponential_test hψ hc hp
  let j₀ : Fin n := ⟨0, hn⟩
  have htime (z : Phase n) (i : Fin n) : (D ψ z (e i)).2 = 0 := by
    have h := (hm z (coord j₀)).2.2
    rw [energy_coord] at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      sq_nonneg (1 * (D ψ z (e i)).2))).mp h i (Finset.mem_univ i)
    simpa using hi
  intro z
  refine ⟨funext (fun j => (hm z (coord j)).1), htime z, ?_⟩
  intro j k
  let a := (heat ψ z).2
  let v (i : Fin n) := (D ψ z (e i)).1
  rw [← heat_snd hψ htime z]
  change (∑ i, v i j * v i k) = a * (if j = k then 1 else 0)
  have hd (j : Fin n) : (∑ i, (v i j)^2) = a := by
    have hd' := (hm z (coord j)).2.1.symm
    rw [energy_coord, one_mul] at hd'
    exact hd'
  have henergy : energy (coord j + coord k) =
      1 + 1 + 2 * (if j = k then 1 else 0) := by
    change (∑ i : Fin n, ((coord j + coord k) (e i).1)^2) = _
    simp only [ContinuousLinearMap.add_apply, sum_sq_add]
    change energy (coord j) + energy (coord k) +
      2 * (∑ i : Fin n, (e i).1 j * (e i).1 k) = _
    rw [energy_coord, energy_coord, basis_dot]
  have h := (hm z (coord j + coord k)).2.1
  rw [henergy] at h
  change (1 + 1 + 2 * (if j = k then 1 else 0)) * a =
    ∑ i, (v i j + v i k)^2 at h
  rw [sum_sq_add, hd, hd] at h
  linarith

private theorem spatial_decompose (w : Phase n) (hw : w.2 = 0) :
    w = ∑ i : Fin n, w.1 i • e i := by
  apply Prod.ext
  · funext j
    let P := (coord j).comp (ContinuousLinearMap.fst ℝ (Space n) ℝ)
    change P w = P (∑ i : Fin n, w.1 i • e i)
    rw [map_sum]
    simp [P, coord, e, Pi.single_apply]
  · let P := ContinuousLinearMap.snd ℝ (Space n) ℝ
    change P w = P (∑ i : Fin n, w.1 i • e i)
    rw [map_sum]
    simp [P, e, hw]

private theorem trace_eq (v : Fin n → Phase n) (h : ∀ i, (v i).2 = 0) (a : ℝ)
    (hv : ∀ j k : Fin n, (∑ i, (v i).1 j * (v i).1 k) =
      a * (if j = k then 1 else 0)) (B : Phase n →L[ℝ] Phase n →L[ℝ] ℝ) :
    (∑ i, B (v i) (v i)) = a * ∑ i : Fin n, B (e i) (e i) := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ((v i).1 j * (v i).1 k) *
        B (e j) (e k) := by
      apply Finset.sum_congr rfl
      intro i hi
      conv_lhs => rw [spatial_decompose (v i) (h i)]
      simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = ∑ j : Fin n, ∑ k : Fin n,
        (∑ i : Fin n, (v i).1 j * (v i).1 k) * B (e j) (e k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [hv, mul_assoc, ← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp [ite_mul]

private theorem intertwine {ψ : Phase n → Phase n} (hψ : ContDiff ℝ 2 ψ)
    (h : HeatCoordinates ψ) (c : ℝ) (u : Phase n → ℝ) (hu : ContDiff ℝ 2 u)
    (z : Phase n) :
    heat (fun p => c * u (ψ p)) z = c * ((D ψ z et).2 * heat u (ψ z)) := by
  obtain ⟨hx, ht, hs⟩ := h z
  let a := (D ψ z et).2
  have hv : heat ψ z = a • et := by
    apply Prod.ext
    · simpa [et] using hx
    · simpa [a, et] using heat_snd hψ (fun w => (h w).2.1) z
  rw [heat_chain hψ hu, hv, trace_eq _ ht a hs, map_smul, smul_eq_mul, ← mul_sub]
  rfl

private noncomputable def dir (v : Phase n) (f : Phase n → ℝ) (z : Phase n) : ℝ :=
  D f z v

private theorem dir_contDiff (v : Phase n) {f : Phase n → ℝ} {k l : WithTop ℕ∞}
    (hf : ContDiff ℝ l f) (hkl : k + 1 ≤ l) : ContDiff ℝ k (dir v f) :=
  (hf.fderiv_right hkl).clm_apply contDiff_const

private theorem dir_compact (v : Phase n) {f : Phase n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (dir v f) := by
  apply (hf.fderiv ℝ).mono
  intro z hz hzero
  apply hz
  simp [dir, show D f z = 0 from hzero]

private theorem dir_dir (v : Phase n) {f : Phase n → ℝ} (hf : ContDiff ℝ 2 f)
    (z : Phase n) : dir v (dir v f) z = D₂ f z v v :=
  DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
    (diffD hf z).hasFDerivAt).fderiv) v

private theorem ibp_dir (v : Phase n) {f g : Phase n → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    (∫ z, f z * dir v g z ∂(phaseVolume n)) = -(∫ z, dir v f z * g z ∂(phaseVolume n)) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((dir_contDiff v hf (k := 0) (by norm_num)).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hk.mul_left)
    ((hf.continuous.mul (dir_contDiff v hg (k := 0) (by norm_num)).continuous).integrable_of_hasCompactSupport
      (dir_compact v hk).mul_left)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_left)
    (fun z _ => hf.differentiable one_ne_zero z)
    (fun z _ => hg.differentiable one_ne_zero z)

private theorem ibp_dir₂ (v : Phase n) {f g : Phase n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hk : HasCompactSupport g) :
    (∫ z, f z * D₂ g z v v ∂(phaseVolume n)) = ∫ z, D₂ f z v v * g z ∂(phaseVolume n) := by
  have h₁ := ibp_dir v (hf.of_le (by norm_num))
    (dir_contDiff v hg (by norm_num)) (dir_compact v hk)
  have h₂ := ibp_dir v (dir_contDiff v hf (by norm_num))
    (hg.of_le (by norm_num)) hk
  rw [h₂, neg_neg] at h₁
  simpa only [dir_dir v hf, dir_dir v hg] using h₁

private theorem second_continuous {f : Phase n → ℝ} (hf : ContDiff ℝ 2 f)
    (v : Phase n) : Continuous (fun z => D₂ f z v v) := by
  rw [← funext (dir_dir v hf)]
  exact (dir_contDiff v (dir_contDiff v hf (k := 1) (by norm_num)) (k := 0)
    (by norm_num)).continuous

private theorem second_compact {f : Phase n → ℝ} (hf : ContDiff ℝ 2 f)
    (hk : HasCompactSupport f) (v : Phase n) : HasCompactSupport (fun z => D₂ f z v v) := by
  rw [← funext (dir_dir v hf)]
  exact dir_compact v (dir_compact v hk)

private theorem continuous_heat {f : Phase n → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (heat f) :=
  (dir_contDiff et hf (k := 0) (by norm_num)).continuous.sub
    (continuous_finset_sum _ fun i _ => second_continuous hf (e i))

private theorem continuous_adjoint {f : Phase n → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (adjointHeat f) :=
  (dir_contDiff et hf (k := 0) (by norm_num)).continuous.neg.sub
    (continuous_finset_sum _ fun i _ => second_continuous hf (e i))

set_option maxHeartbeats 3000000 in
private theorem ibp_heat {f g : Phase n → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hk : HasCompactSupport g) :
    (∫ z, f z * adjointHeat g z ∂(phaseVolume n)) = ∫ z, heat f z * g z ∂(phaseVolume n) := by
  have intL (v : Phase n) : Integrable (fun z => f z * D₂ g z v v) (phaseVolume n) :=
    (hf.continuous.mul (second_continuous hg v)).integrable_of_hasCompactSupport
      (second_compact hg hk v).mul_left
  have intR (v : Phase n) : Integrable (fun z => D₂ f z v v * g z) (phaseVolume n) :=
    ((second_continuous hf v).mul hg.continuous).integrable_of_hasCompactSupport hk.mul_left
  have intT (v : Phase n) : Integrable (fun z => f z * dir v g z) (phaseVolume n) :=
    (hf.continuous.mul (dir_contDiff v hg (k := 0) (by norm_num)).continuous)
      |>.integrable_of_hasCompactSupport (dir_compact v hk).mul_left
  have intT' (v : Phase n) : Integrable (fun z => dir v f z * g z) (phaseVolume n) :=
    ((dir_contDiff v hf (k := 0) (by norm_num)).continuous.mul hg.continuous)
      |>.integrable_of_hasCompactSupport hk.mul_left
  simp only [heat, adjointHeat, mul_sub, sub_mul, mul_neg, Finset.mul_sum, Finset.sum_mul]
  change (∫ z, -(f z * dir et g z) - (∑ i : Fin n, f z * D₂ g z (e i) (e i)) ∂(phaseVolume n)) =
    ∫ z, dir et f z * g z - (∑ i : Fin n, D₂ f z (e i) (e i) * g z) ∂(phaseVolume n)
  have hsL : Integrable (fun z => ∑ i : Fin n, f z * D₂ g z (e i) (e i)) (phaseVolume n) :=
    integrable_finset_sum Finset.univ fun i _ => intL (e i)
  have hsR : Integrable (fun z => ∑ i : Fin n, D₂ f z (e i) (e i) * g z) (phaseVolume n) :=
    integrable_finset_sum Finset.univ fun i _ => intR (e i)
  have htL : Integrable (fun z => -(f z * dir et g z)) (phaseVolume n) := (intT et).neg
  rw [integral_sub htL hsL, integral_sub (intT' et) hsR]
  rw [integral_neg, ibp_dir et (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) hk, neg_neg]
  rw [integral_finset_sum Finset.univ (fun i _ => intL (e i)),
    integral_finset_sum Finset.univ (fun i _ => intR (e i))]
  simp only [fun i : Fin n => ibp_dir₂ (e i) hf hg hk]

private theorem weak_iff_classical {u : Phase n → ℝ} (hu : ContDiff ℝ 2 u) :
    WeakCaloric u ↔ ∀ z, heat u z = 0 := by
  constructor
  · intro h
    have h' : heat u =ᵐ[phaseVolume n] fun _ => 0 :=
      ae_eq_zero_of_integral_contDiff_smul_eq_zero (continuous_heat hu).locallyIntegrable
        (fun g hg hk => by
          simp only [smul_eq_mul, mul_comm (g _)]
          rw [← ibp_heat hu (hg.of_le two_le_smooth) hk]
          exact h.2 g hg hk)
    exact congrFun ((Continuous.ae_eq_iff_eq (phaseVolume n) (continuous_heat hu) continuous_const).mp h')
  · intro h
    refine ⟨hu.continuous.locallyIntegrable, fun g hg hk => ?_⟩
    rw [ibp_heat hu (hg.of_le two_le_smooth) hk]
    simp only [h, zero_mul, integral_zero]

private noncomputable def jac (χ : Phase n → Phase n) (y : Phase n) : ℝ :=
  |(D χ y).det|

set_option maxHeartbeats 800000 in
private theorem jac_smooth (χ : Phase n ≃ₜ Phase n)
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ χ.symm) : ContDiff ℝ ∞ (jac χ) := by
  unfold jac
  apply ContDiff.abs
  · let b := Module.finBasis ℝ (Phase n)
    have hentry (i j : Fin (Module.finrank ℝ (Phase n))) :
        ContDiff ℝ ∞ (fun y => LinearMap.toMatrix b b (D χ y).toLinearMap i j) := by
      let p := ((Finsupp.lapply i).comp b.repr.toLinearMap).toContinuousLinearMap
      have h := p.contDiff.comp ((hχ.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := b j)))
      rw [show (fun y => LinearMap.toMatrix b b (D χ y).toLinearMap i j) =
        p ∘ fun y => D χ y (b j) from funext fun y => LinearMap.toMatrix_apply _ _ _ _ _]
      exact h
    change ContDiff ℝ ∞ (fun y => LinearMap.det (D χ y).toLinearMap)
    simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    apply ContDiff.sum
    intro σ _
    apply ContDiff.const_smul
    exact contDiff_prod fun i _ => hentry (σ i) i
  · intro y
    have hc := ((hψ.differentiable (by simp) (χ y)).hasFDerivAt.comp y
      (hχ.differentiable (by simp) y).hasFDerivAt).fderiv
    rw [show (χ.symm ∘ χ : Phase n → Phase n) = id from funext χ.symm_apply_apply,
      fderiv_id] at hc
    have hd := congrArg ContinuousLinearMap.det hc
    change LinearMap.det LinearMap.id = LinearMap.det
      ((D (⇑χ.symm) (χ y)).toLinearMap.comp (D (⇑χ) y).toLinearMap) at hd
    rw [LinearMap.det_id, LinearMap.det_comp] at hd
    intro h
    change LinearMap.det (D (⇑χ) y).toLinearMap = 0 at h
    rw [h, mul_zero] at hd
    exact one_ne_zero hd

private theorem cov (χ : Phase n ≃ₜ Phase n) (hχ : ContDiff ℝ ∞ χ)
    (f : Phase n → ℝ) : (∫ z, f z ∂(phaseVolume n)) =
      ∫ y, jac χ y * f (χ y) ∂(phaseVolume n) := by
  simpa only [Set.image_univ_of_surjective χ.surjective, setIntegral_univ, jac, smul_eq_mul] using
    integral_image_eq_integral_abs_det_fderiv_smul (phaseVolume n)
      MeasurableSet.univ
      (fun y _ => (hχ.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
      χ.injective.injOn f

private theorem cov_pair (ψ : Phase n ≃ₜ Phase n) (hχ : ContDiff ℝ ∞ ψ.symm)
    (u f : Phase n → ℝ) : (∫ z, u (ψ z) * f z ∂(phaseVolume n)) =
      ∫ y, u y * (jac ψ.symm y * f (ψ.symm y)) ∂(phaseVolume n) := by
  simpa only [ψ.apply_symm_apply, mul_left_comm] using
    cov ψ.symm hχ (fun z => u (ψ z) * f z)

private theorem locInt_pullback (ψ : Phase n ≃ₜ Phase n) (hχ : ContDiff ℝ ∞ ψ.symm)
    (hψ : ContDiff ℝ ∞ ψ) {u : Phase n → ℝ} (hu : LocallyIntegrable u (phaseVolume n)) :
    LocallyIntegrable (u ∘ ψ) (phaseVolume n) := by
  rw [locallyIntegrable_iff]
  intro k hk
  let s := ψ '' k
  have hs : IsCompact s := hk.image ψ.continuous
  have heq : ψ.symm '' s = k := by simp [s, Set.image_image, Function.comp_def]
  rw [← heq]
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (phaseVolume n) hs.measurableSet
    (fun y _ => (hχ.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
    ψ.symm.injective.injOn (u ∘ ψ)).mpr
  simp only [Function.comp_apply, ψ.apply_symm_apply, smul_eq_mul]
  have hu' := hu.integrableOn_isCompact hs
  have hj := (jac_smooth ψ.symm hχ hψ).continuous
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hj.continuousOn
  apply (hu'.norm.const_mul C).mono'
    (hj.aestronglyMeasurable.mul hu'.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
  change ‖jac ψ.symm y * u y‖ ≤ C * ‖u y‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)

set_option maxHeartbeats 800000 in
private theorem weak_sufficient (ψ : Phase n ≃ₜ Phase n) (hψ : ContDiff ℝ ∞ ψ)
    (hχ : ContDiff ℝ ∞ ψ.symm) (h : HeatCoordinates ψ) (c : ℝ)
    (u : Phase n → ℝ) (hu : WeakCaloric u) : WeakCaloric (fun z => c * u (ψ z)) := by
  refine ⟨(locInt_pullback ψ hχ hψ hu.1).smul c, fun φ hφ hs => ?_⟩
  let a (z : Phase n) := (D (⇑ψ) z et).2
  let q (y : Phase n) := jac ψ.symm y * adjointHeat φ (ψ.symm y)
  let k (y : Phase n) := jac ψ.symm y * ((a * φ) (ψ.symm y))
  have hj := jac_smooth ψ.symm hχ hψ
  have ha : ContDiff ℝ ∞ a :=
    (ContinuousLinearMap.snd ℝ (Space n) ℝ).contDiff.comp
      ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hk : ContDiff ℝ ∞ k := hj.mul ((ha.mul hφ).comp hχ)
  have hks : HasCompactSupport k := ((hs.mul_left (f := a)).comp_homeomorph ψ.symm).mul_left
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le two_le_smooth
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le two_le_smooth
  have hk₂ : ContDiff ℝ 2 k := hk.of_le two_le_smooth
  -- Identify the transported adjoint by pairing with arbitrary smooth compactly supported functions.
  have hq : q =ᵐ[phaseVolume n] adjointHeat k := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (hj.continuous.mul ((continuous_adjoint hφ₂).comp ψ.symm.continuous)).locallyIntegrable
      (continuous_adjoint hk₂).locallyIntegrable
    intro g hg hgs
    have hg₂ : ContDiff ℝ 2 g := hg.of_le two_le_smooth
    simp only [smul_eq_mul]
    calc
      (∫ y, g y * q y ∂(phaseVolume n)) = ∫ z, g (ψ z) * adjointHeat φ z ∂(phaseVolume n) :=
        (cov_pair ψ hχ g (adjointHeat φ)).symm
      _ = ∫ z, heat (g ∘ ψ) z * φ z ∂(phaseVolume n) := ibp_heat (hg₂.comp hψ₂) hφ₂ hs
      _ = ∫ z, heat g (ψ z) * (a z * φ z) ∂(phaseVolume n) := by
        apply integral_congr_ae
        filter_upwards with z
        have hh := intertwine hψ₂ h 1 g hg₂ z
        simp only [one_mul] at hh
        change heat (g ∘ ψ) z = a z * heat g (ψ z) at hh
        rw [hh]
        ring
      _ = ∫ y, heat g y * k y ∂(phaseVolume n) := cov_pair ψ hχ (heat g) (a * φ)
      _ = ∫ y, g y * adjointHeat k y ∂(phaseVolume n) := (ibp_heat hg₂ hk₂ hks).symm
  calc
    (∫ z, c * u (ψ z) * adjointHeat φ z ∂(phaseVolume n)) =
        c * ∫ z, u (ψ z) * adjointHeat φ z ∂(phaseVolume n) := by simp only [mul_assoc, integral_const_mul]
    _ = c * ∫ y, u y * q y ∂(phaseVolume n) := congrArg (c * ·) (cov_pair ψ hχ u (adjointHeat φ))
    _ = c * ∫ y, u y * adjointHeat k y ∂(phaseVolume n) := by
      congr 1
      exact integral_congr_ae (hq.mono fun y hy => congrArg (u y * ·) hy)
    _ = 0 := by rw [hu.2 k hk hks, mul_zero]

end OMA.S_mo_488476

open OMA.S_mo_488476

theorem OMA.solution : type_of% @OMA.S_mo_488476.main := by
  intro n hn
  refine ⟨fun ψ hψ u hu => jets hψ hu, ?_, ?_⟩
  · intro ψ hψ c hc
    refine ⟨necessary hn hψ hc, fun h u hu huheat z => ?_⟩
    rw [intertwine hψ h c u hu z, huheat, mul_zero, mul_zero]
  · intro ψ hψ hχ c hc
    refine ⟨?_, fun h => weak_sufficient ψ hψ hχ h c⟩
    intro h
    have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le two_le_smooth
    apply necessary hn hψ₂ hc
    intro u hu hcal
    have h' := h u ((weak_iff_classical hu).mpr hcal)
    exact (weak_iff_classical (contDiff_const.mul (hu.comp hψ₂))).mp h'
