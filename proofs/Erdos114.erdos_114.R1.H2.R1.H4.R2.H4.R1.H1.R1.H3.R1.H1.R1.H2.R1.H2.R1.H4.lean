import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

noncomputable section
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def model (n : ℕ) : ℂ[X] := X ^ n - 1
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
end EHP
end
section
open Polynomial
open MeasureTheory
namespace EHP
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl
theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]
theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))
theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring
theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl
end EHP
end
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
section
open Polynomial
namespace EHP
theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  apply Set.Finite.image
  simpa [IsCriticalPoint, IsRoot] using
    finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)
theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn
theorem regular_fiber_nodup (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : (p - C w).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra h
  have hmult : 1 < (p - C w).rootMultiplicity z := by omega
  obtain ⟨hz, hdz⟩ := (one_lt_rootMultiplicity_iff_isRoot (fiber_polynomial_ne_zero p hn w)).mp hmult
  apply hw
  refine ⟨z, ?_, ?_⟩
  · simpa [IsCriticalPoint, IsRoot] using hdz
  · simpa [IsRoot, sub_eq_zero] using hz
theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    Set.Finite {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)
theorem regular_fiber_ncard (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : {z : ℂ | p.eval z = w}.ncard = p.natDegree := by
  classical
  have hset : {z : ℂ | p.eval z = w} = ↑(p - C w).roots.toFinset := by
    ext z
    simp [mem_roots (fiber_polynomial_ne_zero p hn w), IsRoot, sub_eq_zero]
  rw [hset, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (regular_fiber_nodup p hn w hw),
    ← (IsAlgClosed.splits (p - C w)).natDegree_eq_card_roots, natDegree_sub_C]
end EHP
end
section
open Polynomial
open scoped MeasureTheory
namespace EHP
theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : Function.Surjective (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a
theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]
theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => Complex.exp (θ * Complex.I) := by
    funext θ
    simp [circleMap]
  rw [hf, Complex.image_exp_Ioc_eq_sphere] at h
  simpa [hausdorffMeasure_real, Real.volume_Ioc, sub_neg_eq_add, two_mul] using h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from Set.inter_subset_left)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [ENNReal.rpow_one]
    exact ENNReal.mul_lt_top (by simp) ((measure_mono Set.inter_subset_right).trans_lt hS)
end EHP
end
section
open Polynomial Topology Filter
open scoped Topology
namespace EHP
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p
theorem inverse_chart_hasStrictDerivAt (p : ℂ[X]) (e : OpenPartialHomeomorph ℂ ℂ)
    (he : (e : ℂ → ℂ) = p.eval) (w : ℂ) (hw : w ∈ e.target)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt e.symm (p.derivative.eval (e.symm w))⁻¹ w := by
  have hd : p.derivative.eval (e.symm w) ≠ 0 := by
    intro hzero
    apply hregular
    refine ⟨e.symm w, hzero, ?_⟩
    calc
      p.eval (e.symm w) = e (e.symm w) := congrFun he.symm _
      _ = w := e.right_inv hw
  apply e.hasStrictDerivAt_symm hw hd
  simpa only [he] using p.hasStrictDerivAt (e.symm w)
end EHP
end
section
open Polynomial
namespace EHP
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0 < m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg Polynomial.natDegree hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, Complex.slitPlane])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1
    all_goals try with_reducible_and_instances rfl
    all_goals first | rfl | simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hfinite
theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (Real.sqrt s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)
def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)
theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (Real.sqrt (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]
theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ Complex.slitPlane := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 < Real.sqrt (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Complex.mem_slitPlane_iff]
  right
  rcases hσ with rfl | rfl <;> simpa [← Complex.ofReal_pow] using hs.ne'
theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ Complex.slitPlane := by
    left
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩
theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    μH[1] ((radialArm m σ) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image Complex.continuous_ofReal
  · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr
theorem exists_radialArm_representation (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := Complex.normSq_eq_norm_sq (z ^ m)
  have hcircle := Complex.normSq_eq_norm_sq (z ^ m + 1)
  rw [hz] at hcircle
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * Real.sqrt (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨Complex.I, Or.inl rfl, ?_⟩
      rw [radialBase_real m Complex.I r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
    · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
      rw [radialBase_real m (-Complex.I) r hr]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, Complex.cpow_nat_inv_pow _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm
theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top (by simp) hS
theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0 < m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1} < ⊤ := by
  let A : Set ℂ := (radialArm m Complex.I '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A < ⊤ := measure_union_lt_top
    (radialArm_image_finite m Complex.I (Or.inl rfl))
    (radialArm_image_finite m (-Complex.I) (Or.inr rfl))
  have hroots : Set.Finite {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩
theorem length_power_add_one_lt_top (m : ℕ) (hm : 0 < m) :
    length (X ^ m + 1 : ℂ[X]) < ⊤ := by
  have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, natDegree_X_pow]; exact hm),
      natDegree_X_pow]
    exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt ENNReal.ofReal_lt_top)
    rwa [← lemniscate_eq_preimage_sphere] at h
theorem length_model_lt_top (m : ℕ) (hm : 0 < m) : length (model m) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm
theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X]) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [Set.mem_preimage, lemniscate, Set.mem_ofPred_eq, eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from Set.inter_subset_right)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)
theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : Set.InjOn f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (Set.inter_subset_left.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (Set.inter_subset_left.trans hrU)
    simpa using ENNReal.inv_le_inv.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (ENNReal.inv_le_inv.mp hlower)
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S Set.univ < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ Set.univ)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, Set.univ_inter] at hmass
  exact hmass.symm
theorem hausdorffMeasure_image_inter_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : Set.InjOn f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (f '' (A ∩ S)) =
      ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ A)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf)
  rw [imageLengthMeasure_apply f S hS hf hinj A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA] at hmass
  exact hmass
end EHP
end
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
namespace EHP
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹
section Branches
variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)
def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)
theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw
theorem inverseBranch_injOn (i : I) : Set.InjOn (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq
theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv
theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine Set.mem_iUnion.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    simpa only [Set.mem_preimage, eval_inverseBranch p e i w (hS hw)] using hw
theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm
theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm
end Branches
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnnorm_inv, ENNReal.coe_inv (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (Set.inter_subset_right.trans hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (Set.inter_subset_right.trans hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono Set.inter_subset_right)
    exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)
end EHP
end
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))
theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]
theorem measure_restrict_eq_of_locally_eq (μ ν : Measure ℂ) (S : Set ℂ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose U hU hsub heq using h
  obtain ⟨T, hTcount, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have hUnion : (⋃ x ∈ T, U x.1 x.2) = S := by
    apply Set.Subset.antisymm _ hcover
    exact Set.iUnion₂_subset fun x _ => hsub x.1 x.2
  rw [← hUnion]
  exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)
theorem critical_fibers_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change Set.Finite {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w
theorem inverseSpeed_continuousAt (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : ContinuousAt (inverseSpeed p) w := by
  classical
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hcont (i : p.eval ⁻¹' {w}) : ContinuousAt
      (fun v => (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
  have hsum : ContinuousAt
      (fun v => ∑ i : p.eval ⁻¹' {w},
        (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    tendsto_finsetSum _ (fun i _ => hcont i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  simpa only [tsum_fintype] using inverseSpeed_eq_tsum_branches p e v hv
theorem inverseSpeed_measurable (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Measurable (inverseSpeed p) := by
  have hc : ContinuousOn (inverseSpeed p) (criticalValues p)ᶜ :=
    fun w hw => (inverseSpeed_continuousAt p hn w hw).continuousWithinAt
  apply hc.measurable_of_countable_compl
  simpa only [compl_compl] using (criticalValues_finite p hn).countable
theorem inverseImageLengthMeasure_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    (inverseImageLengthMeasure p K).restrict (criticalValues p)ᶜ =
      (((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)).restrict
        (criticalValues p)ᶜ := by
  apply measure_restrict_eq_of_locally_eq
  intro w hw
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change Set.Finite {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hnhds : e.baseSet ∩ (criticalValues p)ᶜ ∈ 𝓝 w :=
    Filter.inter_mem (e.open_baseSet.mem_nhds he)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨closedBall w r, closedBall_mem_nhds w hr,
    fun z hz => (hball hz).2, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,
    inverseImageLengthMeasure_apply p K (A ∩ closedBall w r)
      (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
  exact inverse_length_inter_in_trivialization p e (closedBall w r ∩ K)
    ((isCompact_closedBall w r).inter hK)
    ((measure_mono Set.inter_subset_right).trans_lt hfinite)
    (fun z hz => (hball hz.1).1) (fun z hz => (hball hz.1).2) A hA
theorem inverseImageLengthMeasure_eq_withDensity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    inverseImageLengthMeasure p K =
      ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let ν := inverseImageLengthMeasure p K
  let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)
  have hCV := (criticalValues_finite p hn).measurableSet
  have hnullν : ν (criticalValues p) = 0 := by
    rw [inverseImageLengthMeasure_apply p K _ hCV]
    exact measure_mono_null (Set.preimage_mono Set.inter_subset_left)
      ((critical_fibers_finite p hn).measure_zero _)
  have hnullρ : ρ (criticalValues p) = 0 := by
    rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
    have hnull : μH[1] (criticalValues p ∩ K) = 0 :=
      measure_mono_null Set.inter_subset_left ((criticalValues_finite p hn).measure_zero _)
    rw [Measure.restrict_zero_set hnull, lintegral_zero_measure]
  calc
    ν = ν.restrict (criticalValues p)ᶜ + ν.restrict (criticalValues p) :=
      (Measure.restrict_compl_add_restrict hCV).symm
    _ = ρ.restrict (criticalValues p)ᶜ + ρ.restrict (criticalValues p) := by
      rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
      exact congrArg (fun μ : Measure ℂ => μ + 0)
        (inverseImageLengthMeasure_regular p hn K hK hfinite)
    _ = ρ := Measure.restrict_compl_add_restrict hCV
theorem inverse_length_compact_inter (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤)
    (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ K)) =
      ∫⁻ w in A ∩ K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ A)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K A hA,
    withDensity_apply _ hA, Measure.restrict_restrict hA] using h
end EHP
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_injective_open_of_strictDeriv (f : ℝ → ℝ) (x d : ℝ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U := by
  obtain ⟨U, hsub, hopen, hx⟩ := mem_nhds_iff.mp (hf.eventually_left_inverse hd)
  refine ⟨U, hopen, hx, ?_⟩
  intro a ha b hb heq
  calc
    a = hf.localInverse f d x hd (f a) := (hsub ha).symm
    _ = hf.localInverse f d x hd (f b) := congrArg _ heq
    _ = b := hsub hb
theorem exists_injective_measurable_partition (f : ℝ → ℝ) (S : Set ℝ)
    (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U) :
    ∃ T : ℕ → Set ℝ, (∀ i, MeasurableSet (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (⋃ i, T i) = S ∧ ∀ i, Set.InjOn f (T i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty S := hne.to_subtype
  choose U hopen hmem hinj using (fun x : S => hloc x.1 x.2)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hopen hcover
  let V : ℕ → Set ℝ := fun i => U (v i)
  refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
  · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => Set.inter_subset_right)
  · rw [← Set.inter_iUnion, iUnion_disjointed, Set.inter_eq_self_of_subset_left hv]
  · intro i
    exact (hinj (v i)).mono (Set.inter_subset_right.trans (disjointed_subset V i))
def realFiberCount (f : ℝ → ℝ) (S : Set ℝ) (y : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)
theorem realFiberCount_eq_tsum (f : ℝ → ℝ) (S : Set ℝ) (T : ℕ → Set ℝ)
    (hdis : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : (⋃ i, T i) = S) (hinj : ∀ i, Set.InjOn f (T i)) (y : ℝ) :
    realFiberCount f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let I : Set ℕ := {i | y ∈ f '' T i}
  let F : Set ℝ := {x | x ∈ S ∧ f x = y}
  have hex : ∀ i : I, ∃ x : ℝ, x ∈ T i.1 ∧ f x = y := fun i => i.2
  choose g hmem hvalue using hex
  let e : I → F := fun i => ⟨g i, ⟨hcover ▸ Set.mem_iUnion.mpr ⟨i.1, hmem i⟩, hvalue i⟩⟩
  have hei : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : g i = g j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdis hne) (hmem i) (heq ▸ hmem j)
  have hes : Function.Surjective e := by
    intro x
    have hx : x.1 ∈ ⋃ i, T i := hcover.symm ▸ x.2.1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    let k : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact hinj i (hmem k) hi ((hvalue k).trans x.2.2.symm)
  calc
    realFiberCount f S y = (F.encard : ℝ≥0∞) := rfl
    _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one I).symm
    _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro i
      simp only [Set.indicator, I, Set.mem_ofPred_eq]
theorem real_area_formula_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have hsub (i : ℕ) : T i ⊆ S := by
    rw [← hcover]
    exact Set.subset_iUnion T i
  have hcont (i : ℕ) : ContinuousOn f (T i) :=
    fun x hx => (hf x (hsub i hx)).hasDerivAt.continuousAt.continuousWithinAt
  have himage (i : ℕ) : MeasurableSet (f '' T i) :=
    (hTm i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, ENNReal.ofReal |d x| := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      (lintegral_image_eq_lintegral_abs_deriv_mul (hTm i)
        (fun x hx => (hf x (hsub i hx)).hasDerivAt.hasDerivWithinAt) (hinj i)
        (fun _ => (1 : ℝ≥0∞)))
  calc
    (∫⁻ y : ℝ, realFiberCount f S y) =
        ∫⁻ y : ℝ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply lintegral_congr
      exact realFiberCount_eq_tsum f S T hdis hcover hinj
    _ = ∑' i, ∫⁻ y : ℝ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, volume (f '' T i) := by
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = ∑' i, ∫⁻ x in T i, ENNReal.ofReal |d x| := by simp only [hpiece]
    _ = ∫⁻ x in S, ENNReal.ofReal |d x| := by
      rw [← hcover, lintegral_iUnion hTm hdis]
theorem realFiberCount_measurable_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    Measurable (realFiberCount f S) := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have himage (i : ℕ) : MeasurableSet (f '' T i) := by
    apply (hTm i).image_of_continuousOn_injOn _ (hinj i)
    intro x hx
    have hxS : x ∈ S := hcover ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
    exact (hf x hxS).hasDerivAt.continuousAt.continuousWithinAt
  have heq : realFiberCount f S =
      fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (realFiberCount_eq_tsum f S T hdis hcover hinj)
  rw [heq]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))
theorem image_derivative_zero_null (f : ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ x ∈ S, HasDerivAt f 0 x) : volume (f '' S) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt)
  intro x hx
  simp only [ContinuousLinearMap.det_toSpanSingleton]
theorem real_area_formula (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, ENNReal.ofReal |d x| := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hGm : MeasurableSet G := hS.diff hCm
  have hCnull : volume (f '' C) = 0 := by
    apply image_derivative_zero_null f C
    intro x hx
    simpa only [hx.2] using (hf x hx.1).hasDerivAt
  have hcount : (fun y => realFiberCount f S y) =ᵐ[volume]
      (fun y => realFiberCount f G y) := by
    filter_upwards [compl_mem_ae_iff.mpr hCnull] with y hy
    apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
    ext x
    constructor
    · rintro ⟨hx, heq⟩
      refine ⟨⟨hx, ?_⟩, heq⟩
      intro hxC
      exact hy ⟨x, hxC, heq⟩
    · rintro ⟨hx, heq⟩
      exact ⟨hx.1, heq⟩
  have hzero : (∫⁻ x in C, ENNReal.ofReal |d x|) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro x hx
    simp [hx.2]
  rw [lintegral_congr_ae hcount, real_area_formula_regular f d G hGm
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)]
  have hsplit : G ∪ C = S := by
    exact Set.sdiff_union_of_subset (fun x hx => hx.1)
  rw [← hsplit, lintegral_union hCm Set.disjoint_sdiff_left, hzero, add_zero]
theorem realFiberCount_aemeasurable (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    AEMeasurable (realFiberCount f S) volume := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hnull : volume (f '' C) = 0 := image_derivative_zero_null f C
    (fun x hx => by simpa only [hx.2] using (hf x hx.1).hasDerivAt)
  have hm := realFiberCount_measurable_regular f d G (hS.diff hCm)
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)
  apply hm.aemeasurable.congr
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
  ext x
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨hx.1, hxy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨hx, fun hxC => hy ⟨x, hxC, hxy⟩⟩, hxy⟩
end EHP
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : Set.InjOn f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : Set.InjOn f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map Complex.ofReal (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (Complex.ofReal '' S) := by
  ext A hA
  rw [Measure.map_apply Complex.continuous_ofReal.measurable hA,
    Measure.restrict_apply (Complex.continuous_ofReal.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
theorem lintegral_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (Complex.exp (t * Complex.I)) := by
  let S : Set ℂ := Complex.ofReal '' Set.Icc a b
  let f : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  let df : ℂ → ℂ := fun z => Complex.exp (z * Complex.I) * Complex.I
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const Complex.I).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, Complex.nnnorm_exp_ofReal_mul_I]
  have hinj : Set.InjOn f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg Complex.ofReal (eq_of_circleMap_eq one_ne_zero hdist heq')
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map Complex.ofReal
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      Complex.continuous_ofReal.measurable
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc a b := by
    dsimp only [S]
    rw [Set.image_image]
  rwa [himage] at h
theorem semicircles_inter_subset :
    ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t| < 2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, Complex.exp_neg, Complex.exp_pi_mul_I]
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (Complex.exp (t * Complex.I)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← Complex.image_exp_Ioc_eq_sphere]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos])
      Real.pi_pos.le]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg,
    lintegral_circleArc _ _ (by linarith [Real.pi_pos]) g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet,
    Set.Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos]) Real.pi_pos.le]
end EHP
end

section
open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal
namespace EHP
theorem lintegral_unitCircle_Ioc (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, g ξ ∂(μH[1] : Measure ℂ) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [lintegral_unitCircle g hg, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  let G : Real.Angle → ℝ≥0∞ := fun θ => g (θ.toCircle : ℂ)
  have H₀ := AddCircle.lintegral_preimage (2 * Real.pi) 0 G
  have Hπ := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi) G
  have H := Hπ.trans H₀.symm
  simpa only [G, Real.Angle.toCircle_coe, Circle.coe_exp, circleMap, zero_add,
    Complex.ofReal_one, one_mul, show -Real.pi + 2 * Real.pi = Real.pi by ring] using! H
def unitCircleProbability : Measure ℂ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1)
theorem unitCircle_measure : μH[1] (sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  have H := lintegral_unitCircle_Ioc (fun _ => (1 : ℝ≥0∞)) measurable_const
  simpa only [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero] using H
instance unitCircleProbability_isProbabilityMeasure : IsProbabilityMeasure unitCircleProbability := by
  constructor
  rw [unitCircleProbability, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    unitCircle_measure, ENNReal.inv_mul_cancel
      (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top]
theorem map_circleMap_angular_volume :
    Measure.map (circleMap (0 : ℂ) 1) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      (μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (continuous_circleMap 0 1).measurable]
  exact (lintegral_unitCircle_Ioc g hg).symm
end EHP
end

section
open MeasureTheory Complex Metric Set Filter
open scoped ENNReal Topology
namespace EHP
instance unitCircleProbability_nullSingletonClass : NullSingletonClass unitCircleProbability := by
  letI : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  unfold unitCircleProbability
  constructor
  intro z
  simp only [Measure.smul_apply, measure_singleton, smul_zero]
theorem integral_unitCircleProbability_eq_circleAverage (g : ℂ → ℝ) (hg : Measurable g) :
    (∫ ξ, g ξ ∂unitCircleProbability) = Real.circleAverage g 0 1 := by
  rw [unitCircleProbability, integral_smul_measure, ← map_circleMap_angular_volume,
    integral_map (continuous_circleMap 0 1).measurable.aemeasurable hg.aestronglyMeasurable]
  simp only [Real.circleAverage, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
theorem integrable_unitCircleProbability_of_circleIntegrable (g : ℂ → ℝ)
    (hg : Measurable g) (hi : CircleIntegrable g 0 1) :
    Integrable g unitCircleProbability := by
  unfold unitCircleProbability
  apply Integrable.smul_measure
  · rw [← map_circleMap_angular_volume]
    apply (integrable_map_measure hg.aestronglyMeasurable
      (continuous_circleMap 0 1).measurable.aemeasurable).mpr
    exact hi.1
  · exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos))
theorem unit_mobius_denominator_norm (v ξ : ℂ) (hv : ‖v‖ = 1) :
    ‖1 - ξ * v‖ = ‖ξ - v⁻¹‖ := by
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
  have he : (ξ - v⁻¹) * v = -(1 - ξ * v) := by
    rw [sub_mul, inv_mul_cancel₀ hv0]
    ring
  calc
    _ = ‖(ξ - v⁻¹) * v‖ := by rw [he, norm_neg]
    _ = _ := by rw [norm_mul, hv, mul_one]
end EHP
end

section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
namespace EHP
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k
theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, Real.circleAverage, sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp
theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
  <;> ring
theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, fourier_two_pi_one, pow_succ]
theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
    rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp
theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]
theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) =
        Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring
end EHP
end

open Complex Metric Set Filter MeasureTheory
open scoped ENNReal Topology

namespace EHP

/-- Keep the constant and the first Taylor coefficient in the mean square on
the unit circle. -/
theorem first_two_taylor_coefficients_le_circle_mean (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) 1)) :
    ‖f 0‖^2 + ‖deriv f 0‖^2 ≤ Real.circleAverage (fun z => ‖f z‖^2) 0 1 := by
  have h := analytic_circle_parseval f 1 zero_lt_one hf
  have hl := h.summable.sum_le_tsum (Finset.range 2) (fun i _ => by positivity)
  rw [h.tsum_eq] at hl
  simpa [Finset.sum_range_succ,iteratedDeriv_one] using hl

/-- The value at z is the factor by which a pair of critical values changes
its separation to the power x under the target Möbius map. -/
def mobiusPairKernel (v₁ v₂ : ℂ) (x : ℝ) (z : ℂ) : ℝ :=
  (‖1-z*v₁‖ * ‖1-z*v₂‖)^(-x)

private theorem radial_pair_first_coefficient (v₁ v₂ : ℂ) (hu₁ : ‖v₁‖=1)
    (hu₂ : ‖v₂‖=1) (x r : ℝ) (hr : 0<r) (hr1 : r<1) :
    ENNReal.ofReal (1+r^2*x^2*(1-(‖v₁-v₂‖/2)^2)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x ((r:ℂ)*z)) ∂unitCircleProbability := by
  let g (v z : ℂ) := (1-z*((r:ℂ)*v))^((-x/2:ℝ):ℂ)
  let f : ℂ → ℂ := fun z => g v₁ z * g v₂ z
  have hg (v : ℂ) (hv : ‖v‖=1) : AnalyticOnNhd ℂ (g v) (closedBall 0 1) := by
    apply AnalyticOnNhd.cpow (analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const))
      analyticOnNhd_const
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    apply Complex.mem_slitPlane_iff.mpr
    left
    have h := Complex.re_le_norm (z*((r:ℂ)*v))
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one] at h
    change 0 < (1-z*((r:ℂ)*v)).re
    simp only [sub_re, one_re]
    linarith only [h,mul_le_mul_of_nonneg_right hz' hr.le,hr1]
  have hfa : AnalyticOnNhd ℂ f (closedBall 0 1) := (hg v₁ hu₁).mul (hg v₂ hu₂)
  have hg0 (v : ℂ) : g v 0 = 1 := by simp [g]
  have hgd (v : ℂ) : HasDerivAt (g v) (((x/2:ℝ):ℂ)*((r:ℂ)*v)) 0 := by
    have hbase := (hasDerivAt_const (0:ℂ) (1:ℂ)).sub ((hasDerivAt_id (0:ℂ)).mul_const ((r:ℂ)*v))
    have h := hbase.cpow_const (c:=((-x/2:ℝ):ℂ)) (by simp)
    convert h using 1 <;> simp [g] <;> push_cast <;> ring
  have hd : deriv f 0=((r*x/2:ℝ):ℂ)*(v₁+v₂) := by
    have h := ((hgd v₁).mul (hgd v₂)).deriv
    change deriv (g v₁ * g v₂) 0 = _
    rw [h,hg0,hg0]; push_cast; ring
  have hp := parallelogram_law_with_norm ℝ v₁ v₂
  rw [hu₁,hu₂] at hp
  have hnorm : ‖deriv f 0‖^2 = r^2*x^2*(1-(‖v₁-v₂‖/2)^2) := by
    rw [hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    linear_combination (r*x/2)^2 * hp
  have hf0 : f 0=1 := by simp [f,hg0]
  have hlow := first_two_taylor_coefficients_le_circle_mean f hfa
  rw [hf0,norm_one,one_pow,hnorm] at hlow
  let K := fun z : ℂ => mobiusPairKernel v₁ v₂ x ((r:ℂ)*z)
  have hid (z : ℂ) : ‖f z‖^2 = K z := by
    simp only [f,g,K,mobiusPairKernel,norm_mul,Complex.norm_cpow_real,
      show ∀ v : ℂ, z*((r:ℂ)*v)=(r:ℂ)*z*v from fun v => by ring]
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ←Real.rpow_natCast _ 2,
      ←Real.rpow_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    congr 1; ring
  have hm : Measurable K := by dsimp [K,mobiusPairKernel]; fun_prop
  have hi : Integrable K unitCircleProbability := by
    apply integrable_unitCircleProbability_of_circleIntegrable K hm
    apply ContinuousOn.circleIntegrable zero_le_one
    have hcont := (hfa.continuousOn.mono sphere_subset_closedBall).norm.pow 2
    exact hcont.congr (fun z _ => (hid z).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun z =>
    Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)),
    integral_unitCircleProbability_eq_circleAverage K hm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [hid] using hlow

private theorem radial_unit_chord_lower (u : ℂ) (hu : ‖u‖=1) (r : ℝ) (hr : 0 ≤ r) :
    Real.sqrt r * ‖1-u‖ ≤ ‖1-(r:ℂ)*u‖ := by
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt hr,← Complex.real_smul,norm_sub_sq_real,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu,norm_one]
  nlinarith only [sq_nonneg (1-r)]

/-- Radial dilation of the analytic kernel controls its boundary integral.
Only the two poles have to be removed, even when the boundary integral is infinite. -/
theorem mobius_pair_radial_lintegral_le (v₁ v₂ : ℂ) (hu₁ : ‖v₁‖=1)
    (hu₂ : ‖v₂‖=1) (x : ℝ) (hx : 0≤x) (r : ℝ) (hr : 0<r) :
    ENNReal.ofReal (r^x) *
        (∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x ((r:ℂ)*z)) ∂unitCircleProbability) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x z) ∂unitCircleProbability := by
  have hunit : ∀ᵐ z ∂unitCircleProbability, ‖z‖=1 := by
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (isClosed_sphere (x:=(0:ℂ)) (ε:=1)).measurableSet] with z hz
    simpa only [mem_sphere,dist_zero_right] using hz
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (mobiusPairKernel v₁ v₂ x ((r:ℂ)*z))) := by
    dsimp [mobiusPairKernel]; fun_prop
  rw [←lintegral_const_mul _ hm]
  apply lintegral_mono_ae
  filter_upwards [hunit,unitCircleProbability.ae_ne v₁⁻¹,unitCircleProbability.ae_ne v₂⁻¹]
    with z hz hp₁ hp₂
  have hpos (v : ℂ) (hv : ‖v‖=1) (hne : z≠v⁻¹) : 0<‖1-z*v‖ := by
    rw [unit_mobius_denominator_norm v z hv]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hden := mul_pos (hpos v₁ hu₁ hp₁) (hpos v₂ hu₂ hp₂)
  have hfact (v : ℂ) (h : ‖v‖=1) := radial_unit_chord_lower (z*v) (by rw [norm_mul,hz,h,one_mul]) r hr.le
  have hpair := mul_le_mul (hfact v₁ hu₁) (hfact v₂ hu₂) (by positivity) (norm_nonneg _)
  rw [show Real.sqrt r*‖1-z*v₁‖*(Real.sqrt r*‖1-z*v₂‖) =
        (Real.sqrt r)^2*(‖1-z*v₁‖*‖1-z*v₂‖) by ring, Real.sq_sqrt hr.le] at hpair
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hr hden) hpair (neg_nonpos.mpr hx)
  rw [Real.mul_rpow hr.le hden.le,Real.rpow_neg hr.le] at hpow
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  apply ENNReal.ofReal_le_ofReal
  unfold mobiusPairKernel
  simp only [mul_assoc]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos hr x).ne',one_mul]

/-- The mean magnification on the unit circle retains the first coefficient.
Both poles have measure zero. The comparison with interior radii also
applies when the boundary integral is infinite. -/
theorem mobius_pair_mean_first_coefficient (v₁ v₂ : ℂ) (hu₁ : ‖v₁‖=1)
    (hu₂ : ‖v₂‖=1) (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (1+x^2*(1-(‖v₁-v₂‖/2)^2)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x z) ∂unitCircleProbability := by
  let B := ∫⁻ z : ℂ, ENNReal.ofReal (mobiusPairKernel v₁ v₂ x z) ∂unitCircleProbability
  let c := x^2*(1-(‖v₁-v₂‖/2)^2)
  have hrad (r : ℝ) (hr : 0<r) (hr1 : r<1) :
      ENNReal.ofReal (r^x*(1+r^2*c)) ≤ B := by
    have hlow := radial_pair_first_coefficient v₁ v₂ hu₁ hu₂ x r hr hr1
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    have hc : 1+r^2*c=1+r^2*x^2*(1-(‖v₁-v₂‖/2)^2) := by dsimp [c]; ring
    rw [hc]
    exact (mul_le_mul' (le_refl (ENNReal.ofReal (r^x))) hlow).trans
      (mobius_pair_radial_lintegral_le v₁ v₂ hu₁ hu₂ x hx r hr)
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r^x*(1+r^2*c))) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (1+c))) := by
    have hcont : ContinuousAt (fun r : ℝ => r^x*(1+r^2*c)) 1 :=
      (Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)).mul
        (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
    simpa only [Function.comp_def,Real.one_rpow,one_pow,one_mul] using
      ((ENNReal.continuous_ofReal.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds)
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (a:=0) (b:=1) zero_lt_one] with r hr
  exact hrad r hr.1 hr.2

end EHP
end

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro a b ha hb t ht
  exact EHP.mobius_pair_mean_first_coefficient a b ha hb t ht
