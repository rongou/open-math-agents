import OMAStatements.S_mo_513626
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open MeasureTheory OMA.S_mo_513626

namespace OMA.S513626

universe u

abbrev T := ULift.{u} (UnitAddCircle × UnitAddCircle)
abbrev A := C(T.{u}, ℂ)

instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

def d1 : C(UnitAddCircle, T.{u}) :=
  ⟨fun x => ⟨(x, x)⟩, Homeomorph.ulift.symm.continuous.comp (continuous_id.prodMk continuous_id)⟩

noncomputable def d2 : C(UnitAddCircle, T.{u}) :=
  ⟨fun x => ⟨(x, x + (↑(1 / 2 : ℝ) : UnitAddCircle))⟩,
    Homeomorph.ulift.symm.continuous.comp (continuous_id.prodMk (continuous_id.add continuous_const))⟩

lemma int_line (l : C(UnitAddCircle, T)) (f : A) : Integrable (fun x => f (l x)) volume :=
  (f.continuous.comp l.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma mean_bd (l : C(UnitAddCircle, T)) (f : A) : ‖∫ x, f (l x)‖ ≤ 1 * ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle)) (C := ‖f‖)
    (ae_of_all _ fun x => f.norm_coe_le_norm (l x))

noncomputable def μ (l : C(UnitAddCircle, T)) : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ⟨⟨fun f => ∫ x, f (l x), fun f g => integral_add (int_line l f) (int_line l g)⟩,
      fun c f => integral_smul c (fun x => f (l x))⟩ 1 (mean_bd l)

lemma conj_mul_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]; exact Complex.conj_mul' z

lemma μ_state (l : C(UnitAddCircle, T)) : IsState (μ l) := by
  refine ⟨by simp [μ], fun f => ?_⟩
  have hi := int_line l (star f * f)
  have him := integral_im hi
  have hre := integral_re hi
  simp only [RCLike.im_eq_complex_im, RCLike.re_eq_complex_re] at him hre
  change ((∫ x, (star f * f) (l x)).im = 0) ∧ 0 ≤ (∫ x, (star f * f) (l x)).re
  rw [← him, ← hre]
  refine ⟨?_, integral_nonneg fun x => ?_⟩
  · rw [show (fun x => ((star f * f) (l x)).im) = fun _ => (0 : ℝ) from funext fun x => by
      change (star (f (l x)) * f (l x)).im = 0; rw [conj_mul_norm_sq, Complex.ofReal_im], integral_zero]
  · change 0 ≤ (star (f (l x)) * f (l x)).re
    rw [conj_mul_norm_sq]; exact sq_nonneg _

noncomputable def χ : C(UnitAddCircle, ℂ) :=
  ⟨fun x => (AddCircle.toCircle x : ℂ), continuous_subtype_val.comp AddCircle.continuous_toCircle⟩

lemma norm_χ (x : UnitAddCircle) : ‖χ x‖ = 1 := Circle.norm_coe (AddCircle.toCircle x)

lemma χ_inj : Function.Injective χ := fun _ _ h =>
  AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

lemma χ_add (x y : UnitAddCircle) : χ (x + y) = χ x * χ y := by
  change (AddCircle.toCircle (x + y) : ℂ) = _; rw [AddCircle.toCircle_add, Circle.coe_mul]; rfl

lemma χ_half : χ (↑(1 / 2 : ℝ) : UnitAddCircle) = -1 := by
  change (AddCircle.toCircle (↑(1 / 2 : ℝ) : UnitAddCircle) : ℂ) = -1
  have h : 2 * Real.pi / 1 * (1 / 2) = Real.pi := by ring
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, h, Complex.exp_pi_mul_I]

lemma χ_shift (x : UnitAddCircle) : χ (x + (↑(1 / 2 : ℝ) : UnitAddCircle)) = -χ x := by
  rw [χ_add, χ_half, mul_neg, mul_one]

lemma χ_pow (x : UnitAddCircle) (k : ℕ) : χ x ^ k = χ (k • x) := by
  change (AddCircle.toCircle x : ℂ) ^ k = (AddCircle.toCircle (k • x) : ℂ)
  rw [AddCircle.toCircle_nsmul, Circle.coe_pow]

noncomputable def u1 : A.{u} := χ.comp ⟨fun x => x.down.1, continuous_fst.comp Homeomorph.ulift.continuous⟩
noncomputable def u2 : A.{u} := χ.comp ⟨fun x => x.down.2, continuous_snd.comp Homeomorph.ulift.continuous⟩

lemma mem_unitary (f : A) (hf : ∀ x, ‖f x‖ = 1) : f ∈ unitary A := by
  constructor <;> (ext x; first | (change star (f x) * f x = 1; rw [conj_mul_norm_sq, hf]; norm_num) | (change f x * star (f x) = 1; rw [mul_comm, conj_mul_norm_sq, hf]; norm_num))

lemma gen : (StarAlgebra.adjoin ℂ ({u1, u2} : Set A)).topologicalClosure = ⊤ := by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  by_cases h1 : x.down.1 = y.down.1
  · exact ⟨⇑u2, ⟨u2, StarAlgebra.mem_adjoin_of_mem ℂ (by simp), rfl⟩,
      fun h => hxy (Homeomorph.ulift.injective (Prod.ext h1 (χ_inj h)))⟩
  · exact ⟨⇑u1, ⟨u1, StarAlgebra.mem_adjoin_of_mem ℂ (by simp), rfl⟩,
      fun h => h1 (χ_inj h)⟩

noncomputable def sep : A := (1 / 2 : ℂ) • (1 - star u1 * u2)

lemma sep_norm : ‖sep‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
  change ‖(1 / 2 : ℂ) * (1 - star (χ x.down.1) * χ x.down.2)‖ ≤ 1
  rw [norm_mul]
  calc _ ≤ ‖(1 / 2 : ℂ)‖ * (‖(1 : ℂ)‖ + ‖star (χ x.down.1) * χ x.down.2‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ = 1 := by norm_num [norm_mul, norm_star, norm_χ]

lemma moment_zero (k : ℕ) (hk : k ≠ 0) : (∫ x : UnitAddCircle, χ x ^ k) = 0 := by
  apply integral_eq_zero_of_add_right_eq_neg (g := (↑(1 / (2 * (k : ℝ)) : ℝ) : UnitAddCircle))
  have hh : k • (↑(1 / (2 * (k : ℝ)) : ℝ) : UnitAddCircle) = (↑(1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    congr 1; field_simp
  intro x
  rw [χ_pow, nsmul_add, hh, χ_add, χ_half, mul_neg, mul_one, χ_pow]

lemma agree (m n : ℕ) : μ d1.{u} (u1 ^ m * u2 ^ n) = μ d2.{u} (u1 ^ m * u2 ^ n) := by
  by_cases h0 : m + n = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := ⟨by omega, by omega⟩
    simp [μ]
  have hl (x : UnitAddCircle) : (u1.{u} ^ m * u2.{u} ^ n) (d1.{u} x) = χ x ^ (m + n) := by
    change χ x ^ m * χ x ^ n = _; rw [pow_add]
  have hr (x : UnitAddCircle) : (u1.{u} ^ m * u2.{u} ^ n) (d2.{u} x) = (-1 : ℂ) ^ n • χ x ^ (m + n) := by
    change χ x ^ m * χ (x + (↑(1 / 2 : ℝ) : UnitAddCircle)) ^ n = _
    rw [χ_shift, ← neg_one_mul (χ x), mul_pow, pow_add, smul_eq_mul]; ring
  change (∫ x, (u1 ^ m * u2 ^ n) (d1 x)) = ∫ x, (u1 ^ m * u2 ^ n) (d2 x)
  rw [integral_congr_ae (ae_of_all _ hl), integral_congr_ae (ae_of_all _ hr),
    integral_smul, moment_zero _ h0, smul_zero]

lemma sing : Singular ({μ d1} : Set (A.{u} →L[ℂ] ℂ)) (-μ d2) := by
  rintro ψ ⟨δ, hδ, hcl⟩
  obtain rfl : δ = μ d1 := by simpa using hδ
  have hs1 (x : UnitAddCircle) : sep.{u} (d1.{u} x) = 0 := by
    change (1 / 2 : ℂ) * (1 - star (χ x) * χ x) = 0
    rw [conj_mul_norm_sq, norm_χ]; norm_num
  have hs2 (x : UnitAddCircle) : sep.{u} (d2.{u} x) = 1 := by
    change (1 / 2 : ℂ) * (1 - star (χ x) * χ (x + (↑(1 / 2 : ℝ) : UnitAddCircle))) = 1
    rw [χ_shift, mul_neg, conj_mul_norm_sq, norm_χ]; norm_num
  have hz : ψ sep = 0 := closure_minimal (fun η hη => by
    obtain ⟨t, ht⟩ := hη; change η sep = 0; rw [ht]
    change ∫ x, sep.{u} (d1.{u} x) * t (d1.{u} x) = 0
    rw [show (fun x => sep.{u} (d1.{u} x) * t (d1.{u} x)) = fun _ => 0 from funext fun x => by rw [hs1, zero_mul], integral_zero])
    (isClosed_eq (ContinuousLinearMap.apply ℂ ℂ sep).continuous continuous_const) hcl
  have h2 : μ d2.{u} sep.{u} = 1 := by
    change ∫ x, sep.{u} (d2.{u} x) = 1; rw [show (fun x => sep.{u} (d2.{u} x)) = fun _ => 1 from funext hs2]; simp
  have hn : ‖-μ d2‖ ≤ 1 := by rw [norm_neg]; exact LinearMap.mkContinuous_norm_le _ zero_le_one (mean_bd d2)
  refine hn.trans ?_
  have hle := (-μ d2 - ψ).unit_le_opNorm sep sep_norm
  rw [sub_apply, neg_apply, hz, h2] at hle
  simpa using hle

end OMA.S513626

open OMA.S513626

universe u

private theorem disproofU : ¬ (type_of% @OMA.S_mo_513626.main.{u}) := by
  intro h
  have r := h A.{u} 1 (by simp)
    ⟨u1, mem_unitary u1 (fun x => norm_χ x.down.1)⟩
    ⟨u2, mem_unitary u2 (fun x => norm_χ x.down.2)⟩
    (by simp [mul_comm]) gen {μ d1} isClosed_singleton (convex_singleton _)
    (fun ψ hψ => by simpa [Set.mem_singleton_iff.mp hψ] using μ_state d1)
    (μ d1) (-μ d2) ⟨μ d1, by simp, subset_closure ⟨1, fun _ => by simp⟩⟩ sing
    (fun m n => by rw [← sub_eq_add_neg, sub_apply, sub_eq_zero]; exact agree.{u} m n)
  have bad := r.1 0 0
  simp [μ] at bad

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513626.main) := disproofU
