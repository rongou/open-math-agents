import OMAStatements.S_mo_283979
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

-- Problem: Expected Largest Area with Random Lines
-- Upstream: formal-conjectures statements/mo-283979.lean:0 (declaration OMA.S_mo_283979.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open Set MeasureTheory Filter
open scoped Topology

namespace OMA.Sol283979
open OMA.S_mo_283979

def slab (a w : ℝ → ℝ) : Set Plane :=
  {z | z.1 ∈ Icc (0:ℝ) 1 ∧ a z.1 ≤ z.2 ∧ z.2 ≤ a z.1 + w z.1}

lemma slab_closed {a w : ℝ → ℝ} (ha : Continuous a) (hw : Continuous w) :
    IsClosed (slab a w) := by
  have h1 : IsClosed {z : Plane | z.1 ∈ Icc (0:ℝ) 1} := isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {z : Plane | a z.1 ≤ z.2} :=
    isClosed_le (ha.comp continuous_fst) continuous_snd
  have h3 : IsClosed {z : Plane | z.2 ≤ a z.1 + w z.1} :=
    isClosed_le continuous_snd ((ha.comp continuous_fst).add (hw.comp continuous_fst))
  exact h1.inter (h2.inter h3)

lemma volume_slab {a w : ℝ → ℝ} (ha : Continuous a) (hw : Continuous w) :
    volume (slab a w) = ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (w x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (slab_closed ha hw).measurableSet,
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hx]
    have : Prod.mk x ⁻¹' slab a w = Icc (a x) (a x + w x) := by
      ext y
      simp only [slab, mem_preimage, mem_setOf_eq, mem_Icc]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [this, Real.volume_Icc]
    congr 1
    ring
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' slab a w = ∅ := by
      ext y
      simp only [slab, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun h => hx h.1
    rw [this, measure_empty]

lemma lint_one_sub {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (c * (1 - x)) = ENNReal.ofReal (c / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    have h1 : ∫ x in (0:ℝ)..1, (1 - x) = 1 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => x)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
      simp
      norm_num
    rw [h1]
    ring
  · exact (by fun_prop : Continuous fun x : ℝ => c * (1 - x)).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg hc (by linarith [hx.2])

lemma lint_id {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (c * x) = ENNReal.ofReal (c / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  · exact (by fun_prop : Continuous fun x : ℝ => c * x).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg hc hx.1

lemma vol_pre_le {φ : Plane → Plane} (hφ : MeasurePreserving φ volume volume)
    {D S : Set Plane} (hS : MeasurableSet S) (h : D ⊆ S) :
    volume (φ ⁻¹' D) ≤ volume S :=
  (measure_mono (preimage_mono h)).trans (hφ.measure_preimage hS.nullMeasurableSet).le

lemma strip_u {u u' v : ℝ} (h : u ≤ u') :
    symmDiff (stripCap u v) (stripCap u' v) ⊆
      slab (fun x => (1 - x) * u + x * v) (fun x => (u' - u) * (1 - x)) := by
  rintro ⟨x, y⟩ hz
  simp only [mem_symmDiff, stripCap, box, slab, mem_setOf_eq, mem_prod, mem_Icc] at hz ⊢
  rcases hz with ⟨⟨hb, h1⟩, hn⟩ | ⟨⟨hb, h1⟩, hn⟩
  · exact absurd ⟨hb, by nlinarith [hb.1.2]⟩ hn
  · have h' : ¬ y ≤ (1 - x) * u + x * v := fun h' => hn ⟨hb, h'⟩
    push_neg at h'
    exact ⟨hb.1, by linarith, by nlinarith⟩

lemma strip_v {u v v' : ℝ} (h : v ≤ v') :
    symmDiff (stripCap u v) (stripCap u v') ⊆
      slab (fun x => (1 - x) * u + x * v) (fun x => (v' - v) * x) := by
  rintro ⟨x, y⟩ hz
  simp only [mem_symmDiff, stripCap, box, slab, mem_setOf_eq, mem_prod, mem_Icc] at hz ⊢
  rcases hz with ⟨⟨hb, h1⟩, hn⟩ | ⟨⟨hb, h1⟩, hn⟩
  · exact absurd ⟨hb, by nlinarith [hb.1.1]⟩ hn
  · have h' : ¬ y ≤ (1 - x) * u + x * v := fun h' => hn ⟨hb, h'⟩
    push_neg at h'
    exact ⟨hb.1, by linarith, by nlinarith⟩

lemma tri_v {u v v' : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (h : v ≤ v') :
    symmDiff (triangleCap u v) (triangleCap u v') ⊆
      slab (fun x => v * (u - x) / u) (fun x => (v' - v) * (1 - x)) := by
  rintro ⟨x, y⟩ hz
  simp only [mem_symmDiff, triangleCap, box, slab, mem_setOf_eq, mem_prod, mem_Icc] at hz ⊢
  rcases hz with ⟨⟨hb, -, hv0, h1⟩, hn⟩ | ⟨⟨hb, -, hv0, h1⟩, hn⟩
  · exfalso
    apply hn
    have hxu : x ≤ u := by nlinarith [hb.2.1]
    refine ⟨hb, hu, lt_of_lt_of_le hv0 h, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hxu (sub_nonneg.2 h)]
  · refine ⟨hb.1, ?_, ?_⟩
    · rw [div_le_iff₀ hu]
      by_cases hv0' : 0 < v
      · have h' : ¬ v * x + u * y ≤ u * v := fun h' => hn ⟨hb, hu, hv0', h'⟩
        push_neg at h'
        nlinarith
      · have : v = 0 := le_antisymm (not_lt.1 hv0') hv
        subst this
        nlinarith [hb.2.1]
    · have e : v * (u - x) / u + (v' - v) * (1 - x) = (v * (u - x) + (v' - v) * (1 - x) * u) / u := by
        field_simp
      rw [e, le_div_iff₀ hu]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) hb.1.1) (sub_nonneg.2 hu1)]

end OMA.Sol283979

namespace OMA.Sol283979
open OMA.S_mo_283979

lemma mp_one_sub : MeasurePreserving (fun x : ℝ => 1 - x) volume volume := by
  have h1 : MeasurePreserving (fun x : ℝ => -1 * x) volume volume :=
    ⟨measurable_const_mul _, by rw [Real.map_volume_mul_left (by norm_num)]; simp⟩
  have h2 := (measurePreserving_add_left (volume : Measure ℝ) 1).comp h1
  have e : (fun x : ℝ => 1 - x) = (fun x => 1 + x) ∘ (fun x : ℝ => -1 * x) := by
    funext x
    simp only [Function.comp]
    ring
  rw [e]
  exact h2

lemma mp_swap : MeasurePreserving (Prod.swap : Plane → Plane) volume volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

lemma mp_reflectX : MeasurePreserving reflectX volume volume := by
  have h : reflectX = Prod.map (fun x : ℝ => 1 - x) id := rfl
  rw [h, Measure.volume_eq_prod]
  exact mp_one_sub.prod (MeasurePreserving.id volume)

lemma mp_reflectY : MeasurePreserving reflectY volume volume := by
  have h : reflectY = Prod.map id (fun x : ℝ => 1 - x) := rfl
  rw [h, Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod mp_one_sub

lemma mp_reflectXY : MeasurePreserving reflectXY volume volume := by
  have h : reflectXY = Prod.map (fun x : ℝ => 1 - x) (fun x : ℝ => 1 - x) := rfl
  rw [h, Measure.volume_eq_prod]
  exact mp_one_sub.prod mp_one_sub

lemma tri_swap (u v : ℝ) : triangleCap u v = Prod.swap ⁻¹' triangleCap v u := by
  ext ⟨x, y⟩
  simp only [triangleCap, box, mem_setOf_eq, mem_preimage, Prod.swap_prod_mk, mem_prod]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩ <;> exact ⟨⟨h2, h1⟩, h4, h3, by linarith⟩

lemma T_v {φ : Plane → Plane} (hφ : MeasurePreserving φ volume volume) {u v v' : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hv' : v' ∈ Icc (0:ℝ) 1) :
    volume (φ ⁻¹' symmDiff (triangleCap u v) (triangleCap u v')) ≤
      ENNReal.ofReal (|v - v'| / 2) := by
  wlog h : v ≤ v' generalizing v v'
  · rw [symmDiff_comm, abs_sub_comm]
    exact this hv' hv (not_le.1 h).le
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · have : symmDiff (triangleCap u v) (triangleCap u v') = ∅ := by
      ext z
      simp [triangleCap, ← h0]
    rw [this, preimage_empty, measure_empty]
    exact bot_le
  · calc _ ≤ volume (slab (fun x => v * (u - x) / u) (fun x => (v' - v) * (1 - x))) :=
          vol_pre_le hφ (slab_closed (by fun_prop) (by fun_prop)).measurableSet
            (tri_v h0 hu.2 hv.1 h)
      _ = ENNReal.ofReal ((v' - v) / 2) := by
          rw [volume_slab (by fun_prop) (by fun_prop), lint_one_sub (by linarith)]
      _ = _ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]

lemma T_u {φ : Plane → Plane} (hφ : MeasurePreserving φ volume volume) {u u' v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hu' : u' ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    volume (φ ⁻¹' symmDiff (triangleCap u v) (triangleCap u' v)) ≤
      ENNReal.ofReal (|u - u'| / 2) := by
  rw [tri_swap u v, tri_swap u' v, ← preimage_symmDiff, ← preimage_comp]
  exact T_v (mp_swap.comp hφ) hv hu hu'

lemma S_u {φ : Plane → Plane} (hφ : MeasurePreserving φ volume volume) (u u' v : ℝ) :
    volume (φ ⁻¹' symmDiff (stripCap u v) (stripCap u' v)) ≤
      ENNReal.ofReal (|u - u'| / 2) := by
  wlog h : u ≤ u' generalizing u u'
  · rw [symmDiff_comm, abs_sub_comm]
    exact this u' u (not_le.1 h).le
  calc _ ≤ volume (slab (fun x => (1 - x) * u + x * v) (fun x => (u' - u) * (1 - x))) :=
        vol_pre_le hφ (slab_closed (by fun_prop) (by fun_prop)).measurableSet (strip_u h)
    _ = ENNReal.ofReal ((u' - u) / 2) := by
        rw [volume_slab (by fun_prop) (by fun_prop), lint_one_sub (by linarith)]
    _ = _ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]

lemma S_v {φ : Plane → Plane} (hφ : MeasurePreserving φ volume volume) (u v v' : ℝ) :
    volume (φ ⁻¹' symmDiff (stripCap u v) (stripCap u v')) ≤
      ENNReal.ofReal (|v - v'| / 2) := by
  wlog h : v ≤ v' generalizing v v'
  · rw [symmDiff_comm, abs_sub_comm]
    exact this v' v (not_le.1 h).le
  calc _ ≤ volume (slab (fun x => (1 - x) * u + x * v) (fun x => (v' - v) * x)) :=
        vol_pre_le hφ (slab_closed (by fun_prop) (by fun_prop)).measurableSet (strip_v h)
    _ = ENNReal.ofReal ((v' - v) / 2) := by
        rw [volume_slab (by fun_prop) (by fun_prop), lint_id (by linarith)]
    _ = _ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]

lemma both_of {B : ℝ → ℝ → Set Plane} {φ : Plane → Plane} {u v u' v' : ℝ}
    (hU : volume (φ ⁻¹' symmDiff (B u v) (B u' v)) ≤ ENNReal.ofReal (|u - u'| / 2))
    (hV : volume (φ ⁻¹' symmDiff (B u' v) (B u' v')) ≤ ENNReal.ofReal (|v - v'| / 2)) :
    volume (φ ⁻¹' symmDiff (B u v) (B u' v')) ≤
      ENNReal.ofReal ((|u - u'| + |v - v'|) / 2) := by
  calc _ ≤ volume (φ ⁻¹' symmDiff (B u v) (B u' v) ∪ φ ⁻¹' symmDiff (B u' v) (B u' v')) := by
        rw [← preimage_union]
        exact measure_mono (preimage_mono (symmDiff_triangle _ _ _))
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (|u - u'| / 2) + ENNReal.ofReal (|v - v'| / 2) := add_le_add hU hV
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

lemma cap_diff (s : Fin 6) {u v u' v' : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hu' : u' ∈ Icc (0:ℝ) 1) (hv' : v' ∈ Icc (0:ℝ) 1) :
    volume (symmDiff (cap s u v) (cap s u' v')) ≤
      ENNReal.ofReal ((|u - u'| + |v - v'|) / 2) := by
  have hX : ∀ A : Set Plane, reflectX '' A = reflectX ⁻¹' A := fun A =>
    congrFun (image_eq_preimage_of_inverse (f := reflectX) (g := reflectX)
      (fun z => by simp [reflectX]) (fun z => by simp [reflectX])) A
  have hY : ∀ A : Set Plane, reflectY '' A = reflectY ⁻¹' A := fun A =>
    congrFun (image_eq_preimage_of_inverse (f := reflectY) (g := reflectY)
      (fun z => by simp [reflectY]) (fun z => by simp [reflectY])) A
  have hXY : ∀ A : Set Plane, reflectXY '' A = reflectXY ⁻¹' A := fun A =>
    congrFun (image_eq_preimage_of_inverse (f := reflectXY) (g := reflectXY)
      (fun z => by simp [reflectXY]) (fun z => by simp [reflectXY])) A
  have key : ∀ φ : Plane → Plane, MeasurePreserving φ volume volume →
      volume (φ ⁻¹' symmDiff (triangleCap u v) (triangleCap u' v')) ≤
        ENNReal.ofReal ((|u - u'| + |v - v'|) / 2) := fun φ hφ =>
    both_of (T_u hφ hu hu' hv) (T_v hφ hu' hv hv')
  have keyS : ∀ φ : Plane → Plane, MeasurePreserving φ volume volume →
      volume (φ ⁻¹' symmDiff (stripCap u v) (stripCap u' v')) ≤
        ENNReal.ofReal ((|u - u'| + |v - v'|) / 2) := fun φ hφ =>
    both_of (S_u hφ u u' v) (S_v hφ u' v v')
  fin_cases s
  · exact key id (MeasurePreserving.id volume)
  · change volume (symmDiff (reflectX '' triangleCap u v) (reflectX '' triangleCap u' v')) ≤ _
    rw [hX, hX, ← preimage_symmDiff]
    exact key _ mp_reflectX
  · change volume (symmDiff (reflectY '' triangleCap u v) (reflectY '' triangleCap u' v')) ≤ _
    rw [hY, hY, ← preimage_symmDiff]
    exact key _ mp_reflectY
  · change volume (symmDiff (reflectXY '' triangleCap u v) (reflectXY '' triangleCap u' v')) ≤ _
    rw [hXY, hXY, ← preimage_symmDiff]
    exact key _ mp_reflectXY
  · exact keyS id (MeasurePreserving.id volume)
  · change volume (symmDiff (Prod.swap '' stripCap u v) (Prod.swap '' stripCap u' v')) ≤ _
    rw [image_swap_eq_preimage_swap, ← preimage_symmDiff]
    exact keyS _ mp_swap

end OMA.Sol283979

namespace OMA.Sol283979
open OMA.S_mo_283979

noncomputable def dist1 {n : ℕ} (e e' : Ends n) : ℝ :=
  ∑ i, (|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2

def cube (n : ℕ) : Set (Ends n) :=
  (univ.pi fun _ : Fin n => Icc (0:ℝ) 1) ×ˢ (univ.pi fun _ : Fin n => Icc (0:ℝ) 1)

lemma dist1_nonneg {n : ℕ} (e e' : Ends n) : 0 ≤ dist1 e e' :=
  Finset.sum_nonneg fun i _ => by positivity

lemma dist1_comm {n : ℕ} (e e' : Ends n) : dist1 e e' = dist1 e' e := by
  unfold dist1
  congr 1
  funext i
  rw [abs_sub_comm (e.1 i), abs_sub_comm (e.2 i)]

lemma vol_box : volume box = 1 := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

lemma cell_finite {n : ℕ} (s : Fin n → Fin 6) (e : Ends n) (b : Fin n → Bool) :
    volume (cell s e b) ≠ ⊤ := by
  have h : volume (cell s e b) ≤ volume box := measure_mono fun z hz => hz.1
  rw [vol_box] at h
  exact ne_top_of_le_ne_top ENNReal.one_ne_top h

lemma cell_real_le_one {n : ℕ} (s : Fin n → Fin 6) (e : Ends n) (b : Fin n → Bool) :
    volume.real (cell s e b) ≤ 1 := by
  have h : volume (cell s e b) ≤ volume box := measure_mono fun z hz => hz.1
  rw [vol_box] at h
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

lemma cell_sub {n : ℕ} (s : Fin n → Fin 6) (e e' : Ends n) (b : Fin n → Bool) :
    cell s e b ⊆ cell s e' b ∪
      ⋃ i, symmDiff (cap (s i) (e.1 i) (e.2 i)) (cap (s i) (e'.1 i) (e'.2 i)) := by
  intro z hz
  by_cases h : z ∈ cell s e' b
  · exact Or.inl h
  · right
    have hz' := hz
    simp only [cell, mem_setOf_eq, not_and, not_forall] at h hz'
    obtain ⟨i, hi⟩ := h hz'.1
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [mem_symmDiff]
    have := hz'.2 i
    tauto

lemma cell_vol_le {n : ℕ} (s : Fin n → Fin 6) {e e' : Ends n} (he : e ∈ cube n)
    (he' : e' ∈ cube n) (b : Fin n → Bool) :
    volume (cell s e b) ≤ volume (cell s e' b) + ENNReal.ofReal (dist1 e e') := by
  simp only [cube, mem_prod, Set.mem_pi, mem_univ, true_implies, forall_const] at he he'
  calc volume (cell s e b)
      ≤ volume (cell s e' b ∪
          ⋃ i, symmDiff (cap (s i) (e.1 i) (e.2 i)) (cap (s i) (e'.1 i) (e'.2 i))) :=
        measure_mono (cell_sub s e e' b)
    _ ≤ volume (cell s e' b) + volume
          (⋃ i, symmDiff (cap (s i) (e.1 i) (e.2 i)) (cap (s i) (e'.1 i) (e'.2 i))) :=
        measure_union_le _ _
    _ ≤ volume (cell s e' b) +
          ∑ i, volume (symmDiff (cap (s i) (e.1 i) (e.2 i)) (cap (s i) (e'.1 i) (e'.2 i))) := by
        gcongr
        exact measure_iUnion_fintype_le _ _
    _ ≤ volume (cell s e' b) +
          ∑ i, ENNReal.ofReal ((|e.1 i - e'.1 i| + |e.2 i - e'.2 i|) / 2) := by
        gcongr with i
        exact cap_diff (s i) (he.1 i) (he.2 i) (he'.1 i) (he'.2 i)
    _ = _ := by
        rw [dist1, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]

lemma cell_real_le {n : ℕ} (s : Fin n → Fin 6) {e e' : Ends n} (he : e ∈ cube n)
    (he' : e' ∈ cube n) (b : Fin n → Bool) :
    volume.real (cell s e b) ≤ volume.real (cell s e' b) + dist1 e e' := by
  have h := cell_vol_le s he he' b
  rw [measureReal_def, measureReal_def]
  calc (volume (cell s e b)).toReal
      ≤ (volume (cell s e' b) + ENNReal.ofReal (dist1 e e')).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨cell_finite s e' b, ENNReal.ofReal_ne_top⟩) h
    _ = _ := by
        rw [ENNReal.toReal_add (cell_finite s e' b) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (dist1_nonneg e e')]

lemma largest_le {n : ℕ} (s : Fin n → Fin 6) {e e' : Ends n} (he : e ∈ cube n)
    (he' : e' ∈ cube n) : largest s e ≤ largest s e' + dist1 e e' := by
  classical
  unfold largest
  apply Finset.sup'_le
  intro b _
  calc volume.real (cell s e b) ≤ volume.real (cell s e' b) + dist1 e e' :=
        cell_real_le s he he' b
    _ ≤ _ := by
        gcongr
        exact Finset.le_sup' (fun b => volume.real (cell s e' b)) (Finset.mem_univ b)

lemma largest_abs {n : ℕ} (s : Fin n → Fin 6) {e e' : Ends n} (he : e ∈ cube n)
    (he' : e' ∈ cube n) : |largest s e - largest s e'| ≤ dist1 e e' := by
  have h1 := largest_le s he he'
  have h2 := largest_le s he' he
  rw [dist1_comm] at h2
  rw [abs_le]
  constructor <;> linarith

lemma largest_nonneg {n : ℕ} (s : Fin n → Fin 6) (e : Ends n) : 0 ≤ largest s e := by
  classical
  unfold largest
  exact le_trans measureReal_nonneg
    (Finset.le_sup' (fun b => volume.real (cell s e b)) (Finset.mem_univ (fun _ => true)))

lemma largest_le_one {n : ℕ} (s : Fin n → Fin 6) (e : Ends n) : largest s e ≤ 1 := by
  classical
  unfold largest
  exact Finset.sup'_le _ _ fun b _ => cell_real_le_one s e b

end OMA.Sol283979

namespace OMA.Sol283979
open OMA.S_mo_283979

instance probI : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

instance probCube (n : ℕ) : IsProbabilityMeasure (cubeLaw n) := by
  unfold cubeLaw
  infer_instance

lemma cube_measurable (n : ℕ) : MeasurableSet (cube n) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

lemma cube_ae (n : ℕ) : ∀ᵐ e ∂(cubeLaw n), e ∈ cube n := by
  have h1 : cubeLaw n (cube n) = 1 := by
    rw [cube, cubeLaw, Measure.prod_prod, Measure.pi_pi]
    simp [Real.volume_Icc]
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (cube_measurable n)).2 h1

noncomputable def cidx (m : ℕ) (x : ℝ) : ℕ := min ⌊x * m⌋₊ (m - 1)

noncomputable def idx {m : ℕ} (hm : 0 < m) (x : ℝ) : Fin m := ⟨cidx m x, by unfold cidx; omega⟩

lemma cidx_bounds {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (cidx m x : ℝ) ≤ x * m ∧ x * m ≤ (cidx m x : ℝ) + 1 := by
  have h0 : 0 ≤ x * m := mul_nonneg hx.1 (Nat.cast_nonneg _)
  unfold cidx
  rcases le_total ⌊x * m⌋₊ (m - 1) with h | h
  · rw [min_eq_left h]
    exact ⟨Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right h]
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    constructor
    · calc ((m - 1 : ℕ) : ℝ) ≤ (⌊x * m⌋₊ : ℝ) := by exact_mod_cast h
        _ ≤ x * m := Nat.floor_le h0
    · rw [hm1]
      have : (0:ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith [hx.2]

lemma mid_mem {m : ℕ} (j : Fin m) : OMA.S_mo_283979.midpoint j ∈ Icc (0:ℝ) 1 := by
  have hm : (0:ℝ) < m := by exact_mod_cast j.pos
  have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  constructor
  · unfold OMA.S_mo_283979.midpoint
    positivity
  · unfold OMA.S_mo_283979.midpoint
    rw [div_le_one hm]
    linarith

lemma mid_close {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |x - OMA.S_mo_283979.midpoint (idx hm x)| ≤ 1 / (2 * m) := by
  obtain ⟨h1, h2⟩ := cidx_bounds hm hx
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have e : x - OMA.S_mo_283979.midpoint (idx hm x) = (x * m - ((cidx m x : ℝ) + 1 / 2)) / m := by
    simp only [OMA.S_mo_283979.midpoint, idx]
    field_simp <;> ring
  rw [e, abs_div, abs_of_pos hmpos, div_le_div_iff₀ hmpos (by positivity)]
  have : |x * m - ((cidx m x : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith

noncomputable def rnd {n m : ℕ} (hm : 0 < m) (e : Ends n) : (Fin n → Fin m) × (Fin n → Fin m) :=
  (fun i => idx hm (e.1 i), fun i => idx hm (e.2 i))

noncomputable def midE {n m : ℕ} (j : (Fin n → Fin m) × (Fin n → Fin m)) : Ends n :=
  (fun i => OMA.S_mo_283979.midpoint (j.1 i), fun i => OMA.S_mo_283979.midpoint (j.2 i))

lemma midE_mem {n m : ℕ} (j : (Fin n → Fin m) × (Fin n → Fin m)) : midE j ∈ cube n := by
  simp only [cube, mem_prod, Set.mem_pi, mem_univ, true_implies]
  exact ⟨fun i => mid_mem _, fun i => mid_mem _⟩

lemma dist1_mid {n m : ℕ} (hm : 0 < m) {e : Ends n} (he : e ∈ cube n) :
    dist1 e (midE (rnd hm e)) ≤ n / (2 * m) := by
  simp only [cube, mem_prod, Set.mem_pi, mem_univ, true_implies] at he
  unfold dist1
  calc ∑ i, (|e.1 i - (midE (rnd hm e)).1 i| + |e.2 i - (midE (rnd hm e)).2 i|) / 2
      ≤ ∑ i : Fin n, (1 / (2 * (m:ℝ)) + 1 / (2 * m)) / 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := mid_close hm (he.1 i)
        have h2 := mid_close hm (he.2 i)
        simp only [midE, rnd]
        linarith
    _ = n / (2 * m) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

def Aset (m k : ℕ) : Set ℝ := {x | cidx m x = k}

lemma Aset_meas (m k : ℕ) : MeasurableSet (Aset m k) := by
  have : Measurable (fun x : ℝ => cidx m x) := by
    unfold cidx
    exact (measurable_from_nat (f := fun t : ℕ => min t (m - 1))).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const _))
  exact this (measurableSet_singleton k)

lemma Aset_vol {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : k < m) :
    volume.restrict (Icc (0:ℝ) 1) (Aset m k) = ENNReal.ofReal (1 / m) := by
  rw [Measure.restrict_apply (Aset_meas m k)]
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  apply le_antisymm
  · calc volume (Aset m k ∩ Icc 0 1) ≤ volume (Icc ((k:ℝ) / m) ((k + 1) / m)) :=
          measure_mono ?_
      _ = ENNReal.ofReal (1 / m) := by
          rw [Real.volume_Icc]
          congr 1
          ring
    rintro x ⟨hx, hx01⟩
    obtain ⟨h1, h2⟩ := cidx_bounds hm hx01
    simp only [Aset, mem_setOf_eq] at hx
    rw [hx] at h1 h2
    constructor
    · rw [div_le_iff₀ hmpos]
      exact h1
    · rw [le_div_iff₀ hmpos]
      exact h2
  · calc ENNReal.ofReal (1 / m) = volume (Ioo ((k:ℝ) / m) ((k + 1) / m)) := by
          rw [Real.volume_Ioo]
          congr 1
          ring
      _ ≤ _ := measure_mono ?_
    rintro x ⟨h1, h2⟩
    rw [div_lt_iff₀ hmpos] at h1
    rw [lt_div_iff₀ hmpos] at h2
    have hk1 : (k:ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hx0 : 0 ≤ x := by nlinarith
    refine ⟨?_, ⟨hx0, ?_⟩⟩
    · simp only [Aset, mem_setOf_eq, cidx]
      have : ⌊x * m⌋₊ = k := by
        rw [Nat.floor_eq_iff (by positivity)]
        exact ⟨by linarith, by linarith⟩
      rw [this]
      omega
    · nlinarith

def Cset {n m : ℕ} (hm : 0 < m) (j : (Fin n → Fin m) × (Fin n → Fin m)) : Set (Ends n) :=
  rnd hm ⁻¹' {j}

lemma Cset_eq {n m : ℕ} (hm : 0 < m) (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    Cset hm j = (univ.pi fun i => Aset m (j.1 i)) ×ˢ (univ.pi fun i => Aset m (j.2 i)) := by
  ext e
  simp only [Cset, rnd, mem_preimage, mem_singleton_iff, Prod.ext_iff, funext_iff, Fin.ext_iff,
    idx, mem_prod, Set.mem_pi, mem_univ, true_implies, Aset, mem_setOf_eq]

lemma Cset_meas {n m : ℕ} (hm : 0 < m) (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    MeasurableSet (Cset hm j) := by
  rw [Cset_eq]
  exact (MeasurableSet.univ_pi fun i => Aset_meas _ _).prod
    (MeasurableSet.univ_pi fun i => Aset_meas _ _)

lemma Cset_real {n m : ℕ} (hm : 0 < m) (j : (Fin n → Fin m) × (Fin n → Fin m)) :
    (cubeLaw n).real (Cset hm j) = 1 / (m:ℝ) ^ (2 * n) := by
  have h : ∀ k : Fin m, volume.restrict (Icc (0:ℝ) 1) (Aset m k) = ENNReal.ofReal (1 / m) :=
    fun k => Aset_vol hm k.isLt
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  rw [measureReal_def, Cset_eq, cubeLaw, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have e2 : (m:ℝ) ^ (2 * n) = (m:ℝ) ^ n * (m:ℝ) ^ n := by ring
  rw [div_pow, one_pow, e2]
  field_simp

lemma step_eval {n m : ℕ} (hm : 0 < m) (G : (Fin n → Fin m) × (Fin n → Fin m) → ℝ)
    (e : Ends n) : ∑ j, (Cset hm j).indicator (fun _ => G j) e = G (rnd hm e) := by
  rw [Finset.sum_eq_single (rnd hm e)]
  · rw [indicator_of_mem]
    simp [Cset]
  · intro j _ hj
    rw [indicator_of_notMem]
    simp only [Cset, mem_preimage, mem_singleton_iff]
    exact fun h => hj h.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma step_integral {n m : ℕ} (hm : 0 < m) (G : (Fin n → Fin m) × (Fin n → Fin m) → ℝ) :
    ∫ e, (∑ j, (Cset hm j).indicator (fun _ => G j) e) ∂(cubeLaw n) =
      (∑ j, G j) / (m:ℝ) ^ (2 * n) := by
  rw [integral_finset_sum _ (fun j _ => (integrable_const (G j)).indicator (Cset_meas hm j))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator_const (G j) (Cset_meas hm j), Cset_real, smul_eq_mul]
  ring

end OMA.Sol283979

namespace OMA.Sol283979
open OMA.S_mo_283979

lemma largest_integrable {n : ℕ} (s : Fin n → Fin 6) : Integrable (largest s) (cubeLaw n) := by
  have hcont : ContinuousOn (largest s) (cube n) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (n : NNReal)) ?_).continuousOn
    intro x hx y hy
    rw [Real.dist_eq, NNReal.coe_natCast]
    calc |largest s x - largest s y| ≤ dist1 x y := largest_abs s hx hy
      _ ≤ ∑ _i : Fin n, (dist x y + dist x y) / 2 := by
          unfold dist1
          apply Finset.sum_le_sum
          intro i _
          have h1 : |x.1 i - y.1 i| ≤ dist x y := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist x.1 y.1 i).trans (by rw [Prod.dist_eq]; exact le_max_left _ _)
          have h2 : |x.2 i - y.2 i| ≤ dist x y := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist x.2 y.2 i).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
          linarith
      _ = n * dist x y := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hae : AEStronglyMeasurable (largest s) (cubeLaw n) := by
    have := hcont.aestronglyMeasurable (μ := cubeLaw n) (cube_measurable n)
    rwa [Measure.restrict_eq_self_of_ae_mem (cube_ae n)] at this
  refine Integrable.of_bound hae 1 (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [largest_nonneg s e], largest_le_one s e⟩

lemma per_s {n m : ℕ} (hm : 0 < m) (s : Fin n → Fin 6) :
    |midpointAverage n m (largest s) - ∫ e, largest s e ∂(cubeLaw n)| ≤ n / (2 * m) := by
  have hmid : midpointAverage n m (largest s) =
      ∫ e, (∑ j, (Cset hm j).indicator (fun _ => largest s (midE j)) e) ∂(cubeLaw n) := by
    rw [step_integral]
    rfl
  have hHint : Integrable (fun e => ∑ j, (Cset hm j).indicator (fun _ => largest s (midE j)) e)
      (cubeLaw n) :=
    integrable_finset_sum _ fun j _ => (integrable_const _).indicator (Cset_meas hm j)
  rw [hmid, ← integral_sub hHint (largest_integrable s)]
  have hb : ∀ᵐ e ∂(cubeLaw n),
      ‖(∑ j, (Cset hm j).indicator (fun _ => largest s (midE j)) e) - largest s e‖ ≤
        n / (2 * m) := by
    filter_upwards [cube_ae n] with e he
    rw [Real.norm_eq_abs, step_eval hm (fun j => largest s (midE j)) e]
    calc |largest s (midE (rnd hm e)) - largest s e| ≤ dist1 (midE (rnd hm e)) e :=
          largest_abs s (midE_mem _) he
      _ = dist1 e (midE (rnd hm e)) := dist1_comm _ _
      _ ≤ _ := dist1_mid hm he
  have := norm_integral_le_of_norm_le_const hb
  simpa [Real.norm_eq_abs] using this

end OMA.Sol283979

open OMA.S_mo_283979 in
theorem OMA.solution : type_of% @OMA.S_mo_283979.main := by
  intro n
  have hbound : ∀ m : ℕ, 0 < m → |gridLargest n m - expectedLargest n| ≤ (n:ℝ) / (2 * m) := by
    intro m hm
    unfold gridLargest expectedLargest
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos (by positivity : (0:ℝ) < 6 ^ n), div_le_iff₀ (by positivity)]
    calc |∑ s : Fin n → Fin 6,
          (midpointAverage n m (largest s) - ∫ e, largest s e ∂(cubeLaw n))|
        ≤ ∑ s : Fin n → Fin 6,
          |midpointAverage n m (largest s) - ∫ e, largest s e ∂(cubeLaw n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin n → Fin 6, (n:ℝ) / (2 * m) :=
          Finset.sum_le_sum fun s _ => OMA.Sol283979.per_s hm s
      _ = (n:ℝ) / (2 * m) * 6 ^ n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul]
          push_cast
          ring
  refine ⟨?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun m : ℕ => (n:ℝ) / (2 * m)) atTop (𝓝 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat ((n:ℝ) / 2)
    convert this using 2 with m
    rw [div_div]
  refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Real.norm_eq_abs]
  exact hbound m hm
