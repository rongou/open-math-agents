import FormalConjectures.Wikipedia.MoserWorm
import Mathlib

/-! Ultra-compact formal proof of Moser's worm problem upper bound (area 0.260437). -/

namespace OMA_MoserWorm
open Finset (sum_add_distrib mul_sum sum_mul sum_congr min'_mem max'_mem min'_le le_max' le_sup' sup'_le sum_le_sum sum_sub_distrib sum_neg_distrib univ_nonempty exists_max_image exists_min_image mem_filter sum_range_succ sum_const filter_subset)

open EuclideanGeometry MeasureTheory Set
open scoped ENNReal

noncomputable section

-- ============================================================
-- 1. Constants, Compactness Reduction, and Triangle Area
-- ============================================================

def c0 : ℝ := 639 / 2561
def s0 : ℝ := 2480 / 2561
def a7 : ℝ := 2 * s0 * c0
def zm : ℝ := s0 ^ 2 - c0 ^ 2
def c2 : ℝ := 2 * c0 ^ 2
def b0 : ℝ := c0 / s0
def A0 : ℝ := zm / a7
def aR : ℝ := 9633 / 10000
def cw : ℝ := 96329 / 100000
def aT : ℝ := c0 / cw
def bT : ℝ := s0 / cw

lemma c4 : c0 ^ 2 + s0 ^ 2 = 1 := by norm_num [c0, s0]
lemma dW : cw < aR := by norm_num [cw, aR]

def em : Set ℝ² := {x : ℝ² | 0 ≤ x 1 ∧ |x 0| / aT + x 1 / bT ≤ 1}

lemma cz (m e : ℕ) :
    (OfScientific.ofScientific m true e : ENNReal) =
      ENNReal.ofReal (OfScientific.ofScientific m true e : ℝ) := by
  change ((OfScientific.ofScientific m true e : NNReal) : ENNReal) = _
  rw [ENNReal.coe_nnreal_eq, NNReal.coe_ofScientific]

lemma d4 {T : Set ℝ²} (hT : IsCompact T)
    (m : ∀ (s : Finset (Set.Icc (0 : ℝ) 1)) (g : ↥s → ℝ²), LipschitzWith 1 g →
      ∃ (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (v : ℝ²), e.toLinearEquiv.det = 1 ∧ ∀ t, e (g t) + v ∈ T) :
    T ∈ MoserWorm.WormCovers := by
  classical
  refine ⟨hT.isClosed.measurableSet, ?_⟩
  rintro w ⟨f, hf, rfl⟩
  let Z := Set.Icc (0 : ℝ) 1
  let t₀ : Z := ⟨0, by change (0 : ℝ) ∈ Set.Icc 0 1; norm_num⟩
  let U := (ℝ² →L[ℝ] ℝ²) × ℝ²
  let K : Set U := Metric.closedBall 0 1 ×ˢ T
  have u : IsCompact K := (isCompact_closedBall _ _).prod hT
  let R (s : Finset Z) : Set U := {p ∈ K |
    (∀ x, ‖p.1 x‖ = ‖x‖) ∧ p.1.det = 1 ∧ ∀ t ∈ s, p.1 (f t - f t₀) + p.2 ∈ T}
  have c (s : Finset Z) : IsClosed (R s) := by
    have y (x : ℝ²) : Continuous fun p : U => p.1 x :=
      (ContinuousLinearMap.apply ℝ ℝ² x).continuous.comp continuous_fst
    have hN : IsClosed {p : U | ∀ x, ‖p.1 x‖ = ‖x‖} := by
      rw [Set.ofPred_forall]; exact isClosed_iInter fun x => isClosed_eq (y x).norm continuous_const
    have z : IsClosed {p : U | p.1.det = 1} :=
      isClosed_eq (ContinuousLinearMap.continuous_det.comp continuous_fst) continuous_const
    have hM : IsClosed {p : U | ∀ t ∈ s, p.1 (f t - f t₀) + p.2 ∈ T} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        hT.isClosed.preimage ((y (f t - f t₀)).add continuous_snd)
    exact u.isClosed.inter (hN.inter (z.inter hM))
  have n : Directed (· ⊇ ·) R := fun s₁ s₂ => ⟨s₁ ∪ s₂,
    fun p h => ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t (Finset.mem_union_left _ ht)⟩,
    fun p h => ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t (Finset.mem_union_right _ ht)⟩⟩
  have q (s : Finset Z) : (R s).Nonempty := by
    let s' := insert t₀ s
    obtain ⟨e, v, r, j⟩ := m s' (fun t => f t) (fun a b => hf a.1 b.1)
    let L := e.toLinearIsometry.toContinuousLinearMap
    refine ⟨(L, e (f t₀) + v), ⟨⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact L.opNorm_le_bound zero_le_one fun x => by change ‖e x‖ ≤ _; rw [e.norm_map, one_mul],
      j ⟨t₀, Finset.mem_insert_self ..⟩⟩, e.norm_map,
      by change LinearMap.det (e.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) = 1
         simpa [LinearEquiv.coe_det] using congrArg Units.val r, fun t ht => ?_⟩⟩
    change e (f t - f t₀) + (e (f t₀) + v) ∈ T
    rw [map_sub, ← add_assoc, sub_add_cancel]; exact j ⟨t, Finset.mem_insert_of_mem ht⟩
  obtain ⟨⟨L, v⟩, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    R n q (fun s => u.of_isClosed_subset (c s) fun _ h => h.1) c
  have d (s : Finset Z) := Set.mem_iInter.mp hp s
  let e := (⟨L.toLinearMap, (d ∅).2.1⟩ : ℝ² →ₗᵢ[ℝ] ℝ²).toLinearIsometryEquiv rfl
  have r : e.toLinearEquiv.det = 1 := Units.ext (by rw [LinearEquiv.coe_det]; exact (d ∅).2.2.1)
  refine ⟨e.symm, f t₀ - e.symm v, by
    change e.toLinearEquiv.symm.det = 1; rw [LinearEquiv.det_symm, map_inv, r, inv_one], ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨e (f t - f t₀) + v, (d {t}).2.2.2 t (by simp), by simp⟩

lemma dX : IsCompact em := by
  have h0 : Continuous fun x : ℝ² => x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun x : ℝ² => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  refine (isCompact_closedBall (0 : ℝ²) 2).of_isClosed_subset
    ((isClosed_le continuous_const h1).inter (isClosed_le ((h0.abs.div_const aT).add (h1.div_const bT)) continuous_const)) ?_
  intro x ⟨hy, g⟩
  have e : 0 < aT := by norm_num [aT, c0, cw]
  have f : 0 < bT := by norm_num [bT, s0, cw]
  have d : |x 0| ≤ aT := by
    have : |x 0| / aT ≤ 1 := by linarith [div_nonneg hy f.le]
    exact (div_le_one e).mp this
  have a : x 1 ≤ bT := by
    have : x 1 / bT ≤ 1 := by linarith [div_nonneg (abs_nonneg (x 0)) e.le]
    exact (div_le_one f).mp this
  have h : x 0 ^ 2 ≤ aT ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) d 2
  have j : x 1 ^ 2 ≤ bT ^ 2 := pow_le_pow_left₀ hy a 2
  rw [Metric.mem_closedBall, dist_zero_right]
  have c := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at c
  have m : aT ^ 2 + bT ^ 2 ≤ 4 := by norm_num [aT, bT, c0, s0, cw]
  nlinarith [norm_nonneg x]

lemma eg : volume em = ENNReal.ofReal (aT * bT) := by
  have n : 0 < aT := by norm_num [aT, c0, cw]
  have q : 0 < bT := by norm_num [bT, s0, cw]
  let T : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |p.1| / aT + p.2 / bT ≤ 1}
  let a (y : ℝ) : ℝ := 2 * aT * (1 - y / bT)
  have j : MeasurableSet T :=
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ => |p.1| / aT + p.2 / bT) continuous_const)).measurableSet
  have f : MeasurePreserving (fun x : ℝ² => (x 0, x 1)) (volume : Measure ℝ²) volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have d : (fun y => (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' T)) =
      (Icc 0 bT).indicator (fun y => ENNReal.ofReal (a y)) := by
    funext y
    by_cases hy : y ∈ Icc 0 bT
    · rw [indicator_of_mem hy]
      have e : (fun x => (x, y)) ⁻¹' T = Icc (-(aT * (1 - y / bT))) (aT * (1 - y / bT)) := by
        ext x; change (0 ≤ y ∧ |x| / aT + y / bT ≤ 1) ↔ -(aT * (1 - y / bT)) ≤ x ∧ x ≤ aT * (1 - y / bT)
        rw [← abs_le]
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · have m : |x| / aT ≤ 1 - y / bT := by linarith [hx.2]
          simpa [mul_comm] using (div_le_iff₀ n).mp m
        · have m : |x| / aT ≤ 1 - y / bT := (div_le_iff₀ n).mpr (by simpa [mul_comm] using hx)
          exact ⟨hy.1, by linarith⟩
      rw [e, Real.volume_Icc]; congr 1; dsimp [a]; ring
    · rw [indicator_of_notMem hy]
      have e : (fun x => (x, y)) ⁻¹' T = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        change 0 ≤ y ∧ |x| / aT + y / bT ≤ 1 at hx
        exact hy ⟨hx.1, (div_le_one q).mp (by linarith [hx.2, div_nonneg (abs_nonneg x) n.le])⟩
      simp [e]
  change (volume : Measure ℝ²) ((fun x : ℝ² => (x 0, x 1)) ⁻¹' T) = _
  rw [f.measure_preimage j.nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) T = _
  rw [Measure.prod_apply_symm j, d, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous a).continuousOn.integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun y hy =>
        mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one q).mpr hy.2))))]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le q.le]
  have h : (fun y : ℝ => y / bT) = fun y => y * bT⁻¹ := funext fun y => div_eq_mul_inv y bT
  have g : IntervalIntegrable (fun y : ℝ => y / bT) volume 0 bT :=
    (continuous_id.div_const bT).intervalIntegrable 0 bT
  unfold a
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 bT) g,
    intervalIntegral.integral_const, h, intervalIntegral.integral_mul_const, integral_id]
  field_simp; ring

lemma cF
    (f : ∀ (s : Finset (Set.Icc (0 : ℝ) 1)) (g : ↥s → ℝ²), LipschitzWith 1 g →
      ∃ (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (v : ℝ²), e.toLinearEquiv.det = 1 ∧ ∀ t, e (g t) + v ∈ em) :
    type_of% @MoserWorm.mosers_worm_problem_upper_bound := by
  let d : ℝ := 260437 / 1000000 - aT * bT
  have a : 0 ≤ d := by norm_num [d, aT, bT, c0, s0, cw]
  let R : Set ℝ² := WithLp.ofLp ⁻¹' Icc (![3, 0] : Fin 2 → ℝ) ![4, d]
  have p : MeasurableSet R :=
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have j : volume R = ENNReal.ofReal d := by
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi, Fin.prod_univ_two]
    norm_num
  have c : Disjoint em R := Set.disjoint_left.mpr fun x hx hxr => by
    have h3 : (3 : ℝ) ≤ x 0 := hxr.1 0
    have q : 0 < aT := by norm_num [aT, c0, cw]
    have y : 0 < bT := by norm_num [bT, s0, cw]
    have n : |x 0| / aT ≤ 1 := by linarith [hx.2, div_nonneg hx.1 y.le]
    have u : x 0 ≤ aT := (le_abs_self _).trans ((div_le_one q).mp n)
    have r : aT < 3 := by norm_num [aT, c0, cw]
    linarith
  obtain ⟨m, hC⟩ := d4 dX f
  refine ⟨em ∪ R, ⟨m.union p, fun w hw => ?_⟩, ?_⟩
  · obtain ⟨e, v, hd, h⟩ := hC w hw
    exact ⟨e, v, hd, h.trans (image_mono subset_union_left)⟩
  · rw [measure_union c p, eg, j, cz,
      ← ENNReal.ofReal_add (by norm_num [aT, bT, c0, s0, cw]) a]
    congr 1; norm_num [d]

-- ============================================================
-- 2. 2D Vector Algebra, Rigid Motions, and Escape Duality
-- ============================================================

abbrev V2 := ℝ × ℝ

def a5 (u v : V2) : ℝ := u.1 * v.1 + u.2 * v.2
def ai (u v : V2) : ℝ := u.1 * v.2 - u.2 * v.1
def a8 (a b c : V2) : ℝ := ai (b.1 - a.1, b.2 - a.2) (c.1 - a.1, c.2 - a.2)
def a0 (u : V2) : ℝ := u.1 ^ 2 + u.2 ^ 2
noncomputable def a3 (u : V2) : ℝ := Real.sqrt (a0 u)
noncomputable def a9 (u v : V2) : ℝ := a3 (u.1 - v.1, u.2 - v.2)
def aQ (u v : V2) : V2 := (u.1 + v.1, u.2 + v.2)
def au (u v : V2) : V2 := (u.1 - v.1, u.2 - v.2)
def an (r : ℝ) (u : V2) : V2 := (r * u.1, r * u.2)
def ba (c s : ℝ) (u : V2) : V2 := (c * u.1 - s * u.2, s * u.1 + c * u.2)
def ao (u : V2) : V2 := (-u.1, u.2)
def b6 (u : V2) : V2 := (u.1, -u.2)

noncomputable def a6 {n : ℕ} (P : Fin (n + 1) → V2) : ℝ :=
  ∑ i : Fin n, a9 (P i.castSucc) (P i.succ)

noncomputable def aW {n : ℕ} (P : Fin (n + 1) → V2) (i j : Fin (n + 1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.1 ≤ k.1 ∧ k.1 < j.1), a9 (P k.castSucc) (P k.succ)

noncomputable def aa {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) : ℝ :=
  Finset.univ.sup' univ_nonempty (fun i => a5 (P i) v)

def n1 (u : V2) : V2 := (-c0 * u.1 + s0 * u.2, -c0 * u.2 - s0 * u.1)
def n2 (u : V2) : V2 := (-c0 * u.1 - s0 * u.2, -c0 * u.2 + s0 * u.1)

def af {n : ℕ} (P : Fin (n + 1) → V2) : Prop :=
  ∀ u : V2, a0 u = 1 → a7 ≤ 2 * c0 * aa P u + aa P (n1 u) + aa P (n2 u)

lemma ac {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) (i : Fin (n + 1)) :
    a5 (P i) v ≤ aa P v :=
  Finset.le_sup' (f := fun j => a5 (P j) v) (Finset.mem_univ i)

lemma b7 {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) :
    ∃ i : Fin (n + 1), a5 (P i) v = aa P v := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun j => a5 (P j) v)
  exact ⟨i, hi.symm⟩

lemma aq {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) (M : ℝ) :
    aa P v ≤ M ↔ ∀ i, a5 (P i) v ≤ M := by
  simp [aa, Finset.sup'_le_iff]

lemma bR (u : V2) : 0 ≤ a3 u := Real.sqrt_nonneg _
lemma az (u v : V2) : 0 ≤ a9 u v := Real.sqrt_nonneg _
lemma aU (u v : V2) : a9 u v = a9 v u := by unfold a9 a3 a0; congr 1; ring

lemma ch (u v : V2) (hv : a0 v ≤ 1) : a5 u v ≤ a3 u := by
  have h1 : a5 u v ^ 2 ≤ a0 u := by
    have a : a5 u v ^ 2 ≤ a0 u * a0 v := by
      unfold a5 a0; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    nlinarith [show (0 : ℝ) ≤ a0 u by unfold a0; positivity]
  have h2 : a3 u ^ 2 = a0 u := Real.sq_sqrt (by unfold a0; positivity)
  nlinarith [bR u]

lemma bA (a b c : V2) : a9 a c ≤ a9 a b + a9 b c := by
  have h1 : a9 a b ^ 2 = a0 (a.1 - b.1, a.2 - b.2) := Real.sq_sqrt (by unfold a0; positivity)
  have h2 : a9 b c ^ 2 = a0 (b.1 - c.1, b.2 - c.2) := Real.sq_sqrt (by unfold a0; positivity)
  have h3 : a9 a c ^ 2 = a0 (a.1 - c.1, a.2 - c.2) := Real.sq_sqrt (by unfold a0; positivity)
  have e : a5 (a.1 - b.1, a.2 - b.2) (b.1 - c.1, b.2 - c.2) ≤ a9 a b * a9 b c := by
    have h4 : a5 (a.1 - b.1, a.2 - b.2) (b.1 - c.1, b.2 - c.2) ^ 2 ≤ (a9 a b * a9 b c) ^ 2 := by
      rw [mul_pow, h1, h2]; unfold a5 a0
      nlinarith [sq_nonneg ((a.1 - b.1) * (b.2 - c.2) - (a.2 - b.2) * (b.1 - c.1))]
    nlinarith [mul_nonneg (az a b) (az b c)]
  have d : a0 (a.1 - c.1, a.2 - c.2) =
      a0 (a.1 - b.1, a.2 - b.2) + a0 (b.1 - c.1, b.2 - c.2) +
        2 * a5 (a.1 - b.1, a.2 - b.2) (b.1 - c.1, b.2 - c.2) := by
    unfold a0 a5; ring
  nlinarith [az a c, az a b, az b c]

lemma dn {n : ℕ} (P : Fin (n + 1) → V2) (e : Fin (n + 1) ≃ Fin (n + 1)) (v : V2) :
    aa (P ∘ e) v = aa P v := by
  apply le_antisymm
  · rw [aq]; intro i; exact ac P v (e i)
  · rw [aq]; intro i; simpa using ac (P ∘ e) v (e.symm i)

lemma bl {n m : ℕ} {P : Fin (n + 1) → V2} {Q : Fin (m + 1) → V2}
    (h : ∀ v, aa P v ≤ aa Q v) (hP : af P) : af Q := fun u hu => by
  have a : 0 < c0 := by norm_num [c0]
  nlinarith [hP u hu, h u, h (n1 u), h (n2 u)]

lemma bX {n : ℕ} (P : Fin (n + 1) → V2) (c s : ℝ) (v : V2) :
    aa (fun i => ba c s (P i)) v = aa P (ba c (-s) v) := by
  unfold aa; congr 1; ext i; unfold a5 ba; ring

lemma dg {n : ℕ} (P : Fin (n + 1) → V2) (w v : V2) :
    aa (fun i => aQ (P i) w) v = aa P v + a5 w v := by
  apply le_antisymm
  · rw [aq]; intro i; have := ac P v i; dsimp [a5, aQ] at *; linarith
  · obtain ⟨i, hi⟩ := b7 P v
    have := ac (fun j => aQ (P j) w) v i; dsimp [a5, aQ] at *; linarith

lemma cS {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) :
    aa (fun i => ao (P i)) v = aa P (ao v) := by
  unfold aa; congr 1; ext i; unfold a5 ao; ring

lemma cT {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) :
    aa (fun i => b6 (P i)) v = aa P (b6 v) := by
  unfold aa; congr 1; ext i; unfold a5 b6; ring

lemma bS {n : ℕ} {P : Fin (n + 1) → V2} (w : V2) (hP : af P) :
    af (fun i => aQ (P i) w) := fun u hu => by
  rw [dg, dg, dg]
  have a : 2 * c0 * a5 w u + a5 w (n1 u) + a5 w (n2 u) = 0 := by dsimp [a5, n1, n2]; ring
  linarith [hP u hu]

lemma dP {n : ℕ} {P : Fin (n + 1) → V2} {c s : ℝ} (a : c ^ 2 + s ^ 2 = 1) (hP : af P) :
    af (fun i => ba c s (P i)) := fun u d => by
  rw [bX, bX, bX]
  have d' : a0 (ba c (-s) u) = 1 := by
    dsimp [a0, ba] at *; linear_combination (u.1 ^ 2 + u.2 ^ 2) * a + d
  have h1 : ba c (-s) (n1 u) = n1 (ba c (-s) u) := by apply Prod.ext <;> dsimp [ba, n1] <;> ring
  have h2 : ba c (-s) (n2 u) = n2 (ba c (-s) u) := by apply Prod.ext <;> dsimp [ba, n2] <;> ring
  rw [h1, h2]; exact hP _ d'

lemma dG {n : ℕ} {P : Fin (n + 1) → V2} (hP : af P) :
    af (fun i => ao (P i)) := fun u a => by
  rw [cS, cS, cS]
  have a' : a0 (ao u) = 1 := by dsimp [a0, ao] at *; linarith
  have h1 : ao (n1 u) = n2 (ao u) := by apply Prod.ext <;> dsimp [ao, n1, n2] <;> ring
  have h2 : ao (n2 u) = n1 (ao u) := by apply Prod.ext <;> dsimp [ao, n1, n2] <;> ring
  rw [h1, h2]; linarith [hP _ a']

lemma dH {n : ℕ} {P : Fin (n + 1) → V2} (hP : af P) :
    af (fun i => b6 (P i)) := fun u a => by
  rw [cT, cT, cT]
  have a' : a0 (b6 u) = 1 := by dsimp [a0, b6] at *; linarith
  have h1 : b6 (n1 u) = n2 (b6 u) := by apply Prod.ext <;> dsimp [b6, n1, n2] <;> ring
  have h2 : b6 (n2 u) = n1 (b6 u) := by apply Prod.ext <;> dsimp [b6, n1, n2] <;> ring
  rw [h1, h2]; linarith [hP _ a']

lemma bU {n : ℕ} (P : Fin (n + 1) → V2) (w : V2) :
    a6 (fun i => aQ (P i) w) = a6 P := by
  refine sum_congr rfl fun i _ => ?_
  unfold a9 a3 a0 aQ; congr 1; dsimp only; ring

lemma dQ {n : ℕ} (P : Fin (n + 1) → V2) {c s : ℝ} (a : c ^ 2 + s ^ 2 = 1) :
    a6 (fun i => ba c s (P i)) = a6 P := by
  refine sum_congr rfl fun i _ => ?_
  unfold a9 a3 a0 ba; congr 1; dsimp only
  linear_combination (((P i.castSucc).1 - (P i.succ).1) ^ 2 + ((P i.castSucc).2 - (P i.succ).2) ^ 2) * a

lemma dI {n : ℕ} (P : Fin (n + 1) → V2) : a6 (fun i => ao (P i)) = a6 P := by
  refine sum_congr rfl fun i _ => ?_
  unfold a9 a3 a0 ao; congr 1; dsimp only; ring

lemma dJ {n : ℕ} (P : Fin (n + 1) → V2) : a6 (fun i => b6 (P i)) = a6 P := by
  refine sum_congr rfl fun i _ => ?_
  unfold a9 a3 a0 b6; congr 1; dsimp only; ring

lemma dY {n : ℕ} (P : Fin (n + 1) → V2) : a6 (fun i => P i.rev) = a6 P := by
  unfold a6
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  have h1 : (Fin.revPerm i).castSucc.rev = i.succ := by ext; simp [Fin.val_rev]; omega
  have h2 : (Fin.revPerm i).succ.rev = i.castSucc := by ext; simp [Fin.val_rev]; omega
  rw [h1, h2, aU]

lemma b4 {n : ℕ} (P : Fin (n + 1) → V2) (i j : Fin (n + 1)) : 0 ≤ aW P i j :=
  Finset.sum_nonneg fun _ _ => az _ _

lemma aP {n : ℕ} (P : Fin (n + 1) → V2) (i j : Fin (n + 1)) : aW P i j ≤ a6 P :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => az _ _

lemma aw {n : ℕ} (P : Fin (n + 1) → V2) {i j k : Fin (n + 1)} (a : i ≤ j) (c : j ≤ k) :
    aW P i j + aW P j k = aW P i k := by
  unfold aW
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
  congr 1; ext x; simp only [Finset.mem_union, mem_filter, Finset.mem_univ, true_and]
  have : i.1 ≤ j.1 := a; have : j.1 ≤ k.1 := c; omega

lemma bH {n : ℕ} (P : Fin (n + 1) → V2) (k : Fin n) :
    aW P k.castSucc k.succ = a9 (P k.castSucc) (P k.succ) := by
  unfold aW
  have : Finset.univ.filter (fun x : Fin n => k.castSucc.1 ≤ x.1 ∧ x.1 < k.succ.1) = {k} := by
    ext x; simp [Fin.ext_iff]; omega
  rw [this, Finset.sum_singleton]

lemma al {n : ℕ} (P : Fin (n + 1) → V2) {i j : Fin (n + 1)} (a : i ≤ j) :
    a9 (P i) (P j) ≤ aW P i j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d := ⟨j.1 - i.1, by have : i.1 ≤ j.1 := a; omega⟩
  induction d generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega); subst this
    have : a9 (P i) (P i) = 0 := by unfold a9 a3 a0; simp
    rw [this]; exact b4 P i i
  | succ d ih =>
    let j' : Fin (n + 1) := ⟨i.1 + d, by omega⟩
    let k : Fin n := ⟨i.1 + d, by omega⟩
    have c' : j' = k.castSucc := rfl
    have c : j = k.succ := Fin.ext (by dsimp [k]; omega)
    have a' : i ≤ j' := show i.1 ≤ j'.1 by dsimp [j']; omega
    have h1 := ih a' rfl
    have h2 := bA (P i) (P j') (P j)
    have h3 := aw P a' (show j' ≤ j from show j'.1 ≤ j.1 by dsimp [j']; omega)
    rw [c', c, bH] at h3
    rw [c', c] at h2
    rw [c'] at h1; rw [c]; linarith

def bJ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : ℝ² ≃ₗᵢ[ℝ] ℝ² := by
  let f : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun x => WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  let li : ℝ² →ₗᵢ[ℝ] ℝ² :=
    { toLinearMap := f
      norm_map' := fun x => by
        have h1 := EuclideanSpace.real_norm_sq_eq (f x)
        have h2 := EuclideanSpace.real_norm_sq_eq x
        rw [Fin.sum_univ_two] at h1 h2
        have h0 : (f x) 0 = c * x 0 - s * x 1 := rfl
        have h1' : (f x) 1 = s * x 0 + c * x 1 := rfl
        rw [h0, h1'] at h1
        have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by nlinarith
        nlinarith [norm_nonneg (f x), norm_nonneg x] }
  exact li.toLinearIsometryEquiv rfl

lemma dZ (c s : ℝ) (a : c ^ 2 + s ^ 2 = 1) : (bJ c s a).toLinearEquiv.det = 1 := by
  apply Units.ext; rw [LinearEquiv.coe_det, Units.val_one]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have f : LinearMap.toMatrix b b (bJ c s a).toLinearEquiv.toLinearMap 0 0 = c := by simp [LinearMap.toMatrix_apply, b, bJ]
  have e : LinearMap.toMatrix b b (bJ c s a).toLinearEquiv.toLinearMap 0 1 = -s := by simp [LinearMap.toMatrix_apply, b, bJ]
  have d : LinearMap.toMatrix b b (bJ c s a).toLinearEquiv.toLinearMap 1 0 = s := by simp [LinearMap.toMatrix_apply, b, bJ]
  have g : LinearMap.toMatrix b b (bJ c s a).toLinearEquiv.toLinearMap 1 1 = c := by simp [LinearMap.toMatrix_apply, b, bJ]
  rw [f, e, d, g]; linarith

theorem dR (y : ∀ (n : ℕ) (P : Fin (n + 1) → V2), af P → aR ≤ a6 P) :
    ∀ (s : Finset (Set.Icc (0 : ℝ) 1)) (g : ↥s → ℝ²), LipschitzWith 1 g →
      ∃ (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (v : ℝ²), e.toLinearEquiv.det = 1 ∧ ∀ t, e (g t) + v ∈ em := by
  intro s g hg
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hs).ne'
    let a : Fin (m + 1) ≃o ↥s := s.orderIsoOfFin hm
    let P : Fin (m + 1) → V2 := fun i => (cw * (g (a i)) 0, cw * (g (a i)) 1)
    have c : 0 < cw := by norm_num [cw]
    have g2 : a6 P ≤ cw := by
      have hc (i : Fin m) : a9 (P i.castSucc) (P i.succ) ≤
          cw * (((a i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 - ((a i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1) := by
        have hb := hg.dist_le_mul (a i.castSucc) (a i.succ)
        simp only [NNReal.coe_one, one_mul] at hb
        have hh : ((a i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1 ≤ ((a i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 :=
          a.monotone (Fin.castSucc_le_succ i)
        have hn : dist (a i.castSucc) (a i.succ) =
            ((a i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 - ((a i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1 := by
          change dist ((a i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1 ((a i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 = _
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hh)]; ring
        have hw : a9 (P i.castSucc) (P i.succ) = cw * dist (g (a i.castSucc)) (g (a i.succ)) := by
          have hf := EuclideanSpace.real_norm_sq_eq (g (a i.castSucc) - g (a i.succ))
          rw [Fin.sum_univ_two] at hf
          rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hf]
          unfold a9 a3 a0 P
          conv_rhs => rw [← Real.sqrt_sq c.le, ← Real.sqrt_mul (sq_nonneg _)]
          congr 1; change _ = cw ^ 2 * (((g (a i.castSucc)) 0 - (g (a i.succ)) 0) ^ 2 +
            ((g (a i.castSucc)) 1 - (g (a i.succ)) 1) ^ 2); ring
        rw [hw, ← hn]; exact mul_le_mul_of_nonneg_left hb c.le
      have hd : ∀ {k : ℕ} (f : Fin (k + 1) → ℝ), ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
        intro k; induction k with
        | zero => intro f; simp
        | succ k ih =>
          intro f; rw [Fin.sum_univ_castSucc]
          have : ∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc) =
              ∑ i : Fin k, (f i.succ.castSucc - f i.castSucc.castSucc) :=
            sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
          rw [this, ih (fun j => f j.castSucc)]; simp [Fin.last]
      calc a6 P ≤ ∑ i : Fin m, cw * (((a i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 -
              ((a i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1) := sum_le_sum fun i _ => hc i
        _ = cw * (((a (Fin.last m) : ↥s) : Set.Icc (0 : ℝ) 1).1 - ((a 0 : ↥s) : Set.Icc (0 : ℝ) 1).1) := by
            rw [← mul_sum, hd (fun j => ((a j : ↥s) : Set.Icc (0 : ℝ) 1).1)]
        _ ≤ cw := by nlinarith [(a 0).1.2.1, (a (Fin.last m)).1.2.2]
    have w : ¬ af P := fun hE => by linarith [y m P hE, dW]
    unfold af at w; push Not at w
    obtain ⟨u, hu, g3⟩ := w
    let r : ℝ := -u.2; let p : ℝ := -u.1
    have ha : r ^ 2 + p ^ 2 = 1 := by dsimp [r, p, a0] at *; nlinarith
    let Q : Fin (m + 1) → V2 := fun i => ba r p (P i)
    have hp : aa Q (0, -1) = aa P u := by
      rw [bX]; congr 1; apply Prod.ext <;> dsimp [ba, r, p] <;> ring
    have ho : aa Q (s0, c0) = aa P (n2 u) := by
      rw [bX]; congr 1; apply Prod.ext <;> dsimp [ba, r, p, n2] <;> ring
    have hz : aa Q (-s0, c0) = aa P (n1 u) := by
      rw [bX]; congr 1; apply Prod.ext <;> dsimp [ba, r, p, n1] <;> ring
    let Md := aa Q (0, -1); let M1 := aa Q (s0, c0); let M2 := aa Q (-s0, c0)
    have hq : 2 * c0 * Md + M1 + M2 < 2 * s0 * c0 := by
      change 2 * c0 * aa Q (0, -1) + aa Q (s0, c0) + aa Q (-s0, c0) < a7
      rw [hp, ho, hz]; linarith
    let x := -(M1 - M2) / (2 * s0); let z := Md
    refine ⟨bJ r p ha, WithLp.toLp 2 ![x / cw, z / cw], dZ r p ha, fun t => ?_⟩
    let i := a.symm t
    have hj : a i = t := a.apply_symm_apply t
    have hr : (bJ r p ha (g t) + WithLp.toLp 2 ![x / cw, z / cw]) 0 = ((Q i).1 + x) / cw := by
      change r * (g t) 0 - p * (g t) 1 + x / cw = _
      have he : (Q i).1 = r * (cw * (g t) 0) - p * (cw * (g t) 1) := by dsimp [Q, P, ba]; rw [hj]
      rw [he]; field_simp [c.ne']
    have hy : (bJ r p ha (g t) + WithLp.toLp 2 ![x / cw, z / cw]) 1 = ((Q i).2 + z) / cw := by
      change p * (g t) 0 + r * (g t) 1 + z / cw = _
      have he : (Q i).2 = p * (cw * (g t) 0) + r * (cw * (g t) 1) := by dsimp [Q, P, ba]; rw [hj]
      rw [he]; field_simp [c.ne']
    change 0 ≤ _ ∧ _
    rw [hr, hy]
    have g0 : -(Q i).2 ≤ Md := by have := ac Q (0, -1) i; dsimp [a5] at this; linarith
    have ht : s0 * (Q i).1 + c0 * (Q i).2 ≤ M1 := by have := ac Q (s0, c0) i; dsimp [a5] at this; linarith
    have hv : -s0 * (Q i).1 + c0 * (Q i).2 ≤ M2 := by have := ac Q (-s0, c0) i; dsimp [a5] at this; linarith
    have d : 0 < s0 := by norm_num [s0]
    have q : 0 < c0 := by norm_num [c0]
    have g4 : s0 * x = -(M1 - M2) / 2 := by dsimp [x]; field_simp [d.ne']
    refine ⟨div_nonneg (by dsimp [z]; linarith) c.le, ?_⟩
    have g1 : s0 * |(Q i).1 + x| + c0 * ((Q i).2 + z) ≤ s0 * c0 := by
      rcases le_or_gt 0 ((Q i).1 + x) with h | h
      · rw [abs_of_nonneg h]; dsimp [z]; linarith
      · rw [abs_of_neg h]; dsimp [z]; linarith
    unfold aT bT
    rw [abs_div, abs_of_pos c, div_div_div_cancel_right₀ c.ne',
      div_div_div_cancel_right₀ c.ne', div_add_div _ _ q.ne' d.ne',
      div_le_one (mul_pos q d)]
    nlinarith
  · exact ⟨LinearIsometryEquiv.refl ℝ _, 0, by simp, fun t => absurd ⟨t.1, t.2⟩ hs⟩

-- ============================================================
-- 3. Minimal Escaping Chain, 2-Opt Uncrossing, and Polar Hull
-- ============================================================

def bY {n : ℕ} (P : Fin (n + 1) → V2) : Prop :=
  ∀ k : Fin (n + 1), ∃ u : V2, ∀ j ≠ k, a5 (P j) u < a5 (P k) u

def dS (a b c d : V2) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
    aQ (an (1 - s) a) (an s b) = aQ (an (1 - t) c) (an t d)

def cf {n : ℕ} (P : Fin (n + 1) → V2) : Prop :=
  ∀ i j : Fin n, i.1 + 1 < j.1 → ¬ dS (P i.castSucc) (P i.succ) (P j.castSucc) (P j.succ)

lemma dK {n : ℕ} (P : Fin (n + 1) → V2) (j : af P) (hn : n ≤ 1) :
    aR ≤ a6 P := by
  have h0 := bS (-((P 0).1), -((P 0).2)) j
  set Q : Fin (n + 1) → V2 := fun i => aQ (P i) (-((P 0).1), -((P 0).2))
  have c : Q 0 = (0, 0) := by apply Prod.ext <;> dsimp [Q, aQ] <;> ring
  have hb : a6 Q = a6 P := bU P _
  have ha : 0 < a7 := by norm_num [a7, s0, c0]
  have r : 0 < c0 := by norm_num [c0]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · have h := h0 (1, 0) (by norm_num [a0])
    have g : ∀ v, aa Q v = 0 := fun v => by
      apply le_antisymm
      · rw [aq]; intro i; rw [Fin.eq_zero i, c]; dsimp [a5]; ring_nf; rfl
      · have := ac Q v 0; rw [c] at this; dsimp [a5] at this; linarith
    rw [g, g, g] at h; linarith
  · let v := Q 1; let d := a3 v
    have x : a6 Q = d := by
      unfold a6; rw [Fin.sum_univ_one]
      change a9 (Q 0) (Q 1) = d
      rw [c, aU]; unfold a9 a3 d v; congr 1; unfold a0; ring
    by_cases z : d = 0
    · have y : v = (0, 0) := by
        have f : a0 v = 0 := by
          have : d ^ 2 = a0 v := Real.sq_sqrt (by unfold a0; positivity)
          nlinarith
        unfold a0 at f; apply Prod.ext <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have h := h0 (1, 0) (by norm_num [a0])
      have g : ∀ w, aa Q w = 0 := fun w => by
        apply le_antisymm
        · rw [aq]; intro i; fin_cases i
          · change a5 (Q 0) w ≤ 0; rw [c]; dsimp [a5]; linarith
          · change a5 v w ≤ 0; rw [y]; dsimp [a5]; linarith
        · have := ac Q w 0; rw [c] at this; dsimp [a5] at this; linarith
      rw [g, g, g] at h; linarith
    · have a : 0 < d := lt_of_le_of_ne (bR v) (Ne.symm z)
      have f : d ^ 2 = a0 v := Real.sq_sqrt (by unfold a0; positivity)
      let u : V2 := (-v.1 / d, -v.2 / d)
      have hu : a0 u = 1 := by
        unfold a0 u; field_simp [a.ne']; unfold a0 at f; linarith
      have h := h0 u hu
      have e : ∀ w : V2, aa Q w = max 0 (a5 v w) := fun w => by
        apply le_antisymm
        · rw [aq]; intro i; fin_cases i
          · change a5 (Q 0) w ≤ _; rw [c]
            have : a5 (0, 0) w = 0 := by unfold a5; ring
            linarith [le_max_left 0 (a5 v w)]
          · exact le_max_right 0 (a5 v w)
        · exact max_le (by have := ac Q w 0; rw [c] at this; dsimp [a5] at this; linarith)
            (ac Q w 1)
      have p : a5 v u = -d := by
        unfold a5 u; field_simp [a.ne']; unfold a0 at f; linarith
      have q : a5 v (n1 u) = c0 * d := by
        unfold a5 n1 u; field_simp [a.ne']; unfold a0 at f; nlinarith
      have t : a5 v (n2 u) = c0 * d := by
        unfold a5 n2 u; field_simp [a.ne']; unfold a0 at f; nlinarith
      rw [e, e, e, p, q, t, max_eq_left (by linarith),
        max_eq_right (mul_nonneg r.le a.le)] at h
      have m : aR ≤ s0 := by norm_num [aR, s0]
      have : s0 ≤ d := by unfold a7 at h; nlinarith
      linarith

lemma dv {n : ℕ} (P : Fin (n + 2) → V2) (k : Fin (n + 2)) :
    a6 (fun i : Fin (n + 1) => P (k.succAbove i)) ≤ a6 P := by
  let Q : Fin (n + 1) → V2 := fun i => P (k.succAbove i)
  have c : ∀ i : Fin n,
      a9 (Q i.castSucc) (Q i.succ) ≤ aW P (k.succAbove i.castSucc) (k.succAbove i.succ) :=
    fun i => al P (k.strictMono_succAbove.monotone (Fin.castSucc_le_succ i))
  have f : ∀ (m : ℕ) (hm : m ≤ n),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), a9 (Q i.castSucc) (Q i.succ) ≤
        aW P (k.succAbove 0) (k.succAbove ⟨m, by omega⟩) := by
    intro m; induction m with
    | zero =>
      intro _; simp [b4]
    | succ m ih =>
      intro hm
      let a : Fin n := ⟨m, by omega⟩
      have d : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
          insert a (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
        ext i; simp [a, Fin.ext_iff]; omega
      rw [d, Finset.sum_insert (by simp [a])]
      have h1 := ih (by omega)
      have h2 := c a
      have h3 := aw P (k.strictMono_succAbove.monotone (Fin.zero_le a.castSucc))
        (k.strictMono_succAbove.monotone (Fin.castSucc_le_succ a))
      have g : (⟨m, by omega⟩ : Fin (n + 1)) = a.castSucc := rfl
      have h : (⟨m + 1, by omega⟩ : Fin (n + 1)) = a.succ := rfl
      rw [g] at h1; rw [h]; linarith
  have e : a6 Q = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < n), a9 (Q i.castSucc) (Q i.succ) := by
    unfold a6; congr 1; ext i; simp
  rw [e]
  exact (f n le_rfl).trans (aP P _ _)

def c5 {n : ℕ} (i j : Fin n) (_hij : i.1 < j.1) : Equiv.Perm (Fin (n + 1)) where
  toFun k := if h : i.1 < k.1 ∧ k.1 ≤ j.1 then ⟨i.1 + 1 + j.1 - k.1, by omega⟩ else k
  invFun k := if h : i.1 < k.1 ∧ k.1 ≤ j.1 then ⟨i.1 + 1 + j.1 - k.1, by omega⟩ else k
  left_inv k := by
    dsimp only; by_cases h1 : i.1 < k.1 ∧ k.1 ≤ j.1
    · rw [dif_pos h1, dif_pos (by dsimp; omega)]; ext; dsimp; omega
    · rw [dif_neg h1, dif_neg h1]
  right_inv k := by
    dsimp only; by_cases h1 : i.1 < k.1 ∧ k.1 ≤ j.1
    · rw [dif_pos h1, dif_pos (by dsimp; omega)]; ext; dsimp; omega
    · rw [dif_neg h1, dif_neg h1]

lemma dw {n : ℕ} (P : Fin (n + 1) → V2) (i j : Fin n) (r : i.1 < j.1) :
    a6 (P ∘ c5 i j r) + a9 (P i.castSucc) (P i.succ) + a9 (P j.castSucc) (P j.succ) =
      a6 P + a9 (P i.castSucc) (P j.castSucc) + a9 (P i.succ) (P j.succ) := by
  let σ := c5 i j r
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun k => if h : i.1 < k.1 ∧ k.1 < j.1 then ⟨i.1 + j.1 - k.1, by omega⟩ else k
      invFun := fun k => if h : i.1 < k.1 ∧ k.1 < j.1 then ⟨i.1 + j.1 - k.1, by omega⟩ else k
      left_inv := fun k => by
        dsimp only; by_cases h1 : i.1 < k.1 ∧ k.1 < j.1
        · rw [dif_pos h1, dif_pos (by dsimp; omega)]; ext; dsimp; omega
        · rw [dif_neg h1, dif_neg h1]
      right_inv := fun k => by
        dsimp only; by_cases h1 : i.1 < k.1 ∧ k.1 < j.1
        · rw [dif_pos h1, dif_pos (by dsimp; omega)]; ext; dsimp; omega
        · rw [dif_neg h1, dif_neg h1] }
  have h1 : a6 (P ∘ σ) = ∑ k : Fin n, a9 (P (σ (τ k).castSucc)) (P (σ (τ k).succ)) := by
    unfold a6; rw [← Equiv.sum_comp τ]; rfl
  have c : ∀ k : Fin n, k ≠ i → k ≠ j →
      a9 (P (σ (τ k).castSucc)) (P (σ (τ k).succ)) = a9 (P k.castSucc) (P k.succ) := by
    intro k t q
    have t' : k.1 ≠ i.1 := fun h => t (Fin.ext h)
    have q' : k.1 ≠ j.1 := fun h => q (Fin.ext h)
    by_cases d : i.1 < k.1 ∧ k.1 < j.1
    · have hτ : (τ k).1 = i.1 + j.1 - k.1 := by dsimp [τ]; rw [dif_pos d]
      have g : σ (τ k).castSucc = k.succ := by
        ext; dsimp [σ, c5]; rw [dif_pos (by simp [hτ]; omega)]; simp [hτ]; omega
      have p : σ (τ k).succ = k.castSucc := by
        ext; dsimp [σ, c5]; rw [dif_pos (by simp [hτ]; omega)]; simp [hτ]; omega
      rw [g, p, aU]
    · have hτ : τ k = k := by dsimp [τ]; rw [dif_neg d]
      rw [hτ]
      have g : σ k.castSucc = k.castSucc := by dsimp [σ, c5]; rw [dif_neg (by simp; omega)]
      have p : σ k.succ = k.succ := by dsimp [σ, c5]; rw [dif_neg (by simp; omega)]
      rw [g, p]
  have e : a9 (P (σ (τ i).castSucc)) (P (σ (τ i).succ)) = a9 (P i.castSucc) (P j.castSucc) := by
    have hτ : τ i = i := by dsimp [τ]; rw [dif_neg (by omega)]
    rw [hτ]
    have g : σ i.castSucc = i.castSucc := by dsimp [σ, c5]; rw [dif_neg (by simp)]
    have p : σ i.succ = j.castSucc := by ext; dsimp [σ, c5]; rw [dif_pos (by simp; omega)]; simp
    rw [g, p]
  have m : a9 (P (σ (τ j).castSucc)) (P (σ (τ j).succ)) = a9 (P i.succ) (P j.succ) := by
    have hτ : τ j = j := by dsimp [τ]; rw [dif_neg (by omega)]
    rw [hτ]
    have g : σ j.castSucc = i.succ := by ext; dsimp [σ, c5]; rw [dif_pos (by simp; omega)]; simp
    have p : σ j.succ = j.succ := by dsimp [σ, c5]; rw [dif_neg (by simp)]
    rw [g, p]
  have u : i ≠ j := fun h => by subst h; omega
  have a : ∀ (f : Fin n → ℝ), ∑ k : Fin n, f k =
      f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨u.symm, Finset.mem_univ j⟩)]; ring
  rw [h1, a, show a6 P = ∑ k : Fin n, a9 (P k.castSucc) (P k.succ) from rfl,
    a (fun k => a9 (P k.castSucc) (P k.succ)), e, m]
  have v : ∑ k ∈ (Finset.univ.erase i).erase j, a9 (P (σ (τ k).castSucc)) (P (σ (τ k).succ)) =
      ∑ k ∈ (Finset.univ.erase i).erase j, a9 (P k.castSucc) (P k.succ) :=
    sum_congr rfl fun k hk => c k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  linarith

lemma aE {n : ℕ} {P : Fin (n + 1) → V2} (d : bY P)
    {a b c : Fin (n + 1)} (j : a ≠ b) (m : b ≠ c) (p : a ≠ c) :
    a8 (P a) (P b) (P c) ≠ 0 := by
  intro h0
  have v : P a ≠ P b := fun h => by
    obtain ⟨u, hu⟩ := d a; have := hu b j.symm; rw [h] at this; linarith
  have q : ∃ t : ℝ, au (P c) (P a) = an t (au (P b) (P a)) := by
    unfold a8 ai at h0
    by_cases hx : (P b).1 - (P a).1 ≠ 0
    · refine ⟨((P c).1 - (P a).1) / ((P b).1 - (P a).1), ?_⟩
      apply Prod.ext <;> dsimp [au, an]
      · field_simp [hx]
      · field_simp [hx]; linarith
    · push Not at hx
      have r : (P b).2 - (P a).2 ≠ 0 := fun r => v (Prod.ext (by linarith) (by linarith))
      refine ⟨((P c).2 - (P a).2) / ((P b).2 - (P a).2), ?_⟩
      apply Prod.ext <;> dsimp [au, an]
      · dsimp only at h0; rw [hx] at h0
        have w : (P c).1 - (P a).1 = 0 :=
          (mul_eq_zero.mp (by linarith : ((P b).2 - (P a).2) * ((P c).1 - (P a).1) = 0)).resolve_left r
        rw [hx, mul_zero]; exact w
      · field_simp [r]
  obtain ⟨t, ht⟩ := q
  have g : (P c).1 = (1 - t) * (P a).1 + t * (P b).1 := by
    have := congrArg Prod.fst ht; dsimp [au, an] at this; linarith
  have f : (P c).2 = (1 - t) * (P a).2 + t * (P b).2 := by
    have := congrArg Prod.snd ht; dsimp [au, an] at this; linarith
  rcases le_or_gt t 0 with h1 | h1
  · obtain ⟨u, hu⟩ := d a
    have e : a5 (P c) u = (1 - t) * a5 (P a) u + t * a5 (P b) u := by
      unfold a5; rw [g, f]; ring
    nlinarith [hu b j.symm, hu c p.symm]
  · rcases le_or_gt t 1 with h2 | h2
    · obtain ⟨u, hu⟩ := d c
      have e : a5 (P c) u = (1 - t) * a5 (P a) u + t * a5 (P b) u := by
        unfold a5; rw [g, f]; ring
      nlinarith [hu a p, hu b m]
    · obtain ⟨u, hu⟩ := d b
      have e : a5 (P c) u = (1 - t) * a5 (P a) u + t * a5 (P b) u := by
        unfold a5; rw [g, f]; ring
      nlinarith [hu a j, hu c m.symm]

lemma cG {a b c : V2} (h : a8 a b c ≠ 0) :
    a9 a c < a9 a b + a9 b c := by
  have h1 : a9 a b ^ 2 = a0 (a.1 - b.1, a.2 - b.2) := Real.sq_sqrt (by unfold a0; positivity)
  have h2 : a9 b c ^ 2 = a0 (b.1 - c.1, b.2 - c.2) := Real.sq_sqrt (by unfold a0; positivity)
  have h3 : a9 a c ^ 2 = a0 (a.1 - c.1, a.2 - c.2) := Real.sq_sqrt (by unfold a0; positivity)
  have d : (a.1 - b.1) * (b.2 - c.2) - (a.2 - b.2) * (b.1 - c.1) ≠ 0 := by
    unfold a8 ai at h; intro h0; apply h; linarith
  have f : a5 (a.1 - b.1, a.2 - b.2) (b.1 - c.1, b.2 - c.2) < a9 a b * a9 b c := by
    have h4 : a5 (a.1 - b.1, a.2 - b.2) (b.1 - c.1, b.2 - c.2) ^ 2 < (a9 a b * a9 b c) ^ 2 := by
      rw [mul_pow, h1, h2]; unfold a5 a0
      nlinarith [sq_pos_of_ne_zero d]
    nlinarith [mul_nonneg (az a b) (az b c)]
  have e : a0 (a.1 - c.1, a.2 - c.2) =
      a0 (a.1 - b.1, a.2 - b.2) + a0 (b.1 - c.1, b.2 - c.2) +
        2 * a5 (a.1 - b.1, a.2 - b.2) (b.1 - c.1, b.2 - c.2) := by
    unfold a0 a5; ring
  nlinarith [az a c, az a b, az b c]

lemma cN {n : ℕ} {P : Fin (n + 1) → V2} (e : bY P)
    (a : ∀ σ : Equiv.Perm (Fin (n + 1)), a6 P ≤ a6 (P ∘ σ)) : cf P := by
  intro i j ha ⟨s, t, d, v, g, w, hX⟩
  let A := P i.castSucc; let B := P i.succ; let C := P j.castSucc; let D := P j.succ
  let X := aQ (an (1 - s) A) (an s B)
  have c : a9 A X + a9 X B = a9 A B := by
    have h1 : (A.1 - X.1, A.2 - X.2) = (s * (A.1 - B.1), s * (A.2 - B.2)) := by
      apply Prod.ext <;> dsimp [X, aQ, an] <;> ring
    have h2 : (X.1 - B.1, X.2 - B.2) = ((1 - s) * (A.1 - B.1), (1 - s) * (A.2 - B.2)) := by
      apply Prod.ext <;> dsimp [X, aQ, an] <;> ring
    have z : a9 A X = s * a9 A B := by
      unfold a9 a3; rw [h1]; unfold a0
      rw [show (s * (A.1 - B.1)) ^ 2 + (s * (A.2 - B.2)) ^ 2 = s ^ 2 * ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq d.le]
    have x : a9 X B = (1 - s) * a9 A B := by
      unfold a9 a3; rw [h2]; unfold a0
      rw [show ((1 - s) * (A.1 - B.1)) ^ 2 + ((1 - s) * (A.2 - B.2)) ^ 2 = (1 - s) ^ 2 * ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    linarith
  have f : a9 C X + a9 X D = a9 C D := by
    have h1 : (C.1 - X.1, C.2 - X.2) = (t * (C.1 - D.1), t * (C.2 - D.2)) := by
      apply Prod.ext <;> dsimp [X] <;> rw [hX] <;> dsimp [aQ, an] <;> ring
    have h2 : (X.1 - D.1, X.2 - D.2) = ((1 - t) * (C.1 - D.1), (1 - t) * (C.2 - D.2)) := by
      apply Prod.ext <;> dsimp [X] <;> rw [hX] <;> dsimp [aQ, an] <;> ring
    have z : a9 C X = t * a9 C D := by
      unfold a9 a3; rw [h1]; unfold a0
      rw [show (t * (C.1 - D.1)) ^ 2 + (t * (C.2 - D.2)) ^ 2 = t ^ 2 * ((C.1 - D.1) ^ 2 + (C.2 - D.2) ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq g.le]
    have x : a9 X D = (1 - t) * a9 C D := by
      unfold a9 a3; rw [h2]; unfold a0
      rw [show ((1 - t) * (C.1 - D.1)) ^ 2 + ((1 - t) * (C.2 - D.2)) ^ 2 = (1 - t) ^ 2 * ((C.1 - D.1) ^ 2 + (C.2 - D.2) ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    linarith
  have p : a8 A X C ≠ 0 := by
    have m : a8 A X C = s * a8 A B C := by unfold a8 ai X aQ an; ring
    rw [m]
    exact mul_ne_zero d.ne' (aE e
      (by intro h; have := congrArg Fin.val h; simp at this)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega))
  have y : a9 A C < a9 A X + a9 X C := cG p
  have u : a9 B D ≤ a9 B X + a9 X D := bA B X D
  have q := dw P i j (by omega)
  have r := a (c5 i j (by omega))
  rw [aU C X] at f; rw [aU X B] at c
  linarith

lemma cj : ∀ (n : ℕ) (P0 : Fin (n + 1) → V2), af P0 →
    aR ≤ a6 P0 ∨
      ∃ (m : ℕ) (P : Fin (m + 1) → V2), 2 ≤ m ∧ af P ∧ a6 P ≤ a6 P0 ∧
        bY P ∧ cf P := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P0 c
    by_cases hn : n ≤ 1
    · exact Or.inl (dK P0 c hn)
    · by_cases a : bY P0
      · obtain ⟨σ, -, e⟩ := exists_min_image Finset.univ
          (fun τ : Equiv.Perm (Fin (n + 1)) => a6 (P0 ∘ τ)) univ_nonempty
        refine Or.inr ⟨n, P0 ∘ σ, by omega,
          bl (fun v => (dn P0 σ v).ge) c,
          e 1 (Finset.mem_univ _), fun k => ?_, cN (fun k => ?_) (fun τ => ?_)⟩
        · obtain ⟨u, hu⟩ := a (σ k)
          exact ⟨u, fun j hj => hu (σ j) fun h => hj (σ.injective h)⟩
        · obtain ⟨u, hu⟩ := a (σ k)
          exact ⟨u, fun j hj => hu (σ j) fun h => hj (σ.injective h)⟩
        · simpa [Function.comp_assoc] using e (σ * τ) (Finset.mem_univ _)
      · unfold bY at a; push Not at a
        obtain ⟨k, hk⟩ := a
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        let Q : Fin (m + 1) → V2 := fun i => P0 (k.succAbove i)
        have f : af Q := bl (fun v => by
          rw [aq]; intro j
          by_cases q : j = k
          · subst q; obtain ⟨j', hj', g⟩ := hk v
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj'
            exact g.trans (ac Q v i)
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq q
            exact ac Q v i) c
        have d : a6 Q ≤ a6 P0 := dv P0 k
        rcases ih m (by omega) Q f with g | ⟨m', P, hm', t, w, p, r⟩
        · exact Or.inl (g.trans d)
        · exact Or.inr ⟨m', P, hm', t, w.trans d, p, r⟩

lemma ea {m : ℕ} (hm : 2 ≤ m) {P : Fin (m + 1) → V2} (x : bY P) :
    ∃ e : Fin (m + 1) ≃ Fin (m + 1),
      ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (P (e a)) (P (e b)) (P (e c)) := by
  classical
  -- Pick v0 minimizing (P v).2, breaking ties by (P v).1
  obtain ⟨v0, -, ht⟩ := exists_min_image Finset.univ (fun v : Fin (m + 1) => (P v).2) univ_nonempty
  let hf := Finset.univ.filter fun v : Fin (m + 1) => (P v).2 = (P v0).2
  have g1 : hf.Nonempty := ⟨v0, by simp [hf]⟩
  obtain ⟨b0, g5, g6⟩ := exists_min_image hf (fun v => (P v).1) g1
  have hq : (P b0).2 = (P v0).2 := (mem_filter.mp g5).2
  have n : ∀ v : Fin (m + 1), v ≠ b0 →
      (P b0).2 < (P v).2 ∨ ((P v).2 = (P b0).2 ∧ (P b0).1 < (P v).1) := by
    intro v t
    have hy : (P b0).2 ≤ (P v).2 := by rw [hq]; exact ht v (Finset.mem_univ _)
    rcases lt_or_eq_of_le hy with hh | hb
    · exact Or.inl hh
    · right; refine ⟨hb.symm, lt_of_le_of_ne (g6 v (by simp [hf, hb.symm, hq])) ?_⟩
      intro g4; obtain ⟨u, r⟩ := x b0
      have g9 : P v = P b0 := Prod.ext g4.symm hb.symm
      have := r v t; rw [g9] at this; linarith
  -- Strict total order on {v ≠ b0}: v ≺ w ↔ 0 < a8 (P b0) (P v) (P w)
  have hk : ∀ u v w : Fin (m + 1), u ≠ b0 → v ≠ b0 → w ≠ b0 →
      0 < a8 (P b0) (P u) (P v) → 0 < a8 (P b0) (P v) (P w) → 0 < a8 (P b0) (P u) (P w) := by
    intro u v w r t hw h1 h2
    let ux := (P u).1 - (P b0).1; let uy := (P u).2 - (P b0).2
    let vx := (P v).1 - (P b0).1; let vy := (P v).2 - (P b0).2
    let wx := (P w).1 - (P b0).1; let wy := (P w).2 - (P b0).2
    change 0 < ux * vy - uy * vx at h1
    change 0 < vx * wy - vy * wx at h2
    change 0 < ux * wy - uy * wx
    have gm : 0 ≤ uy := by rcases n u r with h | ⟨h, _⟩ <;> dsimp [uy] <;> linarith
    have gj : 0 ≤ vy := by rcases n v t with h | ⟨h, _⟩ <;> dsimp [vy] <;> linarith
    have gg : 0 ≤ wy := by rcases n w hw with h | ⟨h, _⟩ <;> dsimp [wy] <;> linarith
    have f3 : vy * (ux * wy - uy * wx) = uy * (vx * wy - vy * wx) + wy * (ux * vy - uy * vx) := by ring
    rcases lt_or_eq_of_le gj with gl | g7
    · by_cases q : uy = 0 ∧ wy = 0
      · rcases n u r with h | ⟨_, f4⟩; · dsimp [uy] at q; linarith
        rcases n w hw with h | ⟨_, f1⟩; · dsimp [wy] at q; linarith
        have : uy = 0 := q.1; have : wy = 0 := q.2
        have : 0 < ux := by dsimp [ux]; linarith
        have : 0 < wx := by dsimp [wx]; linarith
        -- Wait: if uy = 0 and wy = 0 then a8(b0, u, w) = 0, impossible if u ≠ w; if u = w then h1 + h2 = 0!
        have gk : u ≠ w := fun hb => by subst hb; linarith
        have := aE x r.symm gk hw.symm
        unfold a8 ai at this; apply absurd _ this; dsimp [ux, uy, wx, wy] at *; nlinarith
      · have g3 : 0 < uy * (vx * wy - vy * wx) + wy * (ux * vy - uy * vx) := by
          rcases lt_or_eq_of_le gm with f0 | gi
          · nlinarith
          · have gx : 0 < wy := lt_of_le_of_ne gg (fun h => q ⟨gi.symm, h.symm⟩)
            nlinarith
        nlinarith
    · rcases n v t with h | ⟨_, f2⟩
      · dsimp [vy] at g7; linarith
      · have gp : 0 < vx := by dsimp [vx]; linarith
        rw [← g7] at h1 h2; nlinarith
  let z (v : Fin (m + 1)) : ℕ :=
    if v = b0 then 0 else 1 + (Finset.univ.filter fun w => w ≠ b0 ∧ 0 < a8 (P b0) (P w) (P v)).card
  have hl : ∀ v, z v < m + 1 := fun v => by
    by_cases t : v = b0
    · dsimp only [z]; rw [if_pos t]; omega
    · dsimp only [z]; rw [if_neg t]
      have ga : (Finset.univ.filter fun w : Fin (m + 1) => w ≠ b0 ∧ 0 < a8 (P b0) (P w) (P v)) ⊆
          (Finset.univ.erase v).erase b0 := fun w hw => by
        simp only [mem_filter, Finset.mem_univ, true_and] at hw
        refine Finset.mem_erase.mpr ⟨hw.1, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩⟩
        subst h; unfold a8 ai at hw; linarith
      have g2 := Finset.card_le_card ga
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm t, Finset.mem_univ b0⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin] at g2; omega
  have g : ∀ u v : Fin (m + 1), u ≠ b0 → v ≠ b0 → 0 < a8 (P b0) (P u) (P v) → z u < z v := by
    intro u v r t hh
    dsimp only [z]; rw [if_neg r, if_neg t]
    have gh : (Finset.univ.filter fun w => w ≠ b0 ∧ 0 < a8 (P b0) (P w) (P u)) ⊂
        (Finset.univ.filter fun w => w ≠ b0 ∧ 0 < a8 (P b0) (P w) (P v)) := by
      rw [Finset.ssubset_iff_of_subset (fun w hw => by
        simp only [mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨hw.1, hk w u v hw.1 r t hw.2 hh⟩)]
      exact ⟨u, by simp [r, hh], by simp [a8, ai, mul_comm]⟩
    have := Finset.card_lt_card gh; omega
  let f : Fin (m + 1) → Fin (m + 1) := fun v => ⟨z v, hl v⟩
  have hn : Function.Injective f := fun u v hb => by
    by_contra hg
    have hg' : u ≠ v := hg
    have hr : z u = z v := congrArg Fin.val hb
    by_cases r : u = b0
    · have t : v ≠ b0 := fun h => hg' (r.trans h.symm)
      dsimp only [z] at hr; rw [if_pos r, if_neg t] at hr; omega
    · by_cases t : v = b0
      · dsimp only [z] at hr; rw [if_neg r, if_pos t] at hr; omega
      · have r' : u ≠ b0 := r; have t' : v ≠ b0 := t
        have hx := aE x r'.symm hg' t'.symm
        rcases lt_or_gt_of_ne hx with h1 | h2
        · have y : 0 < a8 (P b0) (P v) (P u) := by unfold a8 ai at h1 ⊢; linarith
          have := g v u t' r' y; omega
        · have := g u v r' t' h2; omega
  let e : Fin (m + 1) ≃ Fin (m + 1) := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hn)).symm
  have hz : e 0 = b0 := by
    apply e.symm.injective; rw [e.symm_apply_apply]; ext; change 0 = z b0; simp [z]
  have d : ∀ i j : Fin (m + 1), 0 < i → i < j → 0 < a8 (P (e 0)) (P (e i)) (P (e j)) := by
    intro i j hi g0
    have gd : e i ≠ b0 := fun h => by rw [← hz] at h; have := e.injective h; subst this; exact lt_irrefl _ hi
    have g8 : e j ≠ b0 := fun h => by rw [← hz] at h; have := e.injective h; subst this; exact not_lt_of_ge (Fin.zero_le _) (hi.trans g0)
    have hg : e i ≠ e j := fun h => ne_of_lt g0 (e.injective h)
    rw [hz]
    rcases lt_or_gt_of_ne (aE x gd.symm hg g8.symm) with h1 | h2
    · exfalso
      have y : 0 < a8 (P b0) (P (e j)) (P (e i)) := by unfold a8 ai at h1 ⊢; linarith
      have hh := g (e j) (e i) g8 gd y
      have f5 : z (e i) = i.1 := congrArg Fin.val (e.symm_apply_apply i)
      have gw : z (e j) = j.1 := congrArg Fin.val (e.symm_apply_apply j)
      have : i.1 < j.1 := g0; omega
    · exact h2
  refine ⟨e, fun a b c hab hbc => ?_⟩
  by_cases gc : a = 0
  · subst gc; exact d b c hab hbc
  · have p : 0 < a := lt_of_le_of_ne (Fin.zero_le a) (Ne.symm gc)
    have d1 := d a b p hab
    have d2 := d b c (p.trans hab) hbc
    have d3 := d a c p (hab.trans hbc)
    have hx := aE x (fun h => ne_of_lt hab (e.injective h))
      (fun h => ne_of_lt hbc (e.injective h)) (fun h => ne_of_lt (hab.trans hbc) (e.injective h))
    rcases lt_or_gt_of_ne hx with gn | y
    · exfalso
      obtain ⟨u, r⟩ := x (e b)
      have h0 := r (e 0) (fun h => by have := e.injective h; subst this; exact lt_irrefl _ (p.trans hab))
      have ha := r (e a) (fun h => ne_of_lt hab (e.injective h))
      have hc := r (e c) (fun h => ne_of_lt hbc (e.injective h).symm)
      have gb : a8 (P (e 0)) (P (e a)) (P (e b)) + a8 (P (e 0)) (P (e b)) (P (e c)) +
          (-a8 (P (e a)) (P (e b)) (P (e c))) = a8 (P (e 0)) (P (e a)) (P (e c)) := by
        unfold a8 ai; ring
      have gq : a8 (P (e 0)) (P (e a)) (P (e b)) * a5 (P (e c)) u +
          a8 (P (e 0)) (P (e b)) (P (e c)) * a5 (P (e a)) u +
          (-a8 (P (e a)) (P (e b)) (P (e c))) * a5 (P (e 0)) u =
          a8 (P (e 0)) (P (e a)) (P (e c)) * a5 (P (e b)) u := by
        unfold a8 ai a5; ring
      have go : a8 (P (e 0)) (P (e a)) (P (e b)) * a5 (P (e c)) u <
          a8 (P (e 0)) (P (e a)) (P (e b)) * a5 (P (e b)) u := mul_lt_mul_of_pos_left hc d1
      have gr : a8 (P (e 0)) (P (e b)) (P (e c)) * a5 (P (e a)) u <
          a8 (P (e 0)) (P (e b)) (P (e c)) * a5 (P (e b)) u := mul_lt_mul_of_pos_left ha d2
      have gs : (-a8 (P (e a)) (P (e b)) (P (e c))) * a5 (P (e 0)) u <
          (-a8 (P (e a)) (P (e b)) (P (e c))) * a5 (P (e b)) u := mul_lt_mul_of_pos_left h0 (by linarith)
      have : a8 (P (e 0)) (P (e a)) (P (e c)) * a5 (P (e b)) u =
          a8 (P (e 0)) (P (e a)) (P (e b)) * a5 (P (e b)) u +
          a8 (P (e 0)) (P (e b)) (P (e c)) * a5 (P (e b)) u +
          (-a8 (P (e a)) (P (e b)) (P (e c))) * a5 (P (e b)) u := by rw [← gb]; ring
      linarith
    · exact y

-- ============================================================
-- 4. Cyclic Order, Chord Crossing, and Bitonic Deque Path
-- ============================================================

def zc {n : ℕ} (a b : Fin n) : ℕ := (b.1 + n - a.1) % n

def av {n : ℕ} (a : Fin (n + 1)) (d : ℕ) : Fin (n + 1) :=
  ⟨(a.1 + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

def bB {n : ℕ} (a : Fin (n + 1)) (d : ℕ) : Fin (n + 1) :=
  ⟨(a.1 + (n + 1) - d % (n + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

lemma bI {n : ℕ} (a b : Fin (n + 1)) : zc a b < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)

lemma aX {n : ℕ} (a : Fin (n + 1)) : zc a a = 0 := by
  unfold zc; rw [show a.1 + (n + 1) - a.1 = n + 1 by omega, Nat.mod_self]

lemma dx {n : ℕ} {a b : Fin (n + 1)} : zc a b = 0 ↔ a = b := by
  constructor
  · intro h; unfold zc at h
    have e := a.2; have d := b.2
    ext; by_cases c : a.1 ≤ b.1
    · rw [show b.1 + (n + 1) - a.1 = (b.1 - a.1) + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega : b.1 + (n + 1) - a.1 < n + 1)] at h; omega
  · rintro rfl; exact aX a

lemma cA {n : ℕ} {a b : Fin (n + 1)} (h : a ≠ b) : 0 < zc a b :=
  Nat.pos_of_ne_zero fun h0 => h (dx.mp h0)

lemma aK {n : ℕ} (a : Fin (n + 1)) (d : ℕ) (hd : d < n + 1) : zc a (av a d) = d := by
  unfold zc av; dsimp only
  have e := a.2
  by_cases h1 : a.1 + d < n + 1
  · rw [Nat.mod_eq_of_lt h1, show a.1 + d + (n + 1) - a.1 = d + (n + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have c : (a.1 + d) % (n + 1) = a.1 + d - (n + 1) := by
      conv_lhs => rw [show a.1 + d = (a.1 + d - (n + 1)) + (n + 1) by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [c, show a.1 + d - (n + 1) + (n + 1) - a.1 = d by omega, Nat.mod_eq_of_lt hd]

lemma bF {n : ℕ} (a b : Fin (n + 1)) : av a (zc a b) = b := by
  ext; unfold av zc; dsimp only
  have d := a.2; have c := b.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show a.1 + (b.1 + (n + 1) - a.1) = b.1 + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt c]

lemma bK {n : ℕ} {a b c : Fin (n + 1)} (h : zc a b = zc a c) : b = c := by
  rw [← bF a b, ← bF a c, h]

lemma dt {n : ℕ} (a : Fin (n + 1)) (d : ℕ) (hd : d < n + 1) : zc (bB a d) a = d := by
  unfold zc bB; dsimp only; rw [Nat.mod_eq_of_lt hd]
  have e := a.2
  by_cases h1 : d ≤ a.1
  · have c : (a.1 + (n + 1) - d) % (n + 1) = a.1 - d := by
      rw [show a.1 + (n + 1) - d = (a.1 - d) + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [c, show a.1 + (n + 1) - (a.1 - d) = d + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · rw [Nat.mod_eq_of_lt (by omega : a.1 + (n + 1) - d < n + 1),
      show a.1 + (n + 1) - (a.1 + (n + 1) - d) = d by omega, Nat.mod_eq_of_lt hd]

lemma du {n : ℕ} (a b : Fin (n + 1)) : bB a (zc b a) = b := by
  apply bK (a := b)
  by_cases c : b = a
  · subst c; rw [aX]
    have h0 : bB b 0 = b := by
      ext; unfold bB; dsimp only; simp [Nat.mod_eq_of_lt b.2]
    rw [h0, aX]
  · have d := bI b a
    have h1 := dt a (zc b a) d
    have h2 : ∀ x y : Fin (n + 1), x ≠ y → zc x y + zc y x = n + 1 := fun x y hxy => by
      have p := x.2; have m := y.2; unfold zc
      by_cases f : x.1 ≤ y.1
      · have d' : x.1 < y.1 := lt_of_le_of_ne f fun h => hxy (Fin.ext h)
        rw [show y.1 + (n + 1) - x.1 = (y.1 - x.1) + (n + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : x.1 + (n + 1) - y.1 < n + 1)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : y.1 + (n + 1) - x.1 < n + 1),
          show x.1 + (n + 1) - y.1 = (x.1 - y.1) + (n + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    have g : bB a (zc b a) ≠ a := fun heq => by rw [heq, aX] at h1; exact (cA c).ne' h1.symm
    have e := h2 (bB a (zc b a)) a g
    have j := h2 b a c
    have := bK (a := a) (by omega : zc a (bB a (zc b a)) = zc a b)
    rw [this]

lemma bV {n : ℕ} {a b : Fin (n + 1)} (h : a ≠ b) : zc a b + zc b a = n + 1 := by
  have e := a.2; have f := b.2; unfold zc
  by_cases c : a.1 ≤ b.1
  · have d : a.1 < b.1 := lt_of_le_of_ne c fun heq => h (Fin.ext heq)
    rw [show b.1 + (n + 1) - a.1 = (b.1 - a.1) + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : a.1 + (n + 1) - b.1 < n + 1)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : b.1 + (n + 1) - a.1 < n + 1),
      show a.1 + (n + 1) - b.1 = (a.1 - b.1) + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

lemma aI {n : ℕ} {a b c : Fin (n + 1)} (h : zc a b ≤ zc a c) :
    zc b c = zc a c - zc a b := by
  have h1 := bF a b; have h2 := bF a c
  have d := bI a c
  have h3 : av b (zc a c - zc a b) = c := by
    ext; unfold av; dsimp only
    have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
    unfold av at h1' h2'; dsimp only at h1' h2'
    rw [← h1', ← h2', Nat.mod_add_mod, show a.1 + zc a b + (zc a c - zc a b) = a.1 + zc a c by omega]
  conv_lhs => rw [← h3]
  exact aK b _ (by omega)

lemma bo {n : ℕ} {a b c : Fin (n + 1)} (h : zc a b + zc b c < n + 1) :
    zc a c = zc a b + zc b c := by
  have h1 : av a (zc a b + zc b c) = c := by
    have : av a (zc a b + zc b c) = av (av a (zc a b)) (zc b c) := by
      ext; unfold av; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [this, bF, bF]
  conv_lhs => rw [← h1]
  exact aK a _ h

lemma bd {n : ℕ} (a : Fin (n + 1)) (d₁ d₂ : ℕ) : av (av a d₁) d₂ = av a (d₁ + d₂) := by
  ext; unfold av; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]

lemma dy {n : ℕ} {a b c : Fin (n + 1)} (h1 : 0 < zc a b) (h2 : zc a b < zc a c) :
    (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  have f := a.2; have h := b.2; have g := c.2
  have d : ∀ x : Fin (n + 1), zc a x = if a.1 ≤ x.1 then x.1 - a.1 else x.1 + (n + 1) - a.1 := fun x => by
    unfold zc; split_ifs with e
    · rw [show x.1 + (n + 1) - a.1 = (x.1 - a.1) + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [d b] at h1 h2; rw [d c] at h2
  split_ifs at h1 h2
  · left; exact ⟨show a.1 < b.1 by omega, show b.1 < c.1 by omega⟩
  · right; right; exact ⟨show c.1 < a.1 by omega, show a.1 < b.1 by omega⟩
  · omega
  · right; left; exact ⟨show b.1 < c.1 by omega, show c.1 < a.1 by omega⟩

lemma aF {m : ℕ} {V : Fin (m + 1) → V2}
    (hDet : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (V a) (V b) (V c))
    {a b c : Fin (m + 1)} (h1 : 0 < zc a b) (h2 : zc a b < zc a c) :
    0 < a8 (V a) (V b) (V c) := by
  have d : ∀ x y z : V2, a8 x y z = a8 y z x := fun x y z => by unfold a8 ai; ring
  rcases dy h1 h2 with ⟨g, e⟩ | ⟨e, f⟩ | ⟨f, g⟩
  · exact hDet a b c g e
  · rw [d]; exact hDet b c a e f
  · rw [d, d]; exact hDet c a b f g

lemma d5 {m : ℕ} {V : Fin (m + 1) → V2}
    (hDet : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (V a) (V b) (V c))
    {a b c d : Fin (m + 1)} (h1 : 0 < zc a b) (h2 : zc a b < zc a c) (h3 : zc a c < zc a d) :
    dS (V a) (V c) (V b) (V d) := by
  have x := bI a d
  have v : zc b c = zc a c - zc a b := aI h2.le
  have w : zc b d = zc a d - zc a b := aI (h2.trans h3).le
  have q : zc c d = zc a d - zc a c := aI h3.le
  have p : zc d a = m + 1 - zc a d := by
    have := bV (a := a) (b := d) (fun h => by subst h; rw [aX] at h3; omega); omega
  have u : zc d b = zc d a + zc a b := bo (by omega)
  have n : zc d c = zc d a + zc a c := bo (by omega)
  have r : zc b a = m + 1 - zc a b := by
    have := bV (a := a) (b := b) (fun h => by subst h; rw [aX] at h1; omega); omega
  have y : zc c a = m + 1 - zc a c := by
    have := bV (a := a) (b := c) (fun h => by subst h; rw [aX] at h2; omega); omega
  have j : zc c b = zc c a + zc a b := bo (by omega)
  have z : 0 < a8 (V a) (V b) (V d) := aF hDet h1 (h2.trans h3)
  have u2 : 0 < a8 (V c) (V d) (V b) := aF hDet (by omega) (by omega)
  have g : 0 < a8 (V b) (V c) (V a) := aF hDet (by omega) (by omega)
  have v2 : 0 < a8 (V d) (V a) (V c) := aF hDet (by omega) (by omega)
  have f : a8 (V a) (V b) (V d) + a8 (V c) (V d) (V b) =
      a8 (V b) (V c) (V a) + a8 (V d) (V a) (V c) := by unfold a8 ai; ring
  have e : 0 < a8 (V a) (V b) (V d) + a8 (V c) (V d) (V b) := by linarith
  let s := a8 (V a) (V b) (V d) / (a8 (V a) (V b) (V d) + a8 (V c) (V d) (V b))
  let t := a8 (V b) (V c) (V a) / (a8 (V b) (V c) (V a) + a8 (V d) (V a) (V c))
  refine ⟨s, t, div_pos z e, (div_lt_one e).mpr (by linarith),
    div_pos g (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
  apply Prod.ext <;> (dsimp [s, t, aQ, an]; rw [← f]; field_simp [e.ne']; unfold a8 ai; ring)

lemma cI {m : ℕ} {P : Fin (m + 1) → V2} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (hDet : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (P (e a)) (P (e b)) (P (e c)))
    (hg : cf P) (k : Fin m)
    {lo hi : ℕ} (_hhi : hi ≤ m) (ha : hi < k.1 ∨ k.1 + 1 < lo)
    {p q : Fin (m + 1)} (hp : lo ≤ p.1 ∧ p.1 ≤ hi) (hq : lo ≤ q.1 ∧ q.1 ≤ hi)
    (hf : 0 < zc (e.symm k.castSucc) (e.symm p) ∧ zc (e.symm k.castSucc) (e.symm p) < zc (e.symm k.castSucc) (e.symm k.succ))
    (hh : zc (e.symm k.castSucc) (e.symm k.succ) < zc (e.symm k.castSucc) (e.symm q)) : False := by
  let a := e.symm k.castSucc; let b := e.symm k.succ
  let f (j : Fin (m + 1)) : Prop := zc a (e.symm j) < zc a b
  have hr : ∃ i : Fin m, lo ≤ i.1 ∧ i.1 + 1 ≤ hi ∧
      ((f i.castSucc ∧ ¬ f i.succ) ∨ (¬ f i.castSucc ∧ f i.succ)) := by
    have u : ∀ d : ℕ, ∀ r s : Fin (m + 1), lo ≤ r.1 → s.1 ≤ hi → s.1 = r.1 + d →
        (f r ↔ ¬ f s) →
        ∃ i : Fin m, lo ≤ i.1 ∧ i.1 + 1 ≤ hi ∧ ((f i.castSucc ∧ ¬ f i.succ) ∨ (¬ f i.castSucc ∧ f i.succ)) := by
      intro d; induction d with
      | zero => intro r s _ _ h hn; have : r = s := Fin.ext h.symm; subst this; tauto
      | succ d ih =>
        intro r s g3 hv h hn
        let r' : Fin (m + 1) := ⟨r.1 + 1, by omega⟩
        let i0 : Fin m := ⟨r.1, by omega⟩
        by_cases ht : f r ↔ f r'
        · exact ih r' s (by dsimp [r']; omega) hv (by dsimp [r']; omega) (by tauto)
        · exact ⟨i0, by dsimp [i0]; omega, by dsimp [i0]; omega, by
            have hc : i0.castSucc = r := Fin.ext rfl
            have hs : i0.succ = r' := Fin.ext rfl
            rw [hc, hs]; tauto⟩
    rcases le_or_gt p.1 q.1 with g5 | hz
    · exact u (q.1 - p.1) p q hp.1 hq.2 (by omega) (by
        have h1 : f p := hf.2
        have h2 : ¬ f q := not_lt_of_ge hh.le
        tauto)
    · exact u (p.1 - q.1) q p hq.1 hp.2 (by omega) (by
        have h1 : f p := hf.2
        have h2 : ¬ f q := not_lt_of_ge hh.le
        tauto)
  obtain ⟨i, hx, g0, hy⟩ := hr
  have w : ∀ x : Fin (m + 1), lo ≤ x.1 → x.1 ≤ hi → e.symm x ≠ a := fun x hx1 hx2 h => by
    have := e.symm.injective h; have := congrArg Fin.val this; simp at this; omega
  have n : ∀ x : Fin (m + 1), lo ≤ x.1 → x.1 ≤ hi → e.symm x ≠ b := fun x hx1 hx2 h => by
    have := e.symm.injective h; have := congrArg Fin.val this; simp at this; omega
  have g : dS (P k.castSucc) (P k.succ) (P i.castSucc) (P i.succ) := by
    have hw : P (e a) = P k.castSucc := by simp [a]
    have hu : P (e b) = P k.succ := by simp [b]
    have hj : P (e (e.symm i.castSucc)) = P i.castSucc := by simp
    have hl : P (e (e.symm i.succ)) = P i.succ := by simp
    rw [← hw, ← hu, ← hj, ← hl]
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have v : 0 < zc a (e.symm i.castSucc) := cA (w i.castSucc (by simp; omega) (by simp; omega)).symm
      have y : zc a b < zc a (e.symm i.succ) := lt_of_le_of_ne (not_lt.mp h2) fun h =>
        n i.succ (by simp; omega) (by simp; omega) (bK h.symm)
      exact d5 hDet v h1 y
    · have v : 0 < zc a (e.symm i.succ) := cA (w i.succ (by simp; omega) (by simp; omega)).symm
      have y : zc a b < zc a (e.symm i.castSucc) := lt_of_le_of_ne (not_lt.mp h1) fun h =>
        n i.castSucc (by simp; omega) (by simp; omega) (bK h.symm)
      obtain ⟨s, t, hb, z, he, hk, hX⟩ := d5 hDet v h2 y
      exact ⟨s, 1 - t, hb, z, by linarith, by linarith, by
        rw [hX]; apply Prod.ext <;> dsimp [aQ, an] <;> ring⟩
  rcases ha with g1 | hz
  · have ho : i.1 + 1 < k.1 := by omega
    obtain ⟨s, t, hb, z, he, hk, hX⟩ := g
    exact hg i k ho ⟨t, s, he, hk, hb, z, hX.symm⟩
  · exact hg k i (by omega) g

lemma dz {m : ℕ} {P : Fin (m + 1) → V2} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (hDet : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (P (e a)) (P (e b)) (P (e c)))
    (hp : cf P) :
    ∀ k : Fin (m + 1), ∃ L : Fin (m + 1),
      (∀ j : Fin (m + 1), j.1 ≤ k.1 ↔ zc L (e.symm j) ≤ k.1) ∧
      (e.symm k = L ∨ zc L (e.symm k) = k.1) := by
  intro k
  obtain ⟨kv, hx⟩ := k
  induction kv with
  | zero =>
    refine ⟨e.symm 0, fun j => ?_, Or.inl rfl⟩
    simp only [Nat.le_zero, dx]
    exact ⟨fun h => by rw [show j = 0 from Fin.ext h], fun h => congrArg Fin.val (e.symm.injective h.symm)⟩
  | succ kv ih =>
    obtain ⟨L, hL, v⟩ := ih (by omega)
    dsimp only at hL v ⊢
    let g : Fin m := ⟨kv, by omega⟩
    let a := e.symm g.castSucc
    let b := e.symm g.succ
    have hh : kv < zc L b := by
      by_contra u; push Not at u
      have : g.succ.1 ≤ kv := (hL g.succ).mpr u
      simp [g] at this
    have hl : zc L b < m + 1 := bI L b
    have hk : zc L a ≤ kv := by
      rcases v with h1 | h2
      · change a = L at h1; rw [h1, aX]; omega
      · exact le_of_eq h2
    have t : zc L b = kv + 1 ∨ zc L b = m := by
      by_contra ha; push Not at ha
      have hn : kv + 1 < zc L b := by omega
      have ho : zc L b < m := by omega
      let f := av L (kv + 1); let n := av L m
      have hd : zc L f = kv + 1 := aK L (kv + 1) (by omega)
      have hc : zc L n = m := aK L m (by omega)
      have hr : kv + 1 < (e f).1 := by
        have h1 : ¬ (e f).1 ≤ kv := fun h => by have := (hL (e f)).mp h; rw [e.symm_apply_apply, hd] at this; omega
        have h2 : (e f).1 ≠ kv + 1 := fun h => by
          have : e f = g.succ := Fin.ext h
          have : f = b := by dsimp [b]; rw [← this, e.symm_apply_apply]
          rw [this] at hd; omega
        omega
      have hq : kv + 1 < (e n).1 := by
        have h1 : ¬ (e n).1 ≤ kv := fun h => by have := (hL (e n)).mp h; rw [e.symm_apply_apply, hc] at this; omega
        have h2 : (e n).1 ≠ kv + 1 := fun h => by
          have : e n = g.succ := Fin.ext h
          have : n = b := by dsimp [b]; rw [← this, e.symm_apply_apply]
          rw [this] at hc; omega
        omega
      have hg : zc a b = zc L b - zc L a := aI (by omega)
      have he : zc a f = zc L f - zc L a := aI (by omega)
      have hf : zc a n = zc L n - zc L a := aI (by omega)
      exact cI hDet hp g (lo := kv + 2) (hi := m) le_rfl (Or.inr (by simp [g]))
        (p := e f) (q := e n) ⟨by omega, Nat.lt_succ_iff.mp (e f).2⟩ ⟨by omega, Nat.lt_succ_iff.mp (e n).2⟩
        (by rw [e.symm_apply_apply]; change 0 < zc a f ∧ zc a f < zc a b; omega)
        (by rw [e.symm_apply_apply]; change zc a b < zc a n; omega)
    rcases t with d | w
    · refine ⟨L, fun j => ?_, Or.inr d⟩
      by_cases hj : j.1 = kv + 1
      · have y : j = g.succ := Fin.ext hj
        subst y
        exact ⟨fun _ => by change zc L b ≤ kv + 1; omega, fun _ => by simp [g]⟩
      · constructor
        · intro u; exact ((hL j).mp (by omega)).trans (by omega)
        · intro hb
          rcases lt_or_eq_of_le hb with hy | hs
          · exact ((hL j).mpr (by omega)).trans (by omega)
          · exfalso; have := bK (hs.trans d.symm)
            exact hj (congrArg Fin.val (e.symm.injective this))
    · let L' := av L m
      have z' : zc L L' = m := aK L m (by omega)
      have r : L' = b := bK (a := L) (z'.trans w.symm)
      have ht : zc L' L = 1 := by
        have x : L' ≠ L := fun h => by rw [h, aX] at z'; omega
        have := bV x; omega
      refine ⟨L', fun j => ?_, Or.inl r.symm⟩
      by_cases hj : j.1 = kv + 1
      · have y : j = g.succ := Fin.ext hj
        subst y
        exact ⟨fun _ => by change zc L' b ≤ kv + 1; rw [← r, aX]; omega, fun _ => by simp [g]⟩
      · constructor
        · intro u
          have h1 := (hL j).mp (by omega)
          have hw := bo (a := L') (b := L) (c := e.symm j) (by omega)
          omega
        · intro hb
          have x : e.symm j ≠ L' := fun h => hj (congrArg Fin.val (e.symm.injective (h.trans r)))
          have hv : 0 < zc L' (e.symm j) := cA x.symm
          have hu := aI (a := L') (b := L) (c := e.symm j) (by omega)
          have := (hL j).mpr (by omega); omega

lemma dL {m : ℕ} {P : Fin (m + 1) → V2} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (hDet : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (P (e a)) (P (e b)) (P (e c)))
    (ho : cf P) :
    let d := e.symm 0
    let j := e.symm (Fin.last m)
    (∀ x y : Fin (m + 1), zc d x < zc d y → zc d y ≤ zc d j → e x < e y) ∧
    (∀ x y : Fin (m + 1), zc d j ≤ zc d x → zc d x < zc d y → e y < e x) := by
  intro d j
  have ha := dz hDet ho
  constructor
  · intro x y n hu
    by_cases hy : e y = Fin.last m
    · rw [hy]; exact lt_of_le_of_ne (Fin.le_last _) fun h => by
        have : x = y := e.injective (h.trans hy.symm); subst this; exact lt_irrefl _ n
    · by_contra p; push Not at p
      have hc : x ≠ y := fun h => by subst h; exact lt_irrefl _ n
      have hb : e y < e x := lt_of_le_of_ne p fun h => hc (e.injective h.symm)
      obtain ⟨L, hL, _⟩ := ha (e y)
      have w : zc L d ≤ (e y).1 := by simpa [d] using (hL 0).mp (Nat.zero_le _)
      have hq : zc L y ≤ (e y).1 := by simpa using (hL (e y)).mp le_rfl
      have hk : (e y).1 < zc L x := by
        by_contra f; push Not at f
        have := (hL (e x)).mpr (by simpa using f); exact not_lt_of_ge this hb
      have q : (e y).1 < zc L j := by
        by_contra f; push Not at f
        have := (hL (Fin.last m)).mpr (by simpa [j] using f)
        exact hy (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp (e y).2) this))
      have hf : zc L d < zc L j := by omega
      have r : zc d j = zc L j - zc L d := aI hf.le
      have u : zc d x = zc L x - zc L d := aI (by omega)
      by_cases hr : zc L d ≤ zc L y
      · have z : zc d y = zc L y - zc L d := aI hr
        omega
      · have hh := bI L d
        have he : zc y d = zc L d - zc L y := aI (by omega)
        have t : d ≠ y := fun h => by subst h; rw [aX] at n; omega
        have hg := bV t
        have hs := bI L j
        omega
  · intro x y ht n
    by_cases hx : e x = Fin.last m
    · rw [hx]; exact lt_of_le_of_ne (Fin.le_last _) fun h => by
        have : y = x := e.injective (h.trans hx.symm); subst this; exact lt_irrefl _ n
    · by_contra p; push Not at p
      have hc : x ≠ y := fun h => by subst h; exact lt_irrefl _ n
      have hb : e x < e y := lt_of_le_of_ne p fun h => hc (e.injective h)
      obtain ⟨L, hL, _⟩ := ha (e x)
      have w : zc L d ≤ (e x).1 := by simpa [d] using (hL 0).mp (Nat.zero_le _)
      have hl : zc L x ≤ (e x).1 := by simpa using (hL (e x)).mp le_rfl
      have hj : (e x).1 < zc L y := by
        by_contra f; push Not at f
        have := (hL (e y)).mpr (by simpa using f); exact not_lt_of_ge this hb
      have q : (e x).1 < zc L j := by
        by_contra f; push Not at f
        have := (hL (Fin.last m)).mpr (by simpa [j] using f)
        exact hx (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp (e x).2) this))
      have r : zc d j = zc L j - zc L d := aI (by omega)
      have z : zc d y = zc L y - zc L d := aI (by omega)
      by_cases hn : zc L d ≤ zc L x
      · have u : zc d x = zc L x - zc L d := aI hn
        omega
      · have hd : zc x d = zc L d - zc L x := aI (by omega)
        have v : d ≠ x := fun h => by
          subst h; rw [aX] at ht
          have := cA (fun h0 : d = j => by
            have := congrArg Fin.val (e.symm.injective h0); simp at this; omega)
          omega
        have hg := bV v
        have hp := bI L y
        omega

/- Section 5A: be pattern & cut-set g -/

def be {K n : ℕ} (ι : Fin K → Fin (n + 1)) : Prop :=
  ∀ i₁ i₂ i₃ i₄ : Fin K, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
    ¬ (ι i₁ < ι i₂ ∧ ι i₃ < ι i₂ ∧ ι i₃ < ι i₄)

lemma cU {K M n : ℕ} {ι : Fin M → Fin (n + 1)} (h : be ι)
    {f : Fin K → Fin M} (hf : Monotone f) : be (fun k => ι (f k)) := by
  intro i₁ i₂ i₃ i₄ g m j ⟨e, hd, d⟩
  have c : ∀ {a b : Fin K}, a < b → ι (f a) ≠ ι (f b) → f a < f b := fun hab hne =>
    lt_of_le_of_ne (hf hab.le) fun heq => hne (congrArg ι heq)
  exact h (f i₁) (f i₂) (f i₃) (f i₄) (c g e.ne) (c m hd.ne') (c j d.ne) ⟨e, hd, d⟩

lemma dT {m : ℕ} {ι : Fin (m + 1) → Fin (m + 1)} {j0 jm : Fin (m + 1)}
    (h1 : ∀ a b, a < b → b ≤ j0 → ι b < ι a)
    (h2 : ∀ a b, j0 ≤ a → a < b → b ≤ jm → ι a < ι b)
    (h3 : ∀ a b, jm ≤ a → a < b → ι b < ι a) : be ι := by
  intro i₁ i₂ i₃ i₄ d j h ⟨n, hd, g⟩
  have e : j0 < i₂ := by
    by_contra c; push Not at c; exact not_lt_of_gt (h1 i₁ i₂ d c) n
  have f : i₃ < jm := by
    by_contra c; push Not at c; exact not_lt_of_gt (h3 i₃ i₄ c h) g
  exact not_lt_of_gt (h2 i₂ i₃ e.le j f.le) hd

def eh {K : ℕ} (S : Fin K → Prop) : Prop :=
  ∀ i₁ i₂ i₃ i₄ : Fin K, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ → ¬ (¬ S i₁ ∧ S i₂ ∧ ¬ S i₃ ∧ S i₄)

lemma bL {K n : ℕ} {ι : Fin K → Fin (n + 1)} (h : be ι) (t : ℕ) :
    eh (fun k => t ≤ (ι k).1) := by
  intro i₁ i₂ i₃ i₄ a c d ⟨h1, h2, h3, h4⟩
  exact h i₁ i₂ i₃ i₄ a c d ⟨show (ι i₁).1 < (ι i₂).1 by omega,
    show (ι i₃).1 < (ι i₂).1 by omega, show (ι i₃).1 < (ι i₄).1 by omega⟩

lemma ci {K : ℕ} {S : Fin (K + 1) → Prop} (h : eh S)
    (e : S 0 → S (Fin.last K)) :
    (S 0 ∧ S (Fin.last K) ∧ ∀ a b c : Fin (K + 1), a < b → b < c → ¬ S a → ¬ S c → ¬ S b) ∨
    (¬ S 0 ∧ ¬ S (Fin.last K) ∧ ∀ a b c : Fin (K + 1), a < b → b < c → S a → S c → S b) ∨
    (¬ S 0 ∧ S (Fin.last K) ∧ ∀ a b : Fin (K + 1), a < b → S a → S b) := by
  by_cases h0 : S 0
  · left; refine ⟨h0, e h0, fun a b c hab hbc ha hc hb => ?_⟩
    have g : c < Fin.last K := lt_of_le_of_ne (Fin.le_last c) fun heq => hc (heq ▸ e h0)
    exact h a b c (Fin.last K) hab hbc g ⟨ha, hb, hc, e h0⟩
  · by_cases hL : S (Fin.last K)
    · right; right; refine ⟨h0, hL, fun a b hab ha => ?_⟩
      by_contra hb
      have d : 0 < a := lt_of_le_of_ne (Fin.zero_le a) fun heq => h0 (heq ▸ ha)
      have f : b < Fin.last K := lt_of_le_of_ne (Fin.le_last b) fun heq => hb (heq ▸ hL)
      exact h 0 a b (Fin.last K) d hab f ⟨h0, ha, hb, hL⟩
    · right; left; refine ⟨h0, hL, fun a b c hab hbc ha hc => ?_⟩
      by_contra hb
      have d : 0 < a := lt_of_le_of_ne (Fin.zero_le a) fun heq => h0 (heq ▸ ha)
      exact h 0 a b c d hab hbc ⟨h0, ha, hb, hc⟩

lemma aB {K : ℕ} (P : Fin K → Prop) [DecidablePred P]
    (f : ∀ a b c : Fin K, a < b → b < c → P a → P c → P b) :
    (∀ k, ¬ P k) ∨ ∃ l r : Fin K, l ≤ r ∧ ∀ k : Fin K, P k ↔ l ≤ k ∧ k ≤ r := by
  by_cases e : ∃ k, P k
  · right
    let s : Finset (Fin K) := Finset.univ.filter P
    have d : s.Nonempty := by obtain ⟨k, hk⟩ := e; exact ⟨k, mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    refine ⟨s.min' d, s.max' d, min'_le _ _ (max'_mem s d), fun k => ⟨fun hk => ?_, fun ⟨hl, hr⟩ => ?_⟩⟩
    · have hm : k ∈ s := mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      exact ⟨min'_le s k hm, Finset.le_max' s k hm⟩
    · have j : P (s.min' d) := (mem_filter.mp (min'_mem s d)).2
      have m : P (s.max' d) := (mem_filter.mp (max'_mem s d)).2
      rcases eq_or_lt_of_le hl with rfl | h
      · exact j
      · rcases eq_or_lt_of_le hr with rfl | g
        · exact m
        · exact f _ k _ h g j m
  · left; push Not at e; exact e

lemma b8 {K : ℕ} (P : Fin K → Prop) [DecidablePred P]
    (g : ∀ a b : Fin K, a < b → P a → P b) (f : ∃ k, P k) :
    ∃ l : Fin K, ∀ k : Fin K, P k ↔ l ≤ k := by
  let s : Finset (Fin K) := Finset.univ.filter P
  have d : s.Nonempty := by obtain ⟨k, hk⟩ := f; exact ⟨k, mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  refine ⟨s.min' d, fun k => ⟨fun hk => min'_le s k (mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), fun e => ?_⟩⟩
  have c : P (s.min' d) := (mem_filter.mp (min'_mem s d)).2
  rcases eq_or_lt_of_le e with rfl | h
  · exact c
  · exact g _ k h c

/- Section 5B: ae, zd, ak, support monotonicity, and hull placement -/

structure ae {m : ℕ} (W : Fin (m + 1) → V2) : Prop where
  hm : 2 ≤ m
  h0 : W 0 = (0, 0)
  hL : (W (Fin.last m)).2 = 0 ∧ 0 < (W (Fin.last m)).1
  hDet : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (W c) (W b) (W a)

lemma ae.y_pos {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W)
    {j : Fin (m + 1)} (c : 0 < j.1) (d : j.1 < m) : 0 < (W j).2 := by
  have f := hW.hDet 0 j (Fin.last m) (show (0 : Fin (m + 1)) < j from c) (show j < Fin.last m from d)
  rw [hW.h0] at f
  have e := hW.hL.1; have g := hW.hL.2
  have a : a8 (W (Fin.last m)) (W j) (0, 0) = (W (Fin.last m)).1 * (W j).2 := by
    unfold a8 ai; rw [e]; ring
  rw [a] at f; nlinarith

lemma ae.y_nonneg {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W)
    (j : Fin (m + 1)) : 0 ≤ (W j).2 := by
  by_cases h0 : j.1 = 0
  · rw [show j = 0 from Fin.ext h0, hW.h0]
  · by_cases hm : j.1 = m
    · rw [show j = Fin.last m from Fin.ext hm, hW.hL.1]
    · exact (hW.y_pos (by omega) (by have := j.2; omega)).le

def zd (v : V2) : ℝ := v.1 / (a3 v + v.2)

def ak {m : ℕ} (W : Fin (m + 1) → V2) (j : Fin m) : V2 :=
  ((W j.castSucc).2 - (W j.succ).2, (W j.succ).1 - (W j.castSucc).1)

lemma a4 {v : V2} (h : v.1 ≠ 0 ∨ 0 < v.2) : 0 < a3 v + v.2 := by
  have a : v.1 ^ 2 + v.2 ^ 2 = a3 v ^ 2 := by
    unfold a3; rw [Real.sq_sqrt (by unfold a0; positivity)]; unfold a0; ring
  have c : 0 ≤ a3 v := Real.sqrt_nonneg _
  rcases h with hx | hy
  · have h1 : v.2 ^ 2 < a3 v ^ 2 := by nlinarith [sq_pos_of_ne_zero hx]
    have h2 : |v.2| < a3 v := by nlinarith [abs_nonneg v.2, sq_abs v.2]
    linarith [neg_abs_le v.2]
  · linarith

lemma ck {u : V2} (hu : 0 < a3 u + u.2) :
    let t := zd u
    u.1 = a3 u * (2 * t) / (1 + t ^ 2) ∧ u.2 = a3 u * (1 - t ^ 2) / (1 + t ^ 2) := by
  intro t
  have c : a3 u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
    unfold a3; rw [Real.sq_sqrt (by unfold a0; positivity)]; unfold a0; ring
  have a : 0 < 1 + t ^ 2 := by positivity
  constructor
  · dsimp [t, zd]; field_simp [hu.ne', a.ne']; linear_combination -u.1 * c
  · dsimp [t, zd]; field_simp [hu.ne', a.ne']; linear_combination -(a3 u + u.2) * c

lemma bM {u v : V2} (hu : 0 < a3 u + u.2) (hv : 0 < a3 v + v.2) :
    ai v u = a3 u * a3 v * (2 * (zd v - zd u) * (1 + zd u * zd v)) /
      ((1 + zd u ^ 2) * (1 + zd v ^ 2)) := by
  obtain ⟨g, f⟩ := ck hu
  obtain ⟨e, c⟩ := ck hv
  have a : (0 : ℝ) < 1 + zd u ^ 2 := by positivity
  have d : (0 : ℝ) < 1 + zd v ^ 2 := by positivity
  unfold ai; rw [g, f, e, c]; field_simp [a.ne', d.ne']; ring

lemma am {u : V2} (hu : 0 < a3 u + u.2) : 0 < a3 u := by
  have d : a3 u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
    unfold a3; rw [Real.sq_sqrt (by unfold a0; positivity)]; unfold a0; ring
  have c : 0 ≤ a3 u := Real.sqrt_nonneg _
  by_contra a; push Not at a
  have h0 : a3 u = 0 := le_antisymm a c
  have : u.1 ^ 2 + u.2 ^ 2 = 0 := by nlinarith
  have : u.2 = 0 := by nlinarith
  linarith

lemma bC {u : V2} (hu : 0 < a3 u + u.2) :
    (0 < zd u ↔ 0 < u.1) ∧ (zd u < 0 ↔ u.1 < 0) ∧ (0 ≤ zd u ↔ 0 ≤ u.1) ∧ (zd u ≤ 0 ↔ u.1 ≤ 0) := by
  unfold zd
  refine ⟨div_pos_iff_of_pos_right hu, div_neg_iff.trans ?_, div_nonneg_iff.trans ?_, div_nonpos_iff.trans ?_⟩
  · constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
    · intro h; exact Or.inr ⟨h, hu⟩
  · constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
    · intro h; exact Or.inl ⟨h, hu.le⟩
  · constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
    · intro h; exact Or.inr ⟨h, hu.le⟩

lemma bm {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W) (j : Fin m) :
    0 < a3 (ak W j) + (ak W j).2 := by
  apply a4
  by_cases hx : (ak W j).1 = 0
  · right
    have h : (W j.castSucc).2 = (W j.succ).2 := by unfold ak at hx; dsimp at hx; linarith
    have c : 0 < j.1 := by
      by_contra h0
      have d : j.1 = 0 := by omega
      have f : j.castSucc = 0 := Fin.ext (by simp [d])
      rw [f, hW.h0] at h
      have hm := hW.hm
      have e : j.succ.1 < m := by simp [d]; omega
      linarith [hW.y_pos (j := j.succ) (by simp) e]
    have n := hW.hDet 0 j.castSucc j.succ (show (0 : Fin (m + 1)) < j.castSucc from c) j.castSucc_lt_succ
    rw [hW.h0] at n
    have g : 0 < (W j.castSucc).2 := hW.y_pos c j.2
    have a : a8 (W j.succ) (W j.castSucc) (0, 0) =
        (W j.castSucc).2 * ((W j.succ).1 - (W j.castSucc).1) := by unfold a8 ai; rw [h]; ring
    rw [a] at n; unfold ak; dsimp; nlinarith
  · exact Or.inl hx

lemma ae.y_unimodal {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W)
    (j : Fin (m - 1)) :
    let a : Fin (m + 1) := ⟨j.1, by have := j.2; have := hW.hm; omega⟩
    let b : Fin (m + 1) := ⟨j.1 + 1, by have := j.2; have := hW.hm; omega⟩
    let c : Fin (m + 1) := ⟨j.1 + 2, by have := j.2; have := hW.hm; omega⟩
    ¬ ((W b).2 ≤ (W a).2 ∧ (W b).2 ≤ (W c).2) := by
  intro a b c ⟨h1, h2⟩
  have hm := hW.hm
  have r : 0 < (W b).2 := hW.y_pos (by dsimp [b]; omega) (by dsimp [b]; have := j.2; omega)
  have d : 0 < a8 (W c) (W b) (W a) :=
    hW.hDet a b c (Fin.lt_def.mpr (by dsimp [a, b]; omega)) (Fin.lt_def.mpr (by dsimp [b, c]; omega))
  have e : 0 < a8 (W (Fin.last m)) (W b) (W a) :=
    hW.hDet a b (Fin.last m) (Fin.lt_def.mpr (by dsimp [a, b]; omega))
      (Fin.lt_def.mpr (by dsimp [b]; have := j.2; omega))
  have f : 0 ≤ a8 (W (Fin.last m)) (W c) (W b) := by
    by_cases t : c.1 = m
    · rw [show c = Fin.last m from Fin.ext t]; unfold a8 ai; ring_nf; exact le_rfl
    · exact (hW.hDet b c (Fin.last m) (Fin.lt_def.mpr (by dsimp [b, c]; omega))
        (Fin.lt_def.mpr (by have := c.2; simp; omega))).le
  set L := (W (Fin.last m)).1
  have n : (W (Fin.last m)).2 = 0 := hW.hL.1
  set q := (W a).1 - (W b).1; set h := (W a).2 - (W b).2
  set p := (W c).1 - (W b).1; set g := (W c).2 - (W b).2
  have e1 : a8 (W c) (W b) (W a) = q * g - h * p := by unfold a8 ai; dsimp [q, h, p, g]; ring
  have e2 : a8 (W (Fin.last m)) (W b) (W a) = ((W b).1 - L) * h - (W b).2 * q := by
    unfold a8 ai; rw [n]; dsimp [L, q, h]; ring
  have e3 : a8 (W (Fin.last m)) (W c) (W b) = (W b).2 * p - ((W b).1 - L) * g := by
    unfold a8 ai; rw [n]; dsimp [L, p, g]; ring
  rw [e1] at d; rw [e2] at e; rw [e3] at f
  have u : 0 ≤ h := by dsimp [h]; linarith
  have v : 0 ≤ g := by dsimp [g]; linarith
  nlinarith

lemma aY {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W) :
    StrictMono (fun j : Fin m => zd (ak W j)) := by
  have f : ∀ j : Fin (m - 1),
      zd (ak W ⟨j.1, by have := j.2; have := hW.hm; omega⟩) <
      zd (ak W ⟨j.1 + 1, by have := j.2; have := hW.hm; omega⟩) := by
    intro j
    let c : Fin m := ⟨j.1, by have := j.2; have := hW.hm; omega⟩
    let e : Fin m := ⟨j.1 + 1, by have := j.2; have := hW.hm; omega⟩
    have p := bm hW c; have h := bm hW e
    have g : 0 < ai (ak W e) (ak W c) := by
      have hd := hW.hDet c.castSucc c.succ e.succ c.castSucc_lt_succ
        (Fin.lt_def.mpr (by simp [c, e]))
      have n : e.castSucc = c.succ := Fin.ext (by simp [c, e])
      have z : ai (ak W e) (ak W c) = a8 (W e.succ) (W c.succ) (W c.castSucc) := by
        unfold a8 ak ai; rw [n]; ring
      rw [z]; exact hd
    have v := hW.y_unimodal j
    have r : ¬ (0 ≤ zd (ak W c) ∧ zd (ak W e) ≤ 0) := by
      rintro ⟨h1, h2⟩
      have h1' := (bC p).2.2.1.mp h1
      have h2' := (bC h).2.2.2.mp h2
      unfold ak at h1' h2'; dsimp [c, e] at h1' h2'
      exact v ⟨by linarith, by linarith⟩
    by_cases hs : zd (ak W c) < 0 ∧ 0 ≤ zd (ak W e)
    · linarith
    · have x : 0 ≤ zd (ak W c) * zd (ak W e) := by
        by_cases h1 : zd (ak W c) < 0
        · have h2 : zd (ak W e) < 0 := by
            by_contra q; push Not at q; exact hs ⟨h1, q⟩
          nlinarith
        · push Not at h1
          have h2 : 0 < zd (ak W e) := by
            by_contra u; push Not at u; exact r ⟨h1, u⟩
          nlinarith
      rw [bM p h] at g
      have hc := am p; have y := am h
      have t : 0 < (1 + zd (ak W c) ^ 2) * (1 + zd (ak W e) ^ 2) := by positivity
      have he : 0 < a3 (ak W c) * a3 (ak W e) *
          (2 * (zd (ak W e) - zd (ak W c)) * (1 + zd (ak W c) * zd (ak W e))) := by
        rwa [div_pos_iff_of_pos_right t] at g
      have hg : 0 < a3 (ak W c) * a3 (ak W e) * (1 + zd (ak W c) * zd (ak W e)) := by
        nlinarith [mul_pos hc y]
      nlinarith
  intro a b ha
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt ha
  induction d generalizing a b with
  | zero =>
    have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb]; exact f ⟨a.1, by have := b.2; omega⟩
  | succ d ih =>
    let w : Fin m := ⟨a.1 + 1, by have := b.2; omega⟩
    exact (f ⟨a.1, by have := b.2; omega⟩).trans
      (ih (Fin.lt_def.mpr (by dsimp [w]; omega)) (by dsimp [w]; omega))

def b9 {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) (j : Fin (m + 1)) : Prop :=
  ∀ k : Fin (m + 1), a5 (W k) u ≤ a5 (W j) u

lemma bb {m : ℕ} (W : Fin (m + 1) → V2) (j : Fin m) (u : V2) :
    a5 (W j.succ) u - a5 (W j.castSucc) u = ai u (ak W j) := by
  unfold a5 ai ak; ring

lemma bj {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W)
    {u : V2} (hu : 0 < a3 u + u.2) {j : Fin (m + 1)} (hj : b9 W u j) :
    (∀ h0 : 0 < j.1, zd (ak W ⟨j.1 - 1, by have := j.2; omega⟩) ≤ zd u) ∧
    (∀ hm : j.1 < m, zd u ≤ zd (ak W ⟨j.1, hm⟩)) := by
  have f : ∀ {a b : V2}, 0 < a3 a + a.2 → 0 < a3 b + b.2 →
      (0 ≤ ai b a ↔ 0 ≤ (zd b - zd a) * (1 + zd a * zd b)) := fun {a b} ha hb => by
    rw [bM ha hb]
    have hx := am ha; have hn := am hb
    have r : 0 < (1 + zd a ^ 2) * (1 + zd b ^ 2) := by positivity
    rw [div_nonneg_iff]; constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · nlinarith [mul_pos hx hn]
      · linarith
    · intro h; left; exact ⟨by nlinarith [mul_pos hx hn], r.le⟩
  by_cases hk : j.1 = 0
  · refine ⟨fun h => absurd h (by omega), fun hm => ?_⟩
    have g : j = 0 := Fin.ext hk
    have x := hj (Fin.last m)
    rw [g, hW.h0] at x
    have he : u.1 ≤ 0 := by
      unfold a5 at x; rw [hW.hL.1] at x; nlinarith [hW.hL.2]
    have g2 : zd u ≤ 0 := (bC hu).2.2.2.mpr he
    let j0 : Fin m := ⟨0, by omega⟩
    have ho := bm hW j0
    have gc : zd (ak W j0) < 0 := by
      refine (bC ho).2.1.mpr ?_
      unfold ak; dsimp [j0]
      rw [hW.h0]
      have g4 : 1 < m := by have := hW.hm; omega
      linarith [hW.y_pos (j := ⟨1, by omega⟩) (by simp) g4]
    have e : ai u (ak W j0) ≤ 0 := by
      rw [← bb]; have := hj j0.succ
      have hh : j0.castSucc = j := Fin.ext (by dsimp [j0]; omega)
      rw [hh]; linarith
    have hw : 0 ≤ ai (ak W j0) u := by unfold ai at e ⊢; linarith
    have z := (f hu ho).mp hw
    have hz : 0 < 1 + zd u * zd (ak W j0) := by nlinarith
    have p : (⟨j.1, hm⟩ : Fin m) = j0 := Fin.ext hk
    rw [p]; nlinarith
  · by_cases y : j.1 = m
    · refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
      have g : j = Fin.last m := Fin.ext y
      have w := hj 0
      rw [g, hW.h0] at w
      have he : 0 ≤ u.1 := by
        unfold a5 at w; rw [hW.hL.1] at w; nlinarith [hW.hL.2]
      have g2 : 0 ≤ zd u := (bC hu).2.2.1.mpr he
      let n : Fin m := ⟨m - 1, by have := hW.hm; omega⟩
      have ht := bm hW n
      have gf : 0 < zd (ak W n) := by
        refine (bC ht).1.mpr ?_
        unfold ak
        have hs : n.succ = Fin.last m := Fin.ext (by simp [n]; have := hW.hm; omega)
        rw [hs, hW.hL.1]
        have g9 := hW.y_pos (j := n.castSucc) (by simp [n]; have := hW.hm; omega)
          (by simp [n]; have := hW.hm; omega)
        linarith
      have e : 0 ≤ ai u (ak W n) := by
        rw [← bb]; have := hj n.castSucc
        have hs : n.succ = j := Fin.ext (by simp [n]; have := hW.hm; omega)
        rw [hs]; linarith
      have z := (f ht hu).mp e
      have hz : 0 < 1 + zd (ak W n) * zd u := by nlinarith
      have p : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin m) = n := Fin.ext (by dsimp [n]; omega)
      rw [p]; nlinarith
    · have hk' : 0 < j.1 := by omega
      have y' : j.1 < m := by have := j.2; omega
      let c : Fin m := ⟨j.1 - 1, by omega⟩
      let d : Fin m := ⟨j.1, y'⟩
      have hg := bm hW c; have v := bm hW d
      have gb : zd (ak W c) < zd (ak W d) :=
        aY hW (Fin.lt_def.mpr (by dsimp [c, d]; omega))
      have t : 0 < ai (ak W d) (ak W c) := by
        have hd := hW.hDet c.castSucc c.succ d.succ c.castSucc_lt_succ
          (Fin.lt_def.mpr (by simp only [Fin.val_succ, c, d]; omega))
        have hf : d.castSucc = c.succ := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ, c, d]; omega)
        have g5 : ai (ak W d) (ak W c) = a8 (W d.succ) (W c.succ) (W c.castSucc) := by
          unfold a8 ak ai; rw [hf]; ring
        rw [g5]; exact hd
      have hq : 0 < 1 + zd (ak W c) * zd (ak W d) := by
        rw [bM hg v] at t
        have g6 := am hg; have g3 := am v
        have r : 0 < (1 + zd (ak W c) ^ 2) * (1 + zd (ak W d) ^ 2) := by positivity
        have g8 : 0 < a3 (ak W c) * a3 (ak W d) *
            (2 * (zd (ak W d) - zd (ak W c)) * (1 + zd (ak W c) * zd (ak W d))) := by
          rwa [div_pos_iff_of_pos_right r] at t
        have hy : 0 < a3 (ak W c) * a3 (ak W d) * (2 * (zd (ak W d) - zd (ak W c))) :=
          mul_pos (mul_pos g6 g3) (by linarith)
        nlinarith
      have g0 : 0 ≤ ai u (ak W c) := by
        rw [← bb]; have := hj c.castSucc
        have hs : c.succ = j := Fin.ext (by simp only [Fin.val_succ, c]; omega)
        rw [hs]; linarith
      have g1 : 0 ≤ ai (ak W d) u := by
        have e : ai u (ak W d) ≤ 0 := by
          rw [← bb]; have := hj d.succ
          have hc : d.castSucc = j := Fin.ext (by simp only [Fin.val_castSucc, d])
          rw [hc]; linarith
        unfold ai at e ⊢; linarith
      have gh := (f hg hu).mp g0
      have gd := (f hu v).mp g1
      set t1 := zd (ak W c); set t2 := zd (ak W d); set tu := zd u
      constructor
      · intro _; by_contra q; push Not at q
        have h1 : 1 + t1 * tu ≤ 0 := by nlinarith
        have h2 : 0 ≤ 1 + tu * t2 := by nlinarith
        have hp : tu < 0 := by nlinarith
        nlinarith
      · intro _; by_contra q; push Not at q
        have h2 : 1 + tu * t2 ≤ 0 := by nlinarith
        have h1 : 0 ≤ 1 + t1 * tu := by nlinarith
        have hr : 0 < tu := by nlinarith
        nlinarith

lemma bq {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W)
    {u₁ u₂ : V2} (hu₁ : 0 < a3 u₁ + u₁.2) (hu₂ : 0 < a3 u₂ + u₂.2)
    (d : zd u₁ < zd u₂) {j₁ j₂ : Fin (m + 1)} (h₁ : b9 W u₁ j₁) (h₂ : b9 W u₂ j₂) :
    j₁ ≤ j₂ := by
  by_contra c; push Not at c
  have h1 := (bj hW hu₁ h₁).1 (by omega : 0 < j₁.1)
  have h2 := (bj hW hu₂ h₂).2 (by have := j₁.2; omega : j₂.1 < m)
  have a : zd (ak W ⟨j₂.1, by have := j₁.2; omega⟩) ≤
      zd (ak W ⟨j₁.1 - 1, by have := j₁.2; omega⟩) :=
    aY hW |>.monotone (show j₂.1 ≤ j₁.1 - 1 by omega)
  linarith

lemma ec {n : ℕ} (a : Fin (n + 1)) (d : ℕ) (hd : d < n + 1) : bB (av a d) d = a := by
  have h := aK a d hd
  conv_lhs => arg 2; rw [← h]
  exact du (av a d) a

lemma cB {n : ℕ} (F : Fin (n + 1)) {a b : Fin (n + 1)} (f : a ≤ b) :
    zc (bB F b.1) (bB F a.1) = b.1 - a.1 := by
  have e := b.2
  have c : av (bB F b.1) (b.1 - a.1) = bB F a.1 := by
    have h1 : av (av (bB F b.1) (b.1 - a.1)) a.1 = F := by
      rw [bd, show b.1 - a.1 + a.1 = b.1 by omega]
      have d := dt F b.1 e
      conv_lhs => arg 2; rw [← d]
      exact bF (bB F b.1) F
    have h2 : zc (av (bB F b.1) (b.1 - a.1)) F = a.1 := by
      conv_lhs => arg 2; rw [← h1]
      exact aK _ _ a.2
    rw [← du F (av (bB F b.1) (b.1 - a.1)), h2]
  conv_lhs => arg 2; rw [← c]
  exact aK _ _ (by omega)

lemma cD {m : ℕ} {P : Fin (m + 1) → V2} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (hm : 2 ≤ m)
    (hDet : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (P (e a)) (P (e b)) (P (e c)))
    (g6 : cf P) (hb : af P)
    (F : Fin (m + 1)) (vM : Fin (m + 1))
    (g2 : ∀ x, a8 (P (e F)) (P (e (av F 1))) (P (e x)) ≤
      a8 (P (e F)) (P (e (av F 1))) (P (e vM)))
    (p : e F < e vM ∧ e vM < e (av F 1)) :
    ∃ (P' : Fin (m + 1) → V2) (W : Fin (m + 1) → V2) (ι : Fin (m + 1) ≃ Fin (m + 1)),
      a6 P' = a6 P ∧ af P' ∧ ae W ∧
      (∀ j, W j = P' (ι j)) ∧ be (fun j => ι j) ∧
      ∃ jM : Fin (m + 1), (∀ j, (W j).2 ≤ (W jM).2) ∧ ι 0 < ι jM ∧ ι jM < ι (Fin.last m) := by
  let T := av F 1
  let d := au (P (e T)) (P (e F))
  have g : 0 < a3 d := by
    unfold a3
    apply Real.sqrt_pos.mpr
    by_contra v; push Not at v
    have g5 : d.1 = 0 ∧ d.2 = 0 := by unfold a0 at v; constructor <;> nlinarith
    have g3 : P (e T) = P (e F) := by
      apply Prod.ext <;> (dsimp [d, au] at g5; linarith)
    let x := av F 2
    have gb : 0 < zc F T := by dsimp [T]; rw [aK F 1 (by omega)]; omega
    have g8 : zc F T < zc F x := by dsimp [T, x]; rw [aK F 1 (by omega), aK F 2 (by omega)]; omega
    have hj := aF hDet gb g8
    rw [g3] at hj; unfold a8 ai at hj; linarith
  let c := d.1 / a3 d; let s := -d.2 / a3 d
  have ho : c ^ 2 + s ^ 2 = 1 := by
    have g9 : a3 d ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by
      unfold a3; rw [Real.sq_sqrt (by unfold a0; positivity)]; unfold a0; ring
    dsimp [c, s]; field_simp [g.ne']; linarith
  let P' : Fin (m + 1) → V2 := fun k => ba c s (au (P k) (P (e F)))
  have t : (fun k => au (P k) (P (e F))) = (fun k => aQ (P k) (-(P (e F)).1, -(P (e F)).2)) := by
    funext k; unfold au aQ; apply Prod.ext <;> ring
  have hv : a6 P' = a6 P := by
    dsimp [P']; rw [dQ _ ho, t, bU]
  have hb' : af P' := by
    dsimp [P']; exact dP ho (by rw [t]; exact bS _ hb)
  have r : ∀ x y z : V2, a8 (ba c s (au x (P (e F)))) (ba c s (au y (P (e F))))
      (ba c s (au z (P (e F)))) = a8 x y z := fun x y z => by
    have ht : a8 (ba c s (au x (P (e F)))) (ba c s (au y (P (e F))))
        (ba c s (au z (P (e F)))) = (c ^ 2 + s ^ 2) * a8 x y z := by
      unfold a8 ai ba au; dsimp; ring
    rw [ht, ho, one_mul]
  let σ : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun j => bB F j.1
      invFun := fun x => ⟨zc x F, bI x F⟩
      left_inv := fun j => Fin.ext (dt F j.1 j.2)
      right_inv := fun x => du F x }
  let ι : Fin (m + 1) ≃ Fin (m + 1) := σ.trans e
  let W : Fin (m + 1) → V2 := fun j => P' (ι j)
  have hσ0 : σ 0 = F := by
    ext; change (F.1 + (m + 1) - 0 % (m + 1)) % (m + 1) = F.1
    simp [Nat.mod_eq_of_lt F.2]
  have g1 : W 0 = (0, 0) := by
    dsimp [W, ι, P']; rw [hσ0]; unfold ba au; apply Prod.ext <;> ring
  have hσL : σ (Fin.last m) = T := by
    apply bK (a := F)
    have h1 : zc (σ (Fin.last m)) F = m := dt F m (by omega)
    have g4 : σ (Fin.last m) ≠ F := fun h => by rw [h, aX] at h1; omega
    have h2 := bV g4
    dsimp [T]; rw [aK F 1 (by omega)]; omega
  have hl : (W (Fin.last m)).2 = 0 ∧ 0 < (W (Fin.last m)).1 := by
    dsimp [W, ι, P']; rw [hσL]; unfold ba; dsimp [c, s, d]
    have g9 : a3 d ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by
      unfold a3; rw [Real.sq_sqrt (by unfold a0; positivity)]; unfold a0; ring
    constructor
    · field_simp [g.ne']; ring
    · have : d.1 / a3 d * d.1 - -d.2 / a3 d * d.2 = a3 d := by
        field_simp [g.ne']; linarith
      rw [this]; exact g
  have hn : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (W c) (W b) (W a) := by
    intro a b c hf hs
    dsimp [W, ι, P']; rw [r]
    have h1 : zc (σ c) (σ b) = c.1 - b.1 := cB F hs.le
    have h2 : zc (σ c) (σ a) = c.1 - a.1 := cB F (hf.trans hs).le
    exact aF hDet (by omega) (by omega)
  have hh : be (fun j => ι j) := by
    obtain ⟨hd, ha⟩ := dL hDet g6
    let u := e.symm 0; let vm := e.symm (Fin.last m)
    let j0 := σ.symm u; let jm := σ.symm vm
    have n : σ j0 = u := σ.apply_symm_apply u
    have w : σ jm = vm := σ.apply_symm_apply vm
    have hc : zc u F = j0.1 := rfl
    have f : ∀ j : Fin (m + 1), zc u (σ j) = if j.1 ≤ j0.1 then j0.1 - j.1 else m + 1 + j0.1 - j.1 := by
      intro j
      by_cases v : j.1 ≤ j0.1
      · rw [if_pos v, ← n]
        exact cB F (show j ≤ j0 from v)
      · rw [if_neg v]
        have hz : av u (m + 1 + j0.1 - j.1) = σ j := by
          have h3 : av (av u (m + 1 + j0.1 - j.1)) j.1 = F := by
            rw [bd, show m + 1 + j0.1 - j.1 + j.1 = j0.1 + (m + 1) by have := j.2; omega]
            ext; unfold av; dsimp; rw [← Nat.add_assoc, Nat.add_mod_right]
            have := congrArg Fin.val (bF u F); unfold av at this; dsimp at this; rw [hc] at this; exact this
          have h4 : zc (av u (m + 1 + j0.1 - j.1)) F = j.1 := by
            conv_lhs => arg 2; rw [← h3]
            exact aK _ _ j.2
          rw [← du F (av u (m + 1 + j0.1 - j.1)), h4]; rfl
        conv_lhs => arg 2; rw [← hz]
        exact aK u _ (by have := j.2; omega)
    have hk : j0 < jm := by
      by_contra v; push Not at v
      by_cases hy : j0.1 = m
      · have hr : u = T := by rw [← n, show j0 = Fin.last m from Fin.ext hy, hσL]
        have ga : e T = 0 := by rw [← hr]; exact e.apply_symm_apply 0
        have hq : e F < e T := p.1.trans p.2
        rw [ga] at hq; exact Nat.not_lt_zero _ hq
      · have g0 : zc u vm = j0.1 - jm.1 := by rw [← w, f]; split_ifs <;> omega
        have hT : zc u T = j0.1 + 1 := by
          rw [← hσL, f]; split_ifs <;> (simp at *; omega)
        have hg := ha F T (by rw [hc, g0]; omega) (by rw [hc, hT]; omega)
        exact not_lt_of_gt hg (p.1.trans p.2)
    have q : zc u vm = m + 1 + j0.1 - jm.1 := by
      rw [← w, f]; split_ifs <;> omega
    apply dT (j0 := j0) (jm := jm)
    · intro a b hf gd
      dsimp [ι]; apply hd (σ b) (σ a)
      · rw [f, f]; split_ifs <;> omega
      · rw [f, q]; split_ifs <;> (have := jm.2; omega)
    · intro a b hp hf gc
      dsimp [ι]
      by_cases hw : a = j0
      · subst hw; rw [n]; dsimp [u]; rw [e.apply_symm_apply]
        exact lt_of_le_of_ne (Fin.zero_le _) fun h0 => by
          have : σ b = u := e.injective (h0.symm.trans (e.apply_symm_apply 0).symm)
          have := σ.injective (this.trans n.symm); exact hf.ne' this
      · have g7 : j0 < a := lt_of_le_of_ne hp (Ne.symm hw)
        apply ha (σ b) (σ a)
        · rw [f, q]; split_ifs <;> (have := b.2; omega)
        · rw [f, f]; split_ifs <;> (have := b.2; omega)
    · intro a b gf hf
      dsimp [ι]; apply hd (σ b) (σ a)
      · rw [f, f]; split_ifs <;> (have := b.2; omega)
      · rw [f, q]; split_ifs <;> (have := a.2; omega)
  refine ⟨P', W, ι, hv, hb', ⟨hm, g1, hl, hn⟩, fun _ => rfl, hh, σ.symm vM, ?_, ?_, ?_⟩
  · intro j
    have hx := g2 (σ j)
    have he : ∀ x : Fin (m + 1), a8 (P (e F)) (P (e T)) (P (e x)) = (W (Fin.last m)).1 * (W (σ.symm x)).2 := by
      intro x
      have h1 := r (P (e F)) (P (e T)) (P (e x))
      rw [← h1]
      have hA : ba c s (au (P (e F)) (P (e F))) = (0, 0) := by unfold ba au; apply Prod.ext <;> ring
      have hB : ba c s (au (P (e T)) (P (e F))) = W (Fin.last m) := by dsimp [W, ι, P']; rw [hσL]
      have hC : ba c s (au (P (e x)) (P (e F))) = W (σ.symm x) := by dsimp [W, ι, P']; rw [σ.apply_symm_apply]
      rw [hA, hB, hC]; unfold a8 ai; rw [hl.1]; ring
    have h1 := he (σ j); have h2 := he vM
    rw [σ.symm_apply_apply] at h1
    rw [h1, h2] at hx; nlinarith [hl.2]
  · dsimp [ι]; rw [σ.apply_symm_apply, hσ0]; exact p.1
  · dsimp [ι]; rw [σ.apply_symm_apply, hσL]; exact p.2

/- Section 5C: Discrete-IVT antipodal chord (`cH` & `d6`) -/

lemma cg (u v w a : V2) :
    ai u v * ai a w = ai w v * ai a u + ai u w * ai a v := by
  unfold ai; ring

lemma aJ (A B P Q : V2) :
    a8 A B Q - a8 A B P = ai (au B A) (au Q P) := by
  unfold a8 ai au; ring

lemma br {d : ℕ} (P : ℕ → Prop) (h0 : P 0) (hd : ¬ P d) :
    ∃ i < d, P i ∧ ¬ P (i + 1) := by
  induction d with
  | zero => exact absurd h0 hd
  | succ k ih =>
    by_cases hk : P k
    · exact ⟨k, Nat.lt_succ_self k, hk, hd⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih hk
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩

lemma cH {m : ℕ} {P : Fin (m + 1) → V2} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (hm : 2 ≤ m)
    (hDet : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (P (e a)) (P (e b)) (P (e c))) :
    (∃ F vM : Fin (m + 1),
      (∀ x, a8 (P (e F)) (P (e (av F 1))) (P (e x)) ≤ a8 (P (e F)) (P (e (av F 1))) (P (e vM))) ∧
      e F < e vM ∧ e vM < e (av F 1)) ∨
    (∃ F vM : Fin (m + 1),
      (∀ x, a8 (P (e (bB F 1))) (P (e F)) (P (e x)) ≤ a8 (P (e (bB F 1))) (P (e F)) (P (e vM))) ∧
      e F < e vM ∧ e vM < e (bB F 1)) := by
  let V : Fin (m + 1) → V2 := fun a => P (e a)
  let j := e.symm 0; let vm := e.symm (Fin.last m)
  have f5 : j ≠ vm := fun h => by
    have := congrArg Fin.val (e.symm.injective h); simp at this; omega
  let dM := zc j vm
  have he : 0 < dM := cA f5
  have fc : dM < m + 1 := bI j vm
  have ht : ∀ i : ℕ, ∃ v : Fin (m + 1), ∀ x : Fin (m + 1),
      a8 (V (av j i)) (V (av j (i + 1))) (V x) ≤ a8 (V (av j i)) (V (av j (i + 1))) (V v) :=
    fun i => by
      obtain ⟨v, _, hv⟩ := exists_max_image Finset.univ
        (fun x => a8 (V (av j i)) (V (av j (i + 1))) (V x)) univ_nonempty
      exact ⟨v, fun x => hv x (Finset.mem_univ x)⟩
  choose vM hvM using ht
  by_cases hl : ∃ i < dM, e (av j i) < e (vM i) ∧ e (vM i) < e (av j (i + 1))
  · left; obtain ⟨i, _, h1, h2⟩ := hl
    refine ⟨av j i, vM i, ?_, ?_, ?_⟩
    · rw [bd]; exact hvM i
    · exact h1
    · rw [bd]; exact h2
  · right
    push Not at hl
    have hr : ∀ i < dM, 0 < a8 (V (av j i)) (V (av j (i + 1))) (V (vM i)) := by
      intro i _
      let w := av (av j i) 2
      have h1 : 0 < zc (av j i) (av j (i + 1)) := by
        rw [← bd, aK _ 1 (by omega)]; omega
      have h2 : zc (av j i) (av j (i + 1)) < zc (av j i) w := by
        dsimp [w]; rw [← bd, aK _ 1 (by omega), aK _ 2 (by omega)]; omega
      exact lt_of_lt_of_le (aF hDet h1 h2) (hvM i w)
    have n : ∀ i < dM, vM i ≠ av j i ∧ vM i ≠ av j (i + 1) := by
      intro i hi; have hp := hr i hi; constructor <;> intro h
      · rw [h] at hp; unfold a8 ai at hp; linarith
      · rw [h] at hp; unfold a8 ai at hp; linarith
    let hg (i : ℕ) : Prop := e (av j (i + 1)) < e (vM i)
    have g9 : hg 0 := by
      dsimp [hg]
      have h0 : av j 0 = j := by ext; unfold av; dsimp; simp [Nat.mod_eq_of_lt j.2]
      have gx : e (av j 0) = 0 := by rw [h0]; exact e.apply_symm_apply 0
      have hj := n 0 he
      have gu : e (av j 0) < e (vM 0) := by
        rw [gx]; exact lt_of_le_of_ne (Fin.zero_le _) fun h => hj.1 (e.injective (h.symm.trans gx.symm))
      have g8 := hl 0 he gu
      exact lt_of_le_of_ne g8 fun h => hj.2 (e.injective h.symm)
    have hq : ¬ hg (dM - 1) := by
      dsimp [hg]
      have gg : av j (dM - 1 + 1) = vm := by
        rw [show dM - 1 + 1 = dM by omega]; exact bF j vm
      rw [gg]; dsimp [vm]; rw [e.apply_symm_apply]; exact not_lt_of_ge (Fin.le_last _)
    obtain ⟨i, fq, fl, fj⟩ := br hg g9 hq
    have r : i + 1 < dM := by omega
    let p := av j i; let f := av j (i + 1); let q := av j (i + 2)
    let a := vM i; let b := vM (i + 1)
    have gh : av p 1 = f := bd j i 1
    have gk : av f 1 = q := bd j (i + 1) 1
    have hc : zc p f = 1 := by rw [← gh, aK p 1 (by omega)]
    have hf : zc f q = 1 := by rw [← gk, aK f 1 (by omega)]
    have hk : e f < e a := fl
    have hz : e b < e f := by
      by_contra g8; push Not at g8
      have hj := n (i + 1) r
      have fh : e f < e b := lt_of_le_of_ne g8 fun h => hj.1 (e.injective h.symm)
      have go := hl (i + 1) r fh
      exact fj (lt_of_le_of_ne go fun h => hj.2 (e.injective h.symm))
    have g2 : a ≠ b := fun h => by rw [h] at hk; exact lt_asymm hk hz
    have t : a ≠ f := (n i (by omega)).2
    have hn : b ≠ f := (n (i + 1) r).1
    have hx : b ≠ q := (n (i + 1) r).2
    have hb : zc f a < zc f b := by
      by_contra f0; push Not at f0
      have gr : zc f b < zc f a := lt_of_le_of_ne f0 fun h => g2 (bK h.symm)
      have g3 : 0 < zc f b := cA hn.symm
      let u := au (V f) (V p); let u2 := au (V q) (V f)
      let d := au (V a) (V b); let w := au (V b) (V f)
      have fs : 0 < ai u u2 := by
        have h2 : zc p f < zc p q := by
          have : av p 2 = q := bd j i 2
          rw [hc, ← this, aK p 2 (by omega)]; omega
        have hd := aF hDet (by omega) h2
        have : ai u u2 = a8 (V p) (V f) (V q) := by dsimp [u, u2]; unfold a8 ai au; ring
        rw [this]; exact hd
      have h1 : 0 ≤ ai u d := by
        have := hvM i b; dsimp [V, p, f, a, u, d] at this ⊢
        rw [← aJ]; linarith
      have h2 : 0 ≤ ai d u2 := by
        have := hvM (i + 1) a; dsimp [V, f, q, b, d, u2] at this ⊢
        have g : ai (au (P (e (vM i))) (P (e (vM (i + 1)))))
            (au (P (e (av j (i + 2)))) (P (e (av j (i + 1))))) =
            a8 (P (e (av j (i + 1)))) (P (e (av j (i + 2)))) (P (e (vM (i + 1)))) -
            a8 (P (e (av j (i + 1)))) (P (e (av j (i + 2)))) (P (e (vM i))) := by
          unfold a8 ai au; ring
        rw [g]; linarith
      have q3 : 0 < ai w d := by
        have hd := aF hDet g3 gr
        have : ai w d = a8 (V f) (V b) (V a) := by dsimp [w, d]; unfold a8 ai au; ring
        rw [this]; exact hd
      have fw : ai w u < 0 := by
        have hw : zc f b < m := by have := bI f a; omega
        have h2' : zc p f < zc p b := by
          have fx := bo (a := p) (b := f) (c := b) (by omega)
          omega
        have hd := aF hDet (by omega) h2'
        have : ai w u = -a8 (V p) (V f) (V b) := by dsimp [w, u]; unfold a8 ai au; ring
        rw [this]; linarith
      have fu : ai w u2 < 0 := by
        have h2' : zc f q < zc f b := by
          have : zc f b ≠ 1 := fun h => hx (bK (a := f) (h.trans hf.symm))
          omega
        have hd := aF hDet (by omega) h2'
        have : ai w u2 = -a8 (V f) (V q) (V b) := by dsimp [w, u2]; unfold a8 ai au; ring
        rw [this]; linarith
      have gd := cg u u2 d w
      nlinarith
    have fa : 0 < zc f a := cA t.symm
    have fy : zc a b = zc f b - zc f a := aI hb.le
    let Q (k : ℕ) : Prop := e f < e (av a k)
    have fo : Q 0 := by
      dsimp [Q]; rw [show av a 0 = a by ext; unfold av; dsimp; simp [Nat.mod_eq_of_lt a.2]]; exact hk
    have gf : ¬ Q (zc a b) := by
      dsimp [Q]; rw [bF]; exact not_lt_of_gt hz
    obtain ⟨k, fi, fm, g0⟩ := br Q fo gf
    let x := av a k; let y := av a (k + 1)
    have gn : av x 1 = y := bd a k 1
    have gs : bB y 1 = x := by rw [← gn]; exact ec x 1 (by omega)
    have f9 : zc x y = 1 := by rw [← gn, aK x 1 (by omega)]
    have fb : zc a x = k := aK a k (by have := bI f b; omega)
    have fd : zc a y = k + 1 := aK a (k + 1) (by have := bI f b; omega)
    have gz : zc f x = zc f a + k := by
      have hw := bI f b
      have := bo (a := f) (b := a) (c := x) (by omega)
      omega
    have hu : zc f y = zc f a + k + 1 := by
      have hw := bI f b
      have := bo (a := f) (b := a) (c := y) (by omega)
      omega
    have ho : y ≠ f := fun h => by rw [h, aX] at hu; omega
    have g4 : e y < e f := by
      dsimp [Q] at g0; push Not at g0
      exact lt_of_le_of_ne g0 fun h => ho (e.injective h)
    have g5 : e f < e x := fm
    refine ⟨y, f, ?_, ?_, ?_⟩
    · rw [gs]
      have ga : a8 (V x) (V y) (V p) ≤ a8 (V x) (V y) (V f) := by
        have q1 : a8 (V p) (V f) (V y) ≤ a8 (V p) (V f) (V x) := by
          by_cases f6 : a = x
          · rw [← f6]; exact hvM i y
          · have fe : 0 < k := by
              by_contra q4; apply f6; dsimp [x]; rw [show k = 0 by omega]
              ext; unfold av; dsimp; simp [Nat.mod_eq_of_lt a.2]
            have h1 : 0 < zc a x := by omega
            have h2 : zc a x < zc a y := by omega
            have h3 : zc a y < zc a f := by
              have := bV t.symm; have := bI f b; omega
            let e1 := au (V x) (V a); let e2 := au (V y) (V x); let e3 := au (V f) (V x)
            let u := au (V f) (V p)
            have gc : 0 < ai e1 e2 := by
              have := aF hDet h1 h2
              have g : ai e1 e2 = a8 (V a) (V x) (V y) := by dsimp [e1, e2]; unfold a8 ai au; ring
              rw [g]; exact this
            have fv : 0 < ai e2 e3 := by
              have gw : zc x y < zc x f := by
                have q2 : zc x f = zc a f - zc a x := aI (by omega)
                omega
              have := aF hDet (by omega) gw
              have g : ai e2 e3 = a8 (V x) (V y) (V f) := by dsimp [e2, e3]; unfold a8 ai au; ring
              rw [g]; exact this
            have gp : 0 < ai e1 e3 := by
              have := aF hDet h1 (h2.trans h3)
              have g : ai e1 e3 = a8 (V a) (V x) (V f) := by dsimp [e1, e3]; unfold a8 ai au; ring
              rw [g]; exact this
            have fr : ai u e1 ≤ 0 := by
              dsimp [u, e1]; rw [← aJ]; linarith [hvM i x]
            have fg : ai u e3 < 0 := by
              have ff : zc f x < m := by have := bI f b; omega
              have gv : zc p f < zc p x := by
                have := bo (a := p) (b := f) (c := x) (by omega)
                omega
              have := aF hDet (by omega) gv
              have g : ai u e3 = -a8 (V p) (V f) (V x) := by dsimp [u, e3]; unfold a8 ai au; ring
              rw [g]; linarith
            have gd := cg e1 e3 e2 u
            have hy : ai u e2 ≤ 0 := by nlinarith
            dsimp [u, e2] at hy; rw [← aJ] at hy; linarith
        have g : a8 (V x) (V y) (V f) - a8 (V x) (V y) (V p) =
            a8 (V p) (V f) (V x) - a8 (V p) (V f) (V y) := by unfold a8 ai; ring
        linarith
      have g6 : a8 (V x) (V y) (V q) ≤ a8 (V x) (V y) (V f) := by
        have q5 : a8 (V f) (V q) (V x) ≤ a8 (V f) (V q) (V y) := by
          by_cases f1 : y = b
          · rw [f1]; exact hvM (i + 1) x
          · have g7 : zc f y < zc f b := lt_of_le_of_ne (by omega) fun h => f1 (bK h)
            let e1 := au (V y) (V x); let e2 := au (V b) (V y); let e3 := au (V y) (V f)
            let u2 := au (V q) (V f)
            have ft : 0 < ai e3 e1 := by
              have := aF hDet (by omega : 0 < zc f x) (by omega : zc f x < zc f y)
              have g : ai e3 e1 = a8 (V f) (V x) (V y) := by dsimp [e3, e1]; unfold a8 ai au; ring
              rw [g]; exact this
            have f7 : 0 < ai e3 e2 := by
              have := aF hDet (by omega : 0 < zc f y) g7
              have g : ai e3 e2 = a8 (V f) (V y) (V b) := by dsimp [e3, e2]; unfold a8 ai au; ring
              rw [g]; exact this
            have gc : 0 < ai e1 e2 := by
              have gq : zc x y < zc x b := by
                have := aI (a := f) (b := x) (c := b) (by omega)
                omega
              have := aF hDet (by omega) gq
              have g : ai e1 e2 = a8 (V x) (V y) (V b) := by dsimp [e1, e2]; unfold a8 ai au; ring
              rw [g]; exact this
            have fp : 0 < ai u2 e3 := by
              have := aF hDet (by omega : 0 < zc f q) (by omega : zc f q < zc f y)
              have g : ai u2 e3 = a8 (V f) (V q) (V y) := by dsimp [u2, e3]; unfold a8 ai au; ring
              rw [g]; exact this
            have fk : 0 ≤ ai u2 e2 := by
              dsimp [u2, e2]; rw [← aJ]; linarith [hvM (i + 1) y]
            have gd := cg e3 e2 e1 u2
            have hs : 0 ≤ ai u2 e1 := by nlinarith
            dsimp [u2, e1] at hs; rw [← aJ] at hs; linarith
        have g : a8 (V x) (V y) (V f) - a8 (V x) (V y) (V q) =
            a8 (V f) (V q) (V y) - a8 (V f) (V q) (V x) := by unfold a8 ai; ring
        linarith
      intro z
      by_cases gy : z = f
      · rw [gy]
      · by_cases f2 : z = p
        · rw [f2]; exact ga
        · by_cases f3 : z = q
          · rw [f3]; exact g6
          · have gl : zc f p = m := by
              have hj : p ≠ f := fun h => by rw [h, aX] at hc; omega
              have := bV hj; omega
            have hh : 0 < zc f z := cA (Ne.symm gy)
            have gj : 1 < zc f z := by
              have : zc f z ≠ 1 := fun h => f3 (bK (a := f) (h.trans hf.symm))
              omega
            have gi : zc f z < m := by
              have gr := bI f z
              have : zc f z ≠ m := fun h => f2 (bK (a := f) (h.trans gl.symm))
              omega
            let e1 := au (V q) (V f); let e2 := au (V p) (V f); let e3 := au (V z) (V f)
            let w := au (V y) (V x)
            have gc : 0 < ai e1 e2 := by
              have := aF hDet (by omega : 0 < zc f q) (by omega : zc f q < zc f p)
              have g : ai e1 e2 = a8 (V f) (V q) (V p) := by dsimp [e1, e2]; unfold a8 ai au; ring
              rw [g]; exact this
            have gp : 0 < ai e1 e3 := by
              have := aF hDet (by omega : 0 < zc f q) (by omega : zc f q < zc f z)
              have g : ai e1 e3 = a8 (V f) (V q) (V z) := by dsimp [e1, e3]; unfold a8 ai au; ring
              rw [g]; exact this
            have f7 : 0 < ai e3 e2 := by
              have := aF hDet hh (by omega : zc f z < zc f p)
              have g : ai e3 e2 = a8 (V f) (V z) (V p) := by dsimp [e3, e2]; unfold a8 ai au; ring
              rw [g]; exact this
            have fz : ai w e1 ≤ 0 := by dsimp [w, e1]; rw [← aJ]; linarith
            have q0 : ai w e2 ≤ 0 := by dsimp [w, e2]; rw [← aJ]; linarith
            have gd := cg e1 e2 e3 w
            have gb : ai w e3 ≤ 0 := by nlinarith
            dsimp [w, e3] at gb; rw [← aJ] at gb; linarith
    · exact g4
    · rw [gs]; exact g5

lemma d6 {m : ℕ} {P : Fin (m + 1) → V2} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (hm : 2 ≤ m)
    (hDet : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (P (e a)) (P (e b)) (P (e c)))
    (z : cf P) (f : af P) :
    ∃ (P' : Fin (m + 1) → V2) (W : Fin (m + 1) → V2) (ι : Fin (m + 1) ≃ Fin (m + 1)),
      a6 P' = a6 P ∧ af P' ∧ ae W ∧
      (∀ j, W j = P' (ι j)) ∧ be (fun j => ι j) ∧
      ∃ jM : Fin (m + 1), (∀ j, (W j).2 ≤ (W jM).2) ∧ ι 0 < ι jM ∧ ι jM < ι (Fin.last m) := by
  rcases cH hm hDet with ⟨F, vM, r, h1, h2⟩ | ⟨F, vM, r, h1, h2⟩
  · exact cD hm hDet z f F vM r ⟨h1, h2⟩
  · let g : Fin (m + 1) → V2 := fun k => b6 (P k)
    let hc : Fin (m + 1) ≃ Fin (m + 1) :=
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
    let p : Fin (m + 1) ≃ Fin (m + 1) := hc.trans e
    have q : ∀ a b c : Fin (m + 1), a < b → b < c → 0 < a8 (g (p a)) (g (p b)) (g (p c)) := by
      intro a b c ho hj
      have h1' : c.rev < b.rev := Fin.rev_lt_rev.mpr hj
      have h2' : b.rev < a.rev := Fin.rev_lt_rev.mpr ho
      have hd := hDet c.rev b.rev a.rev h1' h2'
      have n : a8 (g (p a)) (g (p b)) (g (p c)) = a8 (P (e c.rev)) (P (e b.rev)) (P (e a.rev)) := by
        change a8 (b6 (P (e a.rev))) (b6 (P (e b.rev))) (b6 (P (e c.rev))) = _
        unfold b6 a8 ai; ring
      rw [n]; exact hd
    have hb : cf g := by
      intro i j hk ⟨s, t, hn, hf, hg, hh, hX⟩
      refine z i j hk ⟨s, t, hn, hf, hg, hh, ?_⟩
      have h1 := congrArg Prod.fst hX; have h2 := congrArg Prod.snd hX
      dsimp [g, b6, aQ, an] at h1 h2
      apply Prod.ext <;> dsimp [aQ, an] <;> linarith
    have v : af g := dH f
    have d : av F.rev 1 = (bB F 1).rev := by
      ext; unfold av bB; dsimp [Fin.rev]; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
      have hF := F.2
      by_cases h0 : F.1 = 0
      · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : m < m + 1)]
      · have h1' : (m + 1 - (F.1 + 1) + 1) % (m + 1) = m + 1 - (F.1 + 1) + 1 := Nat.mod_eq_of_lt (by omega)
        have h2' : (F.1 + (m + 1) - 1) % (m + 1) = F.1 - 1 := by
          conv_lhs => rw [show F.1 + (m + 1) - 1 = (F.1 - 1) + (m + 1) by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2']; omega
    obtain ⟨P', W, ι, ha, f', hW, he, hU, jM, hl, u, w⟩ :=
      cD hm q hb v F.rev vM.rev (fun x => by
        have h := r x.rev
        have n : ∀ y : Fin (m + 1), a8 (g (p F.rev)) (g (p (av F.rev 1))) (g (p y)) =
            a8 (P (e (bB F 1))) (P (e F)) (P (e y.rev)) := fun y => by
          rw [d]
          change a8 (b6 (P (e F.rev.rev))) (b6 (P (e (bB F 1).rev.rev))) (b6 (P (e y.rev))) = _
          rw [Fin.rev_rev, Fin.rev_rev]; unfold b6 a8 ai; ring
        rw [n x, n vM.rev, Fin.rev_rev]; exact h)
        ⟨by change e F.rev.rev < e vM.rev.rev; rw [Fin.rev_rev, Fin.rev_rev]; exact h1,
         by rw [d]; change e vM.rev.rev < e (bB F 1).rev.rev; rw [Fin.rev_rev, Fin.rev_rev]; exact h2⟩
    exact ⟨P', W, ι, ha.trans (dJ P), f', hW, he, hU, jM, hl, u, w⟩

/- Section 6: Abel summation, ev, ew (iB < iT), and Case 0 (12-dir) -/

lemma d7 (u v : V2) : a5 u v ≤ a3 u * a3 v := by
  have h1 : a5 u v ^ 2 ≤ a0 u * a0 v := by
    unfold a5 a0; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  have c : 0 ≤ a3 u * a3 v := mul_nonneg (bR u) (bR v)
  have a : (a3 u * a3 v) ^ 2 = a0 u * a0 v := by
    rw [mul_pow]; unfold a3
    rw [Real.sq_sqrt (by unfold a0; positivity), Real.sq_sqrt (by unfold a0; positivity)]
  nlinarith

lemma dA {n : ℕ} (P : Fin (n + 1) → V2) (i : Fin (n + 1)) :
    (P i).1 - (P 0).1 = ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 + 1 ≤ i.1),
      ((P t.succ).1 - (P t.castSucc).1) ∧
    (P i).2 - (P 0).2 = ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 + 1 ≤ i.1),
      ((P t.succ).2 - (P t.castSucc).2) := by
  obtain ⟨iv, e⟩ := i
  induction iv with
  | zero =>
    have h0 : (⟨0, e⟩ : Fin (n + 1)) = 0 := rfl
    simp [h0]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    let c : Fin n := ⟨k, by omega⟩
    have a : Finset.univ.filter (fun t : Fin n => t.1 + 1 ≤ k + 1) =
        insert c (Finset.univ.filter (fun t : Fin n => t.1 + 1 ≤ k)) := by
      ext t; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases ht : t.1 = k
        · left; exact Fin.ext ht
        · right; omega
      · rintro (rfl | h)
        · simp [c]
        · omega
    have d : c ∉ Finset.univ.filter (fun t : Fin n => t.1 + 1 ≤ k) := by
      simp [c]
    constructor <;> (rw [a, Finset.sum_insert d]; dsimp [c] at *; linarith)

lemma dU {K n : ℕ} (P : Fin (n + 1) → V2) (v : Fin K → V2) (ι : Fin K → Fin (n + 1))
    (D : ℝ) (_hD : 0 ≤ D)
    (a : (∑ k : Fin K, (v k).1) = 0 ∧ (∑ k : Fin K, (v k).2) = 0)
    (d : ∀ t : Fin n,
      let S := Finset.univ.filter (fun k : Fin K => t.1 + 1 ≤ (ι k).1)
      a3 (∑ k ∈ S, (v k).1, ∑ k ∈ S, (v k).2) ≤ D) :
    ∑ k : Fin K, a5 (P (ι k)) (v k) ≤ D * a6 P := by
  have e : ∑ k : Fin K, a5 (P (ι k)) (v k) =
      ∑ t : Fin n, a5 (au (P t.succ) (P t.castSucc))
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => t.1 + 1 ≤ (ι k).1), (v k).1,
         ∑ k ∈ Finset.univ.filter (fun k : Fin K => t.1 + 1 ≤ (ι k).1), (v k).2) := by
    have h1 : ∑ k : Fin K, a5 (P (ι k)) (v k) =
        ∑ k : Fin K, (((P (ι k)).1 - (P 0).1) * (v k).1 + ((P (ι k)).2 - (P 0).2) * (v k).2) := by
      have h0 : (P 0).1 * (∑ k : Fin K, (v k).1) + (P 0).2 * (∑ k : Fin K, (v k).2) = 0 := by
        rw [a.1, a.2]; ring
      rw [mul_sum, mul_sum, ← sum_add_distrib] at h0
      have f : ∑ k : Fin K, a5 (P (ι k)) (v k) -
          ∑ k : Fin K, ((P 0).1 * (v k).1 + (P 0).2 * (v k).2) =
          ∑ k : Fin K, (((P (ι k)).1 - (P 0).1) * (v k).1 + ((P (ι k)).2 - (P 0).2) * (v k).2) := by
        rw [← sum_sub_distrib]; congr 1; funext k; unfold a5; ring
      linarith
    rw [h1]
    have h2 : ∑ k : Fin K, (((P (ι k)).1 - (P 0).1) * (v k).1 + ((P (ι k)).2 - (P 0).2) * (v k).2) =
        ∑ k : Fin K, ∑ t : Fin n, if t.1 + 1 ≤ (ι k).1 then
          ((P t.succ).1 - (P t.castSucc).1) * (v k).1 + ((P t.succ).2 - (P t.castSucc).2) * (v k).2 else 0 := by
      congr 1; funext k
      obtain ⟨h, g⟩ := dA P (ι k)
      rw [h, g, sum_mul, sum_mul, ← sum_add_distrib, Finset.sum_filter]
    rw [h2, Finset.sum_comm]
    congr 1; funext t
    rw [← Finset.sum_filter]
    unfold a5 au; dsimp
    rw [mul_sum, mul_sum, ← sum_add_distrib]
  rw [e, a6, mul_sum]
  apply sum_le_sum
  intro t _
  have j := d7 (au (P t.succ) (P t.castSucc))
    (∑ k ∈ Finset.univ.filter (fun k : Fin K => t.1 + 1 ≤ (ι k).1), (v k).1,
     ∑ k ∈ Finset.univ.filter (fun k : Fin K => t.1 + 1 ≤ (ι k).1), (v k).2)
  have c : a3 (au (P t.succ) (P t.castSucc)) = a9 (P t.castSucc) (P t.succ) := by
    rw [aU]; rfl
  rw [c] at j
  have m := mul_le_mul_of_nonneg_left (d t) (az (P t.castSucc) (P t.succ))
  linarith

lemma aS {K : ℕ} (v : Fin K → V2) (S : Finset (Fin K))
    (a : (∑ k : Fin K, (v k).1) = 0 ∧ (∑ k : Fin K, (v k).2) = 0) :
    a3 (∑ k ∈ S, (v k).1, ∑ k ∈ S, (v k).2) =
    a3 (∑ k ∈ Sᶜ, (v k).1, ∑ k ∈ Sᶜ, (v k).2) := by
  have h1 : (∑ k ∈ S, (v k).1) + (∑ k ∈ Sᶜ, (v k).1) = 0 := by
    rw [Finset.sum_add_sum_compl]; exact a.1
  have h2 : (∑ k ∈ S, (v k).2) + (∑ k ∈ Sᶜ, (v k).2) = 0 := by
    rw [Finset.sum_add_sum_compl]; exact a.2
  unfold a3 a0; congr 1
  have e1 : ∑ k ∈ S, (v k).1 = -(∑ k ∈ Sᶜ, (v k).1) := by linarith
  have e2 : ∑ k ∈ S, (v k).2 = -(∑ k ∈ Sᶜ, (v k).2) := by linarith
  rw [e1, e2]; ring

lemma bw {n : ℕ} (P : Fin (n + 1) → V2) (k : Fin n) (D0 : V2)
    (a : a9 (P k.castSucc) D0 + a9 D0 (P k.succ) = a9 (P k.castSucc) (P k.succ))
    {i j : Fin (n + 1)} (hi : i ≤ k.castSucc) (hj : k.succ ≤ j) :
    a9 (P i) D0 + a9 D0 (P j) ≤ aW P i j := by
  have h1 := bA (P i) (P k.castSucc) D0
  have h2 := bA D0 (P k.succ) (P j)
  have h3 := al P hi
  have h4 := al P hj
  have d := aw P hi (Fin.castSucc_le_succ k)
  have c := aw P (hi.trans (Fin.castSucc_le_succ k)) hj
  have e := bH P k
  linarith

lemma ev {n : ℕ} (P : Fin (n + 1) → V2) (h : ℝ) (y : af P)
    (hy : ∀ i, 0 ≤ (P i).2 ∧ (P i).2 ≤ h) (hh : h < a7)
    (u : ∀ i, A0 * (P i).2 ≤ (P i).1) (iB : Fin (n + 1))
    (ha : (P iB).1 = A0 * (P iB).2) :
    ∃ (k : Fin n) (c : V2),
      c.1 + b0 * c.2 = 1 ∧ 0 ≤ c.2 ∧ c.2 ≤ h ∧
      a9 (P k.castSucc) c + a9 c (P k.succ) = a9 (P k.castSucc) (P k.succ) := by
  have he := y (s0, c0) (by unfold a0; norm_num [s0, c0])
  have hq : aa P (n1 (s0, c0)) ≤ 0 := (aq P _ 0).mpr fun i => by
    have v : n1 (s0, c0) = (0, -1) := by unfold n1; apply Prod.ext <;> norm_num [c0, s0]
    rw [v]; unfold a5; linarith [(hy i).1]
  have ho : aa P (n2 (s0, c0)) ≤ 0 := (aq P _ 0).mpr fun i => by
    have v : n2 (s0, c0) = (-a7, zm) := by unfold n2 a7 zm; apply Prod.ext <;> ring
    rw [v]; unfold a5
    have hA : zm = A0 * a7 := by norm_num [A0, zm, a7, c0, s0]
    have m : (0 : ℝ) < a7 := by norm_num [a7, c0, s0]
    rw [hA]; nlinarith [u i]
  obtain ⟨j, hj⟩ := b7 P (s0, c0)
  have g : 1 ≤ (P j).1 + b0 * (P j).2 := by
    have h1 : a7 ≤ 2 * c0 * a5 (P j) (s0, c0) := by rw [hj]; linarith
    have h2 : 2 * c0 * a5 (P j) (s0, c0) = a7 * ((P j).1 + b0 * (P j).2) := by
      unfold a5 a7 b0; field_simp [show (s0 : ℝ) ≠ 0 by norm_num [s0]]
    have m : (0 : ℝ) < a7 := by norm_num [a7, c0, s0]
    rw [h2] at h1; nlinarith
  have e : (P iB).1 + b0 * (P iB).2 < 1 := by
    rw [ha]
    have hf : A0 + b0 = 1 / a7 := by norm_num [A0, b0, a7, zm, c0, s0]
    have m : (0 : ℝ) < a7 := by norm_num [a7, c0, s0]
    have : (A0 + b0) * (P iB).2 = (P iB).2 / a7 := by rw [hf]; ring
    have : (P iB).2 / a7 < 1 := (div_lt_one m).mpr (lt_of_le_of_lt (hy iB).2 hh)
    linarith
  let f (i : Fin (n + 1)) : ℝ := (P i).1 + b0 * (P i).2
  have hb : ∃ k : Fin n, (f k.castSucc < 1 ∧ 1 ≤ f k.succ) ∨ (1 ≤ f k.castSucc ∧ f k.succ < 1) := by
    by_cases hk : iB.1 < j.1
    · have := br (d := j.1 - iB.1)
        (fun r => if hr : iB.1 + r < n + 1 then f ⟨iB.1 + r, hr⟩ < 1 else False)
        (by rw [dif_pos (by have := iB.2; omega)]; simpa [f] using e)
        (by
          rw [dif_pos (by have := j.2; omega)]
          have x : (⟨iB.1 + (j.1 - iB.1), by have := j.2; omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
          rw [x]; exact not_lt_of_ge g)
      obtain ⟨r, hr, h1, h2⟩ := this
      have p : iB.1 + r < n + 1 := by have := j.2; omega
      have q : iB.1 + (r + 1) < n + 1 := by have := j.2; omega
      rw [dif_pos p] at h1; rw [dif_pos q] at h2
      refine ⟨⟨iB.1 + r, by have := j.2; omega⟩, Or.inl ⟨h1, le_of_not_gt h2⟩⟩
    · have hp : j.1 < iB.1 := lt_of_le_of_ne (by omega) fun h => by
        have : iB = j := Fin.ext h.symm; subst this; linarith
      have := br (d := iB.1 - j.1)
        (fun r => if hr : j.1 + r < n + 1 then 1 ≤ f ⟨j.1 + r, hr⟩ else False)
        (by rw [dif_pos (by have := j.2; omega)]; simpa [f] using g)
        (by
          rw [dif_pos (by have := iB.2; omega)]
          have x : (⟨j.1 + (iB.1 - j.1), by have := iB.2; omega⟩ : Fin (n + 1)) = iB := Fin.ext (by dsimp; omega)
          rw [x]; exact not_le_of_gt e)
      obtain ⟨r, hr, h1, h2⟩ := this
      have p : j.1 + r < n + 1 := by have := iB.2; omega
      have q : j.1 + (r + 1) < n + 1 := by have := iB.2; omega
      rw [dif_pos p] at h1; rw [dif_pos q] at h2
      refine ⟨⟨j.1 + r, by have := iB.2; omega⟩, Or.inr ⟨h1, lt_of_not_ge h2⟩⟩
  obtain ⟨k, a⟩ := hb
  have hd : f k.succ - f k.castSucc ≠ 0 := by rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  let t : ℝ := (1 - f k.castSucc) / (f k.succ - f k.castSucc)
  have hc : 0 ≤ t := by
    dsimp [t]; rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have hn : t ≤ 1 := by
    dsimp [t]; rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (div_le_one (by linarith)).mpr (by linarith)
    · rw [div_le_iff_of_neg (by linarith)]; linarith
  let c : V2 := aQ (an (1 - t) (P k.castSucc)) (an t (P k.succ))
  refine ⟨k, c, ?_, ?_, ?_, ?_⟩
  · have z : c.1 + b0 * c.2 = (1 - t) * f k.castSucc + t * f k.succ := by
      dsimp [c, aQ, an, f]; ring
    rw [z]; dsimp [t]; field_simp [hd]; ring
  · dsimp [c, aQ, an]; nlinarith [(hy k.castSucc).1, (hy k.succ).1]
  · dsimp [c, aQ, an]; nlinarith [(hy k.castSucc).2, (hy k.succ).2]
  · have hA : a9 (P k.castSucc) c = t * a9 (P k.castSucc) (P k.succ) := by
      unfold a9 a3 a0; dsimp [c, aQ, an]
      have w : ((P k.castSucc).1 - ((1 - t) * (P k.castSucc).1 + t * (P k.succ).1)) ^ 2 +
          ((P k.castSucc).2 - ((1 - t) * (P k.castSucc).2 + t * (P k.succ).2)) ^ 2 =
          t ^ 2 * (((P k.castSucc).1 - (P k.succ).1) ^ 2 + ((P k.castSucc).2 - (P k.succ).2) ^ 2) := by ring
      rw [w, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq hc]
    have hB : a9 c (P k.succ) = (1 - t) * a9 (P k.castSucc) (P k.succ) := by
      unfold a9 a3 a0; dsimp [c, aQ, an]
      have w : ((1 - t) * (P k.castSucc).1 + t * (P k.succ).1 - (P k.succ).1) ^ 2 +
          ((1 - t) * (P k.castSucc).2 + t * (P k.succ).2 - (P k.succ).2) ^ 2 =
          (1 - t) ^ 2 * (((P k.castSucc).1 - (P k.succ).1) ^ 2 + ((P k.castSucc).2 - (P k.succ).2) ^ 2) := by ring
      rw [w, Real.sqrt_mul (sq_nonneg (1 - t)), Real.sqrt_sq (by linarith)]
    rw [hA, hB]; ring

lemma ew {n : ℕ} (P : Fin (n + 1) → V2) (h : ℝ)
    (hv : af P) (gu : a6 P < aR)
    (hy : ∀ i, 0 ≤ (P i).2 ∧ (P i).2 ≤ h)
    (hl : ∀ i, A0 * (P i).2 ≤ (P i).1)
    (iF iM iT iB : Fin (n + 1))
    (f : iF < iM) (g : iM < iT)
    (y : (P iF).2 = 0) (he : (P iT).2 = 0) (go : (P iF).1 ≤ (P iT).1)
    (r : (P iM).2 = h) (p : (P iB).1 = A0 * (P iB).2) :
    iB < iT := by
  have g4 : h ≤ aW P iF iM := by
    have x := ch (au (P iM) (P iF)) (0, 1) (by unfold a0; norm_num)
    have hd : a3 (au (P iM) (P iF)) = a9 (P iF) (P iM) := by rw [aU]; rfl
    rw [hd] at x; unfold a5 au at x; rw [y, r] at x
    linarith [al P f.le]
  have g1 : h ≤ aW P iM iT := by
    have x := ch (au (P iT) (P iM)) (0, -1) (by unfold a0; norm_num)
    have hd : a3 (au (P iT) (P iM)) = a9 (P iM) (P iT) := by rw [aU]; rfl
    rw [hd] at x; unfold a5 au at x; rw [he, r] at x
    linarith [al P g.le]
  have gv : 2 * h ≤ a6 P := by
    have ha := aw P f.le g.le
    linarith [aP P iF iT]
  have hg : h < a7 := by
    have : aR / 2 < a7 := by norm_num [aR, a7, c0, s0]
    linarith
  obtain ⟨k, D0, g7, gk, gl, j⟩ := ev P h hv hy hg hl iB p
  by_contra gh
  have d : iT ≤ iB := le_of_not_gt gh
  have gr : 0 ≤ (P iB).2 := (hy iB).1
  have gm : (P iB).2 ≤ h := (hy iB).2
  have m : D0.1 = 1 - b0 * D0.2 := by linarith
  have hb : k.succ ≤ iF ∨ (iF ≤ k.castSucc ∧ k.succ ≤ iM) ∨
      (iM ≤ k.castSucc ∧ k.succ ≤ iT) ∨ iT ≤ k.castSucc := by
    simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
    have h1 : iF.1 < iM.1 := f; have h2 : iM.1 < iT.1 := g; omega
  have c : ∀ (A B u : V2), a0 u ≤ 1 → a5 (au B A) u ≤ a9 A B := fun A B u hu => by
    have h1 := ch (au B A) u hu
    have h2 : a3 (au B A) = a9 A B := by rw [aU]; rfl
    linarith
  rcases hb with t | ⟨ht, g3⟩ | ⟨hz, g8⟩ | hp
  · have h1 : a9 D0 (P iF) ≤ a9 D0 (P k.succ) + aW P k.succ iF := by
      linarith [bA D0 (P k.succ) (P iF), al P t]
    have hj : a9 D0 (P iF) + a9 (P iF) (P iM) + a9 (P iM) (P iT) + a9 (P iT) (P iB) ≤ a6 P := by
      have w := aw P (Fin.castSucc_le_succ k) t
      have q := aw P ((Fin.castSucc_le_succ k).trans t) f.le
      have g2 := aw P (((Fin.castSucc_le_succ k).trans t).trans f.le) g.le
      have gx := aw P ((((Fin.castSucc_le_succ k).trans t).trans f.le).trans g.le) d
      have gz := aP P k.castSucc iB
      have hs := bH P k
      linarith [al P f.le, al P g.le, al P d,
        az (P k.castSucc) D0]
    have hw := c D0 (P iF) (-s0, -b0 * s0) (by unfold a0; norm_num [s0, b0, c0])
    have hr := c (P iF) (P iM) (0, 1) (by unfold a0; norm_num)
    have hx := c (P iM) (P iT) (0, -1) (by unfold a0; norm_num)
    have g0 := c (P iT) (P iB) (-s0, b0 * s0) (by unfold a0; norm_num [s0, b0, c0])
    have hk : a5 (au (P iF) D0) (-s0, -b0 * s0) + a5 (au (P iM) (P iF)) (0, 1) +
        a5 (au (P iT) (P iM)) (0, -1) + a5 (au (P iB) (P iT)) (-s0, b0 * s0) =
        s0 + s0 * ((P iT).1 - (P iF).1) + 2 * h + s0 * (b0 - A0) * (P iB).2 := by
      unfold a5 au; rw [y, he, r, p, m]; ring
    have g6 : 0 < s0 := by norm_num [s0]
    have g5 : b0 - A0 < 0 := by norm_num [b0, A0, zm, a7, c0, s0]
    have g9 : 0 < 2 + s0 * (b0 - A0) := by norm_num [s0, b0, A0, zm, a7, c0]
    have gb : aR < s0 := by norm_num [aR, s0]
    nlinarith
  · let a : ℝ := 483 / 1000; let e : ℝ := 109 / 125
    let Q1 : ℝ := 2 * A0 * a - 2 * (e - b0 * a)
    have gw := bw P k D0 j ht g3
    have hj : a9 (P iF) D0 + a9 D0 (P iM) + a9 (P iM) (P iT) + a9 (P iT) (P iB) ≤ a6 P := by
      have w := aw P f.le g.le
      have q := aw P (f.le.trans g.le) d
      linarith [al P g.le, al P d, aP P iF iB]
    have hw := c (P iF) D0 (a, e) (by unfold a0; norm_num [a, e])
    have hr := c D0 (P iM) (-a, e - 2 * b0 * a) (by unfold a0; norm_num [a, e, b0, c0, s0])
    have hx := c (P iM) (P iT) (-a, -e) (by unfold a0; norm_num [a, e])
    have g0 := c (P iT) (P iB) (-2 * a, Q1) (by unfold a0; norm_num [a, e, Q1, A0, b0, zm, a7, c0, s0])
    have hk : a5 (au D0 (P iF)) (a, e) + a5 (au (P iM) D0) (-a, e - 2 * b0 * a) +
        a5 (au (P iT) (P iM)) (-a, -e) + a5 (au (P iB) (P iT)) (-2 * a, Q1) =
        2 * a + a * ((P iT).1 - (P iF).1) + 2 * (e - b0 * a) * (h - (P iB).2) := by
      unfold a5 au; dsimp [Q1]; rw [y, he, r, p, m]; ring
    have hc : 0 < a := by norm_num [a]
    have v : 0 < e - b0 * a := by norm_num [e, b0, a, c0, s0]
    have hh : aR < 2 * a := by norm_num [aR, a]
    nlinarith
  · let a : ℝ := 483 / 1000; let e : ℝ := 109 / 125
    let Q1 : ℝ := 2 * A0 * a - 2 * (e - b0 * a)
    have f0 := bw P k D0 j hz g8
    have hj : a9 (P iF) (P iM) + a9 (P iM) D0 + a9 D0 (P iT) + a9 (P iT) (P iB) ≤ a6 P := by
      have w := aw P f.le g.le
      have q := aw P (f.le.trans g.le) d
      linarith [al P f.le, al P d, aP P iF iB]
    have hw := c (P iF) (P iM) (a, e) (by unfold a0; norm_num [a, e])
    have hr := c (P iM) D0 (a, 2 * b0 * a - e) (by unfold a0; norm_num [a, e, b0, c0, s0])
    have hx := c D0 (P iT) (-a, -e) (by unfold a0; norm_num [a, e])
    have g0 := c (P iT) (P iB) (-2 * a, Q1) (by unfold a0; norm_num [a, e, Q1, A0, b0, zm, a7, c0, s0])
    have hk : a5 (au (P iM) (P iF)) (a, e) + a5 (au D0 (P iM)) (a, 2 * b0 * a - e) +
        a5 (au (P iT) D0) (-a, -e) + a5 (au (P iB) (P iT)) (-2 * a, Q1) =
        2 * a + a * ((P iT).1 - (P iF).1) + 2 * (e - b0 * a) * (h - (P iB).2) := by
      unfold a5 au; dsimp [Q1]; rw [y, he, r, p, m]; ring
    have hc : 0 < a := by norm_num [a]
    have v : 0 < e - b0 * a := by norm_num [e, b0, a, c0, s0]
    have hh : aR < 2 * a := by norm_num [aR, a]
    nlinarith
  · have gg : a9 (P iB) D0 ≤ aW P iT (Fin.last n) := by
      by_cases z : iB ≤ k.castSucc
      · have h1 := al P z
        have h2 := bA (P iB) (P k.castSucc) D0
        have w := aw P d z
        have q := aw P (d.trans z) (Fin.castSucc_le_succ k)
        have g2 := aw P ((d.trans z).trans (Fin.castSucc_le_succ k)) (Fin.le_last _)
        have hs := bH P k
        linarith [b4 P iT iB, b4 P k.succ (Fin.last n), az D0 (P k.succ)]
      · have hn : k.succ ≤ iB := by
          simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at *; omega
        have h1 := al P hn
        have h2 := bA D0 (P k.succ) (P iB)
        have gq := aU (P iB) D0
        have w := aw P hp (Fin.castSucc_le_succ k)
        have q := aw P (hp.trans (Fin.castSucc_le_succ k)) hn
        have g2 := aw P ((hp.trans (Fin.castSucc_le_succ k)).trans hn) (Fin.le_last _)
        have hs := bH P k
        linarith [b4 P iT k.castSucc, b4 P iB (Fin.last n), az (P k.castSucc) D0]
    have gy : 1 - h / a7 ≤ a9 (P iB) D0 := by
      have x := c (P iB) D0 (1, 0) (by unfold a0; norm_num)
      unfold a5 au at x; rw [m, p] at x
      have gi : A0 + b0 = 1 / a7 := by norm_num [A0, b0, a7, zm, c0, s0]
      have gc : 0 < A0 := by norm_num [A0, zm, a7, c0, s0]
      have ga : 0 < b0 := by norm_num [b0, c0, s0]
      have ho : 1 - (A0 + b0) * h ≤ 1 - b0 * D0.2 - A0 * (P iB).2 := by nlinarith
      rw [gi, one_div_mul_eq_div] at ho; linarith
    have gn : aW P iF iM + aW P iM iT + aW P iT (Fin.last n) ≤ a6 P := by
      have w := aw P f.le g.le
      have q := aw P (f.le.trans g.le) (Fin.le_last _)
      linarith [aP P iF (Fin.last n)]
    have gp : 1 - (1 / a7 - 2) * h ≤ a6 P := by
      have : 2 * h + (1 - h / a7) = 1 - (1 / a7 - 2) * h := by ring
      linarith
    have gd : 0 < 1 / a7 - 2 := by norm_num [a7, c0, s0]
    have gf : aR < 1 - (1 / a7 - 2) * (aR / 2) := by norm_num [aR, a7, c0, s0]
    nlinarith

end

/- Section 6B: Case 0 (12-dir exact rational calibration) -/

def ag : Fin 12 → ℤ × ℤ
  | ⟨0, _⟩ => (0, -201562613772)
  | ⟨1, _⟩ => (-4191022719, -16265628080)
  | ⟨2, _⟩ => (-97403230080, 25097041944)
  | ⟨3, _⟩ => (-7338376962, 4050544320)
  | ⟨4, _⟩ => (-11529399681, 12215083760)
  | ⟨5, _⟩ => (-97403230080, 176465571828)
  | ⟨6, _⟩ => (97403230080, 176465571828)
  | ⟨7, _⟩ => (11529399681, 12215083760)
  | ⟨8, _⟩ => (7338376962, 4050544320)
  | ⟨9, _⟩ => (97403230080, 25097041944)
  | ⟨10, _⟩ => (4191022719, -16265628080)
  | ⟨11, _⟩ => (0, -201562613772)

def c6 (l r : ℕ) : Bool :=
  let sx : ℤ := ∑ k ∈ Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r), (ag k).1
  let sy : ℤ := ∑ k ∈ Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r), (ag k).2
  9633 * 9633 * (sx * sx + sy * sy) ≤ 10000 * 10000 * (211040331840 * 211040331840)

def dB : Bool :=
  (List.range 4).all (fun a => (List.range 4).all (fun b => if a ≤ b then c6 (a + 1) (b + 1) else true)) &&
  (List.range 4).all (fun a => (List.range 4).all (fun b => if a ≤ b then c6 (a + 7) (b + 7) else true)) &&
  (List.range 11).all (fun r => c6 0 r)

lemma ei : dB = true := by decide
lemma dN : (∑ k : Fin 12, (ag k).1) = 0 ∧ (∑ k : Fin 12, (ag k).2) = 0 := by decide

noncomputable section

def ab (k : Fin 12) : V2 := ((ag k).1 / (201562613772 : ℝ), (ag k).2 / (201562613772 : ℝ))

lemma c7 : (∑ k : Fin 12, (ab k).1) = 0 ∧ (∑ k : Fin 12, (ab k).2) = 0 := by
  obtain ⟨h1, h2⟩ := dN
  constructor
  · unfold ab; rw [← Finset.sum_div]; have : (∑ k : Fin 12, ((ag k).1 : ℝ)) = 0 := by exact_mod_cast h1
    rw [this, zero_div]
  · unfold ab; rw [← Finset.sum_div]; have : (∑ k : Fin 12, ((ag k).2 : ℝ)) = 0 := by exact_mod_cast h2
    rw [this, zero_div]

lemma bN {l r : ℕ} (h : c6 l r = true) :
    let S := Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r)
    a3 (∑ k ∈ S, (ab k).1, ∑ k ∈ S, (ab k).2) ≤ (211040331840 / 201562613772 : ℝ) / aR := by
  intro S
  unfold c6 at h
  have c : (9633 : ℤ) * 9633 * ((∑ k ∈ S, (ag k).1) * (∑ k ∈ S, (ag k).1) +
      (∑ k ∈ S, (ag k).2) * (∑ k ∈ S, (ag k).2)) ≤
      10000 * 10000 * (211040331840 * 211040331840) := by
    simpa [S, decide_eq_true_eq] using h
  have a : (9633 : ℝ) ^ 2 * ((∑ k ∈ S, ((ag k).1 : ℝ)) ^ 2 + (∑ k ∈ S, ((ag k).2 : ℝ)) ^ 2) ≤
      (10000 : ℝ) ^ 2 * (211040331840 : ℝ) ^ 2 := by
    have d : ((9633 : ℤ) * 9633 * ((∑ k ∈ S, (ag k).1) * (∑ k ∈ S, (ag k).1) +
        (∑ k ∈ S, (ag k).2) * (∑ k ∈ S, (ag k).2)) : ℝ) ≤
        ((10000 * 10000 * (211040331840 * 211040331840) : ℤ) : ℝ) := by exact_mod_cast c
    push_cast at d; linarith
  have h1 : ∑ k ∈ S, (ab k).1 = (∑ k ∈ S, ((ag k).1 : ℝ)) / 201562613772 := by
    unfold ab; rw [Finset.sum_div]
  have h2 : ∑ k ∈ S, (ab k).2 = (∑ k ∈ S, ((ag k).2 : ℝ)) / 201562613772 := by
    unfold ab; rw [Finset.sum_div]
  unfold a3 a0; rw [h1, h2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num [aR], ?_⟩
  unfold aR; ring_nf at a ⊢; linarith

lemma aL {n : ℕ} (P : Fin (n + 1) → V2) {a : ℝ} (ha : 0 ≤ a) (v : V2) :
    aa P (an a v) = a * aa P v := by
  apply le_antisymm
  · rw [aq]; intro i
    have : a5 (P i) (an a v) = a * a5 (P i) v := by unfold a5 an; ring
    rw [this]; exact mul_le_mul_of_nonneg_left (ac P v i) ha
  · obtain ⟨i, hi⟩ := b7 P v
    rw [← hi]
    have : a * a5 (P i) v = a5 (P i) (an a v) := by unfold a5 an; ring
    rw [this]; exact ac P (an a v) i

lemma dh {n : ℕ} (P : Fin (n + 1) → V2) (a : af P) :
    (211040331840 / 201562613772 : ℝ) ≤ ∑ k : Fin 12, aa P (ab k) := by
  let g : V2 := (s0, c0); let d : V2 := (-s0, c0)
  let f : V2 := (zm, a7); let e : V2 := (-zm, a7)
  have p : a0 g = 1 := by unfold a0; norm_num [g, s0, c0]
  have m : a0 d = 1 := by unfold a0; norm_num [d, s0, c0]
  have r : a0 f = 1 := by unfold a0; norm_num [f, zm, a7, s0, c0]
  have j : a0 e = 1 := by unfold a0; norm_num [e, zm, a7, s0, c0]
  have v := a g p; have x := a d m
  have z := a f r; have u := a e j
  have e0 : ab 0 = n1 g := by apply Prod.ext <;> (unfold ab ag n1 g; norm_num [c0, s0])
  have e1 : ab 1 = an (1 / 12) (n2 e) := by apply Prod.ext <;> (unfold ab ag an n2 e; norm_num [c0, s0, zm, a7])
  have e2 : ab 2 = an (2 * c0) d := by apply Prod.ext <;> (unfold ab ag an d; norm_num [c0, s0])
  have e3 : ab 3 = an ((1 / 12) * (2 * c0)) e := by apply Prod.ext <;> (unfold ab ag an e; norm_num [c0, s0, zm, a7])
  have e4 : ab 4 = an (1 / 12) (n2 f) := by apply Prod.ext <;> (unfold ab ag an n2 f; norm_num [c0, s0, zm, a7])
  have e5 : ab 5 = n2 g := by apply Prod.ext <;> (unfold ab ag n2 g; norm_num [c0, s0])
  have w : ab 6 = n1 d := by apply Prod.ext <;> (unfold ab ag n1 d; norm_num [c0, s0])
  have e7 : ab 7 = an (1 / 12) (n1 e) := by apply Prod.ext <;> (unfold ab ag an n1 e; norm_num [c0, s0, zm, a7])
  have e8 : ab 8 = an ((1 / 12) * (2 * c0)) f := by apply Prod.ext <;> (unfold ab ag an f; norm_num [c0, s0, zm, a7])
  have y : ab 9 = an (2 * c0) g := by apply Prod.ext <;> (unfold ab ag an g; norm_num [c0, s0])
  have q : ab 10 = an (1 / 12) (n1 f) := by apply Prod.ext <;> (unfold ab ag an n1 f; norm_num [c0, s0, zm, a7])
  have h : ab 11 = n2 d := by apply Prod.ext <;> (unfold ab ag n2 d; norm_num [c0, s0])
  have c : ∑ k : Fin 12, aa P (ab k) =
      aa P (ab 0) + aa P (ab 1) + aa P (ab 2) + aa P (ab 3) +
      aa P (ab 4) + aa P (ab 5) + aa P (ab 6) + aa P (ab 7) +
      aa P (ab 8) + aa P (ab 9) + aa P (ab 10) + aa P (ab 11) := by
    rw [Fin.sum_univ_def]; simp [List.finRange]; ring
  rw [c, e0, e1, e2, e3, e4, e5, w, e7, e8, y, q, h]
  rw [aL P (by norm_num), aL P (by norm_num [c0]), aL P (by norm_num [c0]),
    aL P (by norm_num), aL P (by norm_num), aL P (by norm_num [c0]),
    aL P (by norm_num [c0]), aL P (by norm_num)]
  have t : (211040331840 / 201562613772 : ℝ) = (2 + 2 / 12) * a7 := by norm_num [a7, c0, s0]
  linarith

lemma d8 {n : ℕ} (P : Fin (n + 1) → V2) (hp : af P)
    (ι : Fin 12 → Fin (n + 1)) (hU : be ι)
    (hx : ι 0 ≤ ι 5) (g2 : ι 5 < ι 11) (hn : ι 0 < ι 6) (hk : ι 6 ≤ ι 11)
    (hg : ∀ k : Fin 12, a5 (P (ι k)) (ab k) = aa P (ab k)) :
    aR ≤ a6 P := by
  have hu : (0 : ℝ) < 211040331840 / 201562613772 := by norm_num
  have p : (0 : ℝ) < aR := by norm_num [aR]
  have hd := ei
  unfold dB at hd
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hd
  obtain ⟨⟨q, v⟩, hb⟩ := hd
  have f : ∀ t : Fin n,
      let S := Finset.univ.filter (fun k : Fin 12 => t.1 + 1 ≤ (ι k).1)
      a3 (∑ k ∈ S, (ab k).1, ∑ k ∈ S, (ab k).2) ≤ (211040331840 / 201562613772 : ℝ) / aR := by
    intro t S
    let Q (k : Fin 12) : Prop := t.1 + 1 ≤ (ι k).1
    have hw : Q 0 → Q (Fin.last 11) := fun h0 => by
      dsimp [Q] at h0 ⊢
      have g4 : (ι 0).1 < (ι 11).1 := lt_of_lt_of_le hn hk
      change (ι 11).1 ≥ t.1 + 1; omega
    have he := bL hU (t.1 + 1)
    have x : a3 (0, 0) ≤ (211040331840 / 201562613772 : ℝ) / aR := by
      unfold a3 a0; norm_num [aR]
    rcases ci he hw with ⟨e, j, m⟩ | ⟨e, j, m⟩ | ⟨e, j, g1⟩
    · rw [aS ab S c7]
      rcases aB (fun k => ¬ Q k) m with d | ⟨l, r, g, a⟩
      · have g0 : Sᶜ = ∅ := by
          ext k; simp only [Finset.mem_compl, mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, S]
          have := d k; dsimp [Q] at this; exact this
        rw [g0]; simp [x]
      · have c : Sᶜ = Finset.univ.filter (fun k : Fin 12 => l.1 ≤ k.1 ∧ k.1 ≤ r.1) := by
          ext k; simp only [Finset.mem_compl, mem_filter, Finset.mem_univ, true_and, S]
          exact a k
        rw [c]
        have z : l.1 ≠ 0 := fun h0 => (a l).mpr ⟨le_rfl, g⟩ (by rw [show l = 0 from Fin.ext h0]; exact e)
        have w : r.1 ≠ 11 := fun h11 => (a r).mpr ⟨g, le_rfl⟩ (by rw [show r = Fin.last 11 from Fin.ext h11]; exact j)
        have hy : Q 5 := by dsimp [Q] at e ⊢; exact le_trans e hx
        have g3 : Q 6 := by dsimp [Q] at e ⊢; exact le_trans e hn.le
        have hq : ¬ (l.1 ≤ 5 ∧ 5 ≤ r.1) := fun h => (a 5).mpr h hy
        have ht : ¬ (l.1 ≤ 6 ∧ 6 ≤ r.1) := fun h => (a 6).mpr h g3
        have ha : l.1 ≤ r.1 := g
        have hc : r.1 < 12 := r.2
        apply bN
        by_cases h1 : r.1 ≤ 4
        · have := q (l.1 - 1) (by omega) (r.1 - 1) (by omega)
          rw [if_pos (by omega)] at this
          simpa [show l.1 - 1 + 1 = l.1 by omega, show r.1 - 1 + 1 = r.1 by omega] using this
        · have := v (l.1 - 7) (by omega) (r.1 - 7) (by omega)
          rw [if_pos (by omega)] at this
          simpa [show l.1 - 7 + 7 = l.1 by omega, show r.1 - 7 + 7 = r.1 by omega] using this
    · rcases aB Q m with d | ⟨l, r, g, a⟩
      · have hz : S = ∅ := by
          ext k; simp only [mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, S]
          exact d k
        rw [hz]; simp [x]
      · have hf : S = Finset.univ.filter (fun k : Fin 12 => l.1 ≤ k.1 ∧ k.1 ≤ r.1) := by
          ext k; simp only [mem_filter, Finset.mem_univ, true_and, S]; exact a k
        rw [hf]
        have z : l.1 ≠ 0 := fun h0 => e (by rw [← show l = 0 from Fin.ext h0]; exact (a l).mpr ⟨le_rfl, g⟩)
        have w : r.1 ≠ 11 := fun h11 => j (by rw [← show r = Fin.last 11 from Fin.ext h11]; exact (a r).mpr ⟨g, le_rfl⟩)
        have hh : ¬ Q 5 := fun h5 => j (le_trans h5 g2.le)
        have ho : ¬ Q 6 := fun h6 => j (le_trans h6 hk)
        have hq : ¬ (l.1 ≤ 5 ∧ 5 ≤ r.1) := fun h => hh ((a 5).mpr h)
        have ht : ¬ (l.1 ≤ 6 ∧ 6 ≤ r.1) := fun h => ho ((a 6).mpr h)
        have ha : l.1 ≤ r.1 := g
        have hc : r.1 < 12 := r.2
        apply bN
        by_cases h1 : r.1 ≤ 4
        · have := q (l.1 - 1) (by omega) (r.1 - 1) (by omega)
          rw [if_pos (by omega)] at this
          simpa [show l.1 - 1 + 1 = l.1 by omega, show r.1 - 1 + 1 = r.1 by omega] using this
        · have := v (l.1 - 7) (by omega) (r.1 - 7) (by omega)
          rw [if_pos (by omega)] at this
          simpa [show l.1 - 7 + 7 = l.1 by omega, show r.1 - 7 + 7 = r.1 by omega] using this
    · rw [aS ab S c7]
      obtain ⟨l, hl⟩ := b8 Q g1 ⟨Fin.last 11, j⟩
      have hv : 0 < l.1 := by
        by_contra h0; exact e ((hl 0).mpr (by change l.1 ≤ 0; omega))
      have c : Sᶜ = Finset.univ.filter (fun k : Fin 12 => 0 ≤ k.1 ∧ k.1 ≤ l.1 - 1) := by
        ext k; simp only [Finset.mem_compl, mem_filter, Finset.mem_univ, true_and, S]
        have hr := hl k; dsimp [Q] at hr
        rw [hr]; change ¬ (l.1 ≤ k.1) ↔ 0 ≤ k.1 ∧ k.1 ≤ l.1 - 1; omega
      rw [c]
      exact bN (hb (l.1 - 1) (by have := l.2; omega))
  have y := dU P ab ι ((211040331840 / 201562613772 : ℝ) / aR)
    (by positivity) c7 f
  have hj := dh P hp
  have u : ∑ k : Fin 12, a5 (P (ι k)) (ab k) = ∑ k : Fin 12, aa P (ab k) :=
    sum_congr rfl fun k _ => hg k
  rw [u] at y
  have hs : (211040331840 / 201562613772 : ℝ) ≤ ((211040331840 / 201562613772 : ℝ) / aR) * a6 P :=
    le_trans hj y
  have : aR * (211040331840 / 201562613772 : ℝ) ≤ (211040331840 / 201562613772 : ℝ) * a6 P := by
    have h1 := mul_le_mul_of_nonneg_left hs p.le
    field_simp [p.ne'] at h1 ⊢; linarith
  nlinarith

end

/- Section 7A: Exact integer affine-arithmetic calibration engine (`et` & `eu`) -/

def cl : ℤ := 6558721
def bz : ℤ := 3169440
def dp  : ℤ := 5742079
def dq  : ℤ := 816642
def bW  : ℤ := 1636479
def cm  : ℤ := 6351280
def cE : ℤ := 3272958
def ed  : ℤ := 1000
def bp : ℤ := 3211
def b3 : ℤ := 10564800000000
def aG  : ℤ := 1000000
def ad  : ℤ := 36352
def b5  : ℤ := 4608
def cC : ℤ := bp * bp
def cV : ℤ := (b3 * aG) * (b3 * aG)

abbrev Iv := ℤ × ℤ

def c8 (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
def aZ (k : ℤ) (a : Iv) : Iv := if 0 ≤ k then (k * a.1, k * a.2) else (k * a.2, k * a.1)
def bG (a : Iv) : ℤ :=
  let m : ℤ := max a.1.natAbs a.2.natAbs
  m * m

def en (x : ℤ) : ℤ := (aG * (ad * ad - x * x)) / (ad * ad + x * x)
def eo (x : ℤ) : ℤ := -(-(aG * (ad * ad - x * x)) / (ad * ad + x * x))
def ep (x : ℤ) : ℤ := (aG * 2 * ad * x) / (ad * ad + x * x)
def es (x : ℤ) : ℤ := -(-(aG * 2 * ad * x) / (ad * ad + x * x))

def d9 (lo hi : ℤ) : Iv × Iv :=
  let maxA : ℤ := max lo.natAbs hi.natAbs
  let minA : ℤ := if lo ≤ 0 ∧ 0 ≤ hi then 0 else min lo.natAbs hi.natAbs
  ((en maxA, eo minA), (ep lo, es hi))

structure da where
  w0 : ℤ
  w1 : ℤ
  w2 : ℤ
  w3 : ℤ
  w4 : ℤ
  df : ℤ
  nu : ℤ

structure di where
  w0 : ℤ
  w1 : ℤ
  w2 : ℤ
  w3 : ℤ
  w4 : ℤ
  w5 : ℤ
  df : ℤ
  ru : ℤ
  lw : ℤ

inductive db
  | l (c : da)
  | s (c1 c2 : da)
  | b (l r : db)

inductive cn
  | k
  | l (c : di)
  | sR (l r : cn)
  | sL (l r : cn)

def co (c : da) : Bool :=
  0 ≤ c.w0 && 0 ≤ c.w1 && 0 ≤ c.w2 && 0 ≤ c.w3 && 0 ≤ c.w4 &&
  c.w0 + c.w1 + c.w2 + c.w3 + c.w4 == ed &&
  0 ≤ c.df && c.df ≤ c.w0 + c.w1 && 0 ≤ c.nu && c.nu ≤ c.w4

def cp (c : di) : Bool :=
  0 ≤ c.w0 && 0 ≤ c.w1 && 0 ≤ c.w2 && 0 ≤ c.w3 && 0 ≤ c.w4 && 0 ≤ c.w5 &&
  c.w0 + c.w1 + c.w2 + c.w3 + c.w4 + c.w5 == ed &&
  0 ≤ c.df && c.df ≤ c.w0 + c.w1 && 0 ≤ c.ru && c.ru ≤ c.w4 && 0 ≤ c.lw && c.lw ≤ c.w5

def aV (c : da) (k : Fin 15) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  match k.1 with
  | 0  => ((0, 0, 0), (-c.df * cl, 0, 0))
  | 1  => ((-c.w2 * bz, 0, 0), (-c.w2 * dp, 0, 0))
  | 2  => ((-c.w3 * bz, 0, 0), (-c.w3 * dq, 0, 0))
  | 3  => ((0, -c.w4 * cE, 0), (0, 0, -c.w4 * cE))
  | 4  => ((-c.w1 * bz, 0, 0), (c.w1 * dq, 0, 0))
  | 5  => ((-c.w0 * bz, 0, 0), (c.w0 * dp, 0, 0))
  | 6  => ((0, 0, 0), ((c.w2 + c.w3) * cl, 0, 0))
  | 7  => ((0, c.nu * bW, -c.nu * cm), (0, c.nu * cm, c.nu * bW))
  | 8  => ((0, (c.w4 - c.nu) * bW, -(c.w4 - c.nu) * cm), (0, (c.w4 - c.nu) * cm, (c.w4 - c.nu) * bW))
  | 9  => ((c.w1 * bz, 0, 0), (c.w1 * dp, 0, 0))
  | 10 => ((c.w0 * bz, 0, 0), (c.w0 * dq, 0, 0))
  | 11 => ((c.w2 * bz, 0, 0), (-c.w2 * dq, 0, 0))
  | 12 => ((c.w3 * bz, 0, 0), (-c.w3 * dp, 0, 0))
  | 13 => ((0, c.w4 * bW, c.w4 * cm), (0, -c.w4 * cm, c.w4 * bW))
  | _  => ((0, 0, 0), (-(c.w0 + c.w1 - c.df) * cl, 0, 0))

def aH (c : di) (k : Fin 19) : (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  match k.1 with
  | 0  => ((0, 0, 0, 0, 0), (-c.df * cl, 0, 0, 0, 0))
  | 1  => ((0, 0, 0, -c.w5 * bW, -c.w5 * cm), (0, 0, 0, -c.w5 * cm, c.w5 * bW))
  | 2  => ((-c.w2 * bz, 0, 0, 0, 0), (-c.w2 * dp, 0, 0, 0, 0))
  | 3  => ((-c.w3 * bz, 0, 0, 0, 0), (-c.w3 * dq, 0, 0, 0, 0))
  | 4  => ((0, -c.w4 * cE, 0, 0, 0), (0, 0, -c.w4 * cE, 0, 0))
  | 5  => ((-c.w1 * bz, 0, 0, 0, 0), (c.w1 * dq, 0, 0, 0, 0))
  | 6  => ((-c.w0 * bz, 0, 0, 0, 0), (c.w0 * dp, 0, 0, 0, 0))
  | 7  => ((0, 0, 0, -c.lw * bW, c.lw * cm), (0, 0, 0, c.lw * cm, c.lw * bW))
  | 8  => ((0, 0, 0, -(c.w5 - c.lw) * bW, (c.w5 - c.lw) * cm), (0, 0, 0, (c.w5 - c.lw) * cm, (c.w5 - c.lw) * bW))
  | 9  => ((0, 0, 0, 0, 0), ((c.w2 + c.w3) * cl, 0, 0, 0, 0))
  | 10 => ((0, c.ru * bW, -c.ru * cm, 0, 0), (0, c.ru * cm, c.ru * bW, 0, 0))
  | 11 => ((0, (c.w4 - c.ru) * bW, -(c.w4 - c.ru) * cm, 0, 0), (0, (c.w4 - c.ru) * cm, (c.w4 - c.ru) * bW, 0, 0))
  | 12 => ((c.w1 * bz, 0, 0, 0, 0), (c.w1 * dp, 0, 0, 0, 0))
  | 13 => ((c.w0 * bz, 0, 0, 0, 0), (c.w0 * dq, 0, 0, 0, 0))
  | 14 => ((0, 0, 0, c.w5 * cE, 0), (0, 0, 0, 0, -c.w5 * cE))
  | 15 => ((c.w2 * bz, 0, 0, 0, 0), (-c.w2 * dq, 0, 0, 0, 0))
  | 16 => ((c.w3 * bz, 0, 0, 0, 0), (-c.w3 * dp, 0, 0, 0, 0))
  | 17 => ((0, c.w4 * bW, c.w4 * cm, 0, 0), (0, -c.w4 * cm, c.w4 * bW, 0, 0))
  | _  => ((0, 0, 0, 0, 0), (-(c.w0 + c.w1 - c.df) * cl, 0, 0, 0, 0))

def cK (cIv sIv : Iv) (c : da) (l r : ℕ) : Bool :=
  let S := Finset.univ.filter (fun k : Fin 15 => l ≤ k.1 ∧ k.1 ≤ r)
  let ax := ∑ k ∈ S, (aV c k).1.1
  let bx := ∑ k ∈ S, (aV c k).1.2.1
  let cx := ∑ k ∈ S, (aV c k).1.2.2
  let ay := ∑ k ∈ S, (aV c k).2.1
  let by_ := ∑ k ∈ S, (aV c k).2.2.1
  let cy := ∑ k ∈ S, (aV c k).2.2.2
  let ix := c8 (ax * aG, ax * aG) (c8 (aZ bx cIv) (aZ cx sIv))
  let iy := c8 (ay * aG, ay * aG) (c8 (aZ by_ cIv) (aZ cy sIv))
  cC * (bG ix + bG iy) ≤ cV

def cM (cR sR cL sL : Iv) (c : di) (l r : ℕ) : Bool :=
  let S := Finset.univ.filter (fun k : Fin 19 => l ≤ k.1 ∧ k.1 ≤ r)
  let ax := ∑ k ∈ S, (aH c k).1.1
  let bRx := ∑ k ∈ S, (aH c k).1.2.1
  let cRx := ∑ k ∈ S, (aH c k).1.2.2.1
  let bLx := ∑ k ∈ S, (aH c k).1.2.2.2.1
  let cLx := ∑ k ∈ S, (aH c k).1.2.2.2.2
  let ay := ∑ k ∈ S, (aH c k).2.1
  let bRy := ∑ k ∈ S, (aH c k).2.2.1
  let cRy := ∑ k ∈ S, (aH c k).2.2.2.1
  let bLy := ∑ k ∈ S, (aH c k).2.2.2.2.1
  let cLy := ∑ k ∈ S, (aH c k).2.2.2.2.2
  let ix := c8 (ax * aG, ax * aG)
    (c8 (c8 (aZ bRx cR) (aZ cRx sR)) (c8 (aZ bLx cL) (aZ cLx sL)))
  let iy := c8 (ay * aG, ay * aG)
    (c8 (c8 (aZ bRy cR) (aZ cRy sR)) (c8 (aZ bLy cL) (aZ cLy sL)))
  cC * (bG ix + bG iy) ≤ cV

def cq (lo hi : ℤ) (c : da) (mode : ℕ) : Bool :=
  let (cIv, sIv) := d9 lo hi
  co c &&
  (List.range 4).all (fun a => (List.range 4).all (fun b =>
    if a ≤ b then cK cIv sIv c (a + 1) (b + 1) else true)) &&
  (List.range 6).all (fun a => (List.range 6).all (fun b =>
    if a ≤ b then
      if (mode == 1 && a == 0 && b < 5) || (mode == 2 && 0 < a && b == 5) then true
      else cK cIv sIv c (a + 8) (b + 8)
    else true)) &&
  (List.range 8).all (fun r => cK cIv sIv c 0 r)

def dj (loR hiR loL hiL : ℤ) (c : di) : Bool :=
  let (cR, sR) := d9 loR hiR
  let (cL, sL) := d9 loL hiL
  cp c &&
  (List.range 7).all (fun a => (List.range 7).all (fun b =>
    if a ≤ b then cM cR sR cL sL c (a + 1) (b + 1) else true)) &&
  (List.range 7).all (fun a => (List.range 7).all (fun b =>
    if a ≤ b then cM cR sR cL sL c (a + 11) (b + 11) else true)) &&
  (List.range 4).all (fun r => cM cR sR cL sL c 0 (r + 7))

def cs (lo hi : ℤ) : db → Bool
  | .l c => cq lo hi c 0
  | .s c1 c2 => cq lo hi c1 1 && cq lo hi c2 2
  | .b l r =>
    let mid := (lo + hi) / 2
    2 * mid == lo + hi && cs lo mid l && cs mid hi r

def bs (loR hiR loL hiL : ℤ) : cn → Bool
  | .k => hiL ≤ loR
  | .l c => dj loR hiR loL hiL c
  | .sR l r =>
    let midR := (loR + hiR) / 2
    2 * midR == loR + hiR && bs loR midR loL hiL l && bs midR hiR loL hiL r
  | .sL l r =>
    let midL := (loL + hiL) / 2
    2 * midL == loL + hiL && bs loR hiR loL midL l && bs loR hiR midL hiL r

def et : db :=
  .b (.l ⟨434,313,0,0,253,440,253⟩) (.b (.l ⟨317,378,0,0,305,400,305⟩) (.b (.b (.l ⟨393,181,0,0,426,391,234⟩) (.b (.l ⟨391,183,0,0,426,388,231⟩) (.s ⟨387,200,0,0,413,373,154⟩ ⟨394,0,0,0,606,345,207⟩))) (.b (.b (.s ⟨353,226,0,0,421,361,174⟩ ⟨475,0,0,0,525,376,153⟩) (.s ⟨327,245,0,0,428,352,190⟩ ⟨472,0,0,0,528,372,151⟩)) (.b (.s ⟨316,254,0,0,430,348,200⟩ ⟨470,0,0,0,530,368,149⟩) (.b (.s ⟨318,251,0,0,431,348,200⟩ ⟨469,0,0,0,531,365,147⟩) (.s ⟨310,259,0,207,224,347,0⟩ ⟨527,0,0,110,363,386,0⟩))))))

def eu : cn :=
  .sR (.sL (.l ⟨290,273,3,0,209,225,283,209,0⟩) (.sR (.l ⟨60,423,91,0,313,113,124,313,113⟩) (.sL (.l ⟨248,347,0,0,249,156,270,249,0⟩) (.l ⟨78,411,75,0,272,164,157,272,164⟩)))) (.sL (.k) (.sR (.sL (.sR (.l ⟨259,268,0,0,312,161,272,230,17⟩) (.l ⟨353,98,0,0,350,199,290,130,0⟩)) (.sR (.l ⟨55,429,30,0,305,181,175,305,181⟩) (.sL (.l ⟨115,222,0,0,375,288,160,198,212⟩) (.l ⟨148,217,78,0,372,185,182,186,185⟩)))) (.sL (.k) (.sR (.sL (.l ⟨169,169,0,0,331,331,169,125,206⟩) (.l ⟨141,236,56,0,368,199,196,190,198⟩)) (.sL (.k) (.l ⟨228,157,161,63,209,182,180,0,182⟩))))))

lemma ek : cs (-b5) b5 et = true := by decide
lemma el : bs (-b5) b5 (-b5) b5 eu = true := by decide

/- Section 7B: Soundness of affine interval checker, `et`, and `eu` -/

noncomputable section

def ah (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
def aj (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

lemma dC (t : ℝ) : ah t ^ 2 + aj t ^ 2 = 1 := by
  have a : (0 : ℝ) < 1 + t ^ 2 := by positivity
  unfold ah aj; field_simp [a.ne']; ring

lemma bD (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr (by exact_mod_cast Int.ediv_mul_le a hb.ne')

lemma ct (a b : ℤ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((-(-a / b) : ℤ) : ℝ) := by
  have h1 := bD (-a) b hb
  push_cast at h1 ⊢; rw [neg_div] at h1; linarith

lemma cW {lo hi : ℤ} {t : ℝ}
    (hj : (lo : ℝ) / (ad : ℝ) ≤ t) (hp : t ≤ (hi : ℝ) / (ad : ℝ))
    (hd : -ad ≤ lo) (he : hi ≤ ad) :
    ((d9 lo hi).1.1 : ℝ) ≤ (aG : ℝ) * ah t ∧ (aG : ℝ) * ah t ≤ ((d9 lo hi).1.2 : ℝ) ∧
    ((d9 lo hi).2.1 : ℝ) ≤ (aG : ℝ) * aj t ∧ (aG : ℝ) * aj t ≤ ((d9 lo hi).2.2 : ℝ) := by
  have f : (0 : ℝ) < (ad : ℝ) := by norm_num [ad]
  have hg : (0 : ℝ) < (aG : ℝ) := by norm_num [aG]
  have m : (-1 : ℝ) ≤ (lo : ℝ) / (ad : ℝ) := by
    have : -(ad : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hd
    rw [le_div_iff₀ f]; linarith
  have j : (hi : ℝ) / (ad : ℝ) ≤ 1 := by
    have : (hi : ℝ) ≤ (ad : ℝ) := by exact_mod_cast he
    rw [div_le_iff₀ f]; linarith
  have n : ∀ x : ℤ,
      ((aG * (ad * ad - x * x) : ℤ) : ℝ) / ((ad * ad + x * x : ℤ) : ℝ) =
      (aG : ℝ) * ah ((x : ℝ) / (ad : ℝ)) := fun x => by
    unfold ah; push_cast
    have hh : (0 : ℝ) < (ad : ℝ) * (ad : ℝ) + (x : ℝ) * (x : ℝ) :=
      add_pos_of_pos_of_nonneg (mul_pos f f) (mul_self_nonneg _)
    have hn : (0 : ℝ) < 1 + ((x : ℝ) / (ad : ℝ)) ^ 2 := by positivity
    field_simp [f.ne', hh.ne', hn.ne']
  have p : ∀ x : ℤ,
      ((aG * 2 * ad * x : ℤ) : ℝ) / ((ad * ad + x * x : ℤ) : ℝ) =
      (aG : ℝ) * aj ((x : ℝ) / (ad : ℝ)) := fun x => by
    unfold aj; push_cast
    have hh : (0 : ℝ) < (ad : ℝ) * (ad : ℝ) + (x : ℝ) * (x : ℝ) :=
      add_pos_of_pos_of_nonneg (mul_pos f f) (mul_self_nonneg _)
    have hn : (0 : ℝ) < 1 + ((x : ℝ) / (ad : ℝ)) ^ 2 := by positivity
    field_simp [f.ne', hh.ne', hn.ne']
  have r : ∀ a b : ℝ, a ^ 2 ≤ b ^ 2 → ah b ≤ ah a := fun a b hab => by
    unfold ah
    have hl : (0 : ℝ) < 1 + a ^ 2 := by positivity
    have hk : (0 : ℝ) < 1 + b ^ 2 := by positivity
    rw [div_le_div_iff₀ hk hl]; nlinarith
  have q : ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 → aj a ≤ aj b := fun a b ha hab hb => by
    unfold aj
    have hl : (0 : ℝ) < 1 + a ^ 2 := by positivity
    have hk : (0 : ℝ) < 1 + b ^ 2 := by positivity
    rw [div_le_div_iff₀ hl hk]
    have hs : 0 ≤ 1 - a * b := by nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
    nlinarith
  unfold d9; dsimp only
  let c : ℤ := max lo.natAbs hi.natAbs
  let d : ℤ := if lo ≤ 0 ∧ 0 ≤ hi then 0 else min lo.natAbs hi.natAbs
  have e : ∀ x : ℤ, (0 : ℤ) < ad * ad + x * x := fun x => by
    have : 0 ≤ x * x := mul_self_nonneg x
    unfold ad; omega
  have w : t ^ 2 ≤ ((c : ℝ) / (ad : ℝ)) ^ 2 := by
    have hq : |(lo : ℝ)| ≤ (c : ℝ) := by
      have : (lo.natAbs : ℤ) ≤ c := le_max_left _ _
      have h1 : ((lo.natAbs : ℤ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast this
      simpa [Int.cast_abs] using h1
    have ho : |(hi : ℝ)| ≤ (c : ℝ) := by
      have : (hi.natAbs : ℤ) ≤ c := le_max_right _ _
      have h1 : ((hi.natAbs : ℤ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast this
      simpa [Int.cast_abs] using h1
    have hc : |t| ≤ (c : ℝ) / (ad : ℝ) := by
      rw [abs_le]; constructor
      · have := neg_abs_le (lo : ℝ)
        have h1 : -(c : ℝ) / (ad : ℝ) ≤ (lo : ℝ) / (ad : ℝ) := by rw [div_le_div_iff_of_pos_right f]; linarith
        rw [neg_div] at h1; linarith
      · have := le_abs_self (hi : ℝ)
        have h1 : (hi : ℝ) / (ad : ℝ) ≤ (c : ℝ) / (ad : ℝ) := by rw [div_le_div_iff_of_pos_right f]; linarith
        linarith
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hc 2
  have y : ((d : ℝ) / (ad : ℝ)) ^ 2 ≤ t ^ 2 := by
    have h1 : (d : ℝ) / (ad : ℝ) ≤ |t| := by
      dsimp [d]
      split_ifs with h0
      · simp [abs_nonneg]
      · push Not at h0
        by_cases g : 0 < lo
        · have m' : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast g.le
          have z : ((min lo.natAbs hi.natAbs : ℤ) : ℝ) ≤ (lo : ℝ) := by
            have : (min lo.natAbs hi.natAbs : ℤ) ≤ (lo.natAbs : ℤ) := by exact_mod_cast min_le_left _ _
            have h' : ((min lo.natAbs hi.natAbs : ℤ) : ℝ) ≤ ((lo.natAbs : ℤ) : ℝ) := by exact_mod_cast this
            have h'' : ((lo.natAbs : ℤ) : ℝ) = |(lo : ℝ)| := by simp [Int.cast_abs]
            rw [h'', abs_of_nonneg m'] at h'; exact h'
          have : ((min lo.natAbs hi.natAbs : ℤ) : ℝ) / (ad : ℝ) ≤ (lo : ℝ) / (ad : ℝ) :=
            div_le_div_of_nonneg_right z f.le
          exact this.trans (hj.trans (le_abs_self t))
        · push Not at g
          have v : hi < 0 := h0 g
          have j' : (hi : ℝ) ≤ 0 := by exact_mod_cast v.le
          have z : ((min lo.natAbs hi.natAbs : ℤ) : ℝ) ≤ -(hi : ℝ) := by
            have : (min lo.natAbs hi.natAbs : ℤ) ≤ (hi.natAbs : ℤ) := by exact_mod_cast min_le_right _ _
            have h' : ((min lo.natAbs hi.natAbs : ℤ) : ℝ) ≤ ((hi.natAbs : ℤ) : ℝ) := by exact_mod_cast this
            have h'' : ((hi.natAbs : ℤ) : ℝ) = |(hi : ℝ)| := by simp [Int.cast_abs]
            rw [h'', abs_of_nonpos j'] at h'; exact h'
          have : ((min lo.natAbs hi.natAbs : ℤ) : ℝ) / (ad : ℝ) ≤ -(hi : ℝ) / (ad : ℝ) :=
            div_le_div_of_nonneg_right z f.le
          have : -(hi : ℝ) / (ad : ℝ) ≤ -t := by rw [neg_div]; linarith
          exact le_trans (by linarith) (neg_le_abs t)
    have hr : 0 ≤ (d : ℝ) / (ad : ℝ) := by
      dsimp [d]; split_ifs
      · simp
      · positivity
    rw [← sq_abs t]; exact pow_le_pow_left₀ hr h1 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have u := bD (aG * (ad * ad - c * c)) (ad * ad + c * c) (e c)
    rw [n c] at u
    exact u.trans (mul_le_mul_of_nonneg_left (r _ _ w) hg.le)
  · have u := ct (aG * (ad * ad - d * d)) (ad * ad + d * d) (e d)
    rw [n d] at u
    exact (mul_le_mul_of_nonneg_left (r _ _ y) hg.le).trans u
  · have u := bD (aG * 2 * ad * lo) (ad * ad + lo * lo) (e lo)
    rw [p lo] at u
    exact u.trans (mul_le_mul_of_nonneg_left (q _ _ m hj (hp.trans j)) hg.le)
  · have u := ct (aG * 2 * ad * hi) (ad * ad + hi * hi) (e hi)
    rw [p hi] at u
    exact (mul_le_mul_of_nonneg_left (q _ _ (m.trans hj) hp j) hg.le).trans u

lemma aM {a b : Iv} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((c8 a b).1 : ℝ) ≤ x + y ∧ x + y ≤ ((c8 a b).2 : ℝ) := by
  unfold c8; push_cast; constructor <;> linarith

lemma aA (k : ℤ) {a : Iv} {x : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) :
    ((aZ k a).1 : ℝ) ≤ (k : ℝ) * x ∧ (k : ℝ) * x ≤ ((aZ k a).2 : ℝ) := by
  unfold aZ; split_ifs with c
  · have c' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast c
    push_cast; constructor <;> nlinarith
  · have c' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge c
    push_cast; constructor <;> nlinarith

lemma cO {a : Iv} {x : ℝ} (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) :
    x ^ 2 ≤ ((bG a : ℤ) : ℝ) := by
  unfold bG
  set m : ℤ := max a.1.natAbs a.2.natAbs
  have h1 : |(a.1 : ℝ)| ≤ (m : ℝ) := by
    have : (a.1.natAbs : ℤ) ≤ m := le_max_left _ _
    have h' : ((a.1.natAbs : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
    simpa [Int.cast_abs] using h'
  have h2 : |(a.2 : ℝ)| ≤ (m : ℝ) := by
    have : (a.2.natAbs : ℤ) ≤ m := le_max_right _ _
    have h' : ((a.2.natAbs : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
    simpa [Int.cast_abs] using h'
  have c : |x| ≤ (m : ℝ) := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le (a.1 : ℝ), le_abs_self (a.2 : ℝ)]
  have d : x ^ 2 ≤ (m : ℝ) ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) c 2
  push_cast; linarith

def bf (tR : ℝ) (c : da) (k : Fin 15) : V2 :=
  let v := aV c k
  let C := ah tR; let S := aj tR
  ((bp : ℝ) / (b3 : ℝ) * ((v.1.1 : ℝ) + (v.1.2.1 : ℝ) * C + (v.1.2.2 : ℝ) * S),
   (bp : ℝ) / (b3 : ℝ) * ((v.2.1 : ℝ) + (v.2.2.1 : ℝ) * C + (v.2.2.2 : ℝ) * S))

def bg (tR tL : ℝ) (c : di) (k : Fin 19) : V2 :=
  let v := aH c k
  let CR := ah tR; let SR := aj tR; let CL := ah tL; let SL := aj tL
  ((bp : ℝ) / (b3 : ℝ) *
    ((v.1.1 : ℝ) + (v.1.2.1 : ℝ) * CR + (v.1.2.2.1 : ℝ) * SR + (v.1.2.2.2.1 : ℝ) * CL + (v.1.2.2.2.2 : ℝ) * SL),
   (bp : ℝ) / (b3 : ℝ) *
    ((v.2.1 : ℝ) + (v.2.2.1 : ℝ) * CR + (v.2.2.2.1 : ℝ) * SR + (v.2.2.2.2.1 : ℝ) * CL + (v.2.2.2.2.2 : ℝ) * SL))

lemma dk {α : Type*} [AddCommMonoid α] (f : Fin 15 → α) :
    ∑ k : Fin 15, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ +
      f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ + f ⟨12, by decide⟩ +
      f ⟨13, by decide⟩ + f ⟨14, by decide⟩ := by
  have hL : List.finRange 15 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
       ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩] := rfl
  rw [Fin.sum_univ_def, hL]; simp only [List.map, List.sum_cons, List.sum_nil, add_zero, add_assoc]

lemma dl {α : Type*} [AddCommMonoid α] (f : Fin 19 → α) :
    ∑ k : Fin 19, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ +
      f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ + f ⟨12, by decide⟩ +
      f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ + f ⟨16, by decide⟩ +
      f ⟨17, by decide⟩ + f ⟨18, by decide⟩ := by
  have hL : List.finRange 19 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
       ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩,
       ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩] := rfl
  rw [Fin.sum_univ_def, hL]; simp only [List.map, List.sum_cons, List.sum_nil, add_zero, add_assoc]

lemma c9 (tR : ℝ) (c : da) :
    (∑ k : Fin 15, (bf tR c k).1) = 0 ∧ (∑ k : Fin 15, (bf tR c k).2) = 0 := by
  have h1 : (∑ k : Fin 15, (aV c k).1.1) = 0 ∧ (∑ k : Fin 15, (aV c k).1.2.1) = 0 ∧
      (∑ k : Fin 15, (aV c k).1.2.2) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [dk]; simp only [aV, cE, bW]; ring)
  have h2 : (∑ k : Fin 15, (aV c k).2.1) = 0 ∧ (∑ k : Fin 15, (aV c k).2.2.1) = 0 ∧
      (∑ k : Fin 15, (aV c k).2.2.2) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [dk]; simp only [aV, cl, dp, dq, cE, bW]; ring)
  constructor
  · unfold bf
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
    have e1 : (∑ k : Fin 15, ((aV c k).1.1 : ℝ)) = 0 := by exact_mod_cast h1.1
    have e2 : (∑ k : Fin 15, ((aV c k).1.2.1 : ℝ)) = 0 := by exact_mod_cast h1.2.1
    have e3 : (∑ k : Fin 15, ((aV c k).1.2.2 : ℝ)) = 0 := by exact_mod_cast h1.2.2
    rw [e1, e2, e3]; ring
  · unfold bf
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
    have e1 : (∑ k : Fin 15, ((aV c k).2.1 : ℝ)) = 0 := by exact_mod_cast h2.1
    have e2 : (∑ k : Fin 15, ((aV c k).2.2.1 : ℝ)) = 0 := by exact_mod_cast h2.2.1
    have e3 : (∑ k : Fin 15, ((aV c k).2.2.2 : ℝ)) = 0 := by exact_mod_cast h2.2.2
    rw [e1, e2, e3]; ring

lemma ca (tR tL : ℝ) (c : di) :
    (∑ k : Fin 19, (bg tR tL c k).1) = 0 ∧ (∑ k : Fin 19, (bg tR tL c k).2) = 0 := by
  have h1 : (∑ k : Fin 19, (aH c k).1.1) = 0 ∧ (∑ k : Fin 19, (aH c k).1.2.1) = 0 ∧
      (∑ k : Fin 19, (aH c k).1.2.2.1) = 0 ∧ (∑ k : Fin 19, (aH c k).1.2.2.2.1) = 0 ∧
      (∑ k : Fin 19, (aH c k).1.2.2.2.2) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [dl]; simp only [aH, cE, bW]; ring)
  have h2 : (∑ k : Fin 19, (aH c k).2.1) = 0 ∧ (∑ k : Fin 19, (aH c k).2.2.1) = 0 ∧
      (∑ k : Fin 19, (aH c k).2.2.2.1) = 0 ∧ (∑ k : Fin 19, (aH c k).2.2.2.2.1) = 0 ∧
      (∑ k : Fin 19, (aH c k).2.2.2.2.2) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [dl]; simp only [aH, cl, dp, dq, cE, bW]; ring)
  constructor
  · unfold bg
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
    have e1 : (∑ k : Fin 19, ((aH c k).1.1 : ℝ)) = 0 := by exact_mod_cast h1.1
    have e2 : (∑ k : Fin 19, ((aH c k).1.2.1 : ℝ)) = 0 := by exact_mod_cast h1.2.1
    have e3 : (∑ k : Fin 19, ((aH c k).1.2.2.1 : ℝ)) = 0 := by exact_mod_cast h1.2.2.1
    have e4 : (∑ k : Fin 19, ((aH c k).1.2.2.2.1 : ℝ)) = 0 := by exact_mod_cast h1.2.2.2.1
    have e5 : (∑ k : Fin 19, ((aH c k).1.2.2.2.2 : ℝ)) = 0 := by exact_mod_cast h1.2.2.2.2
    rw [e1, e2, e3, e4, e5]; ring
  · unfold bg
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
    have e1 : (∑ k : Fin 19, ((aH c k).2.1 : ℝ)) = 0 := by exact_mod_cast h2.1
    have e2 : (∑ k : Fin 19, ((aH c k).2.2.1 : ℝ)) = 0 := by exact_mod_cast h2.2.1
    have e3 : (∑ k : Fin 19, ((aH c k).2.2.2.1 : ℝ)) = 0 := by exact_mod_cast h2.2.2.1
    have e4 : (∑ k : Fin 19, ((aH c k).2.2.2.2.1 : ℝ)) = 0 := by exact_mod_cast h2.2.2.2.1
    have e5 : (∑ k : Fin 19, ((aH c k).2.2.2.2.2 : ℝ)) = 0 := by exact_mod_cast h2.2.2.2.2
    rw [e1, e2, e3, e4, e5]; ring

lemma dD {sx sy : ℝ} {ix iy : Iv}
    (h : (ix.1 : ℝ) ≤ sx ∧ sx ≤ (ix.2 : ℝ)) (f : (iy.1 : ℝ) ≤ sy ∧ sy ≤ (iy.2 : ℝ))
    (g : decide (cC * (bG ix + bG iy) ≤ cV) = true) :
    a3 ((bp : ℝ) / ((b3 : ℝ) * (aG : ℝ)) * sx,
           (bp : ℝ) / ((b3 : ℝ) * (aG : ℝ)) * sy) ≤ 1 := by
  have e : ((cC : ℤ) : ℝ) * (((bG ix : ℤ) : ℝ) + ((bG iy : ℤ) : ℝ)) ≤ ((cV : ℤ) : ℝ) := by
    exact_mod_cast (of_decide_eq_true g)
  unfold a3 a0; apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩
  have a : (0 : ℝ) < ((cC : ℤ) : ℝ) := by norm_num [cC, bp]
  have c : ((cC : ℤ) : ℝ) * (sx ^ 2 + sy ^ 2) ≤ ((cV : ℤ) : ℝ) :=
    (mul_le_mul_of_nonneg_left (add_le_add (cO h) (cO f)) a.le).trans e
  have d : (0 : ℝ) < ((b3 : ℝ) * (aG : ℝ)) ^ 2 := by norm_num [b3, aG]
  have m : ((cC : ℤ) : ℝ) = (bp : ℝ) ^ 2 := by unfold cC; push_cast; ring
  have j : ((cV : ℤ) : ℝ) = ((b3 : ℝ) * (aG : ℝ)) ^ 2 := by unfold cV; push_cast; ring
  rw [m, j] at c
  rw [show ((bp : ℝ) / ((b3 : ℝ) * (aG : ℝ)) * sx) ^ 2 +
      ((bp : ℝ) / ((b3 : ℝ) * (aG : ℝ)) * sy) ^ 2 =
      ((bp : ℝ) ^ 2 * (sx ^ 2 + sy ^ 2)) / ((b3 : ℝ) * (aG : ℝ)) ^ 2 by ring, one_pow]
  exact (div_le_one d).mpr c

lemma bO {lo hi : ℤ} {tR : ℝ} {c : da} {l r : ℕ}
    (u : (lo : ℝ) / (ad : ℝ) ≤ tR) (w : tR ≤ (hi : ℝ) / (ad : ℝ))
    (d : -ad ≤ lo) (e : hi ≤ ad)
    (v : cK (d9 lo hi).1 (d9 lo hi).2 c l r = true) :
    let S := Finset.univ.filter (fun k : Fin 15 => l ≤ k.1 ∧ k.1 ≤ r)
    a3 (∑ k ∈ S, (bf tR c k).1, ∑ k ∈ S, (bf tR c k).2) ≤ 1 := by
  intro S
  obtain ⟨g, m, j, h⟩ := cW u w d e
  let n := ∑ k ∈ S, (aV c k).1.1; let t := ∑ k ∈ S, (aV c k).1.2.1; let x := ∑ k ∈ S, (aV c k).1.2.2
  let p := ∑ k ∈ S, (aV c k).2.1; let f := ∑ k ∈ S, (aV c k).2.2.1; let q := ∑ k ∈ S, (aV c k).2.2.2
  let z := (n : ℝ) * (aG : ℝ) + ((t : ℝ) * ((aG : ℝ) * ah tR) + (x : ℝ) * ((aG : ℝ) * aj tR))
  let y := (p : ℝ) * (aG : ℝ) + ((f : ℝ) * ((aG : ℝ) * ah tR) + (q : ℝ) * ((aG : ℝ) * aj tR))
  have hS : (aG : ℝ) ≠ 0 := by norm_num [aG]
  have hD : (b3 : ℝ) ≠ 0 := by norm_num [b3]
  have hx : ∑ k ∈ S, (bf tR c k).1 = (bp : ℝ) / ((b3 : ℝ) * (aG : ℝ)) * z := by
    unfold bf
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
    simp only [← Int.cast_sum]; dsimp [z, n, t, x]; field_simp [hS, hD]; ring
  have hy : ∑ k ∈ S, (bf tR c k).2 = (bp : ℝ) / ((b3 : ℝ) * (aG : ℝ)) * y := by
    unfold bf
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
    simp only [← Int.cast_sum]; dsimp [y, p, f, q]; field_simp [hS, hD]; ring
  rw [hx, hy]
  exact dD
    (aM (a := (n * aG, n * aG)) ⟨by push_cast; rfl, by push_cast; rfl⟩
      (aM (aA t ⟨g, m⟩) (aA x ⟨j, h⟩)))
    (aM (a := (p * aG, p * aG)) ⟨by push_cast; rfl, by push_cast; rfl⟩
      (aM (aA f ⟨g, m⟩) (aA q ⟨j, h⟩))) v

lemma bP {d f e g : ℤ} {tR tL : ℝ} {c : di} {l r : ℕ}
    (hh : (d : ℝ) / (ad : ℝ) ≤ tR) (hj : tR ≤ (f : ℝ) / (ad : ℝ))
    (hk : (e : ℝ) / (ad : ℝ) ≤ tL) (hl : tL ≤ (g : ℝ) / (ad : ℝ))
    (hd : -ad ≤ d) (x : f ≤ ad) (z : -ad ≤ e) (he : g ≤ ad)
    (hp : cM (d9 d f).1 (d9 d f).2 (d9 e g).1 (d9 e g).2 c l r = true) :
    let S := Finset.univ.filter (fun k : Fin 19 => l ≤ k.1 ∧ k.1 ≤ r)
    a3 (∑ k ∈ S, (bg tR tL c k).1, ∑ k ∈ S, (bg tR tL c k).2) ≤ 1 := by
  intro S
  obtain ⟨t, q, h, m⟩ := cW hh hj hd x
  obtain ⟨n, p, j, u⟩ := cW hk hl z he
  let ax := ∑ k ∈ S, (aH c k).1.1
  let hf := ∑ k ∈ S, (aH c k).1.2.1; let ha := ∑ k ∈ S, (aH c k).1.2.2.1
  let w := ∑ k ∈ S, (aH c k).1.2.2.2.1; let hg := ∑ k ∈ S, (aH c k).1.2.2.2.2
  let ay := ∑ k ∈ S, (aH c k).2.1
  let hb := ∑ k ∈ S, (aH c k).2.2.1; let y := ∑ k ∈ S, (aH c k).2.2.2.1
  let v := ∑ k ∈ S, (aH c k).2.2.2.2.1; let hc := ∑ k ∈ S, (aH c k).2.2.2.2.2
  let sx := (ax : ℝ) * (aG : ℝ) +
    (((hf : ℝ) * ((aG : ℝ) * ah tR) + (ha : ℝ) * ((aG : ℝ) * aj tR)) +
     ((w : ℝ) * ((aG : ℝ) * ah tL) + (hg : ℝ) * ((aG : ℝ) * aj tL)))
  let sy := (ay : ℝ) * (aG : ℝ) +
    (((hb : ℝ) * ((aG : ℝ) * ah tR) + (y : ℝ) * ((aG : ℝ) * aj tR)) +
     ((v : ℝ) * ((aG : ℝ) * ah tL) + (hc : ℝ) * ((aG : ℝ) * aj tL)))
  have hS : (aG : ℝ) ≠ 0 := by norm_num [aG]
  have hD : (b3 : ℝ) ≠ 0 := by norm_num [b3]
  have hx : ∑ k ∈ S, (bg tR tL c k).1 = (bp : ℝ) / ((b3 : ℝ) * (aG : ℝ)) * sx := by
    unfold bg
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
    simp only [← Int.cast_sum]; dsimp [sx, ax, hf, ha, w, hg]; field_simp [hS, hD]; ring
  have hy : ∑ k ∈ S, (bg tR tL c k).2 = (bp : ℝ) / ((b3 : ℝ) * (aG : ℝ)) * sy := by
    unfold bg
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
    simp only [← Int.cast_sum]; dsimp [sy, ay, hb, y, v, hc]; field_simp [hS, hD]; ring
  rw [hx, hy]
  exact dD
    (aM (a := (ax * aG, ax * aG)) ⟨by push_cast; rfl, by push_cast; rfl⟩
      (aM (aM (aA hf ⟨t, q⟩) (aA ha ⟨h, m⟩))
                   (aM (aA w ⟨n, p⟩) (aA hg ⟨j, u⟩))))
    (aM (a := (ay * aG, ay * aG)) ⟨by push_cast; rfl, by push_cast; rfl⟩
      (aM (aM (aA hb ⟨t, q⟩) (aA y ⟨h, m⟩))
                   (aM (aA v ⟨n, p⟩) (aA hc ⟨j, u⟩)))) hp

/- Section 7C: `cb`, `bv`, escape sums, and `ee` / `ef` -/

def cb (tR : ℝ) (k : Fin 15) : V2 :=
  match k.1 with
  | 0  => (0, -1)
  | 1  => (-a7, -zm)
  | 2  => (-s0, -c0)
  | 3  => (-ah tR, -aj tR)
  | 4  => (-s0, c0)
  | 5  => (-a7, zm)
  | 6  => (0, 1)
  | 7  => (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR)
  | 8  => (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR)
  | 9  => (a7, zm)
  | 10 => (s0, c0)
  | 11 => (s0, -c0)
  | 12 => (a7, -zm)
  | 13 => (c0 * ah tR + s0 * aj tR, -s0 * ah tR + c0 * aj tR)
  | _  => (0, -1)

def bv (tR tL : ℝ) (k : Fin 19) : V2 :=
  match k.1 with
  | 0  => (0, -1)
  | 1  => (-c0 * ah tL - s0 * aj tL, -s0 * ah tL + c0 * aj tL)
  | 2  => (-a7, -zm)
  | 3  => (-s0, -c0)
  | 4  => (-ah tR, -aj tR)
  | 5  => (-s0, c0)
  | 6  => (-a7, zm)
  | 7  => (-c0 * ah tL + s0 * aj tL, s0 * ah tL + c0 * aj tL)
  | 8  => (-c0 * ah tL + s0 * aj tL, s0 * ah tL + c0 * aj tL)
  | 9  => (0, 1)
  | 10 => (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR)
  | 11 => (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR)
  | 12 => (a7, zm)
  | 13 => (s0, c0)
  | 14 => (ah tL, -aj tL)
  | 15 => (s0, -c0)
  | 16 => (a7, -zm)
  | 17 => (c0 * ah tR + s0 * aj tR, -s0 * ah tR + c0 * aj tR)
  | _  => (0, -1)

def aO : ℝ := (bp : ℝ) * (cl : ℝ) / (b3 : ℝ)

lemma dc : 0 < aO := by unfold aO; norm_num [bp, cl, b3]
lemma dO : (ed : ℝ) * aO * a7 = aR := by
  unfold aO; norm_num [ed, bp, cl, b3, a7, c0, s0, aR]

def bZ (c : da) (k : Fin 15) : ℝ :=
  match k.1 with
  | 0  => (c.df : ℝ) * aO
  | 1  => (c.w2 : ℝ) * aO
  | 2  => (c.w3 : ℝ) * aO * (2 * c0)
  | 3  => (c.w4 : ℝ) * aO * (2 * c0)
  | 4  => (c.w1 : ℝ) * aO * (2 * c0)
  | 5  => (c.w0 : ℝ) * aO
  | 6  => ((c.w2 + c.w3 : ℤ) : ℝ) * aO
  | 7  => (c.nu : ℝ) * aO
  | 8  => ((c.w4 - c.nu : ℤ) : ℝ) * aO
  | 9  => (c.w1 : ℝ) * aO
  | 10 => (c.w0 : ℝ) * aO * (2 * c0)
  | 11 => (c.w2 : ℝ) * aO * (2 * c0)
  | 12 => (c.w3 : ℝ) * aO
  | 13 => (c.w4 : ℝ) * aO
  | _  => ((c.w0 + c.w1 - c.df : ℤ) : ℝ) * aO

def c3 (c : di) (k : Fin 19) : ℝ :=
  match k.1 with
  | 0  => (c.df : ℝ) * aO
  | 1  => (c.w5 : ℝ) * aO
  | 2  => (c.w2 : ℝ) * aO
  | 3  => (c.w3 : ℝ) * aO * (2 * c0)
  | 4  => (c.w4 : ℝ) * aO * (2 * c0)
  | 5  => (c.w1 : ℝ) * aO * (2 * c0)
  | 6  => (c.w0 : ℝ) * aO
  | 7  => (c.lw : ℝ) * aO
  | 8  => ((c.w5 - c.lw : ℤ) : ℝ) * aO
  | 9  => ((c.w2 + c.w3 : ℤ) : ℝ) * aO
  | 10 => (c.ru : ℝ) * aO
  | 11 => ((c.w4 - c.ru : ℤ) : ℝ) * aO
  | 12 => (c.w1 : ℝ) * aO
  | 13 => (c.w0 : ℝ) * aO * (2 * c0)
  | 14 => (c.w5 : ℝ) * aO * (2 * c0)
  | 15 => (c.w2 : ℝ) * aO * (2 * c0)
  | 16 => (c.w3 : ℝ) * aO
  | 17 => (c.w4 : ℝ) * aO
  | _  => ((c.w0 + c.w1 - c.df : ℤ) : ℝ) * aO

lemma cP (tR : ℝ) (c : da) (k : Fin 15) :
    bf tR c k = an (bZ c k) (cb tR k) := by
  rcases k with ⟨k, hk⟩; interval_cases k <;>
    (apply Prod.ext <;>
      (dsimp only [bf, an, bZ, cb, aV, aO, cl, bz, dp, dq, bW, cm, cE,
        a7, zm, c0, s0]; push_cast; ring))

lemma cQ (tR tL : ℝ) (c : di) (k : Fin 19) :
    bg tR tL c k = an (c3 c k) (bv tR tL k) := by
  rcases k with ⟨k, hk⟩; interval_cases k <;>
    (apply Prod.ext <;>
      (dsimp only [bg, an, c3, bv, aH, aO, cl, bz, dp, dq, bW, cm, cE,
        a7, zm, c0, s0]; push_cast; ring))

lemma cu {c : da} (hv : co c = true) (k : Fin 15) : 0 ≤ bZ c k := by
  unfold co at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨p, n⟩, g⟩, j⟩, m⟩, _⟩, e⟩, a⟩, d⟩, f⟩ := hv
  have v := dc.le; have h : (0 : ℝ) ≤ 2 * c0 := by norm_num [c0]
  have r0 : (0 : ℝ) ≤ c.w0 := by exact_mod_cast p
  have r1 : (0 : ℝ) ≤ c.w1 := by exact_mod_cast n
  have r2 : (0 : ℝ) ≤ c.w2 := by exact_mod_cast g
  have r3 : (0 : ℝ) ≤ c.w3 := by exact_mod_cast j
  have r4 : (0 : ℝ) ≤ c.w4 := by exact_mod_cast m
  have r : (0 : ℝ) ≤ c.df := by exact_mod_cast e
  have t : (c.df : ℝ) ≤ c.w0 + c.w1 := by exact_mod_cast a
  have u : (0 : ℝ) ≤ c.nu := by exact_mod_cast d
  have q : (c.nu : ℝ) ≤ c.w4 := by exact_mod_cast f
  rcases k with ⟨k, hk⟩; interval_cases k <;> (dsimp [bZ]; push_cast; nlinarith [mul_nonneg v h])

lemma cv {c : di} (hv : cp c = true) (k : Fin 19) : 0 ≤ c3 c k := by
  unfold cp at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n, r⟩, t⟩, m⟩, p⟩, q⟩, _⟩, f⟩, a⟩, e⟩, g⟩, h⟩, d⟩ := hv
  have hM := dc.le; have j : (0 : ℝ) ≤ 2 * c0 := by norm_num [c0]
  have r0 : (0 : ℝ) ≤ c.w0 := by exact_mod_cast n
  have r1 : (0 : ℝ) ≤ c.w1 := by exact_mod_cast r
  have r2 : (0 : ℝ) ≤ c.w2 := by exact_mod_cast t
  have r3 : (0 : ℝ) ≤ c.w3 := by exact_mod_cast m
  have r4 : (0 : ℝ) ≤ c.w4 := by exact_mod_cast p
  have r5 : (0 : ℝ) ≤ c.w5 := by exact_mod_cast q
  have w : (0 : ℝ) ≤ c.df := by exact_mod_cast f
  have x : (c.df : ℝ) ≤ c.w0 + c.w1 := by exact_mod_cast a
  have v : (0 : ℝ) ≤ c.ru := by exact_mod_cast e
  have u : (c.ru : ℝ) ≤ c.w4 := by exact_mod_cast g
  have y : (0 : ℝ) ≤ c.lw := by exact_mod_cast h
  have z : (c.lw : ℝ) ≤ c.w5 := by exact_mod_cast d
  rcases k with ⟨k, hk⟩; interval_cases k <;> (dsimp [c3]; push_cast; nlinarith [mul_nonneg hM j])

lemma cJ {n : ℕ} {P : Fin (n + 1) → V2} (hE : af P) :
    a7 ≤ 2 * c0 * aa P (s0, c0) + aa P (0, -1) + aa P (-a7, zm) ∧
    a7 ≤ 2 * c0 * aa P (-s0, c0) + aa P (a7, zm) + aa P (0, -1) ∧
    a7 ≤ 2 * c0 * aa P (s0, -c0) + aa P (-a7, -zm) + aa P (0, 1) ∧
    a7 ≤ 2 * c0 * aa P (-s0, -c0) + aa P (0, 1) + aa P (a7, -zm) := by
  have e0 := hE (s0, c0) (by unfold a0; norm_num [s0, c0])
  have e1 := hE (-s0, c0) (by unfold a0; norm_num [s0, c0])
  have e2 := hE (s0, -c0) (by unfold a0; norm_num [s0, c0])
  have e3 := hE (-s0, -c0) (by unfold a0; norm_num [s0, c0])
  rw [show n1 (s0, c0) = (0, -1) by apply Prod.ext <;> (unfold n1; norm_num [c0, s0]),
      show n2 (s0, c0) = (-a7, zm) by apply Prod.ext <;> (unfold n2 a7 zm; ring)] at e0
  rw [show n1 (-s0, c0) = (a7, zm) by apply Prod.ext <;> (unfold n1 a7 zm; ring),
      show n2 (-s0, c0) = (0, -1) by apply Prod.ext <;> (unfold n2; norm_num [c0, s0])] at e1
  rw [show n1 (s0, -c0) = (-a7, -zm) by apply Prod.ext <;> (unfold n1 a7 zm; ring),
      show n2 (s0, -c0) = (0, 1) by apply Prod.ext <;> (unfold n2; norm_num [c0, s0])] at e2
  rw [show n1 (-s0, -c0) = (0, 1) by apply Prod.ext <;> (unfold n1; norm_num [c0, s0]),
      show n2 (-s0, -c0) = (a7, -zm) by apply Prod.ext <;> (unfold n2 a7 zm; ring)] at e3
  exact ⟨e0, e1, e2, e3⟩

lemma dd {n : ℕ} {P : Fin (n + 1) → V2} (hE : af P) (t : ℝ) :
    a7 ≤ 2 * c0 * aa P (-ah t, -aj t) +
      aa P (c0 * ah t - s0 * aj t, s0 * ah t + c0 * aj t) +
      aa P (c0 * ah t + s0 * aj t, -s0 * ah t + c0 * aj t) := by
  have e := hE (-ah t, -aj t) (by unfold a0; linarith [dC t])
  rw [show n1 (-ah t, -aj t) = (c0 * ah t - s0 * aj t, s0 * ah t + c0 * aj t) by apply Prod.ext <;> (unfold n1; ring),
      show n2 (-ah t, -aj t) = (c0 * ah t + s0 * aj t, -s0 * ah t + c0 * aj t) by apply Prod.ext <;> (unfold n2; ring)] at e
  exact e

lemma dV {n : ℕ} {P : Fin (n + 1) → V2} (hE : af P) (t : ℝ) :
    a7 ≤ 2 * c0 * aa P (ah t, -aj t) +
      aa P (-c0 * ah t - s0 * aj t, -s0 * ah t + c0 * aj t) +
      aa P (-c0 * ah t + s0 * aj t, s0 * ah t + c0 * aj t) := by
  have e := hE (ah t, -aj t) (by unfold a0; linarith [dC t])
  rw [show n1 (ah t, -aj t) = (-c0 * ah t - s0 * aj t, -s0 * ah t + c0 * aj t) by apply Prod.ext <;> (unfold n1; ring),
      show n2 (ah t, -aj t) = (-c0 * ah t + s0 * aj t, s0 * ah t + c0 * aj t) by apply Prod.ext <;> (unfold n2; ring)] at e
  exact e

lemma dr {n : ℕ} (P : Fin (n + 1) → V2) (e : af P) (tR : ℝ)
    (c : da) (hv : co c = true) :
    aR ≤ ∑ k : Fin 15, aa P (bf tR c k) := by
  have h := cu hv
  unfold co at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have d : (c.w0 : ℝ) + c.w1 + c.w2 + c.w3 + c.w4 = ed := by exact_mod_cast hv.1.1.1.1.2
  have g : ∀ k : Fin 15, aa P (bf tR c k) = bZ c k * aa P (cb tR k) := fun k => by
    rw [cP, aL P (h k)]
  rw [dk]; simp only [g]
  obtain ⟨e0, e1, e2, e3⟩ := cJ e
  have e4 := dd e tR; have f := dc.le
  have r0 : (0 : ℝ) ≤ c.w0 := by exact_mod_cast hv.1.1.1.1.1.1.1.1.1
  have r1 : (0 : ℝ) ≤ c.w1 := by exact_mod_cast hv.1.1.1.1.1.1.1.1.2
  have r2 : (0 : ℝ) ≤ c.w2 := by exact_mod_cast hv.1.1.1.1.1.1.1.2
  have r3 : (0 : ℝ) ≤ c.w3 := by exact_mod_cast hv.1.1.1.1.1.1.2
  have r4 : (0 : ℝ) ≤ c.w4 := by exact_mod_cast hv.1.1.1.1.1.2
  have a : ((c.w0 : ℝ) + c.w1 + c.w2 + c.w3 + c.w4) * aO * a7 ≤
      (c.w0 : ℝ) * aO * (2 * c0 * aa P (s0, c0) + aa P (0, -1) + aa P (-a7, zm)) +
      (c.w1 : ℝ) * aO * (2 * c0 * aa P (-s0, c0) + aa P (a7, zm) + aa P (0, -1)) +
      (c.w2 : ℝ) * aO * (2 * c0 * aa P (s0, -c0) + aa P (-a7, -zm) + aa P (0, 1)) +
      (c.w3 : ℝ) * aO * (2 * c0 * aa P (-s0, -c0) + aa P (0, 1) + aa P (a7, -zm)) +
      (c.w4 : ℝ) * aO * (2 * c0 * aa P (-ah tR, -aj tR) +
        aa P (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR) +
        aa P (c0 * ah tR + s0 * aj tR, -s0 * ah tR + c0 * aj tR)) := by
    nlinarith [mul_nonneg r0 f, mul_nonneg r1 f, mul_nonneg r2 f, mul_nonneg r3 f, mul_nonneg r4 f]
  rw [d, dO] at a
  exact a.trans_eq (by dsimp only [bZ, cb]; push_cast; ring)

lemma ds {n : ℕ} (P : Fin (n + 1) → V2) (a : af P) (tR tL : ℝ)
    (c : di) (hv : cp c = true) :
    aR ≤ ∑ k : Fin 19, aa P (bg tR tL c k) := by
  have h := cv hv
  unfold cp at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  have e : (c.w0 : ℝ) + c.w1 + c.w2 + c.w3 + c.w4 + c.w5 = ed := by exact_mod_cast hv.1.1.1.1.1.1.2
  have g : ∀ k : Fin 19, aa P (bg tR tL c k) = c3 c k * aa P (bv tR tL k) := fun k => by
    rw [cQ, aL P (h k)]
  rw [dl]; simp only [g]
  obtain ⟨e0, e1, e2, e3⟩ := cJ a
  have e4 := dd a tR; have e5 := dV a tL; have f := dc.le
  have r0 : (0 : ℝ) ≤ c.w0 := by exact_mod_cast hv.1.1.1.1.1.1.1.1.1.1.1.1
  have r1 : (0 : ℝ) ≤ c.w1 := by exact_mod_cast hv.1.1.1.1.1.1.1.1.1.1.1.2
  have r2 : (0 : ℝ) ≤ c.w2 := by exact_mod_cast hv.1.1.1.1.1.1.1.1.1.1.2
  have r3 : (0 : ℝ) ≤ c.w3 := by exact_mod_cast hv.1.1.1.1.1.1.1.1.1.2
  have r4 : (0 : ℝ) ≤ c.w4 := by exact_mod_cast hv.1.1.1.1.1.1.1.1.2
  have r5 : (0 : ℝ) ≤ c.w5 := by exact_mod_cast hv.1.1.1.1.1.1.1.2
  have d : ((c.w0 : ℝ) + c.w1 + c.w2 + c.w3 + c.w4 + c.w5) * aO * a7 ≤
      (c.w0 : ℝ) * aO * (2 * c0 * aa P (s0, c0) + aa P (0, -1) + aa P (-a7, zm)) +
      (c.w1 : ℝ) * aO * (2 * c0 * aa P (-s0, c0) + aa P (a7, zm) + aa P (0, -1)) +
      (c.w2 : ℝ) * aO * (2 * c0 * aa P (s0, -c0) + aa P (-a7, -zm) + aa P (0, 1)) +
      (c.w3 : ℝ) * aO * (2 * c0 * aa P (-s0, -c0) + aa P (0, 1) + aa P (a7, -zm)) +
      (c.w4 : ℝ) * aO * (2 * c0 * aa P (-ah tR, -aj tR) +
        aa P (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR) +
        aa P (c0 * ah tR + s0 * aj tR, -s0 * ah tR + c0 * aj tR)) +
      (c.w5 : ℝ) * aO * (2 * c0 * aa P (ah tL, -aj tL) +
        aa P (-c0 * ah tL - s0 * aj tL, -s0 * ah tL + c0 * aj tL) +
        aa P (-c0 * ah tL + s0 * aj tL, s0 * ah tL + c0 * aj tL)) := by
    nlinarith [mul_nonneg r0 f, mul_nonneg r1 f, mul_nonneg r2 f, mul_nonneg r3 f,
      mul_nonneg r4 f, mul_nonneg r5 f]
  rw [e, dO] at d
  exact d.trans_eq (by dsimp only [c3, bv]; push_cast; ring)

lemma bE {n : ℕ} (P : Fin (n + 1) → V2) (g1 : af P)
    {lo hi : ℤ} {tR : ℝ} {c : da} {e : ℕ}
    (hs : (lo : ℝ) / (ad : ℝ) ≤ tR) (hu : tR ≤ (hi : ℝ) / (ad : ℝ))
    (hc : -ad ≤ lo) (hd : hi ≤ ad)
    (hn : cq lo hi c e = true)
    (ι : Fin 15 → Fin (n + 1)) (hU : be ι)
    (gc : ι 0 ≤ ι 5) (u : ι 0 < ι 6) (g : ι 6 < ι 14)
    (gf : ι 0 < ι 7) (gm : ι 7 < ι 14) (hg : ι 14 < ι 8)
    (ha : (e = 1 → ι 8 ≤ ι 13) ∧ (e = 2 → ι 13 ≤ ι 8))
    (ht : ∀ k : Fin 15, a5 (P (ι k)) (cb tR k) = aa P (cb tR k)) :
    aR ≤ a6 P := by
  unfold cq at hn; dsimp only at hn
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hn
  obtain ⟨⟨⟨ho, z⟩, hv⟩, hq⟩ := hn
  have v : ∀ t : Fin n,
      let S := Finset.univ.filter (fun k : Fin 15 => t.1 + 1 ≤ (ι k).1)
      a3 (∑ k ∈ S, (bf tR c k).1, ∑ k ∈ S, (bf tR c k).2) ≤ 1 := by
    intro t S
    let Q (k : Fin 15) : Prop := t.1 + 1 ≤ (ι k).1
    have gb : Q 0 → Q (Fin.last 14) := fun h0 => le_trans h0 (u.trans g).le
    have hw := bL hU (t.1 + 1)
    have hf : a3 (0, 0) ≤ 1 := by unfold a3 a0; norm_num
    rcases ci hw gb with ⟨f, p, y⟩ | ⟨f, p, y⟩ | ⟨f, p, gl⟩
    · rw [aS (bf tR c) S (c9 tR c)]
      rcases aB (fun k => ¬ Q k) y with m | ⟨l, r, x, a⟩
      · have gk : Sᶜ = ∅ := by
          ext k; simp only [Finset.mem_compl, mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, S]
          exact m k
        rw [gk]; simp [hf]
      · have j : Sᶜ = Finset.univ.filter (fun k : Fin 15 => l.1 ≤ k.1 ∧ k.1 ≤ r.1) := by
          ext k; simp only [Finset.mem_compl, mem_filter, Finset.mem_univ, true_and, S]; exact a k
        rw [j]
        have hj : l.1 ≠ 0 := fun h0 => (a l).mpr ⟨le_rfl, x⟩ (by rw [show l = 0 from Fin.ext h0]; exact f)
        have gd : Q 5 := le_trans f gc
        have gn : Q 6 := le_trans f u.le
        have gj : Q 7 := le_trans f gf.le
        have w : Q 8 := le_trans f ((u.trans g).trans hg).le
        have g7 : ∀ k : Fin 15, 9 ≤ k.1 → k.1 ≤ 13 → Q k := fun k hk1 hk2 => by
          by_contra gh
          have hp : ι k < ι 0 := lt_of_not_ge fun hge => gh (le_trans f hge)
          exact hU 0 8 k 14 (by decide) (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
            ⟨(u.trans g).trans hg, hp.trans ((u.trans g).trans hg), hp.trans (u.trans g)⟩
        have g8 : r.1 ≤ 4 := by
          by_contra go; push Not at go
          have d : ¬ Q r := (a r).mpr ⟨x, le_rfl⟩
          have hr : r.1 < 15 := r.2
          have : r.1 = 5 ∨ r.1 = 6 ∨ r.1 = 7 ∨ r.1 = 8 ∨ (9 ≤ r.1 ∧ r.1 ≤ 13) ∨ r.1 = 14 := by omega
          rcases this with h | h | h | h | ⟨h1, h2⟩ | h
          · exact d (by rw [show r = 5 from Fin.ext h]; exact gd)
          · exact d (by rw [show r = 6 from Fin.ext h]; exact gn)
          · exact d (by rw [show r = 7 from Fin.ext h]; exact gj)
          · exact d (by rw [show r = 8 from Fin.ext h]; exact w)
          · exact d (g7 r h1 h2)
          · exact d (by rw [show r = Fin.last 14 from Fin.ext h]; exact p)
        have hk : l.1 ≤ r.1 := x
        apply bO hs hu hc hd
        have := z (l.1 - 1) (by omega) (r.1 - 1) (by omega)
        rw [if_pos (by omega)] at this
        simpa [show l.1 - 1 + 1 = l.1 by omega, show r.1 - 1 + 1 = r.1 by omega] using this
    · rcases aB Q y with m | ⟨l, r, x, a⟩
      · have gi : S = ∅ := by
          ext k; simp only [mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, S]
          exact m k
        rw [gi]; simp [hf]
      · have hx : S = Finset.univ.filter (fun k : Fin 15 => l.1 ≤ k.1 ∧ k.1 ≤ r.1) := by
          ext k; simp only [mem_filter, Finset.mem_univ, true_and, S]; exact a k
        rw [hx]
        have hj : l.1 ≠ 0 := fun h0 => f (by rw [← show l = 0 from Fin.ext h0]; exact (a l).mpr ⟨le_rfl, x⟩)
        have g6 : r.1 ≠ 14 := fun h14 => p (by rw [← show r = Fin.last 14 from Fin.ext h14]; exact (a r).mpr ⟨x, le_rfl⟩)
        have g0 : ¬ Q 6 := fun h6 => p (le_trans h6 g.le)
        have g3 : ¬ Q 7 := fun h7 => p (le_trans h7 gm.le)
        have hz : ¬ Q 5 := fun h5 => by
          have q : ι 14 < ι 5 := lt_of_not_ge fun hge => p (le_trans h5 hge)
          exact hU 0 5 6 14 (by decide) (by decide) (by decide)
            ⟨(u.trans g).trans q, g.trans q, g⟩
        have gr : ¬ (l.1 ≤ 5 ∧ 5 ≤ r.1) := fun h => hz ((a 5).mpr h)
        have gw : ¬ (l.1 ≤ 6 ∧ 6 ≤ r.1) := fun h => g0 ((a 6).mpr h)
        have gs : ¬ (l.1 ≤ 7 ∧ 7 ≤ r.1) := fun h => g3 ((a 7).mpr h)
        have hk : l.1 ≤ r.1 := x
        have hr : r.1 < 15 := r.2
        apply bO hs hu hc hd
        by_cases h1 : r.1 ≤ 4
        · have := z (l.1 - 1) (by omega) (r.1 - 1) (by omega)
          rw [if_pos (by omega)] at this
          simpa [show l.1 - 1 + 1 = l.1 by omega, show r.1 - 1 + 1 = r.1 by omega] using this
        · have gx : 8 ≤ l.1 := by omega
          have := hv (l.1 - 8) (by omega) (r.1 - 8) (by omega)
          rw [if_pos (by omega)] at this
          have hh : ((e == 1 && l.1 - 8 == 0 && r.1 - 8 < 5) ||
              (e == 2 && 0 < l.1 - 8 && r.1 - 8 == 5)) = false := by
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
            constructor
            · by_cases g2 : e = 1
              · by_cases gp : l.1 - 8 = 0
                · right; intro gu
                  have w : Q 8 := (a 8).mpr ⟨by change l.1 ≤ 8; omega, by change 8 ≤ r.1; omega⟩
                  have he : Q 13 := le_trans w (ha.1 g2)
                  have := (a 13).mp he; change l.1 ≤ 13 ∧ 13 ≤ r.1 at this; omega
                · left; right; exact gp
              · left; left; exact g2
            · by_cases g5 : e = 2
              · by_cases gg : r.1 - 8 = 5
                · left; right; intro gv
                  have he : Q 13 := (a 13).mpr ⟨by change l.1 ≤ 13; omega, by change 13 ≤ r.1; omega⟩
                  have w : Q 8 := le_trans he (ha.2 g5)
                  have := (a 8).mp w; change l.1 ≤ 8 ∧ 8 ≤ r.1 at this; omega
                · right; exact gg
              · left; left; exact g5
          rw [hh] at this
          simpa [show l.1 - 8 + 8 = l.1 by omega, show r.1 - 8 + 8 = r.1 by omega] using this
    · rw [aS (bf tR c) S (c9 tR c)]
      obtain ⟨l, hl⟩ := b8 Q gl ⟨Fin.last 14, p⟩
      have ga : 0 < l.1 := by
        by_contra h0; exact f ((hl 0).mpr (by change l.1 ≤ 0; omega))
      have g9 : l.1 ≤ 8 := by
        have w : Q 8 := le_trans p hg.le
        exact (hl 8).mp w
      have j : Sᶜ = Finset.univ.filter (fun k : Fin 15 => 0 ≤ k.1 ∧ k.1 ≤ l.1 - 1) := by
        ext k; simp only [Finset.mem_compl, mem_filter, Finset.mem_univ, true_and, S]
        have g4 := hl k; dsimp [Q] at g4
        rw [g4]; change ¬ (l.1 ≤ k.1) ↔ 0 ≤ k.1 ∧ k.1 ≤ l.1 - 1; omega
      rw [j]
      exact bO hs hu hc hd (hq (l.1 - 1) (by omega))
  have hy := dU P (bf tR c) ι 1 zero_le_one (c9 tR c) v
  have gq := dr P g1 tR c ho
  have hb : ∑ k : Fin 15, a5 (P (ι k)) (bf tR c k) = ∑ k : Fin 15, aa P (bf tR c k) := by
    apply sum_congr rfl; intro k _
    rw [cP, aL P (cu ho k), ← ht k]
    unfold a5 an; ring
  rw [hb, one_mul] at hy; linarith

lemma ee {n : ℕ} (P : Fin (n + 1) → V2) (g : af P)
    (lo hi : ℤ) (bt : db) (a : cs lo hi bt = true)
    (e : -ad ≤ lo) (f : hi ≤ ad)
    (tR : ℝ) (j : (lo : ℝ) / (ad : ℝ) ≤ tR) (m : tR ≤ (hi : ℝ) / (ad : ℝ))
    (ι : Fin 15 → Fin (n + 1)) (hU : be ι)
    (u : ι 0 ≤ ι 5) (v : ι 0 < ι 6) (t : ι 6 < ι 14)
    (w : ι 0 < ι 7) (y : ι 7 < ι 14) (q : ι 14 < ι 8)
    (d : ∀ k : Fin 15, a5 (P (ι k)) (cb tR k) = aa P (cb tR k)) :
    aR ≤ a6 P := by
  induction bt generalizing lo hi with
  | l c =>
    exact bE P g j m e f a ι hU u v t w y q
      ⟨fun h => by omega, fun h => by omega⟩ d
  | s c1 c2 =>
    unfold cs at a; simp only [Bool.and_eq_true] at a
    rcases le_total (ι 8) (ι 13) with hc | ha
    · exact bE P g j m e f a.1 ι hU u v t w y q
        ⟨fun _ => hc, fun h => by omega⟩ d
    · exact bE P g j m e f a.2 ι hU u v t w y q
        ⟨fun h => by omega, fun _ => ha⟩ d
  | b l r ihl ihr =>
    unfold cs at a; dsimp only at a
    simp only [Bool.and_eq_true, beq_iff_eq] at a
    set p := (lo + hi) / 2
    have z : 2 * p = lo + hi := a.1.1
    have x : lo ≤ hi := by
      have hb : (0 : ℝ) < (ad : ℝ) := by norm_num [ad]
      have : (lo : ℝ) / (ad : ℝ) ≤ (hi : ℝ) / (ad : ℝ) := le_trans j m
      have : (lo : ℝ) ≤ (hi : ℝ) := (div_le_div_iff_of_pos_right hb).mp this
      exact_mod_cast this
    by_cases ht : tR ≤ (p : ℝ) / (ad : ℝ)
    · exact ihl lo p a.1.2 e (by omega) j ht
    · exact ihr p hi a.2 (by omega) f (le_of_not_ge ht) m

lemma dm {n : ℕ} (P : Fin (n + 1) → V2) (gb : af P)
    {hu hx hv g0 : ℤ} {tR tL : ℝ} {c : di}
    (ha : (hu : ℝ) / (ad : ℝ) ≤ tR) (hc : tR ≤ (hx : ℝ) / (ad : ℝ))
    (hd : (hv : ℝ) / (ad : ℝ) ≤ tL) (hg : tL ≤ (g0 : ℝ) / (ad : ℝ))
    (v : -ad ≤ hu) (m : hx ≤ ad) (q : -ad ≤ hv) (w : g0 ≤ ad)
    (hp : dj hu hx hv g0 c = true)
    (ι : Fin 19 → Fin (n + 1)) (hU : be ι)
    (gc : ι 7 < ι 0) (gm : ι 0 < ι 8) (hk : ι 0 < ι 9) (y : ι 9 < ι 18)
    (g7 : ι 0 < ι 10) (g8 : ι 10 < ι 18) (hr : ι 18 < ι 11)
    (hw : ∀ k : Fin 19, a5 (P (ι k)) (bv tR tL k) = aa P (bv tR tL k)) :
    aR ≤ a6 P := by
  unfold dj at hp; dsimp only at hp
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  obtain ⟨⟨⟨hq, z⟩, hf⟩, hs⟩ := hp
  have p : ∀ t : Fin n,
      let S := Finset.univ.filter (fun k : Fin 19 => t.1 + 1 ≤ (ι k).1)
      a3 (∑ k ∈ S, (bg tR tL c k).1, ∑ k ∈ S, (bg tR tL c k).2) ≤ 1 := by
    intro t S
    let Q (k : Fin 19) : Prop := t.1 + 1 ≤ (ι k).1
    have gi : Q 0 → Q (Fin.last 18) := fun h0 => le_trans h0 (hk.trans y).le
    have hy := bL hU (t.1 + 1)
    have hh : a3 (0, 0) ≤ 1 := by unfold a3 a0; norm_num
    rcases ci hy gi with ⟨d, g, x⟩ | ⟨d, g, x⟩ | ⟨d, g, gp⟩
    · rw [aS (bg tR tL c) S (ca tR tL c)]
      rcases aB (fun k => ¬ Q k) x with f | ⟨l, r, u, a⟩
      · have gn : Sᶜ = ∅ := by
          ext k; simp only [Finset.mem_compl, mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, S]
          exact f k
        rw [gn]; simp [hh]
      · have e : Sᶜ = Finset.univ.filter (fun k : Fin 19 => l.1 ≤ k.1 ∧ k.1 ≤ r.1) := by
          ext k; simp only [Finset.mem_compl, mem_filter, Finset.mem_univ, true_and, S]; exact a k
        rw [e]
        have hn : l.1 ≠ 0 := fun h0 => (a l).mpr ⟨le_rfl, u⟩ (by rw [show l = 0 from Fin.ext h0]; exact d)
        have gj : Q 8 := le_trans d gm.le
        have gk : Q 9 := le_trans d hk.le
        have g6 : Q 10 := le_trans d g7.le
        have g9 : Q 11 := le_trans d ((hk.trans y).trans hr).le
        have ga : ¬ (l.1 ≤ 8 ∧ 8 ≤ r.1) := fun h => (a 8).mpr h gj
        have gg : ¬ (l.1 ≤ 9 ∧ 9 ≤ r.1) := fun h => (a 9).mpr h gk
        have g2 : ¬ (l.1 ≤ 10 ∧ 10 ≤ r.1) := fun h => (a 10).mpr h g6
        have go : ¬ (l.1 ≤ 11 ∧ 11 ≤ r.1) := fun h => (a 11).mpr h g9
        have hj : r.1 ≠ 18 := fun h18 => (a r).mpr ⟨u, le_rfl⟩ (by rw [show r = Fin.last 18 from Fin.ext h18]; exact g)
        have ho : l.1 ≤ r.1 := u; have ht : r.1 < 19 := r.2
        apply bP ha hc hd hg v m q w
        by_cases h1 : r.1 ≤ 7
        · have := z (l.1 - 1) (by omega) (r.1 - 1) (by omega)
          rw [if_pos (by omega)] at this
          simpa [show l.1 - 1 + 1 = l.1 by omega, show r.1 - 1 + 1 = r.1 by omega] using this
        · have := hf (l.1 - 11) (by omega) (r.1 - 11) (by omega)
          rw [if_pos (by omega)] at this
          simpa [show l.1 - 11 + 11 = l.1 by omega, show r.1 - 11 + 11 = r.1 by omega] using this
    · rcases aB Q x with f | ⟨l, r, u, a⟩
      · have gl : S = ∅ := by
          ext k; simp only [mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, S]
          exact f k
        rw [gl]; simp [hh]
      · have g1 : S = Finset.univ.filter (fun k : Fin 19 => l.1 ≤ k.1 ∧ k.1 ≤ r.1) := by
          ext k; simp only [mem_filter, Finset.mem_univ, true_and, S]; exact a k
        rw [g1]
        have hn : l.1 ≠ 0 := fun h0 => d (by rw [← show l = 0 from Fin.ext h0]; exact (a l).mpr ⟨le_rfl, u⟩)
        have hj : r.1 ≠ 18 := fun h18 => g (by rw [← show r = Fin.last 18 from Fin.ext h18]; exact (a r).mpr ⟨u, le_rfl⟩)
        have he : ¬ Q 7 := fun h7 => d (le_trans h7 gc.le)
        have gf : ¬ Q 9 := fun h9 => g (le_trans h9 y.le)
        have hz : ¬ Q 10 := fun h10 => g (le_trans h10 g8.le)
        have g5 : ¬ Q 8 := fun h8 => by
          have j : ι 18 < ι 8 := lt_of_not_ge fun hge => g (le_trans h8 hge)
          exact hU 0 8 9 18 (by decide) (by decide) (by decide)
            ⟨(hk.trans y).trans j, y.trans j, y⟩
        have gr : ¬ (l.1 ≤ 7 ∧ 7 ≤ r.1) := fun h => he ((a 7).mpr h)
        have ga : ¬ (l.1 ≤ 8 ∧ 8 ≤ r.1) := fun h => g5 ((a 8).mpr h)
        have gg : ¬ (l.1 ≤ 9 ∧ 9 ≤ r.1) := fun h => gf ((a 9).mpr h)
        have g2 : ¬ (l.1 ≤ 10 ∧ 10 ≤ r.1) := fun h => hz ((a 10).mpr h)
        have ho : l.1 ≤ r.1 := u; have ht : r.1 < 19 := r.2
        apply bP ha hc hd hg v m q w
        by_cases h1 : r.1 ≤ 6
        · have := z (l.1 - 1) (by omega) (r.1 - 1) (by omega)
          rw [if_pos (by omega)] at this
          simpa [show l.1 - 1 + 1 = l.1 by omega, show r.1 - 1 + 1 = r.1 by omega] using this
        · have := hf (l.1 - 11) (by omega) (r.1 - 11) (by omega)
          rw [if_pos (by omega)] at this
          simpa [show l.1 - 11 + 11 = l.1 by omega, show r.1 - 11 + 11 = r.1 by omega] using this
    · rw [aS (bg tR tL c) S (ca tR tL c)]
      obtain ⟨l, hl⟩ := b8 Q gp ⟨Fin.last 18, g⟩
      have gh : 8 ≤ l.1 := by
        have he : ¬ Q 7 := fun h7 => d (le_trans h7 gc.le)
        by_contra gs; exact he ((hl 7).mpr (by change l.1 ≤ 7; omega))
      have g4 : l.1 ≤ 11 := (hl 11).mp (le_trans g hr.le)
      have e : Sᶜ = Finset.univ.filter (fun k : Fin 19 => 0 ≤ k.1 ∧ k.1 ≤ l.1 - 1) := by
        ext k; simp only [Finset.mem_compl, mem_filter, Finset.mem_univ, true_and, S]
        have gd := hl k; dsimp [Q] at gd
        rw [gd]; change ¬ (l.1 ≤ k.1) ↔ 0 ≤ k.1 ∧ k.1 ≤ l.1 - 1; omega
      rw [e]
      have := hs (l.1 - 8) (by omega)
      simpa [show l.1 - 8 + 7 = l.1 - 1 by omega] using bP ha hc hd hg v m q w this
  have g3 := dU P (bg tR tL c) ι 1 zero_le_one (ca tR tL c) p
  have gq := ds P gb tR tL c hq
  have hb : ∑ k : Fin 19, a5 (P (ι k)) (bg tR tL c k) = ∑ k : Fin 19, aa P (bg tR tL c k) := by
    apply sum_congr rfl; intro k _
    rw [cQ, aL P (cv hq k), ← hw k]
    unfold a5 an; ring
  rw [hb, one_mul] at g3; linarith

lemma ef {n : ℕ} (P : Fin (n + 1) → V2) (hg : af P)
    (d h g j : ℤ) (qt : cn) (a : bs d h g j qt = true)
    (q : -ad ≤ d) (m : h ≤ ad) (p : -ad ≤ g) (t : j ≤ ad)
    (f : -b5 ≤ g) (w : g < j)
    (tR tL : ℝ) (hr : tR ≤ tL)
    (u : (d : ℝ) / (ad : ℝ) ≤ tR) (v : tR ≤ (h : ℝ) / (ad : ℝ))
    (z : (g : ℝ) / (ad : ℝ) ≤ tL) (ha : tL ≤ (j : ℝ) / (ad : ℝ))
    (e : d = -b5 ∨ (d : ℝ) / (ad : ℝ) < tR)
    (ι : Fin 19 → Fin (n + 1)) (hU : be ι)
    (hk : ι 7 < ι 0) (ho : ι 0 < ι 8) (hn : ι 0 < ι 9) (hl : ι 9 < ι 18)
    (he : ι 0 < ι 10) (hf : ι 10 < ι 18) (hh : ι 18 < ι 11)
    (hd : ∀ k : Fin 19, a5 (P (ι k)) (bv tR tL k) = aa P (bv tR tL k)) :
    aR ≤ a6 P := by
  induction qt generalizing d h g j with
  | k =>
    unfold bs at a; simp only [decide_eq_true_eq] at a
    rcases e with hq | hp
    · omega
    · have hc : (0 : ℝ) < (ad : ℝ) := by norm_num [ad]
      have h1 : (j : ℝ) / (ad : ℝ) ≤ (d : ℝ) / (ad : ℝ) := by
        rw [div_le_div_iff_of_pos_right hc]; exact_mod_cast a
      linarith
  | l c =>
    exact dm P hg u v z ha q m p t a ι hU
      hk ho hn hl he hf hh hd
  | sR l r ihl ihr =>
    unfold bs at a; dsimp only at a
    simp only [Bool.and_eq_true, beq_iff_eq] at a
    set y := (d + h) / 2
    have hb : 2 * y = d + h := a.1.1
    have hj : d ≤ h := by
      have hc : (0 : ℝ) < (ad : ℝ) := by norm_num [ad]
      have : (d : ℝ) ≤ (h : ℝ) := (div_le_div_iff_of_pos_right hc).mp (le_trans u v)
      exact_mod_cast this
    by_cases ht : tR ≤ (y : ℝ) / (ad : ℝ)
    · exact ihl d y g j a.1.2 q (by omega) p t f w u ht z ha e
    · push Not at ht
      exact ihr y h g j a.2 (by omega) m p t f w ht.le v z ha (Or.inr ht)
  | sL l r ihl ihr =>
    unfold bs at a; dsimp only at a
    simp only [Bool.and_eq_true, beq_iff_eq] at a
    set x := (g + j) / 2
    have hb : 2 * x = g + j := a.1.1
    by_cases ht : tL ≤ (x : ℝ) / (ad : ℝ)
    · exact ihl d h g x a.1.2 q m p (by omega) f (by omega) u v z ht e
    · exact ihr d h x j a.2 q m (by omega) t (by omega) (by omega) u v (le_of_not_ge ht) ha e

/- Section 8: Upper-hull normal matching, symmetry, `ex`, and `upper_bound` -/

lemma dE {m : ℕ} (P : Fin (m + 1) → V2) (ι : Fin (m + 1) ≃ Fin (m + 1)) (u : V2) :
    aa (fun j => P (ι j)) u = aa P u := by
  apply le_antisymm
  · rw [aq]; intro j; exact ac P u (ι j)
  · rw [aq]; intro i
    have := ac (fun j => P (ι j)) u (ι.symm i)
    rwa [ι.apply_symm_apply] at this

lemma aN {m : ℕ} {P W : Fin (m + 1) → V2} {ι : Fin (m + 1) ≃ Fin (m + 1)}
    (a : ∀ j, W j = P (ι j)) (u : V2) : aa P u = aa W u := by
  rw [← dE P ι u, show (fun j => P (ι j)) = W from funext fun j => (a j).symm]

lemma cX {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W) :
    a5 (W 0) (0, -1) = aa W (0, -1) :=
  le_antisymm (ac W _ 0)
    ((aq W _ _).mpr fun j => by rw [hW.h0]; unfold a5; linarith [hW.y_nonneg j])

lemma cY {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W) :
    a5 (W (Fin.last m)) (0, -1) = aa W (0, -1) :=
  le_antisymm (ac W _ (Fin.last m))
    ((aq W _ _).mpr fun j => by unfold a5; rw [hW.hL.1]; linarith [hW.y_nonneg j])

def bn {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun j => a5 (W j) u = aa W u)

lemma bk {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) : (bn W u).Nonempty := by
  obtain ⟨j, hj⟩ := b7 W u
  exact ⟨j, mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

def ar {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) : Fin (m + 1) :=
  (bn W u).min' (bk W u)

def ap {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) : Fin (m + 1) :=
  (bn W u).max' (bk W u)

lemma bu {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) :
    a5 (W (ar W u)) u = aa W u := by
  unfold ar; exact (mem_filter.mp (min'_mem (bn W u) (bk W u))).2

lemma bc {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) :
    a5 (W (ap W u)) u = aa W u := by
  unfold ap; exact (mem_filter.mp (max'_mem (bn W u) (bk W u))).2

lemma bh {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) : b9 W u (ar W u) :=
  fun k => by rw [bu]; exact ac W u k

lemma bi {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) : b9 W u (ap W u) :=
  fun k => by rw [bc]; exact ac W u k

lemma cc {m : ℕ} (W : Fin (m + 1) → V2) {u₁ u₂ : V2}
    (hu₁ : 0 < a3 u₁ + u₁.2) (hu₂ : 0 < a3 u₂ + u₂.2) (d : zd u₁ = zd u₂) :
    bn W u₁ = bn W u₂ := by
  have c := am hu₁; have f := am hu₂
  obtain ⟨a1, a2⟩ := ck hu₁; obtain ⟨b1, b2⟩ := ck hu₂
  let r := a3 u₂ / a3 u₁
  have g : 0 < r := div_pos f c
  have a : u₂ = an r u₁ := by
    apply Prod.ext
    · unfold an; dsimp [r]; rw [a1, b1, d]; field_simp [c.ne']
    · unfold an; dsimp [r]; rw [a2, b2, d]; field_simp [c.ne']
  ext j; simp only [bn, mem_filter, Finset.mem_univ, true_and]
  rw [a, aL W g.le]
  have e : a5 (W j) (an r u₁) = r * a5 (W j) u₁ := by unfold a5 an; ring
  rw [e]; exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ g.ne' h⟩

lemma aC {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W)
    {u₁ u₂ : V2} (hu₁ : 0 < a3 u₁ + u₁.2) (hu₂ : 0 < a3 u₂ + u₂.2) (d : zd u₁ ≤ zd u₂) :
    ar W u₁ ≤ ar W u₂ := by
  rcases eq_or_lt_of_le d with a | c
  · unfold ar; simp only [cc W hu₁ hu₂ a, le_rfl]
  · exact bq hW hu₁ hu₂ c (bh W u₁) (bh W u₂)

lemma aD {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W)
    {u₁ u₂ : V2} (hu₁ : 0 < a3 u₁ + u₁.2) (hu₂ : 0 < a3 u₂ + u₂.2) (d : zd u₁ ≤ zd u₂) :
    ap W u₁ ≤ ap W u₂ := by
  rcases eq_or_lt_of_le d with a | c
  · unfold ap; simp only [cc W hu₁ hu₂ a, le_rfl]
  · exact bq hW hu₁ hu₂ c (bi W u₁) (bi W u₂)

lemma ej {m : ℕ} {W : Fin (m + 1) → V2} (hW : ae W) (k : Fin m) :
    b9 W (ak W k) k.castSucc ∧ b9 W (ak W k) k.succ := by
  have a : a5 (W k.succ) (ak W k) = a5 (W k.castSucc) (ak W k) := by
    unfold a5 ak; ring
  have h1 : b9 W (ak W k) k.castSucc := fun j => by
    have f : a5 (W k.castSucc) (ak W k) - a5 (W j) (ak W k) =
        a8 (W k.succ) (W k.castSucc) (W j) := by unfold a5 a8 ai ak; ring
    by_cases e : j < k.castSucc
    · linarith [hW.hDet j k.castSucc k.succ e k.castSucc_lt_succ]
    · by_cases d : j = k.castSucc
      · rw [d]
      · by_cases c : j = k.succ
        · rw [c, a]
        · have g : k.succ < j := by
            have h1' : ¬ j.1 < k.1 := e
            have h2' : j.1 ≠ k.1 := fun h => d (Fin.ext h)
            have h3' : j.1 ≠ k.1 + 1 := fun h => c (Fin.ext h)
            exact Fin.lt_def.mpr (by simp; omega)
          have n : a8 (W k.succ) (W k.castSucc) (W j) = a8 (W j) (W k.succ) (W k.castSucc) := by
            unfold a8 ai; ring
          linarith [hW.hDet k.castSucc k.succ j k.castSucc_lt_succ g]
  exact ⟨h1, fun j => by rw [a]; exact h1 j⟩

lemma cZ {m : ℕ} {P W : Fin (m + 1) → V2} {ι : Fin (m + 1) ≃ Fin (m + 1)}
    (n : af P) (v : ae W) (q : ∀ j, W j = P (ι j)) (hU : be (fun j => ι j))
    {jM : Fin (m + 1)} (t : b9 W (0, 1) jM) (r : ι 0 < ι jM) (p : ι jM < ι (Fin.last m)) :
    let L := (W (Fin.last m)).1
    let P' : Fin (m + 1) → V2 := fun i => aQ (ao (P i.rev)) (L, 0)
    let W' : Fin (m + 1) → V2 := fun j => aQ (ao (W j.rev)) (L, 0)
    let d : Fin (m + 1) ≃ Fin (m + 1) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    let ι' : Fin (m + 1) ≃ Fin (m + 1) := (d.trans ι).trans d
    a6 P' = a6 P ∧ af P' ∧ ae W' ∧
    (∀ j, W' j = P' (ι' j)) ∧ be (fun j => ι' j) ∧
    b9 W' (0, 1) jM.rev ∧ ι' 0 < ι' jM.rev ∧ ι' jM.rev < ι' (Fin.last m) ∧
    (∀ u : V2, ar W' u = (ap W (ao u)).rev ∧ ap W' u = (ar W (ao u)).rev) := by
  intro L P' W' d ι'
  have z : a6 P' = a6 P := by
    dsimp [P']; rw [bU, dI, dY]
  have n' : af P' :=
    bS (L, 0) (dG (bl (fun u => (dE P d u).ge) n))
  have v' : ae W' := by
    refine ⟨v.hm, ?_, ?_, ?_⟩
    · dsimp [W']; rw [Fin.rev_zero]; unfold aQ ao; apply Prod.ext
      · dsimp [L]; ring
      · rw [v.hL.1]; ring
    · dsimp [W']; rw [Fin.rev_last, v.h0]; unfold aQ ao; dsimp [L]; exact ⟨by ring, by linarith [v.hL.2]⟩
    · intro a b c hk hg
      have hd := v.hDet c.rev b.rev a.rev (Fin.rev_lt_rev.mpr hg) (Fin.rev_lt_rev.mpr hk)
      have hh : a8 (W' c) (W' b) (W' a) = a8 (W a.rev) (W b.rev) (W c.rev) := by
        dsimp [W', aQ, ao]; unfold a8 ai; ring
      rw [hh]; exact hd
  have q' : ∀ j, W' j = P' (ι' j) := fun j => by
    dsimp [W', P', ι', d]; rw [Fin.rev_rev, q]
  have hU' : be (fun j => ι' j) := by
    intro i₁ i₂ i₃ i₄ he hl hc ⟨y, hd, x⟩
    dsimp [ι', d] at y hd x
    exact hU i₄.rev i₃.rev i₂.rev i₁.rev (Fin.rev_lt_rev.mpr hc) (Fin.rev_lt_rev.mpr hl) (Fin.rev_lt_rev.mpr he)
      ⟨Fin.rev_lt_rev.mp x, Fin.rev_lt_rev.mp hd, Fin.rev_lt_rev.mp y⟩
  have t' : b9 W' (0, 1) jM.rev := fun k => by
    have := t k.rev; dsimp [W', aQ, ao, a5] at this ⊢; rw [Fin.rev_rev]; linarith
  have r' : ι' 0 < ι' jM.rev := by
    dsimp [ι', d]; rw [Fin.rev_zero, Fin.rev_rev]; exact Fin.rev_lt_rev.mpr p
  have p' : ι' jM.rev < ι' (Fin.last m) := by
    dsimp [ι', d]; rw [Fin.rev_last, Fin.rev_rev]; exact Fin.rev_lt_rev.mpr r
  have ha : ∀ u : V2, ar W' u = (ap W (ao u)).rev ∧ ap W' u = (ar W (ao u)).rev := by
    intro u
    have e : ∀ j : Fin (m + 1), a5 (W' j) u = a5 (W j.rev) (ao u) + L * u.1 := fun j => by
      dsimp [W', aQ, ao, a5]; ring
    have g : aa W' u = aa W (ao u) + L * u.1 := by
      apply le_antisymm
      · rw [aq]; intro j; rw [e]; linarith [ac W (ao u) j.rev]
      · obtain ⟨j, hj⟩ := b7 W (ao u)
        have := ac W' u j.rev; rw [e, Fin.rev_rev, hj] at this; linarith
    have f : ∀ j : Fin (m + 1), j ∈ bn W' u ↔ j.rev ∈ bn W (ao u) := fun j => by
      simp only [bn, mem_filter, Finset.mem_univ, true_and, e, g]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    constructor
    · apply le_antisymm
      · exact min'_le _ _ ((f _).mpr (by rw [Fin.rev_rev]; exact max'_mem _ _))
      · have hm : (ar W' u).rev ∈ bn W (ao u) := (f _).mp (min'_mem _ _)
        have w := Finset.le_max' (bn W (ao u)) _ hm
        exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact w)
    · apply le_antisymm
      · have hm : (ap W' u).rev ∈ bn W (ao u) := (f _).mp (max'_mem _ _)
        have w := min'_le (bn W (ao u)) _ hm
        exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact w)
      · exact Finset.le_max' _ _ ((f _).mpr (by rw [Fin.rev_rev]; exact min'_mem _ _))
  exact ⟨z, n', v', q', hU', t', r', p', ha⟩

lemma bQ {m : ℕ} {P W : Fin (m + 1) → V2} {ι : Fin (m + 1) ≃ Fin (m + 1)}
    (hW : ae W) (gb : ∀ j, W j = P (ι j)) (hU : be (fun j => ι j))
    {jM : Fin (m + 1)} (gi : b9 W (0, 1) jM)
    (ha : ι 0 < ι jM) (hk : ι jM < ι (Fin.last m))
    (g : ι (Fin.last m) < ι (ap W (a7, zm))) :
    ∃ (a : Fin m) (e : ℝ),
      jM ≤ a.castSucc ∧ a.succ ≤ ap W (a7, zm) ∧
      ι 0 < ι a.castSucc ∧ ι a.castSucc < ι (Fin.last m) ∧ ι (Fin.last m) < ι a.succ ∧
      (-(b5 : ℝ) / (ad : ℝ) ≤ e ∧ e ≤ (b5 : ℝ) / (ad : ℝ)) ∧
      a5 (P (ι a.castSucc)) (c0 * ah e - s0 * aj e, s0 * ah e + c0 * aj e) =
        aa P (c0 * ah e - s0 * aj e, s0 * ah e + c0 * aj e) ∧
      a5 (P (ι a.succ)) (c0 * ah e - s0 * aj e, s0 * ah e + c0 * aj e) =
        aa P (c0 * ah e - s0 * aj e, s0 * ah e + c0 * aj e) := by
  let c := ap W (a7, zm)
  have hb : jM ≤ c := by
    have g7 : 0 < a3 (0, 1) + ((0, 1) : V2).2 := a4 (Or.inr zero_lt_one)
    have g3 : 0 < a3 (a7, zm) + ((a7, zm) : V2).2 := a4 (Or.inl (by norm_num [a7, c0, s0]))
    have gr : zd (0, 1) < zd (a7, zm) := by
      have f3 : a3 (0, 1) = 1 := by unfold a3 a0; norm_num
      have gx : a3 (a7, zm) = 1 := by unfold a3 a0; norm_num [a7, zm, c0, s0]
      unfold zd; rw [f3, gx]; norm_num [a7, zm, c0, s0]
    exact bq hW g7 g3 gr gi (bi W (a7, zm))
  have g9 : jM.1 < c.1 := lt_of_le_of_ne hb fun h => by
    have : jM = c := Fin.ext h; rw [this] at hk; exact lt_asymm hk g
  obtain ⟨r, hr, h1, h2⟩ := br (d := c.1 - jM.1)
    (fun r => if hlt : jM.1 + r < m + 1 then ι ⟨jM.1 + r, hlt⟩ < ι (Fin.last m) else False)
    (by rw [dif_pos (by have := jM.2; omega)]; exact hk)
    (by
      rw [dif_pos (by have := c.2; omega)]
      have g5 : (⟨jM.1 + (c.1 - jM.1), by have := c.2; omega⟩ : Fin (m + 1)) = c := Fin.ext (by dsimp; omega)
      rw [g5]; exact not_lt_of_gt g)
  have hs : jM.1 + r < m + 1 := by have := c.2; omega
  have hw : jM.1 + (r + 1) < m + 1 := by have := c.2; omega
  rw [dif_pos hs] at h1; rw [dif_pos hw] at h2
  let a : Fin m := ⟨jM.1 + r, by have := c.2; omega⟩
  have ga : a.castSucc = ⟨jM.1 + r, hs⟩ := rfl
  have hc : a.succ = ⟨jM.1 + (r + 1), hw⟩ := Fin.ext (by simp [a]; omega)
  have gw : ι a.castSucc < ι (Fin.last m) := h1
  have gp : ι (Fin.last m) < ι a.succ := by
    have go : ι (Fin.last m) ≤ ι a.succ := le_of_not_gt (by rw [hc]; exact h2)
    refine lt_of_le_of_ne go fun g5 => ?_
    have g2 : Fin.last m = a.succ := ι.injective g5
    have gm : a.succ.1 ≤ c.1 := by simp [a]; omega
    have g0 : m = a.succ.1 := congrArg Fin.val g2
    have t : c = Fin.last m := Fin.ext (by have := c.2; dsimp [Fin.last]; omega)
    have g' : ι (Fin.last m) < ι c := g
    rw [t] at g'; exact lt_irrefl _ g'
  have f1 : ι 0 < ι a.castSucc := by
    by_cases gz : r = 0
    · have : a.castSucc = jM := Fin.ext (by simp [a, gz])
      rw [this]; exact ha
    · by_contra gj; push Not at gj
      have hg : 0 < jM.1 := by
        by_contra h0; have : jM = 0 := Fin.ext (by change jM.1 = 0; omega); rw [this] at ha; exact lt_irrefl _ ha
      have gd : a.castSucc ≠ 0 := fun h => by
        have := congrArg Fin.val h; simp [a] at this; omega
      have ht : ι a.castSucc < ι 0 := lt_of_le_of_ne gj fun h => gd (ι.injective h)
      have gh : (0 : Fin (m + 1)) < jM := Fin.lt_def.mpr hg
      have f2 : jM < a.castSucc := Fin.lt_def.mpr (by simp [a]; omega)
      have gy : a.castSucc < Fin.last m := Fin.lt_def.mpr (by simp [a]; have := c.2; omega)
      exact hU 0 jM a.castSucc (Fin.last m) gh f2 gy ⟨ha, ht.trans ha, ht.trans (ha.trans hk)⟩
  have hv := bm hW a
  have n := am hv
  let u : V2 := an (1 / a3 (ak W a)) (ak W a)
  have hf : a3 u = 1 := by
    have f8 : a3 (ak W a) ^ 2 = (ak W a).1 ^ 2 + (ak W a).2 ^ 2 := by
      unfold a3; rw [Real.sq_sqrt (by unfold a0; positivity)]; unfold a0; ring
    have h1 : (1 / a3 (ak W a) * (ak W a).1) ^ 2 + (1 / a3 (ak W a) * (ak W a).2) ^ 2 = 1 := by
      field_simp [n.ne']; linarith
    change Real.sqrt ((1 / a3 (ak W a) * (ak W a).1) ^ 2 + (1 / a3 (ak W a) * (ak W a).2) ^ 2) = 1
    rw [h1, Real.sqrt_one]
  have gk : 0 ≤ zd (ak W a) := by
    have g7 : 0 < a3 (0, 1) + ((0, 1) : V2).2 := a4 (Or.inr zero_lt_one)
    have x : jM.1 < m := by have := a.2; simp [a] at *; omega
    have h1 := (bj hW g7 gi).2 x
    have f4 : zd (0, 1) = 0 := by unfold zd; norm_num
    have g4 := (aY hW).monotone (show (⟨jM.1, x⟩ : Fin m) ≤ a by simp [a])
    linarith
  have ho : zd (ak W a) ≤ c0 / s0 := by
    have g3 : 0 < a3 (a7, zm) + ((a7, zm) : V2).2 := a4 (Or.inl (by norm_num [a7, c0, s0]))
    have hd : 0 < c.1 := by omega
    have h1 := (bj hW g3 (bi W (a7, zm))).1 hd
    have f6 : zd (a7, zm) = c0 / s0 := by
      have hn : a3 (a7, zm) = 1 := by unfold a3 a0; norm_num [a7, zm, c0, s0]
      unfold zd; rw [hn]; norm_num [a7, zm, c0, s0]
    have g4 := (aY hW).monotone (show a ≤ ⟨c.1 - 1, by have := c.2; omega⟩ by simp [a]; omega)
    linarith
  set z := zd (ak W a)
  obtain ⟨f0, gn⟩ := ck hv
  have g6 : u.1 = 2 * z / (1 + z ^ 2) := by
    dsimp [u, an]; rw [f0]; field_simp [n.ne']; ring
  have g8 : u.2 = (1 - z ^ 2) / (1 + z ^ 2) := by
    dsimp [u, an]; rw [gn]; field_simp [n.ne']; ring
  have hy : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    have : a3 u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
      unfold a3; rw [Real.sq_sqrt (by unfold a0; positivity)]; unfold a0; ring
    rw [hf] at this; linarith
  let q := c0 * u.1 + s0 * u.2; let w := -s0 * u.1 + c0 * u.2
  have v : q ^ 2 + w ^ 2 = 1 := by
    dsimp [q, w]; linear_combination (u.1 ^ 2 + u.2 ^ 2) * c4 + hy
  have f : 0 < 1 + q := by
    have hp : (0 : ℝ) < 1 + z ^ 2 := by positivity
    have gl : 0 ≤ u.1 := by rw [g6]; positivity
    have gc : 0 < u.2 := by
      rw [g8]; apply div_pos _ hp
      have : c0 / s0 < 1 := by norm_num [c0, s0]
      nlinarith
    have hu : 0 < c0 := by norm_num [c0]
    have hx : 0 < s0 := by norm_num [s0]
    dsimp [q]; nlinarith
  let e := w / (1 + q)
  have hq : -(b5 : ℝ) / (ad : ℝ) ≤ e := by
    have hT : (b5 : ℝ) / (ad : ℝ) = 9 / 71 := by norm_num [b5, ad]
    rw [neg_div, hT]; dsimp [e]; rw [le_div_iff₀ f]
    have hp : (0 : ℝ) < 1 + z ^ 2 := by positivity
    have g1 : w + 9 / 71 * (1 + q) =
        (1 / (1 + s0)) * (2 * (c0 - s0 * z) * (1 + s0 + c0 * z)) / (1 + z ^ 2) := by
      dsimp [q, w]; rw [g6, g8]
      have hz : (1 + s0 : ℝ) ≠ 0 := by norm_num [s0]
      field_simp [hp.ne', hz]; norm_num [c0, s0]; ring
    have gf : 0 ≤ 2 * (c0 - s0 * z) * (1 + s0 + c0 * z) := by
      have hx : (0 : ℝ) < s0 := by norm_num [s0]
      have hu : (0 : ℝ) < c0 := by norm_num [c0]
      have h1 : s0 * z ≤ c0 := by rwa [le_div_iff₀ hx, mul_comm] at ho
      have h2 : 0 ≤ 1 + s0 + c0 * z := by nlinarith
      nlinarith
    have gq : (0 : ℝ) < 1 + s0 := by norm_num [s0]
    have : 0 ≤ w + 9 / 71 * (1 + q) := by rw [g1]; positivity
    linarith
  have hl : e ≤ (b5 : ℝ) / (ad : ℝ) := by
    have hT : (b5 : ℝ) / (ad : ℝ) = 9 / 71 := by norm_num [b5, ad]
    rw [hT]; dsimp [e]; rw [div_le_iff₀ f]
    have hp : (0 : ℝ) < 1 + z ^ 2 := by positivity
    have g1 : 9 / 71 * (1 + q) - w =
        (1 / (1 + s0)) * (2 * z * (1 + s0 + c0 * z)) / (1 + z ^ 2) := by
      dsimp [q, w]; rw [g6, g8]
      have hz : (1 + s0 : ℝ) ≠ 0 := by norm_num [s0]
      field_simp [hp.ne', hz]; norm_num [c0, s0]; ring
    have hu : (0 : ℝ) < c0 := by norm_num [c0]
    have gq : (0 : ℝ) < 1 + s0 := by norm_num [s0]
    have : 0 ≤ 9 / 71 * (1 + q) - w := by rw [g1]; positivity
    linarith
  have y : ah e = q := by
    unfold ah; dsimp [e]
    have h1 : (0 : ℝ) < 1 + (w / (1 + q)) ^ 2 := by positivity
    field_simp [f.ne', h1.ne']; linear_combination -(1 + q) * v
  have he : aj e = w := by
    unfold aj; dsimp [e]
    have h1 : (0 : ℝ) < 1 + (w / (1 + q)) ^ 2 := by positivity
    field_simp [f.ne', h1.ne']; linear_combination -w * v
  have hh : (c0 * ah e - s0 * aj e, s0 * ah e + c0 * aj e) = u := by
    rw [y, he]; dsimp [q, w]
    apply Prod.ext
    · linear_combination u.1 * c4
    · linear_combination u.2 * c4
  obtain ⟨gu, gv⟩ := ej hW a
  have p : ∀ j : Fin (m + 1), b9 W (ak W a) j → a5 (P (ι j)) u = aa P u := fun j hj => by
    rw [← gb j, aN gb]
    have h1 : a5 (W j) u = (1 / a3 (ak W a)) * a5 (W j) (ak W a) := by
      dsimp [u, an, a5]; ring
    have h2 : aa W u = (1 / a3 (ak W a)) * aa W (ak W a) :=
      aL W (by positivity) (ak W a)
    have h3 : a5 (W j) (ak W a) = aa W (ak W a) :=
      le_antisymm (ac W _ j) ((aq W _ _).mpr hj)
    rw [h1, h2, h3]
  refine ⟨a, e, Fin.le_def.mpr (by dsimp [a]; omega), Fin.le_def.mpr (by dsimp [a]; omega),
    f1, gw, gp, ⟨hq, hl⟩, ?_, ?_⟩
  · rw [hh]; exact p a.castSucc gu
  · rw [hh]; exact p a.succ gv

lemma eb {m : ℕ} {P W : Fin (m + 1) → V2} {ι : Fin (m + 1) ≃ Fin (m + 1)}
    (h : af P) (hW : ae W) (g : ∀ j, W j = P (ι j)) (hU : be (fun j => ι j))
    (t : ι 0 ≤ ι (ar W (-a7, zm))) (w : ι (ar W (-a7, zm)) < ι (Fin.last m))
    (u : ι 0 < ι (ap W (a7, zm))) (q : ι (ap W (a7, zm)) ≤ ι (Fin.last m)) :
    aR ≤ a6 P := by
  have a : ∀ k : Fin 12, 1 ≤ k.1 → k.1 ≤ 10 → 0 < a3 (ab k) + (ab k).2 := by
    intro ⟨k, hk⟩ x y; apply a4; left
    interval_cases k <;> (unfold ab ag; norm_num)
  have c : ∀ k : Fin 9, zd (ab ⟨k.1 + 1, by omega⟩) < zd (ab ⟨k.1 + 2, by omega⟩) := by
    intro ⟨k, hk⟩
    have d : ∀ j : Fin 12, 1 ≤ j.1 → j.1 ≤ 10 →
        a3 (ab j) =
        match j.1 with
        | 1 => 1 / 12 | 2 => 2 * c0 | 3 => (1 / 12) * (2 * c0) | 4 => 1 / 12
        | 5 => 1 | 6 => 1 | 7 => 1 / 12 | 8 => (1 / 12) * (2 * c0)
        | 9 => 2 * c0 | _ => 1 / 12 := by
      intro ⟨j, hj⟩ z ha
      interval_cases j <;> (unfold a3 a0 ab ag; norm_num [c0])
    interval_cases k <;>
      (unfold zd; rw [d ⟨_, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        d ⟨_, by omega⟩ (by dsimp; omega) (by dsimp; omega)];
       unfold ab ag; norm_num [c0])
  let κ : Fin 12 → Fin (m + 1) := fun k =>
    if k.1 = 0 then 0
    else if k.1 = 11 then Fin.last m
    else if k.1 ≤ 5 then ar W (ab k)
    else ap W (ab k)
  have e : ∀ k : Fin 11, κ k.castSucc ≤ κ k.succ := by
    intro k; fin_cases k
    · exact Fin.zero_le _
    · exact aC hW (a 1 (by omega) (by omega)) (a 2 (by omega) (by omega)) (c 0).le
    · exact aC hW (a 2 (by omega) (by omega)) (a 3 (by omega) (by omega)) (c 1).le
    · exact aC hW (a 3 (by omega) (by omega)) (a 4 (by omega) (by omega)) (c 2).le
    · exact aC hW (a 4 (by omega) (by omega)) (a 5 (by omega) (by omega)) (c 3).le
    · exact bq hW (a 5 (by omega) (by omega)) (a 6 (by omega) (by omega)) (c 4)
        (bh W _) (bi W _)
    · exact aD hW (a 6 (by omega) (by omega)) (a 7 (by omega) (by omega)) (c 5).le
    · exact aD hW (a 7 (by omega) (by omega)) (a 8 (by omega) (by omega)) (c 6).le
    · exact aD hW (a 8 (by omega) (by omega)) (a 9 (by omega) (by omega)) (c 7).le
    · exact aD hW (a 9 (by omega) (by omega)) (a 10 (by omega) (by omega)) (c 8).le
    · exact Fin.le_last _
  have hκ_mono : Monotone κ := Fin.monotone_iff_le_succ.mpr e
  have p : ab 5 = (-a7, zm) := by apply Prod.ext <;> (unfold ab ag; norm_num [a7, zm, c0, s0])
  have n : ab 6 = (a7, zm) := by apply Prod.ext <;> (unfold ab ag; norm_num [a7, zm, c0, s0])
  have r : ab 0 = (0, -1) := by apply Prod.ext <;> (unfold ab ag; norm_num)
  have f : ab 11 = (0, -1) := by apply Prod.ext <;> (unfold ab ag; norm_num)
  apply d8 P h (fun k => ι (κ k)) (cU hU hκ_mono)
  · dsimp [κ]; rw [p]; exact t
  · dsimp [κ]; rw [p]; exact w
  · dsimp [κ]; rw [n]; exact u
  · dsimp [κ]; rw [n]; exact q
  · intro k; rw [← g (κ k), aN g]
    dsimp [κ]; split_ifs with h0 v h5
    · rw [show k = 0 from Fin.ext h0, r]; exact cX hW
    · rw [show k = 11 from Fin.ext v, f]; exact cY hW
    · exact bu W (ab k)
    · exact bc W (ab k)

lemma cd {t : ℝ} (hf : -(b5 : ℝ) / (ad : ℝ) ≤ t) (ha : t ≤ (b5 : ℝ) / (ad : ℝ)) :
    let C := ah t; let S := aj t
    (0 < a3 (-C, -S) + (-C, -S).2 ∧ zd (-s0, -c0) ≤ zd (-C, -S) ∧ zd (-C, -S) ≤ zd (-s0, c0)) ∧
    (0 < a3 (C, -S) + (C, -S).2 ∧ zd (s0, c0) ≤ zd (C, -S) ∧ zd (C, -S) ≤ zd (s0, -c0)) ∧
    ((0 < a3 (c0 * C + s0 * S, -s0 * C + c0 * S) + (c0 * C + s0 * S, -s0 * C + c0 * S).2 ∧
      zd (a7, -zm) ≤ zd (c0 * C + s0 * S, -s0 * C + c0 * S)) ∨
      (c0 * C + s0 * S, -s0 * C + c0 * S) = (0, -1)) ∧
    ((0 < a3 (-c0 * C - s0 * S, -s0 * C + c0 * S) + (-c0 * C - s0 * S, -s0 * C + c0 * S).2 ∧
      zd (-c0 * C - s0 * S, -s0 * C + c0 * S) ≤ zd (-a7, -zm)) ∨
      (-c0 * C - s0 * S, -s0 * C + c0 * S) = (0, -1)) := by
  intro C S
  have hT : (b5 : ℝ) / (ad : ℝ) = 9 / 71 := by norm_num [b5, ad]
  rw [neg_div, hT] at hf; rw [hT] at ha
  have n : C ^ 2 + S ^ 2 = 1 := dC t
  have u : s0 ≤ C := by
    dsimp [C, ah]; rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    have : t ^ 2 ≤ (9 / 71 : ℝ) ^ 2 := by nlinarith
    norm_num [s0] at *; nlinarith
  have z : 0 < C := lt_of_lt_of_le (by norm_num [s0]) u
  have hq : 0 < 1 - S := by
    have : S ^ 2 < 1 := by nlinarith
    nlinarith
  have e : a3 (-C, -S) = 1 := by unfold a3 a0; rw [show (-C) ^ 2 + (-S) ^ 2 = 1 by linarith, Real.sqrt_one]
  have f : a3 (C, -S) = 1 := by unfold a3 a0; rw [show C ^ 2 + (-S) ^ 2 = 1 by linarith, Real.sqrt_one]
  have p : a3 (c0 * C + s0 * S, -s0 * C + c0 * S) = 1 := by
    unfold a3 a0
    have : (c0 * C + s0 * S) ^ 2 + (-s0 * C + c0 * S) ^ 2 = 1 := by
      linear_combination (C ^ 2 + S ^ 2) * c4 + n
    rw [this, Real.sqrt_one]
  have q : a3 (-c0 * C - s0 * S, -s0 * C + c0 * S) = 1 := by
    unfold a3 a0
    have : (-c0 * C - s0 * S) ^ 2 + (-s0 * C + c0 * S) ^ 2 = 1 := by
      linear_combination (C ^ 2 + S ^ 2) * c4 + n
    rw [this, Real.sqrt_one]
  have hg : zd (-s0, -c0) = -40 / 31 := by
    have g : a3 (-s0, -c0) = 1 := by unfold a3 a0; norm_num [s0, c0]
    unfold zd; rw [g]; norm_num [s0, c0]
  have hd : zd (-s0, c0) = -31 / 40 := by
    have g : a3 (-s0, c0) = 1 := by unfold a3 a0; norm_num [s0, c0]
    unfold zd; rw [g]; norm_num [s0, c0]
  have he : zd (s0, c0) = 31 / 40 := by
    have g : a3 (s0, c0) = 1 := by unfold a3 a0; norm_num [s0, c0]
    unfold zd; rw [g]; norm_num [s0, c0]
  have hh : zd (s0, -c0) = 40 / 31 := by
    have g : a3 (s0, -c0) = 1 := by unfold a3 a0; norm_num [s0, c0]
    unfold zd; rw [g]; norm_num [s0, c0]
  have hk : zd (a7, -zm) = s0 / c0 := by
    have g : a3 (a7, -zm) = 1 := by unfold a3 a0; norm_num [a7, zm, s0, c0]
    unfold zd; rw [g]; norm_num [a7, zm, s0, c0]
  have hb : zd (-a7, -zm) = -s0 / c0 := by
    have g : a3 (-a7, -zm) = 1 := by unfold a3 a0; norm_num [a7, zm, s0, c0]
    unfold zd; rw [g]; norm_num [a7, zm, s0, c0]
  have a : zd (-C, -S) = -(1 + t) / (1 - t) ∧ zd (C, -S) = (1 + t) / (1 - t) := by
    have w : (0 : ℝ) < 1 - t := by linarith
    have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have d : 1 + -S = (1 - t) ^ 2 / (1 + t ^ 2) := by
      dsimp [S, aj]; field_simp [hp.ne']; ring
    constructor
    · unfold zd; rw [e]; dsimp; rw [d]; dsimp [C, ah]; field_simp [w.ne', hp.ne']; ring
    · unfold zd; rw [f]; dsimp; rw [d]; dsimp [C, ah]; field_simp [w.ne', hp.ne']; ring
  refine ⟨⟨by rw [e]; dsimp; linarith, ?_, ?_⟩, ⟨by rw [f]; dsimp; linarith, ?_, ?_⟩, ?_, ?_⟩
  · rw [hg, a.1]; rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - t)]; linarith
  · rw [hd, a.1]; rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - t)]; linarith
  · rw [he, a.2]; rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - t)]; linarith
  · rw [hh, a.2]; rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - t)]; linarith
  · by_cases c : c0 * C + s0 * S = 0
    · right; apply Prod.ext
      · exact c
      · have h1 : (-s0 * C + c0 * S) ^ 2 = 1 := by
          have : (c0 * C + s0 * S) ^ 2 + (-s0 * C + c0 * S) ^ 2 = 1 := by
            linear_combination (C ^ 2 + S ^ 2) * c4 + n
          rw [c] at this; linarith
        have x : -s0 * C + c0 * S < 0 := by
          have hl : (0 : ℝ) < s0 := by norm_num [s0]
          have y : s0 * (-s0 * C + c0 * S) = -C := by linear_combination c0 * c - C * c4
          nlinarith
        have j : (-s0 * C + c0 * S - 1) * (-s0 * C + c0 * S + 1) = 0 := by linarith
        rcases mul_eq_zero.mp j with h | h <;> linarith
    · left
      have m := a4 (v := (c0 * C + s0 * S, -s0 * C + c0 * S)) (Or.inl c)
      refine ⟨m, ?_⟩
      rw [hk]; unfold zd; rw [p]; dsimp
      rw [p] at m; dsimp at m
      have r : (0 : ℝ) < c0 := by norm_num [c0]
      rw [div_le_div_iff₀ r m]
      have hj : s0 * (1 + (-s0 * C + c0 * S)) - c0 * (c0 * C + s0 * S) = s0 - (s0 ^ 2 + c0 ^ 2) * C := by ring
      have : s0 ^ 2 + c0 ^ 2 = 1 := by linarith [c4]
      nlinarith
  · by_cases c : -c0 * C - s0 * S = 0
    · right; apply Prod.ext
      · exact c
      · have h1 : (-s0 * C + c0 * S) ^ 2 = 1 := by
          have : (-c0 * C - s0 * S) ^ 2 + (-s0 * C + c0 * S) ^ 2 = 1 := by
            linear_combination (C ^ 2 + S ^ 2) * c4 + n
          rw [c] at this; linarith
        have x : -s0 * C + c0 * S < 0 := by
          have hl : (0 : ℝ) < s0 := by norm_num [s0]
          have y : s0 * (-s0 * C + c0 * S) = -C := by linear_combination -c0 * c - C * c4
          nlinarith
        have j : (-s0 * C + c0 * S - 1) * (-s0 * C + c0 * S + 1) = 0 := by linarith
        rcases mul_eq_zero.mp j with h | h <;> linarith
    · left
      have m := a4 (v := (-c0 * C - s0 * S, -s0 * C + c0 * S)) (Or.inl c)
      refine ⟨m, ?_⟩
      rw [hb]; unfold zd; rw [q]; dsimp
      rw [q] at m; dsimp at m
      have r : (0 : ℝ) < c0 := by norm_num [c0]
      rw [div_le_div_iff₀ m r]
      have hj : (-c0 * C - s0 * S) * c0 - (-s0) * (1 + (-s0 * C + c0 * S)) = s0 - (s0 ^ 2 + c0 ^ 2) * C := by ring
      have : s0 ^ 2 + c0 ^ 2 = 1 := by linarith [c4]
      nlinarith

lemma de :
    (0 < a3 (-a7, -zm) + ((-a7, -zm) : V2).2 ∧
     0 < a3 (-s0, -c0) + ((-s0, -c0) : V2).2 ∧
     0 < a3 (-s0, c0) + ((-s0, c0) : V2).2 ∧
     0 < a3 (-a7, zm) + ((-a7, zm) : V2).2 ∧
     0 < a3 (0, 1) + ((0, 1) : V2).2 ∧
     0 < a3 (a7, zm) + ((a7, zm) : V2).2 ∧
     0 < a3 (s0, c0) + ((s0, c0) : V2).2 ∧
     0 < a3 (s0, -c0) + ((s0, -c0) : V2).2 ∧
     0 < a3 (a7, -zm) + ((a7, -zm) : V2).2) ∧
    (zd (-a7, -zm) < zd (-s0, -c0) ∧ zd (-s0, c0) < zd (-a7, zm) ∧ zd (-a7, zm) < zd (0, 1) ∧
     zd (a7, zm) < zd (s0, c0) ∧ zd (s0, c0) < zd (s0, -c0) ∧ zd (s0, -c0) < zd (a7, -zm)) := by
  refine ⟨⟨a4 (Or.inl (by norm_num [a7, c0, s0])),
    a4 (Or.inl (by norm_num [s0])),
    a4 (Or.inl (by norm_num [s0])),
    a4 (Or.inl (by norm_num [a7, c0, s0])),
    a4 (Or.inr zero_lt_one),
    a4 (Or.inl (by norm_num [a7, c0, s0])),
    a4 (Or.inl (by norm_num [s0])),
    a4 (Or.inl (by norm_num [s0])),
    a4 (Or.inl (by norm_num [a7, c0, s0]))⟩, ?_⟩
  have n1 : a3 (-a7, -zm) = 1 := by unfold a3 a0; norm_num [a7, zm, c0, s0]
  have n2 : a3 (-s0, -c0) = 1 := by unfold a3 a0; norm_num [c0, s0]
  have a : a3 (-s0, c0) = 1 := by unfold a3 a0; norm_num [c0, s0]
  have e : a3 (-a7, zm) = 1 := by unfold a3 a0; norm_num [a7, zm, c0, s0]
  have d : a3 (0, 1) = 1 := by unfold a3 a0; norm_num
  have g : a3 (a7, zm) = 1 := by unfold a3 a0; norm_num [a7, zm, c0, s0]
  have h : a3 (s0, c0) = 1 := by unfold a3 a0; norm_num [c0, s0]
  have c : a3 (s0, -c0) = 1 := by unfold a3 a0; norm_num [c0, s0]
  have f : a3 (a7, -zm) = 1 := by unfold a3 a0; norm_num [a7, zm, c0, s0]
  unfold zd; rw [n1, n2, a, e, d, g, h, c, f]; norm_num [a7, zm, c0, s0]

lemma dF {m : ℕ} {P W : Fin (m + 1) → V2} {ι : Fin (m + 1) ≃ Fin (m + 1)}
    (hf : af P) (hW : ae W) (c : ∀ j, W j = P (ι j)) (hU : be (fun j => ι j))
    {jM : Fin (m + 1)} (z : b9 W (0, 1) jM) (he : ι 0 < ι jM) (hc : ι jM < ι (Fin.last m))
    (hp : ι 0 ≤ ι (ar W (-a7, zm)))
    (hd : ι (Fin.last m) < ι (ap W (a7, zm))) :
    aR ≤ a6 P := by
  obtain ⟨kR, tR, g, f, hu, ht, hq, ⟨hk, hb⟩, ha, v⟩ :=
    bQ hW c hU z he hc hd
  obtain ⟨⟨r, x, t⟩, _, e, _⟩ := cd hk hb
  obtain ⟨⟨hs, hg, hn, hh, hr, ho, q, n, p⟩, a⟩ := de
  have h : a5 (P (ι 0)) (0, -1) = aa P (0, -1) := by
    rw [← c 0, aN c]; exact cX hW
  have d : a5 (P (ι (Fin.last m))) (0, -1) = aa P (0, -1) := by
    rw [← c (Fin.last m), aN c]; exact cY hW
  have ⟨k13, hk12_le_13, hatt13⟩ : ∃ k13 : Fin (m + 1),
      ap W (a7, -zm) ≤ k13 ∧ a5 (P (ι k13)) (cb tR 13) = aa P (cb tR 13) := by
    rcases e with ⟨hl, w⟩ | u
    · refine ⟨ap W (cb tR 13), aD hW p hl w, ?_⟩
      rw [← c, aN c]; exact bc W _
    · refine ⟨Fin.last m, Fin.le_last _, ?_⟩
      dsimp only [cb]; rw [u]; exact d
  let κ : Fin 15 → Fin (m + 1) := fun j =>
    match j.1 with
    | 0 => 0
    | 1 => ar W (cb tR 1) | 2 => ar W (cb tR 2) | 3 => ar W (cb tR 3)
    | 4 => ar W (cb tR 4) | 5 => ar W (cb tR 5)
    | 6 => jM | 7 => kR.castSucc | 8 => kR.succ
    | 9 => ap W (cb tR 9) | 10 => ap W (cb tR 10)
    | 11 => ap W (cb tR 11) | 12 => ap W (cb tR 12)
    | 13 => k13 | _ => Fin.last m
  have y : ∀ k : Fin 14, κ k.castSucc ≤ κ k.succ := by
    intro k; fin_cases k
    · exact Fin.zero_le _
    · exact aC hW hs hg a.1.le
    · exact aC hW hg r x
    · exact aC hW r hn t
    · exact aC hW hn hh a.2.1.le
    · exact bq hW hh hr a.2.2.1 (bh W _) z
    · exact g
    · exact Fin.castSucc_le_succ kR
    · exact f
    · exact aD hW ho q a.2.2.2.1.le
    · exact aD hW q n a.2.2.2.2.1.le
    · exact aD hW n p a.2.2.2.2.2.le
    · exact hk12_le_13
    · exact Fin.le_last _
  have hκ_mono : Monotone κ := Fin.monotone_iff_le_succ.mpr y
  have hj : ∀ k : Fin 15, a5 (P (ι (κ k))) (cb tR k) = aa P (cb tR k) := by
    intro k; fin_cases k <;> first
      | exact h | exact d | exact ha | exact v | exact hatt13
      | (rw [← c, aN c]; exact bu W _)
      | (rw [← c, aN c]; exact bc W _)
      | (rw [← c, aN c]; exact le_antisymm (ac W _ jM) ((aq W _ _).mpr z))
  exact ee P hf (-b5) b5 et ek (by norm_num [b5, ad]) (by norm_num [b5, ad])
    tR (by push_cast; exact hk) hb (fun k => ι (κ k)) (cU hU hκ_mono)
    hp he hc hu ht hq hj

lemma ce {m : ℕ} {P W : Fin (m + 1) → V2} {ι : Fin (m + 1) ≃ Fin (m + 1)}
    (hp : af P) (hW : ae W) (a : ∀ j, W j = P (ι j)) (hU : be (fun j => ι j))
    {jM : Fin (m + 1)} (g4 : b9 W (0, 1) jM) (hw : ι 0 < ι jM) (hv : ι jM < ι (Fin.last m))
    {kR kL : Fin m} {tR tL : ℝ} (g2 : tR ≤ tL)
    (n : jM ≤ kR.castSucc) (h : kR.succ ≤ ap W (a7, zm))
    (g5 : ι 0 < ι kR.castSucc) (g3 : ι kR.castSucc < ι (Fin.last m)) (hy : ι (Fin.last m) < ι kR.succ)
    (y : -(b5 : ℝ) / (ad : ℝ) ≤ tR ∧ tR ≤ (b5 : ℝ) / (ad : ℝ))
    (x : a5 (P (ι kR.castSucc)) (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR) =
      aa P (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR))
    (t : a5 (P (ι kR.succ)) (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR) =
      aa P (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR))
    (f : ar W (-a7, zm) ≤ kL.castSucc) (q : kL.succ ≤ jM)
    (g0 : ι kL.castSucc < ι 0) (hx : ι 0 < ι kL.succ)
    (u : -(b5 : ℝ) / (ad : ℝ) ≤ tL ∧ tL ≤ (b5 : ℝ) / (ad : ℝ))
    (hj : a5 (P (ι kL.castSucc)) (-c0 * ah tL + s0 * aj tL, s0 * ah tL + c0 * aj tL) =
      aa P (-c0 * ah tL + s0 * aj tL, s0 * ah tL + c0 * aj tL))
    (he : a5 (P (ι kL.succ)) (-c0 * ah tL + s0 * aj tL, s0 * ah tL + c0 * aj tL) =
      aa P (-c0 * ah tL + s0 * aj tL, s0 * ah tL + c0 * aj tL)) :
    aR ≤ a6 P := by
  obtain ⟨⟨z, hh, hd⟩, _, g, _⟩ := cd y.1 y.2
  obtain ⟨_, ⟨r, w, v⟩, _, p⟩ := cd u.1 u.2
  obtain ⟨⟨hs, hn, ht, hz, _, hq, hc, ha, hb⟩, c⟩ := de
  have e : a5 (P (ι 0)) (0, -1) = aa P (0, -1) := by
    rw [← a 0, aN a]; exact cX hW
  have d : a5 (P (ι (Fin.last m))) (0, -1) = aa P (0, -1) := by
    rw [← a (Fin.last m), aN a]; exact cY hW
  have ⟨k1, hk1_le_2, hatt1⟩ : ∃ k1 : Fin (m + 1),
      k1 ≤ ar W (-a7, -zm) ∧ a5 (P (ι k1)) (bv tR tL 1) = aa P (bv tR tL 1) := by
    rcases p with ⟨g1, hl⟩ | hr
    · refine ⟨ar W (bv tR tL 1), aC hW g1 hs hl, ?_⟩
      rw [← a, aN a]; exact bu W _
    · refine ⟨0, Fin.zero_le _, ?_⟩
      dsimp only [bv]; rw [hr]; exact e
  have ⟨k17, hk16_le_17, hatt17⟩ : ∃ k17 : Fin (m + 1),
      ap W (a7, -zm) ≤ k17 ∧ a5 (P (ι k17)) (bv tR tL 17) = aa P (bv tR tL 17) := by
    rcases g with ⟨ho, hf⟩ | hk
    · refine ⟨ap W (bv tR tL 17), aD hW hb ho hf, ?_⟩
      rw [← a, aN a]; exact bc W _
    · refine ⟨Fin.last m, Fin.le_last _, ?_⟩
      dsimp only [bv]; rw [hk]; exact d
  let κ : Fin 19 → Fin (m + 1) := fun j =>
    match j.1 with
    | 0 => 0 | 1 => k1
    | 2 => ar W (bv tR tL 2) | 3 => ar W (bv tR tL 3) | 4 => ar W (bv tR tL 4)
    | 5 => ar W (bv tR tL 5) | 6 => ar W (bv tR tL 6)
    | 7 => kL.castSucc | 8 => kL.succ | 9 => jM | 10 => kR.castSucc | 11 => kR.succ
    | 12 => ap W (bv tR tL 12) | 13 => ap W (bv tR tL 13) | 14 => ap W (bv tR tL 14)
    | 15 => ap W (bv tR tL 15) | 16 => ap W (bv tR tL 16)
    | 17 => k17 | _ => Fin.last m
  have hg : ∀ k : Fin 18, κ k.castSucc ≤ κ k.succ := by
    intro k; fin_cases k
    · exact Fin.zero_le _
    · exact hk1_le_2
    · exact aC hW hs hn c.1.le
    · exact aC hW hn z hh
    · exact aC hW z ht hd
    · exact aC hW ht hz c.2.1.le
    · exact f
    · exact Fin.castSucc_le_succ kL
    · exact q
    · exact n
    · exact Fin.castSucc_le_succ kR
    · exact h
    · exact aD hW hq hc c.2.2.2.1.le
    · exact aD hW hc r w
    · exact aD hW r ha v
    · exact aD hW ha hb c.2.2.2.2.2.le
    · exact hk16_le_17
    · exact Fin.le_last _
  have hκ_mono : Monotone κ := Fin.monotone_iff_le_succ.mpr hg
  have hu : ∀ k : Fin 19, a5 (P (ι (κ k))) (bv tR tL k) = aa P (bv tR tL k) := by
    intro k; fin_cases k <;> first
      | exact e | exact d | exact hatt1 | exact hj | exact he
      | exact x | exact t | exact hatt17
      | (rw [← a, aN a]; exact bu W _)
      | (rw [← a, aN a]; exact bc W _)
      | (rw [← a, aN a]; exact le_antisymm (ac W _ jM) ((aq W _ _).mpr g4))
  exact ef P hp (-b5) b5 (-b5) b5 eu el
    (by norm_num [b5, ad]) (by norm_num [b5, ad]) (by norm_num [b5, ad]) (by norm_num [b5, ad])
    le_rfl (by norm_num [b5]) tR tL g2
    (by push_cast; exact y.1) y.2 (by push_cast; exact u.1) u.2 (Or.inl rfl)
    (fun k => ι (κ k)) (cU hU hκ_mono) g0 hx hw hv g5 g3 hy hu

lemma ex {m : ℕ} {P W : Fin (m + 1) → V2} {ι : Fin (m + 1) ≃ Fin (m + 1)}
    (d : af P) (hW : ae W) (p : ∀ j, W j = P (ι j)) (hU : be (fun j => ι j))
    {jM : Fin (m + 1)} (hx : ∀ j, (W j).2 ≤ (W jM).2) (w : ι 0 < ι jM) (r : ι jM < ι (Fin.last m)) :
    aR ≤ a6 P := by
  by_contra v; push Not at v
  have hd : b9 W (0, 1) jM := fun k => by unfold a5; linarith [hx k]
  let jL := ar W (-a7, zm)
  let jR := ap W (a7, zm)
  have y : ∀ {P0 W0 : Fin (m + 1) → V2} {ι0 : Fin (m + 1) ≃ Fin (m + 1)},
      af P0 → a6 P0 < aR → ae W0 → (∀ j, W0 j = P0 (ι0 j)) →
      ∀ {hg : Fin (m + 1)}, (∀ j, (W0 j).2 ≤ (W0 hg).2) → ι0 0 < ι0 hg → ι0 hg < ι0 (Fin.last m) →
      ι0 (ar W0 (-a7, zm)) < ι0 (Fin.last m) := by
    intro P0 W0 ι0 gu gn g2 q hg gi gj gf
    let jB := ar W0 (-a7, zm)
    let sh : ℝ := A0 * (W0 jB).2 - (W0 jB).1
    let Ps : Fin (m + 1) → V2 := fun i => aQ (P0 i) (sh, 0)
    have ht : a6 Ps = a6 P0 := bU P0 (sh, 0)
    have hw : af Ps := bS (sh, 0) gu
    have gc : (0 : ℝ) < a7 := by norm_num [a7, c0, s0]
    have ga : zm = A0 * a7 := by norm_num [A0, zm, a7, c0, s0]
    have g6 : ∀ i, A0 * (Ps i).2 ≤ (Ps i).1 := fun i => by
      have g := bh W0 (-a7, zm) (ι0.symm i)
      rw [q, ι0.apply_symm_apply] at g
      dsimp [Ps, aQ, sh]; unfold a5 at g; dsimp at g
      change (P0 i).1 * -a7 + (P0 i).2 * zm ≤ (W0 jB).1 * -a7 + (W0 jB).2 * zm at g
      rw [ga] at g; nlinarith
    have gp : ∀ i, 0 ≤ (Ps i).2 ∧ (Ps i).2 ≤ (W0 hg).2 := fun i => by
      dsimp [Ps, aQ]
      have h1 := g2.y_nonneg (ι0.symm i); have h2 := gi (ι0.symm i)
      rw [q, ι0.apply_symm_apply] at h1 h2; exact ⟨by linarith, by linarith⟩
    exact ew Ps (W0 hg).2 hw (by rw [ht]; exact gn) gp g6
      (ι0 0) (ι0 hg) (ι0 (Fin.last m)) (ι0 jB) gj gf
      (by dsimp [Ps, aQ]; rw [← q 0, g2.h0]; ring)
      (by dsimp [Ps, aQ]; rw [← q (Fin.last m), g2.hL.1]; ring)
      (by dsimp [Ps, aQ]; rw [← q 0, ← q (Fin.last m), g2.h0]; linarith [g2.hL.2])
      (by dsimp [Ps, aQ]; rw [← q hg]; ring)
      (by dsimp [Ps, aQ, sh]; rw [← q jB]; ring)
  have gs : ι jL < ι (Fin.last m) := y d v hW p hx w r
  let L := (W (Fin.last m)).1
  let P' : Fin (m + 1) → V2 := fun i => aQ (ao (P i.rev)) (L, 0)
  let W' : Fin (m + 1) → V2 := fun j => aQ (ao (W j.rev)) (L, 0)
  let c : Fin (m + 1) ≃ Fin (m + 1) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let ι' : Fin (m + 1) ≃ Fin (m + 1) := (c.trans ι).trans c
  obtain ⟨hr', d', hW', p', hU', hd', w', r', g'⟩ :=
    cZ d hW p hU hd w r
  change a6 P' = a6 P at hr'
  change af P' at d'
  change ae W' at hW'
  change ∀ j, W' j = P' (ι' j) at p'
  change be (fun j => ι' j) at hU'
  change b9 W' (0, 1) jM.rev at hd'
  change ι' 0 < ι' jM.rev at w'
  change ι' jM.rev < ι' (Fin.last m) at r'
  change ∀ u : V2, ar W' u = (ap W (ao u)).rev ∧ ap W' u = (ar W (ao u)).rev at g'
  have hy : ar W' (-a7, zm) = jR.rev := by
    have h1 : ao (-a7, zm) = (a7, zm) := by unfold ao; apply Prod.ext <;> ring
    simpa [jR, h1] using (g' (-a7, zm)).1
  have hu : ap W' (a7, zm) = jL.rev := by
    have h1 : ao (a7, zm) = (-a7, zm) := by unfold ao; apply Prod.ext <;> ring
    simpa [jL, h1] using (g' (a7, zm)).2
  have g3 : ∀ j, (W' j).2 ≤ (W' jM.rev).2 := fun j => by
    have := hd' j; unfold a5 at this; linarith
  have go : ι 0 < ι jR := by
    have h1 := y d' (by rw [hr']; exact v) hW' p' g3 w' r'
    rw [hy] at h1
    dsimp [ι', c] at h1; rw [Fin.rev_rev, Fin.rev_last] at h1
    exact Fin.rev_lt_rev.mp h1
  have gv : aR ≤ a6 P := by
    by_cases hl : ι 0 ≤ ι jL
    · by_cases hk : ι jR ≤ ι (Fin.last m)
      · exact eb d hW p hU hl gs go hk
      · push Not at hk
        exact dF d hW p hU hd w r hl hk
    · push Not at hl
      by_cases hk : ι jR ≤ ι (Fin.last m)
      · rw [← hr']
        have hl' : ι' 0 ≤ ι' (ar W' (-a7, zm)) := by
          rw [hy]; dsimp [ι', c]; rw [Fin.rev_zero, Fin.rev_rev]; exact Fin.rev_le_rev.mpr hk
        have hv' : ι' (Fin.last m) < ι' (ap W' (a7, zm)) := by
          rw [hu]; dsimp [ι', c]; rw [Fin.rev_last, Fin.rev_rev]; exact Fin.rev_lt_rev.mpr hl
        exact dF d' hW' p' hU' hd' w' r' hl' hv'
      · push Not at hk
        obtain ⟨kR, tR, hh, he, gb, hp, ho, gm, f, e⟩ :=
          bQ hW p hU hd w r hk
        have hv' : ι' (Fin.last m) < ι' (ap W' (a7, zm)) := by
          rw [hu]; dsimp [ι', c]; rw [Fin.rev_last, Fin.rev_rev]; exact Fin.rev_lt_rev.mpr hl
        obtain ⟨kL', tL, hf', hb', gb', hp', ho', gh, f', e'⟩ :=
          bQ hW' p' hU' hd' w' r' hv'
        have hn : ∀ {P1 W1 : Fin (m + 1) → V2} {ι1 : Fin (m + 1) ≃ Fin (m + 1)}
            (gw : ∀ j, W1 j = P1 (ι1 j)) (L1 : ℝ) (k' : Fin m) (t : ℝ),
            let P2 : Fin (m + 1) → V2 := fun i => aQ (ao (P1 i.rev)) (L1, 0)
            let ι2 : Fin (m + 1) ≃ Fin (m + 1) := (c.trans ι1).trans c
            let k : Fin m := Fin.rev k'
            k.castSucc = k'.succ.rev ∧ k.succ = k'.castSucc.rev ∧
            (∀ u : V2, a5 (P2 (ι2 k'.castSucc)) u = aa P2 u →
              a5 (P1 (ι1 k.succ)) (ao u) = aa P1 (ao u)) ∧
            (∀ u : V2, a5 (P2 (ι2 k'.succ)) u = aa P2 u →
              a5 (P1 (ι1 k.castSucc)) (ao u) = aa P1 (ao u)) := by
          intro P1 W1 ι1 _ L1 k' _ P2 ι2 k
          have hc : k.castSucc = k'.succ.rev := Fin.ext (by simp [k, Fin.rev])
          have hs : k.succ = k'.castSucc.rev := Fin.ext (by simp [k, Fin.rev]; have := k'.2; omega)
          have ha : ∀ (j' : Fin (m + 1)) (u : V2),
              a5 (P2 (ι2 j')) u = aa P2 u → a5 (P1 (ι1 j'.rev)) (ao u) = aa P1 (ao u) := by
            intro j' u h
            have x : ∀ i : Fin (m + 1), a5 (P2 i) u = a5 (P1 i.rev) (ao u) + L1 * u.1 := fun i => by
              dsimp [P2, aQ, ao, a5]; ring
            have hz : aa P2 u = aa P1 (ao u) + L1 * u.1 := by
              apply le_antisymm
              · rw [aq]; intro i; rw [x]; linarith [ac P1 (ao u) i.rev]
              · obtain ⟨i, hi⟩ := b7 P1 (ao u)
                have := ac P2 u i.rev; rw [x, Fin.rev_rev, hi] at this; linarith
            rw [x, hz] at h
            have g1 : (ι2 j').rev = ι1 j'.rev := by dsimp [ι2, c]; rw [Fin.rev_rev]
            rw [g1] at h; linarith
          exact ⟨hc, hs, fun u h => by rw [hs]; exact ha k'.castSucc u h,
            fun u h => by rw [hc]; exact ha k'.succ u h⟩
        rcases le_total tR tL with gr | gq
        · obtain ⟨hc, hs, h8, h7⟩ := hn p L kL' tL
          let kL : Fin m := Fin.rev kL'
          have n : jL ≤ kL.castSucc := by
            rw [hc, hu] at *; exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact hb')
          have z : kL.succ ≤ jM := by
            rw [hs]; exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact hf')
          have g9 : ι kL.castSucc < ι 0 := by
            rw [hc]; dsimp [ι', c] at ho'; rw [Fin.rev_last] at ho'; exact Fin.rev_lt_rev.mp ho'
          have g8 : ι 0 < ι kL.succ := by
            rw [hs]; dsimp [ι', c] at hp'; rw [Fin.rev_last] at hp'; exact Fin.rev_lt_rev.mp hp'
          have hj : ao (c0 * ah tL - s0 * aj tL, s0 * ah tL + c0 * aj tL) =
              (-c0 * ah tL + s0 * aj tL, s0 * ah tL + c0 * aj tL) := by
            unfold ao; apply Prod.ext <;> ring
          exact ce d hW p hU hd w r gr hh he gb hp ho gm f e
            n z g9 g8 gh (by rw [← hj]; exact h7 _ e') (by rw [← hj]; exact h8 _ f')
        · rw [← hr']
          let a : Fin m := Fin.rev kR
          have hc' : a.castSucc = kR.succ.rev := Fin.ext (by simp [a, Fin.rev])
          have hs' : a.succ = kR.castSucc.rev := Fin.ext (by simp [a, Fin.rev]; have := kR.2; omega)
          have n' : ar W' (-a7, zm) ≤ a.castSucc := by
            rw [hc', hy]; exact Fin.rev_le_rev.mpr he
          have z' : a.succ ≤ jM.rev := by rw [hs']; exact Fin.rev_le_rev.mpr hh
          have g9' : ι' a.castSucc < ι' 0 := by
            rw [hc']; dsimp [ι', c]; rw [Fin.rev_rev, Fin.rev_zero]; exact Fin.rev_lt_rev.mpr ho
          have g8' : ι' 0 < ι' a.succ := by
            rw [hs']; dsimp [ι', c]; rw [Fin.rev_rev, Fin.rev_zero]; exact Fin.rev_lt_rev.mpr hp
          have ha' : ∀ (j : Fin (m + 1)) (u : V2),
              a5 (P (ι j)) u = aa P u → a5 (P' (ι' j.rev)) (ao u) = aa P' (ao u) := by
            intro j u h
            have x : ∀ i : Fin (m + 1), a5 (P' i) (ao u) = a5 (P i.rev) u - L * u.1 := fun i => by
              dsimp [P', aQ, ao, a5]; ring
            have hz : aa P' (ao u) = aa P u - L * u.1 := by
              apply le_antisymm
              · rw [aq]; intro i; rw [x]; linarith [ac P u i.rev]
              · obtain ⟨i, hi⟩ := b7 P u
                have := ac P' (ao u) i.rev; rw [x, Fin.rev_rev, hi] at this; linarith
            rw [x, hz]
            have g1 : (ι' j.rev).rev = ι j := by dsimp [ι', c]; rw [Fin.rev_rev, Fin.rev_rev]
            rw [g1, h]
          have hj : ao (c0 * ah tR - s0 * aj tR, s0 * ah tR + c0 * aj tR) =
              (-c0 * ah tR + s0 * aj tR, s0 * ah tR + c0 * aj tR) := by
            unfold ao; apply Prod.ext <;> ring
          exact ce d' hW' p' hU' hd' w' r' gq hf' hb' gb' hp' ho' gh
            f' e' n' z' g9' g8' gm
            (by rw [hc', ← hj]; exact ha' kR.succ _ e) (by rw [hs', ← hj]; exact ha' kR.castSucc _ f)
  linarith

lemma d0 (n : ℕ) (P : Fin (n + 1) → V2) (a : af P) : aR ≤ a6 P := by
  rcases cj n P a with h | ⟨m, Q, hm, d, c, f, q⟩
  · exact h
  · obtain ⟨e, hDet⟩ := ea hm f
    obtain ⟨P', W, ι, c', a', hW, j, hU, jM, p, r, g⟩ :=
      d6 hm hDet q d
    exact (by rw [← c']; exact ex a' hW j hU p r g : aR ≤ a6 Q).trans c

theorem upper_bound : type_of% @MoserWorm.mosers_worm_problem_upper_bound :=
  cF (dR d0)

end
end OMA_MoserWorm

theorem OMA.solution : type_of% @MoserWorm.mosers_worm_problem_upper_bound :=
  OMA_MoserWorm.upper_bound
