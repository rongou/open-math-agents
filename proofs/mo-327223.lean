import OMAStatements.S_mo_327223
import Mathlib

open scoped NNReal

namespace OMA.Aux327223
open OMA.S_mo_327223
open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the exit time of the solution started at `(t,x)`. -/
noncomputable def tau (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) : Ω → ℝ≥0 :=
  hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2

/-- the grid times `t_n = 1/(n+2)`. -/
noncomputable def tn (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 2)

/-- path event: crosses level `1 - 1/(k+1)` (times `ε`) at a rational time `< 1`, staying above `-1`. -/
def Tset (ε : ℝ) : Set (ℝ≥0 → ℝ) :=
  ⋂ k : ℕ, {f | ∃ q : ℚ, 0 ≤ q ∧ q < 1 ∧ 1 - 1 / ((k : ℝ) + 1) < ε * f (Real.toNNReal q) ∧
    ∃ m : ℕ, ∀ r : ℚ, 0 ≤ r → r ≤ q → -1 + 1 / ((m : ℝ) + 1) ≤ ε * f (Real.toNNReal r)}

/-- path event on `[0,t]`: `|f| ≤ 1/2` at rational times. -/
def Aset (t : ℝ≥0) : Set (Set.Iic t → ℝ) :=
  {g | ∀ q : ℚ, ∀ h : Real.toNNReal q ≤ t, |g ⟨Real.toNNReal q, h⟩| ≤ 1 / 2}

open MeasureTheory ProbabilityTheory Filter Topology

end OMA.Aux327223

open scoped NNReal
namespace FM
open MeasureTheory ProbabilityTheory Filter Topology Set

variable {Ω : Type*}

lemma notIoo_iff (y : ℝ) : y ∈ (Ioo (-1:ℝ) 1)ᶜ ↔ 1 ≤ |y| := by
  rw [mem_compl_iff, mem_Ioo, ← abs_lt, not_lt]

lemma hit_iff (f : ℝ≥0 → ℝ) (hf : Continuous f) (a r : ℝ≥0) (har : a ≤ r) (D : Set ℝ≥0)
    (hD : Dense D) :
    (∃ j ∈ Icc a r, f j ∈ (Ioo (-1:ℝ) 1)ᶜ) ↔
      ∀ m : ℕ, ∃ q ∈ insert a (D ∩ Icc a r), 1 - 1 / ((m:ℝ) + 1) < |f q| := by
  simp_rw [notIoo_iff]
  constructor
  · rintro ⟨j, hj, hj1⟩ m
    have hpos : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
    rcases eq_or_lt_of_le har with h | h
    · subst h
      have : j = a := le_antisymm hj.2 hj.1
      subst this
      exact ⟨j, mem_insert _ _, by linarith⟩
    · have hU : IsOpen {y : ℝ≥0 | 1 - 1 / ((m:ℝ) + 1) < |f y|} :=
        isOpen_lt continuous_const (continuous_abs.comp hf)
      have hjc : j ∈ closure (Ioo a r ∩ D) := by
        have := hD.open_subset_closure_inter (isOpen_Ioo (a := a) (b := r))
        have h2 : closure (Ioo a r) ⊆ closure (Ioo a r ∩ D) := by
          simpa using closure_mono this
        apply h2
        rw [closure_Ioo h.ne]
        exact hj
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hjc _ hU (by simp only [mem_setOf_eq]; linarith)
      exact ⟨q, mem_insert_of_mem _ ⟨hq2.2, Ioo_subset_Icc_self hq2.1⟩, hq1⟩
  · intro h
    by_contra hne
    push_neg at hne
    obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 har)
      ((continuous_abs.comp hf).continuousOn)
    have hc1 : |f c| < 1 := hne c hc
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - |f c|))
    have hpos : 0 < 1 - |f c| := by linarith
    obtain ⟨q, hq, hq1⟩ := h m
    have hqI : q ∈ Icc a r := by
      rcases hq with rfl | hq
      · exact ⟨le_rfl, har⟩
      · exact hq.2
    have := hmax hqI
    simp only [mem_setOf_eq, Function.comp] at this
    have hm' : 1 / ((m:ℝ) + 1) < 1 - |f c| := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hm
      nlinarith
    linarith

lemma meas_hit {m : MeasurableSpace Ω} (u : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun s => u s ω)
    (a r : ℝ≥0) (har : a ≤ r) (hm : ∀ q, a ≤ q → q ≤ r → Measurable[m] (u q)) :
    MeasurableSet[m] {ω | ∃ j ∈ Icc a r, u j ω ∈ (Ioo (-1:ℝ) 1)ᶜ} := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : {ω | ∃ j ∈ Icc a r, u j ω ∈ (Ioo (-1:ℝ) 1)ᶜ} =
      ⋂ k : ℕ, ⋃ q ∈ insert a (D ∩ Icc a r), {ω | 1 - 1 / ((k:ℝ) + 1) < |u q ω|} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, exists_prop]
    exact hit_iff (fun s => u s ω) (hc ω) a r har D hD
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  refine MeasurableSet.biUnion ((hDc.mono inter_subset_left).insert a) fun q hq => ?_
  have hqI : q ∈ Icc a r := by
    rcases hq with rfl | hq
    · exact ⟨le_rfl, har⟩
    · exact hq.2
  exact measurableSet_lt measurable_const (hm q hqI.1 hqI.2).abs

lemma hit_le_iff (u : ℝ≥0 → Ω → ℝ) (a b r : ℝ≥0) (ω : Ω) (hc : Continuous (u · ω))
    (har : a ≤ r) (hrb : r < b) :
    hittingBtwn u (Set.Ioo (-1:ℝ) 1)ᶜ a b ω ≤ r ↔ ∃ j ∈ Set.Icc a r, u j ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ := by
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    have hex : ∃ j ∈ Set.Icc a b, u j ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ := by
      by_contra hno
      simp only [hittingBtwn, if_neg hno] at h
      exact absurd h (not_le.2 hrb)
    have hS : IsClosed (Set.Icc a b ∩ {i | u i ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ}) :=
      isClosed_Icc.inter (isOpen_Ioo.isClosed_compl.preimage hc)
    have hne' : (Set.Icc a b ∩ {i | u i ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ}).Nonempty := by
      obtain ⟨j, hj, hjs⟩ := hex; exact ⟨j, hj, hjs⟩
    have hmem := hS.csInf_mem hne' ⟨0, fun x _ => bot_le⟩
    have heq : hittingBtwn u (Set.Ioo (-1:ℝ) 1)ᶜ a b ω = sInf (Set.Icc a b ∩ {i | u i ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ}) := by
      simp only [hittingBtwn, if_pos hex]
    rw [heq] at h
    exact hne _ ⟨hmem.1.1, h⟩ hmem.2
  · rintro ⟨j, hj, hjs⟩
    exact (hittingBtwn_le_of_mem hj.1 (hj.2.trans hrb.le) hjs).trans hj.2

end FM

namespace FMx
open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_327223

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measB (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s)) (r s : ℝ≥0) (h : r ≤ s) :
    Measurable[Filtration.natural B (fun s => (hmeas s).stronglyMeasurable) s] (B r) := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun j (_ : j ≤ s) => MeasurableSpace.comap (B j) inferInstance) r h

lemma meas_lt_exit (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (s : ℝ≥0) :
    MeasurableSet[Filtration.natural B (fun s => (hmeas s).stronglyMeasurable) s]
      {ω | exitTime B ω < s} := by
  by_cases hs2 : s ≤ 2
  · obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have : {ω | exitTime B ω < s} =
        ⋃ r ∈ D ∩ Iio s, {ω | ∃ j ∈ Icc 0 r, B j ω ∈ (Ioo (-1:ℝ) 1)ᶜ} := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, exists_prop, exitTime]
      rw [hittingBtwn_lt_iff s hs2]
      constructor
      · rintro ⟨j, hj, hjs⟩
        obtain ⟨r, hr, hr2⟩ := hD.exists_between hj.2
        exact ⟨r, ⟨hr, hr2.2⟩, j, ⟨hj.1, hr2.1.le⟩, hjs⟩
      · rintro ⟨r, ⟨_, hr⟩, j, hj, hjs⟩
        exact ⟨j, ⟨hj.1, lt_of_le_of_lt hj.2 hr⟩, hjs⟩
    rw [this]
    refine MeasurableSet.biUnion (hDc.mono inter_subset_left) fun r hr => ?_
    exact FM.meas_hit B hcont 0 r bot_le fun q _ hq =>
      measB B hmeas q s (hq.trans (le_of_lt hr.2))
  · push_neg at hs2
    have : {ω | exitTime B ω < s} = univ := by
      ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]
      exact lt_of_le_of_lt (hittingBtwn_le ω) hs2
    rw [this]; exact MeasurableSet.univ

lemma measStop (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (s : ℝ≥0) :
    Measurable[Filtration.natural B (fun s => (hmeas s).stronglyMeasurable) s]
      (fun ω => B (min s (exitTime B ω)) ω) := by
  set F := Filtration.natural B (fun s => (hmeas s).stronglyMeasurable) with hF
  have hg : Measurable[F s] (fun ω => min s (exitTime B ω)) := by
    refine measurable_of_Iic fun r => ?_
    by_cases hsr : s ≤ r
    · have : (fun ω => min s (exitTime B ω)) ⁻¹' Iic r = univ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact (min_le_left _ _).trans hsr
      rw [this]; exact MeasurableSet.univ
    push_neg at hsr
    by_cases hr2 : 2 ≤ r
    · have : (fun ω => min s (exitTime B ω)) ⁻¹' Iic r = univ := by
        ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact (min_le_right _ _).trans ((hittingBtwn_le ω).trans hr2)
      rw [this]; exact MeasurableSet.univ
    push_neg at hr2
    have : (fun ω => min s (exitTime B ω)) ⁻¹' Iic r =
        {ω | ∃ j ∈ Icc 0 r, B j ω ∈ (Ioo (-1:ℝ) 1)ᶜ} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_setOf_eq, min_le_iff, not_le.2 hsr, false_or]
      exact FM.hit_le_iff B 0 2 r ω (hcont ω) bot_le hr2
    rw [this]
    exact FM.meas_hit B hcont 0 r bot_le fun q _ hq =>
      measB B hmeas q s (hq.trans hsr.le)
  have hV := measurable_uncurry_of_continuous_of_measurable (m := F s)
      (u := fun (r : ℝ≥0) (ω : Ω) => B (min r s) ω)
      (fun ω => (hcont ω).comp (continuous_id.min continuous_const))
      (fun r => measB B hmeas (min r s) s (min_le_right _ _))
  have hcomp := hV.comp (hg.prodMk measurable_id)
  have heq : (Function.uncurry (fun (r : ℝ≥0) (ω : Ω) => B (min r s) ω)) ∘
      (fun ω => (min s (exitTime B ω), id ω)) = fun ω => B (min s (exitTime B ω)) ω := by
    funext ω
    simp [Function.uncurry]
  rw [heq] at hcomp
  exact hcomp

end FMx

namespace OMA.Aux327223
open OMA.S_mo_327223
open MeasureTheory ProbabilityTheory Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Measurability (fork M) -/

theorem adapted_coeff (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) :
    Adapted (Filtration.natural B fun s => (hmeas s).stronglyMeasurable) (coeff B) := by
  intro s
  have h := (FMx.meas_lt_exit B hmeas hcont s).compl
  have hset : {ω | exitTime B ω < s}ᶜ = {ω | s ≤ exitTime B ω} := by
    ext ω; simp
  rw [hset] at h
  exact Measurable.ite h measurable_const measurable_const

theorem meas_sol (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (t : ℝ≥0) (x : ℝ) (s : ℝ≥0) (hts : t ≤ s) :
    Measurable[Filtration.natural B (fun s => (hmeas s).stronglyMeasurable) s] (sol B t x s) := by
  have h1 := FMx.measStop B hmeas hcont s
  have h2 := (FMx.measStop B hmeas hcont t).mono
    (Filtration.mono (Filtration.natural B fun s => (hmeas s).stronglyMeasurable) hts) le_rfl
  exact measurable_const.add (h1.sub h2)

theorem meas_tau (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (t : ℝ≥0) (x : ℝ) :
    Measurable (tau B t x) := by
  by_cases ht2 : 2 < t
  · have : tau B t x = fun _ => 2 := by
      funext ω; exact hittingBtwn_of_lt ht2
    rw [this]; exact measurable_const
  push_neg at ht2
  have hsc : ∀ ω, Continuous fun s => sol B t x s ω := fun ω =>
    continuous_const.add (((hcont ω).comp (continuous_id.min continuous_const)).sub
      continuous_const)
  refine measurable_of_Iic fun r => ?_
  by_cases hr2 : 2 ≤ r
  · have : tau B t x ⁻¹' Set.Iic r = Set.univ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact (hittingBtwn_le ω).trans hr2
    rw [this]; exact MeasurableSet.univ
  push_neg at hr2
  by_cases hrt : r < t
  · have : tau B t x ⁻¹' Set.Iic r = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hrt.trans_le (le_hittingBtwn ht2 ω)
    rw [this]; exact MeasurableSet.empty
  push_neg at hrt
  have : tau B t x ⁻¹' Set.Iic r =
      {ω | ∃ j ∈ Set.Icc t r, sol B t x j ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]
    exact FM.hit_le_iff (sol B t x) t 2 r ω (hsc ω) hrt hr2
  rw [this]
  exact FM.meas_hit (sol B t x) hsc t r hrt fun q hq _ =>
    (meas_sol B hmeas hcont t x q hq).mono (Filtration.le _ q) le_rfl

/-! ## Riemann sums (fork R) -/

lemma grid_coe (t s : ℝ≥0) (hts : t ≤ s) (n k : ℕ) :
    ((grid t s n k : ℝ≥0) : ℝ) = t + (k : ℝ) / n * ((s : ℝ) - t) := by
  simp [grid, NNReal.coe_sub hts]
lemma grid_mono (t s : ℝ≥0) (n : ℕ) {k k' : ℕ} (h : k ≤ k') : grid t s n k ≤ grid t s n k' := by
  unfold grid; gcongr
lemma grid_succ_sub (t s : ℝ≥0) (hts : t ≤ s) (n k : ℕ) :
    ((grid t s n (k+1) : ℝ≥0) : ℝ) - grid t s n k = ((s : ℝ) - t) / n := by
  rw [grid_coe t s hts, grid_coe t s hts]; push_cast; ring
lemma grid_last (t s : ℝ≥0) (hts : t ≤ s) (n : ℕ) (hn : n ≠ 0) : grid t s n n = s := by
  unfold grid
  rw [div_self (by exact_mod_cast hn), one_mul, add_tsub_cancel_of_le hts]
lemma grid_zero (t s : ℝ≥0) (n : ℕ) : grid t s n 0 = t := by simp [grid]
lemma term_eq (b : ℝ≥0 → ℝ) (σ a a' : ℝ≥0) (haa : a ≤ a') :
    (if a ≤ σ then (1:ℝ) else 0) * (b a' - b a) =
      (b (min a' σ) - b (min a σ)) + (if a ≤ σ ∧ σ < a' then b a' - b σ else 0) := by
  by_cases h1 : a ≤ σ
  · by_cases h2 : σ < a'
    · rw [if_pos h1, if_pos ⟨h1, h2⟩, min_eq_right h2.le, min_eq_left h1]; ring
    · push_neg at h2
      rw [if_pos h1, if_neg (fun h => absurd h.2 (not_lt.2 h2)), min_eq_left h2, min_eq_left h1]; ring
  · push_neg at h1
    rw [if_neg (not_le.2 h1), if_neg (fun h => absurd h.1 (not_le.2 h1)),
      min_eq_right (h1.le.trans haa), min_eq_right h1.le]; ring
theorem riemann_gen (b : ℝ≥0 → ℝ) (hb : Continuous b) (σ t s : ℝ≥0) (hts : t ≤ s) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        (if grid t s n k ≤ σ then (1:ℝ) else 0) * (b (grid t s n (k + 1)) - b (grid t s n k)))
        atTop (𝓝 (b (min s σ) - b (min t σ))) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 (hb.continuousAt (x := σ)) η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (((s : ℝ) - t) / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by lia
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hst : (0 : ℝ) ≤ (s : ℝ) - t := by have : (t : ℝ) ≤ s := hts; linarith
  have hmesh : ((s : ℝ) - t) / n < δ := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    nlinarith
  have hsum : ∑ k ∈ Finset.range n,
        (if grid t s n k ≤ σ then (1:ℝ) else 0) * (b (grid t s n (k + 1)) - b (grid t s n k)) =
      (b (min s σ) - b (min t σ)) +
        ∑ k ∈ (Finset.range n).filter (fun k => grid t s n k ≤ σ ∧ σ < grid t s n (k+1)),
          (b (grid t s n (k+1)) - b σ) := by
    rw [Finset.sum_congr rfl (fun k _ => term_eq b σ (grid t s n k) (grid t s n (k+1))
        (grid_mono t s n (Nat.le_succ k))),
      Finset.sum_add_distrib, Finset.sum_range_sub (fun k => b (min (grid t s n k) σ)),
      Finset.sum_filter, grid_last t s hts n hn0, grid_zero]
  rw [hsum, dist_eq_norm, add_sub_cancel_left]
  have hcard : ((Finset.range n).filter
      (fun k => grid t s n k ≤ σ ∧ σ < grid t s n (k+1))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha a' ha'
    simp only [Finset.mem_filter] at ha ha'
    rcases lt_trichotomy a a' with h | h | h
    · exact absurd (lt_of_lt_of_le ha.2.2 (grid_mono t s n (show a + 1 ≤ a' by lia)))
        (not_lt.2 ha'.2.1)
    · exact h
    · exact absurd (lt_of_lt_of_le ha'.2.2 (grid_mono t s n (show a' + 1 ≤ a by lia)))
        (not_lt.2 ha.2.1)
  rcases Finset.card_le_one_iff_subset_singleton.1 hcard with ⟨k0, hk0⟩
  rcases Finset.subset_singleton_iff.1 hk0 with he | he
  · rw [he]; simpa using hη
  · rw [he, Finset.sum_singleton]
    have hm : k0 ∈ (Finset.range n).filter
        (fun k => grid t s n k ≤ σ ∧ σ < grid t s n (k+1)) := by
      rw [he]; exact Finset.mem_singleton_self _
    simp only [Finset.mem_filter] at hm
    have h1 : ((grid t s n k0 : ℝ≥0) : ℝ) ≤ σ := hm.2.1
    have h2 : (σ : ℝ) < ((grid t s n (k0+1) : ℝ≥0) : ℝ) := hm.2.2
    have hd : dist (grid t s n (k0+1)) σ < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
      have := grid_succ_sub t s hts n k0
      linarith
    have := hcont hd
    rw [Real.dist_eq] at this
    simpa [Real.norm_eq_abs] using this
theorem riemann (B : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun s => B s ω)
    (t : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) (hts : t ≤ s) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        coeff B (grid t s n k) ω * (B (grid t s n (k + 1)) ω - B (grid t s n k) ω))
        atTop (𝓝 (sol B t x s ω - x)) := by
  have h := riemann_gen (fun r => B r ω) (hcont ω) (exitTime B ω) t s hts
  have e : sol B t x s ω - x = B (min s (exitTime B ω)) ω - B (min t (exitTime B ω)) ω := by
    simp only [sol]; ring
  rw [e]
  simpa only [coeff, ite_mul, one_mul, zero_mul] using h

/-! ## Pathwise facts in x (fork X) -/

theorem fx_mem (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (a b : ℝ≥0)
    (hex : ∃ j ∈ Set.Icc a b, B j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ) :
    hittingBtwn B (Set.Ioo (-1 : ℝ) 1)ᶜ a b ω ∈ Set.Icc a b ∧
      B (hittingBtwn B (Set.Ioo (-1 : ℝ) 1)ᶜ a b ω) ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ := by
  have hS : IsClosed (Set.Icc a b ∩ {i | B i ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ}) :=
    isClosed_Icc.inter (isOpen_Ioo.isClosed_compl.preimage hc)
  have hne' : (Set.Icc a b ∩ {i | B i ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ}).Nonempty := by
    obtain ⟨j, hj, hjs⟩ := hex; exact ⟨j, hj, hjs⟩
  have hmem := hS.csInf_mem hne' ⟨0, fun x _ => bot_le⟩
  have heq : hittingBtwn B (Set.Ioo (-1:ℝ) 1)ᶜ a b ω =
      sInf (Set.Icc a b ∩ {i | B i ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ}) := by
    simp only [hittingBtwn, if_pos hex]
  rw [heq]
  exact ⟨hmem.1, hmem.2⟩
theorem exit_not_mem (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω)
    (hlt : exitTime B ω < 2) : B (exitTime B ω) ω ∉ Set.Ioo (-1 : ℝ) 1 := by
  by_cases hex : ∃ j ∈ Set.Icc (0:ℝ≥0) 2, B j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ
  · exact (fx_mem B ω hc 0 2 hex).2
  · exfalso
    have : exitTime B ω = 2 := by simp only [exitTime, hittingBtwn, if_neg hex]
    rw [this] at hlt; exact lt_irrefl _ hlt

theorem tau_zero_zero (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω)
    (h0 : B 0 ω = 0) : tau B 0 0 ω = exitTime B ω := by
  have hsol : ∀ s, sol B 0 0 s ω = B (min s (exitTime B ω)) ω := by
    intro s; simp [sol, h0]
  have hσ2 : exitTime B ω ≤ 2 := hittingBtwn_le ω
  apply le_antisymm
  · rcases lt_or_eq_of_le hσ2 with hlt | heq
    · have hm := exit_not_mem B ω hc hlt
      exact hittingBtwn_le_of_mem (bot_le) hσ2 (by
        show sol B 0 0 _ ω ∈ _
        rw [hsol, min_self]; exact hm)
    · rw [heq]; exact hittingBtwn_le ω
  · by_contra hcon
    push_neg at hcon
    obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff (exitTime B ω) hσ2).1 hcon
    have hjs' : B j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ := by
      have := hjs
      change sol B 0 0 j ω ∈ _ at this
      rwa [hsol, min_eq_left hj.2.le] at this
    have : exitTime B ω < exitTime B ω :=
      (hittingBtwn_lt_iff (exitTime B ω) hσ2).2 ⟨j, hj, hjs'⟩
    exact lt_irrefl _ this

theorem exit_lt_of_big (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (h : 1 < |B (1 / 2) ω|) :
    exitTime B ω < 2 := by
  have hmem : B (1/2) ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ := by
    intro hI
    have := abs_lt.2 ⟨hI.1, hI.2⟩
    linarith
  have h1 : exitTime B ω ≤ 1/2 :=
    hittingBtwn_le_of_mem (bot_le) (by
      rw [← NNReal.coe_le_coe]; norm_num) hmem
  refine lt_of_le_of_lt h1 ?_
  rw [← NNReal.coe_lt_coe]; norm_num

theorem lsc_x (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (h0 : B 0 ω = 0)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ x in 𝓝 (0 : ℝ), (exitTime B ω : ℝ) - δ ≤ (tau B 0 x ω : ℝ) := by
  by_cases hr : (exitTime B ω : ℝ) - δ ≤ 0
  · exact Eventually.of_forall fun x => hr.trans (NNReal.coe_nonneg _)
  push_neg at hr
  set r : ℝ≥0 := ⟨(exitTime B ω : ℝ) - δ, hr.le⟩ with hrdef
  have hrσ : r < exitTime B ω := by
    rw [← NNReal.coe_lt_coe]; show (exitTime B ω : ℝ) - δ < _; linarith
  have hσ2 : exitTime B ω ≤ 2 := hittingBtwn_le ω
  have hin : ∀ j ∈ Set.Icc (0:ℝ≥0) r, |B j ω| < 1 := by
    intro j hj
    have := notMem_of_lt_hittingBtwn (u := B) (s := (Set.Ioo (-1 : ℝ) 1)ᶜ) (n := 0) (m := 2)
      (lt_of_le_of_lt hj.2 hrσ) (bot_le)
    simp only [Set.mem_compl_iff, not_not] at this
    exact abs_lt.2 this
  obtain ⟨j0, hj0, hmax⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := r)).exists_isMaxOn
    ⟨0, ⟨le_rfl, bot_le⟩⟩ (hc.abs.continuousOn)
  set M := |B j0 ω|
  have hM : M < 1 := hin j0 hj0
  have hball : Set.Ioo (-(1 - M)) (1 - M) ∈ 𝓝 (0:ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  filter_upwards [hball] with x hx
  have hxa : |x| < 1 - M := abs_lt.2 hx
  have : r ≤ tau B 0 x ω := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff (u := sol B 0 x) (s := (Set.Ioo (-1 : ℝ) 1)ᶜ)
      (n := 0) (m := 2) (ω := ω) r (hrσ.le.trans hσ2)).1 hcon
    have hjσ : min j (exitTime B ω) = j := min_eq_left (hj.2.le.trans hrσ.le)
    have hval : sol B 0 x j ω = x + B j ω := by simp [sol, hjσ, h0]
    have hBj : |B j ω| ≤ M := hmax ⟨hj.1, hj.2.le⟩
    apply hjs
    rw [hval]
    have : |x + B j ω| < 1 := by
      calc |x + B j ω| ≤ |x| + |B j ω| := abs_add_le _ _
        _ < 1 := by linarith
    exact abs_lt.1 this
  have h' : ((r : ℝ≥0) : ℝ) ≤ (tau B 0 x ω : ℝ) := by exact_mod_cast this
  exact h'

theorem jump_x (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (h0 : B 0 ω = 0)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hlt : exitTime B ω < 2)
    (hE : 1 ≤ ε * B (exitTime B ω) ω) :
    ∀ᶠ n : ℕ in atTop, tau B 0 (-ε / ((n : ℝ) + 2)) ω = 2 := by
  have hεa : |ε| = 1 := by rcases hε with h | h <;> simp [h]
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
  set σ := exitTime B ω with hσdef
  have hin : ∀ j, j < σ → |B j ω| < 1 := by
    intro j hj
    have := notMem_of_lt_hittingBtwn (u := B) (s := (Set.Ioo (-1 : ℝ) 1)ᶜ) (n := 0) (m := 2)
      hj (bot_le)
    simp only [Set.mem_compl_iff, not_not] at this
    exact abs_lt.2 this
  have hσpos : 0 < σ := by
    rcases (show (0:ℝ≥0) ≤ σ from bot_le).lt_or_eq with h | h
    · exact h
    · exfalso
      have := exit_not_mem B ω hc hlt
      rw [← hσdef, ← h, h0] at this
      exact this ⟨by norm_num, by norm_num⟩
  -- |B σ| ≤ 1
  have hBσ : |B σ ω| ≤ 1 := by
    have : (𝓝[<] σ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hσpos⟩
    have ht : Tendsto (fun j => |B j ω|) (𝓝[<] σ) (𝓝 |B σ ω|) :=
      ((hc.abs).tendsto σ).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with j hj
    exact (hin j hj).le
  -- lower bound on [0, σ]
  obtain ⟨j0, hj0, hmin⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := σ)).exists_isMinOn
    ⟨0, ⟨le_rfl, bot_le⟩⟩ ((continuous_const.mul hc).continuousOn)
  set m := ε * B j0 ω
  have hm : -1 < m := by
    rcases hj0.2.lt_or_eq with h | h
    · have := hin j0 h
      have h2 : |ε * B j0 ω| < 1 := by rw [abs_mul, hεa, one_mul]; exact this
      exact (abs_lt.1 h2).1
    · show -1 < ε * B j0 ω
      rw [h]; linarith
  have hlow : ∀ j ∈ Set.Icc (0:ℝ≥0) σ, m ≤ ε * B j ω := fun j hj => hmin hj
  have hup : ∀ j ∈ Set.Icc (0:ℝ≥0) σ, ε * B j ω ≤ 1 := by
    intro j hj
    have : |B j ω| ≤ 1 := by
      rcases hj.2.lt_or_eq with h | h
      · exact (hin j h).le
      · rw [h]; exact hBσ
    have h2 : |ε * B j ω| ≤ 1 := by rw [abs_mul, hεa, one_mul]; exact this
    exact (abs_le.1 h2).2
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < m + 1 by linarith)
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have hsmall : 1 / ((n:ℝ) + 2) < m + 1 := by
    refine lt_of_le_of_lt ?_ hN
    apply one_div_le_one_div_of_le (by positivity)
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : 0 < 1 / ((n:ℝ) + 2) := by positivity
  have hnohit : ¬ ∃ j ∈ Set.Icc (0:ℝ≥0) 2,
      sol B 0 (-ε / ((n : ℝ) + 2)) j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ := by
    rintro ⟨j, -, hjs⟩
    apply hjs
    have hj' : min j σ ∈ Set.Icc (0:ℝ≥0) σ := ⟨bot_le, min_le_right _ _⟩
    have hval : sol B 0 (-ε / ((n : ℝ) + 2)) j ω = -ε / ((n : ℝ) + 2) + B (min j σ) ω := by
      simp [sol, h0, hσdef]
    rw [hval]
    have hl := hlow _ hj'
    have hu := hup _ hj'
    have hεsol : ε * (-ε / ((n : ℝ) + 2) + B (min j σ) ω) =
        -(1 / ((n:ℝ) + 2)) + ε * B (min j σ) ω := by
      rw [mul_add, ← mul_div_assoc, mul_neg, hεε]; ring
    have habs : |ε * (-ε / ((n : ℝ) + 2) + B (min j σ) ω)| < 1 := by
      rw [hεsol, abs_lt]; constructor <;> linarith
    rw [abs_mul, hεa, one_mul] at habs
    exact abs_lt.1 habs
  simp only [tau, hittingBtwn, if_neg hnohit]

/-! ## Pathwise facts in t (fork T) -/

theorem hit_congrT {u v : ℝ≥0 → Ω → ℝ} {S : Set ℝ} {n m : ℝ≥0} {ω : Ω}
    (h : ∀ i, u i ω ∈ S ↔ v i ω ∈ S) : hittingBtwn u S n m ω = hittingBtwn v S n m ω := by
  have hset : {i | u i ω ∈ S} = {i | v i ω ∈ S} := Set.ext h
  have hex : (∃ j ∈ Set.Icc n m, u j ω ∈ S) ↔ (∃ j ∈ Set.Icc n m, v j ω ∈ S) :=
    ⟨fun ⟨j, hj, hs⟩ => ⟨j, hj, (h j).1 hs⟩, fun ⟨j, hj, hs⟩ => ⟨j, hj, (h j).2 hs⟩⟩
  unfold hittingBtwn
  rw [hset]
  by_cases hx : ∃ j ∈ Set.Icc n m, u j ω ∈ S
  · rw [if_pos hx, if_pos (hex.1 hx)]
  · rw [if_neg hx, if_neg (fun h' => hx (hex.2 h'))]
theorem hit_memT (u : ℝ≥0 → Ω → ℝ) (n m : ℝ≥0) (ω : Ω) (hc : Continuous fun s => u s ω)
    (hex : ∃ j ∈ Set.Icc n m, u j ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ) :
    u (hittingBtwn u (Set.Ioo (-1:ℝ) 1)ᶜ n m ω) ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ := by
  have hS : IsClosed (Set.Icc n m ∩ {i | u i ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ}) :=
    isClosed_Icc.inter (isOpen_Ioo.isClosed_compl.preimage hc)
  have hne' : (Set.Icc n m ∩ {i | u i ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ}).Nonempty := by
    obtain ⟨j, hj, hjs⟩ := hex; exact ⟨j, hj, hjs⟩
  have hmem := hS.csInf_mem hne' ⟨0, fun x _ => bot_le⟩
  have heq : hittingBtwn u (Set.Ioo (-1:ℝ) 1)ᶜ n m ω =
      sInf (Set.Icc n m ∩ {i | u i ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ}) := by
    simp only [hittingBtwn, if_pos hex]
  rw [heq]; exact hmem.2
theorem le_hit_of_noneT (u : ℝ≥0 → Ω → ℝ) (n m r : ℝ≥0) (ω : Ω) (hrm : r ≤ m)
    (h : ∀ s, n ≤ s → s < r → u s ω ∈ Set.Ioo (-1:ℝ) 1) :
    r ≤ hittingBtwn u (Set.Ioo (-1:ℝ) 1)ᶜ n m ω := by
  by_contra hlt
  obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff (u := u) (s := (Set.Ioo (-1:ℝ) 1)ᶜ) (n := n)
    (ω := ω) r hrm).1 (not_le.1 hlt)
  exact hjs (h j hj.1 hj.2)
theorem hit_eq_endT (u : ℝ≥0 → Ω → ℝ) (n m : ℝ≥0) (ω : Ω)
    (h : ∀ s, n ≤ s → s ≤ m → u s ω ∈ Set.Ioo (-1:ℝ) 1) :
    hittingBtwn u (Set.Ioo (-1:ℝ) 1)ᶜ n m ω = m := by
  have hno : ¬ ∃ j ∈ Set.Icc n m, u j ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ := by
    rintro ⟨j, hj, hjs⟩; exact hjs (h j hj.1 hj.2)
  simp only [hittingBtwn, if_neg hno]
theorem densT (f : ℝ≥0 → ℝ) (hf : Continuous f) (a : ℝ≥0) (c : ℝ)
    (h : ∀ r : ℚ, 0 ≤ r → (r:ℝ) ≤ a → f (Real.toNNReal r) ≤ c) : ∀ s ≤ a, f s ≤ c := by
  intro s hs
  by_contra hlt
  rw [not_le] at hlt
  rcases eq_zero_or_pos s with h0 | hpos
  · subst h0
    have := h 0 le_rfl (by simp)
    simp at this; linarith
  · have hpos' : (0:ℝ) < s := by exact_mod_cast hpos
    have hev : ∀ᶠ y in 𝓝 s, c < f y := hf.continuousAt.eventually (lt_mem_nhds hlt)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (sub_lt_self (s:ℝ) hη) hpos')
    have hr0 : (0:ℝ) ≤ r := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hr1)
    have hr3 : ((s:ℝ) - η) < r := lt_of_le_of_lt (le_max_left _ _) hr1
    have hle : f (Real.toNNReal r) ≤ c := h r (by exact_mod_cast hr0) (by
      have : (s:ℝ) ≤ a := by exact_mod_cast hs
      linarith)
    have hd : dist (Real.toNNReal r) s < η := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0, abs_sub_lt_iff]
      constructor <;> linarith
    have := hball hd
    linarith
theorem neg_mem_FT (x : ℝ) : -x ∈ (Set.Ioo (-1:ℝ) 1)ᶜ ↔ x ∈ (Set.Ioo (-1:ℝ) 1)ᶜ := by
  simp only [Set.mem_compl_iff, Set.mem_Ioo]
  constructor <;> intro h h' <;> apply h <;> constructor <;> linarith [h'.1, h'.2]
theorem jump_core (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω)
    (t : ℝ≥0) (ht : t < 1) (hpos : 0 < B t ω) (hA : ∀ q, q ≤ t → |B q ω| ≤ 1 / 2)
    (hT : ∀ k : ℕ, ∃ q : ℚ, 0 ≤ q ∧ q < 1 ∧
      1 - 1 / ((k : ℝ) + 1) < B (t + Real.toNNReal q) ω - B t ω ∧
      ∃ m : ℕ, ∀ r : ℚ, 0 ≤ r → r ≤ q →
        -1 + 1 / ((m : ℝ) + 1) ≤ B (t + Real.toNNReal r) ω - B t ω) :
    tau B t 0 ω = 2 ∧ (exitTime B ω : ℝ) ≤ t + 1 := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  obtain ⟨q, hq0, hq1, hW, m, hm⟩ := hT k
  have hQq : (Real.toNNReal q : ℝ) = q := Real.coe_toNNReal _ (by exact_mod_cast hq0)
  have hmpos : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
  have hWall : ∀ u, t ≤ u → u ≤ t + Real.toNNReal q →
      -1 + 1 / ((m:ℝ) + 1) ≤ B u ω - B t ω := by
    have hcont : Continuous fun v : ℝ≥0 => -(B (t + v) ω - B t ω) :=
      ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).neg
    have hd := densT (fun v => -(B (t + v) ω - B t ω)) hcont (Real.toNNReal q)
      (1 - 1 / ((m:ℝ) + 1)) (fun r hr0 hrQ => by
        have := hm r hr0 (by rw [hQq] at hrQ; exact_mod_cast hrQ)
        linarith)
    intro u htu huQ
    have h2 := hd (u - t) (by rw [tsub_le_iff_left]; exact huQ)
    rw [add_tsub_cancel_of_le htu] at h2
    linarith
  have hgt : ∀ u, u ≤ t + Real.toNNReal q → -1 < B u ω := by
    intro u hu
    by_cases htu : t ≤ u
    · have := hWall u htu hu; linarith
    · have := (abs_le.1 (hA u (le_of_lt (not_le.1 htu)))).1; linarith
  have hbig : 1 < B (t + Real.toNNReal q) ω := by linarith
  have hQ1 : (Real.toNNReal q : ℝ) < 1 := by rw [hQq]; exact_mod_cast hq1
  have htQ2 : t + Real.toNNReal q ≤ 2 := by
    have h1 : (t : ℝ) < 1 := by exact_mod_cast ht
    have : ((t + Real.toNNReal q : ℝ≥0) : ℝ) ≤ 2 := by push_cast; linarith
    exact_mod_cast this
  have hnot : B (t + Real.toNNReal q) ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ := fun h => by linarith [h.2]
  have hex : ∃ j ∈ Set.Icc (0:ℝ≥0) 2, B j ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ :=
    ⟨t + Real.toNNReal q, ⟨bot_le, htQ2⟩, hnot⟩
  have hσle : exitTime B ω ≤ t + Real.toNNReal q :=
    hittingBtwn_le_of_mem bot_le htQ2 hnot
  have hmemσ : B (exitTime B ω) ω ∈ (Set.Ioo (-1:ℝ) 1)ᶜ := hit_memT B 0 2 ω hc hex
  have htσ : t < exitTime B ω := by
    by_contra hle
    rw [not_lt] at hle
    have := abs_le.1 (hA _ hle)
    exact hmemσ ⟨by linarith, by linarith⟩
  have hin : ∀ s, s < exitTime B ω → B s ω ∈ Set.Ioo (-1:ℝ) 1 := fun s hs => by
    have := notMem_of_lt_hittingBtwn (u := B) (s := (Set.Ioo (-1:ℝ) 1)ᶜ) (n := 0) (m := 2)
      (ω := ω) hs bot_le
    simpa using this
  have hle1 : ∀ s, s ≤ exitTime B ω → B s ω ≤ 1 := by
    have hcl : IsClosed {s : ℝ≥0 | B s ω ≤ 1} := isClosed_le hc continuous_const
    have hsub : Set.Ico 0 (exitTime B ω) ⊆ {s : ℝ≥0 | B s ω ≤ 1} := fun s hs => (hin s hs.2).2.le
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ico (pos_of_gt htσ).ne] at this
    exact fun s hs => this ⟨bot_le, hs⟩
  refine ⟨?_, ?_⟩
  · unfold tau
    apply hit_eq_endT
    intro s hts _
    have hsol : sol B t 0 s ω = B (min s (exitTime B ω)) ω - B t ω := by
      simp only [sol, min_eq_left htσ.le]; ring
    rw [hsol]
    have hu1 : t ≤ min s (exitTime B ω) := le_min hts htσ.le
    have hu2 : min s (exitTime B ω) ≤ exitTime B ω := min_le_right _ _
    have h1 := hWall _ hu1 (hu2.trans hσle)
    have h2 := hle1 _ hu2
    constructor <;> linarith
  · have : (exitTime B ω : ℝ) ≤ t + Real.toNNReal q := by exact_mod_cast hσle
    linarith
theorem lsc_t (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (h0 : B 0 ω = 0)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ t in 𝓝 (0 : ℝ≥0), (exitTime B ω : ℝ) - δ ≤ (tau B t 0 ω : ℝ) := by
  by_cases hsd : (exitTime B ω : ℝ) ≤ δ
  · exact Filter.Eventually.of_forall fun t => by
      have := (tau B t 0 ω).2; linarith
  rw [not_le] at hsd
  have hrr : (Real.toNNReal ((exitTime B ω : ℝ) - δ) : ℝ) = exitTime B ω - δ :=
    Real.coe_toNNReal _ (by linarith)
  have hrσ : Real.toNNReal ((exitTime B ω : ℝ) - δ) < exitTime B ω := by
    rw [← NNReal.coe_lt_coe, hrr]; linarith
  have hr0 : 0 < Real.toNNReal ((exitTime B ω : ℝ) - δ) := by
    rw [← NNReal.coe_lt_coe, hrr]; simpa using hsd
  have hσ2 : exitTime B ω ≤ 2 := hittingBtwn_le ω
  have hin : ∀ s, s < exitTime B ω → B s ω ∈ Set.Ioo (-1:ℝ) 1 := fun s hs => by
    have := notMem_of_lt_hittingBtwn (u := B) (s := (Set.Ioo (-1:ℝ) 1)ᶜ) (n := 0) (m := 2)
      (ω := ω) hs bot_le
    simpa using this
  obtain ⟨x0, hx0, hmax⟩ := (isCompact_Icc (a := (0:ℝ≥0))
    (b := Real.toNNReal ((exitTime B ω : ℝ) - δ))).exists_isMaxOn
    ⟨0, le_rfl, bot_le⟩ (continuous_abs.comp hc).continuousOn
  have hM : |B x0 ω| < 1 := abs_lt.2 (hin x0 (lt_of_le_of_lt hx0.2 hrσ))
  have hev1 : ∀ᶠ t in 𝓝 (0:ℝ≥0), B t ω ∈ Set.Ioo (-(1 - |B x0 ω|)) (1 - |B x0 ω|) := by
    have := hc.continuousAt (x := 0)
    rw [ContinuousAt, h0] at this
    exact this.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hev2 : ∀ᶠ t in 𝓝 (0:ℝ≥0), t < Real.toNNReal ((exitTime B ω : ℝ) - δ) :=
    Iio_mem_nhds hr0
  filter_upwards [hev1, hev2] with t ht1 ht2
  have key : Real.toNNReal ((exitTime B ω : ℝ) - δ) ≤ tau B t 0 ω := by
    unfold tau
    apply le_hit_of_noneT _ _ _ _ _ (hrσ.le.trans hσ2)
    intro s hts hsr
    have hsσ : s < exitTime B ω := hsr.trans hrσ
    have htσ : t ≤ exitTime B ω := hts.trans hsσ.le
    have hsol : sol B t 0 s ω = B s ω - B t ω := by
      simp only [sol, min_eq_left hsσ.le, min_eq_left htσ]; ring
    rw [hsol]
    have hb : |B s ω| ≤ |B x0 ω| := hmax ⟨bot_le, hsr.le⟩
    have := abs_le.1 hb
    constructor <;> linarith [ht1.1, ht1.2]
  have : ((Real.toNNReal ((exitTime B ω : ℝ) - δ) : ℝ≥0) : ℝ) ≤ (tau B t 0 ω : ℝ) := by
    exact_mod_cast key
  rw [hrr] at this; exact this

theorem jump_t (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (h0 : B 0 ω = 0)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (t : ℝ≥0) (ht : t < 1) (hpos : 0 < ε * B t ω)
    (hA : (fun s : Set.Iic t => B s ω) ∈ Aset t)
    (hT : (fun s => B (t + s) ω - B t ω) ∈ Tset ε) :
    tau B t 0 ω = 2 ∧ (exitTime B ω : ℝ) ≤ t + 1 := by
  have hAr : ∀ q, q ≤ t → |B q ω| ≤ 1 / 2 :=
    densT (fun v => |B v ω|) (continuous_abs.comp hc) t (1 / 2) (fun r _ hrt =>
      hA r (Real.toNNReal_le_iff_le_coe.2 hrt))
  simp only [Tset, Set.mem_iInter, Set.mem_setOf_eq] at hT
  rcases hε with rfl | rfl
  · exact jump_core B ω hc t ht (by linarith) hAr (fun k => by
      obtain ⟨q, h1, h2, h3, m, hm⟩ := hT k
      exact ⟨q, h1, h2, by linarith, m, fun r hr hrq => by have := hm r hr hrq; linarith⟩)
  · have hE : exitTime (fun s ω => -B s ω) ω = exitTime B ω :=
      hit_congrT (fun i => neg_mem_FT _)
    have hsol : ∀ s, sol (fun s ω => -B s ω) t 0 s ω = -(sol B t 0 s ω) := fun s => by
      simp only [sol, hE]; ring
    have htau : tau (fun s ω => -B s ω) t 0 ω = tau B t 0 ω := by
      unfold tau
      exact hit_congrT (fun i => by rw [hsol]; exact neg_mem_FT _)
    have := jump_core (fun s ω => -B s ω) ω hc.neg t ht (by linarith)
      (fun q hq => by simpa only [abs_neg] using hAr q hq) (fun k => by
        obtain ⟨q, h1, h2, h3, m, hm⟩ := hT k
        exact ⟨q, h1, h2, by linarith, m, fun r hr hrq => by have := hm r hr hrq; linarith⟩)
    rw [htau, hE] at this; exact this

/-! ## Path sets (fork S) -/

theorem mem_Tset_of (ε : ℝ) (f : ℝ≥0 → ℝ) (hg : Continuous fun s => ε * f s) (ρ : ℝ≥0)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρ : 1 ≤ ε * f ρ) (hbelow : ∀ s < ρ, |ε * f s| < 1) :
    f ∈ Tset ε := by
  -- lower bound on [0, ρ]
  obtain ⟨s0, hs0, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := ρ)).exists_isMinOn
    ⟨0, ⟨le_refl _, hρ0.le⟩⟩ hg.continuousOn
  have hv : -1 < ε * f s0 := by
    rcases lt_or_eq_of_le hs0.2 with h | h
    · have := hbelow s0 h; linarith [neg_abs_le (ε * f s0)]
    · rw [h]; linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε * f s0 + 1 by linarith)
  simp only [Tset, Set.mem_iInter, Set.mem_ofPred_eq]
  intro k
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hev : ∀ᶠ s in 𝓝 ρ, 1 - 1 / ((k : ℝ) + 1) < ε * f s :=
    (hg.tendsto ρ).eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((ρ : ℝ) - δ) < (ρ : ℝ) by
    rw [max_lt_iff]; exact ⟨by exact_mod_cast hρ0, by linarith⟩)
  have hq0 : (0 : ℝ) ≤ q := le_trans (le_max_left _ _) hq1.le
  have hqρ : Real.toNNReal q ≤ ρ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq2.le
  refine ⟨q, by exact_mod_cast hq0, ?_, ?_, m, ?_⟩
  · have : (ρ : ℝ) < 1 := by exact_mod_cast hρ1
    exact_mod_cast (show (q : ℝ) < 1 by linarith)
  · apply hball
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_sub_lt_iff]
    constructor <;> linarith [le_max_right 0 ((ρ : ℝ) - δ)]
  · intro r hr0 hrq
    have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
    have hrρ : Real.toNNReal r ≤ ρ := by
      refine le_trans ?_ hqρ
      apply Real.toNNReal_le_toNNReal; exact_mod_cast hrq
    have := hmin ⟨bot_le, hrρ⟩
    simp only [Set.mem_ofPred_eq] at this
    linarith
theorem T_cover (f : ℝ≥0 → ℝ) (hf : Continuous f) (h0 : f 0 = 0) (h : 1 < |f (1 / 2)|) :
    f ∈ Tset 1 ∪ Tset (-1) := by
  set S : Set ℝ≥0 := {s | s ≤ 1 / 2 ∧ 1 ≤ |f s|} with hSdef
  have hS : IsClosed S :=
    (isClosed_le continuous_id continuous_const).inter
      (isClosed_le continuous_const (continuous_abs.comp hf))
  have hne : S.Nonempty := ⟨1 / 2, le_refl _, h.le⟩
  have hmem := hS.csInf_mem hne (OrderBot.bddBelow S)
  set ρ := sInf S with hρdef
  have hbelow : ∀ s < ρ, |f s| < 1 := by
    intro s hs
    have hns : s ∉ S := notMem_of_lt_csInf hs (OrderBot.bddBelow S)
    have hs2 : s ≤ 1 / 2 := le_trans hs.le hmem.1
    by_contra hc
    exact hns ⟨hs2, not_lt.1 hc⟩
  have hρ0 : 0 < ρ := by
    rcases eq_or_ne ρ 0 with h' | h'
    · have := hmem.2; rw [h', h0] at this; norm_num at this
    · exact pos_iff_ne_zero.2 h'
  have hρ1 : ρ < 1 := lt_of_le_of_lt hmem.1 (by norm_num)
  rcases le_or_gt 1 (f ρ) with hpos | hneg
  · left
    exact mem_Tset_of 1 f (by simpa using hf) ρ hρ0 hρ1 (by simpa using hpos)
      (fun s hs => by simpa using hbelow s hs)
  · right
    have : f ρ ≤ -1 := by
      have := hmem.2
      rcases le_abs'.1 this with h1 | h1
      · exact h1
      · linarith
    exact mem_Tset_of (-1) f ((continuous_const.mul hf : Continuous fun s => (-1 : ℝ) * f s)) ρ hρ0 hρ1 (by linarith)
      (fun s hs => by simpa [abs_neg] using hbelow s hs)

theorem A_eventually {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω)
    (h0 : B 0 ω = 0) : ∀ᶠ n in atTop, (fun s : Set.Iic (tn n) => B s ω) ∈ Aset (tn n) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0), |B s ω| < 1 / 2 := by
    have := hc.tendsto 0
    simp only [h0] at this
    exact this.eventually (isOpen_Ioo (a := (-1/2 : ℝ)) (b := 1/2) |>.mem_nhds (by norm_num))
      |>.mono fun s hs => abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hδ
  refine eventually_atTop.2 ⟨n0, fun n hn => ?_⟩
  intro q hq
  apply le_of_lt
  apply hball
  have htn : ((tn n : ℝ≥0) : ℝ) < δ := by
    unfold tn
    push_cast
    calc (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n0 : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
      _ < δ := hn0
  rw [NNReal.dist_eq]
  simp only [NNReal.coe_zero, sub_zero]
  rw [abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (NNReal.coe_le_coe.2 hq) htn

theorem meas_Tset (ε : ℝ) : MeasurableSet (Tset ε) := by
  unfold Tset
  refine MeasurableSet.iInter fun k => ?_
  refine measurableSet_setOfPred.2 ?_
  refine Measurable.exists fun q => ?_
  refine (measurable_const.and (measurable_const.and ?_))
  refine Measurable.and ?_ (Measurable.exists fun m => Measurable.forall fun r => ?_)
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const
      (measurable_const.mul (measurable_pi_apply _)))
  · refine Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
    exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
      (measurable_const.mul (measurable_pi_apply _)))

theorem meas_Aset (t : ℝ≥0) : MeasurableSet (Aset t) := by
  unfold Aset
  refine measurableSet_setOfPred.2 (Measurable.forall fun q => ?_)
  by_cases h : Real.toNNReal q ≤ t
  · have : (fun g : Set.Iic t → ℝ => ∀ h' : Real.toNNReal q ≤ t, |g ⟨Real.toNNReal q, h'⟩| ≤ 1 / 2)
        = fun g => |g ⟨Real.toNNReal q, h⟩| ≤ 1 / 2 := by
      funext g; exact propext ⟨fun H => H h, fun H _ => H⟩
    rw [this]
    exact measurableSet_setOfPred.1 (measurableSet_le (measurable_pi_apply _).abs measurable_const)
  · have : (fun g : Set.Iic t → ℝ => ∀ h' : Real.toNNReal q ≤ t, |g ⟨Real.toNNReal q, h'⟩| ≤ 1 / 2)
        = fun _ => True := by
      funext g; exact propext ⟨fun _ => trivial, fun _ h' => absurd h' h⟩
    rw [this]; exact measurable_const

/-! ## Law and independence (fork L) -/

theorem projlim_of_pre (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsPreBrownianReal X P) (hmeas : ∀ s, Measurable (X s)) :
    IsProjectiveLimit (P.map (fun ω s => X s ω)) BrownianReal.projectiveFamily := by
  intro I
  rw [Measure.map_map (by fun_prop) (measurable_pi_lambda _ hmeas)]; change Measure.map (fun ω => I.restrict fun x => X x ω) P = _
  exact (hX.hasLaw I).map_eq
theorem law_shift (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hmeas : ∀ s, Measurable (B s)) (t : ℝ≥0)
    (S : Set (ℝ≥0 → ℝ)) (hS : MeasurableSet S) :
    P.real {ω | (fun s => B (t + s) ω - B t ω) ∈ S} = P.real {ω | (fun s => B s ω) ∈ S} := by
  have hW : ∀ s, Measurable (fun ω => B (t + s) ω - B t ω) := fun s => (hmeas _).sub (hmeas _)
  have h1 := projlim_of_pre P _ (hB.toIsPreBrownianReal.shift t) hW
  have h2 := projlim_of_pre P B hB.toIsPreBrownianReal hmeas
  have heq := h1.unique h2
  have e1 : P.real {ω | (fun s => B (t + s) ω - B t ω) ∈ S}
      = (P.map (fun ω s => B (t + s) ω - B t ω)).real S := by
    rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_pi_lambda _ hW) hS]; rfl
  have e2 : P.real {ω | (fun s => B s ω) ∈ S} = (P.map (fun ω s => B s ω)).real S := by
    rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_pi_lambda _ hmeas) hS]; rfl
  rw [e1, e2, heq]

theorem indep_shift (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hmeas : ∀ s, Measurable (B s)) (t : ℝ≥0)
    (S : Set (ℝ≥0 → ℝ)) (hS : MeasurableSet S) (R : Set (Set.Iic t → ℝ)) (hR : MeasurableSet R) :
    P.real ({ω | (fun s => B (t + s) ω - B t ω) ∈ S} ∩ {ω | (fun s : Set.Iic t => B s ω) ∈ R}) =
      P.real {ω | (fun s => B (t + s) ω - B t ω) ∈ S} *
        P.real {ω | (fun s : Set.Iic t => B s ω) ∈ R} := by
  have h := (hB.toIsPreBrownianReal.indepFun_shift t).measure_inter_preimage_eq_mul S R hS hR
  simp only [measureReal_def]
  rw [← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h

/-! ## Gaussian facts and limit lemmas (fork G) -/

lemma g_half (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi 0) = 1 / 2 ∧ (gaussianReal 0 v).real (Set.Iio 0) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have hsym : (gaussianReal 0 v).real (Set.Ioi 0) = (gaussianReal 0 v).real (Set.Iio 0) := by
    have h := gaussianReal_map_neg (μ := (0:ℝ)) (v := v)
    rw [neg_zero] at h
    have : (gaussianReal 0 v).real (Set.Ioi 0) =
        ((gaussianReal 0 v).map (fun x : ℝ => -x)).real (Set.Ioi 0) := by rw [h]
    rw [this, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext x; simp
  have htot : (gaussianReal 0 v).real (Set.Iio 0) + (gaussianReal 0 v).real (Set.Ioi 0) = 1 := by
    have h1 : (gaussianReal 0 v).real (Set.Iio 0 ∪ Set.Ici 0) = 1 := by
      rw [Set.Iio_union_Ici]; simp
    rw [measureReal_union (Set.disjoint_left.2 fun x hx hy => by simp at hx hy; linarith)
      measurableSet_Ici] at h1
    rw [← h1, measureReal_congr (Ioi_ae_eq_Ici (a := (0:ℝ)))]
  constructor <;> linarith
theorem pos_big (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hmeas : ∀ s, Measurable (B s)) :
    0 < P.real {ω | 1 < |B (1 / 2) ω|} := by
  have hL := hB.hasLaw_eval (1 / 2)
  have hm : MeasurableSet {y : ℝ | 1 < |y|} := measurableSet_lt measurable_const (by fun_prop)
  rw [hL.measureReal_eq (p := fun y => 1 < |y|) hm]
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hac := gaussianReal_absolutelyContinuous' 0 hv
  apply ENNReal.toReal_pos
  · intro h0
    have := hac h0
    have h2 : volume (Set.Ioi (1:ℝ)) ≤ volume {y : ℝ | 1 < |y|} :=
      measure_mono fun y (hy : 1 < y) => by
        show 1 < |y|; rw [abs_of_pos (by linarith)]; exact hy
    rw [this, Real.volume_Ioi] at h2
    simp at h2
  · exact measure_ne_top _ _

theorem half (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hmeas : ∀ s, Measurable (B s)) (t : ℝ≥0) (ht : 0 < t)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    P.real {ω | 0 < ε * B t ω} = 1 / 2 := by
  have hL := hB.hasLaw_eval t
  have hh := g_half t ht.ne'
  rcases hε with rfl | rfl
  · rw [hL.measureReal_eq (p := fun y => 0 < 1 * y) (measurableSet_lt measurable_const (by fun_prop))]
    simpa [Set.Ioi] using hh.1
  · rw [hL.measureReal_eq (p := fun y => 0 < -1 * y) (measurableSet_lt measurable_const (by fun_prop))]
    have : {x : ℝ | 0 < -1 * x} = Set.Iio 0 := by ext x; simp
    rw [this]; exact hh.2

theorem int_lower (P : Measure Ω) [IsProbabilityMeasure P] (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hfb : ∀ n ω, |f n ω| ≤ 2) (hgb : ∀ ω, |g ω| ≤ 2)
    (h : ∀ ω, ∀ δ > 0, ∀ᶠ n in atTop, g ω - δ ≤ f n ω) :
    ∀ δ > 0, ∀ᶠ n in atTop, (∫ ω, g ω ∂P) - δ ≤ ∫ ω, f n ω ∂P := by
  intro δ hδ
  have hlim : Tendsto (fun n => ∫ ω, min (f n ω) (g ω) ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun n => ((hf n).min hg).aestronglyMeasurable) (integrable_const 2) ?_ ?_
    · intro n; refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_le]
      have := abs_le.1 (hfb n ω); have := abs_le.1 (hgb ω)
      constructor
      · exact le_min (by linarith) (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    · refine ae_of_all _ fun ω => ?_
      rw [Metric.tendsto_atTop]
      intro e he
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h ω (e / 2) (by linarith))
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : g ω - e / 2 ≤ min (f n ω) (g ω) := le_min this (by linarith)
        linarith
      · have := min_le_right (f n ω) (g ω); linarith
  have hev := (hlim.eventually (lt_mem_nhds (show (∫ ω, g ω ∂P) - δ < ∫ ω, g ω ∂P by linarith)))
  filter_upwards [hev] with n hn
  refine hn.le.trans (integral_mono ?_ ?_ fun ω => min_le_left _ _)
  · refine Integrable.of_bound (C := 2) ((hf n).min hg).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have := abs_le.1 (hfb n ω); have := abs_le.1 (hgb ω)
    exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
  · exact Integrable.of_bound (C := 2) (hf n).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfb n ω)

theorem meas_eventually (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet (A n)) (h : ∀ ω, ∀ᶠ n in atTop, ω ∈ A n) :
    ∀ η > 0, ∀ᶠ n in atTop, 1 - η ≤ P.real (A n) := by
  intro η hη
  set C : ℕ → Set Ω := fun n => ⋂ m ≥ n, A m with hC
  have hCm : Monotone C := fun a b hab => by
    intro ω hω; simp only [hC, Set.mem_iInter] at hω ⊢
    exact fun m hm => hω m (hab.trans hm)
  have hU : (⋃ n, C n) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, hC, Set.mem_iInter]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h ω)
    exact ⟨N, hN⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hCm
  rw [hU, measure_univ] at hlim
  have hlimr : Tendsto (fun n => P.real (C n)) atTop (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
    simp only [Function.comp_def] at this
    exact this
  have hev := hlimr.eventually (lt_mem_nhds (show 1 - η < 1 by linarith))
  filter_upwards [hev] with n hn
  refine hn.le.trans (measureReal_mono ?_)
  intro ω hω; simp only [hC, Set.mem_iInter] at hω; exact hω n le_rfl

/-! ## Assembly (forks AX, AT) -/

theorem xdir (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (h0 : ∀ ω, B 0 ω = 0) :
    ¬ UpperSemicontinuousAt (fun x => ∫ ω, (tau B 0 x ω : ℝ) ∂P) 0 := by
  intro hU
  have hint : ∀ φ : Ω → ℝ, Measurable φ → (∀ ω, |φ ω| ≤ 2) → Integrable φ P :=
    fun φ hφ hb => Integrable.of_bound hφ.aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hb ω)
  have hτle : ∀ t x ω, (tau B t x ω : ℝ) ≤ 2 := fun t x ω => by
    have : tau B t x ω ≤ 2 := hittingBtwn_le ω
    exact_mod_cast this
  have hτm : ∀ t x, Measurable (fun ω => (tau B t x ω : ℝ)) := fun t x =>
    measurable_coe_nnreal_real.comp (meas_tau B hmeas hcont t x)
  set σ : Ω → ℝ := fun ω => (exitTime B ω : ℝ) with hσdef
  have hτ00 : ∀ ω, (tau B 0 0 ω : ℝ) = σ ω := fun ω => by
    simp [σ, tau_zero_zero B ω (hcont ω) (h0 ω)]
  have hσm : Measurable σ := by
    have : σ = fun ω => (tau B 0 0 ω : ℝ) := funext fun ω => (hτ00 ω).symm
    rw [this]; exact hτm 0 0
  have hσle : ∀ ω, σ ω ≤ 2 := fun ω => by rw [← hτ00]; exact hτle 0 0 ω
  have hσnn : ∀ ω, 0 ≤ σ ω := fun ω => NNReal.coe_nonneg _
  set bσ : Ω → ℝ := fun ω => B (exitTime B ω) ω with hbdef
  have hbm : Measurable bσ := by
    have heq : bσ = sol B 0 0 2 := by
      funext ω
      have h2 : exitTime B ω ≤ 2 := hittingBtwn_le ω
      simp [bσ, sol, min_eq_right h2, h0 ω]
    rw [heq]
    exact (meas_sol B hmeas hcont 0 0 2 (by positivity)).mono
      ((Filtration.natural B fun s => (hmeas s).stronglyMeasurable).le 2) le_rfl
  set E : ℝ → Set Ω := fun ε => {ω | σ ω < 2 ∧ 1 ≤ ε * bσ ω} with hEdef
  have hEm : ∀ ε, MeasurableSet (E ε) := fun ε =>
    (measurableSet_lt hσm measurable_const).inter (measurableSet_le measurable_const (hbm.const_mul ε))
  set h : ℝ → Ω → ℝ := fun ε => (E ε).indicator (fun ω => 2 - σ ω) with hhdef
  have hhm : ∀ ε, Measurable (h ε) := fun ε =>
    (measurable_const.sub hσm).indicator (hEm ε)
  have hhb : ∀ ε ω, 0 ≤ h ε ω ∧ h ε ω ≤ 2 - σ ω := fun ε ω => by
    simp only [h, Set.indicator]
    split_ifs
    · constructor <;> linarith [hσle ω]
    · constructor <;> linarith [hσle ω]
  have hhi : ∀ ε, Integrable (h ε) P := fun ε => hint _ (hhm ε) fun ω => by
    rw [abs_le]; constructor <;> linarith [hhb ε ω, hσnn ω]
  have hσi : Integrable σ P := hint _ hσm fun ω => by
    rw [abs_le]; constructor <;> linarith [hσle ω, hσnn ω]
  -- positivity of one of the jumps
  set H : Ω → ℝ := {ω | σ ω < 2}.indicator (fun ω => 2 - σ ω) with hHdef
  have hHm : Measurable H := (measurable_const.sub hσm).indicator (measurableSet_lt hσm measurable_const)
  have hHnn : 0 ≤ H := fun ω => by
    show (0:ℝ) ≤ H ω
    simp only [H, Set.indicator]; split_ifs <;> linarith [hσle ω]
  have hHi : Integrable H P := hint _ hHm fun ω => by
    rw [abs_le]; simp only [H, Set.indicator]; split_ifs <;> constructor <;> linarith [hσle ω, hσnn ω]
  have hHpos : 0 < ∫ ω, H ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg hHnn hHi]
    have hp := pos_big P B hB hmeas
    have hP0 : 0 < P {ω | 1 < |B (1 / 2) ω|} := by
      rw [pos_iff_ne_zero]; intro hz; rw [measureReal_def, hz] at hp; simp at hp
    refine lt_of_lt_of_le hP0 (measure_mono fun ω hω => ?_)
    have hlt : exitTime B ω < 2 := exit_lt_of_big B ω hω
    have : σ ω < 2 := by simp only [σ]; exact_mod_cast hlt
    simp only [Function.mem_support, H, Set.indicator, Set.mem_setOf_eq, if_pos this]
    linarith
  have hHle : ∀ ω, H ω ≤ h 1 ω + h (-1) ω := fun ω => by
    by_cases hs : σ ω < 2
    · have hlt : exitTime B ω < 2 := by
        have : (exitTime B ω : ℝ) < 2 := hs
        exact_mod_cast this
      have hn := exit_not_mem B ω (hcont ω) hlt
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hn
      simp only [H, h, E, Set.indicator, Set.mem_setOf_eq, if_pos hs]
      rcases hn with hn | hn
      · have : ¬ (σ ω < 2 ∧ 1 ≤ 1 * bσ ω) := by
          rintro ⟨-, h2⟩; simp only [bσ] at h2; linarith
        have h3 : σ ω < 2 ∧ 1 ≤ -1 * bσ ω := ⟨hs, by simp only [bσ]; linarith⟩
        rw [if_neg this, if_pos h3]; simp
      · have h3 : σ ω < 2 ∧ 1 ≤ 1 * bσ ω := ⟨hs, by simp only [bσ]; linarith⟩
        rw [if_pos h3]; split_ifs <;> linarith [hσle ω]
    · simp only [H, Set.indicator, Set.mem_setOf_eq, if_neg hs]
      linarith [(hhb 1 ω).1, (hhb (-1) ω).1]
  have hsum : 0 < ∫ ω, h 1 ω ∂P + ∫ ω, h (-1) ω ∂P := by
    rw [← integral_add (hhi 1) (hhi (-1))]
    exact lt_of_lt_of_le hHpos (integral_mono hHi ((hhi 1).add (hhi (-1))) hHle)
  obtain ⟨ε, hε, hc⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ∫ ω, h ε ω ∂P := by
    by_cases h1 : 0 < ∫ ω, h 1 ω ∂P
    · exact ⟨1, Or.inl rfl, h1⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  set c := ∫ ω, h ε ω ∂P with hcdef
  -- the sequence
  set xs : ℕ → ℝ := fun n => -ε / ((n : ℝ) + 2) with hxsdef
  have hxs : Tendsto xs atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  set f : ℕ → Ω → ℝ := fun n ω => (tau B 0 (xs n) ω : ℝ) with hfdef
  set g : Ω → ℝ := fun ω => σ ω + h ε ω with hgdef
  have hlow := int_lower P f g (fun n => hτm 0 (xs n)) (hσm.add (hhm ε))
    (fun n ω => by
      rw [abs_le]; constructor <;> linarith [hτle 0 (xs n) ω, NNReal.coe_nonneg (tau B 0 (xs n) ω)])
    (fun ω => by
      rw [abs_le]; constructor <;> linarith [hhb ε ω, hσnn ω])
    (fun ω δ hδ => by
      by_cases hE : ω ∈ E ε
      · have hlt : exitTime B ω < 2 := by
          have : (exitTime B ω : ℝ) < 2 := hE.1
          exact_mod_cast this
        filter_upwards [jump_x B ω (hcont ω) (h0 ω) ε hε hlt hE.2] with n hn
        simp only [f, g, h, Set.indicator, if_pos hE, xs]
        rw [hn]; push_cast; linarith
      · filter_upwards [hxs.eventually (lsc_x B ω (hcont ω) (h0 ω) δ hδ)] with n hn
        simp only [f, g, h, Set.indicator, if_neg hE]
        simpa [σ] using hn)
    (c / 2) (by linarith)
  have hg_int : ∫ ω, g ω ∂P = ∫ ω, σ ω ∂P + c := integral_add hσi (hhi ε)
  have hF0 : ∫ ω, (tau B 0 0 ω : ℝ) ∂P = ∫ ω, σ ω ∂P := integral_congr_ae (Eventually.of_forall hτ00)
  have hup := hxs.eventually (hU (∫ ω, (tau B 0 0 ω : ℝ) ∂P + c / 2) (by linarith))
  obtain ⟨n, hn1, hn2⟩ := (hlow.and hup).exists
  simp only [f] at hn1
  simp only at hn2
  linarith

theorem tdir (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (h0 : ∀ ω, B 0 ω = 0) :
    ¬ ContinuousAt (fun t => ∫ ω, (tau B t 0 ω : ℝ) ∂P) 0 := by
  intro hcontAt
  -- basic objects
  set σ : Ω → ℝ := fun ω => (exitTime B ω : ℝ) with hσdef
  have hex : exitTime B = tau B 0 0 := by
    funext ω; exact (tau_zero_zero B ω (hcont ω) (h0 ω)).symm
  have hσm : Measurable σ := by
    have : Measurable (exitTime B) := by rw [hex]; exact meas_tau B hmeas hcont 0 0
    exact measurable_coe_nnreal_real.comp this
  have hσle : ∀ ω, σ ω ≤ 2 := by
    intro ω
    have : exitTime B ω ≤ 2 := hittingBtwn_le ω
    simp only [hσdef]; exact_mod_cast this
  have hσnn : ∀ ω, 0 ≤ σ ω := fun ω => NNReal.coe_nonneg _
  have htaule : ∀ t x ω, (tau B t x ω : ℝ) ≤ 2 := by
    intro t x ω
    have : tau B t x ω ≤ 2 := hittingBtwn_le ω
    exact_mod_cast this
  have htaum : ∀ t x, Measurable (fun ω => (tau B t x ω : ℝ)) := fun t x =>
    measurable_coe_nnreal_real.comp (meas_tau B hmeas hcont t x)
  have htauint : ∀ t x, Integrable (fun ω => (tau B t x ω : ℝ)) P := by
    intro t x
    refine Integrable.of_bound (htaum t x).aestronglyMeasurable 2 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact htaule t x ω
  have hJ0 : ∫ ω, (tau B 0 0 ω : ℝ) ∂P = ∫ ω, σ ω ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hσdef, tau_zero_zero B ω (hcont ω) (h0 ω)]
  -- the grid
  have htn_pos : ∀ n, 0 < tn n := by
    intro n; unfold tn; positivity
  have htn_real : ∀ n, ((tn n : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 2) := by
    intro n; unfold tn; push_cast; ring
  have htn_half : ∀ n, (tn n : ℝ) ≤ 1 / 2 := by
    intro n; rw [htn_real]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have htn_lt1 : ∀ n, tn n < 1 := by
    intro n
    have h := htn_half n
    have : (tn n : ℝ) < 1 := by linarith
    exact_mod_cast this
  have htn : Tendsto tn atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simp only [htn_real, NNReal.coe_zero]
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  -- choice of the sign
  set Bpath : Ω → (ℝ≥0 → ℝ) := fun ω => fun s => B s ω with hBpath
  have hBpm : Measurable Bpath := measurable_pi_lambda _ hmeas
  have hp := pos_big P B hB hmeas
  set p := P.real {ω | 1 < |B (1 / 2) ω|} with hpdef
  have hcover : p ≤ P.real {ω | Bpath ω ∈ Tset 1} + P.real {ω | Bpath ω ∈ Tset (-1)} := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro ω hω
    exact T_cover (Bpath ω) (hcont ω) (h0 ω) hω
  obtain ⟨ε, hε, hpε⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ p / 2 ≤ P.real {ω | Bpath ω ∈ Tset ε} := by
    rcases le_total (P.real {ω | Bpath ω ∈ Tset 1}) (P.real {ω | Bpath ω ∈ Tset (-1)}) with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  -- the events
  set A : ℕ → Set Ω := fun n => {ω | (fun s : Set.Iic (tn n) => B s ω) ∈ Aset (tn n)} with hAdef
  have hrestr : ∀ t : ℝ≥0, Measurable (fun ω => (fun s : Set.Iic t => B s ω)) :=
    fun t => measurable_pi_lambda _ (fun s => hmeas s)
  have hAm : ∀ n, MeasurableSet (A n) := fun n => (hrestr (tn n)) (meas_Aset (tn n))
  have hAev := meas_eventually P A hAm (fun ω => A_eventually B ω (hcont ω) (h0 ω)) (1 / 4)
    (by norm_num)
  set S : ℕ → Set Ω := fun n => {ω | 0 < ε * B (tn n) ω} with hSdef
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_lt measurable_const ((hmeas (tn n)).const_mul ε)
  have hSA : ∀ n, 1 - 1 / 4 ≤ P.real (A n) → 1 / 4 ≤ P.real (S n ∩ A n) := by
    intro n hn
    have h1 : P.real (S n) = 1 / 2 := half P B hB hmeas (tn n) (htn_pos n) ε hε
    have h2 : P.real (S n) ≤ P.real (S n ∩ A n) + P.real (A n)ᶜ := by
      refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
      intro ω hω
      by_cases h : ω ∈ A n
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr h
    have h3 : P.real (A n)ᶜ = 1 - P.real (A n) := probReal_compl_eq_one_sub (hAm n)
    linarith
  set R : ∀ n, Set (Set.Iic (tn n) → ℝ) :=
    fun n => Aset (tn n) ∩ {g | 0 < ε * g ⟨tn n, Set.mem_Iic.2 le_rfl⟩} with hRdef
  have hRm : ∀ n, MeasurableSet (R n) := fun n =>
    (meas_Aset (tn n)).inter (measurableSet_lt measurable_const (by fun_prop))
  set W : ℕ → Ω → (ℝ≥0 → ℝ) := fun n ω => fun s => B (tn n + s) ω - B (tn n) ω with hWdef
  set G : ℕ → Set Ω := fun n =>
    {ω | W n ω ∈ Tset ε} ∩ {ω | (fun s : Set.Iic (tn n) => B s ω) ∈ R n} with hGdef
  have hWm : ∀ n, Measurable (W n) := fun n =>
    measurable_pi_lambda _ (fun s => (hmeas _).sub (hmeas _))
  have hGm : ∀ n, MeasurableSet (G n) := fun n =>
    ((hWm n) (meas_Tset ε)).inter ((hrestr (tn n)) (hRm n))
  have hGP : ∀ n, P.real (G n) =
      P.real {ω | Bpath ω ∈ Tset ε} * P.real (S n ∩ A n) := by
    intro n
    have h1 := indep_shift P B hB hmeas (tn n) (Tset ε) (meas_Tset ε) (R n) (hRm n)
    have h2 := law_shift P B hB hmeas (tn n) (Tset ε) (meas_Tset ε)
    have h3 : {ω | (fun s : Set.Iic (tn n) => B s ω) ∈ R n} = S n ∩ A n := by
      ext ω; simp only [hRdef, hSdef, hAdef, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
    simp only [hGdef, hWdef]
    rw [h1, h2, h3]
  have hGlow : ∀ n, 1 - 1 / 4 ≤ P.real (A n) → p / 8 ≤ P.real (G n) := by
    intro n hn
    rw [hGP n]
    have h1 := hSA n hn
    have : p / 8 = (p / 2) * (1 / 4) := by ring
    rw [this]
    exact mul_le_mul hpε h1 (by norm_num) (le_trans (by linarith) hpε)
  -- pathwise inequality
  have hpath : ∀ n ω, min (tau B (tn n) 0 ω : ℝ) (σ ω) + (G n).indicator (fun _ => (1 / 2 : ℝ)) ω
      ≤ (tau B (tn n) 0 ω : ℝ) := by
    intro n ω
    by_cases hg : ω ∈ G n
    · rw [Set.indicator_of_mem hg]
      obtain ⟨hT, hR⟩ := hg
      obtain ⟨hA, hpos⟩ := hR
      obtain ⟨h1, h2⟩ := jump_t B ω (hcont ω) (h0 ω) ε hε (tn n) (htn_lt1 n) hpos hA hT
      rw [h1]
      have := htn_half n
      have : min ((2 : ℝ≥0) : ℝ) (σ ω) ≤ σ ω := min_le_right _ _
      simp only [hσdef] at *
      push_cast at *
      linarith
    · rw [Set.indicator_of_notMem hg]
      simp
  -- lower bound for the min part
  set f : ℕ → Ω → ℝ := fun n ω => min (tau B (tn n) 0 ω : ℝ) (σ ω) with hfdef
  have hfm : ∀ n, Measurable (f n) := fun n => (htaum _ _).min hσm
  have hfb : ∀ n ω, |f n ω| ≤ 2 := by
    intro n ω
    rw [abs_of_nonneg (le_min (NNReal.coe_nonneg _) (hσnn ω))]
    exact le_trans (min_le_right _ _) (hσle ω)
  have hgb : ∀ ω, |σ ω| ≤ 2 := fun ω => by rw [abs_of_nonneg (hσnn ω)]; exact hσle ω
  have hlow := int_lower P f σ hfm hσm hfb hgb (fun ω δ hδ => by
    have h1 := htn.eventually (lsc_t B ω (hcont ω) (h0 ω) δ hδ)
    filter_upwards [h1] with n hn
    exact le_min hn (by linarith)) (p / 32) (by positivity)
  -- integral comparison
  have hint : ∀ n, ∫ ω, f n ω ∂P + (1 / 2) * P.real (G n) ≤ ∫ ω, (tau B (tn n) 0 ω : ℝ) ∂P := by
    intro n
    have hfi : Integrable (f n) P := by
      refine Integrable.of_bound (hfm n).aestronglyMeasurable 2 (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]; exact hfb n ω
    have hii : Integrable ((G n).indicator (fun _ => (1 / 2 : ℝ))) P :=
      (integrable_const _).indicator (hGm n)
    have : ∫ ω, (f n ω + (G n).indicator (fun _ => (1 / 2 : ℝ)) ω) ∂P
        = ∫ ω, f n ω ∂P + (1 / 2) * P.real (G n) := by
      rw [integral_add hfi hii, integral_indicator_const _ (hGm n), smul_eq_mul, mul_comm]
    rw [← this]
    exact integral_mono (hfi.add hii) (htauint _ _) (fun ω => hpath n ω)
  -- continuity
  have hlim : Tendsto (fun n => ∫ ω, (tau B (tn n) 0 ω : ℝ) ∂P) atTop
      (𝓝 (∫ ω, σ ω ∂P)) := by
    rw [← hJ0]; exact hcontAt.tendsto.comp htn
  have hup := (tendsto_order.1 hlim).2 (∫ ω, σ ω ∂P + p / 32) (by linarith)
  obtain ⟨n, h1, h2, h3⟩ := (hlow.and (hAev.and hup)).exists
  have h4 := hGlow n h2
  have h5 := hint n
  simp only [hfdef] at h1 h5
  linarith

theorem J_eq (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) :
    J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 t x = ∫ ω, (tau B t x ω : ℝ) ∂P := by
  simp [J, tau]

/-- Answer to https://mathoverflow.net/questions/327223. -/
theorem main' :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ (hmeas : ∀ s, Measurable (B s)),
      (∀ ω, Continuous (fun s => B s ω)) → (∀ ω, B 0 ω = 0) →
    Adapted (Filtration.natural B fun s => (hmeas s).stronglyMeasurable) (coeff B) ∧
    (∀ s ω, 0 ≤ coeff B s ω ∧ coeff B s ω ≤ 1) ∧
    (∀ t x ω, sol B t x t ω = x) ∧
    (∀ t x s, t ≤ s →
      Measurable[Filtration.natural B (fun s => (hmeas s).stronglyMeasurable) s] (sol B t x s)) ∧
    (∀ t x s ω, t ≤ s → Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        coeff B (grid t s n k) ω * (B (grid t s n (k + 1)) ω - B (grid t s n k) ω))
        atTop (𝓝 (sol B t x s ω - x))) ∧
    (∀ t x, Measurable (hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2)) ∧
    ¬ ContinuousAt
        (fun t => J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 t 0) 0 ∧
    ¬ UpperSemicontinuousAt
        (fun x => J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 0 x) 0 ∧
    ¬ ContinuousAt
        (fun x => J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 0 x) 0 := by
  intro Ω _ P _ B hB hmeas hcont h0
  have hx := xdir P B hB hmeas hcont h0
  simp only [← J_eq] at hx
  refine ⟨adapted_coeff B hmeas hcont, fun s ω => ?_, fun t x ω => ?_,
    fun t x s hts => meas_sol B hmeas hcont t x s hts,
    fun t x s ω hts => riemann B hcont t x s ω hts,
    fun t x => meas_tau B hmeas hcont t x, ?_, hx, fun h => hx h.upperSemicontinuousAt⟩
  · unfold coeff; split_ifs <;> norm_num
  · simp [sol]
  · have ht := tdir P B hB hmeas hcont h0
    simpa only [← J_eq] using ht

end OMA.Aux327223

theorem OMA.solution : type_of% @OMA.S_mo_327223.main := by
  exact OMA.Aux327223.main'
