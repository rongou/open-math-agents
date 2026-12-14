import OMAStatements.S_mo_348728
import Mathlib

open Filter Topology

namespace OMA.Aux348728

abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

def E : Set L2 := {y | ∀ i, ∃ q : ℚ, y i = q}

noncomputable def seqX (q : L2 → ℚ) : ℕ → L2
  | 0 => 0
  | n + 1 => seqX q n + lp.single 2 n (q (seqX q n) : ℝ)

def seqX_apply (q : L2 → ℚ) (n k : ℕ) :
    seqX q n k = if k < n then (q (seqX q k) : ℝ) else 0 := by
  induction n with
  | zero => simp [seqX]
  | succ n ih =>
    have e : seqX q (n + 1) = seqX q n + lp.single 2 n (q (seqX q n) : ℝ) := rfl
    rw [e, lp.coeFn_add, Pi.add_apply, ih, lp.single_apply]
    rcases lt_trichotomy k n with h | h | h
    · rw [if_pos h, if_pos (by omega), Pi.single_eq_of_ne (by omega), add_zero]
    · subst h; rw [if_neg (lt_irrefl _), if_pos (by omega), Pi.single_eq_same, zero_add]
    · rw [if_neg (by omega), if_neg (by omega), Pi.single_eq_of_ne (by omega), add_zero]

def normsq (f : L2) : ‖f‖ ^ 2 = ∑' i, f i ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact h

def erdos (V : Set L2) (hVE : V ⊆ E) (h0 : (0 : L2) ∈ V)
    (hopen : ∀ v ∈ V, ∃ δ > 0, ∀ w ∈ E, dist w v < δ → w ∈ V)
    (hclosed : ∀ w ∈ E, (∀ ε > 0, ∃ v ∈ V, dist w v < ε) → w ∈ V) (R : ℝ) :
    ∃ v ∈ V, R ≤ ‖v‖ := by
  by_contra hcon
  push Not at hcon
  have hR : 0 < R := by have := hcon 0 h0; simpa using this
  by_cases hne : (E \ V).Nonempty
  swap
  · obtain ⟨k, hk⟩ := exists_nat_ge R
    have hmem : lp.single 2 0 (k : ℝ) ∈ E := by
      intro i
      by_cases hi : i = 0
      · subst hi; exact ⟨k, by rw [lp.single_apply_self]; push_cast; rfl⟩
      · exact ⟨0, by rw [lp.single_apply_ne _ _ _ hi]; simp⟩
    have hV : lp.single 2 0 (k : ℝ) ∈ V := by
      by_contra h; exact hne ⟨_, hmem, h⟩
    have := hcon _ hV
    rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)] at this
    linarith
  have dpos : ∀ v ∈ V, 0 < Metric.infDist v (E \ V) := by
    intro v hv
    obtain ⟨δ, hδ, hball⟩ := hopen v hv
    have : δ ≤ Metric.infDist v (E \ V) := (Metric.le_infDist hne).2 fun z hz => by
      by_contra hlt; push Not at hlt
      rw [dist_comm] at hlt
      exact hz.2 (hball z hz.1 hlt)
    linarith
  have hq : ∀ v : L2, ∃ r : ℚ, 0 < Metric.infDist v (E \ V) →
      (Metric.infDist v (E \ V) / 4 < r ∧ (r : ℝ) < Metric.infDist v (E \ V) / 2) := by
    intro v
    by_cases h : 0 < Metric.infDist v (E \ V)
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show Metric.infDist v (E \ V) / 4 <
        Metric.infDist v (E \ V) / 2 by linarith)
      exact ⟨r, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using hq
  set qq : ℕ → ℝ := fun k => (q (seqX q k) : ℝ) with hqq
  have hE : ∀ n, seqX q n ∈ E := by
    intro n i
    rw [seqX_apply]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, by simp⟩
  have hV : ∀ n, seqX q n ∈ V := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hdp := dpos _ ih
      have hb := hq (seqX q n) hdp
      have hdist : dist (seqX q n) (seqX q (n + 1)) < Metric.infDist (seqX q n) (E \ V) := by
        rw [dist_comm, dist_eq_norm]
        show ‖seqX q n + lp.single 2 n (q (seqX q n) : ℝ) - seqX q n‖ < _
        rw [add_sub_cancel_left, lp.norm_single (by norm_num), Real.norm_eq_abs,
          abs_of_pos (by linarith [hb.1])]
        linarith [hb.2]
      have hn := Metric.notMem_of_dist_lt_infDist hdist
      by_contra hc
      exact hn ⟨hE _, hc⟩
  have hnorm : ∀ n, ‖seqX q n‖ ^ 2 = ∑ k ∈ Finset.range n, qq k ^ 2 := by
    intro n
    rw [normsq, tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [seqX_apply, if_pos (Finset.mem_range.1 hk)]
    · intro k hk
      rw [seqX_apply, if_neg (by simpa using hk)]; ring
  have hsum : Summable (fun k => qq k ^ 2) := by
    refine summable_of_sum_range_le (fun k => sq_nonneg _) (c := R ^ 2) fun n => ?_
    rw [← hnorm]
    have := hcon _ (hV n)
    have := norm_nonneg (seqX q n)
    nlinarith
  let y : L2 := ⟨fun k => qq k, memℓp_gen (by
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsum)⟩
  have hy : ∀ k, y k = qq k := fun k => rfl
  have hyE : y ∈ E := fun i => ⟨_, hy i⟩
  have htail : ∀ n, dist y (seqX q n) ^ 2 = ∑' k, qq (k + n) ^ 2 := by
    intro n
    rw [dist_eq_norm, normsq]
    have hf : (fun i => (y - seqX q n) i ^ 2) = fun i => if i < n then 0 else qq i ^ 2 := by
      funext i
      rw [lp.coeFn_sub, Pi.sub_apply, hy, seqX_apply]
      split_ifs <;> ring
    rw [hf]
    have hs : Summable (fun i => if i < n then (0 : ℝ) else qq i ^ 2) :=
      hsum.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
        (fun i => by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    rw [← hs.sum_add_tsum_nat_add n]
    have h1 : ∑ i ∈ Finset.range n, (if i < n then (0 : ℝ) else qq i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi => if_pos (Finset.mem_range.1 hi)
    rw [h1, zero_add]
    refine tsum_congr fun k => ?_
    rw [if_neg (by omega)]
  have hdist0 : Tendsto (fun n => dist y (seqX q n)) atTop (𝓝 0) := by
    have h1 := _root_.tendsto_sum_nat_add (fun k => qq k ^ 2)
    have h2 : (fun n => dist y (seqX q n)) = fun n => Real.sqrt (∑' k, qq (k + n) ^ 2) := by
      funext n
      rw [← htail, Real.sqrt_sq dist_nonneg]
    rw [h2]
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at this
    exact this
  have hyV : y ∈ V := by
    refine hclosed y hyE fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hdist0.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hV n, hn⟩
  have hdy := dpos y hyV
  have hconv : Tendsto (fun n => seqX q n) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [dist_comm] using hdist0
  have hdconv : Tendsto (fun n => Metric.infDist (seqX q n) (E \ V)) atTop
      (𝓝 (Metric.infDist y (E \ V))) :=
    ((Metric.continuous_infDist_pt (E \ V)).tendsto y).comp hconv
  have ev1 := hdconv.eventually (lt_mem_nhds (show Metric.infDist y (E \ V) / 2 <
    Metric.infDist y (E \ V) by linarith))
  have hq0 : Tendsto (fun k => qq k ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have ev2 := hq0.eventually (gt_mem_nhds (show (0 : ℝ) < (Metric.infDist y (E \ V) / 8) ^ 2 by
    positivity))
  obtain ⟨n, h1, h2⟩ := (ev1.and ev2).exists
  have hb := hq (seqX q n) (dpos _ (hV n))
  have h3 : Metric.infDist y (E \ V) / 8 < qq n := by
    show _ < (q (seqX q n) : ℝ)
    linarith [hb.1]
  have h4 : 0 < Metric.infDist y (E \ V) / 8 := by positivity
  nlinarith

abbrev Amb : Type := ℝ × ℝ × L2

noncomputable def sF (y : L2) : ℝ := 1 / (1 + ‖y‖ ^ 2)
noncomputable def cc (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
noncomputable def F (n : ℕ) (y : L2) : Amb := (cc n, sF y, sF y • y)

def X0 : Set Amb := {w | w = 0 ∨ ∃ n, ∃ y ∈ E, w = F n y}

abbrev XX : Type := ↥X0

def truncSet : Set L2 :=
  Set.range (fun p : (Σ N : ℕ, Fin N → ℚ) => ∑ k : Fin p.1, lp.single 2 (k : ℕ) ((p.2 k : ℚ) : ℝ))

def truncSet_countable : truncSet.Countable := Set.countable_range _

def trunc_dense (y : L2) (hy : y ∈ E) : y ∈ closure truncSet := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) y).tendsto_sum_nat
  refine mem_closure_of_tendsto h (Eventually.of_forall fun n => ?_)
  choose r hr using hy
  refine ⟨⟨n, fun k => r k⟩, ?_⟩
  simp only
  rw [← Finset.sum_range (fun k => lp.single 2 k ((r k : ℚ) : ℝ))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hr k]

def sF_cont : Continuous sF :=
  continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    (fun y => by positivity)

def F_cont (n : ℕ) : Continuous (F n) :=
  continuous_const.prodMk (sF_cont.prodMk (sF_cont.smul continuous_id))

def sep_X0 : TopologicalSpace.SeparableSpace XX := by
  have hs : TopologicalSpace.IsSeparable X0 := by
    refine ⟨{0} ∪ ⋃ n, F n '' truncSet, ?_, ?_⟩
    · exact (Set.countable_singleton _).union
        (Set.countable_iUnion fun n => truncSet_countable.image _)
    · rintro w (rfl | ⟨n, y, hy, rfl⟩)
      · exact subset_closure (Or.inl rfl)
      · have h1 : F n y ∈ closure (F n '' truncSet) :=
          map_mem_closure (F_cont n) (trunc_dense y hy) (fun z hz => ⟨z, hz, rfl⟩)
        refine closure_mono ?_ h1
        intro z hz
        exact Or.inr (Set.mem_iUnion.2 ⟨n, hz⟩)
  exact hs.separableSpace


def cont_coord (i : ℕ) : Continuous (fun f : L2 => f i) := by
  let φ : L2 →ₗ[ℝ] ℝ :=
    { toFun := fun f => f i
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp [lp.coeFn_smul] }
  exact AddMonoidHomClass.continuous_of_bound φ 1 fun f => by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) f i

def sF_pos (y : L2) : 0 < sF y := by unfold sF; positivity
def cc_pos (n : ℕ) : 0 < cc n := by unfold cc; positivity

def cont_sF : Continuous sF := by
  unfold sF
  exact continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    (fun y => by positivity)

def cont_F (n : ℕ) : Continuous (F n) :=
  continuous_const.prodMk (cont_sF.prodMk (cont_sF.smul continuous_id))

def F_smul_apply (y : L2) (i : ℕ) : (sF y • y) i = sF y * y i := by
  rw [lp.coeFn_smul]; rfl

def mem_F (n : ℕ) (y : L2) (hy : y ∈ E) : F n y ∈ X0 := Or.inr ⟨n, y, hy, rfl⟩

def zero_E : (0 : L2) ∈ E := fun i => ⟨0, by simp⟩

noncomputable def x0 : XX := ⟨0, Or.inl rfl⟩
noncomputable def aa (n : ℕ) : XX := ⟨F n 0, mem_F n 0 zero_E⟩
def AA : Set XX := Set.range aa

noncomputable def gg (n : ℕ) : ℝ := cc n - cc (n + 1)

def gg_pos (n : ℕ) : 0 < gg n := by
  unfold gg cc
  have h : (1 : ℝ) / ((n : ℝ) + 2) - 1 / (((n + 1 : ℕ) : ℝ) + 2) = 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    push_cast; field_simp; ring
  rw [h]; positivity

def gg_lt (n : ℕ) : gg n < cc n := by
  unfold gg; have := cc_pos (n + 1); linarith

def cc_anti {a b : ℕ} (h : a ≤ b) : cc b ≤ cc a := by
  unfold cc
  apply one_div_le_one_div_of_le (by positivity)
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  linarith

def gg_mono (k : ℕ) : gg (k + 1) ≤ gg k := by
  unfold gg cc
  have h : ((1 : ℝ) / ((k : ℝ) + 2) - 1 / (((k + 1 : ℕ) : ℝ) + 2)) -
      (1 / (((k + 1 : ℕ) : ℝ) + 2) - 1 / (((k + 1 + 1 : ℕ) : ℝ) + 2))
      = 2 / (((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
    push_cast; field_simp; ring
  have h2 : 0 ≤ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by positivity
  linarith

def cc_sep (n m : ℕ) (h : |cc m - cc n| < gg n) : m = n := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · -- m < n, n = k+1 with m ≤ k
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : cc k ≤ cc m := cc_anti (by omega)
    have h2 := gg_mono k
    unfold gg at h2
    have : cc (k + 1) ≤ cc m := (cc_anti (by omega : m ≤ k + 1))
    rw [abs_of_nonneg (by linarith)] at h
    unfold gg at h
    linarith
  · have h1 : cc m ≤ cc (n + 1) := cc_anti (by omega)
    have : cc m ≤ cc n := cc_anti (by omega)
    rw [abs_of_nonpos (by linarith)] at h
    unfold gg at h
    linarith

def X0_cases (w : XX) : (w : Amb) = 0 ∨ ∃ n, ∃ y ∈ E, (w : Amb) = F n y := w.2

def K (n : ℕ) : Set XX := {w | (w : Amb).1 = cc n}

def K_eq (n : ℕ) : K n = Subtype.val ⁻¹' {w : Amb | |w.1 - cc n| < gg n} := by
  ext w
  simp only [K, Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · intro h; rw [h, sub_self, abs_zero]; exact gg_pos n
  · intro h
    rcases X0_cases w with h0 | ⟨m, y, -, hw⟩
    · rw [h0] at h
      have := gg_lt n
      have hc := cc_pos n
      simp only [Prod.fst_zero, zero_sub, abs_neg, abs_of_pos hc] at h
      linarith
    · rw [hw] at h ⊢
      exact congrArg cc (cc_sep n m h)

def isClopen_K (n : ℕ) : IsClopen (K n) := by
  constructor
  · exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  · rw [K_eq]
    exact (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).preimage
      continuous_subtype_val

def K_char (n : ℕ) (w : XX) (hw : w ∈ K n) : ∃ y ∈ E, (w : Amb) = F n y := by
  rcases X0_cases w with h0 | ⟨m, y, hy, hw'⟩
  · exfalso
    have : (w : Amb).1 = cc n := hw
    rw [h0] at this
    exact (cc_pos n).ne' this.symm
  · have : (w : Amb).1 = cc n := hw
    rw [hw'] at this
    have hm : m = n := by
      have := cc_sep n m (by show |(F m y).1 - cc n| < gg n; rw [this, sub_self, abs_zero]; exact gg_pos n)
      exact this
    subst hm
    exact ⟨y, hy, hw'⟩

def Cut (n i : ℕ) (c : ℝ) : Set XX :=
  {w | (w : Amb).1 = cc n ∧ (w : Amb).2.2 i < c * (w : Amb).2.1}

def isClopen_Cut (n i : ℕ) (c : ℝ) (hc : Irrational c) : IsClopen (Cut n i c) := by
  have hcont : Continuous (fun w : XX => (w : Amb).2.2 i) :=
    (cont_coord i).comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hcont2 : Continuous (fun w : XX => c * (w : Amb).2.1) :=
    continuous_const.mul (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  constructor
  · have : Cut n i c = K n ∩ {w : XX | (w : Amb).2.2 i ≤ c * (w : Amb).2.1} := by
      ext w
      simp only [Cut, K, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.le⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, lt_of_le_of_ne h2 ?_⟩
        obtain ⟨y, hy, hw⟩ := K_char n w h1
        rw [hw]
        show (sF y • y) i ≠ c * sF y
        rw [F_smul_apply]
        intro heq
        obtain ⟨q, hq⟩ := hy i
        have hs := sF_pos y
        have : y i = c := by
          have := mul_left_cancel₀ hs.ne' (heq.trans (mul_comm c (sF y)))
          exact this
        rw [hq] at this
        exact hc ⟨q, this⟩
    rw [this]
    exact (isClopen_K n).1.inter (isClosed_le hcont hcont2)
  · have : Cut n i c = K n ∩ {w : XX | (w : Amb).2.2 i < c * (w : Amb).2.1} := rfl
    rw [this]
    exact (isClopen_K n).2.inter (isOpen_lt hcont hcont2)

def F_mem_K (n : ℕ) (y : L2) (hy : y ∈ E) : (⟨F n y, mem_F n y hy⟩ : XX) ∈ K n := rfl

def F_mem_Cut (n i : ℕ) (c : ℝ) (y : L2) (hy : y ∈ E) :
    (⟨F n y, mem_F n y hy⟩ : XX) ∈ Cut n i c ↔ y i < c := by
  show (cc n = cc n ∧ (sF y • y) i < c * sF y) ↔ y i < c
  rw [F_smul_apply]
  have hs := sF_pos y
  constructor
  · rintro ⟨-, h⟩
    by_contra h'
    push_neg at h'
    nlinarith
  · intro h; exact ⟨rfl, by nlinarith⟩

def x0_notin_K (n : ℕ) : x0 ∉ K n := by
  intro h
  have : (0 : ℝ) = cc n := h
  exact (cc_pos n).ne' this.symm

def cset_of (S : Set XX) (h : ∀ z, z ∉ S → ∃ C, IsClopen C ∧ S ⊆ C ∧ z ∉ C) :
    OMA.S_mo_348728.IsCSet S := by
  refine ⟨{C | IsClopen C ∧ S ⊆ C}, fun C hC => hC.1, ?_⟩
  ext z
  constructor
  · intro hz C hC; exact hC.2 hz
  · intro hz
    by_contra hzS
    obtain ⟨C, hC, hSC, hzC⟩ := h z hzS
    exact hzC (hz C ⟨hC, hSC⟩)

def lp_ne_coord (y y' : L2) (h : y ≠ y') : ∃ i, y i ≠ y' i := by
  by_contra hc
  push_neg at hc
  exact h (lp.ext (funext hc))

-- separate F n y from F n y' (y ≠ y') by a clopen containing the first
def sep_same (n : ℕ) (y y' : L2) (hy : y ∈ E) (hy' : y' ∈ E) (hne : y ≠ y') :
    ∃ C : Set XX, IsClopen C ∧ (⟨F n y, mem_F n y hy⟩ : XX) ∈ C ∧
      (⟨F n y', mem_F n y' hy'⟩ : XX) ∉ C := by
  obtain ⟨i, hi⟩ := lp_ne_coord y y' hne
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · obtain ⟨c, hc, h1, h2⟩ := exists_irrational_btwn hlt
    refine ⟨Cut n i c, isClopen_Cut n i c hc, (F_mem_Cut n i c y hy).2 h1, ?_⟩
    rw [F_mem_Cut n i c y' hy']; linarith
  · obtain ⟨c, hc, h1, h2⟩ := exists_irrational_btwn hgt
    refine ⟨K n \ Cut n i c, (isClopen_K n).diff (isClopen_Cut n i c hc),
      ⟨F_mem_K n y hy, by rw [F_mem_Cut n i c y hy]; linarith⟩, ?_⟩
    rintro ⟨-, h⟩
    exact h ((F_mem_Cut n i c y' hy').2 h1)

def singleton_cset (z0 : XX) : OMA.S_mo_348728.IsCSet ({z0} : Set XX) := by
  apply cset_of
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  rcases X0_cases z0 with h0 | ⟨n, y, hy, hz0⟩
  · -- z0 = x0, z = F m y'
    rcases X0_cases z with h1 | ⟨m, y', hy', hz1⟩
    · exact absurd (Subtype.ext (h1.trans h0.symm)) hz
    · refine ⟨(K m)ᶜ, (isClopen_K m).compl, ?_, ?_⟩
      · intro w hw; rw [Set.mem_singleton_iff] at hw; rw [hw]
        intro hk
        have : (z0 : Amb).1 = cc m := hk
        rw [h0] at this; exact (cc_pos m).ne' this.symm
      · intro hk; apply hk; show (z : Amb).1 = cc m; rw [hz1]; rfl
  · rcases X0_cases z with h1 | ⟨m, y', hy', hz1⟩
    · refine ⟨K n, isClopen_K n, ?_, ?_⟩
      · intro w hw; rw [Set.mem_singleton_iff] at hw; rw [hw]
        show (z0 : Amb).1 = cc n; rw [hz0]; rfl
      · intro hk
        have : (z : Amb).1 = cc n := hk
        rw [h1] at this; exact (cc_pos n).ne' this.symm
    · by_cases hmn : m = n
      · subst hmn
        have hyy : y ≠ y' := by
          intro hyy; subst hyy; exact hz (Subtype.ext (hz1.trans hz0.symm))
        obtain ⟨C, hC, h1, h2⟩ := sep_same m y y' hy hy' hyy
        have e0 : z0 = ⟨F m y, mem_F m y hy⟩ := Subtype.ext hz0
        have e1 : z = ⟨F m y', mem_F m y' hy'⟩ := Subtype.ext hz1
        refine ⟨C, hC, ?_, by rw [e1]; exact h2⟩
        intro w hw; rw [Set.mem_singleton_iff] at hw; rw [hw]; rw [e0]; exact h1
      · refine ⟨K n, isClopen_K n, ?_, ?_⟩
        · intro w hw; rw [Set.mem_singleton_iff] at hw; rw [hw]
          show (z0 : Amb).1 = cc n; rw [hz0]; rfl
        · intro hk
          have : (z : Amb).1 = cc n := hk
          rw [hz1] at this
          exact hmn (cc_sep n m (by show |(F m y').1 - cc n| < gg n; rw [this, sub_self, abs_zero]; exact gg_pos n))

def sF_eq_one (y : L2) (h : sF y = 1) : y = 0 := by
  unfold sF at h
  have hp : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [div_eq_one_iff_eq hp.ne'] at h
  have : ‖y‖ ^ 2 = 0 := by linarith
  exact lp.norm_eq_zero_iff.1 ((pow_eq_zero_iff two_ne_zero).1 this)


def AA_eq : AA = {w : XX | (w : Amb).2.1 = 1} := by
  ext w
  simp only [AA, Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, rfl⟩
    show sF 0 = 1
    simp [sF]
  · intro h
    rcases X0_cases w with h0 | ⟨n, y, hy, hw⟩
    · rw [h0] at h; simp at h
    · rw [hw] at h
      have hy0 : y = 0 := sF_eq_one y h
      exact ⟨n, Subtype.ext (by rw [hw, hy0]; rfl)⟩

def isClosed_AA : IsClosed AA := by
  rw [AA_eq]
  exact isClosed_eq (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    continuous_const

def x0_notin_AA : x0 ∉ AA := by
  rintro ⟨n, hn⟩
  have : (F n 0).1 = (0 : Amb).1 := congrArg (fun w : XX => (w : Amb).1) hn
  exact (cc_pos n).ne' this

def aa_notin_K (n m : ℕ) (h : m ≠ n) : aa m ∉ K n := by
  intro hk
  have : cc m = cc n := hk
  exact h (cc_sep n m (by rw [this, sub_self, abs_zero]; exact gg_pos n))

def union_cset : OMA.S_mo_348728.IsCSet (AA ∪ {x0}) := by
  apply cset_of
  intro z hz
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hz
  rcases X0_cases z with h0 | ⟨n, y, hy, hzw⟩
  · exact absurd (Subtype.ext h0) hz.2
  · have hy0 : y ≠ 0 := by
      intro h; apply hz.1; exact ⟨n, Subtype.ext (by rw [hzw, h]; rfl)⟩
    obtain ⟨C, hC, h1, h2⟩ := sep_same n y 0 hy zero_E hy0
    have ez : z = ⟨F n y, mem_F n y hy⟩ := Subtype.ext hzw
    refine ⟨(K n ∩ C)ᶜ, ((isClopen_K n).inter hC).compl, ?_, ?_⟩
    · rintro w (⟨m, rfl⟩ | hw)
      · rintro ⟨hk, hc⟩
        by_cases hmn : m = n
        · subst hmn; exact h2 hc
        · exact aa_notin_K n m hmn hk
      · rw [Set.mem_singleton_iff] at hw; rw [hw]
        rintro ⟨hk, -⟩; exact x0_notin_K n hk
    · rw [ez]; intro h; exact h ⟨F_mem_K n y hy, h1⟩

def no_clopen (U : Set XX) (hU : IsClopen U) (hAU : AA ⊆ U) : x0 ∈ U := by
  have hcl : x0 ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hccn : cc n < ε := by
      have : cc n ≤ 1 / ((n : ℝ) + 1) := by
        unfold cc; apply one_div_le_one_div_of_le (by positivity); linarith
      linarith
    let V : Set L2 := {y | ∃ h : y ∈ E, (⟨F n y, mem_F n y h⟩ : XX) ∈ U}
    have hVE : V ⊆ E := fun y hy => hy.1
    have h0 : (0 : L2) ∈ V := ⟨zero_E, hAU ⟨n, rfl⟩⟩
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU.2
    obtain ⟨Cl, hCl, hClU⟩ := isClosed_induced_iff.1 hU.1
    have hopen : ∀ v ∈ V, ∃ δ > 0, ∀ w ∈ E, dist w v < δ → w ∈ V := by
      rintro v ⟨hv, hvU⟩
      have hvO : F n v ∈ O := by
        rw [← hOU] at hvU; exact hvU
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((cont_F n).isOpen_preimage O hO) v hvO
      refine ⟨δ, hδ, fun w hw hd => ⟨hw, ?_⟩⟩
      rw [← hOU]
      exact hball (Metric.mem_ball.2 hd)
    have hclosed : ∀ w ∈ E, (∀ ε > 0, ∃ v ∈ V, dist w v < ε) → w ∈ V := by
      intro w hw hcl
      have hpre : IsClosed (F n ⁻¹' Cl) := hCl.preimage (cont_F n)
      have : w ∈ closure (F n ⁻¹' Cl) := by
        rw [Metric.mem_closure_iff]
        intro e he
        obtain ⟨v, ⟨hv, hvU⟩, hd⟩ := hcl e he
        refine ⟨v, ?_, hd⟩
        rw [← hClU] at hvU; exact hvU
      rw [hpre.closure_eq] at this
      refine ⟨hw, ?_⟩
      rw [← hClU]; exact this
    obtain ⟨y, ⟨hy, hyU⟩, hyR⟩ := erdos V hVE h0 hopen hclosed (1 / ε + 1)
    refine ⟨⟨F n y, mem_F n y hy⟩, hyU, ?_⟩
    rw [Subtype.dist_eq]
    show dist ((0 : ℝ), ((0 : ℝ), (0 : L2))) (cc n, sF y, sF y • y) < ε
    have hr : 1 / ε < ‖y‖ := by linarith
    have hr0 : 0 < ‖y‖ := lt_trans (by positivity) hr
    have hrε : 1 < ‖y‖ * ε := by
      have := (div_lt_iff₀ hε).1 hr; linarith
    have hsF : sF y < ε := by
      unfold sF
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hsy : ‖sF y • y‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sF_pos y)]
      unfold sF
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      nlinarith
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_zero_left, Real.norm_eq_abs]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [abs_of_pos (cc_pos n)]; exact hccn
    · rw [abs_of_pos (sF_pos y)]; exact hsF
    · exact hsy
  rwa [hU.1.closure_eq] at hcl

def cset_pre.{v} (S : Set XX) (h : OMA.S_mo_348728.IsCSet S) :
    OMA.S_mo_348728.IsCSet (ULift.down.{v} ⁻¹' S) := by
  obtain ⟨𝒞, h1, h2⟩ := h
  refine ⟨(fun C => ULift.down.{v} ⁻¹' C) '' 𝒞, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact (h1 C hC).preimage continuous_uliftDown
  · rw [h2, Set.sInter_image, Set.preimage_sInter]

end OMA.Aux348728

open OMA.Aux348728 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348728.main) := by
  intro h
  haveI : TopologicalSpace.SeparableSpace XX := sep_X0
  haveI : TopologicalSpace.SeparableSpace (ULift XX) :=
    ULift.up_surjective.denseRange.separableSpace continuous_uliftUp
  haveI : TopologicalSpace.MetrizableSpace (ULift XX) :=
    Homeomorph.ulift.isEmbedding.metrizableSpace
  have hsing : ∀ y : ULift XX, OMA.S_mo_348728.IsCSet ({y} : Set (ULift XX)) := by
    intro y
    have : ({y} : Set (ULift XX)) = ULift.down ⁻¹' {y.down} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ rfl, fun h => ULift.ext _ _ h⟩
    rw [this]; exact cset_pre _ (singleton_cset _)
  have hun : ULift.down ⁻¹' AA ∪ {ULift.up x0} = ULift.down ⁻¹' (AA ∪ {x0}) := by
    ext z
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_preimage]
    exact or_congr Iff.rfl ⟨fun h => h ▸ rfl, fun h => ULift.ext _ _ h⟩
  obtain ⟨U, hU, hAU, hxU⟩ := h (ULift XX) hsing (ULift.down ⁻¹' AA) (ULift.up x0)
    (isClosed_AA.preimage continuous_uliftDown)
    ((Set.countable_range aa).preimage ULift.down_injective)
    x0_notin_AA (by rw [hun]; exact cset_pre _ union_cset)
  apply hxU
  exact no_clopen (ULift.up ⁻¹' U) (hU.preimage continuous_uliftUp) (fun a ha => hAU ha)
