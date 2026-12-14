import OMAStatements.S_mo_390160
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.Algebra.CharP.Basic

open scoped Topology NNReal BigOperators Valued OMA.S_mo_390160
open Filter Set
open IsUltrametricDist

namespace OMA.S_mo_390160

noncomputable section

section Analytic

variable {K : Type*} [NormedField K]

/-- Laurent coefficients bounded in the weighted supremum norm at one radius. -/
private structure Weighted (K : Type*) [NormedField K] (r : ℝ) where
  val : ℤ → K
  property : ∃ M, BoundedAt r val M

private def weightedDist (r : ℝ) (a b : Weighted K r) : ℝ :=
  ⨆ n : ℤ, dist (a.val n) (b.val n) * r ^ n

private theorem weightedDist_le_iff {r D : ℝ} (hr : 0 < r) (a b : Weighted K r) :
    weightedDist r a b ≤ D ↔ ∀ n : ℤ, dist (a.val n) (b.val n) * r ^ n ≤ D := by
  have hb : BddAbove (range (fun n : ℤ => dist (a.val n) (b.val n) * r ^ n)) := by
    obtain ⟨A, hA⟩ := a.property
    obtain ⟨B, hB⟩ := b.property
    refine ⟨A + B, forall_mem_range.mpr fun n => ?_⟩
    calc
      _ ≤ (‖a.val n‖ + ‖b.val n‖) * r ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using dist_triangle (a.val n) (0 : K) (b.val n)
      _ ≤ A + B := by rw [add_mul]; exact add_le_add (hA n) (hB n)
  exact ⟨fun h n => (le_ciSup hb n).trans h, fun h => ciSup_le h⟩

private abbrev weightedMetric (r : ℝ) (hr : 0 < r) : MetricSpace (Weighted K r) where
  dist := weightedDist r
  dist_self a := by simp [weightedDist]
  dist_comm a b := by
    unfold weightedDist
    congr 1
    funext n
    rw [dist_comm]
  dist_triangle a b c := by
    apply (weightedDist_le_iff hr a c).2
    intro n
    calc
      _ ≤ (dist (a.val n) (b.val n) + dist (b.val n) (c.val n)) * r ^ n :=
        mul_le_mul_of_nonneg_right (dist_triangle _ _ _) (by positivity)
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add ((weightedDist_le_iff hr a b).1 le_rfl n)
          ((weightedDist_le_iff hr b c).1 le_rfl n)
  eq_of_dist_eq_zero {a b} h := by
    have hab : a.val = b.val := by
      funext n
      apply dist_eq_zero.mp
      have hn := (weightedDist_le_iff hr a b).1 h.le n
      have hp : 0 < r ^ n := zpow_pos hr n
      exact le_antisymm (nonpos_of_mul_nonpos_left hn hp) dist_nonneg
    cases a
    cases b
    cases hab
    rfl

private theorem weightedComplete [CompleteSpace K] {r : ℝ} (hr : 0 < r) :
    @CompleteSpace (Weighted K r) (weightedMetric r hr).toUniformSpace := by
  let : MetricSpace (Weighted K r) := weightedMetric r hr
  have pointwise {u v : Weighted K r} {D : ℝ} (h : dist u v ≤ D) (n : ℤ) :
      dist (u.val n) (v.val n) * r ^ n ≤ D :=
    (weightedDist_le_iff hr u v).1 h n
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc := Metric.cauchySeq_iff.mp hu
  have hpoint (n : ℤ) : CauchySeq (fun m => (u m).val n) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hp : 0 < r ^ n := zpow_pos hr n
    obtain ⟨N, hN⟩ := hc (ε * r ^ n) (mul_pos hε hp)
    refine ⟨N, fun i hi j hj => ?_⟩
    exact lt_of_mul_lt_mul_right ((pointwise (D := dist (u i) (u j)) le_rfl n).trans_lt
      (hN i hi j hj)) hp.le
  choose a ha using fun n => cauchySeq_tendsto_of_complete (hpoint n)
  have huClose (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ n, dist ((u m).val n) (a n) * r ^ n ≤ ε := by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n => ?_⟩
    apply le_of_tendsto ((tendsto_const_nhds.dist (ha n)).mul_const (r ^ n))
    exact eventually_atTop.2 ⟨N, fun j hj =>
      (pointwise (D := dist (u m) (u j)) le_rfl n).trans (hN m hm j hj).le⟩
  obtain ⟨N, hN⟩ := huClose 1 zero_lt_one
  obtain ⟨M, hM⟩ := (u N).property
  have ab : BoundedAt r a (1 + M) := by
    intro n
    have h₁ := hN N le_rfl n
    rw [dist_comm] at h₁
    calc
      ‖a n‖ * r ^ n ≤ (dist (a n) ((u N).val n) + ‖(u N).val n‖) * r ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using dist_triangle (a n) ((u N).val n) (0 : K)
      _ ≤ _ := by rw [add_mul]; exact add_le_add h₁ (hM n)
  let z : Weighted K r := ⟨a, 1 + M, ab⟩
  refine ⟨z, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := huClose (ε / 2) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have hlim : weightedDist r (u m) z ≤ ε / 2 := (weightedDist_le_iff hr (u m) z).2 (hN m hm)
  exact hlim.trans_lt (half_lt_self hε)

private theorem bound_nonneg {r M : ℝ} {a : ℤ → K} (h : BoundedAt r a M) : 0 ≤ M :=
  (by simpa only [zpow_zero, mul_one] using (norm_nonneg (a 0)).trans (by
    simpa only [zpow_zero, mul_one] using h 0))

private theorem bound_sub {r A B : ℝ} (hr : 0 < r) {a b : ℤ → K}
    (ha : BoundedAt r a A) (hb : BoundedAt r b B) :
    BoundedAt r (fun n => a n - b n) (A + B) := by
  intro n
  exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (zpow_nonneg hr.le _)).trans
    (by rw [add_mul]; exact add_le_add (ha n) (hb n))

private theorem bound_pos_of_robba {a : ℤ → K} (ha : IsRobba a) {s : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) : ∃ M, ∀ n : ℕ, ‖a n‖ * s ^ n ≤ M := by
  obtain ⟨r, hr₀, hr₁, h⟩ := ha
  obtain ⟨t, ht, ht₁⟩ := exists_between (max_lt hr₁ hs₁)
  obtain ⟨M, hM⟩ := h t ((le_max_left _ _).trans_lt ht) ht₁
  refine ⟨M, fun n => ?_⟩
  have hst : s ≤ t := (le_max_right _ _).trans ht.le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hst _) (norm_nonneg _)).trans
    (by simpa only [zpow_natCast] using hM (n : ℤ))

private def insertPositive (a : ℕ → K) (n : ℤ) : K :=
  if 0 ≤ n then a n.toNat else 0

private theorem insertPositive_nat (a : ℕ → K) (n : ℕ) :
    insertPositive a n = a n := by simp [insertPositive]

private theorem insertPositive_neg (a : ℕ → K) {n : ℤ} (hn : n < 0) :
    insertPositive a n = 0 := if_neg (not_le_of_gt hn)

private theorem insertPositive_robba {a : ℕ → K}
    (ha : ∀ r : ℝ, 0 < r → r < 1 → ∃ M, ∀ n : ℕ, ‖a n‖ * r ^ n ≤ M) :
    IsRobba (insertPositive a) := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun s hs hs₁ => ?_⟩
  obtain ⟨M, hM⟩ := ha s (by linarith) hs₁
  have hM₀ : 0 ≤ M := (norm_nonneg (a 0)).trans (by simpa using hM 0)
  refine ⟨M, fun n => ?_⟩
  cases n with
  | ofNat n =>
    change ‖insertPositive a (n : ℤ)‖ * s ^ (n : ℤ) ≤ M
    simpa only [insertPositive_nat, zpow_natCast] using hM n
  | negSucc n => simpa [insertPositive, show (Int.negSucc n : ℤ) < 0 by omega] using hM₀

private theorem summable_weight {a : ℕ → K} {r s M : ℝ} (hr : 0 < r) (hrs : r < s)
    (ha : ∀ n, ‖a n‖ * s ^ n ≤ M) : Summable (fun n : ℕ => ‖a n‖ * r ^ n) := by
  have hs := hr.trans hrs
  have hbase : |r / s| < 1 := by rw [abs_of_pos (div_pos hr hs)]; exact (div_lt_one hs).2 hrs
  refine (summable_geometric_of_abs_lt_one hbase).mul_left M |>.of_nonneg_of_le
    (fun _ => by positivity) (fun n => ?_)
  calc
    ‖a n‖ * r ^ n = (‖a n‖ * s ^ n) * (r / s) ^ n := by
      rw [div_pow]; field_simp
    _ ≤ M * (r / s) ^ n := mul_le_mul_of_nonneg_right (ha n) (by positivity)

variable [IsUltrametricDist K] [CompleteSpace K]

omit [IsUltrametricDist K] in
private theorem conv_summable {a : ℤ → K} {b : ℕ → K} {r M : ℝ} (hr : 0 < r)
    (ha : BoundedAt r a M) (hb : Summable (fun j => ‖b j‖ * r ^ j)) (n : ℤ) :
    Summable (fun j : ℕ => b j * a (n - j)) := by
  apply Summable.of_norm
  refine (hb.mul_right (M / r ^ n)).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
  have h := ha (n - j)
  rw [zpow_sub₀ hr.ne', zpow_natCast] at h
  rw [norm_mul]
  calc
    ‖b j‖ * ‖a (n - j)‖
        = (‖b j‖ * r ^ j) * (‖a (n - j)‖ * (r ^ n / r ^ j) / r ^ n) := by
          have hj : r ^ j ≠ 0 := pow_ne_zero _ hr.ne'
          have hn : r ^ n ≠ 0 := zpow_ne_zero _ hr.ne'
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity))
      (by positivity)

omit [CompleteSpace K] in
private theorem conv_bound {a : ℤ → K} {b : ℕ → K} {r M B : ℝ} (hr : 0 < r)
    (ha : BoundedAt r a M) (hB : 0 ≤ B) (hb : ∀ j, ‖b j‖ * r ^ j ≤ B) :
    BoundedAt r (convolve b a) (B * M) := by
  intro n
  apply (le_div_iff₀ (zpow_pos hr n)).1
  apply norm_tsum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg hB (bound_nonneg ha)) (zpow_nonneg hr.le _))
  intro j
  have h := ha (n - j)
  rw [zpow_sub₀ hr.ne', zpow_natCast] at h
  have hj : r ^ j ≠ 0 := pow_ne_zero _ hr.ne'
  have hn : r ^ n ≠ 0 := zpow_ne_zero _ hr.ne'
  calc
    ‖b j * a (n - j)‖ =
        (‖b j‖ * r ^ j) * (‖a (n - j)‖ * (r ^ n / r ^ j)) / r ^ n := by
      rw [norm_mul]
      field_simp
    _ ≤ _ := by
      gcongr
      exact hb j

private theorem conv_sub {r A B : ℝ} (hr : 0 < r) {a a' : ℤ → K} {b : ℕ → K}
    (ha : BoundedAt r a A) (ha' : BoundedAt r a' B)
    (hb : Summable (fun j => ‖b j‖ * r ^ j)) (n : ℤ) :
    convolve b a n - convolve b a' n = convolve b (fun n => a n - a' n) n := by
  unfold convolve
  simp_rw [mul_sub]
  exact ((conv_summable hr ha hb n).tsum_sub (conv_summable hr ha' hb n)).symm

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem good_radius {b : ℕ → K} (hb₀ : b 0 ≠ 0)
    (hb : ∀ r : ℝ, 0 < r → r < 1 → ∃ M, ∀ n : ℕ, ‖b n‖ * r ^ n ≤ M)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < 1) :
    ∃ r, r₀ < r ∧ r < 1 ∧ ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ C < ‖b d‖ * r ^ d ∧
      ∀ j : ℕ, j ≠ d → ‖b j‖ * r ^ j ≤ C := by
  let bad (ij : ℕ × ℕ) : Set ℝ := {r | 0 < r ∧
    ij.1 < ij.2 ∧ b ij.1 ≠ 0 ∧ b ij.2 ≠ 0 ∧ ‖b ij.1‖ * r ^ ij.1 = ‖b ij.2‖ * r ^ ij.2}
  have hbad (ij : ℕ × ℕ) : (bad ij).Subsingleton := by
    intro r hr s hs
    obtain ⟨hr, hij, hbi, hbj, heqr⟩ := hr
    obtain ⟨hs, _, _, _, heqs⟩ := hs
    obtain ⟨m, hm, hpos⟩ : ∃ m : ℕ, ij.2 = ij.1 + m ∧ 0 < m :=
      ⟨ij.2 - ij.1, by omega, by omega⟩
    have aux {t : ℝ} (ht : 0 < t) (heq : ‖b ij.1‖ * t ^ ij.1 = ‖b ij.2‖ * t ^ ij.2) :
        ‖b ij.1‖ = ‖b ij.2‖ * t ^ m := by
      have hp : t ^ ij.2 = t ^ ij.1 * t ^ m := by rw [hm, pow_add]
      rw [hp] at heq
      apply mul_right_cancel₀ (pow_ne_zero _ ht.ne')
      calc
        _ = ‖b ij.2‖ * (t ^ ij.1 * t ^ m) := heq
        _ = _ := by ring
    apply (pow_left_strictMonoOn₀ (show m ≠ 0 by omega)).injOn hr.le hs.le
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hbj) ((aux hr heqr).symm.trans (aux hs heqs))
  have hcount : (⋃ ij, bad ij).Countable := countable_iUnion fun ij => (hbad ij).countable
  obtain ⟨r, hr, hgood⟩ : ∃ r ∈ Ioo r₀ 1, r ∉ ⋃ ij, bad ij := by
    by_contra! h
    exact (not_le_of_gt hr₁) (Cardinal.Real.Ioo_countable_iff.mp (hcount.mono h))
  have hpos := hr₀.trans hr.1
  obtain ⟨s, hrs, hs⟩ := exists_between hr.2
  obtain ⟨M, hM⟩ := hb s (hpos.trans hrs) hs
  have hsum := summable_weight hpos hrs hM
  have hb₀' : 0 < ‖b 0‖ := norm_pos_iff.mpr hb₀
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hsum.tendsto_atTop_zero.eventually_lt_const (show 0 < ‖b 0‖ / 2 by positivity))
  let g (j : ℕ) := ‖b j‖ * r ^ j
  obtain ⟨d, hd, hmax⟩ := (Finset.range (N + 1)).exists_max_image g (by simp)
  have hδ : ‖b 0‖ ≤ g d := by simpa [g] using hmax 0 (by simp)
  have hδ₀ := hb₀'.trans_le hδ
  let g' (j : ℕ) := if j = d then 0 else g j
  have hstrict (j : ℕ) (hj : j ∈ Finset.range (N + 1)) : g' j < g d := by
    by_cases h : j = d
    · simpa [g', h] using hδ₀
    change (if j = d then 0 else g j) < g d
    rw [if_neg h]
    refine lt_of_le_of_ne (hmax j hj) fun eq => ?_
    have hd₀ : b d ≠ 0 := fun hd => by simp [g, hd] at hδ₀
    have hj₀ : b j ≠ 0 := fun hj => by simp [g, hj, ← eq] at hδ₀
    obtain hjd | hdj := lt_or_gt_of_ne h
    · exact hgood (mem_iUnion.mpr ⟨(j, d), hpos, hjd, hj₀, hd₀, eq⟩)
    · exact hgood (mem_iUnion.mpr ⟨(d, j), hpos, hdj, hd₀, hj₀, eq.symm⟩)
  obtain ⟨e, he, hem⟩ := (Finset.range (N + 1)).exists_max_image g' (by simp)
  refine ⟨r, hr.1, hr.2, d, max (‖b 0‖ / 2) (g' e), le_max_of_le_left (by positivity),
    max_lt ((half_lt_self hb₀').trans_le hδ) (hstrict e he), fun j hj => ?_⟩
  by_cases h : j ∈ Finset.range (N + 1)
  · exact (show g j ≤ g' e by simpa [g', hj] using hem j h).trans (le_max_right _ _)
  · exact (hN j (by simp only [Finset.mem_range, not_lt] at h; omega)).le.trans
      (le_max_left _ _)

/-- A uniquely dominant coefficient gives an inverse by contraction. -/
private theorem divide_at_radius {b : ℕ → K} {f : ℤ → K} {r M C : ℝ}
    (hr : 0 < r) (hf : BoundedAt r f M) (hb : Summable (fun j => ‖b j‖ * r ^ j))
    (d : ℕ) (hC : 0 ≤ C) (hdom : C < ‖b d‖ * r ^ d)
    (hrest : ∀ j : ℕ, j ≠ d → ‖b j‖ * r ^ j ≤ C) :
    ∃ z : ℤ → K, (∃ B, BoundedAt r z B) ∧ convolve b z = f := by
  classical
  let δ := ‖b d‖ * r ^ d
  have hδ : 0 < δ := hC.trans_lt hdom
  have hd : b d ≠ 0 := fun h => by simp [δ, h] at hδ
  let b' (j : ℕ) := if j = d then 0 else b j
  have hb' : Summable (fun j => ‖b' j‖ * r ^ j) := by
    apply hb.of_nonneg_of_le (fun _ => by positivity)
    intro j
    by_cases h : j = d
    · simpa [b', h] using (show 0 ≤ ‖b j‖ * r ^ j by positivity)
    · simp [b', h]
  have hb'Bound (j : ℕ) : ‖b' j‖ * r ^ j ≤ C := by
    by_cases h : j = d
    · simpa [b', h] using hC
    · simpa [b', h] using hrest j h
  have hshift (v : ℤ → K) (n : ℤ) :
      ‖v (n + d) / b d‖ * r ^ n = (‖v (n + d)‖ * r ^ (n + d : ℤ)) / δ := by
    have hp : r ^ d ≠ 0 := pow_ne_zero _ hr.ne'
    rw [norm_div, zpow_add₀ hr.ne', zpow_natCast]
    unfold δ
    field_simp
  let : MetricSpace (Weighted K r) := weightedMetric r hr
  let : CompleteSpace (Weighted K r) := weightedComplete hr
  let : Nonempty (Weighted K r) := ⟨⟨fun _ => 0, 0, fun _ => by simp⟩⟩
  let F (a : Weighted K r) : Weighted K r :=
    ⟨fun n => (f (n + d) - convolve b' a.val (n + d)) / b d, by
      obtain ⟨A, hA⟩ := a.property
      have hg := bound_sub hr hf (conv_bound hr hA hC hb'Bound)
      exact ⟨(M + C * A) / δ, fun n => (hshift (fun i => f i - convolve b' a.val i) n).le.trans
        (div_le_div_of_nonneg_right (hg (n + d)) hδ.le)⟩⟩
  let q : ℝ≥0 := ⟨C / δ, div_nonneg hC hδ.le⟩
  have hF : ContractingWith q F := by
    refine ⟨(show C / δ < 1 from (div_lt_one hδ).mpr hdom), LipschitzWith.of_dist_le_mul ?_⟩
    intro a a'
    change weightedDist r (F a) (F a') ≤ (C / δ) * weightedDist r a a'
    apply (weightedDist_le_iff hr (F a) (F a')).2
    intro n
    obtain ⟨A, hA⟩ := a.property
    obtain ⟨A', hA'⟩ := a'.property
    have hdif : BoundedAt r (fun n => a.val n - a'.val n) (weightedDist r a a') := by
      intro n
      simpa only [dist_eq_norm] using (weightedDist_le_iff hr a a').1 le_rfl n
    have hsub (i : ℤ) := conv_sub hr hA hA' hb' i
    have hbnd := conv_bound hr hdif hC hb'Bound (n + d)
    change dist ((f (n + d) - convolve b' a.val (n + d)) / b d)
        ((f (n + d) - convolve b' a'.val (n + d)) / b d) * r ^ n ≤ _
    rw [dist_eq_norm, ← sub_div, show
      f (n + d) - convolve b' a.val (n + d) - (f (n + d) - convolve b' a'.val (n + d)) =
        -(convolve b' a.val (n + d) - convolve b' a'.val (n + d)) by abel,
      hsub, neg_div, norm_neg, hshift]
    exact (div_le_div_of_nonneg_right hbnd hδ.le).trans_eq (by ring)
  let z := hF.fixedPoint F
  have hz := hF.fixedPoint_isFixedPt
  obtain ⟨B, hB⟩ := z.property
  refine ⟨z.val, ⟨B, hB⟩, funext fun n => ?_⟩
  have hn := congrArg (fun a : Weighted K r => a.val (n - d)) hz.eq
  change (f ((n - d : ℤ) + d) - convolve b' z.val ((n - d : ℤ) + d)) / b d =
    z.val (n - d) at hn
  rw [sub_add_cancel, div_eq_iff hd] at hn
  have hsum (j : ℕ) : b j * z.val (n - j) =
      (if j = d then b d * z.val (n - d) else 0) + b' j * z.val (n - j) := by
    by_cases h : j = d <;> simp [b', h]
  have hs₁ := hasSum_ite_eq d (b d * z.val (n - d))
  calc
    convolve b z.val n =
        ∑' j : ℕ, ((if j = d then b d * z.val (n - d) else 0) + b' j * z.val (n - j)) :=
      tsum_congr hsum
    _ = b d * z.val (n - d) + convolve b' z.val n := by
      simpa only [convolve, hs₁.tsum_eq] using
        hs₁.summable.tsum_add (conv_summable hr hB hb' n)
    _ = f n := by rw [mul_comm (b d), ← hn, sub_add_cancel]


private def analyticPositive (b : ℕ → K) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ B, ∀ n : ℕ, ‖b n‖ * r ^ n ≤ B

omit [CompleteSpace K] in
private theorem analyticPositive_recurse {p : ℕ} (hp : 1 < p) {σ : K →+* K}
    (hσ : ∀ a, ‖σ a‖ = ‖a‖) {b f : ℕ → K} (a₀ : K) (hD : ∃ D, ∀ j, ‖b j‖ ≤ D)
    (hf : analyticPositive f) : analyticPositive (recurse p hp σ b f a₀) := by
  intro r hr hr₁
  obtain ⟨D, hD⟩ := hD
  have hD₀ := (norm_nonneg _).trans (hD 0)
  obtain ⟨B, hB⟩ := hf r hr hr₁
  have lim : Tendsto (fun n : ℕ => D * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul D
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lim.eventually_lt_const zero_lt_one)
  let a := recurse p hp σ b f a₀
  let A := max B (∑ i ∈ Finset.range (2 * N + 1), ‖a i‖ * r ^ i)
  have hA₀ : 0 ≤ A :=
    le_max_of_le_right (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨A, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2 * N + 1
    · exact (Finset.single_le_sum (fun i _ => mul_nonneg (norm_nonneg (a i))
          (pow_nonneg hr.le i)) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    have hn₀ : n ≠ 0 := by omega
    have ha_eq : a n = f n + ∑ j : Fin (n + 1),
        if p ∣ n - j.val then b j.val * σ (a ((n - j.val) / p)) else 0 := by
      change recurse p hp σ b f a₀ n = _
      rw [recurse, dif_neg hn₀]
    apply (le_div_iff₀ (pow_pos hr n)).1
    change ‖a n‖ ≤ _
    rw [ha_eq]
    apply (norm_add_le_max _ _).trans
    apply max_le ((le_div_iff₀ (pow_pos hr n)).2 ((hB n).trans (le_max_left _ _)))
    apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro j _
    split_ifs
    · let m := (n - j.val) / p
      have hm : m < n := (Nat.div_le_div_right (Nat.sub_le _ _)).trans_lt
        (Nat.div_lt_self (Nat.pos_of_ne_zero hn₀) hp)
      have hmle : 2 * m ≤ n := by
        have h₁ : p * m ≤ n - j.val := Nat.mul_div_le _ _
        exact (Nat.mul_le_mul_right m (show 2 ≤ p by omega)).trans
          (h₁.trans (Nat.sub_le _ _))
      have hmn : N ≤ n - m := by omega
      apply (le_div_iff₀ (pow_pos hr n)).2
      rw [norm_mul, hσ]
      calc
        ‖b j.val‖ * ‖a m‖ * r ^ n =
            (‖b j.val‖ * r ^ (n - m)) * (‖a m‖ * r ^ m) := by
          have hpow : r ^ n = r ^ (n - m) * r ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hm.le]
          rw [hpow]
          ring
        _ ≤ (D * r ^ (n - m)) * A := by
          gcongr
          · exact hD _
          · exact ih m hm
        _ ≤ A := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hN _ hmn).le hA₀
    · simpa using (div_nonneg hA₀ (pow_nonneg hr.le n))

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem normBound_of_finiteSupport {b : ℕ → K}
    (h : ∃ d, ∀ j > d, b j = 0) : ∃ D, ∀ j, ‖b j‖ ≤ D := by
  obtain ⟨d, hd⟩ := h
  use ∑ i ∈ Finset.range (d + 1), ‖b i‖
  intro j
  by_cases hj : j ≤ d
  · exact Finset.single_le_sum (fun i _ => norm_nonneg (b i)) (Finset.mem_range.mpr (by omega))
  · rw [hd j (by omega), norm_zero]
    exact Finset.sum_nonneg fun i _ => norm_nonneg (b i)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem frob_insertPositive_neg (p : ℕ) (hp : 1 < p) (σ : K →+* K)
    (a : ℕ → K) {n : ℤ} (hn : n < 0) : frob p σ (insertPositive a) n = 0 := by
  unfold frob
  split_ifs
  · rw [insertPositive_neg a (Int.ediv_neg_of_neg_of_pos hn (by omega)), map_zero]
  · rfl

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem conv_frob_insertPositive_nat (p : ℕ) (hp : 1 < p) (σ : K →+* K)
    (a b : ℕ → K) (n : ℕ) :
    convolve b (frob p σ (insertPositive a)) (n : ℤ) =
      ∑ j : Fin (n + 1), if p ∣ n - j.val then b j.val * σ (a ((n - j.val) / p)) else 0 := by
  let q (j : ℕ) := if p ∣ n - j then b j * σ (a ((n - j) / p)) else 0
  change convolve b (frob p σ (insertPositive a)) (n : ℤ) = ∑ j : Fin (n + 1), q j
  unfold convolve
  rw [tsum_eq_sum (s := Finset.range (n + 1)), Fin.sum_univ_eq_sum_range q]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [← Int.ofNat_sub hj']
    simp only [q, frob, Int.natCast_dvd_natCast, ← Int.natCast_div, insertPositive_nat]
    split_ifs <;> simp
  · intro j hj
    have hneg : (n : ℤ) - j < 0 := by
      simp only [Finset.mem_range, not_lt] at hj
      omega
    rw [frob_insertPositive_neg p hp σ a hneg, mul_zero]

private theorem solve_positive {p : ℕ} (hp : 1 < p) {σ : K →+* K}
    (hσ : ∀ a, ‖σ a‖ = ‖a‖) {b : ℕ → K}
    (hb : ∃ d, ∀ j > d, b j = 0) (hb₀ : ‖b 0‖ < 1)
    {g : ℤ → K} (hg : IsRobba g) (hgneg : ∀ n : ℤ, n < 0 → g n = 0) :
    ∃ x : ℤ → K, IsRobba x ∧ ∀ n : ℤ, convolve b (frob p σ x) n - x n = g n := by
  let F (x : K) := b 0 * σ x - g 0
  have hF : ContractingWith ‖b 0‖₊ F := by
    refine ⟨hb₀, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖b 0 * σ x - g 0 - (b 0 * σ y - g 0)‖ ≤ ‖b 0‖ * ‖x - y‖
    rw [show b 0 * σ x - g 0 - (b 0 * σ y - g 0) = b 0 * (σ x - σ y) by ring,
      ← map_sub, norm_mul, hσ]
  let a₀ := hF.fixedPoint F
  have ha₀ : b 0 * σ a₀ - g 0 = a₀ := hF.fixedPoint_isFixedPt.eq
  let a := recurse p hp σ b (fun n => -g n) a₀
  have ha : analyticPositive a := analyticPositive_recurse hp hσ a₀ (normBound_of_finiteSupport hb)
    fun r hr hr₁ => by
      obtain ⟨M, hM⟩ := bound_pos_of_robba hg hr hr₁
      exact ⟨M, fun n => by simpa only [norm_neg] using hM n⟩
  refine ⟨insertPositive a, insertPositive_robba ha, fun n => ?_⟩
  cases n with
  | ofNat n =>
    change convolve b (frob p σ (insertPositive a)) (n : ℤ) -
      insertPositive a (n : ℤ) = g (n : ℤ)
    have hc := conv_frob_insertPositive_nat p hp σ a b n
    rw [hc, insertPositive_nat]
    by_cases hn : n = 0
    · subst n
      have h0 : a 0 = a₀ := by change recurse p hp σ b _ a₀ 0 = a₀; rw [recurse, dif_pos rfl]
      have he : b 0 * σ a₀ - a₀ = g 0 := by
        apply sub_eq_iff_eq_add.mpr
        rw [add_comm]
        exact sub_eq_iff_eq_add.mp ha₀
      simpa [Fin.sum_univ_one, h0] using he
    · have heq : a n = -g n + ∑ j : Fin (n + 1),
          if p ∣ n - j.val then b j.val * σ (a ((n - j.val) / p)) else 0 := by
        change recurse p hp σ b _ a₀ n = _
        rw [recurse, dif_neg hn]
      rw [heq]
      abel
  | negSucc n =>
    have hn : Int.negSucc n < 0 := by omega
    rw [hgneg _ hn, insertPositive_neg a hn, sub_zero]
    unfold convolve
    have h (j : ℕ) : b j * frob p σ (insertPositive a) (Int.negSucc n - j) = 0 := by
      rw [frob_insertPositive_neg p hp σ a (by omega), mul_zero]
    simp_rw [h, tsum_zero]

/-- Integrating the negative part of the quotient leaves a nonnegative series. -/
private theorem integrate_negative [CharZero K]
    (hInt : ∀ n : ℕ, n ≠ 0 → ‖(n : K)⁻¹‖ ≤ n)
    {b : ℕ → K} (hb₀ : b 0 ≠ 0) (hb : analyticPositive b)
    {f : ℤ → K} (hf : IsRobba f) :
    ∃ y : ℤ → K, IsRobba y ∧
      IsRobba (fun n => f n + convolve b (euler y) n) ∧
      ∀ n : ℤ, n < 0 → f n + convolve b (euler y) n = 0 := by
  obtain ⟨r₀, hr₀, hr₁, h⟩ := hf
  obtain ⟨r, hrr, hr₁', d, C, hC, hdom, hrest⟩ := good_radius hb₀ hb hr₀ hr₁
  have hr := hr₀.trans hrr
  have hsum : Summable (fun j => ‖b j‖ * r ^ j) := by
    obtain ⟨s, hs, hs₁⟩ := exists_between hr₁'
    obtain ⟨M, hM⟩ := hb s (hr.trans hs) hs₁
    exact summable_weight hr hs hM
  obtain ⟨A, hA⟩ := h r hrr hr₁'
  obtain ⟨z, ⟨B, hB⟩, hz⟩ := divide_at_radius hr hA hsum d hC hdom hrest
  have hB₀ := bound_nonneg hB
  let y (n : ℤ) : K := if n < 0 then -z n / (n : K) else 0
  have he (n : ℤ) : euler y n = if n < 0 then -z n else 0 := by
    unfold euler y
    split_ifs with hn
    · have hne : (n : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_lt hn)
      field_simp [hne]
    · exact mul_zero _
  have hy : IsRobba y := by
    refine ⟨r, hr, hr₁', fun s hs hs₁ => ?_⟩
    have hs₀ := hr.trans hs
    have hrs : r / s < 1 := (div_lt_one hs₀).2 hs
    obtain ⟨M, hM⟩ := (tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr.le hs₀.le)
      hrs).bddAbove_range
    have hM₀ : 0 ≤ M := by simpa only [Nat.cast_zero, zero_mul] using hM (mem_range_self 0)
    refine ⟨B * M, fun n => ?_⟩
    cases n with
    | ofNat n =>
      change ‖y (n : ℤ)‖ * s ^ (n : ℤ) ≤ B * M
      have hn : ¬ (n : ℤ) < 0 := not_lt_of_ge (Int.natCast_nonneg n)
      simpa [y, hn] using (mul_nonneg hB₀ hM₀)
    | negSucc n =>
      let m := n + 1
      have hneg : Int.negSucc n = -(m : ℤ) := by dsimp [m]; omega
      have hn : Int.negSucc n < 0 := by omega
      have hm : m ≠ 0 := by omega
      unfold y
      rw [if_pos hn, hneg, Int.cast_neg, Int.cast_natCast, div_neg, neg_div, neg_neg,
        norm_div, div_eq_mul_inv, ← norm_inv, zpow_neg, zpow_natCast]
      have hx := hB (-(m : ℤ))
      rw [zpow_neg, zpow_natCast] at hx
      calc
        ‖z (- (m : ℤ))‖ * ‖(m : K)⁻¹‖ * (s ^ m)⁻¹ =
            (‖z (- (m : ℤ))‖ * (r ^ m)⁻¹) * (‖(m : K)⁻¹‖ * (r / s) ^ m) := by
          rw [div_pow]
          have h₁ : r ^ m ≠ 0 := pow_ne_zero _ hr.ne'
          have h₂ : s ^ m ≠ 0 := pow_ne_zero _ hs₀.ne'
          field_simp
        _ ≤ B * M := by
          apply mul_le_mul hx _ (by positivity) hB₀
          exact (mul_le_mul_of_nonneg_right (hInt m hm) (by positivity)).trans
            (hM (mem_range_self m))
  have heBound (s : ℝ) (hs : r < s) : BoundedAt s (euler y) B := by
    have hs₀ := hr.trans hs
    intro n
    rw [he]
    split_ifs with hn
    · rw [norm_neg]
      apply le_trans _ (hB n)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hn' : n = -(n.natAbs : ℤ) := by omega
      rw [hn', zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_le_inv₀ (pow_pos hs₀ _) (pow_pos hr _) |>.2 (by gcongr)
    · simpa using hB₀
  refine ⟨y, hy, ⟨r, hr, hr₁', fun s hs hs₁ => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨M, hM⟩ := h s (hrr.trans hs) hs₁
    obtain ⟨D, hD⟩ := hb s (hr.trans hs) hs₁
    have hD₀ : 0 ≤ D := (norm_nonneg _).trans (by simpa using hD 0)
    have hc := conv_bound (hr.trans hs) (heBound s hs) hD₀ hD
    exact ⟨M + D * B, fun n => (mul_le_mul_of_nonneg_right (norm_add_le _ _) (zpow_nonneg (hr.trans hs).le _)).trans
      (by rw [add_mul]; exact add_le_add (hM n) (hc n))⟩
  · have hc : convolve b (euler y) n = -convolve b z n := by
      unfold convolve
      rw [← tsum_neg]
      apply tsum_congr
      intro j
      have hj : n - (j : ℤ) < 0 := by omega
      rw [he, if_pos hj, mul_neg]
    rw [hc, hz, add_neg_cancel]

end Analytic


section Witt

open MonoidWithZeroHom

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

private def normBase : (WithZero (Multiplicative ℤ)) →*₀ ℝ≥0 :=
  WithZeroMulInt.toNNReal (e := (p : ℝ≥0)) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

private theorem normBase_strictMono : StrictMono (normBase p) :=
  WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < p by
    exact_mod_cast (Fact.out : p.Prime).one_lt)

private theorem normBase_exp (z : ℤ) : ((normBase p (WithZero.exp z) : ℝ≥0) : ℝ) = (p : ℝ) ^ z := by
  unfold normBase WithZero.exp
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp

private theorem norm_coeff (x : Coeff p k) :
    ‖x‖ = normBase p ((wittPrime p k).valuation _ x.ofVal) := by
  change (↑(normBase p (ValueGroup₀.embedding ((Valued.v :
    Valuation (Coeff p k) (WithZero (Multiplicative ℤ))).restrict x))) : ℝ) = _
  rw [Valuation.embedding_restrict]
  rfl

private theorem norm_emb (a : WittVector p k) :
    ‖algebraMap (WittVector p k) (Coeff p k) a‖ =
      normBase p ((wittPrime p k).intValuation a) := by
  rw [norm_coeff]
  rw [WithVal.algebraMap_right_apply, WithVal.ofVal_toVal,
    (wittPrime p k).valuation_of_algebraMap]

private theorem norm_emb_le_one (a : WittVector p k) :
    ‖algebraMap (WittVector p k) (Coeff p k) a‖ ≤ 1 := by
  rw [norm_emb, ← NNReal.coe_one, NNReal.coe_le_coe, ← map_one (normBase p)]
  exact (normBase_strictMono p).monotone ((wittPrime p k).intValuation_le_one a)

private theorem norm_emb_unit {a : WittVector p k} (ha : IsUnit a) :
    ‖algebraMap (WittVector p k) (Coeff p k) a‖ = 1 := by
  rw [norm_emb]
  have h : a ∉ (wittPrime p k).asIdeal := by
    intro H
    exact (wittPrime p k).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ H ha)
  rw [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr h, map_one, NNReal.coe_one]

private theorem norm_p : ‖(p : Coeff p k)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (WittVector p k) (Coeff p k)), norm_emb,
    (wittPrime p k).intValuation_singleton (WittVector.irreducible (p := p) (k := k)).ne_zero rfl,
    normBase_exp, zpow_neg_one]

private theorem norm_emb_le_pow_iff (a : WittVector p k) (n : ℕ) :
    ‖algebraMap (WittVector p k) (Coeff p k) a‖ ≤ ((p : ℝ)⁻¹) ^ n ↔
      a ∈ (wittPrime p k).asIdeal ^ n := by
  rw [norm_emb, ← (wittPrime p k).intValuation_le_pow_iff_mem,
    show ((p : ℝ)⁻¹) ^ n = (p : ℝ) ^ (-(n : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow],
    ← normBase_exp p, NNReal.coe_le_coe, (normBase_strictMono p).le_iff_le]

private theorem sigma_emb (a : WittVector p k) :
    sigma p k (algebraMap (WittVector p k) (Coeff p k) a) =
      algebraMap (WittVector p k) (Coeff p k) (WittVector.frobeniusEquiv p k a) := by
  simp only [sigma, WithVal.map_apply, WithVal.algebraMap_right_apply,
    WittVector.FractionRing.frobeniusRingHom, RingEquiv.coe_toRingHom,
    WittVector.FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap]

private theorem norm_sigma (x : Coeff p k) : ‖sigma p k x‖ = ‖x‖ := by
  have h (a : WittVector p k) :
      ‖sigma p k (algebraMap (WittVector p k) (Coeff p k) a)‖ =
        ‖algebraMap (WittVector p k) (Coeff p k) a‖ := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨n, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha
    simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    have hu : IsUnit (WittVector.frobeniusEquiv p k (u : WittVector p k)) :=
      u.isUnit.map (WittVector.frobeniusEquiv p k).toRingHom
    rw [sigma_emb, norm_emb_unit p k hu, norm_emb_unit p k u.isUnit]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (WittVector p k) x
  simp only [map_div₀, norm_div, h]

private theorem norm_inv_nat (n : ℕ) (hn : n ≠ 0) : ‖(n : Coeff p k)⁻¹‖ ≤ (n : ℝ) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hm₀ : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hunit : IsUnit (m : WittVector p k) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change WittVector.constantCoeff (m : WittVector p k) ≠ 0
    rw [map_natCast]
    exact fun h => hm ((CharP.cast_eq_zero_iff k p m).mp h)
  have hnorm : ‖(m : Coeff p k)‖ = 1 := by
    rw [← map_natCast (algebraMap (WittVector p k) (Coeff p k)), norm_emb_unit p k hunit]
  simp only [Nat.cast_mul, Nat.cast_pow, norm_inv, norm_mul, norm_pow, norm_p, hnorm, mul_one,
    inv_pow, inv_inv]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hm₀)

private theorem exists_emb_of_norm_le_one (x : Coeff p k) (hx : ‖x‖ ≤ 1) :
    ∃ a : WittVector p k, algebraMap (WittVector p k) (Coeff p k) a = x := by
  rw [norm_coeff, ← NNReal.coe_one, NNReal.coe_le_coe, ← map_one (normBase p),
    (normBase_strictMono p).le_iff_le] at hx
  obtain ⟨a, b, hab⟩ := (wittPrime p k).exists_primeCompl_mul_eq_of_integer x.ofVal hx
  have hunit : IsUnit (b : WittVector p k) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    intro h
    exact b.property ((WittVector.mem_span_p_iff_coeff_zero_eq_zero _).2 h)
  obtain ⟨u, hu⟩ := hunit
  refine ⟨a * ↑u⁻¹, WithVal.ofVal_injective _ ?_⟩
  simp only [map_mul, WithVal.ofVal_mul, WithVal.algebraMap_right_apply]
  have hmul : ((algebraMap (WittVector p k) (FractionRing (WittVector p k))) ↑u) *
      (algebraMap (WittVector p k) (FractionRing (WittVector p k))) ↑u⁻¹ = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc
    _ = (x.ofVal * algebraMap (WittVector p k) _ ↑u) *
        algebraMap (WittVector p k) _ ↑u⁻¹ := by rw [hu, hab]
    _ = x.ofVal := by rw [mul_assoc, hmul, mul_one]

private theorem charZero_witt : CharZero (Coeff p k) := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero (R := Coeff p k)).mpr
  intro q hq
  by_cases heq : q = p
  · subst q
    intro h
    have hn := norm_p p k
    rw [h, norm_zero] at hn
    exact (inv_ne_zero (show (p : ℝ) ≠ 0 by exact_mod_cast hq.ne_zero)) hn.symm
  · have hq' : ¬ p ∣ q := fun h => heq ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).mp h).symm
    have hunit : IsUnit (q : WittVector p k) := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change WittVector.constantCoeff (q : WittVector p k) ≠ 0
      rw [map_natCast]
      exact fun h => hq' ((CharP.cast_eq_zero_iff k p q).mp h)
    simpa only [map_natCast] using (hunit.map (algebraMap (WittVector p k) (Coeff p k))).ne_zero

private theorem complete_witt : CompleteSpace (Coeff p k) := by
  let I := (wittPrime p k).asIdeal
  let : WithIdeal (WittVector p k) := ⟨I⟩
  have hI : IsAdic I := rfl
  have : CompleteSpace (WittVector p k) := hI.isPrecomplete_iff.mp
    (inferInstanceAs (IsPrecomplete (Ideal.span {(p : WittVector p k)}) (WittVector p k)))
  have qpos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have qlt : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (show 0 < (p : ℝ) by exact_mod_cast (Fact.out : p.Prime).pos)).2 (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine UniformSpace.complete_of_cauchySeq_tendsto fun s hs => ?_
  have hs' := Metric.cauchySeq_iff.mp hs
  obtain ⟨N, hN⟩ := hs' 1 zero_lt_one
  choose a ha using fun m : ℕ => exists_emb_of_norm_le_one p k (s (m + N) - s N)
    (by simpa only [← dist_eq_norm] using (hN (m + N) (by omega) N le_rfl).le)
  have hdist (i j : ℕ) : ‖algebraMap (WittVector p k) (Coeff p k) (a i - a j)‖ =
      dist (s (i + N)) (s (j + N)) := by rw [map_sub, ha, ha, dist_eq_norm]; congr 1; abel
  have hc : CauchySeq a := by
    refine hI.hasBasis_nhds_zero.uniformity_of_nhds_zero.cauchySeq_iff.mpr fun n _ => ?_
    obtain ⟨J, hJ⟩ := hs' ((p : ℝ)⁻¹ ^ n) (pow_pos qpos n)
    exact ⟨J, fun i hi j hj => (norm_emb_le_pow_iff p k _ n).mp
      (by rw [hdist]; exact (hJ _ (by omega) _ (by omega)).le)⟩
  obtain ⟨a₀, h₀⟩ := cauchySeq_tendsto_of_complete hc
  let a₀' := algebraMap (WittVector p k) (Coeff p k) a₀
  refine ⟨s N + a₀', (tendsto_add_atTop_iff_nat N).mp ?_⟩
  have hclose : ∀ n, ∃ M, ∀ m ≥ M, a m - a₀ ∈ I ^ n := by
    simpa [sub_eq_neg_add] using (hI.hasBasis_nhds a₀).tendsto_right_iff.mp h₀
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one qpos.le qlt
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hq.eventually_lt_const hε)
  obtain ⟨M, hM⟩ := hclose n
  refine ⟨M, fun m hm => ?_⟩
  have he : s (m + N) - (s N + a₀') = algebraMap (WittVector p k) (Coeff p k) (a m - a₀) := by
    rw [map_sub, ha]
    change _ = (s (m + N) - s N) - a₀'
    ring
  rw [dist_eq_norm, he]
  exact ((norm_emb_le_pow_iff p k _ n).2 (hM m hm)).trans_lt (hn n le_rfl)

end Witt

end

end OMA.S_mo_390160

open OMA.S_mo_390160
open scoped OMA.S_mo_390160

theorem OMA.solution : type_of% @OMA.S_mo_390160.main := by
  intro p hp k hk hc hperfect E hmonic hdeg hE f hf
  let : CompleteSpace (Coeff p k) := complete_witt p k
  let : CharZero (Coeff p k) := charZero_witt p k
  let b := normalized p k E
  let c := fun j => (p : Coeff p k) * b j
  have hE₀ : E.coeff 0 ≠ 0 := fun h => hE.notMem (h ▸ Ideal.zero_mem _)
  have hE₀' : algebraMap (WittVector p k) (Coeff p k) (E.coeff 0) ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective (WittVector p k) (Coeff p k)).ne hE₀
  have hb₀ : b 0 = 1 := div_self hE₀'
  have hb : ∃ d, ∀ j > d, b j = 0 := by
    refine ⟨E.natDegree, fun j hj => ?_⟩
    simp [b, normalized, Polynomial.coeff_eq_zero_of_natDegree_lt hj]
  have hcFinite : ∃ d, ∀ j > d, c j = 0 := by
    obtain ⟨d, hd⟩ := hb
    exact ⟨d, fun j hj => by simp [c, hd j hj]⟩
  have hc₀ : ‖c 0‖ < 1 := by
    rw [show c 0 = p by simp [c, hb₀], norm_p]
    exact (inv_lt_one₀ (show 0 < (p : ℝ) by exact_mod_cast (Fact.out : p.Prime).pos)).2 (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hl₀ : lambda p k E 0 = 1 := by unfold lambda; rw [recurse, dif_pos rfl]
  have hl : analyticPositive (lambda p k E) :=
    analyticPositive_recurse hp.out.one_lt (norm_sigma p k) 1 (normBound_of_finiteSupport hb)
      (fun _ _ _ => ⟨0, by simp⟩)
  obtain ⟨y, hy, hg, hgneg⟩ := integrate_negative (norm_inv_nat p k) (by rw [hl₀]; exact one_ne_zero)
    hl hf
  obtain ⟨x, hx, he⟩ := solve_positive hp.out.one_lt (norm_sigma p k) hcFinite hc₀ hg hgneg
  refine ⟨x, y, hx, hy, fun n => ?_⟩
  change convolve c (frob p (sigma p k) x) n - x n - convolve (lambda p k E) (euler y) n = f n
  rw [he, add_sub_cancel_right]
