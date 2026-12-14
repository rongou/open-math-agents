import OMAStatements.S_mo_326081

/- Crux. For all real p,q with 1 < p and 1 < q there exists a real K > 0
such that for every type E with a measurable space, every measure μ on E,
every finite set S of integers, every family a : ℤ → ℝ of nonnegative numbers
and every family h : ℤ → E → ℝ satisfying, for all i ∈ S,
μ {x | h i x ≠ 0} ≤ 2 ^ (i : ℝ) and ∀ x, |h i x| ≤ a i,
the Lorentz norm with exponents p and q of x ↦ ∑ i ∈ S, h i x is at most
ofReal (K * (∑ i ∈ S, (2 ^ ((i : ℝ) / p) * a i) ^ q) ^ (1 / q)).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open OMA.S_mo_326081

noncomputable section
namespace Lorentz

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {p q : ℝ}

def wt (r : ℝ) (i : ℤ) := (2 : ℝ) ^ ((i : ℝ) * r)
def geo (r : ℝ) := (1 - (2 : ℝ) ^ (-r))⁻¹

lemma wt_pos (r : ℝ) (i : ℤ) : 0 < wt r i := by unfold wt; positivity

lemma wt_add (r : ℝ) (i j : ℤ) : wt r (i+j) = wt r i * wt r j := by
  simp only [wt, Int.cast_add, add_mul, Real.rpow_add (by norm_num : (0:ℝ) < 2)]

lemma wt_sub (r : ℝ) (i j : ℤ) : wt r (i-j) = wt r i / wt r j := by
  simp only [wt, Int.cast_sub, sub_mul, Real.rpow_sub (by norm_num : (0:ℝ) < 2)]

lemma decay {r : ℝ} (hr : 0 < r) : (2 : ℝ) ^ (-r) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

lemma geo_pos {r : ℝ} (hr : 0 < r) : 0 < geo r :=
  inv_pos.mpr (sub_pos.mpr (decay hr))

lemma geo_sum {r : ℝ} (hr : 0 < r) (S : Finset ℤ) (k : ℤ)
    (h : ∀ i ∈ S, i ≤ k) : ∑ i ∈ S, wt r (i-k) ≤ geo r := by
  let f : ℤ → ℕ := fun i => (k-i).toNat
  have hi : Set.InjOn f (S : Set ℤ) := by
    intro i hi j hj he
    have := h i hi
    have := h j hj
    unfold f at he
    omega
  calc
    _ = ∑ n ∈ S.image f, ((2:ℝ) ^ (-r)) ^ n := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hk : ((f i : ℕ) : ℝ) = (k:ℝ) - i := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (h i hi))
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), hk, wt, Int.cast_sub]
      congr 1
      ring
    _ ≤ _ := by
      have H := hasSum_geometric_of_lt_one (by positivity) (decay hr)
      rw [geo, ← H.tsum_eq]
      exact H.summable.sum_le_tsum _ (fun _ _ => by positivity)

/- The row and column sums of the geometric weights are uniformly bounded.
Jensen's inequality therefore bounds the weighted tails on every finite set. -/
lemma geo_rev {r : ℝ} (hr : 0 < r) (S : Finset ℤ) (k : ℤ)
    (h : ∀ i ∈ S, k ≤ i) : ∑ i ∈ S, wt r (k-i) ≤ geo r := by
  have H := geo_sum hr (S.image (fun i => -i)) (-k) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact neg_le_neg (h i hi))
  rw [Finset.sum_image (by exact neg_injective.injOn)] at H
  simpa only [neg_sub_neg] using H

lemma jensen {S : Finset ℤ} {w x : ℤ → ℝ} (hq : 1 < q)
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) {K : ℝ} (hK : ∑ i ∈ S, w i ≤ K) :
    (∑ i ∈ S, w i * x i) ^ q ≤ K ^ (q-1) * ∑ i ∈ S, w i * x i ^ q := by
  have hq' : 0 < q := by linarith
  by_cases hS : S.Nonempty
  · let d := ∑ i ∈ S, w i
    have hd : 0 < d := Finset.sum_pos (fun i _ => hw i) hS
    have h := (convexOn_rpow hq.le).map_sum_le (t := S)
      (w := fun i => w i / d) (p := x)
      (fun i _ => div_nonneg (hw i).le hd.le)
      (by rw [← Finset.sum_div]; exact div_self hd.ne') (fun i _ => hx i)
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at h
    have hn : 0 ≤ ∑ i ∈ S, w i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (hx i)
    rw [Real.div_rpow hn hd.le] at h
    refine (div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp h |>.trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one hd.ne', mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hK (by linarith))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Real.rpow_nonneg (hx i) _))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, Real.zero_rpow hq'.ne']

def tail (S : Finset ℤ) (a : ℤ → ℝ) (i : ℤ) := ∑ j ∈ S with i ≤ j, a j

lemma hardy {r : ℝ} (hr : 0 < r) (hq : 1 < q) (S : Finset ℤ) {a : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ S, (wt r i * tail S a i) ^ q ≤
      geo r ^ (q-1) * (geo r * ∑ i ∈ S, (wt r i * a i) ^ q) := by
  let x := fun i => wt r i * a i
  have hx : ∀ i, 0 ≤ x i := fun i => mul_nonneg (wt_pos _ _).le (ha i)
  calc
    _ ≤ ∑ i ∈ S, geo r ^ (q-1) *
        ∑ j ∈ S with i ≤ j, wt r (i-j) * x j ^ q := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hj := jensen (x := x) (w := fun j => wt r (i-j)) hq (fun _ => wt_pos _ _) hx
        (geo_rev hr (S.filter (i ≤ ·)) i (fun j hj => (Finset.mem_filter.mp hj).2))
      have he : (∑ j ∈ S with i ≤ j, wt r (i-j) * x j) = wt r i * tail S a i := by
        rw [tail, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [wt_sub, show x j = wt r j * a j from rfl, ← mul_assoc, div_mul_cancel₀ _ (wt_pos r j).ne']
      rwa [he] at hj
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (geo_pos hr).le _)
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (geo_sum hr _ _ fun i hi => (Finset.mem_filter.mp hi).2)
        (Real.rpow_nonneg (hx j) _)

/- Layer cake for a constant on a point mass evaluates the truncated power integral. -/
def ker (q a t : ℝ) := if t < a then ENNReal.ofReal (t ^ (q-1)) else 0

lemma ker_meas (q a : ℝ) : Measurable (ker q a) := by
  unfold ker
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

lemma ker_int {a : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    (∫⁻ t : ℝ in Ioi 0, ker q a t) = ENNReal.ofReal (a ^ q / q) := by
  have H := lintegral_rpow_eq_lintegral_meas_lt_mul (Measure.dirac (0:ℝ))
    (f := fun _ => a) (Eventually.of_forall (fun _ => ha)) aemeasurable_const hq
  rw [lintegral_dirac] at H
  rw [ENNReal.ofReal_div_of_pos hq, H, div_eq_mul_inv, mul_comm (ENNReal.ofReal q), mul_assoc,
    ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top, mul_one]
  refine lintegral_congr fun t => ?_
  by_cases ht : t < a <;> simp [ker, ht]

def dist (μ : Measure E) (f : E → ℝ) (t : ℝ) := μ {x | t < |f x|}
def energy (μ : Measure E) (p q : ℝ) (f : E → ℝ) :=
  ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t ^ (q - 1)) * dist μ f t ^ (q / p)

lemma norm_eq (f : E → ℝ) :
    lorentzNorm μ p q f = ENNReal.ofReal p ^ (1/q) * energy μ p q f ^ (1/q) := rfl

/- For a point where the sum exceeds t, the least active index i has tail
larger than t. Thus a union of the corresponding supports covers the level set. -/
lemma sum_wt {r : ℝ} (hr : 0 < r) (S : Finset ℤ) (k : ℤ)
    (h : ∀ i ∈ S, i ≤ k) : ∑ i ∈ S, wt r i ≤ geo r * wt r k := by
  have H := geo_sum hr S k h
  simp only [wt_sub, ← Finset.sum_div] at H
  exact (div_le_iff₀ (wt_pos _ _)).mp H

lemma dist_sum (S : Finset ℤ) {a : ℤ → ℝ} {h : ℤ → E → ℝ}
    (hb : ∀ i ∈ S, ∀ x, |h i x| ≤ a i) {t : ℝ} (ht : 0 < t) :
    dist μ (fun x => ∑ i ∈ S, h i x) t ≤
      ∑ i ∈ S with t < tail S a i, μ {x | h i x ≠ 0} := by
  classical
  refine le_trans (measure_mono ?_) (measure_biUnion_finset_le _ _)
  intro x hx
  change t < |∑ i ∈ S, h i x| at hx
  let R := S.filter (fun i => h i x ≠ 0)
  have hm : t < ∑ i ∈ R, |h i x| := by
    have he : ∑ i ∈ R, h i x = ∑ i ∈ S, h i x :=
      Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hr => by
        by_contra hn
        exact hr (Finset.mem_filter.mpr ⟨hi, hn⟩))
    rw [← he] at hx
    exact hx.trans_le (Finset.abs_sum_le_sum_abs _ _)
  have hr : R.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.sum_empty] at hm
    exact ht.not_ge hm.le
  let k := R.min' hr
  obtain ⟨hk,hxk⟩ := Finset.mem_filter.mp (R.min'_mem hr)
  have hk' : t < tail S a k := by
    refine hm.trans_le (le_trans ?_ (Finset.sum_le_sum
      (s := S.filter (k ≤ ·)) (f := fun i => |h i x|) (g := a)
      (fun i hi => hb i (Finset.mem_filter.mp hi).1 x)))
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, Finset.min'_le _ i hi⟩) (fun _ _ _ => abs_nonneg _)
  exact mem_iUnion₂.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,hk'⟩,hxk⟩

lemma wt_pow (hp : 0 < p) (q : ℝ) (i : ℤ) :
    wt 1 i ^ (q / p) = wt (q / p) i ∧ wt (1/p) i ^ q = wt (q/p) i := by
  unfold wt
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> congr 1 <;> ring

def chunk (q r b : ℝ) (i : ℤ) (t : ℝ) := ker q b t * ENNReal.ofReal (wt r i)

lemma chunk_meas (q r b : ℝ) (i : ℤ) : Measurable (chunk q r b i) :=
  (ker_meas _ _).mul measurable_const

lemma chunk_int (hp : 0 < p) (hq : 0 < q) {b : ℝ} (hb : 0 ≤ b) (i : ℤ) :
    (∫⁻ t : ℝ in Ioi 0, chunk q (q/p) b i t) =
      ENNReal.ofReal ((wt (1/p) i * b) ^ q / q) := by
  unfold chunk
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ker_int hb hq,
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (wt_pos _ _).le hb, (wt_pow hp _ _).2]
  congr 1
  ring

lemma energy_sum (hp : 0 < p) (hq : 0 < q) (S : Finset ℤ) {a : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) {h : ℤ → E → ℝ}
    (hb : ∀ i ∈ S, ∀ x, |h i x| ≤ a i)
    (hs : ∀ i ∈ S, μ {x | h i x ≠ 0} ≤ ENNReal.ofReal (wt 1 i)) :
    energy μ p q (fun x => ∑ i ∈ S, h i x) ≤
      ENNReal.ofReal (geo 1 ^ (q/p) * ((∑ i ∈ S, (wt (1/p) i * tail S a i) ^ q) / q)) := by
  have ht : ∀ i, 0 ≤ tail S a i := fun _ => Finset.sum_nonneg fun i _ => ha i
  have hr := div_pos hq hp
  have hg := geo_pos (by norm_num : (0:ℝ) < 1)
  rw [ENNReal.ofReal_mul (by positivity), Finset.sum_div, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => div_nonneg (Real.rpow_nonneg (mul_nonneg (wt_pos _ _).le (ht i)) _) hq.le)]
  simp_rw [← chunk_int hp hq (ht _)]
  rw [← lintegral_finsetSum S (f := fun i => chunk q (q/p) (tail S a i) i)
    (fun i _ => chunk_meas _ _ _ _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht0 => ?_
  let R := S.filter fun i => t < tail S a i
  have H := dist_sum (μ := μ) S hb (show 0 < t from ht0)
  by_cases hn : R.Nonempty
  · let k := R.max' hn
    obtain ⟨hk,hkt⟩ := Finset.mem_filter.mp (R.max'_mem hn)
    have hd : dist μ (fun x => ∑ i ∈ S, h i x) t ≤ ENNReal.ofReal (geo 1 * wt 1 k) := by
      refine H.trans ((Finset.sum_le_sum (s := R) (g := fun i => ENNReal.ofReal (wt 1 i))
        (fun i hi => hs i (Finset.mem_filter.mp hi).1)).trans ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (wt_pos _ _).le]
      exact ENNReal.ofReal_le_ofReal (sum_wt (by norm_num) R k fun i hi => R.le_max' i hi)
    refine (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hd hr.le) (show 0 ≤ ENNReal.ofReal (t ^ (q - 1)) from bot_le)).trans ?_
    rw [ENNReal.ofReal_mul hg.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ENNReal.ofReal_rpow_of_nonneg hg.le hr.le,
      ENNReal.ofReal_rpow_of_nonneg (wt_pos _ _).le hr.le, (wt_pow hp q k).1, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have ht' : t < tail S a k := hkt
    simpa only [chunk, ker, if_pos ht'] using
      (Finset.single_le_sum (f := fun i => chunk q (q/p) (tail S a i) i t)
        (fun _ _ => bot_le) (show k ∈ S from hk))
  · change _ ≤ ∑ i ∈ R, _ at H
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at H
    rw [nonpos_iff_eq_zero.mp H, ENNReal.zero_rpow_of_pos hr, mul_zero]
    exact bot_le

/- The synthesis estimate in the opening comment. -/
lemma synth (hp : 0 < p) (hq : 1 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E : Type} [MeasurableSpace E] (μ : Measure E) (S : Finset ℤ)
      (a : ℤ → ℝ) (h : ℤ → E → ℝ), (∀ i, 0 ≤ a i) →
      (∀ i ∈ S, ∀ x, |h i x| ≤ a i) →
      (∀ i ∈ S, μ {x | h i x ≠ 0} ≤ ENNReal.ofReal (wt 1 i)) →
      lorentzNorm μ p q (fun x => ∑ i ∈ S, h i x) ≤
        ENNReal.ofReal (K * (∑ i ∈ S, (wt (1/p) i * a i) ^ q) ^ (1/q)) := by
  have hq' : 0 < q := by linarith
  let D := geo 1 ^ (q/p) * (geo (1/p) ^ (q-1) * geo (1/p) / q)
  have hg := geo_pos (by norm_num : (0:ℝ) < 1)
  have hg' := geo_pos (by positivity : 0 < 1/p)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨p ^ (1/q) * D ^ (1/q), by positivity, ?_⟩
  intro E m μ S a h ha hb hs
  have H := energy_sum hp hq' S ha hb hs
  have HS : 0 ≤ ∑ i ∈ S, (wt (1/p) i * a i) ^ q :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (mul_nonneg (wt_pos _ _).le (ha i)) _
  have H' : energy μ p q (fun x => ∑ i ∈ S, h i x) ≤
      ENNReal.ofReal (D * ∑ i ∈ S, (wt (1/p) i * a i) ^ q) := by
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (hardy (by positivity : 0 < 1/p) hq S ha) hq'.le) (by positivity : 0 ≤ geo 1 ^ (q/p))).trans ?_
    unfold D
    exact le_of_eq (by ring)
  rw [norm_eq]
  refine (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow H' (by positivity : 0 ≤ 1/q))
    (show 0 ≤ ENNReal.ofReal p ^ (1/q) from bot_le)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hp.le (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hd.le HS) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hd.le HS, mul_assoc]

/- Sample one height per dyadic band of distribution values. Empty bands
contribute zero. No band requires splitting an atom of the measure. -/
lemma ant_dist (μ : Measure E) (f : E → ℝ) : Antitone (dist μ f) :=
  fun _ _ h => measure_mono (fun _ hx => lt_of_le_of_lt h hx)

lemma energy_fin {f : E → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : lorentzNorm μ p q f ≠ ∞) : energy μ p q f ≠ ∞ := by
  intro he
  rw [norm_eq, he, ENNReal.top_rpow_of_pos (by positivity : 0 < 1/q),
    ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hp)
      ENNReal.ofReal_ne_top).ne'] at hf
  exact hf rfl

lemma weak {f : E → ℝ} (hp : 0 < p) (hq : 0 < q) {t : ℝ} (ht : 0 < t) (d : ℝ≥0∞)
    (hd : d ≤ dist μ f t) :
    ENNReal.ofReal (t ^ q / q) * d ^ (q/p) ≤ energy μ p q f := by
  rw [← ker_int ht.le hq, ← lintegral_mul_const _ (ker_meas q t)]
  refine lintegral_mono fun s => ?_
  unfold ker
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left
      (ENNReal.rpow_le_rpow (hd.trans (ant_dist μ f h.le)) (by positivity)) bot_le
  · simp

lemma dist_fin {f : E → ℝ} (hp : 0 < p) (hq : 0 < q) (hf : lorentzNorm μ p q f ≠ ∞)
    {t : ℝ} (ht : 0 < t) : dist μ f t ≠ ∞ := by
  intro he
  have H := weak hp hq ht ∞ (le_of_eq he.symm)
  rw [ENNReal.top_rpow_of_pos (by positivity : 0 < q/p),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at H
  exact energy_fin hp hq hf (top_unique H)

def band (μ : Measure E) (f : E → ℝ) (i : ℤ) (t : ℝ) : Prop :=
  0 < t ∧ ENNReal.ofReal (wt 1 i / 2) ≤ dist μ f t ∧ dist μ f t ≤ ENNReal.ofReal (wt 1 i)

lemma exists_band {f : E → ℝ} {t : ℝ} (ht : 0 < t) (hd : dist μ f t ≠ ∞)
    (hd' : dist μ f t ≠ 0) : ∃ i, band μ f i t := by
  obtain ⟨i,hi,hj⟩ := exists_mem_Ioc_zpow (ENNReal.toReal_pos hd' hd) (by norm_num : (1:ℝ) < 2)
  refine ⟨i+1,ht,?_,?_⟩
  · rw [ENNReal.ofReal_le_iff_le_toReal hd, wt, mul_one, Real.rpow_intCast,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_div_cancel_right₀ _ (by norm_num)]
    exact hi.le
  · rw [wt,mul_one,Real.rpow_intCast]
    exact (le_of_eq (ENNReal.ofReal_toReal hd).symm).trans (ENNReal.ofReal_le_ofReal hj)

def sample (μ : Measure E) (f : E → ℝ) (a : ℤ → ℝ) : Prop :=
  ∀ i, a i = 0 ∨ band μ f i (a i)

lemma sample.nn {f : E → ℝ} {a : ℤ → ℝ} (h : sample μ f a) (i : ℤ) : 0 ≤ a i :=
  (h i).elim (fun he => he.ge) fun hb => hb.1.le

def profile (μ : Measure E) (f : E → ℝ) (a : ℤ → ℝ) : Prop :=
  sample μ f a ∧ ∀ t, 0 < t → dist μ f t ≠ 0 → ∃ i, t < 2 * a i ∧ dist μ f t ≤ ENNReal.ofReal (wt 1 i)

lemma get_profile {f : E → ℝ} (hf : ∀ t, 0 < t → dist μ f t ≠ ∞)
    (hb : ∀ i, BddAbove {t | band μ f i t}) : ∃ a, profile μ f a := by
  classical
  have H : ∀ i, ∃ r, (r = 0 ∨ band μ f i r) ∧ ∀ t, band μ f i t → t < 2 * r := by
    intro i
    by_cases h : {t | band μ f i t}.Nonempty
    · obtain ⟨t,ht⟩ := h
      have hp := lt_of_lt_of_le (show 0 < t from ht.1) (le_csSup (hb i) ht)
      obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup (s := {t | band μ f i t}) ⟨t,ht⟩
        (show sSup {t | band μ f i t} / 2 < _ by linarith)
      exact ⟨r, Or.inr hr, fun t ht => lt_of_le_of_lt (le_csSup (hb i) ht) (by linarith)⟩
    · exact ⟨0,Or.inl rfl,fun t ht => (h ⟨t,ht⟩).elim⟩
  choose a ha hA using H
  refine ⟨a, ha, fun t ht hd => ?_⟩
  obtain ⟨i,hi⟩ := exists_band ht (hf t ht) hd
  exact ⟨i,hA i t hi,hi.2.2⟩

/- At a given height, the weights of all samples above it sum to at most
a geometric factor times the corresponding power of the distribution. -/
lemma sample_energy (hp : 0 < p) (hq : 0 < q) {f : E → ℝ} {a : ℤ → ℝ}
    (ha : sample μ f a) (S : Finset ℤ) :
    ENNReal.ofReal ((∑ i ∈ S, (wt (1/p) i * a i) ^ q) / q) ≤
      ENNReal.ofReal (geo (q/p) * 2 ^ (q/p)) * energy μ p q f := by
  have hr := div_pos hq hp
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => div_nonneg (Real.rpow_nonneg (mul_nonneg (wt_pos _ _).le (ha.nn i)) _) hq.le)]
  simp_rw [← chunk_int hp hq (ha.nn _)]
  rw [← lintegral_finsetSum S (f := fun i => chunk q (q/p) (a i) i) (fun i _ => chunk_meas _ _ _ _),
    energy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  let R := S.filter (fun i => t < a i)
  have he : ∑ i ∈ S, chunk q (q/p) (a i) i t =
      ENNReal.ofReal (t ^ (q-1)) * ∑ i ∈ R, ENNReal.ofReal (wt (q/p) i) := by
    simp only [R, Finset.mul_sum, Finset.sum_filter, chunk, ker, ite_mul, mul_ite, mul_zero, zero_mul]
  rw [he,mul_left_comm (ENNReal.ofReal (geo (q/p) * 2 ^ (q/p)))]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  by_cases hn : R.Nonempty
  · let k := R.max' hn
    have htk := (Finset.mem_filter.mp (R.max'_mem hn)).2
    have hbk : band μ f k (a k) := (ha k).resolve_left (ne_of_gt (lt_trans ht htk))
    have hd := hbk.2.1.trans (ant_dist μ f htk.le)
    have hk := wt_pos 1 k
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (wt_pos _ _).le)]
    refine (ENNReal.ofReal_le_ofReal (sum_wt hr R k fun i hi => R.le_max' i hi)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hd hr.le) bot_le)
    have hg := geo_pos hr
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num),
      (wt_pow hp q k).1]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

def size (p q : ℝ) (S : Finset ℤ) (a : ℤ → ℝ) :=
  (∑ i ∈ S, (wt (1/p) i * a i) ^ q) ^ (1/q)

lemma size_nn {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (S : Finset ℤ) :
    0 ≤ size p q S a := Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (mul_nonneg (wt_pos _ _).le (ha i)) _) _

def factor (p q : ℝ) := (geo (q/p) * 2 ^ (q/p) * q / p) ^ (1/q)

lemma sample_size (hp : 0 < p) (hq : 0 < q) {f : E → ℝ} (hf : lorentzNorm μ p q f ≠ ∞)
    {a : ℤ → ℝ} (ha : sample μ f a) (S : Finset ℤ) :
    size p q S a ≤ factor p q * (lorentzNorm μ p q f).toReal := by
  have he := energy_fin hp hq hf
  have hg := geo_pos (div_pos hq hp)
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he)
    (sample_energy hp hq ha S)
  have hs : 0 ≤ ∑ i ∈ S, (wt (1/p) i * a i) ^ q :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (mul_nonneg (wt_pos _ _).le (ha.nn i)) _
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at H
  rw [size, factor, norm_eq, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le, ← mul_assoc,
    ← Real.mul_rpow (by positivity) hp.le, ← Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
    div_mul_cancel₀ _ hp.ne']
  refine Real.rpow_le_rpow hs ?_ (by positivity)
  rw [mul_right_comm _ q]
  exact (div_le_iff₀ hq).mp H

/- Conversely, a uniform bound on finite samples bounds the integral.
Choose a height greater than half the supremum in each occupied band. -/
lemma profile_bound {f : E → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ t, 0 < t → dist μ f t ≠ ∞) {B : ℝ}
    (hB : ∀ a, sample μ f a → ∀ S, size p q S a ≤ B) : ∃ a, profile μ f a := by
  apply get_profile hf
  intro i
  refine ⟨B / wt (1/p) i, fun t ht => ?_⟩
  have ht' : band μ f i t := ht
  let a : ℤ → ℝ := fun j => if j = i then t else 0
  have hs : sample μ f a := by
    intro j
    by_cases h : j = i
    · subst j; exact Or.inr (by simpa [a] using ht')
    · exact Or.inl (by simp [a,h])
  have H := hB a hs {i}
  rw [size, Finset.sum_singleton, one_div q, Real.rpow_rpow_inv
    (mul_nonneg (wt_pos _ _).le (hs.nn _)) hq.ne'] at H
  rw [le_div_iff₀ (wt_pos _ _), mul_comm]
  simpa [a] using H

lemma norm_profile {f : E → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : lorentzNorm μ p q f ≠ ∞) : ∃ a, profile μ f a :=
  profile_bound hp hq (fun _ => dist_fin hp hq hf) (fun _ ha => sample_size hp hq hf ha)

lemma energy_profile {f : E → ℝ} (hp : 0 < p) (hq : 0 < q)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ t, 0 < t → dist μ f t ≠ ∞)
    (hs : ∀ a, sample μ f a → ∀ S, size p q S a ≤ B) :
    lorentzNorm μ p q f ≤ ENNReal.ofReal ((p/q) ^ (1/q) * 2 * B) := by
  obtain ⟨a,ha⟩ := profile_bound hp hq hf hs
  have he : energy μ p q f ≤ ENNReal.ofReal ((2 * B) ^ q / q) := by
    refine le_trans (b := ∫⁻ t : ℝ in Ioi 0, ∑' i : ℤ, chunk q (q/p) (2*a i) i t) ?_ ?_
    · refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      by_cases hd : dist μ f t = 0
      · simp [hd, ENNReal.zero_rpow_of_pos (div_pos hq hp)]
      obtain ⟨i,hi,hd⟩ := ha.2 t ht hd
      refine le_trans ?_ (ENNReal.le_tsum (f := fun j => chunk q (q/p) (2*a j) j t) i)
      rw [chunk,ker,if_pos hi, ← (wt_pow hp q i).1,
        ← ENNReal.ofReal_rpow_of_nonneg (wt_pos _ _).le (div_pos hq hp).le]
      exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hd (by positivity)) bot_le
    · rw [lintegral_tsum (f := fun i => chunk q (q/p) (2*a i) i)
        (fun i => (chunk_meas _ _ _ _).aemeasurable), ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun S => ?_
      have hw (i : ℤ) : 0 ≤ wt (1/p) i * a i := mul_nonneg (wt_pos _ _).le (ha.1.nn _)
      simp_rw [chunk_int hp hq (show 0 ≤ 2*a _ from mul_nonneg (by norm_num) (ha.1.nn _))]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (Real.rpow_nonneg
        (mul_nonneg (wt_pos _ _).le (mul_nonneg (by norm_num) (ha.1.nn i))) _) hq.le),
        ← Finset.sum_div]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hq.le)
      simp_rw [mul_left_comm (wt (1/p) _) 2, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hw _)]
      rw [← Finset.mul_sum, Real.mul_rpow (by norm_num) hB]
      have H := Real.rpow_le_rpow (size_nn ha.1.nn S) (hs a ha.1 S) hq.le
      rw [size, one_div q, Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (hw i) _) hq.ne'] at H
      exact mul_le_mul_of_nonneg_left H (by positivity)
  rw [norm_eq]
  refine (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow he (by positivity : 0 ≤ 1/q))
    (show 0 ≤ ENNReal.ofReal p ^ (1/q) from bot_le)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hp.le (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hp.le (by positivity),
    show p * ((2 * B) ^ q / q) = p/q * (2*B)^q by ring, Real.mul_rpow (by positivity) (by positivity),
    one_div q, Real.rpow_rpow_inv (by positivity) hq.ne', mul_assoc]

/- For two level sets the intersection has measure bounded by the smaller
of their measures. Splitting the grid along the diagonal leaves two
triangular sums to which the weighted tail estimate applies. -/
lemma wt_split {p' : ℝ} (hpp : p.HolderConjugate p') (i : ℤ) :
    wt 1 i = wt (1/p) i * wt (1/p') i := by
  rw [wt,wt,wt, ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← mul_add,
    one_div, one_div, hpp.inv_add_inv_eq_one]

lemma hardy_size (hp : 0 < p) (hq : 1 < q)
    {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (S : Finset ℤ) :
    size p q S (tail S a) ≤ geo (1/p) * size p q S a := by
  have hg := geo_pos (by positivity : 0 < 1/p)
  have hq' : 0 < q := by linarith
  have hs : 0 ≤ ∑ i ∈ S, (wt (1/p) i * a i) ^ q :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (mul_nonneg (wt_pos _ _).le (ha i)) _
  unfold size
  rw [← Real.rpow_rpow_inv hg.le hq'.ne', one_div q, ← Real.mul_rpow (by positivity) hs]
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg
    (mul_nonneg (wt_pos _ _).le (Finset.sum_nonneg fun j _ => ha j)) _) _ (by positivity)
  have H := hardy (by positivity : 0 < 1/p) hq S ha
  rwa [← mul_assoc, Real.rpow_sub_one hg.ne', div_mul_cancel₀ _ hg.ne'] at H

lemma tri_bound {p' q' : ℝ} (hpp : p.HolderConjugate p') (hqq : q.HolderConjugate q')
    (S : Finset ℤ) {a b : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i ∈ S, ∑ j ∈ S, if i ≤ j then a i * b j * wt 1 i else 0) ≤
      size p q S a * (geo (1/p') * size p' q' S b) := by
  have hp' := (Real.holderConjugate_iff.mp hpp.symm).1
  have hq' := (Real.holderConjugate_iff.mp hqq.symm).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hardy_size (by linarith : 0 < p') hq' hb S)
    (size_nn ha S))
  refine le_trans ?_ (Real.inner_le_Lp_mul_Lq_of_nonneg S (f := fun i => wt (1/p) i * a i)
    (g := fun i => wt (1/p') i * tail S b i) hqq
    (fun i _ => mul_nonneg (wt_pos _ _).le (ha i))
    (fun i _ => mul_nonneg (wt_pos _ _).le (Finset.sum_nonneg fun j _ => hb j)))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_filter, tail, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wt_split hpp]
  ring

lemma grid {p' q' : ℝ} (hpp : p.HolderConjugate p') (hqq : q.HolderConjugate q')
    {a b : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {A B : ℝ} (hA : ∀ S, size p q S a ≤ A) (hB : ∀ S, size p' q' S b ≤ B) :
    (∑' i, ENNReal.ofReal (2 * a i) *
      ∑' j, ENNReal.ofReal (2 * b j) * ENNReal.ofReal (min (wt 1 i) (wt 1 j))) ≤
      ENNReal.ofReal (4 * (geo (1/p') + geo (1/p)) * A * B) := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun R => ?_
  let S := R.image Prod.fst ∪ R.image Prod.snd
  have hS : R ⊆ S ×ˢ S := fun z hz => Finset.mem_product.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz),
     Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => bot_le)).trans ?_
  rw [Finset.sum_product]
  have hn := (size_nn (p := p) (q := q) ha S).trans (hA S)
  have hm := (size_nn (p := p') (q := q') hb S).trans (hB S)
  have hp := (Real.holderConjugate_iff.mp hpp).1
  have hp' := (Real.holderConjugate_iff.mp hpp.symm).1
  have hg := geo_pos (one_div_pos.mpr (by linarith : 0 < p))
  have hg' := geo_pos (one_div_pos.mpr (by linarith : 0 < p'))
  let u (i j : ℤ) := if i ≤ j then a i * b j * wt 1 i else 0
  let v (i j : ℤ) := if j ≤ i then b j * a i * wt 1 j else 0
  have hu (i j) : 0 ≤ u i j := by
    unfold u; split <;> [exact mul_nonneg (mul_nonneg (ha _) (hb _)) (wt_pos _ _).le; exact le_rfl]
  have hv (i j) : 0 ≤ v i j := by
    unfold v; split <;> [exact mul_nonneg (mul_nonneg (hb _) (ha _)) (wt_pos _ _).le; exact le_rfl]
  refine le_trans (b := ENNReal.ofReal (∑ i ∈ S, ∑ j ∈ S, 4 * (u i j + v i j))) ?_ ?_
  · have hnn (i j) : 0 ≤ 4 * (u i j + v i j) := mul_nonneg (by norm_num) (add_nonneg (hu _ _) (hv _ _))
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hnn i j]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (hb _)),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (ha _))]
    apply ENNReal.ofReal_le_ofReal
    have he := mul_nonneg (ha i) (hb j)
    rcases le_total i j with h|h
    · have H : a i * b j * min (wt 1 i) (wt 1 j) ≤ u i j := by
        simp only [u, if_pos h]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) he
      nlinarith only [H,hv i j]
    · have H : a i * b j * min (wt 1 i) (wt 1 j) ≤ v i j := by
        simp only [v,if_pos h, mul_comm (b j) (a i)]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) he
      nlinarith only [H,hu i j]
  · apply ENNReal.ofReal_le_ofReal
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := v)]
    have h1 := (tri_bound hpp hqq S ha hb).trans (mul_le_mul (hA S)
      (mul_le_mul_of_nonneg_left (hB S) hg'.le) (mul_nonneg hg'.le (size_nn hb S)) hn)
    have h2 := (tri_bound hpp.symm hqq.symm S hb ha).trans (mul_le_mul (hB S)
      (mul_le_mul_of_nonneg_left (hA S) hg.le) (mul_nonneg hg.le (size_nn ha S)) hm)
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_of_eq (by ring))

/- Layer cake first with the weighted measure and then on a restricted set
bounds the integral of a product without any finiteness assumption on μ. -/
lemma layer {f : E → ℝ} {a : ℤ → ℝ} (ha : profile μ f a) (hf : Measurable f)
    (ν : Measure E) (B : ℤ → ℝ≥0∞)
    (hz : ∀ s, MeasurableSet s → μ s = 0 → ν s = 0)
    (hb : ∀ i s, MeasurableSet s → μ s ≤ ENNReal.ofReal (wt 1 i) → ν s ≤ B i) :
    (∫⁻ x, ENNReal.ofReal |f x| ∂ν) ≤ ∑' i, ENNReal.ofReal (2 * a i) * B i := by
  rw [lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall (fun x => abs_nonneg (f x)))
    hf.abs.aemeasurable]
  have he (i) : ENNReal.ofReal (2 * a i) * B i =
      ∫⁻ t : ℝ in Ioi 0, ker 1 (2*a i) t * B i := by
    rw [lintegral_mul_const _ (ker_meas _ _), ker_int (mul_nonneg (by norm_num) (ha.1.nn i))
      (by norm_num), Real.rpow_one, div_one]
  simp_rw [he]
  rw [← lintegral_tsum (f := fun i t => ker 1 (2*a i) t * B i)
    (fun i => ((ker_meas _ _).mul measurable_const).aemeasurable)]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have hm := measurableSet_lt (measurable_const (a := t)) hf.abs
  by_cases hd : dist μ f t = 0
  · rw [hz _ hm hd]; exact bot_le
  obtain ⟨i,hi,hd⟩ := ha.2 t ht hd
  refine le_trans ?_ (ENNReal.le_tsum (f := fun j => ker 1 (2*a j) t * B j) i)
  simpa [ker,hi] using hb i _ hm hd

def upper (p q p' q' : ℝ) := 4 * (geo (1/p') + geo (1/p)) * factor p q * factor p' q'

lemma upper_pos {p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q') :
    0 < upper p q p' q' := by
  have := geo_pos (one_div_pos.mpr hp)
  have := geo_pos (one_div_pos.mpr hp')
  have := geo_pos (div_pos hq hp)
  have := geo_pos (div_pos hq' hp')
  unfold upper factor
  positivity

lemma holder {p' q' : ℝ} (hpp : p.HolderConjugate p') (hqq : q.HolderConjugate q')
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : lorentzNorm μ p q f ≠ ∞) (hg' : lorentzNorm μ p' q' g ≠ ∞) :
    Integrable (fun x => g x * f x) μ ∧
    |∫ x, g x * f x ∂μ| ≤ upper p q p' q' * (lorentzNorm μ p' q' g).toReal *
      (lorentzNorm μ p q f).toReal := by
  have hp : 0 < p := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpp).1
  have hp' : 0 < p' := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpp.symm).1
  have hq : 0 < q := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hqq).1
  have hq' : 0 < q' := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hqq.symm).1
  obtain ⟨a,ha⟩ := norm_profile hp hq hf'
  obtain ⟨b,hb⟩ := norm_profile hp' hq' hg'
  let B := fun i => ∑' j, ENNReal.ofReal (2 * b j) * ENNReal.ofReal (min (wt 1 i) (wt 1 j))
  let D := upper p q p' q' * (lorentzNorm μ p' q' g).toReal * (lorentzNorm μ p q f).toReal
  have hu := upper_pos hp hq hp' hq'
  have hD : 0 ≤ D := by unfold D; positivity
  have H : (∫⁻ x, ‖g x * f x‖ₑ ∂μ) ≤ ENNReal.ofReal D := by
    have hl := layer ha hf (μ.withDensity (fun x => ENNReal.ofReal |g x|)) B
      (fun s hs hz => by rw [withDensity_apply _ hs, Measure.restrict_eq_zero.mpr hz]; simp)
      (by
        intro i s hs hi
        rw [withDensity_apply _ hs]
        refine layer hb hg (μ.restrict s) (fun j => ENNReal.ofReal (min (wt 1 i) (wt 1 j))) ?_ ?_
        · intro t _ ht
          exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self t).trans ht.le)
        · intro j t ht hj
          rw [ENNReal.ofReal_min]
          refine le_min ?_ ((Measure.restrict_le_self t).trans hj)
          rw [Measure.restrict_apply ht]
          exact (measure_mono inter_subset_right).trans hi)
    rw [lintegral_withDensity_eq_lintegral_mul μ hg.abs.ennreal_ofReal hf.abs.ennreal_ofReal] at hl
    simp only [enorm_mul, Real.enorm_eq_ofReal_abs]
    refine hl.trans ((grid hpp hqq ha.1.nn hb.1.nn (sample_size hp hq hf' ha.1)
      (sample_size hp' hq' hg' hb.1)).trans ?_)
    exact le_of_eq (congrArg ENNReal.ofReal (by unfold D upper; ring))
  refine ⟨⟨(hg.mul hf).aestronglyMeasurable, H.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hD, ← Real.enorm_eq_ofReal_abs]
  exact (enorm_integral_le_lintegral_enorm _).trans H

lemma conj (hp : 1 < p) : p.HolderConjugate (conjExp p) :=
  Real.HolderConjugate.conjExponent hp

lemma cj (hp : 1 < p) : 1 < conjExp p := (Real.holderConjugate_iff.mp (conj hp).symm).1

lemma norm_mono (hp : 0 < p) (hq : 0 < q) {f g : E → ℝ} (h : ∀ x, |f x| ≤ |g x|) :
    lorentzNorm μ p q f ≤ lorentzNorm μ p q g := by
  rw [norm_eq,norm_eq]
  refine mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (lintegral_mono fun t =>
    mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (measure_mono ?_) (by positivity))
      bot_le) (by positivity)) bot_le
  exact fun x hx => lt_of_lt_of_le hx (h x)

lemma bounded_fin (hp : 0 < p) (hq : 0 < q) {f : E → ℝ} {s : Set E} {b : ℝ}
    (hs : μ s ≠ ∞) (hb : 0 ≤ b) (hf : ∀ x, |f x| ≤ b) (hz : ∀ x ∉ s, f x = 0) :
    lorentzNorm μ p q f ≠ ∞ := by
  have H : energy μ p q f ≤ ENNReal.ofReal (b ^ q / q) * μ s ^ (q/p) := by
    rw [← ker_int hb hq, ← lintegral_mul_const _ (ker_meas q b)]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    unfold ker
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (measure_mono ?_) (by positivity)) bot_le
      intro x hx
      by_contra hx'
      have : t < |f x| := hx
      rw [hz x hx',abs_zero] at this
      exact (show 0 < t from ht).not_ge this.le
    · have he : dist μ f t = 0 := by
        rw [dist, show {x | t < |f x|} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
          fun x hx => h (lt_of_lt_of_le hx (hf x)), measure_empty]
      simp [he,ENNReal.zero_rpow_of_pos (div_pos hq hp)]
  have he := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hs)) H
  rw [norm_eq]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) he)

lemma zero_norm (hp : 0 < p) (hq : 0 < q) :
    lorentzNorm μ p q (fun _ => 0) = 0 := by
  have he : energy μ p q (fun _ => 0) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    have he0 : (∫⁻ _ : ℝ in Ioi 0, (0:ℝ≥0∞)) = 0 := by simp
    rw [← he0]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    simp [dist, not_lt.mpr (show 0 ≤ t from le_of_lt ht), ENNReal.zero_rpow_of_pos (div_pos hq hp)]
  rw [norm_eq, he, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1/q), mul_zero]

variable {T : (E → ℝ) → ℝ}

lemma unit_upper (hp : 0 < p) (hq : 0 < q) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ f, Measurable f → lorentzNorm μ p q f ≠ ∞ →
      |T f| ≤ M * (lorentzNorm μ p q f).toReal) :
    dualNorm μ p q T ≤ M ∧ ∀ f, Measurable f → lorentzNorm μ p q f ≤ 1 → |T f| ≤ dualNorm μ p q T := by
  have H : ∀ f, Measurable f → lorentzNorm μ p q f ≤ 1 → |T f| ≤ M := by
    intro f hf hn
    refine (hb f hf (ne_top_of_le_ne_top ENNReal.one_ne_top hn)).trans ?_
    exact mul_le_of_le_one_right hm (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hn)
  have hu : ∀ r ∈ {r : ℝ | ∃ f : E → ℝ, Measurable f ∧ lorentzNorm μ p q f ≤ 1 ∧ r = |T f|}, r ≤ M := by
    rintro _ ⟨f,hf,hn,rfl⟩
    exact H f hf hn
  exact ⟨csSup_le ⟨_, (fun _ => 0),measurable_const, by rw [zero_norm hp hq]; exact bot_le,rfl⟩ hu,
    fun f hf hn => le_csSup ⟨M,hu⟩ ⟨f,hf,hn,rfl⟩⟩

/- A test at a sampled height is bounded by one and supported in that
height's level set. The synthesis estimate combines tests at all scales. -/
def atoms (μ : Measure E) (T : (E → ℝ) → ℝ) (g : E → ℝ) : Prop :=
  ∀ i t, band μ g i t → ∃ u : E → ℝ, Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
    μ {x | u x ≠ 0} ≤ ENNReal.ofReal (wt 1 i) ∧ t * wt 1 i / 2 ≤ T u

lemma Tzero (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T) :
    T (fun _ => 0) = 0 := by
  simpa using hT.2.1 0 (fun _ => 0) measurable_const (by rw [zero_norm hp hq]; simp)

lemma Tsum (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T)
    (S : Finset ℤ) {h : ℤ → E → ℝ} (hm : ∀ i, Measurable (h i))
    (hs : ∀ R : Finset ℤ, lorentzNorm μ p q (fun x => ∑ i ∈ R, h i x) ≠ ∞) :
    T (fun x => ∑ i ∈ S, h i x) = ∑ i ∈ S, T (h i) := by
  induction S using Finset.induction_on with
  | empty => simp [Tzero hp hq hT]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [hT.1 (h i) _ (hm i) (by fun_prop) (by simpa using hs {i}) (hs S), ih]

def Syn (p q K : ℝ) := ∀ {E : Type} [MeasurableSpace E] (μ : Measure E) (S : Finset ℤ)
      (a : ℤ → ℝ) (h : ℤ → E → ℝ), (∀ i, 0 ≤ a i) →
      (∀ i ∈ S, ∀ x, |h i x| ≤ a i) →
      (∀ i ∈ S, μ {x | h i x ≠ 0} ≤ ENNReal.ofReal (wt 1 i)) →
      lorentzNorm μ p q (fun x => ∑ i ∈ S, h i x) ≤ ENNReal.ofReal (K * size p q S a)

lemma dual_pos (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T) :
    0 ≤ dualNorm μ p q T := by
  obtain ⟨M,hm,hb⟩ := hT.2.2.2
  exact (abs_nonneg _).trans ((unit_upper hp hq hm hb).2 (fun _ => 0) measurable_const
    (by rw [zero_norm hp hq]; exact bot_le))

lemma syn_dual (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T)
    {K : ℝ} (hK : 0 < K) (hsyn : Syn p q K) (S : Finset ℤ) (a : ℤ → ℝ) (u : ℤ → E → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, Measurable (u i))
    (hb : ∀ i x, |u i x| ≤ 1) (hs : ∀ i, μ {x | u i x ≠ 0} ≤ ENNReal.ofReal (wt 1 i))
    (hpos : 0 < size p q S a) :
    ∑ i ∈ S, a i * T (u i) ≤ K * size p q S a * dualNorm μ p q T := by
  let D := K * size p q S a
  have hd : 0 < D := mul_pos hK hpos
  let b (i : ℤ) := a i / D
  let v (i : ℤ) (x : E) := b i * u i x
  have hb' i : 0 ≤ b i := div_nonneg (ha _) hd.le
  have H (R : Finset ℤ) := hsyn μ R b v hb' (by
    intro i _ x
    unfold v
    rw [abs_mul,abs_of_nonneg (hb' i)]
    exact mul_le_of_le_one_right (hb' i) (hb i x)) (by
    intro i _
    refine (measure_mono ?_).trans (hs i)
    exact fun x hx h0 => hx (show v i x = 0 by simp [v,h0]))
  have hm (i) : Measurable (v i) := measurable_const.mul (hu _)
  have hz : K * size p q S b = 1 := by
    have hw i : 0 ≤ wt (1/p) i * a i := mul_nonneg (wt_pos _ _).le (ha _)
    simp only [size, b, ← mul_div_assoc, Real.div_rpow (hw _) hd.le, ← Finset.sum_div]
    rw [Real.div_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i) _)
      (by positivity), one_div q, Real.rpow_rpow_inv hd.le hq.ne', ← mul_div_assoc]
    simpa only [D,size,one_div] using div_self hd.ne'
  obtain ⟨M,hm',hM⟩ := hT.2.2.2
  have ht := le_trans (le_abs_self _) ((unit_upper hp hq hm' hM).2 _
    (S.measurable_fun_sum (f := v) (fun i _ => hm i)) ((H S).trans
      (ENNReal.ofReal_le_one.mpr hz.le)))
  rw [Tsum hp hq hT S hm (fun R => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H R))] at ht
  refine le_trans (b := D * ∑ i ∈ S, T (v i)) ?_ (mul_le_mul_of_nonneg_left ht hd.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hfi := bounded_fin hp hq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hs i))
    zero_le_one (hb i) (fun x hx => by simpa using hx)
  unfold v
  rw [hT.2.1 _ _ (hu i) hfi, ← mul_assoc,show b i = a i / D from rfl,mul_div_cancel₀ _ hd.ne']

/- Choose the coefficients that realize equality in finite sequence Hölder. -/
lemma lower {p' q' K : ℝ} (hpp : p.HolderConjugate p') (hqq : q.HolderConjugate q')
    (hK : 0 < K) (hsyn : Syn p q K) (hT : IsLorentzDualFunctional μ p q T)
    {g : E → ℝ} (hf : ∀ t, 0 < t → dist μ g t ≠ ∞) (hat : atoms μ T g) :
    lorentzNorm μ p' q' g ≤ ENNReal.ofReal
      ((p'/q') ^ (1/q') * 2 * (2 * K * dualNorm μ p q T)) := by
  have hp := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpp).1
  have hq := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hqq).1
  have hp' := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpp.symm).1
  have hq1 := (Real.holderConjugate_iff.mp hqq.symm).1
  have hq' := lt_trans zero_lt_one hq1
  have hd := dual_pos hp hq hT
  refine energy_profile hp' hq' (by positivity) hf ?_
  intro t ht S
  have H : ∀ i, ∃ u : E → ℝ, Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
      μ {x | u x ≠ 0} ≤ ENNReal.ofReal (wt 1 i) ∧ t i * wt 1 i / 2 ≤ T u := by
    intro i
    rcases ht i with hi|hi
    · exact ⟨fun _ => 0,measurable_const,by simp, by simp, by simp [hi,Tzero hp hq hT]⟩
    · exact hat i _ hi
  choose u hu hb hs hl using H
  let y i := wt (1/p') i * t i
  let a i := y i ^ (q'-1) / wt (1/p) i
  let L := ∑ i ∈ S, y i ^ q'
  have hy i : 0 ≤ y i := mul_nonneg (wt_pos _ _).le (ht.nn _)
  have ha i : 0 ≤ a i := div_nonneg (Real.rpow_nonneg (hy i) _) (wt_pos _ _).le
  have he : size p q S a = L ^ (1/q) := by
    unfold size L
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold a
    rw [mul_div_cancel₀ _ (wt_pos _ _).ne', ← Real.rpow_mul (hy i),
      hqq.symm.sub_one_mul_conj]
  change L ^ (1/q') ≤ _
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hy _) _
  rcases hL.eq_or_lt with hz|hL
  · rw [← hz,Real.zero_rpow (by positivity : 1/q' ≠ 0)]
    positivity
  have H' := syn_dual hp hq hT hK hsyn S a u ha hu hb hs (by rw [he]; positivity)
  have H'' : L / 2 ≤ ∑ i ∈ S, a i * T (u i) := by
    unfold L
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl i) (ha i))
    have hi : y i ^ q' = y i ^ (q'-1) * y i := by
      have hh := Real.rpow_add_of_nonneg (hy i) (by linarith : 0 ≤ q'-1) (by norm_num : (0:ℝ) ≤ 1)
      rwa [sub_add_cancel,Real.rpow_one] at hh
    rw [hi, wt_split hpp]
    unfold a
    have hw := (wt_pos (1/p) i).ne'
    rw [show t i * (wt (1/p) i * wt (1/p') i) / 2 = wt (1/p) i * (y i/2) by unfold y; ring,
      ← mul_assoc (_ / _), div_mul_cancel₀ _ hw, mul_div_assoc]
  have H := H''.trans H'
  rw [he] at H
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hL (1/q))
  rw [← Real.rpow_add hL, one_div q, one_div q', hqq.inv_add_inv_eq_one,Real.rpow_one]
  rw [one_div q] at H
  linarith

def ind (s : Set E) := s.indicator (fun _ => (1:ℝ))

lemma ind_meas {s : Set E} (hs : MeasurableSet s) : Measurable (ind s) :=
  measurable_const.indicator hs

lemma ind_fin (hp : 0 < p) (hq : 0 < q) {s : Set E} (hs : μ s ≠ ∞) :
    lorentzNorm μ p q (ind s) ≠ ∞ :=
  bounded_fin hp hq hs zero_le_one (by intro x; by_cases h : x ∈ s <;> simp [ind,h])
    (fun _ hx => indicator_of_notMem hx _)

lemma ind_int {s : Set E} (hs : MeasurableSet s) (g : E → ℝ) :
    (∫ x, g x * ind s x ∂μ) = ∫ x in s, g x ∂μ := by
  have H : (fun x => g x * ind s x) = s.indicator g := by
    ext x
    by_cases h : x ∈ s <;> simp [ind,h]
  rw [H, integral_indicator hs]

lemma Tsub (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : lorentzNorm μ p q f ≠ ∞) (hg' : lorentzNorm μ p q g ≠ ∞) :
    T (fun x => f x - g x) = T f - T g := by
  have hng : lorentzNorm μ p q (fun x => (-1) * g x) ≠ ∞ :=
    ne_top_of_le_ne_top hg' (norm_mono hp hq (by simp))
  simpa [sub_eq_add_neg, hT.2.1 (-1) _ hg hg'] using
    (hT.1 f (fun x => (-1) * g x) hf (measurable_const.mul hg) hf' hng).trans
      (congrArg (T f + ·) (hT.2.1 (-1) _ hg hg'))

lemma make_atoms (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T)
    {g : E → ℝ} (hg : Measurable g)
    (hr : ∀ t, 0 < t → ∀ s : Set E, MeasurableSet s → s ⊆ {x | t < |g x|} →
      IntegrableOn g s μ ∧ T (ind s) = ∫ x in s, g x ∂μ) : atoms μ T g := by
  intro i t ht
  let s := {x | t < |g x|}
  let A := {x | t < g x}
  let B := s \ A
  have hs : MeasurableSet s := measurableSet_lt measurable_const hg.abs
  have ha : MeasurableSet A := measurableSet_lt measurable_const hg
  have hb : MeasurableSet B := hs.diff ha
  have hsa : A ⊆ s := fun x hx => lt_of_lt_of_le (show t < g x from hx) (le_abs_self (g x))
  have hsb : B ⊆ s := diff_subset
  have hfs : μ s ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht.2.2
  have hfa := ne_top_of_le_ne_top hfs (measure_mono hsa)
  have hfb := ne_top_of_le_ne_top hfs (measure_mono hsb)
  refine ⟨fun x => ind A x - ind B x, (ind_meas ha).sub (ind_meas hb), ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ A <;> by_cases k : x ∈ B <;> simp [ind,h,k]
  · refine (measure_mono ?_).trans ht.2.2
    intro x hx
    by_contra h
    exact hx (by simp [ind,mt (@hsa x) h,mt (@hsb x) h])
  · obtain ⟨ha1,ha2⟩ := hr t ht.1 A ha hsa
    obtain ⟨hb1,hb2⟩ := hr t ht.1 B hb hsb
    rw [Tsub hp hq hT (ind_meas ha) (ind_meas hb) (ind_fin hp hq hfa) (ind_fin hp hq hfb),
      ha2,hb2]
    have h1 := setIntegral_mono_on (integrableOn_const (C := t) hfa) ha1 ha
      (fun x hx => (show t < g x from hx).le)
    have h2 := setIntegral_mono_on hb1 (integrableOn_const (C := -t) hfb) hb
      (fun x hx => by
        have hn : ¬ t < g x := hx.2
        have h := (lt_abs.mp (show t < |g x| from hx.1)).resolve_left hn
        linarith)
    rw [setIntegral_const,smul_eq_mul] at h1 h2
    have H := (ENNReal.ofReal_le_iff_le_toReal hfs).mp ht.2.1
    have he : μ s = μ B + μ A := by
      rw [← measure_union (show Disjoint B A from disjoint_sdiff_left) ha, show B ∪ A = s by unfold B; grind]
    rw [he,ENNReal.toReal_add hfb hfa] at H
    unfold Measure.real at h1 h2
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left H ht.1.le]

/- Order continuity is used both for countable additivity on indicators
and for approximation by simple functions. -/
lemma vanish {ι : Type} [SemilatticeSup ι] [OrderBot ι] [Countable ι] (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T)
    {f : ι → E → ℝ} (hm : ∀ n, Measurable (f n)) (hf : lorentzNorm μ p q (f ⊥) ≠ ∞)
    (ha : ∀ x, Antitone fun n => |f n x|) (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => T (f n)) atTop (𝓝 0) := by
  let F n (t : ℝ) := ENNReal.ofReal (t ^ (q - 1)) * dist μ (f n) t ^ (q/p)
  have hF n : Measurable (F n) :=
    (show Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (q-1))) by fun_prop).mul
      (ENNReal.continuous_rpow_const.measurable.comp (ant_dist μ (f n)).measurable)
  have ha' n t : dist μ (f n) t ≤ dist μ (f ⊥) t :=
    measure_mono fun x hx => lt_of_lt_of_le hx (ha x (bot_le))
  have he : Tendsto (fun n => energy μ p q (f n)) atTop (𝓝 0) := by
    have hh : (∫⁻ _ : ℝ in Ioi 0, (0:ℝ≥0∞)) = 0 := by simp
    rw [← hh]
    refine tendsto_lintegral_filter_of_dominated_convergence (F ⊥) (Eventually.of_forall hF)
      (Eventually.of_forall fun n => Eventually.of_forall fun t => mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow (ha' n t) (by positivity)) bot_le) (energy_fin hp hq hf) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let s := fun n => {x | t < |f n x|}
    have hs : (⋂ n, s n) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hh := ((hl x).abs.eventually (gt_mem_nhds (show |(0:ℝ)| < t by simpa using ht)))
      obtain ⟨n,hn⟩ := hh.exists
      exact (show t < |f n x| from mem_iInter.mp hx n).not_ge (le_of_lt hn)
    have hd : Tendsto (fun n => dist μ (f n) t) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := s)
        (fun n => (measurableSet_lt measurable_const (hm n).abs).nullMeasurableSet)
        (fun i j hij x hx => lt_of_lt_of_le hx (ha x hij)) ⟨⊥,dist_fin hp hq hf ht⟩
      rw [hs,measure_empty] at h
      exact h
    have hh := ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := q/p)).continuousAt.tendsto.comp hd)
      (Or.inr (ENNReal.ofReal_ne_top (r := t ^ (q-1))))
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (div_pos hq hp), mul_zero] using hh
  have hn := ENNReal.Tendsto.const_mul
    ((ENNReal.continuous_rpow_const (y := 1/q)).continuousAt.tendsto.comp he)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (x := ENNReal.ofReal p)
      (by positivity : 0 ≤ 1/q) ENNReal.ofReal_ne_top))
  have hn' : Tendsto (fun n => lorentzNorm μ p q (f n)) atTop (𝓝 0) := by
    simpa only [norm_eq, Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), mul_zero] using hn
  obtain ⟨M,hm',hM⟩ := hT.2.2.2
  have h := (tendsto_const_nhds (x := M)).mul ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hn')
  rw [ENNReal.toReal_zero,mul_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h
  rw [Real.norm_eq_abs]
  exact hM _ (hm n) (ne_top_of_le_ne_top hf
    (norm_mono hp hq fun x => ha x (bot_le)))

lemma sum_ind {ι : Type} (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T)
    (f : ι → Set E) (hm : ∀ i, MeasurableSet (f i)) (hf : ∀ i, μ (f i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint f)) (S : Finset ι) :
    T (ind (⋃ i ∈ S, f i)) = ∑ i ∈ S, T (ind (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ind, Tzero hp hq hT, show T 0 = 0 from Tzero hp hq hT]
  | @insert i S hi ih =>
    have h : Disjoint (f i) (⋃ j ∈ S, f j) :=
      disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        hd (by rintro rfl; contradiction)
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert, ← ih]
    rw [show ind (f i ∪ ⋃ j ∈ S, f j) = fun x => ind (f i) x + ind (⋃ j ∈ S, f j) x from
      Set.indicator_union_of_disjoint h _]
    exact hT.1 _ _ (ind_meas (hm _)) (ind_meas (MeasurableSet.biUnion S.countable_toSet
      fun i _ => hm i)) (ind_fin hp hq (hf i)) (ind_fin hp hq
        (ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun j _ => hf j) (measure_biUnion_finset_le _ _)))

lemma add_ind (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T)
    (f : ℕ → Set E) (hm : ∀ i, MeasurableSet (f i)) (hf : μ (⋃ i, f i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i => T (ind (f i))) (T (ind (⋃ i, f i))) := by
  classical
  let A := ⋃ i, f i
  let u (S : Finset ℕ) := ⋃ i ∈ S, f i
  have hu (S) : u S ⊆ A := iUnion₂_subset fun i _ => subset_iUnion f i
  have hum (S : Finset ℕ) : MeasurableSet (u S) :=
    MeasurableSet.biUnion S.countable_toSet fun i _ => hm i
  have huf S := ne_top_of_le_ne_top hf (measure_mono (hu S))
  have ham : MeasurableSet A := MeasurableSet.iUnion hm
  let g (S) (x : E) := ind (u S) x - ind A x
  have hz : Tendsto (fun S => T (g S)) atTop (𝓝 0) := by
    apply vanish hp hq hT (fun S => (ind_meas (hum S)).sub (ind_meas ham))
    · exact ne_top_of_le_ne_top (ind_fin hp hq hf) (norm_mono hp hq (by
        intro x; simp [g,u,ind,A]))
    · intro x S R h
      have he : u S ⊆ u R := fun x hx => by
        obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨i,h hi,hx⟩
      by_cases h1 : x ∈ u S
      · simp [g,ind,h1,he h1]
      by_cases h2 : x ∈ u R
      · simp [g,ind,h2,hu R h2]
      simp [g,ind,h1,h2]
    · intro x
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ A
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with S hS
        have hu' : x ∈ u S := mem_iUnion₂.mpr ⟨i,hS (by simp),hi⟩
        simp [g,ind,hx,hu']
      · exact Eventually.of_forall fun S => by simp [g,ind,hx,mt (@hu S x) hx]
  have H := hz.add (tendsto_const_nhds (x := T (ind A)))
  rw [zero_add] at H
  apply H.congr
  intro S
  unfold g
  rw [Tsub hp hq hT (ind_meas (hum S)) (ind_meas ham) (ind_fin hp hq (huf S))
    (ind_fin hp hq hf),sub_add_cancel]
  exact sum_ind hp hq hT f hm (fun i => ne_top_of_le_ne_top hf
    (measure_mono (subset_iUnion f i))) hd S

/- On a set of finite measure, the functional on indicators defines an
absolutely continuous signed measure. -/
lemma local_rep (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T)
    {s : Set E} (hs : MeasurableSet s) (hf : μ s ≠ ∞) :
    ∃ g : E → ℝ, Measurable g ∧ IntegrableOn g s μ ∧
       ∀ t : Set E, MeasurableSet t → t ⊆ s → T (ind t) = ∫ x in t, g x ∂μ := by
  classical
  let v : Set E → ℝ := fun t => if MeasurableSet t then T (ind (t ∩ s)) else 0
  have hv (t) (ht : MeasurableSet t) : v t = T (ind (t ∩ s)) := if_pos ht
  have h0 : ind (∅ : Set E) = fun _ => 0 := by ext; simp [ind]
  let V : SignedMeasure E := {
    measureOf' := v
    empty' := by rw [hv _ MeasurableSet.empty, empty_inter, h0, Tzero hp hq hT]
    not_measurable' := fun _ ht => if_neg ht
    m_iUnion' := by
      intro f hm hd
      simp_rw [hv _ (MeasurableSet.iUnion hm), hv _ (hm _), iUnion_inter]
      exact add_ind hp hq hT (fun i => f i ∩ s) (fun i => (hm i).inter hs)
        (ne_top_of_le_ne_top hf (measure_mono (iUnion_subset fun _ => inter_subset_right)))
        (fun _ _ h => (hd h).mono inter_subset_left inter_subset_left) }
  have hv' (t) (ht : MeasurableSet t) : V t = T (ind (t ∩ s)) := hv t ht
  have ac : V ≪ᵥ (μ.restrict s).toENNRealVectorMeasure := by
    refine VectorMeasure.AbsolutelyContinuous.mk ?_
    intro t ht ht0
    rw [Measure.toENNRealVectorMeasure_apply_measurable ht, Measure.restrict_apply ht] at ht0
    rw [hv' t ht, ← Tzero hp hq hT]
    refine hT.2.2.1 _ _ (ind_meas (ht.inter hs)) measurable_const
      (ind_fin hp hq (by rw [ht0]; simp)) (by rw [zero_norm hp hq]; simp) ?_
    filter_upwards [ae_iff.mpr (show μ {x | ¬ x ∉ t ∩ s} = 0 by simpa using ht0)] with x hx
    exact indicator_of_notMem hx _
  haveI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using lt_top_iff_ne_top.mpr hf⟩
  refine ⟨_,V.measurable_rnDeriv (μ.restrict s), V.integrable_rnDeriv _, ?_⟩
  intro t ht hts
  have H := congrArg (fun w : SignedMeasure E => w t) (V.withDensityᵥ_rnDeriv_eq _ ac)
  change (μ.restrict s).withDensityᵥ (V.rnDeriv (μ.restrict s)) t = V t at H
  rwa [withDensityᵥ_apply (V.integrable_rnDeriv _) ht,
    Measure.restrict_restrict_of_subset hts,hv' t ht, inter_eq_left.mpr hts,eq_comm] at H

lemma ind_bound (hp : 0 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Set E, MeasurableSet s → ∀ b : ℝ, 0 ≤ b → μ s ≤ ENNReal.ofReal b →
      |T (ind s)| ≤ C * b ^ (1/p) := by
  obtain ⟨M,hm,hM⟩ := hT.2.2.2
  refine ⟨M * (p ^ (1/q) * (1 / q) ^ (1/q)), by positivity, ?_⟩
  intro s hs b hb h
  have he : energy μ p q (ind s) ≤ ENNReal.ofReal ((1 / q) * b ^ (q/p)) := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hb (by positivity),
      ← Real.one_rpow q, ← ker_int (by norm_num) hq, ← lintegral_mul_const _ (ker_meas _ _)]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    change 0 < t at ht
    unfold ker
    split_ifs with h1
    · apply mul_le_mul_of_nonneg_left _ bot_le
      refine ENNReal.rpow_le_rpow ((measure_mono ?_).trans h) (by positivity)
      intro x hx
      by_contra hxs
      have : t < |ind s x| := hx
      simp [ind,hxs,ht.not_gt] at this
    · have he : dist μ (ind s) t = 0 := by
        rw [dist,show {x | t < |ind s x|} = ∅ from Set.eq_empty_iff_forall_notMem.mpr ?_,measure_empty]
        intro x
        by_cases hxs : x ∈ s <;> simp [ind,hxs,h1,ht.not_gt]
      simp [he,ENNReal.zero_rpow_of_pos (div_pos hq hp)]
  refine (hM _ (ind_meas hs) (ind_fin hp hq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h))).trans ?_
  rw [mul_assoc M]
  refine mul_le_mul_of_nonneg_left ?_ hm
  rw [norm_eq, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hp.le, mul_assoc]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hh (by positivity : 0 ≤ 1/q)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hb,
    show q / p * (1 / q) = 1 / p by field_simp]

/- If no finite set blocked all remaining tests of a fixed sign and size,
n disjoint tests would give linear growth. The indicator estimate only
allows growth of order n ^ (1/p). Using both signs and countably many
thresholds gives a countable cover of all contributions from indicators. -/
lemma block (hp : 1 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T)
    (d : ℝ) (hd : |d| = 1) (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ s : Set E, MeasurableSet s ∧ μ s ≠ ∞ ∧
      ∀ t, MeasurableSet t → μ t ≤ ENNReal.ofReal b → Disjoint t s → d * T (ind t) < ε := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨C,hC,hbnd⟩ := ind_bound hp0 hq hT
  by_contra! H
  have aux : ∀ n : ℕ, ∃ s, MeasurableSet s ∧ μ s ≤ ENNReal.ofReal (n*b) ∧
      n * ε ≤ d * T (ind s) := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅,MeasurableSet.empty,by simp,?_⟩
      rw [show ind (∅ : Set E) = fun _ => 0 by ext; simp [ind], Tzero hp0 hq hT]
      simp
    | succ n ih =>
      obtain ⟨s,hs,hf,he⟩ := ih
      have hs' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
      obtain ⟨t,ht,ht',hdj,hl⟩ := H s hs hs'
      refine ⟨s ∪ t, hs.union ht, ?_, ?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul,ENNReal.ofReal_add (by positivity) hb.le]
        exact (measure_union_le _ _).trans (add_le_add hf ht')
      · rw [show ind (s ∪ t) = (fun x => ind s x + ind t x) from
          Set.indicator_union_of_disjoint hdj.symm _, hT.1 _ _ (ind_meas hs) (ind_meas ht)
            (ind_fin hp0 hq hs') (ind_fin hp0 hq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht')),
            Nat.cast_succ]
        linarith
  have hr : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  let D := C * b ^ (1/p) / ε
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (D ^ (1 - 1/p)⁻¹)
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have HL := Real.rpow_lt_rpow (by positivity) hn hr
  rw [Real.rpow_inv_rpow hD hr.ne',Real.rpow_sub hn0,Real.rpow_one] at HL
  obtain ⟨s,hs,hf,he⟩ := aux n
  have H := he.trans ((le_abs_self _).trans (by
    rw [abs_mul,hd,one_mul]
    exact hbnd s hs (n*b) (by positivity) hf : |d * T (ind s)| ≤ C * ((n:ℝ)*b)^(1/p)))
  unfold D at HL
  rw [div_lt_div_iff₀ hε (by positivity)] at HL
  rw [Real.mul_rpow hn0.le hb.le] at H
  linarith

lemma cover (hp : 1 < p) (hq : 0 < q) (hT : IsLorentzDualFunctional μ p q T) :
    ∃ f : ℕ → Set E, (∀ i, MeasurableSet (f i)) ∧ (∀ i, μ (f i) ≠ ∞) ∧
      Pairwise (Function.onFun Disjoint f) ∧
      ∀ t, MeasurableSet t → μ t ≠ ∞ → Disjoint t (⋃ i, f i) → T (ind t) = 0 := by
  have aux (n : ℕ) : ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧
      ∀ t, MeasurableSet t → μ t ≤ ENNReal.ofReal (n+1) → Disjoint t s →
        |T (ind t)| < 1 / ((n:ℝ)+1) := by
    obtain ⟨s,hs,hf,h⟩ := block hp hq hT 1 (by simp) (n+1) (1 / ((n:ℝ)+1)) (by positivity) (by positivity)
    obtain ⟨r,hr,hg,k⟩ := block hp hq hT (-1) (by simp) (n+1) (1 / ((n:ℝ)+1)) (by positivity) (by positivity)
    refine ⟨s ∪ r,hs.union hr,ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩)
      (measure_union_le _ _),fun t ht ht' hd => ?_⟩
    have H := h t ht ht' (hd.mono_right subset_union_left)
    have K := k t ht ht' (hd.mono_right subset_union_right)
    rw [abs_lt]
    constructor <;> linarith
  choose s hm hf hs using aux
  refine ⟨disjointed s,MeasurableSet.disjointed hm, fun i => ne_top_of_le_ne_top (hf i)
    (measure_mono (disjointed_subset _ _)),disjoint_disjointed _,?_⟩
  rw [iUnion_disjointed]
  intro t ht ht' hd
  by_contra hn
  obtain ⟨n,hnn⟩ := exists_nat_gt (max (μ t).toReal (1 / |T (ind t)|))
  have h1 := (le_max_left _ _).trans hnn.le
  have h2 := (le_max_right _ _).trans hnn.le
  have H := hs n t ht (by
    exact (ENNReal.ofReal_toReal ht').symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (hd.mono_right (subset_iUnion s n))
  rw [div_le_iff₀ (abs_pos.mpr (by assumption))] at h2
  rw [lt_div_iff₀ (by positivity)] at H
  nlinarith [abs_nonneg (T (ind t))]

lemma closed_norm (hp : 0 < p) (hq : 0 < q) (g : E → ℝ)
    (u : ℕ → Set E) (hu : Monotone u) (hz : ∀ x ∉ ⋃ i, u i, g x = 0)
    {B : ℝ≥0∞} (hb : ∀ i, lorentzNorm μ p q ((u i).indicator g) ≤ B) :
    lorentzNorm μ p q g ≤ B := by
  let f := fun i => (u i).indicator g
  have hd (t) (ht : 0 < t) (i) : {x | t < |f i x|} = {x | t < |g x|} ∩ u i := by
    ext x
    by_cases hx : x ∈ u i <;> simp [f,hx,ht.not_gt]
  have hdt (t : ℝ) : Monotone (fun i => dist μ (f i) t) := by
    intro i j hij
    apply measure_mono
    intro x hx
    change t < |f i x| at hx
    change t < |f j x|
    by_cases h : x ∈ u i
    · simpa [f,h,hu hij h] using hx
    · have ht : t < 0 := by simpa [f,h] using hx
      exact ht.trans_le (abs_nonneg _)
  let F := fun i (t : ℝ) => ENNReal.ofReal (t ^ (q - 1)) * dist μ (f i) t ^ (q/p)
  have hF i : Measurable (F i) :=
    (show Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (q-1))) by fun_prop).mul
      (ENNReal.continuous_rpow_const.measurable.comp (ant_dist μ (f i)).measurable)
  have hm : Monotone F := fun i j hij t => mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow (hdt t hij) (by positivity)) bot_le
  have he : energy μ p q g ≤ ⨆ i, energy μ p q (f i) := by
    change _ ≤ ⨆ i, ∫⁻ t : ℝ in Ioi 0, F i t
    rw [← lintegral_iSup hF hm]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have hlim : Tendsto (fun i => dist μ (f i) t) atTop (𝓝 (dist μ g t)) := by
      have h := tendsto_measure_iUnion_atTop (μ := μ)
        (s := fun i => {x | t < |f i x|}) (by
          intro i j hij
          simp only [hd t ht]
          exact fun x hx => ⟨hx.1,hu hij hx.2⟩)
      have heq : (⋃ i, {x | t < |f i x|}) = {x | t < |g x|} := by
        simp_rw [hd t ht]
        rw [← inter_iUnion,inter_eq_left]
        intro x hx
        by_contra h
        have H : t < |g x| := hx
        rw [hz x h,abs_zero] at H
        exact (show 0 < t from ht).not_ge H.le
      rw [heq] at h
      exact h
    have hh := ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := q/p)).continuousAt.tendsto.comp hlim)
      (Or.inr (ENNReal.ofReal_ne_top (r := t ^ (q-1))))
    exact le_of_tendsto hh (Eventually.of_forall fun i => le_iSup (fun i => F i t) i)
  have hE : Monotone (fun i => energy μ p q (f i)) :=
    fun i j hij => lintegral_mono (hm hij)
  have H := ENNReal.Tendsto.const_mul
    ((ENNReal.continuous_rpow_const (y := 1/q)).continuousAt.tendsto.comp (tendsto_atTop_iSup hE))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (x := ENNReal.ofReal p)
      (by positivity : 0 ≤ 1/q) ENNReal.ofReal_ne_top))
  rw [norm_eq]
  exact (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow he (by positivity : 0 ≤ 1/q)) bot_le).trans
    (le_of_tendsto H (Eventually.of_forall hb))

lemma int_ind {p' q' : ℝ} (hpp : p.HolderConjugate p') (hqq : q.HolderConjugate q')
    {g : E → ℝ} (hg : Measurable g) (hg' : lorentzNorm μ p' q' g ≠ ∞)
    {s : Set E} (hs : MeasurableSet s) (hf : μ s ≠ ∞) : IntegrableOn g s μ := by
  have hp := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpp).1
  have hq := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hqq).1
  have H := (holder hpp hqq (ind_meas hs) hg (ind_fin hp hq hf) hg').1
  apply (integrable_indicator_iff hs).mp
  have he : (fun x => g x * ind s x) = s.indicator g := by
    ext x
    by_cases hx : x ∈ s <;> simp [ind,hx]
  rwa [he] at H

lemma dual {p' q' : ℝ} (hpp : p.HolderConjugate p') (hqq : q.HolderConjugate q')
    {g : E → ℝ} (hg : Measurable g) (hg' : lorentzNorm μ p' q' g ≠ ∞) :
    IsLorentzDualFunctional μ p q (fun f => ∫ x, g x * f x ∂μ) ∧
    dualNorm μ p q (fun f => ∫ x, g x * f x ∂μ) ≤
      upper p q p' q' * (lorentzNorm μ p' q' g).toReal := by
  have hp := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpp).1
  have hp' := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpp.symm).1
  have hq := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hqq).1
  have hq' := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hqq.symm).1
  have hm := mul_nonneg (upper_pos hp hq hp' hq').le
    (ENNReal.toReal_nonneg (a := lorentzNorm μ p' q' g))
  have hb := fun f hf hf' => (holder hpp hqq (f := f) hf hg hf' hg').2
  refine ⟨⟨?_,?_,?_,_,hm,hb⟩,(unit_upper (T := fun f => ∫ x, g x * f x ∂μ) hp hq hm hb).1⟩
  · intro f h hf hh hf' hh'
    simp only [mul_add]
    exact integral_add (holder hpp hqq hf hg hf' hg').1 (holder hpp hqq hh hg hh' hg').1
  · intro c f hf hf'
    simp only [mul_left_comm (g _) c, integral_const_mul]
  · intro f h hf hh hf' hh' he
    exact integral_congr_ae (he.mono fun x hx => by simp [hx])

/- Equality on indicators extends first to simple functions and then by
approximation with monotonically decreasing absolute errors. -/
lemma agree (hp : 0 < p) (hq : 0 < q)
    {U : (E → ℝ) → ℝ} (hT : IsLorentzDualFunctional μ p q T)
    (hU : IsLorentzDualFunctional μ p q U)
    (hi : ∀ s, MeasurableSet s → μ s ≠ ∞ → T (ind s) = U (ind s))
    (f : E → ℝ) (hf : Measurable f) (hf' : lorentzNorm μ p q f ≠ ∞) : T f = U f := by
  classical
  have hs : ∀ a : SimpleFunc E ℝ, lorentzNorm μ p q a ≠ ∞ → T a = U a := by
    intro a
    induction a using SimpleFunc.induction with
    | @const c s h =>
      intro hfin
      let A := SimpleFunc.piecewise s h (SimpleFunc.const E c) (SimpleFunc.const E 0)
      have he : (A : E → ℝ) = fun x => c * ind s x := by
        ext x
        by_cases hx : x ∈ s <;> simp [A,SimpleFunc.piecewise_apply,hx,ind]
      change T A = U A
      rw [he]
      by_cases hc : c = 0
      · simp only [hc,zero_mul,Tzero hp hq hT,Tzero hp hq hU]
      have hsf : μ s ≠ ∞ := by
        have hx := abs_pos.mpr hc
        refine ne_top_of_le_ne_top (dist_fin hp hq (f := A) hfin
          (show 0 < |c| / 2 by positivity)) (measure_mono ?_)
        intro x hx'
        change |c|/2 < |A x|
        rw [he]
        simp only [ind,indicator_of_mem hx',mul_one]
        linarith
      rw [hT.2.1 _ _ (ind_meas h) (ind_fin hp hq hsf),
        hU.2.1 _ _ (ind_meas h) (ind_fin hp hq hsf),hi _ h hsf]
    | @add a b hd ha hb =>
      intro hfin
      have H (x) : |a x| ≤ |a x + b x| ∧ |b x| ≤ |a x + b x| := by
        by_cases h : a x = 0
        · simp [h]
        have h' : b x = 0 := by
          by_contra hn
          exact Set.disjoint_left.mp hd (show x ∈ Function.support a from h) hn
        simp [h']
      have hfa : lorentzNorm μ p q a ≠ ∞ :=
        ne_top_of_le_ne_top hfin (norm_mono hp hq fun x => (H x).1)
      have hfb : lorentzNorm μ p q b ≠ ∞ :=
        ne_top_of_le_ne_top hfin (norm_mono hp hq fun x => (H x).2)
      change T (fun x => a x + b x) = U (fun x => a x + b x)
      rw [hT.1 _ _ a.measurable b.measurable hfa hfb,
        hU.1 _ _ a.measurable b.measurable hfa hfb,ha hfa,hb hfb]
  let a := SimpleFunc.approxOn f hf univ 0 (mem_univ _)
  let r (n : ℕ) (x : E) := a n x - f x
  have hr (n) : Measurable (r n) := (a n).measurable.sub hf
  have hr0 : lorentzNorm μ p q (r ⊥) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf' (norm_mono hp hq fun x => ?_)
    change |a 0 x - f x| ≤ _
    simp [a,SimpleFunc.approxOn_zero]
  have ha (x) : Antitone fun n => |r n x| := by
    intro i j hij
    have H := SimpleFunc.edist_approxOn_mono hf (mem_univ (0:ℝ)) x hij
    rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at H
    exact H
  have hl (x) : Tendsto (fun n => r n x) atTop (𝓝 0) := by
    have H := (SimpleFunc.tendsto_approxOn hf (mem_univ (0:ℝ))
      (x := x) (by simp)).sub (tendsto_const_nhds (x := f x))
    rw [sub_self] at H
    exact H
  have hlim (V) (hV : IsLorentzDualFunctional μ p q V) :
      Tendsto (fun n => V (a n)) atTop (𝓝 (V f)) := by
    have H := (vanish hp hq hV hr hr0 ha hl).add (tendsto_const_nhds (x := V f))
    rw [zero_add] at H
    apply H.congr
    intro n
    have hfr := ne_top_of_le_ne_top hr0 (norm_mono (f := r n) hp hq fun x => ha x bot_le)
    have he : (fun x => r n x + f x) = a n := by ext; simp [r]
    exact ((hV.1 _ _ (hr n) hf hfr hf').symm.trans (congrArg V he))
  have hn n : lorentzNorm μ p q (a n) ≠ ∞ := by
    have hfr := ne_top_of_le_ne_top hr0 (norm_mono (f := r n) hp hq fun x => ha x bot_le)
    have H : ∀ x, |a n x| ≤ 2 * |f x| := by
      intro x
      have h : |r n x| ≤ |f x| := by
        simpa [r,a,SimpleFunc.approxOn_zero] using ha x (show 0 ≤ n from Nat.zero_le n)
      have h' := abs_add_le (r n x) (f x)
      rw [show r n x + f x = a n x by simp [r]] at h'
      linarith
    let s := (a n).range
    let A := fun c : ℝ => {x | a n x = c ∧ c ≠ 0}
    have hfin (c : ℝ) : μ (A c) ≠ ∞ := by
      by_cases hc : c = 0
      · simp [A,hc]
      have hc' := abs_pos.mpr hc
      refine ne_top_of_le_ne_top (dist_fin hp hq hf' (show 0 < |c|/3 by positivity))
        (measure_mono ?_)
      intro x hx
      have HH := H x
      rw [show a n x = c from hx.1] at HH
      change |c|/3 < |f x|
      linarith
    have hsf : μ (⋃ c ∈ s, A c) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.sum_ne_top.mpr (fun c _ => hfin c)) (measure_biUnion_finset_le _ _)
    refine bounded_fin hp hq hsf (Finset.sum_nonneg (s := s) (f := fun c => |c|)
      (fun c _ => abs_nonneg _)) ?_ ?_
    · intro x
      exact Finset.single_le_sum (f := fun c => |c|) (fun _ _ => abs_nonneg _) ((a n).mem_range_self x)
    · intro x hx
      by_contra he
      exact hx (mem_iUnion₂.mpr ⟨a n x,(a n).mem_range_self x,rfl,he⟩)
  exact tendsto_nhds_unique ((hlim T hT).congr (fun n => hs (a n) (hn n))) (hlim U hU)

/- Join local densities on disjoint sets. The dual tests uniformly bound
the norm on finite unions. Monotone convergence gives the global bound. -/
lemma rep_ind (hp : 1 < p) (hq : 1 < q) {K : ℝ} (hK : 0 < K) (hsyn : Syn p q K)
    (hT : IsLorentzDualFunctional μ p q T) :
    ∃ g : E → ℝ, Measurable g ∧ lorentzNorm μ (conjExp p) (conjExp q) g ≠ ∞ ∧
      ∀ t, MeasurableSet t → μ t ≠ ∞ → T (ind t) = ∫ x in t, g x ∂μ := by
  classical
  have hp0 := zero_lt_one.trans hp
  have hq0 := zero_lt_one.trans hq
  have hp' := zero_lt_one.trans (cj hp)
  have hq' := zero_lt_one.trans (cj hq)
  obtain ⟨s,hm,hf,hd,hz⟩ := cover hp hq0 hT
  choose v hv hvf hve using fun i => local_rep hp0 hq0 hT (hm i) (hf i)
  let g (x : E) := ∑' i, (s i).indicator (v i) x
  have hg : Measurable g := Measurable.tsum (f := fun i => (s i).indicator (v i))
    (fun i => (hv i).indicator (hm i))
  let A := ⋃ i, s i
  have ha : MeasurableSet A := MeasurableSet.iUnion hm
  have hge i : EqOn g (v i) (s i) := by
    intro x hx
    unfold g
    rw [tsum_eq_single i,indicator_of_mem hx]
    intro j hj
    exact indicator_of_notMem (Set.disjoint_left.mp (hd hj.symm) hx) _
  have hgz (x) (hx : x ∉ A) : g x = 0 := by
    have h (i : ℕ) : x ∉ s i := fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)
    simp [g,h]
  have hgt (t : Set E) (ht : MeasurableSet t) (htf : μ t ≠ ∞) (hts : t ⊆ A)
      (hgi : IntegrableOn g t μ) : T (ind t) = ∫ x in t, g x ∂μ := by
    let w := fun i => t ∩ s i
    have hw : (⋃ i, w i) = t := by
      unfold w
      rw [← inter_iUnion,inter_eq_left.mpr hts]
    have hwm (i) : MeasurableSet (w i) := ht.inter (hm i)
    have hwd : Pairwise (Function.onFun Disjoint w) :=
      fun _ _ h => (hd h).mono inter_subset_right inter_subset_right
    have H := add_ind hp0 hq0 hT w hwm (by rwa [hw]) hwd
    rw [← hw, integral_iUnion hwm hwd (by rwa [hw]), ← H.tsum_eq]
    refine tsum_congr fun i => ?_
    rw [hve i _ (hwm _) inter_subset_right]
    exact setIntegral_congr_fun (hwm _) (fun x hx => (hge i hx.2).symm)
  let u (n : ℕ) := ⋃ i ∈ Finset.range n, s i
  have hum n : MeasurableSet (u n) := MeasurableSet.biUnion (Finset.range n).countable_toSet
    fun i _ => hm i
  have huf n : μ (u n) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun i _ => hf i)
    (measure_biUnion_finset_le _ _)
  have hut n : u n ⊆ A := iUnion₂_subset fun i _ => subset_iUnion s i
  have hgi n : IntegrableOn g (u n) μ :=
    integrableOn_finset_iUnion.mpr fun i _ => (hvf i).congr_fun (hge i).symm (hm i)
  have hg' : lorentzNorm μ (conjExp p) (conjExp q) g ≠ ∞ := by
    have hun : Monotone u := by
      intro m n h x hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i,Finset.range_mono h hi,hx⟩
    have hzu : ∀ x ∉ ⋃ n, u n, g x = 0 := by
      intro x hx
      apply hgz
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hx (mem_iUnion.mpr ⟨i+1,mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),hi⟩⟩)
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (closed_norm hp' hq' g u hun hzu
      (B := ENNReal.ofReal ((conjExp p / conjExp q) ^ (1 / conjExp q) * 2 *
        (2 * K * dualNorm μ p q T))) ?_)
    intro n
    have hsub (t : ℝ) (ht : 0 < t) :
        {x | t < |(u n).indicator g x|} ⊆ u n := by
      intro x hx
      by_contra h
      have H : t < |(u n).indicator g x| := hx
      simp [h,ht.not_gt] at H
    refine lower (conj hp) (conj hq) hK hsyn hT
      (fun t ht => ne_top_of_le_ne_top (huf n) (measure_mono (hsub t ht)))
      (make_atoms hp0 hq0 hT (hg.indicator (hum n)) ?_)
    intro t ht r hr hr'
    have hru := hr'.trans (hsub t ht)
    have he : EqOn ((u n).indicator g) g r := fun x hx => indicator_of_mem (hru hx) _
    have hi := (hgi n).mono_set hru
    exact ⟨hi.congr_fun he.symm hr, (hgt _ hr (ne_top_of_le_ne_top (huf n) (measure_mono hru))
      (hru.trans (hut n)) hi).trans (setIntegral_congr_fun hr he.symm)⟩
  refine ⟨g,hg,hg',?_⟩
  intro t ht ht'
  let r := t ∩ A
  let z := t \ A
  have hr : MeasurableSet r := ht.inter ha
  have hzm : MeasurableSet z := ht.diff ha
  have hrf := ne_top_of_le_ne_top ht' (measure_mono (show r ⊆ t from inter_subset_left))
  have hzf := ne_top_of_le_ne_top ht' (measure_mono (show z ⊆ t from diff_subset))
  have hri := int_ind (conj hp) (conj hq) hg hg' hr hrf
  have hzi := int_ind (conj hp) (conj hq) hg hg' hzm hzf
  have he : t = r ∪ z := by unfold r z; grind
  have hdis : Disjoint r z := disjoint_sdiff_right.mono_left inter_subset_right
  have hzero : (∫ x in z, g x ∂μ) = 0 := by
    rw [setIntegral_congr_fun hzm (g := fun _ => 0) (fun x hx => hgz x hx.2)]
    simp
  rw [he,setIntegral_union hdis hzm hri hzi,hzero,
    show ind (r ∪ z) = (fun x => ind r x + ind z x) from Set.indicator_union_of_disjoint hdis _,
    hT.1 _ _ (ind_meas hr) (ind_meas hzm) (ind_fin hp0 hq0 hrf) (ind_fin hp0 hq0 hzf),
    hz z hzm hzf disjoint_sdiff_left,hgt r hr hrf inter_subset_right hri]

/- The positive level sets of either density have finite measure.
Their countable union covers all points where the densities could differ. -/
lemma unique (hp : 1 < p) (hq : 1 < q)
    {g h : E → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hg' : lorentzNorm μ (conjExp p) (conjExp q) g ≠ ∞)
    (hh' : lorentzNorm μ (conjExp p) (conjExp q) h ≠ ∞)
    (he : ∀ s, MeasurableSet s → μ s ≠ ∞ → (∫ x in s, g x ∂μ) = ∫ x in s, h x ∂μ) :
    g =ᵐ[μ] h := by
  have hp' := zero_lt_one.trans (cj hp)
  have hq' := zero_lt_one.trans (cj hq)
  have H (s : Set E) (hs : MeasurableSet s) (hf : μ s ≠ ∞) :
      ∀ᵐ x ∂μ, x ∈ s → g x = h x := by
    haveI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using lt_top_iff_ne_top.mpr hf⟩
    rw [← ae_restrict_iff' hs]
    have h1 := int_ind (conj hp) (conj hq) hg hg' hs hf
    have h2 := int_ind (conj hp) (conj hq) hh hh' hs hf
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ.restrict s)
      (f := g) (g := h) (fun t _ _ => Integrable.integrableOn h1)
      (fun t _ _ => Integrable.integrableOn h2) ?_
    intro t ht ht'
    rw [Measure.restrict_restrict ht]
    exact he _ (ht.inter hs) (ne_top_of_le_ne_top hf (measure_mono inter_subset_right))
  let t (n : ℕ) := 1 / ((n:ℝ)+1)
  have ht n : 0 < t n := by unfold t; positivity
  have ha : ∀ᵐ x ∂μ, ∀ n, t n < |g x| → g x = h x := ae_all_iff.mpr fun n =>
    H _ (measurableSet_lt measurable_const hg.abs) (dist_fin hp' hq' hg' (ht n))
  have hb : ∀ᵐ x ∂μ, ∀ n, t n < |h x| → g x = h x := ae_all_iff.mpr fun n =>
    H _ (measurableSet_lt measurable_const hh.abs) (dist_fin hp' hq' hh' (ht n))
  filter_upwards [ha,hb] with x hx hy
  by_cases h1 : g x = 0
  · by_cases h2 : h x = 0
    · exact h1.trans h2.symm
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr h2)
    exact hy n hn
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr h1)
  exact hx n hn

lemma rep (hp : 1 < p) (hq : 1 < q) {K : ℝ} (hK : 0 < K) (hsyn : Syn p q K)
    (hT : IsLorentzDualFunctional μ p q T) :
    ∃ g : E → ℝ, Measurable g ∧ lorentzNorm μ (conjExp p) (conjExp q) g ≠ ∞ ∧
      ∀ f : E → ℝ, Measurable f → lorentzNorm μ p q f ≠ ∞ → T f = ∫ x, g x * f x ∂μ := by
  obtain ⟨g,hg,hg',he⟩ := rep_ind hp hq hK hsyn hT
  refine ⟨g,hg,hg',agree (zero_lt_one.trans hp) (zero_lt_one.trans hq) hT
    (dual (conj hp) (conj hq) hg hg').1 ?_⟩
  intro s hs hf
  rw [he _ hs hf,ind_int hs]

lemma reverse (hp : 1 < p) (hq : 1 < q) {K : ℝ} (hK : 0 < K) (hsyn : Syn p q K)
    {g : E → ℝ} (hg : Measurable g) (hg' : lorentzNorm μ (conjExp p) (conjExp q) g ≠ ∞) :
    ((conjExp p / conjExp q) ^ (1 / conjExp q) * 2 * (2 * K))⁻¹ *
       (lorentzNorm μ (conjExp p) (conjExp q) g).toReal ≤
         dualNorm μ p q (fun f => ∫ x, g x * f x ∂μ) := by
  have hp' := zero_lt_one.trans (cj hp)
  have hq' := zero_lt_one.trans (cj hq)
  have hT := (dual (conj hp) (conj hq) hg hg').1
  have ht := fun t ht => dist_fin hp' hq' hg' (t := t) ht
  have ha := make_atoms (zero_lt_one.trans hp) (zero_lt_one.trans hq) hT hg (by
    intro t ht' s hs hsub
    exact ⟨int_ind (conj hp) (conj hq) hg hg' hs
      (ne_top_of_le_ne_top (ht t ht') (measure_mono hsub)), ind_int hs _⟩)
  have hd := dual_pos (zero_lt_one.trans hp) (zero_lt_one.trans hq) hT
  have H := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (lower (conj hp) (conj hq) hK hsyn hT ht ha)
  rw [inv_mul_le_iff₀ (by positivity),mul_assoc _ (2 * K)]
  exact H

end Lorentz

theorem OMA.solution : type_of% @OMA.S_mo_326081.main := by
  intro p q hp hq E m μ
  have hp0 := zero_lt_one.trans hp
  have hq0 := zero_lt_one.trans hq
  have hp' := zero_lt_one.trans (Lorentz.cj hp)
  have hq' := zero_lt_one.trans (Lorentz.cj hq)
  obtain ⟨K,hK,hS⟩ := Lorentz.synth hp0 hq
  have hsyn : Lorentz.Syn p q K := hS
  let c := ((conjExp p / conjExp q) ^ (1 / conjExp q) * 2 * (2 * K))⁻¹
  let C := Lorentz.upper p q (conjExp p) (conjExp q)
  refine ⟨c,max c C,by unfold c; positivity,le_max_left _ _,?_,?_⟩
  · intro g hg hg'
    obtain ⟨hf,hu⟩ := Lorentz.dual (Lorentz.conj hp) (Lorentz.conj hq) hg hg'
    exact ⟨hf,Lorentz.reverse hp hq hK hsyn hg hg',hu.trans
      (mul_le_mul_of_nonneg_right (le_max_right c C) ENNReal.toReal_nonneg)⟩
  · intro T hT
    obtain ⟨g,hg,hg',hr⟩ := Lorentz.rep hp hq hK hsyn hT
    refine ⟨g,hg,hg',hr,?_⟩
    intro g' hm hn he
    apply Lorentz.unique hp hq hm hg hn hg'
    intro s hs hs'
    have hi := Lorentz.ind_fin hp0 hq0 hs'
    rw [← Lorentz.ind_int hs,← Lorentz.ind_int hs,
      ← he _ (Lorentz.ind_meas hs) hi,← hr _ (Lorentz.ind_meas hs) hi]

end
