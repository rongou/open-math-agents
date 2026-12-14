import OMAStatements.S_mo_443726
import Mathlib




open Filter Topology BoundedContinuousFunction

namespace OMA.Aux443726

universe u

abbrev BB : Type u := (ULift.{u} ℕ →ᵇ ℝ) × ℝ

def SS : Submodule ℝ BB.{u} where
  carrier := {p | Tendsto (fun n : ℕ => p.1 ⟨n⟩) atTop (𝓝 (p.2 / 2))}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, BoundedContinuousFunction.coe_add,
      Pi.add_apply] at *
    rw [add_div]; exact hp.add hq
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, BoundedContinuousFunction.coe_zero,
      Pi.zero_apply, zero_div]
    exact tendsto_const_nhds
  smul_mem' := by
    intro c p hp
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, BoundedContinuousFunction.coe_smul,
      smul_eq_mul] at *
    rw [mul_div_assoc]; exact hp.const_mul c

def XX : Type u := ↥SS.{u}

noncomputable instance instNACGXX : NormedAddCommGroup XX.{u} :=
  inferInstanceAs (NormedAddCommGroup ↥SS.{u})
def toS (p : XX.{u}) : ↥SS.{u} := p
def ofS (p : ↥SS.{u}) : XX.{u} := p

noncomputable instance instNSXX : NormedSpace ℝ XX.{u} :=
  inferInstanceAs (NormedSpace ℝ ↥SS.{u})

def co (p : XX.{u}) (n : ℕ) : ℝ := (toS p).1.1 ⟨n⟩
def sc (p : XX.{u}) : ℝ := (toS p).1.2

def tend (p : XX.{u}) : Tendsto (co p) atTop (𝓝 (sc p / 2)) := (toS p).2

def abs_co_le (p : XX.{u}) (n : ℕ) : |co p n| ≤ ‖p‖ := by
  have h1 : ‖(toS p).1.1 ⟨n⟩‖ ≤ ‖(toS p).1.1‖ := norm_coe_le_norm _ _
  have h2 : ‖(toS p).1.1‖ ≤ ‖(toS p).1‖ := norm_fst_le _
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (h2.trans (le_of_eq rfl))

def abs_sc_le (p : XX.{u}) : |sc p| ≤ ‖p‖ := by
  have h2 : ‖(toS p).1.2‖ ≤ ‖(toS p).1‖ := norm_snd_le _
  rw [Real.norm_eq_abs] at h2
  exact h2.trans (le_of_eq rfl)

def norm_le_of (p : XX.{u}) (C : ℝ) (hC : 0 ≤ C) (h1 : ∀ n, |co p n| ≤ C) (h2 : |sc p| ≤ C) :
    ‖p‖ ≤ C := by
  show ‖(toS p).1‖ ≤ C
  rw [Prod.norm_def]
  refine max_le ?_ (by rw [Real.norm_eq_abs]; exact h2)
  refine (BoundedContinuousFunction.norm_le hC).2 fun x => ?_
  rw [Real.norm_eq_abs]; exact h1 x.down

def ext_co (p q : XX.{u}) (h1 : ∀ n, co p n = co q n) (h2 : sc p = sc q) : p = q := by
  show toS p = toS q
  apply Subtype.ext
  apply Prod.ext _ h2
  ext x
  exact h1 x.down

def mk (w : ℕ → ℝ) (s C : ℝ) (hb : ∀ n, |w n| ≤ C) (ht : Tendsto w atTop (𝓝 (s / 2))) : XX.{u} :=
  ofS ⟨(ofNormedAddCommGroupDiscrete (fun k : ULift.{u} ℕ => w k.down) C
      (fun k => by rw [Real.norm_eq_abs]; exact hb k.down), s), ht⟩

def co_mk (w : ℕ → ℝ) (s C : ℝ) (hb : ∀ n, |w n| ≤ C) (ht : Tendsto w atTop (𝓝 (s / 2))) (n : ℕ) :
    co (mk.{u} w s C hb ht) n = w n := rfl
def sc_mk (w : ℕ → ℝ) (s C : ℝ) (hb : ∀ n, |w n| ≤ C) (ht : Tendsto w atTop (𝓝 (s / 2))) :
    sc (mk.{u} w s C hb ht) = s := rfl

def co_add (p q : XX.{u}) (n : ℕ) : co (p + q) n = co p n + co q n := rfl
def co_smul (c : ℝ) (p : XX.{u}) (n : ℕ) : co (c • p) n = c * co p n := rfl
def sc_add (p q : XX.{u}) : sc (p + q) = sc p + sc q := rfl
def sc_smul (c : ℝ) (p : XX.{u}) : sc (c • p) = c * sc p := rfl
def co_sub (p q : XX.{u}) (n : ℕ) : co (p - q) n = co p n - co q n := rfl
def sc_sub (p q : XX.{u}) : sc (p - q) = sc p - sc q := rfl

def isClosed_SS : IsClosed (SS.{u} : Set BB.{u}) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  show Tendsto (fun n : ℕ => p.1 ⟨n⟩) atTop (𝓝 (p.2 / 2))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1 hp (ε / 3) (by positivity)
  have hq' : Tendsto (fun n : ℕ => q.1 ⟨n⟩) atTop (𝓝 (q.2 / 2)) := hq
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hq' (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hd1 : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h1 : |p.1 ⟨n⟩ - q.1 ⟨n⟩| ≤ dist p q := by
    rw [← Real.dist_eq]; exact (dist_coe_le_dist _).trans hd1
  have h2 : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq]; exact hd2
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  have := abs_sub_le (p.1 ⟨n⟩) (q.1 ⟨n⟩) (p.2 / 2)
  have := abs_sub_le (q.1 ⟨n⟩) (q.2 / 2) (p.2 / 2)
  have h4 : |q.2 / 2 - p.2 / 2| = |p.2 - q.2| / 2 := by
    rw [← sub_div, abs_div, abs_sub_comm]; norm_num
  linarith

instance instCompleteXX : CompleteSpace XX.{u} :=
  show CompleteSpace ↥(SS.{u} : Set BB.{u}) from @IsClosed.completeSpace_coe _ _ _ _ isClosed_SS


noncomputable def coL (n : ℕ) : StrongDual ℝ XX.{u} :=
  LinearMap.mkContinuous
    { toFun := fun p => co p n, map_add' := fun p q => rfl, map_smul' := fun c p => rfl } 1
    (fun p => by
      show ‖co p n‖ ≤ 1 * ‖p‖
      rw [Real.norm_eq_abs, one_mul]; exact abs_co_le p n)

def coL_apply (n : ℕ) (p : XX.{u}) : coL n p = co p n := rfl

def norm_coL_le (n : ℕ) : ‖coL.{u} n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

noncomputable def E (i : ℕ) : XX.{u} :=
  mk (fun n => if n = i then 1 else 0) 0 1
    (fun n => by split_ifs <;> norm_num)
    (by
      rw [zero_div]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with n hn
      rw [if_neg (by omega)])

def co_E (i n : ℕ) : co (E.{u} i) n = if n = i then 1 else 0 := rfl
def sc_E (i : ℕ) : sc (E.{u} i) = 0 := rfl

noncomputable def U : XX.{u} :=
  mk (fun _ => 1 / 2) 1 1 (fun n => by norm_num) tendsto_const_nhds

def co_U (n : ℕ) : co U.{u} n = 1 / 2 := rfl
def sc_U : sc U.{u} = 1 := rfl

def norm_U_le : ‖U.{u}‖ ≤ 1 :=
  norm_le_of _ 1 zero_le_one (fun n => by rw [co_U]; norm_num) (by rw [sc_U]; norm_num)

noncomputable def scL : StrongDual ℝ XX.{u} :=
  LinearMap.mkContinuous
    { toFun := fun p => sc p, map_add' := fun p q => rfl, map_smul' := fun c p => rfl } 1
    (fun p => by
      show ‖sc p‖ ≤ 1 * ‖p‖
      rw [Real.norm_eq_abs, one_mul]; exact abs_sc_le p)

def co_sum (s : Finset ℕ) (f : ℕ → XX.{u}) (n : ℕ) :
    co (∑ i ∈ s, f i) n = ∑ i ∈ s, co (f i) n := by
  rw [← coL_apply, map_sum]; rfl

def sc_sum (s : Finset ℕ) (f : ℕ → XX.{u}) :
    sc (∑ i ∈ s, f i) = ∑ i ∈ s, sc (f i) := by
  show scL (∑ i ∈ s, f i) = _
  rw [map_sum]; rfl

def sum_abs_le (φ : StrongDual ℝ XX.{u}) (N : ℕ) :
    ∑ i ∈ Finset.range N, |φ (E i)| ≤ ‖φ‖ := by
  set y : XX.{u} := mk (fun n => if n < N then ((SignType.sign (φ (E n)) : ℝ)) else 0) 0 1
    (fun n => by
      split_ifs
      · rcases lt_trichotomy (φ (E n)) 0 with h | h | h <;> simp [h]
      · simp)
    (by
      rw [zero_div]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [if_neg (by omega)]) with hy
  have hyeq : y = ∑ i ∈ Finset.range N, ((SignType.sign (φ (E i)) : ℝ)) • E i := by
    apply ext_co
    · intro n
      rw [co_sum, hy, co_mk]
      simp only [co_smul, co_E, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    · rw [sc_sum, hy, sc_mk]
      simp [sc_smul, sc_E]
  have hval : φ y = ∑ i ∈ Finset.range N, |φ (E i)| := by
    rw [hyeq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, sign_mul_self]
  have hny : ‖y‖ ≤ 1 := by
    refine norm_le_of _ 1 zero_le_one (fun n => ?_) (by rw [hy, sc_mk]; simp)
    rw [hy, co_mk]
    split_ifs
    · rcases lt_trichotomy (φ (E n)) 0 with h | h | h <;> simp [h]
    · simp
  rw [← hval]
  calc φ y ≤ |φ y| := le_abs_self _
    _ = ‖φ y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖y‖ := φ.le_opNorm y
    _ ≤ ‖φ‖ * 1 := by gcongr
    _ = ‖φ‖ := mul_one _

def summable_abs (φ : StrongDual ℝ XX.{u}) : Summable (fun i => |φ (E i)|) :=
  summable_of_sum_range_le (fun _ => abs_nonneg _) (sum_abs_le φ)

def repr (φ : StrongDual ℝ XX.{u}) (p : XX.{u}) :
    Summable (fun i => φ (E i) * (co p i - sc p / 2)) ∧
    φ p = ∑' i, φ (E i) * (co p i - sc p / 2) + sc p * φ U := by
  have hb : ∀ i, |co p i - sc p / 2| ≤ 2 * ‖p‖ := by
    intro i
    have h1 := abs_co_le p i
    have h2 := abs_sc_le p
    have h3 := abs_sub (co p i) (sc p / 2)
    have h4 : |sc p / 2| = |sc p| / 2 := by rw [abs_div]; norm_num
    have h5 := norm_nonneg p
    linarith
  have hsum : Summable (fun i => φ (E i) * (co p i - sc p / 2)) := by
    refine Summable.of_norm_bounded ((summable_abs φ).mul_right (2 * ‖p‖)) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  refine ⟨hsum, ?_⟩
  set v : XX.{u} := p - sc p • U with hv
  have hcov : ∀ i, co v i = co p i - sc p / 2 := by
    intro i; rw [hv, co_sub, co_smul, co_U]; ring
  have hscv : sc v = 0 := by rw [hv, sc_sub, sc_smul, sc_U]; ring
  have hpv : p = v + sc p • U := by rw [hv]; abel
  have htend : Tendsto (fun N => ∑ i ∈ Finset.range N, co v i • E i) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hv0 : Tendsto (co v) atTop (𝓝 0) := by
      have := tend v; rwa [hscv, zero_div] at this
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hv0 (ε / 2) (by positivity)
    refine ⟨N0, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_norm]
    refine lt_of_le_of_lt (norm_le_of _ (ε / 2) (by positivity) (fun n => ?_) ?_) (by linarith)
    · rw [co_sub, co_sum]
      simp only [co_smul, co_E, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases hn : n < N
      · rw [if_pos (Finset.mem_range.2 hn)]; simp; linarith
      · rw [if_neg (by simpa using hn)]
        have := hN0 n (by omega)
        rw [Real.dist_eq, sub_zero] at this
        rw [zero_sub, abs_neg]; exact this.le
    · rw [sc_sub, sc_sum]
      simp [sc_smul, sc_E, hscv]; linarith
  have hφ : Tendsto (fun N => ∑ i ∈ Finset.range N, φ (E i) * (co p i - sc p / 2)) atTop
      (𝓝 (φ v)) := by
    have := (φ.continuous.tendsto v).comp htend
    refine this.congr fun N => ?_
    simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul, hcov]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hhs : HasSum (fun i => φ (E i) * (co p i - sc p / 2)) (φ v) :=
    (hsum.hasSum_iff_tendsto_nat).2 hφ
  rw [hhs.tsum_eq]
  conv_lhs => rw [hpv]
  rw [map_add, map_smul, smul_eq_mul]

def geo_sum : ∑' i : ℕ, ((1 : ℝ) / 2) ^ (i + 1) = 1 := by
  have : (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + 1)) = fun i => ((1 : ℝ) / 2) ^ i * (1 / 2) := by
    funext i; rw [pow_succ]
  rw [this, tsum_mul_right, tsum_geometric_two]; norm_num

def geo_summable : Summable (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + 1)) := by
  have : (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + 1)) = fun i => ((1 : ℝ) / 2) ^ i * (1 / 2) := by
    funext i; rw [pow_succ]
  rw [this]; exact (summable_geometric_two).mul_right _

def phi0_summable (p : XX.{u}) : Summable (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + 1) * co p i) := by
  refine Summable.of_norm_bounded (geo_summable.mul_right ‖p‖) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_co_le p i) (by positivity)

noncomputable def phi0 : StrongDual ℝ XX.{u} :=
  LinearMap.mkContinuous
    { toFun := fun p => ∑' i : ℕ, ((1 : ℝ) / 2) ^ (i + 1) * co p i
      map_add' := fun p q => by
        simp only [co_add, mul_add]
        exact (phi0_summable p).tsum_add (phi0_summable q)
      map_smul' := fun c p => by
        simp only [co_smul, RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]; congr 1; funext i; ring } 1
    (fun p => by
      show ‖∑' i : ℕ, ((1 : ℝ) / 2) ^ (i + 1) * co p i‖ ≤ 1 * ‖p‖
      rw [one_mul]
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact (phi0_summable p).norm
      · calc ∑' i : ℕ, ‖((1 : ℝ) / 2) ^ (i + 1) * co p i‖
            ≤ ∑' i : ℕ, ((1 : ℝ) / 2) ^ (i + 1) * ‖p‖ := by
              refine Summable.tsum_le_tsum (fun i => ?_) (phi0_summable p).norm
                (geo_summable.mul_right _)
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
              exact mul_le_mul_of_nonneg_left (abs_co_le p i) (by positivity)
          _ = ‖p‖ := by rw [tsum_mul_right, geo_sum, one_mul])

def phi0_apply (p : XX.{u}) : phi0 p = ∑' i : ℕ, ((1 : ℝ) / 2) ^ (i + 1) * co p i := rfl

def phi0_lt (p : XX.{u}) (hp : ‖p‖ ≤ 1) : phi0 p < 1 := by
  have hlim := tend p
  have hs : sc p / 2 < 3 / 4 := by
    have := abs_sc_le p
    have := le_abs_self (sc p)
    linarith
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hs)).exists
  rw [phi0_apply]
  refine lt_of_lt_of_eq ?_ geo_sum
  refine Summable.tsum_lt_tsum (i := K) (f := fun i : ℕ => ((1 : ℝ) / 2) ^ (i + 1) * co p i)
    (g := fun i : ℕ => ((1 : ℝ) / 2) ^ (i + 1)) (fun i => ?_) ?_ (phi0_summable p) geo_summable
  · have h1 := (le_abs_self (co p i)).trans ((abs_co_le p i).trans hp)
    calc ((1 : ℝ) / 2) ^ (i + 1) * co p i ≤ ((1 : ℝ) / 2) ^ (i + 1) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  · calc ((1 : ℝ) / 2) ^ (K + 1) * co p K < ((1 : ℝ) / 2) ^ (K + 1) * 1 :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = _ := mul_one _

def geo_partial (N : ℕ) : ∑ i ∈ Finset.range N, ((1 : ℝ) / 2) ^ (i + 1) = 1 - (1 / 2) ^ N := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

def phi0_norm_ge : 1 ≤ ‖phi0.{u}‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
  set y : XX.{u} := mk (fun n => if n < N then 1 else 1 / 2) 1 1
    (fun n => by split_ifs <;> norm_num)
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [if_neg (by omega)]) with hy
  have hny : ‖y‖ ≤ 1 := by
    refine norm_le_of _ 1 zero_le_one (fun n => ?_) (by rw [hy, sc_mk]; simp)
    rw [hy, co_mk]; split_ifs <;> norm_num
  have h1 : ∑ i ∈ Finset.range N, ((1 : ℝ) / 2) ^ (i + 1) ≤ phi0 y := by
    rw [phi0_apply]
    refine le_trans ?_ ((phi0_summable y).sum_le_tsum (Finset.range N) (fun i _ => ?_))
    · refine Finset.sum_le_sum fun i hi => ?_
      rw [hy, co_mk, if_pos (Finset.mem_range.1 hi), mul_one]
    · rw [hy, co_mk]; split_ifs <;> positivity
  have h2 := geo_partial N
  have h3 : phi0 y ≤ ‖phi0.{u}‖ := by
    calc phi0 y ≤ |phi0 y| := le_abs_self _
      _ = ‖phi0 y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖phi0.{u}‖ * ‖y‖ := phi0.le_opNorm y
      _ ≤ ‖phi0.{u}‖ * 1 := by gcongr
      _ = _ := mul_one _
  linarith

def not_refl : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ XX.{u}) := by
  intro hs
  obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' ℝ (phi0.{u})
  obtain ⟨x, hx⟩ := hs g
  have hnx : ‖x‖ ≤ 1 := by
    rw [← (NormedSpace.inclusionInDoubleDualLi (E := XX.{u}) ℝ).norm_map x]
    exact le_of_eq_of_le (congrArg norm hx) hg1
  have h1 : phi0 x = ‖phi0.{u}‖ := by
    have h := hg2
    rw [← hx] at h
    simpa using h
  have := phi0_lt x hnx
  have := phi0_norm_ge.{u}
  linarith
def summ_of_abs (f : ℕ → ℝ) (B : ℝ) (h : ∀ N, ∑ i ∈ Finset.range N, |f i| ≤ B) :
    Summable f := by
  have : Summable (fun i => |f i|) :=
    summable_of_sum_range_le (fun i => abs_nonneg _) h
  exact Summable.of_abs this

def abs_tsum_le (f : ℕ → ℝ) (B : ℝ) (h : ∀ N, ∑ i ∈ Finset.range N, |f i| ≤ B) :
    |∑' i, f i| ≤ B := by
  have hs : Summable (fun i => |f i|) :=
    summable_of_sum_range_le (fun i => abs_nonneg _) h
  calc |∑' i, f i| = ‖∑' i, f i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖f i‖ := norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hs)
    _ = ∑' i, |f i| := by simp [Real.norm_eq_abs]
    _ ≤ B := Real.tsum_le_of_sum_range_le (fun i => abs_nonneg _) h

def HT (μ : ℕ → ℕ → ℝ) (μi z : ℕ → ℝ) (C δ τ ε : ℝ) (K : ℕ)
    (hμ : ∀ m N, ∑ i ∈ Finset.range N, |μ m i| ≤ 1)
    (hconv : ∀ i, Tendsto (fun m => μ m i) atTop (𝓝 (μi i)))
    (hz : ∀ i, |z i| ≤ C) (hδ : 0 ≤ δ) (hzK : ∀ i, K ≤ i → |z i| ≤ δ)
    (hτ : ∀ N, ∑ i ∈ Finset.range N, |μi (i + K) * z (i + K)| ≤ τ)
    (hμi : ∀ N, ∑ i ∈ Finset.range N, |μi i| ≤ 1) (hε : 0 < ε) :
    ∀ᶠ m in atTop, |∑' i, μ m i * z i - ∑' i, μi i * z i| ≤ δ + τ + ε := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hz 0)
  have sm : ∀ m, Summable (fun i => μ m i * z i) := fun m =>
    summ_of_abs _ C (fun N => by
      calc ∑ i ∈ Finset.range N, |μ m i * z i|
          ≤ ∑ i ∈ Finset.range N, |μ m i| * C := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range N, |μ m i|) * C := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hμ m N) hC
        _ = C := one_mul C)
  have si : Summable (fun i => μi i * z i) :=
    summ_of_abs _ C (fun N => by
      calc ∑ i ∈ Finset.range N, |μi i * z i|
          ≤ ∑ i ∈ Finset.range N, |μi i| * C := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range N, |μi i|) * C := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hμi N) hC
        _ = C := one_mul C)
  -- head converges
  have hhead : Tendsto (fun m => ∑ i ∈ Finset.range K, μ m i * z i) atTop
      (𝓝 (∑ i ∈ Finset.range K, μi i * z i)) :=
    tendsto_finsetSum _ fun i _ => (hconv i).mul_const _
  have hev := (Metric.tendsto_nhds.1 hhead) ε hε
  filter_upwards [hev] with m hm
  rw [Real.dist_eq] at hm
  rw [← Summable.sum_add_tsum_nat_add K (sm m), ← Summable.sum_add_tsum_nat_add K si]
  have t1 : |∑' i, μ m (i + K) * z (i + K)| ≤ δ := by
    apply abs_tsum_le
    intro N
    calc ∑ i ∈ Finset.range N, |μ m (i + K) * z (i + K)|
        ≤ ∑ i ∈ Finset.range N, |μ m (i + K)| * δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hzK _ (by omega)) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range N, |μ m (i + K)|) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ
          have h1 := hμ m (K + N)
          rw [Finset.sum_range_add] at h1
          have h3 : 0 ≤ ∑ i ∈ Finset.range K, |μ m i| := Finset.sum_nonneg fun i _ => abs_nonneg _
          have h2 : ∑ i ∈ Finset.range N, |μ m (i + K)| = ∑ x ∈ Finset.range N, |μ m (K + x)| := by
            refine Finset.sum_congr rfl fun i _ => by rw [add_comm]
          linarith
      _ = δ := one_mul δ
  have t2 : |∑' i, μi (i + K) * z (i + K)| ≤ τ := abs_tsum_le _ τ hτ
  have := abs_sub_le (∑ i ∈ Finset.range K, μ m i * z i + ∑' i, μ m (i + K) * z (i + K))
    (∑ i ∈ Finset.range K, μi i * z i + ∑' i, μi (i + K) * z (i + K))
    (∑ i ∈ Finset.range K, μi i * z i)
  have e1 : (∑ i ∈ Finset.range K, μ m i * z i + ∑' i, μ m (i + K) * z (i + K)) -
      (∑ i ∈ Finset.range K, μi i * z i + ∑' i, μi (i + K) * z (i + K)) =
      (∑ i ∈ Finset.range K, μ m i * z i - ∑ i ∈ Finset.range K, μi i * z i) +
      ∑' i, μ m (i + K) * z (i + K) - ∑' i, μi (i + K) * z (i + K) := by ring
  rw [e1]
  have := abs_add_le ((∑ i ∈ Finset.range K, μ m i * z i - ∑ i ∈ Finset.range K, μi i * z i) +
      ∑' i, μ m (i + K) * z (i + K)) (-∑' i, μi (i + K) * z (i + K))
  have := abs_add_le (∑ i ∈ Finset.range K, μ m i * z i - ∑ i ∈ Finset.range K, μi i * z i)
      (∑' i, μ m (i + K) * z (i + K))
  rw [abs_neg] at *
  rw [sub_eq_add_neg _ (∑' i, μi (i + K) * z (i + K))]
  linarith


def shift_le (f : ℕ → ℝ) (B : ℝ) (K : ℕ) (hf : ∀ N, ∑ i ∈ Finset.range N, |f i| ≤ B) (N : ℕ) :
    ∑ i ∈ Finset.range N, |f (i + K)| ≤ B := by
  have h1 := hf (K + N)
  rw [Finset.sum_range_add] at h1
  have h3 : 0 ≤ ∑ i ∈ Finset.range K, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2 : ∑ i ∈ Finset.range N, |f (i + K)| = ∑ x ∈ Finset.range N, |f (K + x)| := by
    refine Finset.sum_congr rfl fun i _ => by rw [add_comm]
  linarith

def T1 (μ : ℕ → ℕ → ℝ) (μi : ℕ → ℝ)
    (hμ : ∀ m N, ∑ i ∈ Finset.range N, |μ m i| ≤ 1)
    (hconv : ∀ i, Tendsto (fun m => μ m i) atTop (𝓝 (μi i)))
    (hμi : ∀ N, ∑ i ∈ Finset.range N, |μi i| ≤ 1)
    (v : ℕ → ℝ) (C : ℝ) (hv : ∀ i, |v i| ≤ C) (hv0 : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun m => ∑' i, μ m i * v i) atTop (𝓝 (∑' i, μi i * v i)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hv0 (ε / 4) (by positivity)
  have hzK : ∀ i, K ≤ i → |v i| ≤ ε / 4 := fun i hi => by
    have := hK i hi; rw [Real.dist_eq, sub_zero] at this; exact this.le
  have hτ : ∀ N, ∑ i ∈ Finset.range N, |μi (i + K) * v (i + K)| ≤ ε / 4 := fun N => by
    calc ∑ i ∈ Finset.range N, |μi (i + K) * v (i + K)|
        ≤ ∑ i ∈ Finset.range N, |μi (i + K)| * (ε / 4) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hzK _ (by omega)) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range N, |μi (i + K)|) * (ε / 4) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right (shift_le μi 1 K hμi N) (by positivity)
      _ = ε / 4 := one_mul _
  filter_upwards [HT μ μi v C (ε / 4) (ε / 4) (ε / 4) K hμ hconv hv (by positivity) hzK hτ hμi
    (by positivity)] with m hm
  rw [Real.dist_eq]; linarith

def T2 (μ : ℕ → ℕ → ℝ) (μi : ℕ → ℝ)
    (hμ : ∀ m N, ∑ i ∈ Finset.range N, |μ m i| ≤ 1)
    (hconv : ∀ i, Tendsto (fun m => μ m i) atTop (𝓝 (μi i)))
    (hμi : ∀ N, ∑ i ∈ Finset.range N, |μi i| ≤ 1)
    (z : ℕ → ℝ) (C : ℝ) (hz : ∀ i, |z i| ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, |∑' i, μ m i * z i - ∑' i, μi i * z i| ≤ C + ε := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hz 0)
  have hs : Summable (fun i => |μi i|) := summable_of_sum_range_le (fun i => abs_nonneg _) hμi
  have ht := _root_.tendsto_sum_nat_add (fun i => |μi i|)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 ht (ε / (2 * (C + 1))) (by positivity)
  have hK' : ∑' k, |μi (k + K)| ≤ ε / (2 * (C + 1)) := by
    have := hK K le_rfl; rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans this.le
  have hsK : Summable (fun k => |μi (k + K)|) := (summable_nat_add_iff K).2 hs
  have hτ : ∀ N, ∑ i ∈ Finset.range N, |μi (i + K) * z (i + K)| ≤ ε / 2 := fun N => by
    calc ∑ i ∈ Finset.range N, |μi (i + K) * z (i + K)|
        ≤ ∑ i ∈ Finset.range N, |μi (i + K)| * C := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range N, |μi (i + K)|) * C := (Finset.sum_mul _ _ _).symm
      _ ≤ (ε / (2 * (C + 1))) * C := by
          refine mul_le_mul_of_nonneg_right ?_ hC
          exact (hsK.sum_le_tsum _ (fun i _ => abs_nonneg _)).trans hK'
      _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  filter_upwards [HT μ μi z C C (ε / 2) (ε / 2) K hμ hconv hz hC (fun i _ => hz i) hτ hμi
    (by positivity)] with m hm
  linarith

noncomputable def xL (n : ℕ) : XX.{u} :=
  mk (fun i => if i < n then 1 else -1 / 2) (-1) 1
    (fun i => by split_ifs <;> norm_num)
    (by
      have : (-1 : ℝ) / 2 = -1 / 2 := rfl
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with i hi
      rw [if_neg (by omega)])

def co_xL (n i : ℕ) : co (xL.{u} n) i = if i < n then 1 else -1 / 2 := rfl

def lower : (3 / 2 : ℝ) ∈ OMA.S_mo_443726.gammaSet XX.{u} := by
  refine ⟨xL, coL, fun _ => -1 / 2, fun _ => 1, -1 / 2, 1, ?_, ?_, ?_, tendsto_const_nhds, ?_,
    tendsto_const_nhds, by norm_num⟩
  · intro n
    refine norm_le_of _ 1 zero_le_one (fun i => ?_) (by show |(-1 : ℝ)| ≤ 1; norm_num)
    rw [co_xL]; split_ifs <;> norm_num
  · intro m; exact norm_coL_le m
  · intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [coL_apply, co_xL, if_neg (by omega)]
  · intro m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    rw [coL_apply, co_xL, if_pos hn]

def abs_mu_le (φ : StrongDual ℝ XX.{u}) (hφ : ‖φ‖ ≤ 1) (i : ℕ) : |φ (E i)| ≤ 1 := by
  have h := (sum_abs_le φ (i + 1)).trans hφ
  have : |φ (E i)| ≤ ∑ j ∈ Finset.range (i + 1), |φ (E j)| :=
    Finset.single_le_sum (f := fun j => |φ (E j)|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_self i))
  linarith

def abs_rho_le (φ : StrongDual ℝ XX.{u}) (hφ : ‖φ‖ ≤ 1) : |φ U| ≤ 1 := by
  have h := φ.le_opNorm U
  rw [Real.norm_eq_abs] at h
  have h2 := norm_U_le.{u}
  have h3 := norm_nonneg φ
  have h4 := norm_nonneg (U.{u})
  nlinarith

def abs_v_le (p : XX.{u}) (hp : ‖p‖ ≤ 1) (i : ℕ) : |co p i - sc p / 2| ≤ 3 / 2 := by
  have h1 := (abs_co_le p i).trans hp
  have h2 := (abs_sc_le p).trans hp
  rw [abs_le] at *
  constructor <;> linarith

def v_tend (p : XX.{u}) : Tendsto (fun i => co p i - sc p / 2) atTop (𝓝 0) := by
  have := (tend p).sub_const (sc p / 2)
  rwa [sub_self] at this

def upper : ∀ t ∈ OMA.S_mo_443726.gammaSet XX.{u}, t ≤ 3 / 2 := by
  rintro t ⟨x, φ, f, g, a, b, hx, hφ, hf, ha, hg, hb, rfl⟩
  have hK1 : IsCompact ((Set.univ.pi fun _ : ℕ => Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hM : ∀ m, ((fun i => φ m (E i)), φ m U) ∈
      ((Set.univ.pi fun _ : ℕ => Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (-1 : ℝ) 1) := fun m =>
    ⟨fun i _ => abs_le.1 (abs_mu_le _ (hφ m) i), abs_le.1 (abs_rho_le _ (hφ m))⟩
  obtain ⟨⟨μi, ρi⟩, -, ψ, hψ, hψt⟩ := hK1.tendsto_subseq hM
  have hμc : ∀ i, Tendsto (fun k => φ (ψ k) (E i)) atTop (𝓝 (μi i)) := fun i =>
    (((continuous_apply i).comp continuous_fst).tendsto _).comp hψt
  have hρc : Tendsto (fun k => φ (ψ k) U) atTop (𝓝 ρi) := (continuous_snd.tendsto _).comp hψt
  have hK2 : IsCompact ((Set.univ.pi fun _ : ℕ => Set.Icc (-3 / 2 : ℝ) (3 / 2)) ×ˢ
      Set.Icc (-1 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hV : ∀ n, ((fun i => co (x n) i - sc (x n) / 2), sc (x n)) ∈
      ((Set.univ.pi fun _ : ℕ => Set.Icc (-3 / 2 : ℝ) (3 / 2)) ×ˢ Set.Icc (-1 : ℝ) 1) := fun n =>
    ⟨fun i _ => by
      have h := abs_le.1 (abs_v_le _ (hx n) i)
      exact ⟨by linarith [h.1], h.2⟩, abs_le.1 ((abs_sc_le _).trans (hx n))⟩
  obtain ⟨⟨z, σ⟩, hzm, χ, hχ, hχt⟩ := hK2.tendsto_subseq hV
  have hzc : ∀ i, Tendsto (fun l => co (x (χ l)) i - sc (x (χ l)) / 2) atTop (𝓝 (z i)) :=
    fun i => (((continuous_apply i).comp continuous_fst).tendsto _).comp hχt
  have hσc : Tendsto (fun l => sc (x (χ l))) atTop (𝓝 σ) := (continuous_snd.tendsto _).comp hχt
  have hz : ∀ i, |z i| ≤ 3 / 2 := fun i => by
    have h := hzm.1 i (Set.mem_univ _)
    simp only [Set.mem_Icc] at h
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  have hμ : ∀ k N, ∑ i ∈ Finset.range N, |φ (ψ k) (E i)| ≤ 1 := fun k N =>
    (sum_abs_le _ N).trans (hφ _)
  have hμi : ∀ N, ∑ i ∈ Finset.range N, |μi i| ≤ 1 := fun N =>
    le_of_tendsto (tendsto_finsetSum _ fun i _ => (hμc i).abs) (Eventually.of_forall fun k => hμ k N)
  have hrep : ∀ k l, φ (ψ k) (x (χ l)) = ∑' i, φ (ψ k) (E i) * (co (x (χ l)) i - sc (x (χ l)) / 2)
      + sc (x (χ l)) * φ (ψ k) U := fun k l => (repr _ _).2
  have hfl : ∀ l, f (χ l) = ∑' i, μi i * (co (x (χ l)) i - sc (x (χ l)) / 2) + sc (x (χ l)) * ρi := by
    intro l
    have h1 : Tendsto (fun k => φ (ψ k) (x (χ l))) atTop (𝓝 (f (χ l))) :=
      (hf (χ l)).comp hψ.tendsto_atTop
    have h2 : Tendsto (fun k => φ (ψ k) (x (χ l))) atTop
        (𝓝 (∑' i, μi i * (co (x (χ l)) i - sc (x (χ l)) / 2) + sc (x (χ l)) * ρi)) := by
      refine Tendsto.congr (fun k => (hrep k l).symm) ?_
      exact (T1 (fun k i => φ (ψ k) (E i)) μi hμ hμc hμi _ (3 / 2) (abs_v_le _ (hx _))
        (v_tend _)).add (hρc.const_mul _)
    exact tendsto_nhds_unique h1 h2
  have hsμi : Summable (fun i => |μi i| * (3 / 2)) :=
    (summable_of_sum_range_le (fun i => abs_nonneg _) hμi).mul_right _
  have ha' : a = ∑' i, μi i * z i + σ * ρi := by
    have h1 : Tendsto (fun l => f (χ l)) atTop (𝓝 a) := ha.comp hχ.tendsto_atTop
    have h2 : Tendsto (fun l => f (χ l)) atTop (𝓝 (∑' i, μi i * z i + σ * ρi)) := by
      refine Tendsto.congr (fun l => (hfl l).symm) ?_
      refine Tendsto.add ?_ (hσc.mul_const ρi)
      refine tendsto_tsum_of_dominated_convergence hsμi (fun i => (hzc i).const_mul (μi i)) ?_
      refine Eventually.of_forall fun l i => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_v_le _ (hx _) i) (abs_nonneg _)
    exact tendsto_nhds_unique h1 h2
  have hgk : ∀ k, g (ψ k) = ∑' i, φ (ψ k) (E i) * z i + σ * φ (ψ k) U := by
    intro k
    have h1 : Tendsto (fun l => φ (ψ k) (x (χ l))) atTop (𝓝 (g (ψ k))) :=
      (hg (ψ k)).comp hχ.tendsto_atTop
    have hs : Summable (fun i => |φ (ψ k) (E i)| * (3 / 2)) :=
      (summable_of_sum_range_le (fun i => abs_nonneg _) (hμ k)).mul_right _
    have h2 : Tendsto (fun l => φ (ψ k) (x (χ l))) atTop
        (𝓝 (∑' i, φ (ψ k) (E i) * z i + σ * φ (ψ k) U)) := by
      refine Tendsto.congr (fun l => (hrep k l).symm) ?_
      refine Tendsto.add ?_ (hσc.mul_const _)
      refine tendsto_tsum_of_dominated_convergence hs (fun i => (hzc i).const_mul _) ?_
      refine Eventually.of_forall fun l i => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_v_le _ (hx _) i) (abs_nonneg _)
    exact tendsto_nhds_unique h1 h2
  have hb' : Tendsto (fun k => ∑' i, φ (ψ k) (E i) * z i + σ * φ (ψ k) U) atTop (𝓝 b) :=
    (hb.comp hψ.tendsto_atTop).congr (fun k => hgk k)
  rw [ha']
  have hdiff : Tendsto (fun k => |(∑' i, μi i * z i + σ * ρi) -
      (∑' i, φ (ψ k) (E i) * z i + σ * φ (ψ k) U)|) atTop
      (𝓝 |(∑' i, μi i * z i + σ * ρi) - b|) := (tendsto_const_nhds.sub hb').abs
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hT2 := T2 (fun k i => φ (ψ k) (E i)) μi hμ hμc hμi z (3 / 2) hz (ε / 2) (by positivity)
  have hr : Tendsto (fun k => σ * (ρi - φ (ψ k) U)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := ρi)).sub hρc
    rw [sub_self] at this
    simpa using this.const_mul σ
  have hr2 := (Metric.tendsto_nhds.1 hr) (ε / 2) (by positivity)
  refine le_of_tendsto hdiff ?_
  filter_upwards [hT2, hr2] with k h1 h2
  rw [Real.dist_eq, sub_zero] at h2
  have e : (∑' i, μi i * z i + σ * ρi) - (∑' i, φ (ψ k) (E i) * z i + σ * φ (ψ k) U)
      = -(∑' i, φ (ψ k) (E i) * z i - ∑' i, μi i * z i) + σ * (ρi - φ (ψ k) U) := by ring
  rw [e]
  have := abs_add_le (-(∑' i, φ (ψ k) (E i) * z i - ∑' i, μi i * z i)) (σ * (ρi - φ (ψ k) U))
  rw [abs_neg] at this
  linarith

def gamma_eq : OMA.S_mo_443726.gamma XX.{u} = 3 / 2 := by
  have hbdd : BddAbove (OMA.S_mo_443726.gammaSet XX.{u}) := ⟨3 / 2, upper⟩
  exact le_antisymm (csSup_le ⟨_, lower⟩ upper) (le_csSup hbdd lower)

end OMA.Aux443726

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443726.main) := by
  intro h
  have h1 := h OMA.Aux443726.XX OMA.Aux443726.not_refl
  rw [OMA.Aux443726.gamma_eq] at h1
  rcases h1 with h1 | h1 <;> norm_num at h1

