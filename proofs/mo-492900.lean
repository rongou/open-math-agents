import OMAStatements.S_mo_492900
import Mathlib

/- For a half-normal input X we seek an antitone g for which g(X) and |X−g(X)| have
the same distribution. On equal-mass quantile grids, damped descending rearrangement
is a contraction. A compactness limit removes the damping, and the exact permutation
identity gives the moment bound needed to pass to a continuum limit. A missing range
interval would induce two signed gaps for x−g(x). The positive gap bounds its possible
location, while the negative gap yields another gap of the same length farther to the
right. Full support and atomlessness then give a continuous strictly decreasing bijection. -/

open Filter Set
namespace Astra492900
noncomputable section
abbrev V (n : ℕ) := Fin n → ℝ
def sorted {n} (f : V n) : V n := f ∘ Tuple.sort f
lemma sorted_mono {n} (f : V n) : Monotone (sorted f) := Tuple.monotone_sort f
lemma rank_perm {n} (σ : Equiv.Perm (Fin n)) (f : V n) (a : ℝ) :
    (Finset.univ.filter (fun i => f (σ i)≤a)).card=(Finset.univ.filter (fun i => f i≤a)).card := by
  classical
  simp only [Finset.card_filter]
  exact Equiv.sum_comp σ (fun i => if f i≤a then 1 else 0)
lemma sorted_rank {n} (f : V n) (a : ℝ) (i : Fin n) :
    i.val < (Finset.univ.filter (fun j => f j≤a)).card ↔ sorted f i≤a := by
  rw [←rank_perm (Tuple.sort f) f a]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (sorted_mono f)
lemma sorted_order {n} {f g : V n} (h : ∀i, f i≤g i) : ∀i,sorted f i ≤ sorted g i := by
  intro i
  apply (sorted_rank f _ i).mp
  have hh := (sorted_rank g (sorted g i) i).mpr le_rfl
  refine lt_of_lt_of_le hh (Finset.card_le_card ?_)
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h j).trans (Finset.mem_filter.mp hj).2⟩
lemma sorted_add {n} (f : V n) (c : ℝ) (i : Fin n) :
    sorted (fun j => f j+c) i=sorted f i+c := by
  let σ := Tuple.sort f
  have hm : Monotone ((fun j => f j+c) ∘ σ) := by
    intro a b hab
    exact add_le_add_left (sorted_mono f hab) _
  exact (congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr hm) i).symm
lemma sorted_lip {n} : LipschitzWith 1 (@sorted n) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  rw [Real.dist_eq,abs_le]
  have bound (x y : V n) (j : Fin n) : sorted x j ≤ sorted y j+dist x y := by
    rw [←sorted_add]
    apply sorted_order
    intro k
    have h := dist_le_pi_dist x y k
    rw [Real.dist_eq,abs_le] at h
    linarith
  have h1 := bound f g i
  have h2 := bound g f i
  rw [dist_comm g f] at h2
  constructor <;> linarith

def permDesc {n} (v : V n) : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort v)
def descend {n} (v : V n) : V n := v ∘ permDesc v
lemma descend_anti {n} (v : V n) : Antitone (descend v) := by
  intro i j hij
  exact sorted_mono v (Fin.rev_le_rev.mpr hij)
lemma descend_lip {n} : LipschitzWith 1 (@descend n) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact (dist_le_pi_dist (sorted f) (sorted g) i.rev).trans (by simpa using (sorted_lip (n:=n)).dist_le_mul f g)
def residual {n} (x y : V n) : V n := fun i => |x i-y i|
def update {n} (x y : V n) : V n := descend (residual x y)
lemma residual_lip {n} (x : V n) : LipschitzWith 1 (residual x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  calc
    _ ≤ dist (x i-f i) (x i-g i) := abs_abs_sub_abs_le_abs_sub _ _
    _ = dist (f i) (g i) := by rw [Real.dist_eq,Real.dist_eq,show x i - f i - (x i - g i) = -(f i - g i) by ring,abs_neg]
    _ ≤ _ := dist_le_pi_dist f g i
lemma update_lip {n} (x : V n) : LipschitzWith 1 (update x) := by
  change LipschitzWith 1 (descend ∘ residual x)
  simpa using (descend_lip.comp (residual_lip x))

end
end Astra492900

open Filter Set
open scoped NNReal
namespace Astra492900
noncomputable section

def beta (k : ℕ) : ℝ := 1-1/((k:ℝ)+1)
lemma beta_nn (k : ℕ) : 0≤beta k := by
  unfold beta; apply sub_nonneg.mpr; apply (div_le_iff₀ (by positivity)).mpr; simp
lemma beta_lt (k : ℕ) : beta k<1 := by dsimp [beta]; linarith [show (0:ℝ)<1/((k:ℝ)+1) by positivity]
lemma beta_limit : Tendsto beta atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x:= (1:ℝ)) (f := (atTop : Filter ℕ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  unfold beta
  simpa using h

lemma damped_exists {n} (x : V n) (k : ℕ) : ∃y : V n, y=(beta k) • update x y := by
  let q : ℝ≥0 := ⟨beta k,beta_nn k⟩
  let F := fun y => (beta k) • update x y
  have hc : @ContractingWith (V n) MetricSpace.toEMetricSpace q F := by
    refine ⟨beta_lt k,?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    calc
      dist (F a) (F b) = beta k * dist (update x a) (update x b) := by
        rw [show dist (F a) (F b) = _ from dist_smul₀ (beta k) (update x a) (update x b),
          Real.norm_eq_abs,abs_of_nonneg (beta_nn k)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using (update_lip x).dist_le_mul a b) (beta_nn k)
  exact ⟨hc.fixedPoint F,hc.fixedPoint_isFixedPt.eq.symm⟩

lemma damped_box {n} {x y : V n} {B : ℝ} (hx : ∀j,0≤x j ∧ x j≤B) {k : ℕ}
    (he : y=(beta k) • update x y) : y∈Icc (0 : V n) (fun _=>B) := by
  have eq (i : Fin n) : y i=beta k * |x (permDesc (residual x y) i) - y (permDesc (residual x y) i)| := congrFun he i
  have yn (i : Fin n) : 0≤y i := (eq i).symm ▸ mul_nonneg (beta_nn k) (abs_nonneg _)
  refine ⟨yn,?_⟩; intro i
  by_contra! h
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ y ⟨i,Finset.mem_univ _⟩
  have hj := hm i (Finset.mem_univ i)
  let m := permDesc (residual x y) j
  have hm' := hm m (Finset.mem_univ _)
  have hj' : 0<y j := lt_of_le_of_lt (hx i).1 ((hx i).2.trans_lt (h.trans_le hj))
  have hval : |x m-y m| ≤ y j := abs_le.mpr ⟨by linarith [(hx m).1], by linarith [(hx m).2,yn m]⟩
  have heq : y j=beta k * |x m-y m| := eq j
  nlinarith [mul_le_mul_of_nonneg_left hval (beta_nn k),mul_lt_mul_of_pos_right (beta_lt k) hj']

theorem finite_fixed {n} (x : V n) {B : ℝ} (hx : ∀j,0≤x j ∧ x j≤B) :
    ∃y : V n, Antitone y ∧ y∈Icc (0 : V n) (fun _=>B) ∧ y=update x y := by
  choose y hy using damped_exists x
  obtain ⟨z,hz,φ,hφ,hzlim⟩ := isCompact_Icc.tendsto_subseq (fun k => damped_box hx (hy k))
  have hl := ((update_lip x).continuous.continuousAt (x:=z)).tendsto.comp hzlim
  have hscale := (beta_limit.comp hφ.tendsto_atTop).smul hl
  have heq : z=update x z := by
    apply tendsto_nhds_unique hzlim
    convert hscale using 1
    · funext k; exact hy (φ k)
    · simp
  exact ⟨z,heq ▸ descend_anti _,hz,heq⟩

theorem finite_model {n} (x : V n) {B : ℝ} (hx : ∀j,0≤x j ∧ x j≤B) :
    ∃y : V n, Antitone y ∧ (∀i,0≤y i) ∧
      (∃σ : Equiv.Perm (Fin n), ∀i, y i=|x (σ i)-y (σ i)|) ∧
      2*(∑i,x i*y i)=∑i,(x i)^2 := by
  obtain ⟨y,hy,hybox,he⟩ := finite_fixed x hx
  let σ := permDesc (residual x y)
  have eq (i) : y i=|x (σ i)-y (σ i)| := congrFun he i
  refine ⟨y,hy,hybox.1,⟨σ,eq⟩,?_⟩
  have hs : (∑i,(y i)^2)=∑i,(x i-y i)^2 := by
    calc
      _ = ∑i,(x (σ i)-y (σ i))^2 := Finset.sum_congr rfl (fun i _ => by rw [eq i,sq_abs])
      _ = _ := Equiv.sum_comp σ (fun i => (x i-y i)^2)
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum] at hs
  linarith

end
end Astra492900

open Set MeasureTheory Filter
open scoped Topology
namespace Astra492900
noncomputable section
def size (n : ℕ) : ℝ := (n:ℝ)+1
lemma size_pos (n : ℕ) : 0<size n := by dsimp [size]; positivity
def idx (n : ℕ) (x : ℝ) : Fin (n+1) := ⟨min n ⌊size n*x⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
def left (n : ℕ) (i : Fin (n+1)) : ℝ := (i.val:ℝ)/size n
def cell (n : ℕ) (i : Fin (n+1)) : Set ℝ := Ico (left n i) ((i.val+1:ℝ)/size n)
def U : Measure ℝ := volume.restrict (Ico 0 1)
instance : IsFiniteMeasure U := by unfold U; infer_instance
lemma mono_idx (n : ℕ) : Monotone (idx n) := by
  intro x y h
  exact min_le_min_left _ (Nat.floor_mono (mul_le_mul_of_nonneg_left h (size_pos _).le))
lemma meas_idx (n : ℕ) : Measurable (idx n) := (mono_idx n).measurable
lemma left_mem (n) (i : Fin (n+1)) : left n i∈Ico (0:ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (size_pos n).le,(div_lt_iff₀ (size_pos n)).mpr ?_⟩
  simpa [size] using (show (i.val:ℝ)<((n+1:ℕ):ℝ) by exact_mod_cast i.isLt)
lemma cell_subset (n) (i : Fin (n+1)) : cell n i ⊆ Ico (0:ℝ) 1 := by
  intro x hx
  refine ⟨(left_mem n i).1.trans hx.1,hx.2.trans_le ((div_le_iff₀ (size_pos n)).mpr ?_)⟩
  simp only [one_mul,size]
  exact add_le_add_left (by exact_mod_cast Nat.le_of_lt_succ i.isLt) _
lemma floor_idx (n) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) : (idx n x).val=⌊size n*x⌋₊ := by
  apply min_eq_right
  have h : size n*x<(n+1:ℕ) := by
    push_cast; simpa [size] using mul_lt_mul_of_pos_left hx.2 (size_pos n)
  exact Nat.le_of_lt_succ <| (Nat.floor_lt (mul_nonneg (size_pos n).le hx.1)).mpr h
lemma mem_cell_idx (n) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) : x∈cell n (idx n x) := by
  change ((idx n x).val:ℝ)/size n≤x ∧ x<((idx n x).val+1:ℝ)/size n
  rw [floor_idx n hx]
  constructor
  · exact (div_le_iff₀ (size_pos n)).mpr (by simpa [mul_comm] using Nat.floor_le (mul_nonneg (size_pos n).le hx.1))
  · exact (lt_div_iff₀ (size_pos n)).mpr (by simpa [mul_comm] using Nat.lt_floor_add_one (size n*x))
lemma idx_of_cell (n) {i : Fin (n+1)} {x : ℝ} (hx : x∈cell n i) : idx n x=i := by
  apply Fin.ext
  rw [floor_idx n (cell_subset n i hx)]
  apply (Nat.floor_eq_iff (mul_nonneg (size_pos n).le (cell_subset n i hx).1)).mpr
  constructor
  · simpa [mul_comm] using (div_le_iff₀ (size_pos n)).mp hx.1
  · simpa [mul_comm] using (lt_div_iff₀ (size_pos n)).mp hx.2
lemma cell_meas (n) (i : Fin (n+1)) : volume (cell n i)=ENNReal.ofReal (1/size n) := by
  rw [cell,Real.volume_Ico,left]
  congr 1; ring
lemma map_idx_single (n) (i : Fin (n+1)) : U.map (idx n) {i} = ENNReal.ofReal (1/size n) := by
  rw [Measure.map_apply (meas_idx n) (measurableSet_singleton _),U,
    Measure.restrict_apply ((meas_idx n) (measurableSet_singleton _)),←cell_meas n i]
  congr 1
  ext x
  constructor
  · rintro ⟨hi,hx⟩
    have hi' : idx n x=i := hi
    exact hi' ▸ mem_cell_idx n hx
  · intro hx
    exact ⟨idx_of_cell n hx,cell_subset n i hx⟩
lemma integral_step (n) (a : Fin (n+1)→ℝ) :
    ∫x,a (idx n x) ∂U = ∑i,(1/size n)*a i := by
  rw [←integral_map (meas_idx n).aemeasurable (show Measurable a from Measurable.of_discrete).aestronglyMeasurable]
  rw [integral_fintype]
  · simp [Measure.real,map_idx_single,ENNReal.toReal_ofReal (inv_nonneg.mpr (size_pos n).le)]
  · exact Integrable.of_finite
lemma approx_left (x : ℝ) (hx : x∈Ico (0:ℝ) 1) :
    Tendsto (fun n=>left n (idx n x)) atTop (𝓝 x) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun n=>x-1/size n) (h:=fun _ : ℕ=>x)
  · simpa [size] using (tendsto_const_nhds (x:=x) (f:=atTop (α:=ℕ))).sub h
  · exact tendsto_const_nhds
  · intro n
    have hj := (mem_cell_idx n hx).2
    change x<((idx n x).val+1:ℝ)/size n at hj
    apply sub_le_iff_le_add.mpr
    simpa [left,add_div] using hj.le
  · intro n; exact (mem_cell_idx n hx).1
end
end Astra492900

open Set Filter MeasureTheory
open scoped Topology
namespace Astra492900
noncomputable section
structure Quantile (Q : ℝ→ℝ) : Prop where
  mono : MonotoneOn Q (Ico 0 1)
  nn : ∀ t∈Ico 0 1, 0≤Q t
  pos : ∀ t∈Ioo 0 1, 0<Q t
  cont : ContinuousOn Q (Ioo 0 1)
  square : Integrable (fun t=>(Q t)^2) U

def xv (Q : ℝ→ℝ) (n) (i : Fin (n+1)) : ℝ := Q (left n i)
def step {n} (a : V (n+1)) (t : ℝ) : ℝ := a (idx n t)
lemma step_meas {n} (a : V (n+1)) : Measurable (step a) :=
  (show Measurable a from Measurable.of_discrete).comp (meas_idx n)
lemma step_int {n} (a : V (n+1)) : Integrable (step a) U :=
  Integrable.of_finite.comp_measurable (meas_idx n)
structure Model (Q : ℝ→ℝ) (n : ℕ) where
  y : V (n+1)
  anti : Antitone y
  nn : ∀i,0≤y i
  σ : Equiv.Perm (Fin (n+1))
  eqn : ∀i, y i = |xv Q n (σ i)-y (σ i)|
  energy : 2*(∑i,xv Q n i*y i) = ∑i,(xv Q n i)^2
lemma model_exists {Q} (hQ : Quantile Q) (n : ℕ) : Nonempty (Model Q n) := by
  have bd (i : Fin (n+1)) : 0≤xv Q n i ∧ xv Q n i≤xv Q n (Fin.last n) := by
    refine ⟨hQ.nn _ (left_mem n i),hQ.mono (left_mem n i) (left_mem n _) ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast Fin.le_last i) (size_pos n).le
  obtain ⟨y,ha,hn,⟨σ,he⟩,hs⟩ := finite_model _ bd
  exact ⟨⟨y,ha,hn,σ,he,hs⟩⟩
lemma Model.test {Q n} (m : Model Q n) (T : ℝ→ℝ) :
    ∫t,T (step m.y t) ∂U = ∫t,T |step (xv Q n) t-step m.y t| ∂U := by
  rw [show (fun t=>T (step m.y t)) = fun t=>(fun i=>T (m.y i)) (idx n t) by rfl,
    integral_step n (fun i=>T (m.y i)),show (fun t=>T |step (xv Q n) t-step m.y t|) =
      fun t=>(fun i=>T |xv Q n i-m.y i|) (idx n t) by rfl,integral_step n (fun i=>T |xv Q n i-m.y i|)]
  calc
    _ = ∑i,1/size n * T |xv Q n (m.σ i)-m.y (m.σ i)| :=
      Finset.sum_congr rfl (fun i _=> by rw [m.eqn i])
    _ = _ := Equiv.sum_comp m.σ (fun i=>1/size n*T |xv Q n i-m.y i|)
lemma Model.bound {Q n} (hQ : Quantile Q) (m : Model Q n) :
    2*(∫t,step (xv Q n) t*step m.y t ∂U) ≤ ∫t,(Q t)^2 ∂U := by
  calc
    _ = ∫t,(step (xv Q n) t)^2 ∂U := by
      rw [show (fun t=>step (xv Q n) t * step m.y t) =
        fun t=>(fun i=>xv Q n i*m.y i) (idx n t) by rfl,integral_step n (fun i=>xv Q n i*m.y i),
        show (fun t=>(step (xv Q n) t)^2) = fun t=>(fun i=>(xv Q n i)^2) (idx n t) by rfl,integral_step n (fun i=>(xv Q n i)^2),
        ←Finset.mul_sum,←Finset.mul_sum,←m.energy]
      ring
    _ ≤ _ := by
      apply integral_mono_ae (step_int (fun i=>(xv Q n i)^2)) hQ.square
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ico] with t ht
      exact sq_le_sq' (by dsimp [xv]; linarith [hQ.nn t ht,hQ.nn _ (left_mem n (idx n t))]) (hQ.mono
        (left_mem n (idx n t)) ht (mem_cell_idx n ht).1)
lemma local_bound {Q} (hQ : Quantile Q) (ms : ∀n, Model Q n) {q : ℝ} (hq : 0<q) :
    ∃ B : ℝ, ∀n,step (ms n).y q≤B := by
  let a := min q 1 / 4
  have ha : 0<a := by dsimp [a]; positivity
  have h1 : 2*a<1 := by dsimp [a]; linarith [min_le_right q (1:ℝ)]
  have hq' : 2*a≤q := by dsimp [a]; linarith [min_le_left q (1:ℝ)]
  have hA : a∈Ico (0:ℝ) 1 := ⟨ha.le,by linarith⟩
  have hp := hQ.pos (a/2) ⟨by linarith,by linarith⟩
  let C := ∫t,(Q t)^2 ∂U
  have hev : ∀ᶠ n in atTop, step (ms n).y q ≤ C/(a*Q (a/2)) := by
    filter_upwards [(approx_left a hA).eventually (Ioi_mem_nhds (show a/2<a by linarith))] with n hn
    let k := Q (a/2)*step (ms n).y q
    have hsmall : Integrable ((Ico a (2*a)).indicator (fun _ : ℝ=>k)) U :=
      (integrable_const _).indicator measurableSet_Ico
    have hm : (∫t, (Ico a (2*a)).indicator (fun _ : ℝ=>k) t ∂U) ≤
        ∫t,step (xv Q n) t * step (ms n).y t ∂U := by
      apply integral_mono hsmall (step_int (fun i=>xv Q n i*(ms n).y i))
      intro t
      by_cases ht : t∈Ico a (2*a)
      · rw [indicator_of_mem ht]
        apply mul_le_mul _ _ ((ms n).nn (idx n q)) (hQ.nn _ (left_mem n _))
        · apply hQ.mono ⟨by linarith,by linarith⟩ (left_mem n _)
          exact hn.le.trans <| div_le_div_of_nonneg_right (by exact_mod_cast (mono_idx n ht.1)) (size_pos n).le
        · exact (ms n).anti (mono_idx n (ht.2.le.trans hq'))
      · rw [indicator_of_notMem ht]
        exact mul_nonneg (hQ.nn _ (left_mem n _)) ((ms n).nn _)
    have hvol : U.real (Ico a (2*a))=a := by
      have hs : Ico a (2*a) ⊆ Ico (0:ℝ) 1 := fun t h=>⟨ha.le.trans h.1,h.2.trans h1⟩
      simp [Measure.real,U,Measure.restrict_apply measurableSet_Ico,inter_eq_left.mpr hs,
        Real.volume_Ico,show 2*a-a=a by ring,ENNReal.toReal_ofReal ha.le]
    rw [integral_indicator measurableSet_Ico,setIntegral_const,hvol,smul_eq_mul] at hm
    apply (le_div_iff₀ (mul_pos ha hp)).mpr
    dsimp [k] at hm
    have he := (ms n).bound hQ
    have hnon := mul_nonneg ha.le (mul_nonneg hp.le ((ms n).nn (idx n q)))
    dsimp [step,xv,C] at *
    linarith [show (ms n).y (idx n q)*(a*Q (a/2)) =
        a*(Q (a/2)*(ms n).y (idx n q)) by ring]
  have hb : IsBoundedUnder (·≤·) atTop (fun n=>step (ms n).y q) := ⟨_,hev⟩
  obtain ⟨B,hB⟩ := hb.bddAbove_range
  exact ⟨B,fun n=>hB (mem_range_self n)⟩
end
end Astra492900

open Filter Set
namespace Astra492900
noncomputable section
abbrev Pos := Ioi (0:ℝ)
abbrev PosQ := Ioi (0:ℚ)
def rp (q : PosQ) : Pos := ⟨(q:ℚ),by change (0:ℝ)<(q:ℚ); exact_mod_cast (show 0<(q:ℚ) from q.property)⟩
lemma rbetween {x y : Pos} (h : x<y) : ∃ q : PosQ, x<rp q ∧ rp q<y := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (x:ℝ)<(y:ℝ) from h)
  have hq0 : (0:ℝ)<(q:ℝ) := x.property.trans hq
  exact ⟨⟨q,by exact_mod_cast hq0⟩,hq,hq'⟩

/-- Sequential extraction for locally bounded decreasing functions on the positive ray. -/
theorem helly (f : ℕ → Pos → ℝ) (ha : ∀n,Antitone (f n)) (hn : ∀n x,0≤f n x)
    (hb : ∀q : PosQ, ∃B : ℝ, ∀n, f n (rp q)≤B) :
    ∃φ : ℕ→ℕ, StrictMono φ ∧ ∃g : Pos→ℝ, Antitone g ∧ (∀x,0≤g x) ∧
      {x | ¬ ContinuousAt g x}.Countable ∧
      ∀ x, ContinuousAt g x → Tendsto (fun n=>f (φ n) x) atTop (nhds (g x)) := by
  choose B hB using hb
  let many := fun (n : ℕ) (q : PosQ) => f n (rp q)
  have hcompact : IsCompact {v : PosQ→ℝ | ∀ q, v q∈Icc 0 (B q)} :=
    isCompact_pi_infinite (fun q=>isCompact_Icc)
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hcompact.tendsto_subseq
    (x:=many) (fun n q=>⟨hn n (rp q),hB q n⟩)
  have zr (q : PosQ) : Tendsto (fun n=>f (φ n) (rp q)) atTop (nhds (z q)) :=
    (tendsto_pi_nhds.mp hlim) q
  have zanti {q r : PosQ} (h : rp q≤rp r) : z r≤z q :=
    le_of_tendsto_of_tendsto' (zr r) (zr q) (fun n=>ha (φ n) h)
  let vals (x : Pos) := {v : ℝ | ∃q : PosQ, x<rp q ∧ z q=v}
  have nonemp (x : Pos) : (vals x).Nonempty := by
    obtain ⟨y,hy⟩ := exists_gt x
    obtain ⟨q,hq,_⟩ := rbetween hy
    exact ⟨z q,q,hq,rfl⟩
  have bd (x : Pos) : BddAbove (vals x) := by
    obtain ⟨y,hy⟩ := exists_lt x
    obtain ⟨r,_,hr⟩ := rbetween hy
    exact ⟨z r,fun v ⟨q,hq,hzq⟩ => hzq ▸ zanti (hr.trans hq).le⟩
  let g (x : Pos) := sSup (vals x)
  have ha' : Antitone g := by
    intro x y h
    exact csSup_le_csSup (bd x) (nonemp y) (fun _ ⟨q,hq,hv⟩ => ⟨q,h.trans_lt hq,hv⟩)
  refine ⟨φ,hφ,g,ha',?_,ha'.countable_not_continuousAt,?_⟩
  · intro x
    obtain ⟨v,hv⟩ := nonemp x
    obtain ⟨q,hq,rfl⟩ := hv
    exact (hz q).1.trans (le_csSup (bd x) ⟨q,hq,rfl⟩)
  · intro x hcont
    apply tendsto_order.mpr
    constructor
    · intro a ha0
      obtain ⟨v,hv,hav⟩ := exists_lt_of_lt_csSup (nonemp x) ha0
      obtain ⟨q,hq,rfl⟩ := hv
      exact ((zr q).eventually (Ioi_mem_nhds hav)).mono (fun n h=>h.trans_le (ha (φ n) hq.le))
    · intro b hb0
      obtain ⟨l,hl,hb'⟩ := (hcont.tendsto.eventually (Iio_mem_nhds hb0)).exists_lt
      obtain ⟨q,hq,hqx⟩ := rbetween hl
      have hzq : z q≤g l := le_csSup (bd l) ⟨q,hq,rfl⟩
      exact ((zr q).eventually (Iio_mem_nhds (hzq.trans_lt hb'))).mono
        (fun n h=>(ha (φ n) hqx.le).trans_lt h)
end
end Astra492900

open Set Filter MeasureTheory
open scoped Topology
namespace Astra492900
noncomputable section
instance : NullSingletonClass U := by unfold U; infer_instance
lemma ae_unit : ∀ᵐ t ∂U, t∈Ioo (0:ℝ) 1 := by
  have h0 : ∀ᵐ t ∂U, t ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ico,h0] with t ht hn
  exact ⟨lt_of_le_of_ne ht.1 hn.symm,ht.2⟩
lemma test_limit {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℕ→ℝ→ℝ} {g : ℝ→ℝ}
    (hm : ∀n,Measurable (f n)) (hlim : ∀ᵐ t ∂μ, Tendsto (fun n=>f n t) atTop (𝓝 (g t)))
    (T : BoundedContinuousFunction ℝ ℝ) : Tendsto (fun n=>∫t,T (f n t) ∂μ) atTop (𝓝 (∫t,T (g t) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _=>‖T‖)
  · exact fun n=>(T.continuous.measurable.comp (hm n)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n=>Eventually.of_forall (fun t=>T.norm_coe_le_norm _)
  · filter_upwards [hlim] with t ht
    exact (T.continuous.continuousAt.tendsto.comp ht)
theorem antitone_law {Q : ℝ→ℝ} (hQ : Quantile Q) :
    ∃g : ℝ→ℝ, Measurable g ∧ AntitoneOn g (Ioi 0) ∧ (∀t>0,0≤g t) ∧
      U.map g=U.map (fun t=>|Q t-g t|) := by
  classical
  let ms : ∀n,Model Q n := fun n=>(model_exists hQ n).some
  let f := fun (n : ℕ) (t : Pos) => step (ms n).y t
  obtain ⟨φ,hφ,g,ha,hn,hcount,hlim⟩ := helly f
    (fun n x y h => (ms n).anti (mono_idx n h))
    (fun n t=>(ms n).nn _) (fun q=>local_bound hQ ms (rp q).2)
  let G := fun (t : ℝ)=>if h:t∈Ioi (0:ℝ) then g ⟨t,h⟩ else 0
  have hG : Measurable G := Measurable.dite ha.measurable measurable_const measurableSet_Ioi
  refine ⟨G,hG,?_,?_,?_⟩
  · intro t ht s hs h; simpa only [G,dif_pos ht,dif_pos hs] using (ha (show (⟨t,ht⟩:Pos)≤⟨s,hs⟩ from h))
  · intro t ht; simpa only [G,dif_pos (show t∈Ioi (0:ℝ) from ht)] using hn ⟨t,ht⟩
  let yn := fun (n : ℕ) => step (ms (φ n)).y
  let Xn := fun (n : ℕ) => step (xv Q (φ n))
  have hX : ∀ᵐ t ∂U, Tendsto (fun n=>Xn n t) atTop (𝓝 (Q t)) := by
    filter_upwards [ae_unit] with t ht
    exact (hQ.cont.continuousAt (isOpen_Ioo.mem_nhds ht)).tendsto.comp
      ((approx_left t ⟨ht.1.le,ht.2⟩).comp hφ.tendsto_atTop)
  have hY : ∀ᵐ t ∂U, Tendsto (fun n=>yn n t) atTop (𝓝 (G t)) := by
    have hc := (hcount.image (Subtype.val : Pos→ℝ)).measure_zero U
    filter_upwards [ae_unit,show ∀ᵐ t ∂U, t ∉ Subtype.val '' {x | ¬ContinuousAt g x} from
        (compl_mem_ae_iff.mpr hc)] with t ht hnot
    have ht0 : t∈Ioi (0:ℝ) := ht.1
    have hct : ContinuousAt g ⟨t,ht0⟩ := by
      by_contra h
      exact hnot ⟨⟨t,ht0⟩,h,rfl⟩
    simpa only [G,dif_pos ht0] using hlim ⟨t,ht0⟩ hct
  have hQm : AEMeasurable Q U := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n=>(step_meas (xv Q (φ n))).aemeasurable) hX
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro T
  rw [integral_map hG.aemeasurable T.continuous.measurable.aestronglyMeasurable,
    integral_map (φ:=fun t=>|Q t-G t|) (hQm.sub hG.aemeasurable).abs T.continuous.measurable.aestronglyMeasurable]
  apply tendsto_nhds_unique (test_limit (fun n=>step_meas (ms (φ n)).y) hY T)
  have hR := test_limit (fun n=>((step_meas (xv Q (φ n))).sub (step_meas (ms (φ n)).y)).abs)
    (g:=fun t=>|Q t-G t|) (by
      filter_upwards [hX,hY] with t hx hy
      exact (hx.sub hy).abs) T
  exact hR.congr (fun n=>(ms (φ n)).test T |>.symm)
end
end Astra492900

open Set
namespace Astra492900
noncomputable section
def Gap (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ¬ ∃x y : ℝ, 0 < x ∧ x < y ∧ f x∈Ioo a b ∧ f y∈Ioo a b
lemma gap_of_sides {g : ℝ → ℝ} {r a b : ℝ}
    (hl : ∀x>0,x < r → b ≤ g x) (hr : ∀x>r,g x ≤ a) : Gap g a b := by
  rintro ⟨x,y,hx,hxy,ht,hs⟩
  by_cases h : x < r
  · exact (hl x hx h).not_gt ht.2
  · exact (hr y ((le_of_not_gt h).trans_lt hxy)).not_gt hs.1
lemma h_low {g : ℝ → ℝ} (ha : AntitoneOn g (Ioi 0))
    (hub : ∀B : ℝ,∃x>0,B < g x) (B : ℝ) : ∃x>0,x-g x < B := by
  obtain ⟨x,hx,hgx⟩ := hub (max (g 1) (1-B))
  have hx' : x < 1 := by
    by_contra! hx'
    exact (ha (show (1:ℝ)∈Ioi 0 by norm_num) hx hx').not_gt ((le_max_left _ _).trans_lt hgx)
  exact ⟨x,hx,by linarith [(le_max_right (g 1) (1-B)).trans_lt hgx]⟩

lemma cut {g : ℝ → ℝ} (ha : AntitoneOn g (Ioi 0))
    (hub : ∀B : ℝ,∃x>0,B < g x) {l u : ℝ} (_hu : l < u)
    (hgap : Gap (fun x=>x-g x) l u) :
    ∃r : ℝ, 0 < r ∧ (∀x>0,x-g x ≤ l → x ≤ r) ∧
      (∀x>0,x < r → r-l ≤ g x) ∧ (∀x>r,g x ≤ r-u) := by
  let A := {x : ℝ | 0 < x ∧ x-g x ≤ l}
  obtain ⟨x0,h0,h0'⟩ := h_low ha hub l
  have hx0 : x0∈A := ⟨h0,h0'.le⟩
  have hbd : BddAbove A := by
    refine ⟨max 1 (l+g 1),?_⟩
    intro x hx
    by_cases h : x ≤ 1
    · exact h.trans (le_max_left _ _)
    · apply le_trans _ (le_max_right 1 _)
      have hh := ha (show (1:ℝ)∈Ioi 0 by norm_num) hx.1 (le_of_not_ge h)
      linarith [hx.2]
  let r := sSup A
  have hr : 0 < r := h0.trans_le (le_csSup hbd hx0)
  refine ⟨r,hr,fun x hx h=>le_csSup hbd ⟨hx,h⟩,?_,?_⟩
  · intro x hx hxr
    by_contra! h
    obtain ⟨y,hy,hy'⟩ := exists_lt_of_lt_csSup ⟨x0,hx0⟩ (show max x (g x+l) < sSup A from max_lt hxr (by linarith))
    have hxy := (le_max_left x (g x+l)).trans_lt hy'
    have hg := ha hx hy.1 hxy.le
    linarith [hy.2,(le_max_right x (g x+l)).trans_lt hy']
  · have above {x : ℝ} (hx : r < x) : l < x-g x := by
      by_contra! h
      exact hx.not_ge (le_csSup hbd ⟨hr.trans hx,h⟩)
    have past {x : ℝ} (hx : r < x) : u ≤ x-g x := by
      by_contra! hu'
      obtain ⟨y,hy,hy'⟩ := exists_between hx
      have hg := ha (hr.trans hy) (hr.trans hx) hy'.le
      exact hgap ⟨y,x,hr.trans hy,hy',⟨above hy,by linarith⟩,⟨above hx,hu'⟩⟩
    intro x hxr
    by_contra! h
    obtain ⟨y,hy,hy'⟩ := exists_between (show r < min x (g x+u) from lt_min hxr (by linarith))
    have hg := ha (hr.trans hy) (hr.trans hxr) (lt_min_iff.mp hy').1.le
    linarith [past hy,(lt_min_iff.mp hy').2]

theorem no_positive_gap {g : ℝ → ℝ} (ha : AntitoneOn g (Ioi 0))
    (hn : ∀x>0,0 ≤ g x) (hub : ∀B : ℝ,∃x>0,B < g x)
    (hlaw : ∀a b : ℝ,0 ≤ a → a < b → Gap g a b → Gap (fun x=>x-g x) a b ∧ Gap (fun x=>x-g x) (-b) (-a)) :
    ∀a b : ℝ,0 ≤ a → a < b → ¬Gap g a b := by
  intro a b ha0 hab habg
  let L := b-a
  have hL : 0 < L := sub_pos.mpr hab
  let A := {c : ℝ | 0 ≤ c ∧ Gap g c (c+L)}
  have hA : a∈A := ⟨ha0,by rwa [show a+L=b by dsimp [L]; ring]⟩
  let m := sInf (g '' Ioi (0:ℝ))
  have hmin (x : ℝ) (hx : 0 < x) : m ≤ g x := by
    have hbd : BddBelow (g '' Ioi (0:ℝ)) := ⟨0,fun _ ⟨y,hy,he⟩=> he ▸ hn y hy⟩
    exact csInf_le hbd ⟨x,hx,rfl⟩
  have hnon : (g '' Ioi (0:ℝ)).Nonempty := ⟨g 1,1,by norm_num,rfl⟩
  obtain ⟨v,⟨x0,hx0,rfl⟩,hg0⟩ := exists_lt_of_csInf_lt hnon (show m < m+L by linarith)
  let B := x0+1
  have hbd' (c : ℝ) (hc : c∈A) : c ≤ B := by
    by_contra! hc'
    have hc0 : 0 < c := by dsimp [B] at hc'; exact (show 0 < x0+1 by linarith [show 0 < x0 from hx0]).trans hc'
    obtain ⟨r,hr,hcut,hl,hh⟩ := cut ha hub (show c < c+L by linarith) (hlaw _ _ hc.1 (by linarith) hc.2).1
    have hcr := hcut c hc0 (sub_le_self _ (hn c hc0))
    have hxr : x0 < r := (show x0 < B by dsimp [B]; linarith).trans_le (hc'.le.trans hcr)
    have hg := hl x0 hx0 hxr
    have hmr := (hmin (r+1) (by linarith)).trans (hh (r+1) (by linarith))
    linarith
  have hbd : BddAbove A := ⟨B,hbd'⟩
  obtain ⟨d,hd,hd'⟩ := h_low ha hub (-(B+L))
  obtain ⟨c,hc,hclose⟩ := exists_lt_of_lt_csSup ⟨a,hA⟩ (show sSup A-d < sSup A by linarith)
  obtain ⟨r,hr,hcut,hl,hh⟩ := cut ha hub (show -(c+L) < -c by linarith)
    (hlaw _ _ hc.1 (by linarith) hc.2).2
  have hdr := hcut d hd (by linarith [hbd' c hc])
  have hnew : c+r∈A := by
    refine ⟨by linarith [hc.1],gap_of_sides (r:=r) ?_ ?_⟩
    · intro x hx hx'; linarith [hl x hx hx']
    · intro x hx; linarith [hh x hx]
  linarith [le_csSup hbd hnew]
end
end Astra492900

open Set Filter MeasureTheory
open scoped Topology
namespace Astra492900
noncomputable section
lemma avoid_of_gap {μ : Measure ℝ} [NullSingletonClass μ] (hμ : ∀ᵐ x ∂μ,0<x)
    {g : ℝ→ℝ} {a b : ℝ} (h : Gap g a b) : ∀ᵐ x ∂μ,g x∉Ioo a b := by
  let A := {x : ℝ | 0<x ∧ g x∈Ioo a b}
  have hs : A.Subsingleton := by
    intro x hx y hy
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact (h ⟨x,y,hx.1,hxy,hx.2,hy.2⟩).elim
    · exact hxy
    · exact (h ⟨y,x,hy.1,hxy,hy.2,hx.2⟩).elim
  filter_upwards [hμ,show ∀ᵐ x ∂μ,x∉A from compl_mem_ae_iff.mpr (hs.measure_zero μ)] with x hx hnot
  exact fun he=>hnot ⟨hx,he⟩

lemma gap_of_avoid_mono {μ : Measure ℝ}
    (hfull : ∀a b : ℝ,0≤a→a<b→μ (Ioo a b)≠0)
    {f : ℝ→ℝ} (hf : MonotoneOn f (Ioi 0)) {a b : ℝ}
    (h : ∀ᵐ x ∂μ, f x∉Ioo a b) : Gap f a b := by
  rintro ⟨x,y,hx,hxy,hfx,hfy⟩
  apply hfull x y hx.le hxy
  apply compl_mem_ae_iff.mp
  filter_upwards [h] with t ht h
  have ht0 := hx.trans h.1
  exact ht ⟨hfx.1.trans_le (hf hx ht0 h.1.le),(hf ht0 (hx.trans hxy) h.2.le).trans_lt hfy.2⟩

lemma law_avoid {μ : Measure ℝ} {f k : ℝ→ℝ} (hf : Measurable f) (hk : Measurable k)
    (eqn : μ.map f=μ.map k) {s : Set ℝ} (hs : MeasurableSet s) :
    (∀ᵐ x ∂μ,f x∉s) ↔ (∀ᵐ x ∂μ,k x∉s) := by
  change (f ⁻¹' s)ᶜ ∈ ae μ ↔ (k ⁻¹' s)ᶜ ∈ ae μ
  rw [compl_mem_ae_iff,compl_mem_ae_iff,←Measure.map_apply hf hs,eqn,Measure.map_apply hk hs]

theorem regular {μ : Measure ℝ} [NullSingletonClass μ] {g : ℝ→ℝ}
    (hμ : ∀ᵐ x ∂μ,0<x) (hfull : ∀a b : ℝ,0≤a→a<b→μ (Ioo a b)≠0)
    (hg : Measurable g) (ha : AntitoneOn g (Ioi 0)) (hn : ∀x>0,0≤g x)
    (heq : μ.map g=μ.map (fun x=>|x-g x|)) :
    ContinuousOn g (Ioi 0) ∧ StrictAntiOn g (Ioi 0) ∧ BijOn g (Ioi 0) (Ioi 0) := by
  classical
  let h (x : ℝ) := x-g x
  have hi : StrictMonoOn h (Ioi 0) := by
    intro x hx y hy hxy
    dsimp [h]; linarith [ha hx hy hxy.le]
  have hm : Measurable (fun x=>|h x|) := (measurable_id.sub hg).abs
  have avoid (s : Set ℝ) (hs : MeasurableSet s) := law_avoid hg hm heq hs
  have avoid1 (c : ℝ) : ∀ᵐ x ∂μ,g x ≠ c := by
    have H (z : ℝ) : ∀ᵐ x ∂μ,h x≠z := by
      let A := {x : ℝ | 0<x ∧ h x=z}
      have hsmall : A.Subsingleton := fun x hx y hy=>hi.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
      filter_upwards [hμ,show ∀ᵐ x ∂μ,x∉A from compl_mem_ae_iff.mpr (hsmall.measure_zero μ)] with t ht hnot
      exact fun hz=>hnot ⟨ht,hz⟩
    apply (avoid {c} (measurableSet_singleton c)).mpr
    filter_upwards [H c,H (-c)] with t hp hn he
    change |h t|=c at he
    rcases le_or_gt 0 (h t) with hpos | hneg
    · exact hp ((abs_of_nonneg hpos).symm.trans he)
    · exact hn (by rw [abs_of_neg hneg] at he; linarith)
  have hs : StrictAntiOn g (Ioi 0) := by
    intro x hx y hy hxy
    apply lt_of_le_of_ne (ha hx hy hxy.le)
    intro he
    apply hfull x y (show 0≤x from le_of_lt hx) hxy
    apply compl_mem_ae_iff.mp
    filter_upwards [avoid1 (g x)] with z hz hmem
    have hz0 : 0<z := lt_trans hx hmem.1
    exact hz (le_antisymm (ha hx hz0 hmem.1.le) (he ▸ ha hz0 hy hmem.2.le))
  have hub (B : ℝ) : ∃x>0,B<g x := by
    by_contra! hall
    have hbound : ∀ᵐ x ∂μ,g x∉Ioi B := hμ.mono (fun x hx=>not_lt.mpr (hall x hx))
    have hbound' := (avoid _ measurableSet_Ioi).mp hbound
    let A := max 1 (B+g 1+1)
    have hA : 0<A := zero_lt_one.trans_le (le_max_left _ _)
    apply hfull A (A+1) hA.le (by linarith)
    apply compl_mem_ae_iff.mp
    filter_upwards [hbound'] with x hx hx'
    apply hx
    have hg1 := ha (show (1:ℝ)∈Ioi 0 by norm_num) (hA.trans hx'.1) ((le_max_left _ _).trans hx'.1.le)
    change B < |x-g x|
    exact lt_of_lt_of_le (by linarith [(le_max_right 1 (B+g 1+1)).trans_lt hx'.1]) (le_abs_self _)
  have nd := no_positive_gap ha hn hub (by
    intro a b ha0 hab hgap
    have he := (avoid (Ioo a b) measurableSet_Ioo).mp (avoid_of_gap hμ hgap)
    constructor
    · apply gap_of_avoid_mono hfull hi.monotoneOn
      filter_upwards [he] with x hx hz
      exact hx (by rw [abs_of_nonneg (ha0.trans hz.1.le)]; exact hz)
    · apply gap_of_avoid_mono hfull hi.monotoneOn
      filter_upwards [he] with x hx hz
      apply hx
      rw [abs_of_nonpos (le_trans hz.2.le (by linarith : -a≤0))]
      exact ⟨by linarith [hz.2],by linarith [hz.1]⟩)
  have hit {a b : ℝ} (ha0 : 0≤a) (hab : a<b) : ∃x>0,g x∈Ioo a b := by
    by_contra! hy
    exact nd a b ha0 hab (fun ⟨x,y,hx,_,hfx,_⟩=>hy x hx hfx)
  have hpos (x : ℝ) (hx : 0<x) : 0<g x :=
    (hn (x+1) (by linarith)).trans_lt (hs hx (by change 0<x+1; linarith) (by linarith))
  let G (t : Ioi (0:ℝ)) : Ioi (0:ℝ) := ⟨g t,hpos t t.2⟩
  have hmono : Monotone (fun t : (Ioi (0:ℝ))ᵒᵈ=>G (OrderDual.ofDual t)) := by
    intro x y hle; exact ha (OrderDual.ofDual y).2 (OrderDual.ofDual x).2 hle
  have hdense : DenseRange (fun t : (Ioi (0:ℝ))ᵒᵈ=>G (OrderDual.ofDual t)) := by
    apply dense_of_exists_between
    intro a b hab
    obtain ⟨x,hx,hval⟩ := hit (show (0:ℝ)≤a from a.2.le) hab
    exact ⟨G ⟨x,hx⟩,⟨OrderDual.toDual ⟨x,hx⟩,rfl⟩,hval⟩
  have hcontG : Continuous G := hmono.continuous_of_denseRange hdense
  have hcont : ContinuousOn g (Ioi 0) := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp hcontG)
  refine ⟨hcont,hs,fun x hx=>hpos x hx,hs.injOn,?_⟩
  intro t ht
  obtain ⟨x,hx,hgx⟩ := hit le_rfl ht
  obtain ⟨y,hy,hgy⟩ := hit ht.le (show t<t+1 by linarith)
  exact hcont.surjOn_Icc hx hy ⟨hgx.2.le,hgy.1.le⟩
end
end Astra492900

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace Astra492900
noncomputable section

abbrev Normal : Measure ℝ := gaussianReal 0 1
local instance : NullSingletonClass Normal := nullSingletonClass_gaussianReal one_ne_zero

theorem gaussian_cdf_cont : Continuous (cdf Normal) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (cdf Normal).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [StieltjesFunction.rightLim_eq]
  have h := (cdf Normal).measure_singleton x
  rw [measure_cdf,measure_singleton,eq_comm,ENNReal.ofReal_eq_zero] at h
  exact le_antisymm ((cdf Normal).mono.leftLim_le le_rfl) (by linarith)

theorem gaussian_cdf_strict : StrictMono (cdf Normal) := by
  intro x y hxy
  have hv : volume (Ioc x y) ≠ 0 := by simp [Real.volume_Ioc,not_le.mpr hxy]
  have hn : Normal (Ioc x y) ≠ 0 := fun h => hv (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
  rw [← measure_cdf Normal,StieltjesFunction.measure_Ioc] at hn
  exact sub_pos.mp (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hn))

theorem gaussian_cdf_zero : cdf Normal 0 = 1/2 := by
  have he : Normal.map (fun x : ℝ=> -x)=Normal := by simp [gaussianReal_map_neg]
  have hn := congrArg (fun m : Measure ℝ=> m (Ici 0)) he
  rw [Measure.map_apply measurable_neg measurableSet_Ici] at hn
  change Normal ((fun x : ℝ=> -x) ⁻¹' Ici 0)=Normal (Ici 0) at hn
  have heq : (fun x : ℝ=> -x) ⁻¹' Ici 0 = Iic 0 := by ext x; simp
  rw [heq,←measure_congr (Ioi_ae_eq_Ici (μ:=Normal))] at hn
  have h:=measureReal_add_measureReal_compl (μ:=Normal) (s:=Iic 0) measurableSet_Iic
  rw [compl_Iic,probReal_univ,Measure.real,Measure.real,←hn] at h
  rw [cdf_eq_real,Measure.real]
  linarith

def gF (x : ℝ) := 2*cdf Normal x-1

theorem gF_zero : gF 0=0 := by rw [gF,gaussian_cdf_zero]; norm_num
theorem gF_strict : StrictMono gF := fun _ _ h => by
  dsimp [gF]; linarith [gaussian_cdf_strict h]
theorem gF_cont : Continuous gF := (continuous_const.mul gaussian_cdf_cont).sub continuous_const
theorem gF_top : Tendsto gF atTop (𝓝 1) := by
  convert! ((tendsto_cdf_atTop Normal).const_mul 2).sub_const 1 using 2 <;> norm_num [gF]
theorem gF_lt (x : ℝ) : gF x<1 := by
  have h := gF_strict (lt_add_one x)
  dsimp [gF] at *
  linarith [cdf_le_one Normal (x+1)]
theorem gF_mem {x : ℝ} (hx : 0≤x) : gF x∈Ico (0:ℝ) 1 :=
  ⟨gF_zero ▸ gF_strict.monotone hx,gF_lt _⟩

def cdfSub (x : Ici (0:ℝ)) : Ico (0:ℝ) 1 := ⟨gF x,gF_mem x.2⟩

theorem cdfSub_surj : Function.Surjective cdfSub := by
  intro t
  obtain ⟨b,hb0,hb⟩ := (eventually_ge_atTop (0:ℝ) |>.and (gF_top.eventually (Ioi_mem_nhds t.2.2))).exists
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hb0 gF_cont.continuousOn (show (t:ℝ)∈Icc (gF 0) (gF b) from
    ⟨by rw [gF_zero]; exact t.2.1,le_of_lt hb⟩)
  exact ⟨⟨x,hx.1⟩,Subtype.ext h⟩

def gaussIso : (Ici (0:ℝ)) ≃o (Ico (0:ℝ) 1) :=
  StrictMono.orderIsoOfSurjective cdfSub (fun _ _ h=>gF_strict h) cdfSub_surj

def gQ (t : ℝ) := if ht : t∈Ico (0:ℝ) 1 then (gaussIso.symm ⟨t,ht⟩).1 else 0

theorem gQ_eq {t : ℝ} (ht : t∈Ico (0:ℝ) 1) : gQ t=(gaussIso.symm ⟨t,ht⟩).1 := dif_pos ht
theorem gF_gQ {t : ℝ} (ht : t∈Ico (0:ℝ) 1) : gF (gQ t)=t := by
  rw [gQ_eq ht]; exact congrArg Subtype.val (gaussIso.apply_symm_apply ⟨t,ht⟩)
theorem gQ_gF {x : ℝ} (hx : 0≤x) : gQ (gF x)=x := by
  rw [gQ_eq (gF_mem hx)]; exact congrArg Subtype.val (gaussIso.symm_apply_apply ⟨x,hx⟩)
theorem gQ_meas : Measurable gQ :=
  Measurable.dite (measurable_subtype_coe.comp gaussIso.symm.continuous.measurable) measurable_const measurableSet_Ico
theorem gQ_nn {t : ℝ} (h : t∈Ico (0:ℝ) 1) : 0≤gQ t := gQ_eq h ▸ (gaussIso.symm ⟨t,h⟩).2
theorem gQ_mono : StrictMonoOn gQ (Ico (0:ℝ) 1) := by
  intro s hs t ht h; rw [gQ_eq hs,gQ_eq ht]; exact gaussIso.symm.strictMono h
theorem gQ_zero : gQ 0=0 := by simpa [gF_zero] using gQ_gF (le_refl (0:ℝ))
theorem gQ_pos {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : 0<gQ t := by
  rw [←gQ_zero]; exact gQ_mono (by norm_num) ⟨h.1.le,h.2⟩ h.1
theorem gQ_cont : ContinuousOn gQ (Ico (0:ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert! continuous_subtype_val.comp gaussIso.symm.continuous using 1
  exact funext fun t=>gQ_eq t.2

def halfNormal : Measure ℝ := (2:ℝ≥0∞) • Normal.restrict (Ioi 0)
instance : IsFiniteMeasure halfNormal := by
  constructor
  change (2:ℝ≥0∞)*Normal.restrict (Ioi 0) univ<⊤
  exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)

theorem map_gQ : U.map gQ = halfNormal := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply gQ_meas measurableSet_Iic]
  change volume.restrict (Ico (0:ℝ) 1) (gQ ⁻¹' Iic x) = _
  rw [Measure.restrict_apply (gQ_meas measurableSet_Iic)]
  by_cases hx : 0≤x
  · have eq : gQ ⁻¹' Iic x ∩ Ico (0:ℝ) 1 = Icc 0 (gF x) := by
      ext u
      constructor
      · intro hu
        exact ⟨hu.2.1, (gF_gQ hu.2) ▸ (gF_strict.monotone (show gQ u≤x from hu.1))⟩
      · intro hu
        have hum : u∈Ico (0:ℝ) 1 := ⟨hu.1, hu.2.trans_lt (gF_lt _)⟩
        exact ⟨gF_strict.le_iff_le.mp (by rw [gF_gQ hum]; exact hu.2),hum⟩
    rw [eq,Real.volume_Icc,sub_zero]
    change _ = (2:ℝ≥0∞) * Normal.restrict (Ioi 0) (Iic x)
    rw [Measure.restrict_apply measurableSet_Iic,inter_comm, Ioi_inter_Iic,← measure_cdf Normal,
      StieltjesFunction.measure_Ioc,gaussian_cdf_zero]
    rw [show gF x = 2*(cdf Normal x-1/2) by dsimp [gF]; ring,ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · have h1 : gQ ⁻¹' Iic x ∩ Ico (0:ℝ) 1=∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
      hx ((gQ_nn hu.2).trans (show gQ u≤x from hu.1))
    rw [h1,measure_empty]
    change 0=(2:ℝ≥0∞)*Normal.restrict (Ioi 0) (Iic x)
    rw [Measure.restrict_apply measurableSet_Iic,inter_comm,Ioi_inter_Iic,Ioc_eq_empty_of_le (le_of_not_ge hx)]
    simp

theorem quantile_gaussian : Quantile gQ := by
  refine ⟨gQ_mono.monotoneOn,fun _ h=>gQ_nn h,fun _ h=>gQ_pos h,gQ_cont.mono Ioo_subset_Ico_self,?_⟩
  have h0 : Integrable (fun x : ℝ=>x^2) Normal := (memLp_id_gaussianReal (μ:=0) (v:=1) 2).integrable_sq
  have h1 : Integrable (fun x : ℝ=>x^2) halfNormal := h0.restrict.smul_measure (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
  rw [←map_gQ] at h1
  exact h1.comp_aemeasurable gQ_meas.aemeasurable

end
end Astra492900

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace Astra492900
noncomputable section

instance : NullSingletonClass halfNormal := by
  letI : NullSingletonClass Normal := nullSingletonClass_gaussianReal one_ne_zero
  constructor
  intro x
  change (2:ℝ≥0∞) * Normal.restrict (Ioi 0) {x}=0
  simp

theorem half_ae : ∀ᵐ x ∂halfNormal, 0<x := by
  change ∀ᵐ x ∂(2:ℝ≥0∞) • Normal.restrict (Ioi 0), x∈Ioi (0:ℝ)
  exact Measure.ae_smul_measure (ae_restrict_mem (μ:=Normal) measurableSet_Ioi) _

theorem half_full (a b : ℝ) (ha : 0≤a) (hab : a<b) : halfNormal (Ioo a b)≠0 := by
  change (2:ℝ≥0∞) * (Normal.restrict (Ioi 0) (Ioo a b)) ≠ 0
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (show Ioo a b ⊆ Ioi 0 from fun x hx=>ha.trans_lt hx.1)]
  apply mul_ne_zero (by norm_num)
  intro hn
  have h:=gaussianReal_absolutelyContinuous' 0 (v:=1) one_ne_zero hn
  simpa [Real.volume_Ioo,not_le.mpr hab] using h

theorem physical_law :
    ∃g : ℝ→ℝ, Measurable g ∧ AntitoneOn g (Ioi 0) ∧ (∀t>0,0≤g t) ∧
      halfNormal.map g=halfNormal.map (fun t=>|t-g t|) := by
  obtain ⟨G,hm,ha,hn,he⟩ := antitone_law quantile_gaussian
  let g := G ∘ gF
  have mg : Measurable g := hm.comp gF_cont.measurable
  have fpos {x : ℝ} (hx : 0<x) : 0<gF x := by simpa only [gF_zero] using gF_strict hx
  refine ⟨g,mg,fun x hx y hy hxy=>ha (fpos hx) (fpos hy) (gF_strict.monotone hxy),
    fun x hx=>hn _ (fpos hx),?_⟩
  rw [←map_gQ,Measure.map_map mg gQ_meas,Measure.map_map (g:=fun x:ℝ=>|x-g x|) (measurable_id.sub mg).abs gQ_meas]
  have hc : ∀ᵐ t ∂U, g (gQ t)=G t := by
    filter_upwards [ae_unit] with t ht
    change G (gF (gQ t))=G t
    rw [gF_gQ ⟨ht.1.le,ht.2⟩]
  exact (Measure.map_congr hc).trans (he.trans (Measure.map_congr (by
    filter_upwards [hc] with t ht
    change |gQ t-G t|=|gQ t-g (gQ t)|
    rw [ht])))

theorem tail_from_law {g : ℝ→ℝ} (hm : Measurable g) (hg : StrictAntiOn g (Ioi 0))
    (hEq : halfNormal.map g=halfNormal.map (fun x=>|x-g x|)) (t u v w : ℝ)
    (ht : 0<t) (hu : 0<u) (hv : 0<v) (hw : 0<w) (hu' : g u=t)
    (hv' : v-g v= -t) (hw' : w-g w=t) :
    (Normal (Ioi u)).toReal = (Normal (Ioi v)).toReal-(Normal (Ioi w)).toReal := by
  have hh : StrictMonoOn (fun x=>x-g x) (Ioi 0) := by
    intro x hx y hy hxy
    dsimp; linarith [hg hx hy hxy]
  have hvw : v<w := hh.lt_iff_lt hv hw |>.mp (by change v-g v<w-g w; linarith)
  have eq := congrArg (fun m : Measure ℝ=>m (Iic t)) hEq
  rw [Measure.map_apply hm measurableSet_Iic,Measure.map_apply (f:=fun x:ℝ=>|x-g x|) (measurable_id.sub hm).abs measurableSet_Iic] at eq
  change (2:ℝ≥0∞)*Normal.restrict (Ioi 0) (g ⁻¹' Iic t) =
    2*Normal.restrict (Ioi 0) ((fun x=>|x-g x|) ⁻¹' Iic t) at eq
  rw [Measure.restrict_apply (hm measurableSet_Iic),Measure.restrict_apply (show MeasurableSet ((fun x:ℝ=>|x-g x|) ⁻¹' Iic t) from (measurable_id.sub hm).abs measurableSet_Iic)] at eq
  have hl : g ⁻¹' Iic t ∩ Ioi (0:ℝ)=Ici u := by
    ext x; constructor
    · rintro ⟨hx,hp⟩
      exact (hg.le_iff_ge hp hu).mp (hu' ▸ (show g x≤t from hx))
    · intro hx
      exact ⟨hu' ▸ hg.antitoneOn hu (hu.trans_le hx) hx,hu.trans_le hx⟩
  have hr : (fun x : ℝ=>|x-g x|) ⁻¹' Iic t ∩ Ioi (0:ℝ)=Icc v w := by
    ext x; constructor
    · rintro ⟨hx,hp⟩
      have h := abs_le.mp (show |x-g x|≤t from hx)
      exact ⟨(hh.le_iff_le hv hp).mp (by change v-g v≤x-g x; linarith [h.1]),(hh.le_iff_le hp hw).mp (by change x-g x≤w-g w; linarith [h.2])⟩
    · intro hx
      have hp : 0<x:=hv.trans_le hx.1
      change |x-g x| ≤ t ∧ 0<x
      exact ⟨abs_le.mpr ⟨by linarith [show v-g v≤x-g x from hh.monotoneOn hv hp hx.1],
        by linarith [show x-g x≤w-g w from hh.monotoneOn hp hw hx.2]⟩,hp⟩
  rw [hl,hr] at eq
  have e := congrArg ENNReal.toReal eq
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at e
  letI : NullSingletonClass Normal := nullSingletonClass_gaussianReal one_ne_zero
  rw [←measure_congr (Ioi_ae_eq_Ici (μ:=Normal)),
    ←measure_congr (Ioc_ae_eq_Icc (μ:=Normal))] at e
  have hdiff := measureReal_sdiff (μ:=Normal) (s₁:=Ioi v) (s₂:=Ioi w)
    (Ioi_subset_Ioi hvw.le) measurableSet_Ioi
  rw [show Ioi v \ Ioi w=Ioc v w by ext x; simp] at hdiff
  change (Normal (Ioc v w)).toReal=(Normal (Ioi v)).toReal-(Normal (Ioi w)).toReal at hdiff
  linarith

end
end Astra492900

open Astra492900

theorem OMA.solution : type_of% @OMA.S_mo_492900.main := by
  obtain ⟨g, hm, ha, hn, heq⟩ := physical_law
  obtain ⟨hc, hs, hb⟩ := regular half_ae half_full hm ha hn heq
  exact ⟨g, hc, hs, hb, tail_from_law hm hs heq⟩
