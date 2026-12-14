import OMAStatements.S_arxiv_2211_07974
open MeasureTheory Set OMA.S_arxiv_2211_07974
open scoped ENNReal NNReal
namespace Wells
abbrev X := Fin 1 → ℝ
abbrev I (a b : ℝ) : Set X := {x | x 0 ∈ Set.Ioo a b}
abbrev J (a b : ℝ) : Set X := {x | x 0 ∈ Set.Icc a b}
abbrev B (s r : ℝ) : Set X := {x | |x 0-s| < r}
abbrev A (s r : ℝ) : Set X := {x | r/2 ≤ |x 0-s| ∧ |x 0-s| ≤ r}
def centers : Set ℝ := Set.range fun j : ℕ => (j:ℝ)^2
noncomputable def w : X → ℝ := fun x => min 1 ((Metric.infDist (x 0) centers)^(5/4:ℝ))
noncomputable def weight : X → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)
lemma mi (a b : ℝ) : MeasurableSet (I a b) := measurableSet_Ioo.preimage (measurable_pi_apply 0)
lemma mj (a b : ℝ) : MeasurableSet (J a b) := measurableSet_Icc.preimage (measurable_pi_apply 0)
lemma vi (a b : ℝ) : volume (I a b) = ENNReal.ofReal (b-a) := by
  have he : I a b = Set.univ.pi (fun _ : Fin 1 => Set.Ioo a b) := by ext x; simp [I]
  rw [he, volume_pi_pi]; simp
lemma vj (a b : ℝ) : volume (J a b) = ENNReal.ofReal (b-a) := by
  have he : J a b = Set.univ.pi (fun _ : Fin 1 => Set.Icc a b) := by ext x; simp [J, Pi.le_def]
  rw [he, volume_pi_pi]; simp
lemma jq (a b : ℝ) (h : a < b) : J a b ∈ cubes 0 := by
  refine ⟨fun _ => a, b-a, sub_pos.mpr h, ?_⟩
  ext x; simp [J, Pi.le_def]
lemma qj (Q : Set X) (h : Q ∈ cubes 0) : ∃ a b : ℝ, a < b ∧ Q = J a b := by
  obtain ⟨a,l,hl,rfl⟩ := h
  refine ⟨a 0,a 0+l,by linarith,?_⟩
  ext x; simp [J, Pi.le_def]
lemma w1 (x : X) : w x ≤ 1 := min_le_left ..
lemma loc_le_const {f : X → ℝ≥0∞} (hm : Measurable f) {Z : ℝ≥0∞} (hZ : Z ≠ ⊤) (hf : ∀ x, f x ≤ Z) : locIntegrable volume (cubes 0) f := by
  refine ⟨hm,?_⟩
  intro Q hQ; obtain ⟨a,b,hab,rfl⟩ := qj Q hQ
  calc
    _ ≤ ∫⁻ x in J a b, Z := lintegral_mono hf
    _ < ⊤ := by simp [vj, ENNReal.mul_lt_top hZ.lt_top ENNReal.ofReal_lt_top]
lemma wloc : locIntegrable volume (cubes 0) weight := by
  apply loc_le_const (Z := 1) _ (by simp) (fun x => by simpa [weight] using ENNReal.ofReal_le_ofReal (w1 x))
  apply ENNReal.continuous_ofReal.measurable.comp
  apply Continuous.measurable; apply continuous_const.min
  apply Real.continuous_rpow_const (by norm_num) |>.comp
  exact (Metric.continuous_infDist_pt centers).comp (continuous_apply 0)
def UnitE (f : X → ℝ≥0∞) := energyBound volume (cubes 0) 2 (1/3) weight f 1
def Blocks (f : X → ℝ≥0∞) := ∀ a b : ℝ, a < b → ∀ S : Set X, MeasurableSet S → S ⊆ J a b → ∀ c : ℝ, 0 < c → (∀ x ∈ S, c ≤ w x) → (∫⁻ x in S, f x) ≤ ENNReal.ofReal ((b-a)^(2/3:ℝ)/c^(1/2:ℝ))
lemma blocks {g : X → ℝ≥0∞} (hg : AEMeasurable g volume) (he : UnitE g) : Blocks g := by
  intro a b hab S hm hs c hc hw
  let L := b-a
  have hl : 0 < L := sub_pos.mpr hab
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two hg.restrict (g := fun _ => (1:ℝ≥0∞)) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul, Measure.restrict_apply_univ] at H
  apply H.trans
  have hcauchy : (∫⁻ x in S, g x^2) ≤ volume (J a b)^(1/3:ℝ)/ENNReal.ofReal c := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hc)) (Or.inl ENNReal.ofReal_ne_top)).2
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have H := he (J a b) (jq a b hab)
    rw [one_mul] at H
    simp only [ENNReal.rpow_two, weight] at H
    apply le_trans _ H; apply le_trans _ (lintegral_mono_set hs); apply setLIntegral_mono' hm
    intro x hx; exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hw x hx)) _
  have hz : (0:ℝ) ≤ 1/2 := by norm_num
  apply (mul_le_mul' (ENNReal.rpow_le_rpow hcauchy hz) (ENNReal.rpow_le_rpow (measure_mono hs) hz)).trans_eq
  rw [vj, ENNReal.div_rpow_of_nonneg _ _ hz, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hl, ENNReal.ofReal_rpow_of_pos hc, ENNReal.ofReal_rpow_of_pos hl]
  rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hc _)]
  have he : L^(2/3:ℝ) = L^((1/3:ℝ)*(1/2))*L^(1/2:ℝ) := by rw [← Real.rpow_add hl]; norm_num
  change _ = ENNReal.ofReal (L^(2/3:ℝ)) / _
  rw [he, ENNReal.ofReal_mul (by positivity)]; simp only [div_eq_mul_inv, one_mul]; ac_rfl
lemma ind_sq {S : Set X} (hs : MeasurableSet S) (Z : ℝ≥0∞) {W K : ℝ} (hK : 0 ≤ K) (hw : ∀ x ∈ S, w x ≤ W) (hp : ∀ Q ∈ cubes 0, volume (S ∩ Q) ≤ ENNReal.ofReal K * volume Q^(1/3:ℝ)) :
    energyBound volume (cubes 0) 2 (1/3) weight (S.indicator fun _ => Z) (Z^2 * ENNReal.ofReal (K*W)) := by
  intro Q hQ
  simp only [ENNReal.rpow_two, weight]
  calc _ ≤ ∫⁻ x in Q, S.indicator (fun _ => Z^2*ENNReal.ofReal W) x := by
         apply lintegral_mono; intro x; by_cases hx : x ∈ S
         · simp [hx]; gcongr; exact hw x hx
         · simp [hx]
       _ = (Z^2*ENNReal.ofReal W)*volume (S ∩ Q) := by simp [lintegral_indicator hs, Measure.restrict_apply, hs]
       _ ≤ _ := by rw [ENNReal.ofReal_mul hK]; calc _ ≤ (Z^2*ENNReal.ofReal W)*_ := mul_le_mul_right (hp Q hQ) _
                                                   _ = _ := by ring
lemma interval_pack (a b : ℝ) (hab : a < b) (R : Set X) (hr : R ∈ cubes 0) : volume (J a b ∩ R) ≤ ENNReal.ofReal ((b-a)^(2/3:ℝ)) * volume R^(1/3:ℝ) := by
  obtain ⟨u,v,huv,rfl⟩ := qj R hr
  let t := v-u; let L := b-a
  have ht : 0 < t := sub_pos.mpr huv
  have hl : 0 < L := sub_pos.mpr hab
  apply (le_min (measure_mono Set.inter_subset_right) (measure_mono Set.inter_subset_left)).trans
  rw [vj u v,vj a b,← ENNReal.ofReal_min, ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change min t L ≤ L^(2/3:ℝ)*t^(1/3:ℝ)
  calc min t L = (min t L)^(2/3+1/3:ℝ) := by norm_num
       _ = _ := Real.rpow_add (lt_min ht hl) _ _
       _ ≤ _ := by gcongr <;> simp
lemma sep {i j : ℕ} (h : i < j) : (i:ℝ)^2+1 ≤ (j:ℝ)^2 := by exact_mod_cast (show i^2+1 ≤ j^2 by nlinarith [Nat.mul_self_lt_mul_self h])
lemma near (j : ℕ) {x : ℝ} (hx : |x-(j:ℝ)^2| ≤ 1/2) : Metric.infDist x centers = |x-(j:ℝ)^2| := by
  apply le_antisymm (Metric.infDist_le_dist_of_mem (Set.mem_range_self j)); apply (Metric.le_infDist (Set.range_nonempty _)).2
  rintro _ ⟨k,rfl⟩; change |x-(j:ℝ)^2| ≤ |x-(k:ℝ)^2|; rcases lt_trichotomy k j with h|rfl|h
  · linarith [sep h, abs_le.mp hx, le_abs_self (x-(k:ℝ)^2)]
  · rfl
  · linarith [sep h, abs_le.mp hx, neg_abs_le (x-(k:ℝ)^2)]
lemma count_sq (F : Finset ℕ) {a b : ℝ} (h : ∀ j ∈ F, a ≤ (j:ℝ)^2 ∧ (j:ℝ)^2 ≤ b) : (F.card:ℝ) ≤ (b-a).sqrt+1 := by
  rcases F.eq_empty_or_nonempty with rfl|hJ
  · simp; positivity
  let l := F.min' hJ; let u := F.max' hJ
  have hl : l ∈ F := F.min'_mem _; have hu : u ∈ F := F.max'_mem _
  have hlu : l ≤ u := F.min'_le _ hu
  have hsub : F ⊆ Finset.Icc l u := fun j hj => Finset.mem_Icc.mpr ⟨F.min'_le _ hj,F.le_max' _ hj⟩
  have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
  have hc' : F.card+l ≤ u+1 := by omega
  have hs : ((u:ℝ)-(l:ℝ))^2 ≤ b-a := by
    have hle : (l:ℝ) ≤ u := by exact_mod_cast hlu
    nlinarith [(h _ hl).1,(h _ hu).2,mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (sub_nonneg.mpr hle)]
  have hsq := Real.sqrt_le_sqrt hs; rw [Real.sqrt_sq_eq_abs] at hsq
  have hc'' : (F.card:ℝ)+l ≤ u+1 := by exact_mod_cast hc'
  linarith [le_abs_self ((u:ℝ)-l)]
lemma dyadic_cover {s r : ℝ} (hr : 0 < r) : B s r ⊆ {fun _ => s} ∪ ⋃ i : ℕ, A s (r*(1/2:ℝ)^i) := by
  intro x hx; by_cases he : x 0 = s
  · left; ext j; fin_cases j; exact he
  · right
    have hpos := abs_pos.mpr (sub_ne_zero.mpr he)
    have hsmall := exists_pow_lt_of_lt_one (show 0 < |x 0-s| / r by positivity) (show (1/2:ℝ) < 1 by norm_num)
    let m := Nat.find hsmall
    have hm : (1/2:ℝ)^m < |x 0-s|/r := Nat.find_spec hsmall
    have h0 : m ≠ 0 := by intro h; rw [h,pow_zero] at hm; change |x 0-s| < r at hx; rw [lt_div_iff₀ hr] at hm; linarith
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hpr : ¬ (1/2:ℝ)^i < |x 0-s|/r := Nat.find_min hsmall (show i < m by omega)
    apply Set.mem_iUnion.mpr ⟨i, ?_⟩; rw [hi, pow_succ, lt_div_iff₀ hr] at hm; rw [lt_div_iff₀ hr] at hpr
    constructor <;> linarith
lemma shell {f : X → ℝ≥0∞} (bl : Blocks f) (j : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    (∫⁻ x in A ((j:ℝ)^2) r, f x) ≤ ENNReal.ofReal (4^(2/3:ℝ)*2^(5/8:ℝ) * r^(1/24:ℝ)) := by
  let s := (j:ℝ)^2
  have H := bl (s-2*r) (s+2*r) (by linarith) (A s r) (by unfold A; measurability) (by intro x hx; obtain ⟨h1,h2⟩ := hx; change _ ≤ _ ∧ _ ≤ _; rcases abs_le.mp h2 with ⟨h3,h4⟩; constructor <;> linarith) ((r/2)^(5/4:ℝ)) (by positivity) (by
    intro x hx; rw [w, near j (hx.2.trans hr')]; apply le_min
    · apply Real.rpow_le_one (by positivity) (by linarith) (by norm_num)
    · apply Real.rpow_le_rpow (by positivity) hx.1 (by norm_num))
  apply H.trans_eq; congr 1
  rw [show s+2*r-(s-2*r)=4*r by ring, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le, ← Real.rpow_mul (by positivity), show (5/4:ℝ)*(1/2)=5/8 by norm_num, Real.div_rpow hr.le (by norm_num)]
  have hpow : r^(2/3:ℝ) = r^(1/24:ℝ)*r^(5/8:ℝ) := by rw [← Real.rpow_add hr]; norm_num
  rw [hpow]; field_simp
lemma local_est {f : X → ℝ≥0∞} (bl : Blocks f) (j : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    (∫⁻ x in B ((j:ℝ)^2) r, f x) ≤ ENNReal.ofReal ((4^(2/3:ℝ)*2^(5/8:ℝ)*(1-(1/2:ℝ)^(1/24:ℝ))⁻¹)*r^(1/24:ℝ)) := by
  let s := (j:ℝ)^2; let e : ℝ := 1/24; let K : ℝ := 4^(2/3:ℝ)*2^(5/8:ℝ)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have he : 0 < e := by norm_num [e]
  have hlt : (1/2:ℝ)^e < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) he
  let D := (1-(1/2:ℝ)^e)⁻¹
  have hd : 0 ≤ D := inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
  apply (lintegral_mono_set (dyadic_cover (s := s) hr)).trans; apply (lintegral_union_le _ _ _).trans
  have hz : volume ({fun _ => s} : Set X) = 0 := measure_singleton _
  simp only [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure, zero_add]
  apply (lintegral_iUnion_le _ _).trans
  change _ ≤ ENNReal.ofReal (K*D*r^e)
  rw [ENNReal.ofReal_mul (mul_nonneg hk hd), ENNReal.ofReal_mul hk]
  have rearr : (ENNReal.ofReal K*ENNReal.ofReal D)*ENNReal.ofReal (r^e) = (ENNReal.ofReal K*ENNReal.ofReal (r^e))*ENNReal.ofReal D := by ring
  rw [rearr]; dsimp only [D]
  have summ := hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) _) hlt
  rw [← summ.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) summ.summable, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum; intro i
  apply (shell bl j (mul_pos hr (by positivity)) ((mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))).trans hr')).trans_eq
  change ENNReal.ofReal (K*(r*(1/2:ℝ)^i)^e) = _
  rw [Real.mul_rpow hr.le (by positivity), ENNReal.ofReal_mul hk, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2), mul_comm (i:ℝ) e]; ring
def LocalEst (g : X → ℝ≥0∞) (D : ℝ) := ∀ j : ℕ, ∀ {r : ℝ}, 0 < r → r ≤ 1/2 → (∫⁻ x in B ((j:ℝ)^2) r, g x) ≤ ENNReal.ofReal (D*r^(1/24:ℝ))
lemma card_numeric {L C : ℝ} (hl : 1/8 ≤ L) (hc : C ≤ (L+2).sqrt+1) : C ≤ 64*L^(2/3:ℝ) := by
  have hp : 0 < L := by linarith
  by_cases h1 : L ≤ 1
  · have hb : (L+2).sqrt ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
    have h2 : L ≤ L^(2/3:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_ge hp h1 (by norm_num : (2/3:ℝ) ≤ 1)
    linarith
  · have hb : (L+2).sqrt ≤ 2*L.sqrt := by nlinarith [Real.sq_sqrt (show 0 ≤ L+2 by linarith), Real.sq_sqrt hp.le, Real.sqrt_nonneg L]
    have h2 : L.sqrt ≤ L^(2/3:ℝ) := by rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le <;> linarith
    have h3 : 1 ≤ L^(2/3:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
lemma unions_bound (f : X → ℝ≥0∞) (s : ℕ → Set X) (F : Finset ℕ) (T : ℝ≥0∞) (h : ∀ i, (∫⁻ x in s i, f x) ≤ T) :
    (∫⁻ x in ⋃ i ∈ F, s i, f x) ≤ (F.card:ℝ≥0∞)*T := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert i F hi ih =>
    simp only [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    apply (lintegral_union_le _ _ _).trans; simpa [add_comm] using add_le_add (h i) ih
lemma quarter {z : ℝ} (hz : 1/4 ≤ z) : 1/16 ≤ z^(5/4:ℝ) := by
  calc (1/16:ℝ) = (1/4:ℝ)^(2:ℝ) := by norm_num
       _ ≤ (1/4:ℝ)^(5/4:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
       _ ≤ _ := Real.rpow_le_rpow (by norm_num) hz (by norm_num)
lemma long_interval {f : X → ℝ≥0∞} (bl : Blocks f) {D : ℝ} (hD : 0 < D) (loc : LocalEst f D) {a b : ℝ} (h : 1/8 ≤ b-a) :
    (∫⁻ x in J a b, f x) ≤ ENNReal.ofReal ((16+64*D) * (b-a)^(2/3:ℝ)) := by
  classical
  have hl : 0 < b-a := by linarith
  let F := (Finset.range (⌈|b|+2⌉₊ + 1)).filter fun j : ℕ => a-1 ≤ (j:ℝ)^2 ∧ (j:ℝ)^2 ≤ b+1
  let U := ⋃ j ∈ F, B ((j:ℝ)^2) (1/4)
  have hU : MeasurableSet U := by unfold U B; measurability
  have back : ∀ x ∈ J a b \ U, (1/16:ℝ) ≤ w x := by
    intro x hx
    have hd : 1/4 ≤ Metric.infDist (x 0) centers := by
      apply (Metric.le_infDist (Set.range_nonempty _)).2; rintro _ ⟨j,rfl⟩
      rw [Real.dist_eq]; by_contra! hlt; have hn := abs_lt.mp hlt
      have hj : j ∈ F := by
        apply Finset.mem_filter.mpr; have hj' : (j:ℝ)^2 < b+1 := by linarith [hx.1.2]
        constructor
        · apply Finset.mem_range.mpr
          have hh : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast (show j ≤ j^2 by cases j <;> simp; nlinarith)
          have := Nat.le_ceil (|b|+2); exact_mod_cast (show (j:ℝ) < (⌈|b|+2⌉₊ : ℝ)+1 by linarith [le_abs_self b])
        · exact ⟨by linarith [hx.1.1], hj'.le⟩
      exact hx.2 (Set.mem_iUnion₂.mpr ⟨j,hj,hlt⟩)
    rw [w]; exact le_min (by norm_num) (quarter hd)
  have backBound := bl a b (by linarith) _ ((mj a b).diff hU) Set.sdiff_subset (1/16) (by norm_num) back
  have card := count_sq F (a := a-1) (b := b+1) (fun j hj => (Finset.mem_filter.mp hj).2)
  rw [show b+1-(a-1)=b-a+2 by ring] at card
  have hcard := card_numeric h card
  have inner : (∫⁻ x in U, f x) ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal D := by
    apply unions_bound; intro j; apply (loc j (r := 1/4) (by norm_num) (by norm_num)).trans
    apply ENNReal.ofReal_le_ofReal; exact mul_le_of_le_one_right hD.le (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num))
  apply (lintegral_mono_set (show J a b ⊆ (J a b \ U) ∪ U by intro x hx; by_cases hx' : x ∈ U <;> simp [hx,hx'])).trans
  apply (lintegral_union_le _ _ _).trans; apply (add_le_add backBound inner).trans
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (1/16:ℝ)^(1/2:ℝ) = 1/4 by rw [← Real.sqrt_eq_rpow]; norm_num]
  nlinarith [mul_le_mul_of_nonneg_right hcard hD.le, Real.rpow_nonneg hl.le (2/3)]
lemma short_interval {f : X → ℝ≥0∞} (bl : Blocks f) {D : ℝ} (hD : 0 < D) (loc : LocalEst f D) {a b : ℝ} (hab : a < b) (h : b-a ≤ 1/8) :
    ∃ W : ℝ, 0 < W ∧ (∀ x ∈ J a b, w x ≤ W) ∧ (∫⁻ x in J a b, f x) ≤ ENNReal.ofReal ((16+64*D) * (b-a)^(2/3:ℝ)/W^(1/2:ℝ)) := by
  let L := b-a; have hl : 0 < L := sub_pos.mpr hab
  let d := Metric.infDist a centers
  by_cases hd : d < 2*L
  · obtain ⟨s,⟨j,rfl⟩,hj⟩ := (Metric.infDist_lt_iff (Set.range_nonempty _)).mp hd
    rw [Real.dist_eq] at hj
    have hs : J a b ⊆ B ((j:ℝ)^2) (3*L) := by
      intro x hx; have hh := abs_lt.mp hj
      change |x 0 - _| < _; apply abs_lt.mpr; constructor <;> dsimp [L] at * <;> linarith [hx.1,hx.2]
    refine ⟨(3*L)^(5/4:ℝ), by positivity, ?_, ?_⟩
    · intro x hx; rw [w]; apply (min_le_right ..).trans
      apply Real.rpow_le_rpow Metric.infDist_nonneg _ (by norm_num)
      exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self j)).trans (hs hx).le
    · apply (lintegral_mono_set hs).trans; apply (loc j (r := 3*L) (by positivity) (by dsimp [L]; linarith)).trans
      apply ENNReal.ofReal_le_ofReal; apply (le_div_iff₀ (by positivity)).2
      rw [← Real.rpow_mul (by positivity), mul_assoc, ← Real.rpow_add (by positivity), show (1/24+(5/4)*(1/2):ℝ)=2/3 by norm_num, Real.mul_rpow (by norm_num) hl.le]
      have h3 : (3:ℝ)^(2/3:ℝ) ≤ 3 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (2/3:ℝ) ≤ 1)
      change _ ≤ (16+64*D)*L^ (2/3:ℝ)
      rw [← mul_assoc]; gcongr; nlinarith [mul_le_mul_of_nonneg_left h3 hD.le]
  · let c := min 1 ((d/2)^(5/4:ℝ))
    have dp : 0 < d := by linarith
    have cp : 0 < c := lt_min (by norm_num) (by positivity)
    have bounds (x : X) (hx : x ∈ J a b) : c ≤ w x ∧ w x ≤ 16*c := by
      have hdist := Metric.infDist_le_infDist_add_dist (x := a) (y := x 0) (s := centers)
      have hdist' := Metric.infDist_le_infDist_add_dist (x := x 0) (y := a) (s := centers)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1)] at hdist; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hdist'
      change d ≤ _ at hdist; change _ ≤ d + _ at hdist'
      have lo : d/2 ≤ Metric.infDist (x 0) centers := by dsimp [L] at hd; linarith [hx.2]
      have up : Metric.infDist (x 0) centers ≤ 4*(d/2) := by dsimp [L] at hd; linarith [hx.2]
      rw [w]; refine ⟨min_le_min_left _ (Real.rpow_le_rpow (by positivity) lo (by norm_num)), ?_⟩
      dsimp [c]; rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]; apply le_min
      · exact (min_le_left ..).trans (by norm_num)
      · apply (min_le_right ..).trans ((Real.rpow_le_rpow Metric.infDist_nonneg up (by norm_num : 0 ≤ (5/4:ℝ))).trans _)
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr; calc (4:ℝ)^(5/4:ℝ) ≤ 4^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                     _ = _ := by norm_num
    refine ⟨16*c, by positivity, fun x hx => (bounds x hx).2, ?_⟩
    apply (bl a b hab _ (mj a b) (fun _ hx => hx) c cp fun x hx => (bounds x hx).1).trans
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num) cp.le, show (16:ℝ)^(1/2:ℝ)=4 by rw [← Real.sqrt_eq_rpow]; norm_num]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hp := Real.rpow_pos_of_pos (sub_pos.mpr hab) (2/3); have hp' := Real.rpow_pos_of_pos cp (1/2)
    nlinarith only [mul_pos hp hp', mul_pos hD (mul_pos hp hp')]
lemma end_arith {C L W : ℝ} (hl : 0 < L) (hw : 0 < W) : C*L^(2/3:ℝ)/W^(1/2:ℝ) * (L⁻¹*(L^(1/3:ℝ)*W^(1/2:ℝ))) = C := by
  have he : L^(2/3:ℝ)*L^(1/3:ℝ)=L := by rw [← Real.rpow_add hl]; norm_num
  field_simp; linear_combination C*he
lemma tests : testing volume (cubes 0) 2 (1/3) weight := by
  let D : ℝ := 4^(2/3:ℝ)*2^(5/8:ℝ)*(1-(1/2:ℝ)^(1/24:ℝ))⁻¹
  have hhpos : 0 < 1-(1/2:ℝ)^(1/24:ℝ) := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  have hD : 0 < D := by dsimp [D]; positivity
  let C : ℝ := 16+64*D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Real.toNNReal (C^2),?_⟩
  intro Q hQ f hf _ hE
  obtain ⟨a,b,hab,rfl⟩ := qj Q hQ
  let L := b-a
  have hL : 0 < L := sub_pos.mpr hab
  have bl := blocks hf.1.aemeasurable hE
  have loc : LocalEst f D := fun j _ hr hr' => local_est bl j hr hr'
  have hex : ∃ W : ℝ, 0 < W ∧ (∀ x ∈ J a b, w x ≤ W) ∧ (∫⁻ x in J a b, f x) ≤ ENNReal.ofReal (C*L^(2/3:ℝ)/W^(1/2:ℝ)) := by
    rcases le_total (1/8) L with h|h
    · refine ⟨1,one_pos,fun x _ => w1 x,?_⟩
      simpa only [Real.one_rpow,div_one] using long_interval bl hD loc h
    · exact short_interval bl hD loc hab h
  obtain ⟨W,hW,hup,hint⟩ := hex
  let Z := avg volume (J a b) f
  have hZ : Z ≤ ENNReal.ofReal ((C*L^(2/3:ℝ)/W^(1/2:ℝ))*L⁻¹) := by
    unfold Z avg; rw [vj, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hL, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' hint le_rfl
  have K : L^(2/3:ℝ)*W = (L^(1/3:ℝ)*W^(1/2:ℝ))^2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_mul_natCast hW.le]; norm_num
  have coef : Z^2 * ENNReal.ofReal (L^(2/3:ℝ)*W) ≤ ENNReal.ofReal (C^2) := by
    apply (mul_le_mul' (pow_le_pow_left' hZ 2) (le_refl (ENNReal.ofReal (L^(2/3:ℝ)*W)))).trans_eq
    rw [K, ENNReal.ofReal_pow (by positivity), ← mul_pow, ← ENNReal.ofReal_mul (by positivity), mul_assoc, end_arith hL hW, ENNReal.ofReal_pow hC.le]
  intro R hR
  apply (ind_sq (mj a b) Z (by positivity : 0 ≤ L^(2/3:ℝ)) hup (interval_pack a b hab) R hR).trans
  exact mul_le_mul' coef le_rfl
abbrev E (N : ℕ) (e : ℝ) := ⋃ j ∈ Finset.range N, I ((j:ℝ)^2) ((j:ℝ)^2+e)
abbrev V (N : ℕ) := ⋃ j ∈ Finset.range N, I ((j:ℝ)^2+1/4) ((j:ℝ)^2+1/2)
lemma volV (N : ℕ) : volume (V N) = ENNReal.ofReal (N/4:ℝ) := by
  have hdis : (Finset.range N : Set ℕ).PairwiseDisjoint (fun j => I ((j:ℝ)^2+1/4) ((j:ℝ)^2+1/2)) := by
    intro i hi j hj hij; apply Set.disjoint_left.mpr; rintro x ⟨hx1,hx2⟩ ⟨hx3,hx4⟩
    rcases lt_or_gt_of_ne hij with hl|hl <;> linarith [sep hl]
  unfold V; rw [measure_biUnion_finset hdis (by intro i hi; apply mi)]
  simp only [vi, add_sub_add_left_eq_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show (1/2-1/4:ℝ)=1/4 by norm_num, show (N/4:ℝ)=(N:ℝ)*(1/4) by ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
lemma rep_measure (N : ℕ) {e a b : ℝ} (he : 0 ≤ e) : volume (E N e ∩ J a b) ≤ ENNReal.ofReal (min (N:ℝ) ((b-a+e).sqrt+1) * e) := by
  classical
  let F : Finset ℕ := (Finset.range N).filter fun j : ℕ => a-e ≤ (j:ℝ)^2 ∧ (j:ℝ)^2 ≤ b
  have hs : (E N e ∩ J a b) ⊆ ⋃ j ∈ F, I ((j:ℝ)^2) ((j:ℝ)^2+e) := by
    intro x hx; obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hx.1
    refine Set.mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,hxj⟩
    rcases hx.2 with ⟨h1,h2⟩; rcases hxj with ⟨h3,h4⟩; constructor <;> linarith
  apply (measure_mono hs).trans; apply (measure_biUnion_finset_le _ _).trans
  simp only [vi, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul]
  have hc := count_sq F (a := a-e) (b := b) (fun j hj => (Finset.mem_filter.mp hj).2)
  rw [show b-(a-e)=b-a+e by ring] at hc
  have hn : F.card ≤ N := (Finset.card_filter_le ..).trans_eq (Finset.card_range N)
  rw [ENNReal.ofReal_mul' he]; apply mul_le_mul_left; rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (le_min (by exact_mod_cast hn) hc)
lemma large_pack {k t : ℝ} (hk : 1 ≤ k) (ht : 1 ≤ t) : min (k^12) ((t+k⁻¹^4).sqrt+1)*k⁻¹^4 ≤ 3*t^(1/3:ℝ) := by
  have hp : 0 < k := by linarith
  have ht' : 0 < t := by linarith
  have hpow : k⁻¹^4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk)
  have h0 : 1 ≤ t.sqrt := Real.one_le_sqrt.mpr ht
  have h1 : (t+k⁻¹^4).sqrt ≤ 2*t.sqrt := by nlinarith [Real.sq_sqrt ht'.le, Real.sq_sqrt (show 0 ≤ t+k⁻¹^4 by positivity), Real.sqrt_nonneg (t+k⁻¹^4)]
  by_cases h : t ≤ k^24
  · have hr : t^(1/6:ℝ) ≤ k^4 := by
      calc _ ≤ (k^24)^(1/6:ℝ) := by gcongr
           _ = _ := by rw [← Real.rpow_natCast_mul hp.le]; norm_num
    have ht_eq : t.sqrt = t^(1/3:ℝ)*t^(1/6:ℝ) := by rw [← Real.rpow_add ht']; norm_num [Real.sqrt_eq_rpow]
    calc _ ≤ (3*t.sqrt)*k⁻¹^4 := by gcongr; exact (min_le_right ..).trans (by linarith)
         _ ≤ _ := by rw [ht_eq, inv_pow, mul_inv_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg ht'.le (1/3))]
  · have hr : k^8 ≤ t^(1/3:ℝ) := by
      calc k^8 = (k^24)^(1/3:ℝ) := by rw [← Real.rpow_natCast_mul hp.le]; norm_num
           _ ≤ _ := by gcongr; linarith
    calc _ ≤ k^12*k⁻¹^4 := by gcongr; apply min_le_left
         _ = k^8 := by field_simp
         _ ≤ _ := by linarith [Real.rpow_nonneg ht'.le (1/3)]
lemma pack (k : ℕ) (hk : 1 ≤ k) (Q : Set X) (hQ : Q ∈ cubes 0) : volume (E (k^12) ((k:ℝ)⁻¹^4) ∩ Q) ≤ ENNReal.ofReal 3 * volume Q ^ (1/3:ℝ) := by
  obtain ⟨a,b,hab,rfl⟩ := qj Q hQ
  let L := b-a; have hp : 0 < L := sub_pos.mpr hab
  rw [vj, ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_mul (by norm_num)]
  by_cases h : 1 ≤ L
  · apply (rep_measure _ (by positivity)).trans; apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_pow]; exact large_pack (by exact_mod_cast hk) h
  · apply (measure_mono Set.inter_subset_right).trans; rw [vj]; apply ENNReal.ofReal_le_ofReal
    have HH : L ≤ L^(1/3:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_ge hp (by linarith : L ≤ 1) (by norm_num : (1/3:ℝ) ≤ 1)
    change L ≤ _; linarith
lemma avg_lower {a b : ℝ} (hab : a < b) {f : X → ℝ≥0∞} {S : Set X} (hm : MeasurableSet S) (hs : S ⊆ J a b) {Z : ℝ≥0∞} (hf : ∀ y ∈ S, Z ≤ f y) (x : X) (hx : x ∈ J a b) : Z * volume S / ENNReal.ofReal (b-a) ≤ maximal volume (cubes 0) f x := by
  apply le_trans _ (le_iSup (fun R : {R : Set X // R ∈ cubes 0 ∧ x ∈ R} => avg volume R.val f) ⟨J a b,jq a b hab,hx⟩)
  unfold avg; rw [vj]; simp only [div_eq_mul_inv]; apply mul_le_mul_left
  calc Z * volume S = ∫⁻ y in J a b, S.indicator (fun _ => Z) y := by rw [lintegral_indicator hm]; simp [Measure.restrict_apply, hm, Set.inter_eq_left.mpr hs]
       _ ≤ _ := by
         apply lintegral_mono; intro y; by_cases hy : y ∈ S
         · simpa [hy] using hf y hy
         · simp [hy]
lemma low (N : ℕ) {e : ℝ} (h1 : e ≤ 1) (Z : ℝ≥0∞) (x : X) (hx : x ∈ V N) :
    1/16 ≤ w x ∧ Z * ENNReal.ofReal e ≤ maximal volume (cubes 0) ((E N e).indicator (fun _ => Z)) x := by
  obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hx
  let s := (j:ℝ)^2
  obtain ⟨ha,hb⟩ : s+1/4 < x 0 ∧ x 0 < s+1/2 := hxj
  have hh : 0 < x 0-s := by linarith
  constructor
  · rw [w, near j (by change |x 0-s| ≤ 1/2; rw [abs_of_pos hh]; linarith)]
    apply le_min (by norm_num); apply quarter; change _ ≤ |x 0-s|; rw [abs_of_pos hh]; linarith
  · let f := (E N e).indicator (fun _ => Z)
    have H := avg_lower (a := s) (b := s+1) (by linarith) (f := f) (Z := Z) (S := I s (s+e)) (mi _ _) (by intro y hy; exact ⟨by linarith [hy.1],by linarith [hy.2]⟩) (by intro y hy; have hj' : y ∈ E N e := Set.mem_iUnion₂.mpr ⟨j,hj,hy⟩; simp [f,hj']) x ⟨by linarith,by linarith⟩
    simpa [vi] using H
set_option maxHeartbeats 2000000 in
lemma nonbound : ¬ bounded volume (cubes 0) 2 (1/3) weight := by
  classical
  rintro ⟨C,h⟩; obtain ⟨k,hk⟩ := exists_nat_gt (256*(C:ℝ)+1)
  have hk' : 1 ≤ (k:ℝ) := by linarith [C.property]
  have hk0 : 0 < (k:ℝ) := by linarith
  let N := k^12; let e := (k:ℝ)⁻¹^4
  let z : ℝ := (k:ℝ)^(5/2:ℝ)/2
  let Z := ENNReal.ofReal z
  have ep : 0 < e := by dsimp [e]; positivity
  have zp : 0 < z := by dsimp [z]; positivity
  have e1 : e ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk')
  let f := (E N e).indicator (fun _ => Z)
  have me : MeasurableSet (E N e) := by unfold E I; measurability
  have uw : ∀ x ∈ E N e, w x ≤ (k:ℝ)⁻¹^5 := by
    intro x hx; obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hx
    rw [w]; apply (min_le_right ..).trans
    have hd : Metric.infDist (x 0) centers ≤ e := by
      apply (Metric.infDist_le_dist_of_mem (Set.mem_range_self j)).trans; rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxj.1)]; linarith [hxj.2]
    apply (Real.rpow_le_rpow Metric.infDist_nonneg hd (by norm_num : 0 ≤ (5/4:ℝ))).trans_eq
    dsimp [e]; rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  have zsq : z^2 = (k:ℝ)^5/4 := by
    dsimp [z]; rw [div_pow, ← Real.rpow_mul_natCast hk0.le]; norm_num
  have inb : UnitE f := by
    intro Q hQ
    apply (ind_sq me Z (by norm_num : (0:ℝ) ≤ 3) uw (pack k (by exact_mod_cast hk')) Q hQ).trans
    refine mul_le_mul' ?_ le_rfl
    change (ENNReal.ofReal z)^2 * ENNReal.ofReal (3*(k:ℝ)⁻¹^5) ≤ 1
    rw [← ENNReal.ofReal_pow zp.le, ← ENNReal.ofReal_mul (sq_nonneg _), zsq]
    rw [show (k:ℝ)^5/4*(3*(k:ℝ)⁻¹^5) = 3/4 by field_simp]
    simpa using ENNReal.ofReal_le_ofReal (show (3/4:ℝ) ≤ 1 by norm_num)
  have fl : locIntegrable volume (cubes 0) f := by
    apply loc_le_const (measurable_const.indicator me) (Z := Z) ENNReal.ofReal_ne_top
    intro x; by_cases hx : x ∈ E N e <;> simp [hx]
  have hn : (N:ℝ) = (k:ℝ)^12 := by simp [N]
  have mn : 0 < (N:ℝ)^2 := by rw [hn]; positivity
  let Q := J 0 ((N:ℝ)^2)
  have hs : V N ⊆ Q := by
    intro x hx; obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hx
    have hS := sep (Finset.mem_range.mp hj)
    exact ⟨by linarith [hxj.1,sq_nonneg (j:ℝ)], by linarith [hxj.2]⟩
  have mV : MeasurableSet (V N) := by unfold V I; measurability
  have vl : volume Q ^ (1/3:ℝ) = ENNReal.ofReal ((k:ℝ)^8) := by
    dsimp only [Q]; rw [vj,sub_zero,ENNReal.ofReal_rpow_of_pos mn,hn, ← pow_mul, ← Real.rpow_natCast_mul hk0.le]; norm_num
  have HH : ENNReal.ofReal ((z*e)^2*(1/16)) * ENNReal.ofReal (N/4:ℝ) ≤ (C:ℝ≥0∞) * ENNReal.ofReal ((k:ℝ)^8) := by
    calc _ = ∫⁻ x in V N, ENNReal.ofReal ((z*e)^2*(1/16)) := by rw [lintegral_const,Measure.restrict_apply_univ,volV]
         _ ≤ ∫⁻ x in V N, (maximal volume (cubes 0) f x)^2*weight x := by
           apply setLIntegral_mono' mV; intro x hx; obtain ⟨hw,hf⟩ := low N e1 Z x hx
           rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul zp.le]
           exact mul_le_mul' (pow_le_pow_left' hf 2) (ENNReal.ofReal_le_ofReal hw)
         _ ≤ ∫⁻ x in Q, (maximal volume (cubes 0) f x)^2*weight x := lintegral_mono_set hs
         _ ≤ _ := by rw [← vl]; simpa only [ENNReal.rpow_two] using h f fl inb Q (jq _ _ mn)
  have co : (C:ℝ≥0∞) = ENNReal.ofReal (C:ℝ) := by simp
  have HR : (z*e)^2*(1/16)*(N/4:ℝ) ≤ (C:ℝ)*(k:ℝ)^8 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    simpa only [ENNReal.ofReal_mul (show 0 ≤ (C:ℝ) from C.property), co, ENNReal.ofReal_mul (show 0 ≤ (z*e)^2*(1/16) by positivity)] using HH
  rw [hn, mul_pow, zsq] at HR
  have eqa : ((k:ℝ)^5/4*e^2)*(1/16)*((k:ℝ)^12/4) = (k:ℝ)^9/256 := by dsimp [e]; field_simp; ring
  rw [eqa] at HR
  nlinarith only [HR, mul_pos (pow_pos hk0 8) (sub_pos.mpr (show 256*(C:ℝ) < (k:ℝ) by linarith))]
end Wells

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2211_07974.main) := by
  intro h
  exact Wells.nonbound (h 0 2 (1/3) Wells.weight (by norm_num) (by norm_num) (by norm_num) Wells.wloc Wells.tests)