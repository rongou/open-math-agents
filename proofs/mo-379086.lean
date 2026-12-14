import OMAStatements.S_mo_379086

open OMA.S_mo_379086 OMA.S_mo_379086.DieStopped OMA.S_mo_379086.DieStream
open OMA.S_mo_379086.DieAnswer OMA.S_mo_379086.DieDriftLaw OMA.S_mo_379086.DieFinite
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology BigOperators

namespace RollGame

noncomputable section

variable {n : ℕ}

instance atomProbability [NeZero n] : IsProbabilityMeasure (atom n) where
  measure_univ := by
    have hc : Measure.count (Set.univ : Set (Fin n)) = (n : ℝ≥0∞) := by
      simp [Measure.count_univ, ENat.card_eq_coe_fintype_card]
    rw [atom, Measure.smul_apply, hc, smul_eq_mul, ENNReal.inv_mul_cancel]
    · exact_mod_cast NeZero.ne n
    · exact ENNReal.natCast_ne_top n

instance lawProbability [NeZero n] : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

lemma prefix_meas (N : ℕ) : Measurable (initialWord (n := n) N) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma prefix_mass [NeZero n] (N : ℕ) (w : Word n N) :
    Measure.map (initialWord N) (law n) {w} = ((n : ℝ≥0∞)⁻¹)^N := by
  classical
  rw [Measure.map_apply (prefix_meas N) (measurableSet_singleton _)]
  let t (i : ℕ) : Set (Fin n) := if h : i < N then {w ⟨i, h⟩} else Set.univ
  have he : initialWord N ⁻¹' {w} = (↑(Finset.range N) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro h i hi
      simpa [initialWord, t, hi] using congrFun h (⟨i, hi⟩ : Fin N)
    · intro h
      funext i
      simpa [initialWord, t, i.isLt] using h i i.isLt
  rw [he, law, Measure.infinitePi_pi (fun _ : ℕ => atom n) (s := Finset.range N)
    (t := t) (fun i hi => by simpa [t, Finset.mem_range.mp hi] using
      measurableSet_singleton (w ⟨i, Finset.mem_range.mp hi⟩))]
  simp only [atom, Measure.smul_apply, smul_eq_mul]
  calc
    _ = ∏ _i ∈ Finset.range N, (n : ℝ≥0∞)⁻¹ := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [t, Finset.mem_range.mp hi]
    _ = _ := by simp

lemma prefix_integrable [NeZero n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (N : ℕ) (f : Word n N → E) : Integrable (fun ω => f (initialWord N ω)) (law n) := by
  classical
  apply Integrable.of_bound ((Measurable.stronglyMeasurable
    (measurable_of_finite f |>.comp (prefix_meas N))).aestronglyMeasurable)
    (∑ w, ‖f w‖)
  exact ae_of_all _ fun ω => Finset.single_le_sum (fun w _ => norm_nonneg (f w)) (Finset.mem_univ _)

lemma prefix_integral [NeZero n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] [CompleteSpace E]
    (N : ℕ) (f : Word n N → E) :
    (∫ ω, f (initialWord N ω) ∂law n) = ((n : ℝ)⁻¹)^N • ∑ w, f w := by
  classical
  have h := (prefix_meas (n := n) N).aemeasurable (μ := law n)
  rw [← integral_map h (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype, Finset.smul_sum]
  · simp [Measure.real_def, prefix_mass, ENNReal.toReal_pow, ENNReal.toReal_inv]
  · exact (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable h).2
      (prefix_integrable N f)

def appendRoll {N : ℕ} (w : Word n N) (x : Fin n) : Word n (N+1) :=
  Fin.lastCases x w

@[simp] lemma append_cast {N : ℕ} (w : Word n N) (x : Fin n) (i : Fin N) :
    appendRoll w x i.castSucc = w i := Fin.lastCases_castSucc ..

@[simp] lemma append_last {N : ℕ} (w : Word n N) (x : Fin n) :
    appendRoll w x (Fin.last N) = x := Fin.lastCases_last ..

lemma prefix_append (N : ℕ) (ω : ℕ → Fin n) :
    initialWord (N+1) ω = appendRoll (initialWord N ω) (ω N) := by
  funext i
  cases i using Fin.lastCases <;> simp [initialWord]

def appendEquiv (N : ℕ) : Word n N × Fin n ≃ Word n (N+1) where
  toFun p := appendRoll p.1 p.2
  invFun w := (fun i => w i.castSucc, w (Fin.last N))
  left_inv p := by simp
  right_inv w := by funext i; cases i using Fin.lastCases <;> simp

lemma average_step [NeZero n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] [CompleteSpace E]
    (N : ℕ) (f : Word n N → Fin n → E) :
    (∫ ω, f (initialWord N ω) (ω N) ∂law n) =
      ∫ ω, (n : ℝ)⁻¹ • ∑ x, f (initialWord N ω) x ∂law n := by
  classical
  let g (w : Word n (N+1)) := f (fun i => w i.castSucc) (w (Fin.last N))
  change (∫ ω, g (initialWord (N+1) ω) ∂law n) = _
  rw [prefix_integral (N+1) g, prefix_integral N (fun w => (n : ℝ)⁻¹ • ∑ x, f w x),
    pow_succ, mul_smul, ← Finset.smul_sum]
  congr 1
  rw [← Equiv.sum_comp (appendEquiv (n := n) N) g, Fintype.sum_prod_type]
  simp [g, appendEquiv]

def queue (k s N : ℕ) (ω : ℕ → Fin n) : ℕ :=
  remaining k N s (initialWord N ω)

lemma remaining_append (k : ℕ) (N s : ℕ) (w : Word n N) (x : Fin n) :
    remaining k (N+1) s (appendRoll w x) =
      move k (remaining k N s w) (x.val+1) := by
  induction N generalizing s with
  | zero =>
    simp only [remaining, show (0 : Fin 1) = Fin.last 0 from rfl, append_last]
  | succ N ih =>
    have htail : Fin.tail (appendRoll w x) = appendRoll (Fin.tail w) x := by
      funext i
      cases i using Fin.lastCases
      · simp [Fin.tail, Fin.succ_last]
      · simp only [Fin.tail, Fin.succ_castSucc, append_cast]
    have hhead : appendRoll w x 0 = w 0 := append_cast w x 0
    rw [remaining, remaining, htail, hhead]
    exact ih ..

lemma pay_append (k : ℕ) (p : ℕ → ℝ) (N s : ℕ) (w : Word n N) (x : Fin n) :
    pathPay k p (N+1) s (appendRoll w x) = pathPay k p N s w +
      alive (remaining k N s w) * p (x.val+1) := by
  induction N generalizing s with
  | zero =>
    simp only [pathPay, remaining, show (0 : Fin 1) = Fin.last 0 from rfl, append_last, add_zero, zero_add]
  | succ N ih =>
    have htail : Fin.tail (appendRoll w x) = appendRoll (Fin.tail w) x := by
      funext i
      cases i using Fin.lastCases
      · simp [Fin.tail, Fin.succ_last]
      · simp only [Fin.tail, Fin.succ_castSucc, append_cast]
    have hhead : appendRoll w x 0 = w 0 := append_cast w x 0
    change alive s * p ((appendRoll w x 0).val+1) +
        pathPay k p (N+1) (move k s ((appendRoll w x 0).val+1)) (Fin.tail (appendRoll w x)) =
      (alive s * p ((w 0).val+1) + pathPay k p N (move k s ((w 0).val+1)) (Fin.tail w)) + _
    rw [remaining, htail, hhead, ih, add_assoc]

@[simp] lemma queue_zero (k s : ℕ) (ω : ℕ → Fin n) : queue k s 0 ω = s := rfl

lemma queue_succ (k s N : ℕ) (ω : ℕ → Fin n) :
    queue k s (N+1) ω = move k (queue k s N ω) ((ω N).val+1) := by
  simp only [queue, prefix_append, remaining_append]

lemma pay_succ (k : ℕ) (p : ℕ → ℝ) (s N : ℕ) (ω : ℕ → Fin n) :
    pay k p (N+1) s ω = pay k p N s ω + alive (queue k s N ω) * p ((ω N).val+1) := by
  simp only [pay, queue, prefix_append, pay_append]

lemma queue_absorb (k s : ℕ) (ω : ℕ → Fin n) {N M : ℕ}
    (hNM : N ≤ M) (hN : queue k s N ω = 0) : queue k s M ω = 0 := by
  induction M, hNM using Nat.le_induction with
  | base => exact hN
  | succ M h ih => rw [queue_succ, ih, move]

lemma term_meas (k s : ℕ) : MeasurableSet (terminates (n := n) k s) := by
  apply MeasurableSet.iUnion
  intro N
  exact ((measurable_of_finite (remaining k N s)).comp (prefix_meas N))
    (measurableSet_singleton 0)

lemma term_iff (k s : ℕ) (ω : ℕ → Fin n) :
    ω ∈ terminates k s ↔ ∃ N, queue k s N ω = 0 := by
  simp [terminates, emptyAt, queue]

lemma queue_before_after (k s : ℕ) (ω : ℕ → Fin n)
    (h : ∃ N, queue k s N ω = 0) (N : ℕ) :
    queue k s N ω = 0 ↔ Nat.find h ≤ N :=
  ⟨fun hz => Nat.find_min' h hz, fun hle => queue_absorb k s ω hle (Nat.find_spec h)⟩

lemma pay_range (k : ℕ) (p : ℕ → ℝ) (s N : ℕ) (ω : ℕ → Fin n) :
    pay k p N s ω = ∑ i ∈ Finset.range N, alive (queue k s i ω) * p ((ω i).val+1) := by
  induction N with
  | zero => simp [pay, pathPay]
  | succ N ih => rw [pay_succ, ih, Finset.sum_range_succ]

lemma count_eq_min (k s : ℕ) (ω : ℕ → Fin n)
    (h : ∃ N, queue k s N ω = 0) (N : ℕ) :
    pay k (fun _ => 1) N s ω = (min N (Nat.find h) : ℕ) := by
  induction N with
  | zero => simp [pay, pathPay]
  | succ N ih =>
    rw [pay_succ, ih]
    by_cases hN : Nat.find h ≤ N
    · simp [alive, (queue_before_after k s ω h N).2 hN,
        min_eq_right hN, min_eq_right (hN.trans (Nat.le_succ N))]
    · have hlt : N < Nat.find h := Nat.lt_of_not_ge hN
      simp [alive, mt (queue_before_after k s ω h N).1 hN,
        min_eq_left hlt.le, min_eq_left (Nat.succ_le_of_lt hlt)]

lemma lifetime_on_stop (k s : ℕ) (ω : ℕ → Fin n)
    (h : ∃ N, queue k s N ω = 0) :
    lifetime k s ω = (Nat.find h : ℝ≥0∞) := by
  simp only [lifetime, count_eq_min k s ω h, ENNReal.ofReal_natCast]
  apply le_antisymm
  · exact iSup_le fun i => by exact_mod_cast min_le_right i (Nat.find h)
  · have hle := le_iSup (fun i : ℕ => ((min i (Nat.find h) : ℕ) : ℝ≥0∞)) (Nat.find h)
    simpa only [min_self] using hle

lemma lifetime_on_survival (k s : ℕ) (ω : ℕ → Fin n)
    (h : ω ∉ terminates k s) : lifetime k s ω = ⊤ := by
  have hn : ∀ N, queue k s N ω ≠ 0 := fun N hN => h ((term_iff k s ω).2 ⟨N, hN⟩)
  simp [lifetime, pay_range, alive, hn, ENNReal.iSup_natCast]

lemma firstHit_stop (k s : ℕ) (ω : ℕ → Fin n)
    (h : ∃ N, queue k s N ω = 0) :
    firstHit k s ω = Nat.find h := by
  simp [firstHit, lifetime_on_stop k s ω h, ENNReal.toReal_natCast]

lemma sum_partial (w : Fin n → ℝ) (N : ℕ) (ω : ℕ → Fin n) :
    partialSum w N ω = ∑ i ∈ Finset.range N, w (ω i) := by
  rw [partialSum, Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

lemma cash_stop (k : ℕ) (ω : ℕ → Fin n)
    (h : ∃ N, queue k 1 N ω = 0) :
    cash k ω = partialSum (score k) (firstHit k 1 ω) ω := by
  rw [cash, pay_range, sum_partial, firstHit_stop k 1 ω h]
  apply Finset.sum_congr rfl
  intro i hi
  simp [alive, score, mt (queue_before_after k 1 ω h i).1
    (not_le_of_gt (Finset.mem_range.mp hi))]

lemma pay_meas (k : ℕ) (p : ℕ → ℝ) (s N : ℕ) :
    Measurable (pay (n := n) k p N s) :=
  (measurable_of_finite (pathPay k p N s)).comp (prefix_meas N)

lemma lifetime_meas (k s : ℕ) : Measurable (lifetime (n := n) k s) :=
  Measurable.iSup fun N => (pay_meas k (fun _ => 1) s N).ennreal_ofReal

lemma cash_meas (k : ℕ) : Measurable (cash (n := n) k) := by
  have hh : Measurable (firstHit (n := n) k 1) :=
    (lifetime_meas k 1).ennreal_toReal.nat_floor
  intro A hA
  have he : cash (n := n) k ⁻¹' A = ⋃ N : ℕ,
      (firstHit k 1 ⁻¹' {N}) ∩ (pay k (gain k) N 1 ⁻¹' A) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨N, hN, hp⟩ => by simpa only [cash, hN] using hp⟩
  rw [he]
  exact MeasurableSet.iUnion fun N =>
    (hh (measurableSet_singleton N)).inter (pay_meas k (gain k) 1 N hA)

def avg [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Fin n → E) : E :=
  (n : ℝ)⁻¹ • ∑ x, f x

lemma avg_const [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) :
    avg (fun _ : Fin n => a) = a := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [avg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn]

lemma avg_real [NeZero n] (f : Fin n → ℝ) : avg f = (∑ x, f x) / n := by
  simp [avg, div_eq_mul_inv, mul_comm]

lemma avg_add [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : Fin n → E) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, smul_add]

lemma avg_mul {K : Type*} [RCLike K] (a : K) (f : Fin n → K) :
    avg (fun x => a * f x) = a * avg f := by
  simp [avg, Finset.mul_sum, mul_smul_comm]

lemma avg_split {E : Type*} [AddCommMonoid E] {k : ℕ} (hk : k ≤ n) (f g : ℕ → E) :
    (∑ x : Fin n, if x.val+1 ≤ k then f (x.val+1) else g (x.val+1)) =
      (∑ i ∈ Finset.range k, f (i+1)) + ∑ j ∈ Finset.Ioc k n, g j := by
  rw [Finset.sum_fin_eq_sum_range]
  have hr : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
    ext i
    simp
    omega
  have hd : Disjoint (Finset.range k) (Finset.Ico k n) := by
    apply Finset.disjoint_left.mpr
    simp
    omega
  rw [hr, Finset.sum_union hd]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hh := Finset.mem_range.mp hi
    simp [show i<n by omega, show i+1≤k by omega]
  · trans ∑ i ∈ Finset.Ico k n, g (i+1)
    · apply Finset.sum_congr rfl
      intro i hi
      have hh := Finset.mem_Ico.mp hi
      simp [hh.2, show ¬i+1≤k by omega]
    · apply Finset.sum_bij (fun i _ => i+1)
      · intro i hi
        have hh := Finset.mem_Ico.mp hi
        exact Finset.mem_Ioc.mpr (by omega)
      · intro i hi j hj hij
        omega
      · intro j hj
        have hh := Finset.mem_Ioc.mp hj
        exact ⟨j-1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intros
        rfl

lemma sum_faces (m : ℕ) :
    (∑ i ∈ Finset.range m, ((i : ℝ)+1)) = (m : ℝ)*(m+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

lemma one_roll_mean [NeZero n] {k : ℕ} (hk : k ≤ n) :
    avg (score (n := n) k) = drift n k := by
  rw [avg_real, drift]
  have hf : (∑ x : Fin n, ((x.val : ℝ)+1)) = (n : ℝ)*(n+1)/2 := by
    rw [Finset.sum_fin_eq_sum_range]
    rw [← sum_faces n]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  have hs := avg_split hk (fun i => (i : ℝ)) (fun i => (i : ℝ))
  have hg := avg_split hk (fun i => (i : ℝ)) (fun i => -(i : ℝ))
  simp only [Nat.cast_add, Nat.cast_one, ite_self, sum_faces] at hs hg
  rw [hf] at hs
  simp only [score, gain, Nat.cast_add, Nat.cast_one]
  rw [hg, Finset.sum_neg_distrib]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  linarith

lemma threshold_iff {k : ℕ} [NeZero n] :
    0 < drift n k ↔ threshold n ≤ k := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [drift, div_pos_iff_of_pos_right (by positivity)]
  have he : (0 : ℝ) < 2*(k : ℝ)*(k+1)-(n : ℝ)*(n+1) ↔
      n*(n+1) < 2*k*(k+1) := by
    rw [sub_pos]
    exact_mod_cast Iff.rfl
  rw [he, threshold]
  have h1 : (Nat.sqrt (2*n*(n+1)+1)+1)/2 ≤ k ↔ Nat.sqrt (2*n*(n+1)+1) < 2*k+1 := by omega
  rw [h1, Nat.sqrt_lt]
  constructor <;> intro h <;> nlinarith

lemma stopped_mean [NeZero n] (k : ℕ) (p : ℕ → ℝ) (s N : ℕ) :
    (∫ ω, pay k p N s ω ∂law n) =
      avg (fun x : Fin n => p (x.val+1)) * ∫ ω, pay k (fun _ => 1) N s ω ∂law n := by
  induction N with
  | zero => simp [pay, pathPay]
  | succ N ih =>
    simp only [pay_succ]
    have hpre (q : ℕ → ℝ) :
        (∫ ω, alive (queue k s N ω) * q ((ω N).val+1) ∂law n) =
          avg (fun x : Fin n => q (x.val+1)) * ∫ ω, alive (queue k s N ω) ∂law n := by
      unfold queue
      rw [average_step N (fun w x => alive (remaining k N s w) * q (x.val+1))]
      change (∫ ω, avg (fun x : Fin n => alive (remaining k N s (initialWord N ω)) *
        q (x.val+1)) ∂law n) = _
      rw [show (fun ω : ℕ → Fin n => avg (fun x : Fin n => alive (remaining k N s
        (initialWord N ω)) * q (x.val+1))) = (fun ω => alive (remaining k N s
        (initialWord N ω)) * avg (fun x : Fin n => q (x.val+1))) by funext ω; exact avg_mul ..,
        integral_mul_const, mul_comm]
    have hpay (q : ℕ → ℝ) : Integrable (pay k q N s) (law n) :=
      prefix_integrable N (pathPay k q N s)
    have hinc (q : ℕ → ℝ) :
        Integrable (fun ω => alive (queue k s N ω) * q ((ω N).val+1)) (law n) := by
      exact prefix_integrable (N+1) (fun w => alive (remaining k N s (fun i => w i.castSucc)) *
        q ((w (Fin.last N)).val+1))
    rw [integral_add (hpay p) (hinc p), integral_add (hpay (fun _ => 1)) (hinc (fun _ => 1)), ih, hpre p, mul_add]
    simp only [mul_one]

lemma first_positive_count [NeZero n] (k N : ℕ) :
    0 < ∫ ω, pay k (fun _ => 1) (N+1) 1 ω ∂law n := by
  have h : (∫ _ω, (1 : ℝ) ∂law n) ≤ ∫ ω, pay k (fun _ => 1) (N+1) 1 ω ∂law n := by
    apply integral_mono (integrable_const _) (prefix_integrable (N+1) _)
    intro ω
    change (1 : ℝ) ≤ pay k (fun _ => 1) (N+1) 1 ω
    rw [pay_range, Finset.sum_range_succ']
    simp only [queue_zero, alive, one_ne_zero, if_false, mul_one]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by split <;> norm_num)
  simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by simpa using h)

lemma pgf_avg [NeZero n] {k : ℕ} (hk : k ≤ n) (r : ℝ) :
    avg (fun x : Fin n => r ^ children k (x.val+1)) = DieExtinction.pgf n k r := by
  simp only [avg_real, children, apply_ite (fun j : ℕ => r^j), pow_zero,
    avg_split hk (fun _ => (1 : ℝ)) (fun j => r^j), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, DieExtinction.pgf]

lemma pgf_bounds [NeZero n] {k : ℕ} (hk : k ≤ n) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    DieExtinction.pgf n k r ∈ Set.Icc 0 1 := by
  rw [← pgf_avg hk]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => pow_nonneg hr.1 _)
  · rw [← avg_const (n := n) (1 : ℝ)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      pow_le_one₀ hr.1 hr.2) (by positivity)

lemma pgf_mono [NeZero n] {k : ℕ} (hk : k ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    DieExtinction.pgf n k a ≤ DieExtinction.pgf n k b := by
  rw [← pgf_avg hk, ← pgf_avg hk]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    pow_le_pow_left₀ ha hab _) (by positivity)

lemma iterate_step (n k j : ℕ) :
    DieExtinction.byDepth n k (j+1) = DieExtinction.pgf n k (DieExtinction.byDepth n k j) :=
  Function.iterate_succ_apply' .. 

lemma q_limits [NeZero n] {k : ℕ} (hk : k ≤ n) :
    DieExtinction.q n k ∈ Set.Icc 0 1 ∧
    DieExtinction.pgf n k (DieExtinction.q n k) = DieExtinction.q n k := by
  let a := DieExtinction.byDepth n k
  have ha (j : ℕ) : a j ∈ Set.Icc 0 1 := by
    induction j with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ j ih => rw [show a (j+1) = _ from iterate_step n k j]; exact pgf_bounds hk ih
  have hb : BddAbove (Set.range a) := ⟨1, Set.forall_mem_range.mpr fun j => (ha j).2⟩
  have hm : Monotone a := by
    apply monotone_nat_of_le_succ
    intro j
    induction j with
    | zero => exact (ha 1).1
    | succ j ih =>
      have h := pgf_mono hk (ha j).1 ih
      change DieExtinction.byDepth n k (j+1) ≤ DieExtinction.byDepth n k (j+1+1)
      rw [iterate_step n k (j+1), iterate_step n k j]
      simpa only [a, iterate_step n k j] using h
  have hlim : Tendsto a atTop (𝓝 (DieExtinction.q n k)) := tendsto_atTop_ciSup hm hb
  have hcont : Continuous (DieExtinction.pgf n k) := by
    unfold DieExtinction.pgf
    fun_prop
  refine ⟨⟨(ha 0).1.trans (le_ciSup hb 0), ciSup_le fun j => (ha j).2⟩,
    tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim) ?_⟩
  change Tendsto (fun j => DieExtinction.pgf n k (DieExtinction.byDepth n k j)) atTop _
  simp_rw [← iterate_step]
  exact (tendsto_add_atTop_iff_nat 1).2 hlim

lemma q_le_of_pgf [NeZero n] {k : ℕ} (hk : k ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (hf : DieExtinction.pgf n k r ≤ r) : DieExtinction.q n k ≤ r := by
  have hb (j : ℕ) : DieExtinction.byDepth n k j ∈ Set.Icc 0 1 := by
    induction j with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ j ih => rw [iterate_step]; exact pgf_bounds hk ih
  apply ciSup_le
  intro j
  induction j with
  | zero => exact hr
  | succ j ih => rw [iterate_step]; exact (pgf_mono hk (hb j).1 ih).trans hf

def livePower (k N : ℕ) (r : ℝ) (w : Word n N) : ℝ :=
  if remaining k N 1 w = 0 then 0 else r^(remaining k N 1 w - 1)

lemma pgf_step [NeZero n] {k : ℕ} (hk : k ≤ n) (r : ℝ) (N : ℕ) :
    (∫ ω, r^(queue k 1 (N+1) ω) ∂law n) =
      (∫ ω, r^(queue k 1 N ω) ∂law n) +
        (DieExtinction.pgf n k r - r) *
          ∫ ω, livePower k N r (initialWord N ω) ∂law n := by
  have hf (w : Word n N) :
      avg (fun x : Fin n => r ^ move k (remaining k N 1 w) (x.val+1)) =
        r ^ remaining k N 1 w + (DieExtinction.pgf n k r - r) * livePower k N r w := by
    cases h : remaining k N 1 w with
    | zero => simp [h, move, avg_const, livePower]
    | succ m =>
      simp only [h, move, pow_add, avg_mul, pgf_avg hk, livePower, Nat.succ_ne_zero,
        if_false, Nat.add_sub_cancel, pow_one]
      ring
  simp_rw [queue_succ k 1 N]
  unfold queue
  rw [average_step N (fun w x => r ^ move k (remaining k N 1 w) (x.val+1))]
  change (∫ ω, avg (fun x : Fin n => r ^ move k (remaining k N 1 (initialWord N ω))
    (x.val+1)) ∂law n) = _
  simp_rw [hf]
  rw [integral_add (prefix_integrable N (fun w => r ^ remaining k N 1 w))
    (prefix_integrable N (fun w => (DieExtinction.pgf n k r - r) * livePower k N r w)),
    integral_const_mul]

lemma power_bound [NeZero n] (k N : ℕ) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    (∫ ω, r^(queue k 1 N ω) ∂law n) ≤ 1 := by
  calc
    _ ≤ ∫ _ω : ℕ → Fin n, (1 : ℝ) ∂law n :=
      integral_mono (prefix_integrable N (fun w => r ^ remaining k N 1 w))
        (integrable_const _) (fun _ => pow_le_one₀ hr.1 hr.2)
    _ = _ := by simp

lemma integral_indicator_one [NeZero n] {A : Set (ℕ → Fin n)} (hA : MeasurableSet A) :
    (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂law n) = (law n).real A := by
  rw [integral_indicator hA]
  simp

lemma term_eq_q [NeZero n] {k : ℕ} (hk : k ≤ n) :
    (law n).real (terminates k 1) = DieExtinction.q n k := by
  classical
  let q := DieExtinction.q n k
  let p := (law n).real (terminates k 1)
  have hq := q_limits hk
  let F (r : ℝ) (N : ℕ) := ∫ ω, r^(queue k 1 N ω) ∂law n
  let G (r : ℝ) (N : ℕ) := ∫ ω, livePower k N r (initialWord N ω) ∂law n
  have hi (r : ℝ) (N : ℕ) : F r (N+1) = F r N + (DieExtinction.pgf n k r-r)*G r N :=
    pgf_step hk r N
  have h0 (r : ℝ) : F r 0 = r := by simp [F]
  have hp_bound : p ≤ q := by
    have hF (N : ℕ) : F q N = q := by
      induction N with
      | zero => exact h0 q
      | succ N ih => rw [hi, ih, hq.2, sub_self, zero_mul, add_zero]
    have hN (N : ℕ) : (law n).real (emptyAt k N 1) ≤ q := by
      have hmeas : MeasurableSet (emptyAt (n := n) k N 1) :=
        ((measurable_of_finite (remaining k N 1)).comp (prefix_meas N))
          (measurableSet_singleton 0)
      rw [← hF N, ← integral_indicator_one hmeas]
      exact integral_mono (Integrable.indicator (integrable_const _) hmeas)
        (prefix_integrable N (fun w => q ^ remaining k N 1 w)) (fun ω => by
          change (emptyAt k N 1).indicator (fun _ => (1 : ℝ)) ω ≤ q ^ queue k 1 N ω
          by_cases h : queue k 1 N ω = 0
          · have hm : ω ∈ emptyAt k N 1 := h
            simp [Set.indicator_of_mem hm, h]
          · have hm : ω ∉ emptyAt k N 1 := h
            simpa [Set.indicator_of_notMem hm] using pow_nonneg hq.1.1 (queue k 1 N ω))
    have ht := tendsto_measure_iUnion_atTop (μ := law n)
      (s := fun N => emptyAt k N 1) (fun _ _ hle _ h => queue_absorb k 1 _ hle h)
    have hlim : Tendsto (fun N => (law n).real (emptyAt k N 1)) atTop (𝓝 p) :=
      (ENNReal.continuousAt_toReal (measure_ne_top (law n) _)).tendsto.comp ht
    exact le_of_tendsto' hlim hN
  refine le_antisymm hp_bound (le_of_not_gt fun hpq => ?_)
  obtain ⟨r, hpr, hrq⟩ := exists_between hpq
  have hr : r ∈ Set.Icc 0 1 := ⟨le_trans ENNReal.toReal_nonneg hpr.le, hrq.le.trans hq.1.2⟩
  have ha : 0 < DieExtinction.pgf n k r-r :=
    sub_pos.mpr (lt_of_not_ge fun hf => (not_le_of_gt hrq) (q_le_of_pgf hk hr.1 hf))
  have hg (N : ℕ) : 0 ≤ G r N := by
    exact integral_nonneg fun ω => by
      unfold livePower
      split
      · exact le_rfl
      · exact pow_nonneg hr.1 _
  have hF (N : ℕ) : r ≤ F r N := by
    induction N with
    | zero => rw [h0]
    | succ N ih => rw [hi]; linarith [mul_nonneg ha.le (hg N)]
  have hFG (N : ℕ) : F r N ≤ p + G r N := by
    unfold F p G
    rw [← integral_indicator_one (term_meas (n := n) k 1),
      ← integral_add ((integrable_const _).indicator (term_meas k 1))
        (prefix_integrable N (livePower k N r))]
    apply integral_mono (prefix_integrable N (fun w => r ^ remaining k N 1 w))
      (((integrable_const _).indicator (term_meas k 1)).add (prefix_integrable N (livePower k N r)))
    intro ω
    change r ^ queue k 1 N ω ≤
      (terminates k 1).indicator (fun _ => (1 : ℝ)) ω +
      (if queue k 1 N ω = 0 then 0 else r^(queue k 1 N ω-1))
    by_cases h : queue k 1 N ω = 0
    · have hm : ω ∈ terminates k 1 := (term_iff k 1 ω).2 ⟨N, h⟩
      simp [Set.indicator_of_mem hm, h]
    · simp only [h, if_false]
      have hle : r ^ queue k 1 N ω ≤ r ^ (queue k 1 N ω - 1) :=
        pow_le_pow_of_le_one hr.1 hr.2 (Nat.sub_le ..)
      have hnon : 0 ≤ (terminates k 1).indicator (fun _ : ℕ → Fin n => (1 : ℝ)) ω :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      linarith
  have hlin (N : ℕ) : r + N * ((DieExtinction.pgf n k r-r)*(r-p)) ≤ F r N := by
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [hi, Nat.cast_succ, add_mul, one_mul]
      linarith [mul_le_mul_of_nonneg_left
        (show r-p ≤ G r N by linarith [hF N, hFG N]) ha.le]
  have hh : 0 < (DieExtinction.pgf n k r-r)*(r-p) := mul_pos ha (sub_pos.mpr hpr)
  obtain ⟨N, hN⟩ := exists_nat_gt ((1-r)/((DieExtinction.pgf n k r-r)*(r-p)))
  have ht := (div_lt_iff₀ hh).1 hN
  have hb : F r N ≤ 1 := power_bound k N hr
  linarith only [ht, hlin N, hb]

def childMean (n k : ℕ) : ℝ := avg (fun x : Fin n => (children k (x.val+1) : ℝ))

lemma childMean_eq [NeZero n] {k : ℕ} (hk : k ≤ n) :
    childMean n k = (∑ j ∈ Finset.Ioc k n, (j : ℝ))/n := by
  simp only [childMean, avg_real, children, apply_ite Nat.cast, Nat.cast_zero,
    avg_split hk (fun _ => (0 : ℝ)) (fun j => (j : ℝ)), Finset.sum_const_zero, zero_add]

lemma childMean_lt_cases [NeZero n] {k : ℕ} (hk : k < n) :
    1 ≤ childMean n k ∧ (n-1 ≤ k → childMean n k = 1) ∧ (k < n-1 → 1 < childMean n k) := by
  rw [childMean_eq hk.le]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hnmem : n ∈ Finset.Ioc k n := Finset.mem_Ioc.mpr ⟨hk, le_rfl⟩
  have hle : (n : ℝ) ≤ ∑ j ∈ Finset.Ioc k n, (j : ℝ) :=
    Finset.single_le_sum (f := fun j : ℕ => (j : ℝ)) (fun j _ => Nat.cast_nonneg j) hnmem
  refine ⟨(le_div_iff₀ hn).2 (by simpa using hle), ?_, ?_⟩
  · intro h
    have he : Finset.Ioc k n = {n} := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    simp [he, hn.ne']
  · intro h
    rw [lt_div_iff₀ hn, one_mul, ← Finset.add_sum_erase _ _ hnmem]
    have hm : n-1 ∈ (Finset.Ioc k n).erase n := by
      simp only [Finset.mem_erase, Finset.mem_Ioc]
      omega
    have hp : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
    linarith [hp.trans_le (Finset.single_le_sum (f := fun j : ℕ => (j : ℝ))
      (fun j _ => Nat.cast_nonneg j) hm)]

def geomMean (n k : ℕ) (r : ℝ) : ℝ :=
  avg (fun x : Fin n => ∑ i ∈ Finset.range (children k (x.val+1)), r^i)

lemma pgf_geom [NeZero n] {k : ℕ} (hk : k ≤ n) (r : ℝ) :
    DieExtinction.pgf n k r - r = (1-r)*(1-geomMean n k r) := by
  have hh (m : ℕ) : r^m + (1-r)*(∑ i ∈ Finset.range m, r^i) = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; linarith only [ih]
  have he := congrArg (avg (n := n))
    (show (fun x : Fin n => r^children k (x.val+1) +
        (1-r)*(∑ i ∈ Finset.range (children k (x.val+1)), r^i)) = fun _ => 1 by
      funext x; exact hh _)
  rw [avg_add, avg_mul, avg_const, pgf_avg hk] at he
  unfold geomMean
  linarith only [he]

lemma geom_at_one (k : ℕ) : geomMean n k 1 = childMean n k := by
  simp [geomMean, childMean]

lemma geom_lt [NeZero n] {k : ℕ} (hk : k < n) (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) : geomMean n k r < childMean n k := by
  rw [← geom_at_one]
  unfold geomMean avg
  have hp : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  apply mul_lt_mul_of_pos_left _ hp
  apply Finset.sum_lt_sum
  · intro x hx
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hr hr'.le _
  · let x : Fin n := ⟨n-1, by omega⟩
    refine ⟨x, Finset.mem_univ _, ?_⟩
    have hx : children k (x.val+1) = n := by
      simp [x, show n-1+1 = n by omega, children, not_le.mpr hk]
    rw [hx]
    apply Finset.sum_lt_sum
    · intro i hi
      exact pow_le_pow_left₀ hr hr'.le _
    · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hr'⟩

lemma q_eq_one [NeZero n] {k : ℕ} (hk₁ : 1 ≤ k) (hk : k ≤ n) :
    DieExtinction.q n k = 1 ↔ n-1 ≤ k := by
  let q := DieExtinction.q n k
  have hq := q_limits hk
  by_cases hkn : k = n
  · subst k
    have hp (r : ℝ) : DieExtinction.pgf n n r = 1 := by
      rw [← pgf_avg le_rfl]
      simp [children, fun x : Fin n => Nat.succ_le_of_lt x.isLt, avg_const]
    rw [hp] at hq
    exact ⟨fun _ => Nat.sub_le .., fun _ => hq.2.symm⟩
  have hlt : k < n := lt_of_le_of_ne hk hkn
  constructor
  · contrapose!
    intro hnk
    have hpos : 1 < geomMean n k 1 := by
      rw [geom_at_one]
      exact (childMean_lt_cases hlt).2.2 hnk
    have hc : Continuous (geomMean n k) := by unfold geomMean avg; fun_prop
    have he : ∀ᶠ r in 𝓝 (1 : ℝ), 1 < geomMean n k r := hc.continuousAt.tendsto.eventually_const_lt hpos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
    let r : ℝ := 1 - min (ε/2) (1/2)
    have hmin : 0 < min (ε/2) ((1:ℝ)/2) := lt_min (by positivity) (by norm_num)
    have hr : r < 1 := sub_lt_self _ hmin
    have hr₀ : 0 ≤ r := by dsimp [r]; linarith [min_le_right (ε/2) ((1:ℝ)/2)]
    have hm : r ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, show r - 1 = -min (ε/2) (1/2) by dsimp [r]; ring,
        abs_neg, abs_of_pos hmin]
      linarith [min_le_left (ε/2) ((1:ℝ)/2)]
    have hf : DieExtinction.pgf n k r < r := by
      have hh := pgf_geom hk r
      linarith only [hh, mul_neg_of_pos_of_neg (sub_pos.mpr hr) (sub_neg.mpr (hball hm))]
    exact ne_of_lt ((q_le_of_pgf hk hr₀ hf.le).trans_lt hr)
  · intro h
    by_contra hn
    have hlt1 : q < 1 := lt_of_le_of_ne hq.1.2 hn
    have hg := geom_lt hlt (by omega) hq.1.1 hlt1
    rw [(childMean_lt_cases hlt).2.1 h] at hg
    have hh := pgf_geom hk q
    linarith only [hh, hq.2, mul_pos (sub_pos.mpr hlt1) (sub_pos.mpr hg)]

lemma queue_count (k s N : ℕ) (ω : ℕ → Fin n) :
    (queue k s N ω : ℝ) = s + pay k (fun x => (children k x : ℝ)-1) N s ω := by
  induction N with
  | zero => simp [pay, pathPay]
  | succ N ih =>
    rw [queue_succ, pay_succ, ← add_assoc, ← ih]
    cases h : queue k s N ω <;> simp [h, move, alive, Nat.cast_add, Nat.cast_succ] <;> ring

lemma count_nonneg (k s N : ℕ) (ω : ℕ → Fin n) : 0 ≤ pay k (fun _ => 1) N s ω := by
  rw [pay_range]
  apply Finset.sum_nonneg
  intro i hi
  simp [alive]
  split <;> norm_num

lemma lifetime_infty [NeZero n] {k : ℕ} (hk : k < n) :
    (∫⁻ ω, lifetime k 1 ω ∂law n) = ⊤ := by
  by_contra h
  have hfin := ae_lt_top (lifetime_meas (n := n) k 1) h
  have hterm : ∀ᵐ ω ∂law n, ω ∈ terminates k 1 := by
    filter_upwards [hfin] with ω hw
    by_contra hω
    rw [lifetime_on_survival k 1 ω hω] at hw
    exact lt_irrefl _ hw
  have hlim : ∀ᵐ ω ∂law n, Tendsto (fun N => (queue k 1 N ω : ℝ)) atTop (𝓝 0) := by
    filter_upwards [hterm] with ω hw
    obtain ⟨N, hN⟩ := (term_iff k 1 ω).1 hw
    apply tendsto_const_nhds.congr'
    exact eventually_atTop.2 ⟨N, fun M hM => by simp [queue_absorb k 1 ω hM hN]⟩
  have hbound : Integrable (fun ω => (1 : ℝ) + n * (lifetime k 1 ω).toReal) (law n) :=
    (integrable_const _).add ((integrable_toReal_of_lintegral_ne_top
      (lifetime_meas k 1).aemeasurable h).const_mul n)
  have hint (N : ℕ) : Integrable (fun ω => (queue k 1 N ω : ℝ)) (law n) :=
    prefix_integrable N (fun w => (remaining k N 1 w : ℝ))
  have hb (N : ℕ) : ∀ᵐ ω ∂law n, ‖(queue k 1 N ω : ℝ)‖ ≤ 1 + n*(lifetime k 1 ω).toReal := by
    filter_upwards [hterm] with ω hw
    have he := (term_iff k 1 ω).1 hw
    rw [lifetime_on_stop k 1 ω he, ENNReal.toReal_natCast, Real.norm_of_nonneg (Nat.cast_nonneg _),
      queue_count, pay_range, Nat.cast_one]
    apply add_le_add_right
    calc
      _ ≤ ∑ i ∈ Finset.range N, alive (queue k 1 i ω) * (n : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (by unfold alive; split <;> norm_num)
        have hchild : children k ((ω i).val+1) ≤ n := by
          unfold children
          split
          · omega
          · exact Nat.succ_le_of_lt (ω i).isLt
        linarith [show (children k ((ω i).val+1) : ℝ) ≤ n by exact_mod_cast hchild]
      _ = n * pay k (fun _ => 1) N 1 ω := by
        rw [pay_range, Finset.mul_sum]
        simp only [mul_one, mul_comm (n : ℝ)]
      _ ≤ _ := by rw [count_eq_min k 1 ω he]; gcongr; exact_mod_cast min_le_right N (Nat.find he)
  have ht := tendsto_integral_of_dominated_convergence _
    (fun N => (hint N).aestronglyMeasurable) hbound hb hlim
  have hle (N : ℕ) : 1 ≤ ∫ ω, (queue k 1 N ω : ℝ) ∂law n := by
    simp only [queue_count, Nat.cast_one]
    have hi : Integrable (pay k (fun x => (children k x : ℝ)-1) N 1) (law n) :=
      prefix_integrable N _
    rw [integral_add (integrable_const (1 : ℝ)) hi, integral_const,
      show (law n).real Set.univ = 1 by simp [Measure.real_def],
      one_smul, stopped_mean]
    have hm : avg (fun x : Fin n => (children k (x.val+1) : ℝ)-1) = childMean n k - 1 := by
      simp [childMean, avg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_sub, inv_mul_cancel₀ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne n))]
    rw [hm]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (childMean_lt_cases hk).1)
      (integral_nonneg (count_nonneg k 1 N)))
  have h10 : (1 : ℝ) ≤ 0 := by simpa using ge_of_tendsto' ht hle
  norm_num at h10

lemma term_all_win {k : ℕ} (hk : n ≤ k) (ω : ℕ → Fin n) :
    queue k 1 1 ω = 0 := by
  simp [queue_succ, move, children, lt_of_lt_of_le (ω 0).isLt hk]

lemma cash_all_win {k : ℕ} (hk : n ≤ k) (ω : ℕ → Fin n) :
    cash k ω = gain k ((ω 0).val+1) := by
  have he : ∃ N, queue k 1 N ω = 0 := ⟨1, term_all_win hk ω⟩
  have h₁ : Nat.find he ≤ 1 := Nat.find_min' he (term_all_win hk ω)
  have h₀ : Nat.find he ≠ 0 := by
    intro h
    have hh := Nat.find_spec he
    rw [h, queue_zero] at hh
    omega
  have h : Nat.find he = 1 := by omega
  rw [cash, firstHit_stop k 1 ω he, h, pay_succ]
  simp [alive, pay, pathPay]

lemma pay_all_win {k : ℕ} (hk : n ≤ k) (N : ℕ) (ω : ℕ → Fin n) :
    pay k (gain k) (N+1) 1 ω = gain k ((ω 0).val+1) := by
  induction N with
  | zero => simp [pay, pathPay, initialWord, alive]
  | succ N ih =>
    rw [pay_succ, ih, queue_absorb k 1 ω (show 1 ≤ N+1 by omega) (term_all_win hk ω)]
    simp [alive]

lemma integral_all_win [NeZero n] (N : ℕ) :
    (∫ ω, pay n (gain n) (N+1) 1 ω ∂law n) = ((n:ℝ)+1)/2 := by
  simp_rw [pay_all_win (le_refl n) N]
  have h := stopped_mean (n := n) n (gain n) 1 1
  have hp (ω : ℕ → Fin n) : pay n (fun _ => 1) 1 1 ω = 1 := by
    rw [pay_succ, queue_zero]
    norm_num [pay, pathPay, alive]
  simp_rw [pay_all_win (le_refl n) 0, hp] at h
  change _ = avg (score n) * _ at h
  rw [one_roll_mean le_rfl] at h
  simp at h
  rw [h, drift]
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  ring

lemma cash_integral_all_win [NeZero n] :
    finitePositive n n := by
  refine ⟨ae_of_all _ (fun ω => (term_iff n 1 ω).2 ⟨1, term_all_win le_rfl ω⟩), ?_, ?_⟩
  · have hi : Integrable (fun ω : ℕ → Fin n => gain n ((ω 0).val+1)) (law n) :=
      prefix_integrable 1 (fun w => gain n ((w 0).val+1))
    exact hi.congr (ae_of_all _ fun ω => (cash_all_win (le_refl n) ω).symm)
  · change 0 < ∫ ω, cash n ω ∂law n
    have h := integral_all_win (n := n) 0
    simp_rw [pay_all_win (le_refl n) 0] at h
    simp_rw [cash_all_win (le_refl n)]
    rw [h]
    positivity

def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

lemma phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

lemma phase_nat_mul (m : ℕ) (a : ℝ) : phase (m*a) = phase a^m := by
  induction m with
  | zero => simp [phase]
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

lemma phase_norm (a : ℝ) : ‖phase a‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

lemma phase_re (a : ℝ) : (phase a).re = Real.cos a := by
  simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

def envelope (t : ℝ) : ℝ := 2 * Real.sin ((Real.pi-t)/6)

def amplitude (t : ℝ) : ℂ := phase (3*t/2) * (envelope t : ℂ)

lemma envelope_bounds {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    0 ≤ envelope t ∧ envelope t ≤ 1 := by
  have h₀ : 0 ≤ (Real.pi-t)/6 := by linarith [ht.2]
  have h₁ : (Real.pi-t)/6 ≤ Real.pi/6 := by linarith [ht.1]
  have h₂ : (Real.pi-t)/6 ≤ Real.pi/2 := by linarith [Real.pi_pos]
  have hm := Real.strictMonoOn_sin.monotoneOn
    (show (Real.pi-t)/6 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos], h₂⟩)
    (show Real.pi/6 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) h₁
  rw [Real.sin_pi_div_six] at hm
  constructor
  · unfold envelope
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [Real.pi_pos]))
  · unfold envelope
    linarith

lemma envelope_eq (t : ℝ) : 3 * envelope t - envelope t^3 = 2 * Real.cos (t/2) := by
  have h := Real.sin_three_mul ((Real.pi-t)/6)
  rw [show 3*((Real.pi-t)/6) = Real.pi/2-t/2 by ring, Real.sin_pi_div_two_sub] at h
  unfold envelope
  linarith only [h]

lemma amplitude_harmonic (t : ℝ) :
    avg (fun x : Fin 3 => phase (t * score 2 x) *
      amplitude t ^ children 2 (x.val+1)) = amplitude t := by
  have htrig : phase (-(t/2)) + phase (t/2) = (2 * Real.cos (t/2) : ℝ) := by
    have him (x : ℝ) : (phase x).im = Real.sin x := by
      simp [phase, Complex.exp_im, Complex.mul_re, Complex.mul_im]
    apply Complex.ext
    · simp only [Complex.add_re, phase_re, Real.cos_neg, Complex.ofReal_re]; ring
    · simp only [Complex.add_im, him, Real.sin_neg, Complex.ofReal_im, neg_add_cancel]
  have ha : phase t + phase (2*t) = phase (3*t/2) * (2 * Real.cos (t/2) : ℝ) := by
    rw [← htrig, mul_add, ← phase_add, ← phase_add]
    congr 1 <;> congr 1 <;> ring
  have hb : phase (-(3*t)) * amplitude t ^ 3 = phase (3*t/2) * (envelope t : ℂ)^3 := by
    unfold amplitude
    rw [mul_pow, ← phase_nat_mul, ← mul_assoc, ← phase_add]
    congr 2
    push_cast
    ring
  have h₁ : score 2 (0 : Fin 3) = 1 := by norm_num [score, gain]
  have h₂ : score 2 (1 : Fin 3) = 2 := by norm_num [score, gain]
  have h₃ : score 2 (2 : Fin 3) = -3 := by norm_num [score, gain]
  have hc : (3 : ℂ) * envelope t - (envelope t : ℂ)^3 = 2 * Real.cos (t/2) := by
    exact_mod_cast envelope_eq t
  rw [avg, Fin.sum_univ_three]
  norm_num [h₁, h₂, h₃, children, Complex.real_smul] 
  rw [show -(t*3) = -(3*t) by ring, hb]
  calc
    _ = (1/3 : ℂ) * (phase t + phase (2*t) + phase (3*t/2) * (envelope t : ℂ)^3) := by ring
    _ = _ := by
      rw [ha]
      push_cast only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [← mul_add, ← hc]
      unfold amplitude
      ring

lemma char_step [NeZero n] (k N : ℕ) (t : ℝ) (a : ℂ)
    (ha : avg (fun x : Fin n => phase (t * score k x) * a^children k (x.val+1)) = a) :
    (∫ ω, phase (t * pay k (gain k) (N+1) 1 ω) * a^queue k 1 (N+1) ω ∂law n) =
    (∫ ω, phase (t * pay k (gain k) N 1 ω) * a^queue k 1 N ω ∂law n) := by
  simp_rw [pay_succ k (gain k) 1 N, queue_succ k 1 N]
  unfold pay queue
  rw [average_step N (fun w x => phase (t * (pathPay k (gain k) N 1 w +
      alive (remaining k N 1 w) * gain k (x.val+1))) *
        a ^ move k (remaining k N 1 w) (x.val+1))]
  apply integral_congr_ae
  filter_upwards [] with ω
  let w := initialWord N ω
  let b := phase (t * pathPay k (gain k) N 1 w)
  change avg (fun x : Fin n => phase (t * (pathPay k (gain k) N 1 w +
      alive (remaining k N 1 w) * gain k (x.val+1))) *
        a ^ move k (remaining k N 1 w) (x.val+1)) = b * a ^ remaining k N 1 w
  cases h : remaining k N 1 w with
  | zero => simp [h, move, alive, b, avg_const]
  | succ j =>
    simp only [h, move, alive, Nat.succ_ne_zero, if_false, one_mul, mul_add, phase_add, pow_add]
    change avg (fun x : Fin n => (b * phase (t * score k x)) *
      (a^j * a^children k (x.val+1))) = b * (a^j * a^1)
    have hf : (fun x : Fin n => (b * phase (t * score k x)) *
        (a^j * a^children k (x.val+1))) = fun x =>
          (b*a^j) * (phase (t * score k x) * a^children k (x.val+1)) := by
      funext x; ring
    rw [hf, avg_mul, ha, pow_one, mul_assoc]

lemma char_amplitude (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi) :
    (∫ ω, phase (t * cash (n := 3) 2 ω) ∂law 3) = amplitude t := by
  have hterm : ∀ᵐ ω ∂law 3, ω ∈ terminates 2 1 := by
    have hp : (law 3).real (terminates 2 1) = 1 := by
      rw [term_eq_q (by decide : 2 ≤ 3), q_eq_one (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)]
    rw [ae_iff]
    change law 3 (terminates 2 1)ᶜ = 0
    rw [measure_compl (term_meas 2 1) (measure_ne_top _ _), measure_univ]
    have h := congrArg ENNReal.ofReal hp
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one] at h
    rw [h, tsub_self]
  let F (N : ℕ) (ω : ℕ → Fin 3) :=
    phase (t * pay 2 (gain 2) N 1 ω) * amplitude t ^ queue 2 1 N ω
  have hval (N : ℕ) : (∫ ω, F N ω ∂law 3) = amplitude t := by
    induction N with
    | zero => simp [F, pay, pathPay, phase]
    | succ N ih => exact (char_step 2 N t _ (amplitude_harmonic t)).trans ih
  have hlim : ∀ᵐ ω ∂law 3, Tendsto (fun N => F N ω) atTop (𝓝 (phase (t * cash 2 ω))) := by
    filter_upwards [hterm] with ω hw
    have he := (term_iff 2 1 ω).1 hw
    let T := Nat.find he
    have hpay (N : ℕ) (hN : T ≤ N) : pay 2 (gain 2) N 1 ω = pay 2 (gain 2) T 1 ω := by
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ N hN ih =>
        rw [pay_succ, ih, (queue_before_after 2 1 ω he N).2 hN]
        simp [alive]
    apply tendsto_const_nhds.congr'
    exact eventually_atTop.2 ⟨T, fun N hN => by
      simp [F, (queue_before_after 2 1 ω he N).2 hN, hpay N hN, cash, firstHit_stop 2 1 ω he, T]⟩
  have hn : ‖amplitude t‖ ≤ 1 := by
    simpa [amplitude, norm_mul, phase_norm, Complex.norm_real, abs_of_nonneg (envelope_bounds ht).1]
      using (envelope_bounds ht).2
  have hh (N : ℕ) : Integrable (F N) (law 3) :=
    prefix_integrable N (fun w => phase (t * pathPay 2 (gain 2) N 1 w) * amplitude t ^ remaining 2 N 1 w)
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun N => (hh N).aestronglyMeasurable) (integrable_const _) (fun N => ae_of_all _ fun ω => by
      simp only [F, norm_mul, phase_norm, norm_pow, one_mul]
      exact pow_le_one₀ (norm_nonneg _) hn) hlim
  simp_rw [hval] at hconv
  exact tendsto_nhds_unique hconv tendsto_const_nhds

lemma cash_integer (k : ℕ) (ω : ℕ → Fin n) : ∃ z : ℤ, cash k ω = z := by
  let g (x : ℕ) : ℤ := if x ≤ k then x else -(x : ℤ)
  refine ⟨∑ i ∈ Finset.range (firstHit k 1 ω),
    (if queue k 1 i ω = 0 then 0 else g ((ω i).val+1)), ?_⟩
  rw [cash, pay_range, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : queue k 1 i ω = 0 <;> by_cases hx : (ω i).val+1 ≤ k <;>
    simp [alive, h, gain, g, hx]

lemma projected_char (z : ℤ) {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    (∫ ω, Real.cos ((cash (n := 3) 2 ω - (z:ℝ))*t) ∂law 3) =
       envelope t * Real.cos ((3/2 - (z:ℝ))*t) := by
  have he (ω : ℕ → Fin 3) :
      phase ((cash 2 ω - (z:ℝ))*t) = phase (-(z:ℝ)*t) * phase (t * cash 2 ω) := by
    rw [← phase_add]
    congr 1
    ring
  have hI : Integrable (fun ω : ℕ → Fin 3 => phase ((cash 2 ω - (z:ℝ))*t)) (law 3) := by
    apply Integrable.of_bound _ 1 (ae_of_all _ fun ω => (phase_norm _).le)
    have hm := cash_meas (n := 3) 2
    exact (by unfold phase; fun_prop : Measurable (fun ω : ℕ → Fin 3 =>
      phase ((cash 2 ω - (z:ℝ))*t))).aestronglyMeasurable
  simp_rw [← phase_re]
  have h := integral_re hI
  change (∫ ω, (phase ((cash 2 ω - (z:ℝ))*t)).re ∂law 3) =
    (∫ ω, phase ((cash 2 ω - (z:ℝ))*t) ∂law 3).re at h
  rw [h]
  simp_rw [he]
  rw [integral_const_mul, char_amplitude t ht, amplitude, ← mul_assoc, ← phase_add]
  rw [show -(z:ℝ)*t+3*t/2 = (3/2-(z:ℝ))*t by ring]
  simp [Complex.mul_re, mul_comm]

lemma cos_integral (a : ℝ) (ha : a ≠ 0) :
    (∫ t in (0:ℝ)..Real.pi, Real.cos (a*t)) = Real.sin (a*Real.pi)/a := by
  have hd (x : ℝ) : HasDerivAt (fun t => Real.sin (a*t)/a) (Real.cos (a*x)) x := by
    have h := (((hasDerivAt_id x).const_mul a).sin.div_const a)
    simpa [id, ha, mul_comm, mul_div_cancel_left₀] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun t => Real.cos (a*t))).intervalIntegrable _ _)]
  simp

lemma mass_integral (z : ℤ) :
    (∫ t in (0:ℝ)..Real.pi, envelope t * Real.cos ((3/2-(z:ℝ))*t)) =
      6 * Real.sqrt 3 / (9*(2*(z:ℝ)-3)^2-1) := by
  let a := Real.pi/6
  let b := 4/3 - (z:ℝ)
  let c := (z:ℝ) - 5/3
  have hn : b ≠ 0 ∧ c ≠ 0 := by
    rcases (show z ≤ 1 ∨ 2 ≤ z by omega) with hz | hz
    · have h : (z:ℝ) ≤ 1 := by exact_mod_cast hz
      dsimp [b, c]
      constructor <;> linarith
    · have h : 2 ≤ (z:ℝ) := by exact_mod_cast hz
      dsimp [b, c]
      constructor <;> linarith
  have he (t : ℝ) : envelope t * Real.cos ((3/2-(z:ℝ))*t) =
      Real.sin (a+b*t) + Real.sin (a+c*t) := by
    rw [envelope, Real.sin_add_sin]
    have h₁ : (a+b*t+(a+c*t))/2 = (Real.pi-t)/6 := by dsimp [a,b,c]; ring
    have h₂ : (a+b*t-(a+c*t))/2 = (3/2-(z:ℝ))*t := by dsimp [a,b,c]; ring
    rw [h₁, h₂]
  have hi (d : ℝ) (hd : d ≠ 0) :
      (∫ t in (0:ℝ)..Real.pi, Real.sin (a+d*t)) =
        (Real.cos a-Real.cos (a+d*Real.pi))/d := by
    have hh (x : ℝ) : HasDerivAt (fun t => -Real.cos (a+d*t)/d) (Real.sin (a+d*x)) x := by
      have h := ((((hasDerivAt_id x).const_mul d).const_add a).cos.neg.div_const d)
      simpa [id, hd, mul_comm, mul_div_cancel_left₀] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x)
      ((by fun_prop : Continuous (fun t => Real.sin (a+d*t))).intervalIntegrable _ _)]
    simp
    ring
  have hc : Real.cos (((z:ℝ)-3/2)*Real.pi) = 0 := by
    rw [show ((z:ℝ)-3/2)*Real.pi = (↑(z-2) : ℝ)*Real.pi + Real.pi/2 by push_cast; ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_int_mul_pi]
    ring
  have hb : Real.cos (a+b*Real.pi) = 0 := by
    rw [show a+b*Real.pi = -(((z:ℝ)-3/2)*Real.pi) by dsimp [a,b]; ring, Real.cos_neg, hc]
  have hc' : Real.cos (a+c*Real.pi) = 0 := by
    rw [show a+c*Real.pi = ((z:ℝ)-3/2)*Real.pi by dsimp [a,c]; ring, hc]
  simp_rw [he]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t => Real.sin (a+b*t))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => Real.sin (a+c*t))).intervalIntegrable _ _),
    hi b hn.1, hi c hn.2, hb, hc',
    sub_zero, show Real.cos a = Real.sqrt 3/2 by exact Real.cos_pi_div_six]
  have hne : 9*(2*(z:ℝ)-3)^2-1 ≠ 0 := by
    -- The signed factors have opposite signs.
    have he' : 9*(2*(z:ℝ)-3)^2-1 = -(36*b*c) := by dsimp [b,c]; ring
    rw [he']
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hn.1) hn.2)
  field_simp [hn.1, hn.2, hne]
  dsimp [b,c]
  ring

lemma cash_mass (z : ℤ) :
    (law 3).real {ω | cash (n:=3) 2 ω=(z:ℝ)} =
      6*Real.sqrt 3/(Real.pi*(9*(2*(z:ℝ)-3)^2-1)) := by
  classical
  let A : Set (ℕ → Fin 3) := {ω | cash 2 ω = (z:ℝ)}
  have hA : MeasurableSet A := (cash_meas 2) (measurableSet_singleton _)
  let f (ω : ℕ → Fin 3) (t : ℝ) := Real.cos ((cash 2 ω-(z:ℝ))*t)
  have he (ω : ℕ → Fin 3) : (∫ t in (0:ℝ)..Real.pi, f ω t) =
      A.indicator (fun _ => Real.pi) ω := by
    by_cases hw : ω ∈ A
    · have hw' : cash 2 ω = (z:ℝ) := hw
      simp [f, hw', Set.indicator_of_mem hw]
    · have hne : cash 2 ω - (z:ℝ) ≠ 0 := sub_ne_zero.mpr hw
      dsimp only [f]
      rw [cos_integral _ hne, Set.indicator_of_notMem hw]
      obtain ⟨j, hj⟩ := cash_integer 2 ω
      rw [hj, ← Int.cast_sub, Real.sin_int_mul_pi, zero_div]
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
  have hi : Integrable (fun p : (ℕ → Fin 3) × ℝ => f p.1 p.2) ((law 3).prod μ) := by
    apply Integrable.of_bound _ 1 (ae_of_all _ fun p => by simp only [f, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hm := (cash_meas (n := 3) 2).comp (measurable_fst : Measurable (Prod.fst : (ℕ → Fin 3) × ℝ → _))
    exact (Real.continuous_cos.measurable.comp ((hm.sub measurable_const).mul measurable_snd)).aestronglyMeasurable
  have hswap := integral_integral_swap (f := f) hi
  have hprod : (∫ ω, ∫ t in (0:ℝ)..Real.pi, f ω t ∂volume ∂law 3) =
      ∫ t in (0:ℝ)..Real.pi, ∫ ω, f ω t ∂law 3 := by
    simpa only [intervalIntegral.integral_of_le Real.pi_pos.le] using hswap
  simp_rw [he] at hprod
  rw [integral_indicator hA, integral_const, smul_eq_mul] at hprod
  have hrw : (∫ t in (0:ℝ)..Real.pi, ∫ ω, f ω t ∂law 3) =
      ∫ t in (0:ℝ)..Real.pi, envelope t * Real.cos ((3/2-(z:ℝ))*t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le Real.pi_pos.le] at ht
    exact projected_char z ht
  rw [hrw, mass_integral] at hprod
  simp only [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hprod
  change ((law 3) A).toReal = _
  have h := (eq_div_iff Real.pi_ne_zero).2 hprod
  simpa only [div_div, mul_comm _ Real.pi] using h

lemma avg_smul (c : ℝ) (f : Fin n → ℝ) : avg (fun x => c * f x) = c * avg f :=
  avg_mul c f

lemma exp_step [NeZero n] (N : ℕ) (u : Word n N → ℝ) (p : Fin n → ℝ)
    (active : Word n N → Prop) [DecidablePred active] :
    (∫ ω, Real.exp (u (initialWord N ω) +
        if active (initialWord N ω) then p (ω N) else 0) ∂law n) =
      (∫ ω, Real.exp (u (initialWord N ω)) ∂law n) +
        (avg (fun x => Real.exp (p x))-1) *
        ∫ ω, if active (initialWord N ω) then Real.exp (u (initialWord N ω)) else 0 ∂law n := by
  rw [average_step N (fun w x => Real.exp (u w + if active w then p x else 0))]
  have hf (w : Word n N) :
      avg (fun x => Real.exp (u w + if active w then p x else 0)) =
        Real.exp (u w) + (avg (fun x => Real.exp (p x))-1) *
          (if active w then Real.exp (u w) else 0) := by
    by_cases h : active w
    · simp only [h, if_true, Real.exp_add, avg_smul]
      ring
    · simp [h, avg_const]
  change (∫ ω, avg (fun x => Real.exp (u (initialWord N ω) +
      if active (initialWord N ω) then p x else 0)) ∂law n) = _
  simp_rw [hf]
  rw [integral_add (prefix_integrable N (fun w => Real.exp (u w)))
    (prefix_integrable N (fun w => (avg (fun x => Real.exp (p x))-1) *
      (if active w then Real.exp (u w) else 0))), integral_const_mul]

lemma avg_exp_small [NeZero n] (f : Fin n → ℝ) (hf : avg f < 0) :
    ∃ t : ℝ, 0 < t ∧ avg (fun x => Real.exp (t * f x)) ≤ 1 := by
  let G (t : ℝ) := avg (fun x => Real.exp (t * f x))
  have hG : HasDerivAt G (avg f) 0 := by
    have hh (x : Fin n) : HasDerivAt (fun t : ℝ => Real.exp (t * f x)) (f x) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (f x)).exp)
    exact (HasDerivAt.fun_sum (fun x _ => hh x)).const_mul _
  have h0 : G 0 = 1 := by simp [G, avg_const]
  have hlim := hasDerivAt_iff_tendsto_slope.1 hG
  have he := hlim.eventually_lt_const hf
  have he' : {t : ℝ | slope G 0 t < 0} ∈ 𝓝[Set.Ioi 0] 0 :=
    Filter.mem_of_superset (nhdsWithin_mono _ (by intro x hx; exact ne_of_gt hx) he)
      (fun _ hx => hx)
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have ht : 0 < ε/2 := by positivity
  have hmem : (ε/2 : ℝ) ∈ U ∩ Set.Ioi 0 := ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith), ht⟩
  have hh : slope G 0 (ε/2) < 0 := hsub hmem
  rw [slope_def_field, sub_zero, h0] at hh
  have hh' := (div_lt_iff₀ ht).1 hh
  exact ⟨_, ht, by change G (ε/2) ≤ 1; linarith⟩

lemma pay_eventually_stop (k : ℕ) (p : ℕ → ℝ) (ω : ℕ → Fin n)
    (h : ∃ N, queue k 1 N ω = 0) :
    ∀ᶠ N in atTop, pay k p N 1 ω = pay k p (firstHit k 1 ω) 1 ω := by
  rw [firstHit_stop k 1 ω h]
  refine eventually_atTop.2 ⟨Nat.find h, fun N hN => ?_⟩
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [pay_succ, ih, (queue_before_after k 1 ω h N).2 hN]
    simp [alive]

lemma pay_linear (k s N : ℕ) (a b : ℝ) (p : ℕ → ℝ) (ω : ℕ → Fin n) :
    pay k (fun x => a + b*p x) N s ω =
      a * pay k (fun _ => 1) N s ω + b * pay k p N s ω := by
  induction N with
  | zero => simp [pay, pathPay]
  | succ N ih => simp only [pay_succ, ih]; ring

lemma tilt_bound [NeZero n] (k : ℕ) (p : ℕ → ℝ) (t : ℝ)
    (hp : avg (fun x : Fin n => Real.exp (t*p (x.val+1))) ≤ 1) (N : ℕ) :
    (∫ ω, Real.exp (t*pay k p N 1 ω) ∂law n) ≤ 1 := by
  induction N with
  | zero => simp [pay, pathPay]
  | succ N ih =>
    let u (w : Word n N) := t * pathPay k p N 1 w
    have he (ω : ℕ → Fin n) :
        t*pay k p (N+1) 1 ω = u (initialWord N ω) +
          if remaining k N 1 (initialWord N ω) ≠ 0 then t*p ((ω N).val+1) else 0 := by
      rw [pay_succ]
      change t * (pay k p N 1 ω + alive (queue k 1 N ω) * p ((ω N).val+1)) =
        t*pay k p N 1 ω + (if queue k 1 N ω ≠ 0 then t*p ((ω N).val+1) else 0)
      by_cases h : queue k 1 N ω = 0 <;> simp [alive, h, mul_add]
    simp_rw [he]
    rw [exp_step N u (fun x => t*p (x.val+1)) (fun w => remaining k N 1 w ≠ 0)]
    have hnon : 0 ≤ ∫ ω, if remaining k N 1 (initialWord N ω) ≠ 0 then
        Real.exp (u (initialWord N ω)) else 0 ∂law n :=
      integral_nonneg fun ω => by split <;> positivity
    apply le_trans _ ih
    have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hnon
    change (∫ ω, Real.exp (u (initialWord N ω)) ∂law n) + _ ≤
      (∫ ω, Real.exp (u (initialWord N ω)) ∂law n)
    linarith only [h]

lemma signed_tails [NeZero n] {k : ℕ} (hk : k < n) (sgn : ℝ)
    (hd : 0 < sgn*drift n k) :
    (∫⁻ ω, terminalPart (n := n) k (-sgn) 0 ω ∂law n) < ⊤ ∧
    (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) = ⊤ := by
  classical
  let d := sgn*drift n k/2
  have hd₀ : 0 < d := by dsimp [d]; positivity
  let p (x : ℕ) := d + (-sgn)*gain k x
  have hmean : avg (fun x : Fin n => p (x.val+1)) < 0 := by
    unfold p
    rw [avg_add, avg_const, avg_smul]
    change d + (-sgn)*avg (score k) < 0
    rw [one_roll_mean hk.le]
    dsimp [d]
    linarith
  obtain ⟨t, ht, htilt⟩ := avg_exp_small _ hmean
  let P (ω : ℕ → Fin n) :=
    (terminates k 1).indicator (fun ω => ENNReal.ofReal
      (Real.exp (t*(d*(firstHit k 1 ω : ℝ)+(-sgn)*cash k ω)))) ω
  have hP : (∫⁻ ω, P ω ∂law n) ≤ 1 := by
    let F (N : ℕ) (ω : ℕ → Fin n) := ENNReal.ofReal (Real.exp (t*pay k p N 1 ω))
    have hm (N : ℕ) : Measurable (F N) :=
      (Real.continuous_exp.measurable.comp ((pay_meas k p 1 N).const_mul t)).ennreal_ofReal
    have hF (N : ℕ) : (∫⁻ ω, F N ω ∂law n) ≤ 1 := by
      have hh := tilt_bound k p t htilt N
      unfold F
      have hi : Integrable (fun ω : ℕ → Fin n => Real.exp (t*pay k p N 1 ω)) (law n) :=
        prefix_integrable N (fun w => Real.exp (t*pathPay k p N 1 w))
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun ω => (Real.exp_pos _).le), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hh
    calc
      _ ≤ ∫⁻ ω, liminf (fun N => F N ω) atTop ∂law n := by
        apply lintegral_mono
        intro ω
        change P ω ≤ liminf (fun N => F N ω) atTop
        by_cases hw : ω ∈ terminates k 1
        · have he := (term_iff k 1 ω).1 hw
          have hev := pay_eventually_stop k p ω he
          have hp : pay k p (firstHit k 1 ω) 1 ω = d*(firstHit k 1 ω : ℝ) + (-sgn)*cash k ω := by
            rw [show p = (fun x => d + (-sgn)*gain k x) from rfl, pay_linear,
              count_eq_min k 1 ω he, cash, firstHit_stop k 1 ω he, min_self]
          have hc : Tendsto (fun N => F N ω) atTop (𝓝 (P ω)) := by
            apply tendsto_const_nhds.congr'
            filter_upwards [hev] with N hN
            simp [P, F, hN, hp, Set.indicator_of_mem hw]
          rw [hc.liminf_eq]
        · simp [P, Set.indicator_of_notMem hw]
      _ ≤ liminf (fun N => ∫⁻ ω, F N ω ∂law n) atTop := lintegral_liminf_le hm
      _ ≤ 1 := liminf_le_of_frequently_le (Frequently.of_forall hF)
  have hc : (ENNReal.ofReal t⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb : (∫⁻ ω, ENNReal.ofReal t⁻¹ * P ω ∂law n) ≤ ENNReal.ofReal t⁻¹ := by
    rw [lintegral_const_mul' _ _ hc]
    calc
      _ ≤ ENNReal.ofReal t⁻¹ * 1 := by gcongr
      _ = _ := mul_one _
  have haux (ω : ℕ → Fin n) (hw : ω ∈ terminates k 1) :
      ENNReal.ofReal (d*(firstHit k 1 ω : ℝ)+(-sgn)*cash k ω) ≤
        ENNReal.ofReal t⁻¹ * P ω := by
    dsimp only [P]
    rw [Set.indicator_of_mem hw, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he := Real.add_one_le_exp (t*(d*(firstHit k 1 ω : ℝ)+(-sgn)*cash k ω))
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ ht).2
    linarith
  have hterm (a : ℝ) (b : ℝ≥0∞) (ω : ℕ → Fin n) (hw : ω ∈ terminates k 1) :
      terminalPart k a b ω = ENNReal.ofReal (a*cash k ω) := by
    simp [terminalPart, onInfinite, hw, cash_stop k ω ((term_iff k 1 ω).1 hw)]
  constructor
  · apply lt_of_le_of_lt (lintegral_mono (g := fun ω => ENNReal.ofReal t⁻¹ * P ω) ?_)
      (lt_of_le_of_lt hb (lt_top_iff_ne_top.mpr hc))
    intro ω
    by_cases hw : ω ∈ terminates k 1
    · rw [hterm _ _ _ hw]
      exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (mul_nonneg hd₀.le (Nat.cast_nonneg _)))).trans
        (haux ω hw)
    · simp [terminalPart, onInfinite, hw]
  · have hm : Measurable (fun ω => ENNReal.ofReal t⁻¹ * P ω) := by
      apply measurable_const.mul
      apply Measurable.indicator _ (term_meas k 1)
      have hh : Measurable (fun ω : ℕ → Fin n => (firstHit k 1 ω : ℝ)) := by
        have hcast : Measurable (fun j : ℕ => (j:ℝ)) := measurable_of_countable _
        exact hcast.comp (lifetime_meas k 1).ennreal_toReal.nat_floor
      exact (Real.continuous_exp.measurable.comp
        (((hh.const_mul d).add ((cash_meas k).const_mul (-sgn))).const_mul t)).ennreal_ofReal
    have he : (∫⁻ ω, ENNReal.ofReal d * lifetime k 1 ω ∂law n) = ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lifetime_infty hk,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd₀).ne']
    have hle : (∫⁻ ω, ENNReal.ofReal d * lifetime k 1 ω ∂law n) ≤
        (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) +
        ∫⁻ ω, ENNReal.ofReal t⁻¹ * P ω ∂law n := by
      rw [← lintegral_add_right _ hm]
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal d * lifetime k 1 ω ≤
        terminalPart k sgn ⊤ ω + ENNReal.ofReal t⁻¹ * P ω
      by_cases hw : ω ∈ terminates k 1
      · have hh := (term_iff k 1 ω).1 hw
        rw [hterm _ _ _ hw, lifetime_on_stop k 1 ω hh, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hd₀.le, ← firstHit_stop k 1 ω hh]
        calc
          _ = ENNReal.ofReal ((sgn*cash k ω)+(d*(firstHit k 1 ω : ℝ)+(-sgn)*cash k ω)) := by
            congr 1; ring
          _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add_right (haux ω hw) _)
      · simp [terminalPart, onInfinite, hw]
    rw [he, top_le_iff, ENNReal.add_eq_top] at hle
    exact hle.resolve_right (ne_of_lt (lt_of_le_of_lt hb (lt_top_iff_ne_top.mpr hc)))

def upperWalk (w : Fin n → ℝ) (A : ℝ) : (N : ℕ) → Word n N → ℝ
  | 0, _ => 0
  | N+1, v =>
    let u := upperWalk w A N (fun i => v i.castSucc)
    u + if u < A then w (v (Fin.last N)) else 0

def upperHit (w : Fin n → ℝ) (A : ℝ) : Set (ℕ → Fin n) :=
  {ω | ∃ N, A ≤ partialSum w N ω}

lemma upperHit_meas (w : Fin n → ℝ) (A : ℝ) : MeasurableSet (upperHit w A) := by
  have he : upperHit w A = ⋃ N : ℕ, {ω | A ≤ partialSum w N ω} := by
    ext ω
    simp [upperHit]
  rw [he]
  apply MeasurableSet.iUnion
  intro N
  exact ((measurable_of_finite (fun v : Word n N => ∑ i, w (v i))).comp (prefix_meas N))
    measurableSet_Ici

lemma upperWalk_survive (w : Fin n → ℝ) (A : ℝ) (ω : ℕ → Fin n)
    (hω : ω ∉ upperHit w A) (N : ℕ) :
    upperWalk w A N (initialWord N ω) = partialSum w N ω := by
  induction N with
  | zero => simp [upperWalk, partialSum]
  | succ N ih =>
    change upperWalk w A N (initialWord N ω) +
      (if upperWalk w A N (initialWord N ω) < A then w (ω N) else 0) = _
    rw [ih, if_pos (lt_of_not_ge (fun h => hω ⟨N,h⟩)), sum_partial, sum_partial,
      Finset.sum_range_succ]

lemma upperWalk_bound (w : Fin n → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ x, w x ≤ B) (N : ℕ) (v : Word n N) :
    upperWalk w A N v ≤ A+B := by
  induction N with
  | zero => exact add_nonneg hA hB
  | succ N ih =>
    simp only [upperWalk]
    split_ifs with h
    · exact add_le_add h.le (hw _)
    · simpa only [add_zero] using ih _

lemma exp_avg_large [NeZero n] (w : Fin n → ℝ) (hw : avg w = 0)
    (hnz : ∃ x, w x ≠ 0) {t : ℝ} (ht : 0 < t) :
    1 < avg (fun x => Real.exp (t*w x)) := by
  have he : avg (fun x => t*w x + 1) = 1 := by rw [avg_add, avg_smul, hw, mul_zero, avg_const, zero_add]
  rw [← he]
  unfold avg
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hn)
  apply Finset.sum_lt_sum
  · intro x hx
    exact Real.add_one_le_exp _
  · obtain ⟨x, hx⟩ := hnz
    exact ⟨x, Finset.mem_univ _, Real.add_one_lt_exp (mul_ne_zero ht.ne' hx)⟩

lemma upperHit_ae [NeZero n] (w : Fin n → ℝ) (hw : avg w = 0)
    (hnz : ∃ x, w x ≠ 0) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᵐ ω ∂law n, ω ∈ upperHit w A := by
  classical
  let B : ℝ := ∑ x, |w x|
  have hB : 0 ≤ B := Finset.sum_nonneg fun x _ => abs_nonneg (w x)
  have hwB (x : Fin n) : w x ≤ B :=
    (le_abs_self _).trans (Finset.single_le_sum (fun y _ => abs_nonneg (w y)) (Finset.mem_univ x))
  let p := (law n).real (upperHit w A)
  have hp (t : ℝ) (ht : 0 < t) : 1 ≤ Real.exp (t*(A+B))*p := by
    let u (N : ℕ) (v : Word n N) := t * upperWalk w A N v
    let c := avg (fun x => Real.exp (t*w x))-1
    let K := Real.exp (t*(A+B))
    let F (N : ℕ) := ∫ ω, Real.exp (u N (initialWord N ω)) ∂law n
    let G (N : ℕ) := ∫ ω, if upperWalk w A N (initialWord N ω) < A then
        Real.exp (u N (initialWord N ω)) else 0 ∂law n
    have hc : 0 < c := sub_pos.mpr (exp_avg_large w hw hnz ht)
    have hstep (N : ℕ) : F (N+1) = F N+c*G N := by
      unfold F
      have he (ω : ℕ → Fin n) : u (N+1) (initialWord (N+1) ω) =
          u N (initialWord N ω) +
          if upperWalk w A N (initialWord N ω) < A then t*w (ω N) else 0 := by
        let y := upperWalk w A N (initialWord N ω)
        change t * (y + (if y < A then w (ω N) else 0)) =
          t * y + (if y < A then t * w (ω N) else 0)
        by_cases hy : y < A
        · rw [if_pos hy, if_pos hy, mul_add]
        · rw [if_neg hy, if_neg hy, add_zero, add_zero]
      simp_rw [he]
      exact exp_step N (u N) (fun x => t*w x) (fun v => upperWalk w A N v < A)
    have hg (N : ℕ) : 0 ≤ G N := integral_nonneg fun _ => by split <;> positivity
    have hF (N : ℕ) : 1 ≤ F N := by
      induction N with
      | zero => simp [F, u, upperWalk]
      | succ N ih => rw [hstep]; exact ih.trans (le_add_of_nonneg_right (mul_nonneg hc.le (hg N)))
    have hpoint (N : ℕ) (ω : ℕ → Fin n) : Real.exp (u N (initialWord N ω)) ≤ K := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (upperWalk_bound w A B hA hB hwB N _) ht.le
    have hK (N : ℕ) : F N ≤ K := by
      have hi := integral_mono (prefix_integrable N (fun v => Real.exp (u N v)))
        (integrable_const K) (hpoint N)
      simpa using hi
    have hFG (N : ℕ) : F N ≤ K*p+G N := by
      let S := upperHit w A
      have hS : MeasurableSet S := upperHit_meas w A
      have h := integral_indicator_one hS
      change F N ≤ K*((law n).real S) + G N
      rw [← h, ← integral_const_mul, ← integral_add (((integrable_const (1:ℝ)).indicator hS).const_mul K)
        (prefix_integrable N (fun v => if upperWalk w A N v < A then Real.exp (u N v) else 0))]
      apply integral_mono (prefix_integrable N (fun v => Real.exp (u N v)))
        ((((integrable_const (1:ℝ)).indicator hS).const_mul K).add
          (prefix_integrable N (fun v => if upperWalk w A N v < A then Real.exp (u N v) else 0)))
      intro ω
      change Real.exp (u N (initialWord N ω)) ≤ K*S.indicator (fun _ => (1:ℝ)) ω +
        (if upperWalk w A N (initialWord N ω) < A then Real.exp (u N (initialWord N ω)) else 0)
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, mul_one]
        exact (hpoint N ω).trans (le_add_of_nonneg_right (by split <;> positivity))
      · have hh : upperWalk w A N (initialWord N ω) < A := by
          rw [upperWalk_survive w A ω hω]
          exact lt_of_not_ge (fun h => hω ⟨N,h⟩)
        simp [Set.indicator_of_notMem hω, hh]
    by_contra! h
    have ha : 0 < c*(1-K*p) := mul_pos hc (by linarith : 0 < 1-K*p)
    have hlin (N : ℕ) : 1 + N*(c*(1-K*p)) ≤ F N := by
      induction N with
      | zero => simpa using hF 0
      | succ N ih =>
        rw [hstep, Nat.cast_succ, add_mul, one_mul]
        have hl : 1-K*p ≤ G N := by linarith only [hF N, hFG N]
        linarith only [ih, mul_le_mul_of_nonneg_left hl hc.le]
    obtain ⟨N, hN⟩ := exists_nat_gt ((K-1)/(c*(1-K*p)))
    linarith only [(div_lt_iff₀ ha).1 hN, hlin N, hK N]
  have hp₁ : 1 ≤ p := by
    by_contra! hp₁
    have hC : Continuous (fun t : ℝ => Real.exp (t*(A+B))*p) := by fun_prop
    have h0 : Real.exp ((0:ℝ)*(A+B))*p < 1 := by simpa using hp₁
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
      (hC.continuousAt.tendsto.eventually_lt_const h0)
    have hh : (ε/2 : ℝ) ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    exact (not_lt_of_ge (hp (ε/2) (by positivity))) (hb hh)
  have he : law n (upperHit w A) = 1 := by
    have hle : law n (upperHit w A) ≤ 1 := by
      simpa using (measure_mono (μ := law n) (Set.subset_univ (upperHit w A)))
    refine le_antisymm hle ?_
    have h := ENNReal.ofReal_le_ofReal hp₁
    rwa [ENNReal.ofReal_one, show p = ((law n) (upperHit w A)).toReal from rfl,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  rw [ae_iff]
  change law n (upperHit w A)ᶜ = 0
  rw [measure_compl (upperHit_meas w A) (measure_ne_top _ _), measure_univ, he, tsub_self]

lemma possible_above (w : Fin n → ℝ) (ω : ℕ → Fin n)
    (h : ∀ m : ℕ, ω ∈ upperHit w m) (a : ℝ) :
    ∃ᶠ N in atTop, a ≤ partialSum w N ω := by
  rw [frequently_atTop]
  intro L
  obtain ⟨m, hm⟩ := exists_nat_gt (max a (∑ i ∈ Finset.range L, |partialSum w i ω|))
  obtain ⟨N, hN⟩ := h m
  have hle : L ≤ N := by
    by_contra! hh
    have hs : partialSum w N ω ≤ ∑ i ∈ Finset.range L, |partialSum w i ω| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |partialSum w i ω|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hh))
    linarith [le_max_right a (∑ i ∈ Finset.range L, |partialSum w i ω|)]
  exact ⟨N, hle, (le_max_left _ _).trans (hm.le.trans hN)⟩

lemma oscillate [NeZero n] {k : ℕ} (hk₁ : 1 ≤ k) (hk : k ≤ n) (hd : drift n k = 0) :
    ∀ᵐ ω ∂law n,
      let S := fun N => (partialSum (score k) N ω : EReal)
      limsup S atTop = ⊤ ∧ liminf S atTop = ⊥ ∧ ¬∃ y : EReal, Tendsto S atTop (𝓝 y) := by
  let w := score (n := n) k
  have hw : avg w = 0 := (one_roll_mean hk).trans hd
  have hwn : avg (fun x => -w x) = 0 := by
    have he := avg_smul (-1) w
    simpa [hw] using he
  let x : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hx : w x = 1 := by simpa [w, x, score, gain, if_pos hk₁]
  have h₁ := ae_all_iff.2 (fun m : ℕ =>
    upperHit_ae w hw ⟨x, by simp [hx]⟩ m (Nat.cast_nonneg m))
  have h₂ := ae_all_iff.2 (fun m : ℕ =>
    upperHit_ae (fun x => -w x) hwn ⟨x, by simp [hx]⟩ m (Nat.cast_nonneg m))
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  dsimp only
  let S := fun N => (partialSum w N ω : EReal)
  change limsup S atTop = ⊤ ∧ liminf S atTop = ⊥ ∧ _
  have hs (a : ℝ) : (a : EReal) ≤ limsup S atTop := by
    exact le_limsup_of_frequently_le
      ((possible_above w ω hω₁ a).mono fun N hN => EReal.coe_le_coe_iff.mpr hN)
      ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  have hi (a : ℝ) : liminf S atTop ≤ (a : EReal) := by
    refine liminf_le_of_frequently_le ?_ ⟨⊥, Eventually.of_forall fun _ => bot_le⟩
    refine (possible_above (fun x => -w x) ω hω₂ (-a)).mono fun N hN => ?_
    apply EReal.coe_le_coe_iff.mpr
    simp only [partialSum, Finset.sum_neg_distrib] at hN ⊢
    linarith
  have hsup : limsup S atTop = ⊤ := by
    by_contra! h
    obtain ⟨r, hr⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
    exact (not_lt_of_ge (hs r)) hr.1
  have hinf : liminf S atTop = ⊥ := by
    by_contra! h
    obtain ⟨r, hr⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr h)
    exact (not_lt_of_ge (hi r)) hr.2
  exact ⟨hsup, hinf, fun ⟨y, hy⟩ => by
    have h := hy.limsup_eq
    have h' := hy.liminf_eq
    change limsup S atTop = y at h
    change liminf S atTop = y at h'
    rw [hsup] at h
    rw [hinf] at h'
    exact top_ne_bot (h.trans h'.symm)⟩

lemma harmonic_top : (∑' m : ℕ, ENNReal.ofReal (1 / ((m : ℝ)+1))) = ⊤ := by
  let f (m : ℕ) : ℝ≥0 := (m+1 : ℝ≥0)⁻¹
  have he (m : ℕ) : ENNReal.ofReal (1 / ((m : ℝ)+1)) = (f m : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    simp [f]
  simp_rw [he]
  by_contra h
  have hs := ENNReal.tsum_coe_ne_top_iff_summable.1 h
  have hreal := NNReal.summable_coe.2 hs
  have hshift : Summable (fun m : ℕ => ((m : ℝ)+1)⁻¹) := by simpa [f] using hreal
  have hu : Summable (fun m : ℕ => (m : ℝ)⁻¹) :=
    (summable_nat_add_iff 1).1 (by simpa [Nat.cast_add] using hshift)
  exact Real.not_summable_natCast_inv hu

lemma both_critical_tails :
    ((∫⁻ ω, ENNReal.ofReal (cash (n:=3) 2 ω) ∂law 3)=⊤ ∧
      (∫⁻ ω, ENNReal.ofReal (-(cash (n:=3) 2 ω)) ∂law 3)=⊤) := by
  classical
  have H (s : ℤ) (hs : s = 1 ∨ s = -1) :
      (∫⁻ ω, ENNReal.ofReal ((s:ℝ)*cash (n := 3) 2 ω) ∂law 3) = ⊤ := by
    let j (m : ℕ) : ℤ := s*((m:ℤ)+1)
    let A (m : ℕ) : Set (ℕ → Fin 3) := {ω | cash 2 ω = (j m : ℝ)}
    let g (m : ℕ) (ω : ℕ → Fin 3) := (A m).indicator (fun _ => (m+1 : ℝ≥0∞)) ω
    let c : ℝ := 6*Real.sqrt 3/(225*Real.pi)
    have hc : 0 < c := by unfold c; positivity
    have hh (m : ℕ) : MeasurableSet (A m) := (cash_meas 2) (measurableSet_singleton _)
    have hinj : Function.Injective j := by
      rcases hs with rfl | rfl <;> intro i l h <;> dsimp [j] at h <;> omega
    have hg (ω : ℕ → Fin 3) : (∑' m, g m ω) ≤ ENNReal.ofReal ((s:ℝ)*cash 2 ω) := by
      by_cases h : ∃ m, ω ∈ A m
      · obtain ⟨m, hm⟩ := h
        have huniq (i : ℕ) (hi : i ≠ m) : g i ω = 0 := by
          apply Set.indicator_of_notMem
          intro h
          apply hi
          apply hinj
          have h₁ : cash 2 ω = (j i : ℝ) := h
          have h₂ : cash 2 ω = (j m : ℝ) := hm
          exact_mod_cast h₁.symm.trans h₂
        rw [tsum_eq_single m huniq]
        dsimp only [g]
        rw [Set.indicator_of_mem hm]
        rw [show cash 2 ω = (j m : ℝ) from hm]
        rcases hs with rfl | rfl <;> push_cast <;> simp [j, ENNReal.ofReal_add]
      · have hz (m : ℕ) : g m ω = 0 := Set.indicator_of_notMem (fun hm => h ⟨m,hm⟩) _
        simp [hz]
    have hbound (m : ℕ) : ENNReal.ofReal c * ENNReal.ofReal (1 / ((m:ℝ)+1)) ≤
        ∫⁻ ω, g m ω ∂law 3 := by
      dsimp only [g]
      rw [lintegral_indicator_const (hh m)]
      have hm : law 3 (A m) = ENNReal.ofReal ((law 3).real (A m)) := by
        simp [Measure.real_def, ENNReal.ofReal_toReal, measure_ne_top]
      rw [hm, show (law 3).real (A m) = _ from cash_mass (j m)]
      let r : ℝ := (m:ℝ)+1
      have hr : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hj : (j m : ℝ) = (s:ℝ)*r := by simp [j, r]
      have hD : 0 < 9*(2*(j m : ℝ)-3)^2-1 ∧ 9*(2*(j m : ℝ)-3)^2-1 ≤ 225*r^2 := by
        rw [hj]
        rcases hs with rfl | rfl <;> push_cast
        · rcases Nat.eq_zero_or_pos m with h0 | hpos
          · have h : r = 1 := by simp [r, h0]
            norm_num [h]
          · have h : 2 ≤ r := by dsimp [r]; exact_mod_cast (show 2 ≤ m+1 by omega)
            constructor <;> nlinarith [sq_nonneg (r-2)]
        · constructor <;> nlinarith [sq_nonneg (r-1)]
      have hcast : ((m : ℝ≥0∞)+1) = ENNReal.ofReal r := by
        simp [r, ENNReal.ofReal_add, Nat.cast_nonneg]
      rw [hcast, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by linarith : 0 ≤ r)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [c]
      change 6*Real.sqrt 3/(225*Real.pi) * (1/r) ≤
        r*(6*Real.sqrt 3/(Real.pi*(9*(2*(j m : ℝ)-3)^2-1)))
      have hp := Real.pi_pos
      have h := div_le_div_of_nonneg_left (show 0 ≤ 6*Real.sqrt 3 by positivity)
        (mul_pos hp hD.1)
        (show Real.pi*(9*(2*(j m : ℝ)-3)^2-1) ≤ 225*Real.pi*r^2 by
          calc
            _ ≤ Real.pi*(225*r^2) := mul_le_mul_of_nonneg_left hD.2 hp.le
            _ = _ := by ring)
      calc
        _ = r*(6*Real.sqrt 3/(225*Real.pi*r^2)) := by
          field_simp [Real.pi_ne_zero, show r ≠ 0 by linarith]
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by linarith)
    apply top_le_iff.mp
    calc
      ⊤ = ∑' m : ℕ, ENNReal.ofReal c * ENNReal.ofReal (1 / ((m:ℝ)+1)) := by
        rw [ENNReal.tsum_mul_left, harmonic_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
      _ ≤ ∑' m, ∫⁻ ω, g m ω ∂law 3 := ENNReal.tsum_le_tsum hbound
      _ = ∫⁻ ω, ∑' m, g m ω ∂law 3 :=
        (lintegral_tsum (f := g) (fun m => (measurable_const.indicator (hh m)).aemeasurable)).symm
      _ ≤ _ := lintegral_mono hg
  exact ⟨by simpa using H 1 (Or.inl rfl), by simpa using H (-1) (Or.inr rfl)⟩

lemma finite_iff [NeZero n] {k : ℕ} (hk₁ : 1 ≤ k) (hk : k ≤ n) :
    finitePositive n k ↔ k = n := by
  constructor
  · intro h
    by_contra hne
    have hlt : k < n := lt_of_le_of_ne hk hne
    have he : n-1 ≤ k := by
      apply (q_eq_one hk₁ hk).mp
      rw [← term_eq_q hk]
      have hnull := ae_iff.mp h.1
      change law n (terminates k 1)ᶜ = 0 at hnull
      have he := measure_add_measure_compl (μ := law n) (term_meas k 1)
      rw [hnull, add_zero, measure_univ] at he
      simp [Measure.real_def, he]
    have hfin (a : ℝ) : (∫⁻ ω, ENNReal.ofReal (a*cash k ω) ∂law n) < ⊤ := by
      have hi := (h.2.1.const_mul a).hasFiniteIntegral
      apply lt_of_le_of_lt (lintegral_mono (fun ω => ?_)) hi
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    by_cases hz : drift n k = 0
    · have hkn : k+1 = n := by omega
      have hh : (k : ℝ)+1 = n := by exact_mod_cast hkn
      have hd : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have h3 : n = 3 := by
        unfold drift at hz
        have h := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
        rw [show 2*(k:ℝ)*(k+1)-(n:ℝ)*(n+1) = n*(n-3) by
          rw [show (k:ℝ) = (n:ℝ)-1 by linarith only [hh]]; ring] at h
        have h' := (mul_eq_zero.mp h).resolve_left hd
        exact_mod_cast (sub_eq_zero.mp h')
      subst n
      have hk₂ : k = 2 := by omega
      subst k
      have hf := hfin 1
      simp [both_critical_tails.1] at hf
    · have ht := (signed_tails hlt (drift n k) (mul_self_pos.mpr hz)).2
      have hh : (fun ω => terminalPart k (drift n k) ⊤ ω) =ᵐ[law n]
          (fun ω => ENNReal.ofReal (drift n k * cash k ω)) := by
        filter_upwards [h.1] with ω hw
        simp [terminalPart, onInfinite, hw, cash_stop k ω ((term_iff k 1 ω).1 hw)]
      rw [lintegral_congr_ae hh] at ht
      exact (hfin _).ne ht
  · rintro rfl
    exact cash_integral_all_win

lemma threshold_pos (n : ℕ) : 1 ≤ threshold n := by
  unfold threshold
  have h : 1 ≤ Nat.sqrt (2*n*(n+1)+1) := Nat.le_sqrt.mpr (by omega)
  omega

end

end RollGame

open RollGame

theorem OMA.solution : type_of% @OMA.S_mo_379086.main := by
  refine ⟨?_, ?_, cash_mass, both_critical_tails⟩
  · intro n k hk₁ hk
    haveI : NeZero n := ⟨by omega⟩
    refine ⟨finite_iff hk₁ hk, term_eq_q hk, ?_, ?_, fun h => lifetime_infty h,
      fun h s hs => signed_tails h s hs, oscillate hk₁ hk⟩
    · rw [term_eq_q hk]
      exact q_eq_one hk₁ hk
    · intro N
      rw [stopped_mean, show (fun x : Fin n => gain k (x.val+1)) = score k from rfl,
        one_roll_mean hk, mul_pos_iff_of_pos_right (first_positive_count k N), threshold_iff]
  · intro n hn
    haveI : NeZero n := ⟨hn.ne'⟩
    refine ⟨threshold_pos n, threshold_iff.mp ?_, integral_all_win⟩
    unfold drift
    rw [show 2*(n:ℝ)*(n+1)-(n:ℝ)*(n+1) = n*(n+1) by ring]
    exact div_pos (by positivity) (by positivity)
