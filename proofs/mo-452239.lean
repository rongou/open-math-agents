import OMAStatements.S_mo_452239

open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace OMA
open S_mo_452239
noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)
instance unif_prob : IsProbabilityMeasure unif := by constructor; simp [unif, Real.volume_Icc]
instance unif_null : NullSingletonClass unif := by unfold unif; infer_instance
noncomputable def Q (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => unif)
instance (n : ℕ) : IsProbabilityMeasure (Q n) := by unfold Q; infer_instance

lemma ae_inj (n : ℕ) : ∀ᵐ z ∂Q (n+1), Function.Injective z := by
  have aux (i j : Fin (n+1)) : ∀ᵐ z ∂Q (n+1), z i = z j → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ _ => h)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    have hp : MeasurePreserving e (Q (n+1)) (unif.prod (Q n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unif) i
    let S : Set (ℝ × (Fin n → ℝ)) := {p | p.1 = p.2 k}
    have hS : MeasurableSet S := measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    have hnull : (unif.prod (Q n)) S = 0 := by
      rw [Measure.prod_apply hS]
      have hp' : MeasurePreserving (Function.eval k) (Q n) unif :=
        measurePreserving_eval (fun _ : Fin n => unif) k
      have hz (x : ℝ) : Q n (Prod.mk x ⁻¹' S) = 0 := by
        rw [show Prod.mk x ⁻¹' S = (Function.eval k) ⁻¹' ({x} : Set ℝ) by ext z; simp [S, eq_comm]]
        rw [hp'.measure_preimage (measurableSet_singleton x).nullMeasurableSet, measure_singleton]
      simp_rw [hz, lintegral_zero]
    filter_upwards [show ∀ᵐ z ∂Q (n+1), z ∉ e ⁻¹' S from by
      rw [ae_iff]
      simp only [not_not]
      change Q (n+1) (e ⁻¹' S) = 0
      exact (hp.measure_preimage hS.nullMeasurableSet).trans hnull] with z hz he
    exact (hz he).elim
  simpa only [Function.Injective, ae_all_iff] using (show ∀ i j, ∀ᵐ z ∂Q (n+1), z i = z j → i = j from aux)
def cell {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) := {z | StrictMono (z ∘ p.symm)}
lemma meas_cell {n : ℕ} (p : Equiv.Perm (Fin n)) : MeasurableSet (cell p) := by
  have h : cell p = ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {z : Fin n → ℝ | z (p.symm i) < z (p.symm j)} else univ := by
    ext z
    simp only [cell, mem_ofPred_eq, mem_iInter, StrictMono, Function.comp_apply]
    apply forall_congr'; intro i; apply forall_congr'; intro j
    split <;> simp_all
  rw [h]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))
  split
  · exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  · exact MeasurableSet.univ
lemma cell_lt {n : ℕ} {p : Equiv.Perm (Fin n)} {z : Fin n → ℝ} (hz : z ∈ cell p) (i j : Fin n) : z i < z j ↔ p i < p j := by
  have hm : StrictMono (z ∘ p.symm) := hz
  simpa using (hm.lt_iff_lt (a := p i) (b := p j))
lemma cell_inj {n : ℕ} {p : Equiv.Perm (Fin n)} {z : Fin n → ℝ} (hz : z ∈ cell p) : Function.Injective z := by
  intro i j he
  have hm : StrictMono (z ∘ p.symm) := hz
  apply p.injective
  apply hm.injective
  simpa using he
lemma cell_unique {n : ℕ} {p q : Equiv.Perm (Fin n)} {z : Fin n → ℝ} (hp : z ∈ cell p) (hq : z ∈ cell q) : p = q := by
  have hp' : StrictMono (z ∘ p.symm) := hp
  have hq' : StrictMono (z ∘ q.symm) := hq
  have h := Tuple.unique_monotone hp'.monotone hq'.monotone
  have hh : p.symm = q.symm := Equiv.ext fun i => cell_inj hp (congrFun h i)
  simpa using congrArg Equiv.symm hh
lemma cell_exists {n : ℕ} {z : Fin n → ℝ} (hz : Function.Injective z) : ∃ p, z ∈ cell p := by
  refine ⟨(Tuple.sort z).symm, ?_⟩
  change StrictMono (z ∘ (Tuple.sort z).symm.symm)
  rw [Equiv.symm_symm]
  exact (Tuple.monotone_sort z).strictMono_of_injective (hz.comp (Tuple.sort z).injective)
lemma cell_mass {n : ℕ} (p : Equiv.Perm (Fin n)) : Q n (cell p) = Q n (cell (Equiv.refl _)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) p
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => unif) p
  have he : e ⁻¹' cell (Equiv.refl _) = cell p := by
    ext z
    change StrictMono (e z ∘ (Equiv.refl _).symm) ↔ StrictMono (z ∘ p.symm)
    have heq : (e z ∘ (Equiv.refl _).symm) = z ∘ p.symm := by
      funext j
      change e z j = z (p.symm j)
      obtain ⟨i, rfl⟩ := p.surjective j
      simpa only [Equiv.symm_apply_apply] using (MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ => ℝ) z i)
    rw [heq]
  rw [← he]
  exact h.measure_preimage (meas_cell _).nullMeasurableSet
lemma mass_count {n : ℕ} (P : Equiv.Perm (Fin (n+1)) → Prop) [DecidablePred P] (S : Set (Fin (n+1) → ℝ))
    (hS : ∀ p z, z ∈ cell p → (z ∈ S ↔ P p)) :
    (Q (n+1) S).toReal = ((Finset.univ.filter P).card : ℝ) * (Q (n+1) (cell (Equiv.refl _))).toReal := by
  have he : S =ᵐ[Q (n+1)] ⋃ p ∈ Finset.univ.filter P, cell p := by
    filter_upwards [ae_inj n] with z hz
    obtain ⟨p,hp⟩ := cell_exists hz
    apply propext
    change z ∈ S ↔ z ∈ ⋃ q ∈ Finset.univ.filter P, cell q
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hs => ⟨p, (hS p z hp).mp hs, hp⟩, fun ⟨q,hq,hzq⟩ => (hS q z hzq).mpr hq⟩
  rw [measure_congr he, measure_biUnion_finset]
  · simp_rw [cell_mass]
    simp [nsmul_eq_mul, ENNReal.toReal_mul]
  · intro p hp q hq hpq
    exact Set.disjoint_left.mpr fun z hz hz' => hpq (cell_unique hz hz')
  · exact fun p _ => meas_cell p
lemma cell_nonzero (n : ℕ) : (Q (n+1) (cell (Equiv.refl _))).toReal ≠ 0 := by
  have h := mass_count (n := n) (fun _ => True) univ (fun _ _ _ => by simp)
  intro hh
  simp [hh] at h

def edges (n : ℕ) : Set (Fin (n+1) → ℝ) := {z | ∀ j : Fin n, z j.castSucc + z j.succ < 1}
lemma meas_edges (n : ℕ) : MeasurableSet (edges n) := by
  have he : edges n = ⋂ j : Fin n, {z : Fin (n+1) → ℝ | z j.castSucc + z j.succ < 1} := by ext z; simp [edges]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_lt ((measurable_pi_apply j.castSucc).add (measurable_pi_apply j.succ)) measurable_const)
lemma unif_reflect : MeasurePreserving (fun x : ℝ => 1-x) unif unif := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  rw [show (fun x : ℝ => 1-x) ⁻¹' Icc 0 1 = Icc 0 1 by
    ext y
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h' <;> constructor <;> linarith [h'.1,h'.2]] at h
  exact h
noncomputable def fold (b : ℕ) (x : ℝ) : ℝ := if b % 2 = 0 then x else 1-x
lemma fold_pres (b : ℕ) : MeasurePreserving (fold b) unif unif := by
  unfold fold
  split
  · exact MeasurePreserving.id unif
  · exact unif_reflect
lemma fold_lt (b : ℕ) (x y : ℝ) : fold b x + fold (b+1) y < 1 ↔ if b % 2 = 0 then x < y else y < x := by
  unfold fold
  by_cases hb : b % 2 = 0
  · rw [if_pos hb, if_pos hb, if_neg (by omega : ¬(b+1)%2=0)]
    constructor <;> intro h <;> linarith
  · rw [if_neg hb, if_neg hb, if_pos (by omega : (b+1)%2=0)]
    constructor <;> intro h <;> linarith
noncomputable def flip {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ := fun j => fold j.val (z j)
lemma flip_pres (n : ℕ) : MeasurePreserving (flip (n := n)) (Q n) (Q n) :=
  measurePreserving_pi _ _ (fun j => fold_pres j.val)
abbrev cs {n : ℕ} (x : ℝ) (z : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons (α := fun _ => ℝ) x z
lemma split_Q {n : ℕ} {S : Set (Fin (n+1) → ℝ)} (hS : MeasurableSet S) :
    Q (n+1) S = ∫⁻ y, Q n (cs y ⁻¹' S) ∂unif := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unif) 0
  change MeasurePreserving e (Q (n+1)) (unif.prod (Q n)) at h
  have hs : e ⁻¹' (e.symm ⁻¹' S) = S := by ext a; simp
  rw [← hs, ← Measure.map_apply e.measurable (hS.preimage e.symm.measurable), h.map_eq,
    Measure.prod_apply (hS.preimage e.symm.measurable)]
  apply lintegral_congr
  intro y
  congr 1
lemma meas_tail (n : ℕ) : Measurable (fun z : Fin (n+1) → ℝ => z ∘ Fin.succ) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _
lemma tail_mass {n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    Q (n+1) ((fun z : Fin (n+1) → ℝ => z ∘ Fin.succ) ⁻¹' S) = Q n S := by
  rw [split_Q (hS.preimage (meas_tail n))]
  have H (y : ℝ) : cs y ⁻¹' ((fun z : Fin (n+1) → ℝ => z ∘ Fin.succ) ⁻¹' S) = S := by
    ext z; rfl
  simp_rw [H, lintegral_const, measure_univ, mul_one]
lemma ranked_follow {s : ℕ} {p : Equiv.Perm (Fin (s+2))} {z : Fin (s+2) → ℝ} (hz : z ∈ cell p) :
    flip z ∘ Fin.succ ∈ edges s ↔ Follow p := by
  change (∀ j : Fin s, fold _ (z _) + fold _ (z _) < 1) ↔ Follow p
  unfold Follow
  have H (j : Fin s) : (fold (j.val+1) (z j.castSucc.succ) + fold (j.val+1+1) (z j.succ.succ) < 1) ↔
      (rk p (j.val+2) < rk p (j.val+1) ↔ j.val % 2 = 0) := by
    rw [fold_lt]
    have h1 : j.val + 1 < s + 2 := by omega
    have h2 : j.val + 2 < s + 2 := by omega
    simp only [rk, dif_pos h1, dif_pos h2]
    change (if (j.val+1)%2=0 then z j.castSucc.succ < z j.succ.succ else z j.succ.succ < z j.castSucc.succ) ↔
      (p j.succ.succ < p j.castSucc.succ ↔ j.val % 2 = 0)
    rw [cell_lt hz, cell_lt hz]
    have hn : p j.castSucc.succ ≠ p j.succ.succ := by
      intro h
      have hv := congrArg Fin.val (p.injective h)
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      omega
    by_cases h : j.val % 2 = 0
    · simp [h, show ¬(j.val+1)%2=0 by omega]
    · simp [h, show (j.val+1)%2=0 by omega, not_lt, le_iff_lt_or_eq, hn]
  exact ⟨fun h k hk => (H ⟨k,hk⟩).mp (h ⟨k,hk⟩), fun h j => (H j).mpr (h j.val j.isLt)⟩
lemma ranked_both {s : ℕ} {p : Equiv.Perm (Fin (s+2))} {z : Fin (s+2) → ℝ} (hz : z ∈ cell p) :
    flip z ∈ edges (s+1) ↔ Follow p ∧ rk p 0 < rk p 1 := by
  change (∀ j : Fin (s+1), flip z j.castSucc + flip z j.succ < 1) ↔ _
  rw [Fin.forall_fin_succ]
  have h0 : flip z (0 : Fin (s+1)).castSucc + flip z (0 : Fin (s+1)).succ < 1 ↔ rk p 0 < rk p 1 := by
    change fold 0 (z _) + fold (0+1) (z _) < 1 ↔ _
    rw [fold_lt]
    simp only [Nat.zero_mod, if_true, cell_lt hz, rk, dif_pos (show 0 < s+2 by omega), dif_pos (show 1 < s+2 by omega)]
    rw [show (0 : Fin (s+1)).castSucc = (⟨0, by omega⟩ : Fin (s+2)) by apply Fin.ext; simp,
        show (0 : Fin (s+1)).succ = (⟨1, by omega⟩ : Fin (s+2)) by apply Fin.ext; simp]
    rfl
  have ht := ranked_follow hz
  change (∀ j : Fin s, flip z j.castSucc.succ + flip z j.succ.succ < 1) ↔ Follow p at ht
  simp only [h0, Fin.castSucc_succ, ht, and_comm]
lemma a_Q (s : ℕ) : (a s : ℝ) = (Q (s+2) (edges (s+1))).toReal / (Q (s+1) (edges s)).toReal := by
  classical
  have hA := mass_count (fun p : Equiv.Perm (Fin (s+2)) => Follow p ∧ rk p 0 < rk p 1)
    (flip ⁻¹' edges (s+1)) (fun p z h => ranked_both h)
  have hB := mass_count (fun p : Equiv.Perm (Fin (s+2)) => Follow p)
    (flip ⁻¹' ((fun z : Fin (s+2) → ℝ => z ∘ Fin.succ) ⁻¹' edges s)) (fun p z h => ranked_follow h)
  rw [(flip_pres _).measure_preimage (meas_edges _).nullMeasurableSet] at hA
  rw [(flip_pres _).measure_preimage ((meas_edges _).preimage (meas_tail _)).nullMeasurableSet, tail_mass (meas_edges _)] at hB
  change _ = (A s : ℝ) * _ at hA
  change _ = (B s : ℝ) * _ at hB
  rw [hA, hB, mul_div_mul_right _ _ (cell_nonzero (s+1))]
  simp [a]

noncomputable def F : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => ∫ y in (0:ℝ)..(1-x), F n y
lemma F_cont (n : ℕ) : Continuous (F n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (intervalIntegral.continuous_primitive (fun a b => ih.intervalIntegrable a b) 0).comp (show Continuous (fun x : ℝ => 1-x) by fun_prop)
lemma F_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ F n x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    apply intervalIntegral.integral_nonneg (by linarith [hx.2])
    intro y hy
    exact ih ⟨hy.1, by linarith [hy.2, hx.1]⟩
lemma restrict_unif {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    unif.restrict (Iio (1-x)) = volume.restrict (Ioc 0 (1-x)) := by
  rw [restrict_Iio_eq_restrict_Iic, unif, Measure.restrict_restrict measurableSet_Iic]
  rw [show Iic (1-x) ∩ Icc (0:ℝ) 1 = Icc 0 (1-x) by ext y; simp; grind, restrict_Ioc_eq_restrict_Icc]
lemma lin_F (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∫⁻ y in Iio (1-x), ENNReal.ofReal (F n y) ∂unif) = ENNReal.ofReal (F (n+1) x) := by
  rw [restrict_unif hx]
  have hi := (F_cont n).intervalIntegrable (μ := volume) 0 (1-x)
  have hx' : 0 ≤ 1-x := by linarith [hx.2]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx'] at hi
  change _ = ENNReal.ofReal (∫ y in (0:ℝ)..(1-x), F n y)
  rw [intervalIntegral.integral_of_le hx', ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1-x))] with y hy
  exact F_nonneg n ⟨hy.1.le, by linarith [hy.2, hx.1]⟩
lemma meas_cs (n : ℕ) (x : ℝ) : Measurable (cs (n := n) x) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_const
  · exact measurable_pi_apply j
noncomputable def q (n : ℕ) (x : ℝ) : ℝ≥0∞ := Q n (cs x ⁻¹' edges n)
lemma cons_edges (n : ℕ) (x y : ℝ) (z : Fin n → ℝ) :
    cs x (cs y z) ∈ edges (n+1) ↔ y < 1-x ∧ cs y z ∈ edges n := by
  change (∀ j : Fin (n+1), _ ) ↔ _
  rw [Fin.forall_fin_succ]
  simp [edges, Fin.castSucc_succ, lt_sub_iff_add_lt, add_comm]
lemma q_succ (n : ℕ) (x : ℝ) : q (n+1) x = ∫⁻ y in Iio (1-x), q n y ∂unif := by
  rw [q, split_Q ((meas_edges _).preimage (meas_cs _ _)), ← lintegral_indicator measurableSet_Iio]
  apply lintegral_congr
  intro y
  by_cases hy : y < 1-x
  · rw [indicator_of_mem (show y ∈ Iio (1-x) from hy), q]
    congr 1
    ext z
    change (cs x (cs y z) ∈ edges _) ↔ cs y z ∈ edges _
    rw [cons_edges, and_iff_right hy]
  · rw [indicator_of_notMem (show y ∉ Iio (1-x) from hy)]
    rw [show cs y ⁻¹' (cs x ⁻¹' edges (n+1)) = ∅ by ext z; simp [cons_edges, hy], measure_empty]
lemma q_F (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : q n x = ENNReal.ofReal (F n x) := by
  induction n generalizing x with
  | zero => simp [q, F, edges]
  | succ n ih =>
    rw [q_succ, ← lin_F n hx]
    apply lintegral_congr_ae
    have hm : ∀ᵐ y ∂unif.restrict (Iio (1-x)), y ∈ Ioc (0:ℝ) (1-x) := by
      rw [restrict_unif hx]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hm] with y hy
    exact ih ⟨hy.1.le, by linarith [hy.2,hx.1]⟩
lemma Q_F (n : ℕ) : (Q (n+1) (edges n)).toReal = F (n+1) 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
  have h := q_F (n+1) h0
  rw [q_succ, restrict_unif h0, sub_zero, restrict_Ioc_eq_restrict_Icc] at h
  rw [split_Q (meas_edges n)]
  change (∫⁻ y, q n y ∂unif).toReal = _
  rw [show (∫⁻ y, q n y ∂unif) = ENNReal.ofReal (F (n+1) 0) from h, ENNReal.toReal_ofReal (F_nonneg _ h0)]

lemma odd_sum (f : ℕ → ℝ) (x : ℝ) (h : HasSum f x) (he : ∀ j, f (2*j) = 0) : HasSum (fun j => f (2*j+1)) x := by
  have hh : HasSum (fun j => f (2*j)) 0 := by simp [he]
  have hO : Summable (fun j => f (2*j+1)) := h.summable.comp_injective (by intro a b hh; change 2*a+1 = 2*b+1 at hh; omega : Function.Injective (fun j : ℕ => 2*j+1))
  have hC := hh.even_add_odd hO.hasSum
  rw [zero_add] at hC
  rw [← hC.unique h]
  exact hO.hasSum
noncomputable def mode (j : ℕ) : ℝ := Real.pi * (2 * (j : ℝ) + 1) / 2
noncomputable def eig (j : ℕ) : ℝ := (-1)^j / mode j
noncomputable def fourierTerm (n j : ℕ) (x : ℝ) : ℝ :=
    (8 / Real.pi ^ 2) / (2 * (j : ℝ) + 1)^2 * eig j ^ n * Real.cos (mode j * x)
lemma base_series {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : HasSum (fun j => fourierTerm 0 j x) (F 1 x) := by
  let f := fun y : ℝ => (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval y
  have hf (y : ℝ) : f y = y^2-y+1/6 := by
    simp [f, Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_one, bernoulli_two]
    ring
  have H (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) := hasSum_one_div_nat_pow_mul_cos (k := 1) (by omega) hy
  have hd := (H (x/4) ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub
    (H (x/4+1/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  change HasSum _ (_ * f (x/4) - _ * f (x/4+1/2)) at hd
  rw [hf, hf] at hd
  let g := fun n : ℕ => 1 / (n : ℝ)^2 * Real.cos (2 * Real.pi * n * (x/4)) -
    1 / (n : ℝ)^2 * Real.cos (2 * Real.pi * n * (x/4+1/2))
  change HasSum g _ at hd
  have he (j : ℕ) : g (2*j) = 0 := by
    simp only [g, Nat.cast_mul, Nat.cast_ofNat]
    rw [show 2 * Real.pi * (2 * (j : ℝ)) * (x / 4 + 1 / 2) = 2 * Real.pi * (2 * (j : ℝ)) * (x / 4) + (j : ℝ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi, sub_self]
  have ho (j : ℕ) : g (2*j+1) = 2 / (2 * (j : ℝ) + 1)^2 * Real.cos (mode j * x) := by
    simp only [g, mode, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 * Real.pi * (2 * (j : ℝ)+1) * (x/4+1/2) = (Real.pi * (2 * (j : ℝ)+1)/2*x + Real.pi) + (j : ℝ) * (2*Real.pi) by ring, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    rw [show 2 * Real.pi * (2 * (j : ℝ)+1) * (x/4) = Real.pi * (2 * (j : ℝ)+1)/2*x by ring]
    ring
  have hh := (odd_sum g _ hd he).mul_left (4 / Real.pi ^ 2)
  simp_rw [ho] at hh
  have hF : F 1 x = 1-x := by change (∫ y in (0:ℝ)..(1-x), (1:ℝ)) = 1-x; simp
  rw [hF]
  have hf' : (fun j => fourierTerm 0 j x) = fun j : ℕ => 4 / Real.pi^2 * (2 / (2*(j:ℝ)+1)^2 * Real.cos (mode j*x)) := by
    funext j; simp only [fourierTerm, pow_zero, mul_one]; ring
  rw [hf']
  have hv : 1-x = 4 / Real.pi ^ 2 *
      ((-1) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ↑(2 * 1 : ℕ).factorial * ((x / 4) ^ 2 - x / 4 + 1 / 6) -
        (-1) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ↑(2 * 1 : ℕ).factorial *
          ((x / 4 + 1 / 2) ^ 2 - (x / 4 + 1 / 2) + 1 / 6)) := by
    norm_num [Nat.factorial]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hv]
  exact hh
lemma mode_pos (j : ℕ) : 0 < mode j := by unfold mode; positivity
lemma eig_int (j : ℕ) (x : ℝ) :
    (∫ y in (0 : ℝ)..(1-x), Real.cos (mode j * y)) = eig j * Real.cos (mode j*x) := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := 0) (b := 1-x) (ne_of_gt (mode_pos j)), integral_cos]
  simp only [mul_zero, Real.sin_zero, sub_zero, eig, smul_eq_mul]
  rw [show mode j * (1-x) = (Real.pi/2 - mode j*x) + (j:ℝ)*Real.pi by unfold mode; ring,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub]
  ring
lemma summable_odds_sq : Summable (fun j : ℕ => 1 / (2 * (j:ℝ) + 1)^2) := by
  simpa [Function.comp_def] using (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).comp_injective
    (i := fun j : ℕ => 2*j+1) (by intro a b hab; change 2*a+1 = 2*b+1 at hab; omega)
lemma term_bound (n j : ℕ) (x : ℝ) : ‖fourierTerm n j x‖ ≤ (8 / Real.pi ^ 2) * (1 / (2*(j:ℝ)+1)^2) := by
  have hm : 1 ≤ mode j := by
    have hp := Real.pi_gt_three
    have hj : (0:ℝ) ≤ j := by positivity
    unfold mode; nlinarith
  have he : |eig j| ≤ 1 := by
    simp only [eig, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mode_pos j)]
    exact (div_le_one (mode_pos j)).mpr hm
  simp only [fourierTerm, Real.norm_eq_abs, abs_mul, abs_pow]
  rw [abs_of_nonneg (by positivity : 0 ≤ (8 / Real.pi ^ 2) / (2 * (j : ℝ) + 1)^2), mul_assoc, ← div_eq_mul_one_div]
  exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) he) (abs_nonneg _) (Real.abs_cos_le_one _))
lemma series_F (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasSum (fun j => fourierTerm n j x) (F (n+1) x) := by
  induction n generalizing x with
  | zero => exact base_series hx
  | succ n ih =>
    have hsum := summable_odds_sq.mul_left (8 / Real.pi ^ 2)
    have hx' : (0:ℝ) ≤ 1-x := by linarith [hx.2]
    have hD := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := 0) (b := 1-x) (F := fun j y => fourierTerm n j y) (f := F (n+1))
      (fun j _ => (8 / Real.pi ^ 2) * (1 / (2*(j:ℝ)+1)^2))
      (fun j => (show Continuous (fourierTerm n j) by unfold fourierTerm; fun_prop).aestronglyMeasurable)
      (fun j => Eventually.of_forall (fun y _ => term_bound n j y))
      (Eventually.of_forall (fun y _ => hsum)) (by simpa only using intervalIntegrable_const)
      (Eventually.of_forall (fun y hy => by
        rw [uIoc_of_le hx'] at hy
        exact ih y ⟨hy.1.le, by linarith [hy.2,hx.1]⟩))
    have he (j : ℕ) : (∫ y in (0:ℝ)..(1-x), fourierTerm n j y) = fourierTerm (n+1) j x := by
      unfold fourierTerm; rw [intervalIntegral.integral_const_mul, eig_int, pow_succ]; ring
    simp only [he] at hD
    exact hD
noncomputable def dterm (s j : ℕ) : ℝ := (-1)^ (j*s) / (2*(j:ℝ)+1)^(s+2)
noncomputable def D (s : ℕ) : ℝ := ∑' j, dterm s j
lemma dterm_norm (s j : ℕ) : ‖dterm s j‖ ≤ 1 / (2*(j:ℝ)+1)^2 := by
  have hj : (1:ℝ) ≤ 2*(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  simp only [dterm, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity : 0 ≤ 2*(j:ℝ)+1)]
  gcongr <;> omega
lemma summable_dterm (s : ℕ) : Summable (dterm s) := summable_odds_sq.of_norm_bounded (dterm_norm s)
lemma F_D (s : ℕ) : F (s+1) 0 = (8 / Real.pi^2) * (2/Real.pi)^s * D s := by
  have hh := (summable_dterm s).hasSum.mul_left ((8 / Real.pi^2) * (2/Real.pi)^s)
  have he (j : ℕ) : fourierTerm s j 0 = (8 / Real.pi^2) * (2/Real.pi)^s * dterm s j := by
    simp only [fourierTerm, mul_zero, Real.cos_zero, mul_one, eig, mode, dterm, pow_mul, pow_add, div_pow, mul_pow]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  exact (series_F s 0 (by norm_num)).unique (by simpa only [he, D] using hh)
lemma D_lim : Tendsto D atTop (𝓝 1) := by
  let g : ℕ → ℝ := fun j => if j = 0 then 1 else 0
  have hg : HasSum g 1 := hasSum_ite_eq 0 1
  rw [← hg.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence summable_odds_sq (g := g) ?_ (Eventually.of_forall dterm_norm)
  intro j
  by_cases h : j = 0
  · subst j; simp [dterm, g]
  · rw [show g j = 0 by simp [g,h]]
    have hz : (1:ℝ) < 2*(j:ℝ)+1 := by
      have hj : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      linarith
    have hh : ‖(-1:ℝ)^j / (2*(j:ℝ)+1)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (lt_trans zero_lt_one hz)]
      exact (div_lt_one (lt_trans zero_lt_one hz)).mpr hz
    have hl := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hh).mul_const (1 / (2*(j:ℝ)+1)^2)
    convert hl using 1
    · funext s
      simp only [dterm, pow_mul, pow_add, div_eq_mul_inv, mul_inv]
      ring
    · simp
lemma a_D (s : ℕ) : (a s : ℝ) = (2/Real.pi) * (D (s+1) / D s) := by
  rw [a_Q, Q_F, Q_F, F_D, F_D, pow_succ (2/Real.pi) s]
  have H : (8 / Real.pi^2) * (2 / Real.pi)^s ≠ 0 := by positivity
  rw [show (8 / Real.pi ^ 2) * ((2 / Real.pi)^s * (2 / Real.pi)) * D (s+1) =
    ((8 / Real.pi ^ 2) * (2 / Real.pi)^s) * ((2 / Real.pi) * D (s+1)) by ring]
  rw [mul_div_mul_left _ _ H, mul_div_assoc]

open ArithmeticFunction
noncomputable def ch (n : ℕ) : ℂ := (ZMod.χ₄ (n : ZMod 4) : ℤ)
lemma ch_mul (a b : ℕ) : ch (a*b) = ch a * ch b := by simp only [ch, Nat.cast_mul, map_mul, Int.cast_mul]
lemma ch_pow (a b : ℕ) : ch (a^b) = ch a ^ b := by simp only [ch, Nat.cast_pow, map_pow, Int.cast_pow]
lemma ch_even {n : ℕ} (h : n % 2 = 0) : ch n = 0 := by rw [ch, ZMod.χ₄_nat_eq_if_mod_four, if_pos h, Int.cast_zero]
lemma ch_odd {n : ℕ} (h : n % 2 = 1) : ch n = (-1)^ (n/2) := by simp only [ch, ZMod.χ₄_eq_neg_one_pow h, Int.cast_pow, Int.cast_neg, Int.cast_one]
lemma ch_sq {n : ℕ} (h : n % 2 = 1) : ch n ^ 2 = 1 := by rw [ch_odd h, ← pow_mul, mul_comm, pow_mul]; simp
lemma ch_bound (n : ℕ) : ‖ch n‖ ≤ 1 := by
  by_cases h : n % 2 = 0
  · simp [ch_even h]
  · simp [ch_odd (by omega : n%2=1), norm_pow]
lemma ch_prod {ι : Type*} (f : ι → ℕ) (s : Finset ι) : ch (∏ p ∈ s, f p) = ∏ p ∈ s, ch (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ch_odd (n := 1) rfl]
  | insert a s ha ih => simp [ha, ih, ch_mul]
noncomputable def U (s : ℕ) : ArithmeticFunction ℂ where
  toFun n := ch n ^ (s+2)
  map_zero' := by simp [ch_even (n := 0) rfl]
noncomputable def W (s : ℕ) : ArithmeticFunction ℂ where
  toFun n := ch n ^ (s+2) * (moebius n : ℂ)
  map_zero' := by simp
noncomputable def V (s : ℕ) : ArithmeticFunction ℂ where
  toFun n := ch n ^ (s+2) * n * (moebius n : ℂ)
  map_zero' := by simp
noncomputable def Bfun : ArithmeticFunction ℂ where
  toFun n := ch n * n
  map_zero' := by simp
lemma B_mult : Bfun.IsMultiplicative := by
  constructor
  · change ch 1 * ((1:ℕ):ℂ) = 1; simp [ch_odd (n := 1) rfl]
  · intro m n _
    change ch (m*n) * ((m*n : ℕ) : ℂ) = (ch m * m) * (ch n * n)
    rw [ch_mul, Nat.cast_mul]; ring
lemma square_prod (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Prime p) : Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
    have hprime := h p (Finset.mem_insert_self p s)
    have hh a (ha : a ∈ s) := h a (Finset.mem_insert_of_mem ha)
    refine ⟨hprime.coprime_iff_not_dvd.mpr ?_, hprime.squarefree, ih hh⟩
    intro hd
    have ht := Nat.mem_primeFactors.mpr ⟨hprime, hd, (ih hh).ne_zero⟩
    rw [Nat.primeFactors_prod hh] at ht
    exact hp ht
lemma mobprod (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 - f p) = ∑ d ∈ n.divisors, (moebius d : ℂ) * f d := by
  classical
  set P := ∏ p ∈ n.primeFactors, p
  have hP : Squarefree P := square_prod _ (fun _ => Nat.prime_of_mem_primeFactors)
  let g := ArithmeticFunction.pmul (moebius : ArithmeticFunction ℂ) f
  have hg : g.IsMultiplicative := isMultiplicative_moebius.intCast.pmul hf
  calc ∏ p ∈ n.primeFactors, (1 - f p)
    _ = ∏ p ∈ P.primeFactors, ((zeta : ArithmeticFunction ℂ) + g) p := by
      rw [Nat.primeFactors_prod_primeFactors]
      apply Finset.prod_congr rfl; intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      simp [g, moebius_apply_prime hprime, sub_eq_add_neg, zeta_apply_ne hprime.ne_zero]
    _ = ∑ d ∈ P.divisors, (moebius d : ℂ) * f d := by
      have hh := isMultiplicative_zeta.natCast.prodPrimeFactors_add_of_squarefree hg hP
      rw [prodPrimeFactors_apply hP.ne_zero, coe_zeta_mul_apply] at hh
      simpa [g] using hh
    _ = ∑ d ∈ n.divisors, (moebius d : ℂ) * f d := by
      refine Finset.sum_subset (Nat.divisors_subset_of_dvd hn n.prod_primeFactors_dvd) fun d hd hdP ↦ ?_
      suffices ¬ Squarefree d by simp [moebius_eq_zero_of_not_squarefree this]
      refine fun hsq ↦ hdP (Nat.mem_divisors.mpr ⟨?_, hP.ne_zero⟩)
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn)
lemma rnd (p : ℕ) : round ((p:ℚ)/4) = ((p : ℤ)+2)/4 := by
  rw [round_eq]
  rw [show (p:ℚ)/4 + 1/2 = (((p:ℤ)+2 : ℤ):ℚ) / (4:ℕ) by push_cast; ring]
  exact Rat.floor_intCast_div_natCast _ _
lemma coeff_ch {n : ℕ} (hn : n % 2 = 1) :
    (c n : ℂ) = ch n * ∏ p ∈ n.primeFactors, (1 - ch p * (p:ℂ)) := by
  have h0 : n ≠ 0 := by omega
  have hp := congrArg ch (Nat.prod_factorization_pow_eq_self h0)
  have hf : ∏ p ∈ n.primeFactors, ch p ^ n.factorization p = ch n := by
    simpa only [Finsupp.prod, Nat.support_factorization, ch_prod, ch_pow] using hp
  rw [← hf, ← Finset.prod_mul_distrib]
  unfold c
  simp only [show ¬ n % 2 = 0 by omega, if_false, Finsupp.prod, Nat.support_factorization, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  have hodd : p % 2 ≠ 0 := by
    intro he
    have := dvd_trans (Nat.dvd_of_mod_eq_zero he) hdiv
    omega
  have hc : ch p = (chi p : ℂ) := by rw [ch, ZMod.χ₄_nat_eq_if_mod_four, if_neg hodd, chi]
  rw [hc, rnd]
  have he : -4 * (((p:ℤ)+2)/4) * chi p = 1 - chi p * p := by
    unfold chi; split <;> omega
  rw [Int.cast_mul, Int.cast_pow, pow_succ, ← mul_assoc, mul_comm _ ((chi p : ℂ) ^ n.factorization p), mul_assoc, ← Int.cast_mul, he]
  push_cast
  rfl
lemma conv_coeff (s n : ℕ) : (V s * U (s+1)) n = ch n ^ (s+2) * (c n : ℂ) := by
  by_cases h0 : n = 0
  · subst n; simp [ch_even (n := 0) rfl]
  rw [ArithmeticFunction.mul_apply]
  by_cases hn : n % 2 = 0
  · simp only [ch_even hn, zero_pow (by omega : s+2 ≠ 0), zero_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hm := Nat.mul_mod p.1 p.2 2
    rw [h, hn] at hm
    have he : p.1 % 2 = 0 ∨ p.2 % 2 = 0 := by
      by_contra! hh
      rw [show p.1 % 2 = 1 by omega, show p.2 % 2 = 1 by omega] at hm
      omega
    rcases he with he | he <;> simp [V, U, ch_even he]
  · rw [coeff_ch (by omega : n % 2 = 1), ← mul_assoc, ← pow_succ]
    change _ = ch n ^ (s+2+1) * ∏ p ∈ n.primeFactors, (1 - Bfun p)
    rw [mobprod Bfun B_mult h0, Finset.mul_sum]
    rw [← Nat.sum_divisorsAntidiagonal (fun a _ => ch n ^ (s+2+1) * ((moebius a : ℂ) * Bfun a)) (n := n)]
    apply Finset.sum_congr rfl
    intro p hp
    have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hodd : p.1 % 2 = 1 := by
      have h := Nat.mul_mod p.1 p.2 2
      rw [hm] at h
      by_contra! hh
      simp [show p.1 % 2 = 0 by omega] at h
      exact hn h
    change ch p.1 ^ (s+2) * (p.1 : ℂ) * (moebius p.1 : ℂ) * ch p.2^(s+1+2) =
      ch n ^ (s+2+1) * ((moebius p.1 : ℂ) * (ch p.1 * (p.1 : ℂ)))
    rw [← hm, ch_mul, mul_pow, show s+1+2 = s+2+1 by omega]
    rw [pow_succ (ch p.1) (s+2)]
    calc _ = (ch p.1 ^ (s+2) * p.1 * (moebius p.1 : ℂ) * ch p.2 ^ (s+2+1)) * ch p.1 ^ 2 := by rw [ch_sq hodd, mul_one]
         _ = _ := by rw [pow_two]; ring
lemma lterm (f : ArithmeticFunction ℂ) (k n : ℕ) : LSeries.term f (k:ℂ) n = f n / (n:ℂ)^k := by
  by_cases h : n = 0
  · subst n; simp
  · rw [LSeries.term_of_ne_zero h, Complex.cpow_natCast]
lemma odd_power (s j : ℕ) : ch (2*j+1) ^ (s+2) = (-1:ℂ)^(j*s) := by
  rw [pow_add, ch_sq (by omega : (2*j+1)%2=1), mul_one, ch_odd (by omega : (2*j+1)%2=1), show (2*j+1)/2=j by omega, ← pow_mul]
lemma has_U (s : ℕ) : LSeriesHasSum (U s) ((s+2 : ℕ):ℂ) (D s : ℂ) := by
  unfold LSeriesHasSum
  rw [← zero_add (D s : ℂ)]
  apply HasSum.even_add_odd
  · change HasSum (fun j => LSeries.term (U s) ((s+2 : ℕ):ℂ) (2*j)) 0
    have he (j : ℕ) : LSeries.term (U s) ((s+2 : ℕ):ℂ) (2*j) = 0 := by
      rw [lterm]; simp [U, ch_even (by omega : (2*j)%2=0)]
    rw [show (fun j => LSeries.term (U s) ((s+2 : ℕ):ℂ) (2*j)) = fun _ : ℕ => 0 from funext he]
    exact hasSum_zero
  · have ho (j : ℕ) : LSeries.term (U s) ((s+2 : ℕ):ℂ) (2*j+1) = (dterm s j : ℂ) := by
      rw [lterm]
      change ch _ ^ (s+2) / _ = _
      rw [odd_power]; simp [dterm]
    change HasSum (fun j => LSeries.term (U s) ((s+2 : ℕ):ℂ) (2*j+1)) (D s : ℂ)
    rw [show (fun j => LSeries.term (U s) ((s+2 : ℕ):ℂ) (2*j+1)) = fun j => (dterm s j : ℂ) from funext ho]
    exact Complex.ofRealCLM.hasSum (summable_dterm s).hasSum
lemma WV (s n : ℕ) : LSeries.term (V s) ((s+3:ℕ):ℂ) n = LSeries.term (W s) ((s+2:ℕ):ℂ) n := by
  rw [lterm, lterm]
  by_cases hn : n = 0
  · subst n; simp
  · change ch n ^ (s+2) * n * (moebius n : ℂ) / (n:ℂ)^(s+3) = ch n^(s+2) * _ / _
    rw [show s+3=s+2+1 by omega, pow_succ]
    have hN : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp [hN] <;> rw [pow_succ] <;> ring
lemma W_summable (s : ℕ) : LSeriesSummable (W s) ((s+2:ℕ):ℂ) := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
  · intro n _
    change ‖ch n ^ (s+2) * (moebius n : ℂ)‖ ≤ 1
    rw [norm_mul, norm_pow]
    apply mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (ch_bound _)) (norm_nonneg _)
    rcases moebius_eq_or n with h|h|h <;> simp [h]
  · simp; linarith [Nat.cast_nonneg (α := ℝ) s]
lemma conv_WU (s : ℕ) : W s * U s = 1 := by
  ext n
  by_cases hn : n=0
  · subst n; simp
  have h : ((moebius : ArithmeticFunction ℂ) * (zeta : ArithmeticFunction ℂ)) n = (1 : ArithmeticFunction ℂ) n := by simp
  rw [ArithmeticFunction.mul_apply] at h ⊢
  have he : (∑ x ∈ n.divisorsAntidiagonal, (W s) x.1 * (U s) x.2) = ch n ^ (s+2) * (1 : ArithmeticFunction ℂ) n := by
    rw [← h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hn' : p.2 ≠ 0 := by intro hh; simp [hh] at hp'; exact hn hp'.symm
    rw [natCoe_apply, zeta_apply_ne hn', Nat.cast_one, mul_one]
    change ch p.1^(s+2) * (moebius p.1 : ℂ) * ch p.2^(s+2) = ch n^(s+2) * (moebius p.1 : ℂ)
    rw [← hp', ch_mul, mul_pow]; ring
  rw [he]
  by_cases h1 : n=1
  · subst n; simp [ch_odd (n := 1) rfl]
  · simp [one_apply_ne h1]
lemma has_delta (k : ℕ) : LSeriesHasSum (1 : ArithmeticFunction ℂ) (k:ℂ) 1 := by
  unfold LSeriesHasSum
  have he : LSeries.term (1 : ArithmeticFunction ℂ) (k:ℂ) = fun n => if n = 1 then 1 else 0 := by
    funext n
    rw [lterm]
    by_cases hh : n=1
    · subst n; simp
    · simp [one_apply_ne hh, hh]
  rw [he]; exact hasSum_ite_eq 1 1
lemma has_W (s : ℕ) : LSeriesHasSum (W s) ((s+2:ℕ):ℂ) (D s : ℂ)⁻¹ := by
  have hw : Summable (LSeries.term (W s) ((s+2:ℕ):ℂ)) := W_summable s
  let w := ∑' n, LSeries.term (W s) ((s+2:ℕ):ℂ) n
  have hw' : LSeriesHasSum (W s) ((s+2:ℕ):ℂ) w := hw.hasSum
  have hh := ArithmeticFunction.LSeriesHasSum_mul hw' (has_U s)
  rw [conv_WU] at hh
  have he : w * (D s : ℂ) = 1 := HasSum.unique hh (has_delta (s+2))
  have hwd : w = (D s : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left he
  rwa [← hwd]
noncomputable def dirTerm (s j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j * s) * (c (2 * j + 1) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3)
lemma has_dir (s : ℕ) : HasSum (dirTerm s) (D (s+1) / D s) := by
  have hv : LSeriesHasSum (V s) ((s+3:ℕ):ℂ) (D s : ℂ)⁻¹ := by
    unfold LSeriesHasSum
    rw [show LSeries.term (V s) ((s+3:ℕ):ℂ) = LSeries.term (W s) ((s+2:ℕ):ℂ) from funext (WV s)]
    exact has_W s
  have hh := ArithmeticFunction.LSeriesHasSum_mul hv (has_U (s+1))
  unfold LSeriesHasSum at hh
  have hr := ((Complex.hasSum_iff _ _).mp hh).1
  have he (j : ℕ) : (LSeries.term (V s * U (s+1) : ArithmeticFunction ℂ) ((s+3:ℕ):ℂ) (2*j)).re = 0 := by
    rw [lterm, conv_coeff, ch_even (by omega : (2*j)%2=0)]; simp
  have ho (j : ℕ) : (LSeries.term (V s * U (s+1) : ArithmeticFunction ℂ) ((s+3:ℕ):ℂ) (2*j+1)).re = dirTerm s j := by
    rw [lterm, conv_coeff, odd_power]
    have hc : (-1:ℂ) ^ (j*s) * (c (2*j+1) : ℂ) / ((2*j+1:ℕ):ℂ)^(s+3) = (dirTerm s j : ℂ) := by simp [dirTerm]
    rw [hc, Complex.ofReal_re]
  have hr' := odd_sum _ _ hr he
  change HasSum (fun j => (LSeries.term (V s * U (s+1) : ArithmeticFunction ℂ) ((s+3:ℕ):ℂ) (2*j+1)).re) _ at hr'
  simp only [ho, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re] at hr'
  rwa [mul_comm, ← div_eq_mul_inv] at hr'
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_452239.main := by
  open OMA.S_mo_452239 in
  constructor
  · rw [show (fun s => (a s : ℝ)) = fun s => (2/Real.pi) * (OMA.D (s+1) / OMA.D s) from funext OMA.a_D]
    have h := OMA.D_lim.comp (tendsto_add_atTop_nat 1)
    simpa only [Pi.div_apply, Function.comp_apply, div_one, mul_one] using (h.div OMA.D_lim one_ne_zero).const_mul (2 / Real.pi)
  · intro s
    change (a s : ℝ) = (2/Real.pi) * ∑' j, OMA.dirTerm s j
    rw [(OMA.has_dir s).tsum_eq, OMA.a_D]