import OMAReductions.R_mo_225299_R1

/-!
# Lower-tail deviations for exponential weights on a branching tree

Credit: @Interne52105110.

Two independent subtrees give a two-block multiplication inequality. Padding
by two root edges yields a subadditive sequence and hence a limiting exponent.
Grafting unequal blocks gives convexity of the limiting rate. A uniform
second-moment bound keeps the lower-tail mass below one at thresholds below
the limiting mean. Trying either of two branches independently amplifies this
gap into strict positivity of the rate. A finite counting argument bounds the
number of trees exponentially and forces arbitrarily large rates near zero.
-/

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology

namespace Branch225299

variable {d n : ℕ}

theorem mem_depths {T : Finset (Edge d)} (hT : Rooted T) {e : Edge d} (he : e ∈ T)
    {k : ℕ} (hk : k ≤ e.val.length) (hpos : 0 < k) :
    ∃ a ∈ T, a.val.length = k := by
  induction h : e.val.length using Nat.strong_induction_on generalizing e with
  | h m ih =>
    by_cases hmk : m = k
    · exact ⟨e,he,h.trans hmk⟩
    · have hp : e.val.dropLast ≠ [] := by
        intro hz
        have hlen := congrArg List.length hz
        simp [List.length_dropLast,h] at hlen
        omega
      let a : Edge d := ⟨e.val.dropLast,hp⟩
      have ha : a ∈ T := hT _ he hp
      have hl : a.val.length = m-1 := by simp [a,List.length_dropLast,h]
      exact ih (m-1) (by omega) ha (by omega) hl

theorem depth_le_card {T : Finset (Edge d)} (hT : Rooted T) {e : Edge d} (he : e ∈ T) :
    e.val.length ≤ T.card := by
  classical
  have hh : Finset.Icc 1 e.val.length ⊆ T.image (fun a => a.val.length) := by
    intro k hk
    obtain ⟨a,ha,hl⟩ := mem_depths hT he (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1
    exact mem_image.mpr ⟨a,ha,hl⟩
  simpa using (Finset.card_le_card hh).trans Finset.card_image_le

noncomputable def candidates (d n : ℕ) : Finset (Finset (Edge d)) := by
  classical
  let S : Set (Edge d) := {e | e.val.length ≤ n}
  have hf : S.Finite := (List.finite_length_le (Fin d) n).preimage Subtype.val_injective.injOn
  exact hf.toFinset.powerset.filter (fun T => T.card = n ∧ Rooted T)

theorem mem_candidates {T : Finset (Edge d)} :
    T ∈ candidates d n ↔ T.card = n ∧ Rooted T := by
  classical
  simp only [candidates,Finset.mem_filter,Finset.mem_powerset]
  refine ⟨And.right,fun hh => ⟨?_,hh⟩⟩
  intro e he
  simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  exact (depth_le_card hh.2 he).trans_eq hh.1

def root (j : Fin d) : Edge d := ⟨[j],by simp⟩
def branch (j : Fin d) : Edge d ↪ Edge d where
  toFun e := ⟨j :: e.val, by simp⟩
  inj' := fun a b h => Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2

def attach (j : Fin d) (T : Finset (Edge d)) : Finset (Edge d) :=
  insert (root j) (T.map (branch j))

theorem root_notMem (j : Fin d) (T : Finset (Edge d)) : root j ∉ T.map (branch j) := by
  intro h
  obtain ⟨e,_,he⟩ := mem_map.mp h
  exact e.property (List.cons.inj (congrArg Subtype.val he)).2

theorem card_attach (j : Fin d) (T : Finset (Edge d)) :
    (attach j T).card = T.card + 1 := by rw [attach,Finset.card_insert_of_notMem (root_notMem j T),Finset.card_map]

theorem rooted_attach (j : Fin d) {T : Finset (Edge d)} (hT : Rooted T) :
    Rooted (attach j T) := by
  intro e he hp
  rcases mem_insert.mp he with rfl|he
  · simp [root] at hp
  · obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    have hdrop : ((branch j) a).val.dropLast = j :: a.val.dropLast := by
      change (j :: a.val).dropLast = j :: a.val.dropLast
      exact List.dropLast_cons_of_ne_nil a.property
    by_cases he : a.val.dropLast = []
    · apply mem_insert.mpr; left
      apply Subtype.ext; simp [root,hdrop,he]
    · apply mem_insert.mpr; right
      exact mem_map.mpr ⟨⟨a.val.dropLast,he⟩, hT a ha he, Subtype.ext hdrop.symm⟩

theorem candidates_nonempty (j : Fin d) (n : ℕ) : (candidates d n).Nonempty := by
  induction n with
  | zero => exact ⟨∅,mem_candidates.mpr ⟨by simp, by intro e he; simp at he⟩⟩
  | succ n ih =>
    obtain ⟨T,ht⟩ := ih
    obtain ⟨hc,hr⟩ := mem_candidates.mp ht
    exact ⟨attach j T,mem_candidates.mpr ⟨(card_attach j T).trans (by omega),rooted_attach j hr⟩⟩

noncomputable def cost (j : Fin d) (n : ℕ) (w : Edge d → ℝ) : ℝ :=
  (candidates d n).inf' (candidates_nonempty j n) (fun T => ∑ e ∈ T, w e)

theorem cost_le (j : Fin d) {T : Finset (Edge d)} (hT : T ∈ candidates d n)
    (w : Edge d → ℝ) : cost j n w ≤ ∑ e ∈ T, w e :=
  Finset.inf'_le _ hT

theorem cost_attained (j : Fin d) (n : ℕ) (w : Edge d → ℝ) :
    ∃ T ∈ candidates d n, (∑ e ∈ T, w e) = cost j n w := by
  obtain ⟨T,ht,he⟩ := Finset.exists_mem_eq_inf' (candidates_nonempty j n) (fun T => ∑ e ∈ T, w e)
  exact ⟨T,ht,he.symm⟩

theorem continuous_cost (j : Fin d) (n : ℕ) : Continuous (cost j n) := by
  unfold cost
  apply Continuous.finset_inf'_apply (f := fun (T : Finset (Edge d)) (w : Edge d → ℝ) => ∑ e ∈ T, w e)
  intro T _
  fun_prop

theorem minAverage_eq {Ω : Type*} (j : Fin d) (n : ℕ) (w : Edge d → Ω → ℝ) (ω : Ω) :
    minAverage w n ω = cost j n (fun e => w e ω) / (n:ℝ) := by
  obtain ⟨T,ht,he⟩ := cost_attained j n (fun e => w e ω)
  refine IsLeast.csInf_eq ⟨?_,?_⟩
  · exact ⟨T,(mem_candidates.mp ht).1,(mem_candidates.mp ht).2,by rw [he]⟩
  · rintro a ⟨T,hc,hr,rfl⟩
    exact div_le_div_of_nonneg_right (cost_le j (mem_candidates.mpr ⟨hc,hr⟩) _) (by positivity)

theorem sum_attach (j : Fin d) (T : Finset (Edge d)) (w : Edge d → ℝ) :
    ∑ e ∈ attach j T, w e = w (root j) + ∑ e ∈ T, w (branch j e) := by
  rw [attach,sum_insert (root_notMem j T),sum_map]

theorem cost_le_attach (z j : Fin d) (n : ℕ) (w : Edge d → ℝ) :
    cost z (n+1) w ≤ w (root j) + cost z n (fun e => w (branch j e)) := by
  obtain ⟨T,ht,he⟩ := cost_attained z n (fun e => w (branch j e))
  obtain ⟨hc,hr⟩ := mem_candidates.mp ht
  simpa only [sum_attach, he] using (cost_le z (T := attach j T)
    (mem_candidates.mpr ⟨by rw [card_attach,hc],rooted_attach j hr⟩) w)

theorem disjoint_attach {j k : Fin d} (hjk : j ≠ k) (S T : Finset (Edge d)) :
    Disjoint (attach j S) (attach k T) := by
  classical
  have hh (j : Fin d) (T : Finset (Edge d)) (e) (he : e ∈ attach j T) :
      e.val.head? = some j := by
    rcases mem_insert.mp he with rfl|he
    · rfl
    · obtain ⟨e,he,rfl⟩ := mem_map.mp he
      rfl
  apply Finset.disjoint_left.mpr
  intro e he he'
  exact
    hjk (Option.some.inj ((hh _ _ _ he).symm.trans (hh _ _ _ he')))

theorem cost_le_split (z : Fin d) {j k : Fin d} (hjk : j ≠ k) (n m : ℕ) (w : Edge d → ℝ) :
    cost z (n+m+2) w ≤ (w (root j) + cost z n (fun e => w (branch j e))) +
      (w (root k) + cost z m (fun e => w (branch k e))) := by
  classical
  obtain ⟨S,hs,es⟩ := cost_attained z n (fun e => w (branch j e))
  obtain ⟨T,ht,et⟩ := cost_attained z m (fun e => w (branch k e))
  obtain ⟨hsc,hsr⟩ := mem_candidates.mp hs
  obtain ⟨htc,htr⟩ := mem_candidates.mp ht
  have hh := disjoint_attach hjk S T
  have hc : attach j S ∪ attach k T ∈ candidates d (n+m+2) := by
    apply mem_candidates.mpr
    refine ⟨by rw [card_union_of_disjoint hh,card_attach,card_attach,hsc,htc]; omega,?_⟩
    intro e he hp
    rcases mem_union.mp he with he|he
    · exact mem_union_left _ (rooted_attach j hsr e he hp)
    · exact mem_union_right _ (rooted_attach k htr e he hp)
  simpa only [sum_union hh,sum_attach,es,et] using cost_le z hc w

theorem cost_nonneg (z : Fin d) (n : ℕ) {w : Edge d → ℝ} (hw : ∀ e, 0 ≤ w e) :
    0 ≤ cost z n w := by
  obtain ⟨T,_,he⟩ := cost_attained z n w
  exact he ▸ sum_nonneg (fun e _ => hw e)

end Branch225299
end

section
open Filter MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal Topology
namespace Branch225299

theorem exp_mgf {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    mgf id (expMeasure r) t = r / (r-t) := by
  change (∫ x : ℝ, Real.exp (t*x) ∂volume.withDensity (gammaPDF 1 r)) = _
  have hpdf : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul (μ := volume) hpdf
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
  calc
    _ = ∫ x : ℝ, r * (Ici (0:ℝ)).indicator (fun z => Real.exp ((t-r)*z)) x := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change ((exponentialPDF r x).toReal : ℝ) * Real.exp (t*x) = r * (Ici (0:ℝ)).indicator (fun z => Real.exp ((t-r)*z)) x
      by_cases hx : 0 ≤ x
      · rw [exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity),
          Set.indicator_of_mem (show x ∈ Ici (0:ℝ) from hx), mul_assoc, ← Real.exp_add]
        congr 2
        ring
      · rw [exponentialPDF_of_neg (lt_of_not_ge hx), Set.indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx)]
        simp
    _ = _ := by
      rw [integral_const_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_exp_mul_Ioi (by linarith) 0]
      simp only [mul_zero, exp_zero]
      field_simp [show t-r ≠ 0 by linarith, show r-t ≠ 0 by linarith]; ring

theorem exp_int {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    Integrable (fun x : ℝ => exp (t*x)) (expMeasure r) := by
  by_contra hn
  have hh : mgf id (expMeasure r) t = 0 := mgf_undef hn
  rw [exp_mgf hr ht] at hh
  exact (ne_of_gt (div_pos hr (sub_pos.mpr ht))) hh

theorem exp_ae_nonneg (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  change (volume.withDensity (gammaPDF 1 r)) {x : ℝ | ¬ 0 ≤ x} = 0
  have he : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext; simp
  rw [he,withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos (le_refl 0)

end Branch225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology

namespace Branch225299

variable {d : ℕ}

abbrev Side (d : ℕ) := Fin d ⊕ Fin d

def Domain : Side d → Type
  | .inl _ => Unit
  | .inr _ => Edge d

instance (i : Side d) : Countable (Domain i) := by cases i <;> dsimp [Domain] <;> infer_instance

abbrev Source (d : ℕ) := (i : Side d) → Domain i → ℝ

def index : Edge d → (i : Side d) × Domain i
  | ⟨[], h⟩ => (h rfl).elim
  | ⟨[j],_⟩ => ⟨Sum.inl j,()⟩
  | ⟨j :: k :: l,_⟩ => ⟨Sum.inr j,⟨k :: l, by simp⟩⟩

def unindex : ((i : Side d) × Domain i) → Edge d
  | ⟨.inl j,_⟩ => root j
  | ⟨.inr j,e⟩ => branch j e

theorem index_inj : Function.Injective (@index d) := by
  apply Function.LeftInverse.injective (g := unindex)
  rintro ⟨l,h⟩
  cases l with
  | nil => exact (h rfl).elim
  | cons j l => cases l <;> rfl

def read (u : Source d) (e : Edge d) : ℝ := u (index e).1 (index e).2

@[simp] theorem read_root (u : Source d) (j : Fin d) : read u (root j) = u (.inl j) () := rfl
@[simp] theorem read_branch (u : Source d) (j : Fin d) (e : Edge d) :
    read u (branch j e) = u (.inr j) e := by
  rcases e with ⟨l,h⟩
  cases l with
  | nil => exact (h rfl).elim
  | cons k l => rfl

noncomputable def iid (d : ℕ) (ν : Measure ℝ) : Measure (Edge d → ℝ) :=
  Measure.infinitePi (fun _ => ν)

noncomputable def sources (d : ℕ) (ν : Measure ℝ) : Measure (Source d) :=
  Measure.infinitePi (fun i => Measure.infinitePi (fun _ : Domain i => ν))

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (iid d ν) := by
  unfold iid; infer_instance

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (sources d ν) := by
  unfold sources; infer_instance

theorem read_measurable : Measurable (@read d) := by
  exact measurable_pi_iff.mpr (fun e => (measurable_pi_apply _).comp (measurable_pi_apply _))

theorem read_preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (@read d) (sources d ν) (iid d ν) := by
  have hind := iIndepFun_uncurry_infinitePi (μ := fun (i : Side d) (_ : Domain i) => ν)
    (X := fun _ _ (x : ℝ) => x) (fun _ _ => measurable_id)
  have h := iIndepFun.precomp index_inj hind
  refine ⟨read_measurable,?_⟩
  trans Measure.infinitePi (fun e => (sources d ν).map (fun u => read u e))
  · exact iIndepFun.map_fun_eq_infinitePi_map (X := fun e (u : Source d) => read u e)
      (fun e => (measurable_pi_apply _).comp (measurable_pi_apply _)) h
  unfold iid
  congr 1
  funext e
  exact ((measurePreserving_eval_infinitePi (fun _ : Domain (index e).1 => ν) (index e).2).comp
    (measurePreserving_eval_infinitePi (fun i => Measure.infinitePi (fun _ : Domain i => ν))
      (index e).1)).map_eq

theorem weights_preserving {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν] {w : Edge d → Ω → ℝ}
    (hi : iIndepFun w μ) (hw : ∀ i, Measurable (w i) ∧ μ.map (w i) = ν) :
    MeasurePreserving (fun ω i => w i ω) μ (iid d ν) := by
  refine ⟨measurable_pi_iff.mpr (fun i => (hw i).1),?_⟩
  rw [hi.map_fun_eq_infinitePi_map (fun i => (hw i).1)]
  simp [iid,fun i => (hw i).2]

noncomputable def term (z : Fin d) (sz : Fin d → ℕ) (i : Side d) : (Domain i → ℝ) → ℝ :=
  match i with
  | .inl _ => fun u => u ()
  | .inr j => cost z (sz j)

theorem term_continuous (z : Fin d) (sz : Fin d → ℕ) (i : Side d) :
    Continuous (term z sz i) := by
  cases i with
  | inl j => exact continuous_apply _
  | inr j => exact continuous_cost z (sz j)

theorem terms_independent (z : Fin d) (sz : Fin d → ℕ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (fun i (u : Source d) => term z sz i (u i)) (sources d ν) := by
  exact iIndepFun_infinitePi (fun i => (term_continuous z sz i).measurable)

noncomputable def F (z : Fin d) (ν : Measure ℝ) (n : ℕ) (t : ℝ) :=
  cgf (cost z n) (iid d ν) t

end Branch225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Branch225299

variable {d : ℕ}

theorem mgf_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν)
    {X : B → ℝ} (hX : Measurable X) (t : ℝ) :
    mgf (fun a => X (f a)) μ t = mgf X ν t := by
  rw [← hf.map_eq, mgf_map hf.measurable.aemeasurable (hX.const_mul t).exp.aestronglyMeasurable]
  rfl

theorem exp_sum_int {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hi : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) {t : ℝ} (s : Finset ι)
    (ht : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) μ) :
    Integrable (fun ω => exp (t * (∑ i ∈ s, X i) ω)) μ := by
  apply mgf_pos_iff.mp
  rw [hi.mgf_sum hm s]
  exact prod_pos (fun i hin => mgf_pos (ht i hin))

theorem dominated_exp_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t) (hXY : X ≤ᵐ[μ] Y)
    (hy : Integrable (fun ω => exp (t * Y ω)) μ) :
    Integrable (fun ω => exp (t * X ω)) μ := by
  refine hy.mono_nonneg ((hX.const_mul t).exp.aestronglyMeasurable)
    (Eventually.of_forall (fun _ => (exp_pos _).le)) ?_
  filter_upwards [hXY] with ω hw using exp_monotone (mul_le_mul_of_nonneg_left hw ht)

theorem cost_int {r t : ℝ} (hr : 0 < r) (ht : t < r) (z : Fin d) (n : ℕ) :
    Integrable (fun w => exp (t * cost z n w)) (iid d (expMeasure r)) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let P := iid d (expMeasure r)
  have he (e : Edge d) : MeasurePreserving (fun w : Edge d → ℝ => w e) P (expMeasure r) :=
    measurePreserving_eval_infinitePi _ _
  have hind : iIndepFun (fun (e : Edge d) (w : Edge d → ℝ) => w e) P :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  obtain ⟨T,htree⟩ := candidates_nonempty z n
  by_cases ht0 : 0 ≤ t
  · apply dominated_exp_int (Y := (∑ e ∈ T, (fun w : Edge d → ℝ => w e)))
      (continuous_cost z n).measurable ht0
    · exact Eventually.of_forall (fun w => by simpa [Finset.sum_apply] using cost_le z htree w)
    · apply exp_sum_int hind (fun e => measurable_pi_apply e)
      intro e _
      exact (he e).integrable_comp_of_integrable (exp_int hr ht)
  · have hpos : ∀ᵐ w ∂P, ∀ e, 0 ≤ w e := ae_all_iff.mpr (fun e =>
      (he e).quasiMeasurePreserving.ae (exp_ae_nonneg r))
    apply (integrable_const (1 : ℝ)).mono_nonneg
      (((continuous_cost z n).measurable.const_mul t).exp.aestronglyMeasurable)
      (Eventually.of_forall (fun _ => (exp_pos _).le))
    filter_upwards [hpos] with w hw
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht0) (cost_nonneg z n hw))

theorem deriv_F_zero {r : ℝ} (hr : 0 < r) (z : Fin d) (n : ℕ) :
    HasDerivAt (F z (expMeasure r) n) (∫ w, cost z n w ∂iid d (expMeasure r)) 0 := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hh : 0 ∈ interior (integrableExpSet (cost z n) (iid d (expMeasure r))) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (Iio_mem_nhds hr) (fun t ht => cost_int hr ht z n))
  unfold F
  have hd := (analyticAt_cgf hh).differentiableAt.hasDerivAt
  rw [deriv_cgf_zero hh] at hd
  simpa using hd

noncomputable def piece (z : Fin d) (sz : Fin d → ℕ) (i : Side d) (u : Source d) : ℝ :=
  term z sz i (u i)

theorem measurable_piece (z : Fin d) (sz : Fin d → ℕ) (i : Side d) :
    Measurable (piece z sz i) := (term_continuous z sz i).measurable.comp (measurable_pi_apply i)

theorem piece_left_mgf {r t : ℝ} (hr : 0 < r) (ht : t < r) (z j : Fin d) (sz : Fin d → ℕ) :
    mgf (piece z sz (.inl j)) (sources d (expMeasure r)) t = r/(r-t) := by
  let _ := isProbabilityMeasure_expMeasure hr
  let ν := expMeasure r
  have hp := (measurePreserving_eval_infinitePi (fun _ : Unit => ν) ()).comp
    (measurePreserving_eval_infinitePi (fun i : Side d => Measure.infinitePi (fun _ : Domain i => ν))
      (Sum.inl j))
  exact (mgf_preserving hp measurable_id t).trans (exp_mgf hr ht)

theorem piece_right_mgf {r t : ℝ} (hr : 0 < r) (z j : Fin d) (sz : Fin d → ℕ) :
    mgf (piece z sz (.inr j)) (sources d (expMeasure r)) t =
      mgf (cost z (sz j)) (iid d (expMeasure r)) t := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hp := measurePreserving_eval_infinitePi
    (fun i : Side d => Measure.infinitePi (fun _ : Domain i => expMeasure r)) (Sum.inr j)
  exact mgf_preserving hp (continuous_cost z (sz j)).measurable t

theorem pieces_cgf {r t : ℝ} (hr : 0 < r) (ht : t < r) (z : Fin d) (sz : Fin d → ℕ)
    (S : Finset (Side d)) :
    cgf (∑ i ∈ S, piece z sz i) (sources d (expMeasure r)) t =
      ∑ i ∈ S, Sum.elim (fun _ => log (r/(r-t))) (fun j => F z (expMeasure r) (sz j) t) i := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hi : iIndepFun (piece z sz) (sources d (expMeasure r)) := terms_independent z sz _
  rw [hi.cgf_sum (t := t) (measurable_piece z sz)]
  · apply sum_congr rfl
    intro i hi
    cases i with
    | inl j => exact congrArg log (piece_left_mgf hr ht z j sz)
    | inr j => exact congrArg log (piece_right_mgf hr z j sz)
  · intro i hi; apply mgf_pos_iff.mp
    cases i with
    | inl j => rw [piece_left_mgf hr ht]; exact div_pos hr (sub_pos.mpr ht)
    | inr j => rw [piece_right_mgf hr]; exact mgf_pos (cost_int hr ht _ _)

end Branch225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Branch225299

theorem average_moments {d : ℕ} (j : Fin d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Edge d → Ω → ℝ} {ν : Measure ℝ}
    (hw : ∀ e, Measurable (w e) ∧ Measure.map (w e) μ = ν)
    (hp : ∀ᵐ x ∂ν, 0 ≤ x) (hi : Integrable id ν) (hi2 : Integrable (fun x : ℝ ↦ x^2) ν)
    {n : ℕ} (hn : 0 < n) :
    Measurable (minAverage w n) ∧ (∀ᵐ ω ∂μ, 0 ≤ minAverage w n ω) ∧ Integrable (minAverage w n) μ ∧
      Integrable (fun ω ↦ minAverage w n ω ^ 2) μ ∧ (∫ ω, minAverage w n ω ^ 2 ∂μ) ≤ ∫ x, x^2 ∂ν := by
  classical
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hm : Measurable (minAverage w n) := by
    rw [funext (minAverage_eq j n w)]
    exact ((continuous_cost j n).measurable.comp (measurable_pi_iff.mpr (fun e ↦ (hw e).1))).div_const _
  have hePos (e) : ∀ᵐ ω ∂μ, 0 ≤ w e ω := by
    have h := hp; rw [← (hw e).2] at h
    exact (ae_map_iff (hw e).1.aemeasurable measurableSet_Ici).1 h
  have hPos : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ w e ω := ae_all_iff.2 hePos
  have havPos : ∀ᵐ ω ∂μ, 0 ≤ minAverage w n ω := by
    filter_upwards [hPos] with ω hω
    rw [minAverage_eq j]; exact div_nonneg (cost_nonneg j n hω) hnR.le
  have hei (e) : Integrable (w e) μ := by
    have h := hi;rw [← (hw e).2] at h; exact h.comp_measurable (hw e).1
  have hei2 (e) : Integrable (fun ω ↦ w e ω ^ 2) μ := by
    have h := hi2;rw [← (hw e).2] at h; exact h.comp_measurable (hw e).1
  have heq (e) : (∫ ω, w e ω ^ 2 ∂μ) = ∫ x, x^2 ∂ν := by
    rw [← (hw e).2]; symm; exact integral_map (hw e).1.aemeasurable (by fun_prop)
  obtain ⟨T,hT⟩ := candidates_nonempty j n
  have card := (mem_candidates.mp hT).1
  let U := fun ω ↦ (∑ e ∈ T, w e ω) / (n:ℝ)
  let V := fun ω ↦ (∑ e ∈ T, w e ω ^ 2) / (n:ℝ)
  have hU : Integrable U μ := (integrable_finsetSum T fun e _ ↦ hei e).div_const _
  have hV : Integrable V μ := (integrable_finsetSum T fun e _ ↦ hei2 e).div_const _
  have upper (ω) : minAverage w n ω ≤ U ω := by
    rw [minAverage_eq j]; exact div_le_div_of_nonneg_right (cost_le j hT _) hnR.le
  have hsq : ∀ᵐ ω ∂μ, minAverage w n ω ^ 2 ≤ V ω := by
    filter_upwards [havPos] with ω hω
    apply (sq_le_sq' (by linarith [upper ω]) (upper ω)).trans
    have hh := sq_sum_le_card_mul_sum_sq (s:=T) (f:=fun e ↦ w e ω)
    rw [card] at hh
    dsimp [U,V]; rw [div_pow]; apply (div_le_div_iff₀ (sq_pos_of_pos hnR) hnR).2
    nlinarith only [mul_le_mul_of_nonneg_right hh hnR.le]
  have li := hU.mono' hm.aestronglyMeasurable (by filter_upwards [havPos] with ω hω; simpa [Real.norm_eq_abs,abs_of_nonneg hω] using upper ω)
  have li2 := hV.mono' (hm.pow_const 2).aestronglyMeasurable (by filter_upwards [hsq] with ω hω; simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (minAverage w n ω))] using hω)
  refine ⟨hm,havPos,li,li2,(integral_mono_ae li2 hV hsq).trans_eq ?_⟩
  dsimp only [V]; rw [integral_div,integral_finsetSum T (fun e _ ↦ hei2 e)]
  simp [heq, card, hnR.ne']

theorem exp_average_moments {d : ℕ} (j : Fin d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Edge d → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hw : ∀ e, Measurable (w e) ∧ Measure.map (w e) μ = expMeasure r) {n : ℕ} (hn : 0 < n) :
    Measurable (minAverage w n) ∧ (∀ᵐ ω ∂μ, 0 ≤ minAverage w n ω) ∧ Integrable (minAverage w n) μ ∧
      Integrable (fun ω ↦ minAverage w n ω ^ 2) μ ∧
        (∫ ω, minAverage w n ω ^ 2 ∂μ) ≤ ∫ x, x^2 ∂expMeasure r := by
  have hinter : 0 ∈ interior (integrableExpSet id (expMeasure r)) := by
    apply mem_interior_iff_mem_nhds.2
    exact Filter.mem_of_superset (Iio_mem_nhds hr) (fun t ht ↦ exp_int hr ht)
  exact average_moments j hw (exp_ae_nonneg r) (integrable_of_mem_interior_integrableExpSet hinter)
    (integrable_pow_of_mem_interior_integrableExpSet hinter 2) hn

end Branch225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Lower225299

open Branch225299
variable {d : ℕ}

noncomputable def prob (z : Fin d) (ν : Measure ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (iid d ν).real {w | cost z n w ≤ v}

noncomputable def q (z : Fin d) (ν : Measure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  prob z ν n ((n:ℝ)*x)

theorem prob_nonneg (z : Fin d) (ν : Measure ℝ) (n : ℕ) (x : ℝ) : 0 ≤ prob z ν n x :=
  ENNReal.toReal_nonneg

theorem prob_le_one (z : Fin d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (x : ℝ) :
    prob z ν n x ≤ 1 := by exact measureReal_le_one

theorem prob_mono (z : Fin d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    Monotone (prob z ν n) := fun _ _ h => measureReal_mono (fun _ hw => le_trans hw h)

theorem root_pos {r x : ℝ} (hr : 0<r) (hx : 0<x) : 0 < (expMeasure r).real (Set.Iic x) := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real,cdf_expMeasure_eq hr,if_pos hx.le]
  have h := mul_pos hr hx
  exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))

theorem positive (z : Fin d) {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ) {x : ℝ}
    (hp : 0 < ν.real (Set.Iic x)) : 0 < q z ν n x := by
  classical
  let P := iid d ν
  obtain ⟨T,ht⟩ := candidates_nonempty z n
  let X := fun e (w : Edge d → ℝ) => w e
  have hi : iIndepFun X P := iIndepFun_infinitePi (X:=fun _ x => x) (fun _ => measurable_id)
  let A := ⋂ e ∈ T, (X e) ⁻¹' Set.Iic x
  have ha : A ⊆ {w | cost z n w ≤ (n:ℝ)*x} := by
    intro w hw
    have hh := fun e (he : e ∈ T) => Set.mem_iInter₂.mp hw e he
    calc _ ≤ ∑ e ∈ T, w e := cost_le z ht w
         _ ≤ ∑ _e ∈ T, x := sum_le_sum (fun e he => hh e he)
         _ = _ := by simp [(mem_candidates.mp ht).1]
  have hme (e : Edge d) : P ((X e) ⁻¹' Set.Iic x) = ν (Set.Iic x) :=
    (measurePreserving_eval_infinitePi (fun _ : Edge d => ν) e).measure_preimage measurableSet_Iic.nullMeasurableSet
  have hh : P A = ν (Set.Iic x)^n := by
    rw [hi.measure_inter_preimage_eq_mul T (sets := fun _ => Set.Iic x) (fun _ _ => measurableSet_Iic)]
    simp [hme,(mem_candidates.mp ht).1]
  have hpos : 0 < P.real A := by
    change 0 < (P A).toReal
    rw [hh,ENNReal.toReal_pow]
    exact pow_pos hp _
  exact hpos.trans_le (measureReal_mono ha)

theorem graft (z j k : Fin d) (hjk : j ≠ k) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n m : ℕ) (a b u : ℝ) :
    (ν.real (Set.Iic u))^2 * prob z ν n a * prob z ν m b ≤ prob z ν (n+m+2) (a+b+2*u) := by
  classical
  let P := sources d ν
  let sz (i : Fin d) := if i=j then n else m
  let S : Finset (Side d) := {Sum.inl j,Sum.inr j,Sum.inl k,Sum.inr k}
  let v : Side d → ℝ := Sum.elim (fun _ => u) (fun i => if i=j then a else b)
  let E := fun i : Side d => piece z sz i ⁻¹' Set.Iic (v i)
  let A := ⋂ i ∈ S, E i
  have hi : iIndepFun (piece z sz) P := terms_independent z sz _
  have hx (i : Fin d) : P (E (.inl i)) = ν (Set.Iic u) := by
    have mp := (measurePreserving_eval_infinitePi (fun _ : Unit => ν) ()).comp
      (measurePreserving_eval_infinitePi (fun i : Side d => Measure.infinitePi (fun _ : Domain i => ν))
        (Sum.inl i))
    exact mp.measure_preimage measurableSet_Iic.nullMeasurableSet
  have hy (i : Fin d) : P (E (.inr i)) = (iid d ν) {w | cost z (sz i) w ≤ v (.inr i)} := by
    have mp := measurePreserving_eval_infinitePi
      (fun i : Side d => Measure.infinitePi (fun _ : Domain i => ν)) (Sum.inr i)
    exact mp.measure_preimage (measurableSet_le (continuous_cost z _).measurable measurable_const).nullMeasurableSet
  have hmass : P.real A = (ν.real (Set.Iic u))^2 * prob z ν n a * prob z ν m b := by
    change (P (⋂ i ∈ S, piece z sz i ⁻¹' Set.Iic (v i))).toReal = _
    rw [hi.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_Iic)]
    change (∏ i ∈ S,P (E i)).toReal = _
    simp [S,hx,hy,sz,v,hjk,Ne.symm hjk,prob,Measure.real]
    ring
  let B := {w | cost z (n+m+2) w ≤ a+b+2*u}
  have hsub : A ⊆ read ⁻¹' B := by
    intro w hw
    have hh (i : Side d) (hi : i ∈ S) : piece z sz i w ≤ v i := Set.mem_iInter₂.mp hw i hi
    have e1 := hh (.inl j) (by simp [S])
    have e2 := hh (.inr j) (by simp [S])
    have e3 := hh (.inl k) (by simp [S])
    have e4 := hh (.inr k) (by simp [S])
    simp [piece,term,sz,v,Ne.symm hjk] at e1 e2 e3 e4
    change cost z (n+m+2) (read w) ≤ a+b+2*u
    have hc := cost_le_split z hjk n m (read w)
    simp only [read_root,read_branch] at hc
    linarith only [e1,e2,e3,e4,hc]
  rw [← hmass]
  have hB : MeasurableSet B := measurableSet_le (continuous_cost z _).measurable measurable_const
  exact (measureReal_mono hsub).trans_eq ((read_preserving ν).measureReal_preimage hB.nullMeasurableSet)

end Lower225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Lower225299

open Branch225299
variable {d : ℕ}

theorem amplify (z j k : Fin d) (hjk : j ≠ k) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) (v u : ℝ) :
    let a := (ν.real (Set.Iic u)) * prob z ν n v
    a ≤ prob z ν (n+1) (v+u) ∧ 2*a-a^2 ≤ prob z ν (n+1) (v+u) := by
  classical
  let P := sources d ν
  let sz := fun _ : Fin d => n
  let thresh : Side d → ℝ := Sum.elim (fun _ => u) (fun _ => v)
  let X := piece z sz
  let E (i : Side d) := X i ⁻¹' Set.Iic (thresh i)
  let A (i : Fin d) := E (.inl i) ∩ E (.inr i)
  let b := ν.real (Set.Iic u)
  let q := prob z ν n v
  have hm (i : Side d) : MeasurableSet (E i) := (measurable_piece _ _ _) measurableSet_Iic
  have hi : iIndepFun X P := terms_independent z sz _
  have hx (i : Fin d) : P.real (E (.inl i)) = b := by
    have mp := (measurePreserving_eval_infinitePi (fun _ : Unit => ν) ()).comp
      (measurePreserving_eval_infinitePi (fun i : Side d => Measure.infinitePi (fun _ : Domain i => ν))
        (Sum.inl i))
    exact mp.measureReal_preimage measurableSet_Iic.nullMeasurableSet
  have hy (i : Fin d) : P.real (E (.inr i)) = q := by
    have mp := measurePreserving_eval_infinitePi
      (fun i : Side d => Measure.infinitePi (fun _ : Domain i => ν)) (Sum.inr i)
    exact mp.measureReal_preimage (measurableSet_le (continuous_cost z n).measurable measurable_const).nullMeasurableSet
  have box (S : Finset (Side d)) : P.real (⋂ i ∈ S, E i) = ∏ i ∈ S, P.real (E i) := by
    change (P (⋂ i ∈ S, X i ⁻¹' Set.Iic (thresh i))).toReal = _
    rw [hi.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_Iic),ENNReal.toReal_prod]
    rfl
  have single (i : Fin d) : P.real (A i) = b*q := by
    simpa [A,hx,hy] using box ({Sum.inl i,Sum.inr i} : Finset (Side d))
  have inter : P.real (A j ∩ A k) = (b*q)^2 := by
    have hh := box ({Sum.inl j,Sum.inr j,Sum.inl k,Sum.inr k} : Finset (Side d))
    simp [hjk,hx,hy] at hh
    convert hh using 1
    · congr 1; ext w; simp [A]; tauto
    · ring
  let B := {w | cost z (n+1) w ≤ v+u}
  have hB : MeasurableSet B := measurableSet_le (continuous_cost z _).measurable measurable_const
  have hsub (i : Fin d) : A i ⊆ read ⁻¹' B := by
    intro w hw
    have h1 : w (.inl i) () ≤ u := hw.1
    have h2 : cost z n (w (.inr i)) ≤ v := hw.2
    have hh := cost_le_attach z i n (read w)
    simp only [read_root,read_branch] at hh
    change cost z (n+1) (read w) ≤ v+u
    linarith
  have eq := (read_preserving (d:=d) ν).measureReal_preimage hB.nullMeasurableSet
  have h1 := (measureReal_mono (hsub j)).trans_eq eq
  have h2 := (measureReal_mono (Set.union_subset (hsub j) (hsub k))).trans_eq eq
  have hu := measureReal_union_add_inter (μ:=P) (s:=A j) (t:=A k) ((hm _).inter (hm _))
  rw [single,single,inter] at hu
  rw [single] at h1
  change b*q ≤ _ ∧ 2*(b*q)-(b*q)^2 ≤ _
  refine ⟨h1,?_⟩
  change 2*(b*q)-(b*q)^2 ≤ (iid d ν).real B
  linarith only [hu,h2]

end Lower225299
end

section
open OMA.S_mo_225299 Finset

namespace Branch225299

private def kids {d : ℕ} (p : List (Fin d)) : Finset (Edge d) :=
  Finset.univ.image (fun i : Fin d => ⟨p ++ [i], by simp⟩)

private def tested {d : ℕ} (T : Finset (Edge d)) : Finset (Edge d) :=
  kids [] ∪ T.biUnion (fun e => kids e.val)

private lemma tested_card {d : ℕ} (T : Finset (Edge d)) :
    (tested T).card ≤ d*(T.card+1) := by
  have hc (p : List (Fin d)) : (kids p).card ≤ d := by
    simpa [kids] using (Finset.card_image_le (s := (univ : Finset (Fin d)))
      (f := fun i : Fin d => (⟨p ++ [i], by simp⟩ : Edge d)))
  calc
    _ ≤ (kids ([] : List (Fin d))).card + (T.biUnion (fun e => kids e.val)).card :=
      Finset.card_union_le .. 
    _ ≤ d + ∑ _e ∈ T, d := Nat.add_le_add (hc _) (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun e _ => hc e.val)))
    _ = _ := by simp; ring

private lemma tested_of_parent {d : ℕ} {S : Finset (Edge d)} (e : Edge d)
    (h : ∀ he : e.val.dropLast ≠ [], (⟨e.val.dropLast,he⟩ : Edge d) ∈ S) :
    e ∈ tested S := by
  let j := e.val.getLast e.property
  have eh : (⟨e.val.dropLast ++ [j],by simp⟩ : Edge d) = e := by
    apply Subtype.ext
    exact List.dropLast_append_getLast e.property
  have hk : e ∈ kids e.val.dropLast := mem_image.mpr ⟨j,mem_univ _,eh⟩
  by_cases hp : e.val.dropLast = []
  · exact mem_union_left _ (hp ▸ hk)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨⟨_,hp⟩,h hp,hk⟩)

private lemma subset_of_agree {d : ℕ} {T S X : Finset (Edge d)} (ht : Rooted T)
    (hTX : T ⊆ X) (hXS : ∀ e ∈ tested S, e ∈ X → e ∈ S) : T ⊆ S := by
  intro e he
  induction hm : e.val.length using Nat.strong_induction_on generalizing e with
  | h m ih =>
    apply hXS e _ (hTX he)
    apply tested_of_parent
    intro hp
    let p : Edge d := ⟨e.val.dropLast,hp⟩
    have hlen : p.val.length = m-1 := by simp [p,List.length_dropLast,hm]
    have hpos : 0 < m := hm ▸ List.length_pos_iff.mpr e.property
    exact ih (m-1) (by omega) (ht e he hp) hlen

private def cell {d : ℕ} (U T : Finset (Edge d)) : Finset (Finset (Edge d)) :=
  ((U \ tested T).powerset).image (fun F => T ∪ F)

private lemma cell_agree {d : ℕ} {U T X : Finset (Edge d)} (hx : X ∈ cell U T) :
    T ⊆ X ∧ ∀ e ∈ tested T, e ∈ X → e ∈ T := by
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hx
  refine ⟨subset_union_left,fun e he h => ?_⟩
  rcases mem_union.mp h with h | h
  · exact h
  · exact False.elim ((mem_sdiff.mp ((mem_powerset.mp hF) h)).2 he)

private lemma rooted_sub_tested {d : ℕ} {T : Finset (Edge d)} (h : Rooted T) : T ⊆ tested T :=
  fun e he => tested_of_parent e (h e he)

private lemma card_cell {d : ℕ} {U T : Finset (Edge d)} (h : Rooted T)
    (hU : tested T ⊆ U) : (cell U T).card = 2^(U.card-(tested T).card) := by
  classical
  unfold cell
  rw [card_image_of_injOn,card_powerset,card_sdiff_of_subset hU]
  intro A hA B hB heq
  have recover (F : Finset (Edge d)) (hF : F ∈ (U \ tested T).powerset) :
      (T ∪ F) \ T = F := by
    ext e
    have hn (he : e ∈ F) : e ∉ T :=
      fun hT => ((mem_sdiff.mp ((mem_powerset.mp hF) he)).2) (rooted_sub_tested h hT)
    simp only [mem_sdiff,mem_union]
    tauto
  exact (recover A hA).symm.trans ((congrArg (fun V => V \ T) heq).trans (recover B hB))

theorem card_candidates_exp (d : ℕ) : ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ,
    (candidates d n).card ≤ B^(n+1) := by
  classical
  refine ⟨2^d,by positivity,?_⟩
  intro n
  let C := candidates d n
  let U := C.biUnion tested
  let k := d*(n+1)
  have subU {T} (hT : T ∈ C) : tested T ⊆ U := fun _ h => mem_biUnion.mpr ⟨T,hT,h⟩
  have dis : (C : Set (Finset (Edge d))).PairwiseDisjoint (cell U) := by
    intro T ht S hs hne
    apply Finset.disjoint_left.mpr
    intro X hx hy
    obtain ⟨htx,hxt⟩ := cell_agree hx
    obtain ⟨hsx,hxs⟩ := cell_agree hy
    exact hne (Subset.antisymm (subset_of_agree (mem_candidates.mp ht).2 htx hxs)
      (subset_of_agree (mem_candidates.mp hs).2 hsx hxt))
  have hcells : C.biUnion (cell U) ⊆ U.powerset := by
    intro X hx
    obtain ⟨T,hT,hX⟩ := mem_biUnion.mp hx
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hX
    apply mem_powerset.mpr
    apply union_subset ((rooted_sub_tested (mem_candidates.mp hT).2).trans (subU hT))
    exact (mem_powerset.mp hF).trans sdiff_subset
  have each {T} (hT : T ∈ C) : 2^(U.card-k) ≤ (cell U T).card := by
    rw [card_cell (mem_candidates.mp hT).2 (subU hT)]
    apply Nat.pow_le_pow_right (by decide)
    have hb := tested_card T
    rw [(mem_candidates.mp hT).1] at hb
    exact Nat.sub_le_sub_left hb _
  have bound : C.card * 2^(U.card-k) ≤ 2^U.card := calc
    _ = ∑ _T ∈ C, 2^(U.card-k) := by simp
    _ ≤ ∑ T ∈ C, (cell U T).card := sum_le_sum fun _ hT => each hT
    _ = _ := (card_biUnion dis).symm
    _ ≤ _ := (card_le_card hcells).trans_eq (card_powerset _)
  rw [← pow_mul]
  change C.card ≤ 2^k
  apply Nat.le_of_mul_le_mul_right (c := 2^(U.card-k))
  · apply bound.trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · positivity

end Branch225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Lower225299
open Branch225299
variable {d : ℕ}

theorem chernoff_candidates (z : Fin d) {r t : ℝ} (hr : 0 < r) (ht : t ≤ 0)
    (n : ℕ) (v : ℝ) : prob z (expMeasure r) n v ≤
      ((candidates d n).card : ℝ) * (exp (-t*v) * (r/(r-t))^n) := by
  classical
  let ν := expMeasure r
  let _ := isProbabilityMeasure_expMeasure hr
  let P := iid d ν
  let _ : IsProbabilityMeasure P := by dsimp [P,ν]; infer_instance
  let X := fun e (w : Edge d → ℝ) => w e
  have hi : iIndepFun X P := iIndepFun_infinitePi (X:=fun _ x => x) (fun _ => measurable_id)
  have hm (e : Edge d) : Measurable (X e) := measurable_pi_apply e
  have hmg (e : Edge d) : mgf (X e) P t = r/(r-t) :=
    (mgf_preserving (measurePreserving_eval_infinitePi (fun _ : Edge d => ν) e)
      measurable_id t).trans (exp_mgf hr (ht.trans_lt hr))
  have hpos : 0 < r/(r-t) := div_pos hr (by linarith)
  let A := fun T : Finset (Edge d) => {w : Edge d → ℝ | (∑ e ∈ T, X e) w ≤ v}
  have hA (T) (hT : T ∈ candidates d n) :
      P.real (A T) ≤ exp (-t*v)*(r/(r-t))^n := by
    have hint := exp_sum_int hi hm T (t:=t) (fun e _ =>
      mgf_pos_iff.mp (by rw [hmg]; exact hpos))
    have hc := measure_le_le_exp_mul_mgf v ht hint
    rw [hi.mgf_sum hm, prod_congr rfl (fun e _ => hmg e),prod_const,(mem_candidates.mp hT).1] at hc
    exact hc
  have hs : {w | cost z n w ≤ v} ⊆ ⋃ T ∈ candidates d n, A T := by
    intro w hw
    obtain ⟨T,hT,heq⟩ := cost_attained z n w
    apply Set.mem_iUnion₂.mpr
    refine ⟨T,hT,?_⟩
    change (∑ e ∈ T, X e) w ≤ v
    simpa [Finset.sum_apply,X,heq] using (show cost z n w ≤ v from hw)
  calc
    _ ≤ _ := measureReal_mono (μ:=P) hs (measure_ne_top _ _)
    _ ≤ ∑ T ∈ candidates d n, P.real (A T) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ candidates d n, (exp (-t*v)*(r/(r-t))^n) := sum_le_sum hA
    _ = _ := by simp

end Lower225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
namespace Lower225299
open Branch225299

theorem q_small {d : ℕ} (z : Fin d) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ x > 0, ∃ B > (0:ℝ), ∀ n : ℕ,
      q z (expMeasure r) n x ≤ B * exp (-(n:ℝ)*M) := by
  obtain ⟨K,hK,hcount⟩ := card_candidates_exp d
  let B : ℝ := K
  have hB : 0 < B := by dsimp [B]; exact_mod_cast hK
  let a := B*r*exp (M+1)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a⁻¹, inv_pos.mpr ha, B,hB,?_⟩
  intro n
  have hratio : B*(r/(r+a))*exp 1 ≤ exp (-M) := by
    rw [show B*(r/(r+a))*exp 1 = (B*r*exp 1)/(r+a) by ring]
    apply (div_le_iff₀ (by linarith : 0 < r+a)).mpr
    calc B*r*exp 1 = exp (-M)*a := by
           dsimp [a]
           rw [show exp (-M)*(B*r*exp (M+1)) = B*r*(exp (-M)*exp (M+1)) by ring,
             ← exp_add, show -M+(M+1)=1 by ring]
         _ ≤ exp (-M)*(r+a) := by gcongr; linarith
  have hcard : ((candidates d n).card : ℝ) ≤ B^(n+1) := by dsimp [B]; exact_mod_cast hcount n
  have he : exp (a*((n:ℝ)*a⁻¹)) = (exp 1)^n := by
    rw [show a*((n:ℝ)*a⁻¹) = n*1 by field_simp, Real.exp_nat_mul]
  calc
    _ ≤ _ := chernoff_candidates z hr (show -a ≤ 0 by linarith) n ((n:ℝ)*a⁻¹)
    _ = ((candidates d n).card : ℝ) * ((exp 1)^n * (r/(r+a))^n) := by rw [neg_neg,sub_neg_eq_add,he]
    _ ≤ B^(n+1)*((exp 1)^n * (r/(r+a))^n) := by gcongr
    _ = B*(B*(r/(r+a))*exp 1)^n := by rw [pow_succ,mul_pow,mul_pow]; ring
    _ ≤ B*(exp (-M))^n := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring

end Lower225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology
namespace Lower225299
open Branch225299

theorem le_center_of_small_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hm : ∀ n : ℕ, 0 < n → Measurable (X n) ∧ (∀ᵐ w ∂P, 0 ≤ X n w) ∧ Integrable (X n) P)
    (hb : atTop.IsBoundedUnder (· ≤ ·) (fun n => ∫ w, X n w ∂P))
    (hq : Tendsto (fun n => P.real {w | X n w ≤ x}) atTop (𝓝 0)) :
    x ≤ liminf (fun n => ∫ w, X n w ∂P) atTop := by
  have hl : Tendsto (fun n => x * (1 - P.real {w | X n w ≤ x})) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub hq)
  have hpt (n) (hn : 0 < n) :
      x * (1 - P.real {w | X n w ≤ x}) ≤ ∫ w, X n w ∂P := by
    obtain ⟨hme,hp,hi⟩ := hm n hn
    have hset : MeasurableSet {w | X n w ≤ x} := measurableSet_le hme measurable_const
    have hsub : {w | X n w ≤ x}ᶜ ⊆ {w | x ≤ X n w} := by
      intro w hw
      change ¬ X n w ≤ x at hw
      exact (lt_of_not_ge hw).le
    have hmono := measureReal_mono (μ:=P) hsub
    rw [measureReal_compl hset,show P.real Set.univ = 1 by simp [Measure.real]] at hmono
    exact (mul_le_mul_of_nonneg_left hmono hx).trans (mul_meas_ge_le_integral_of_nonneg hp hi x)
  by_contra! hc
  obtain ⟨y,hcy,hyx⟩ := exists_between hc
  apply (not_le_of_gt hcy)
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [hl.eventually (lt_mem_nhds hyx),eventually_gt_atTop 0] with n hh hn
  exact hh.le.trans (hpt n hn)

theorem iid_le_center {d : ℕ} (z : Fin d) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hq : Tendsto (fun n => q z (expMeasure r) n x) atTop (𝓝 0)) :
    x ≤ liminf (fun n => ∫ w, cost z n w / (n:ℝ) ∂(iid d (expMeasure r))) atTop := by
  let _ := isProbabilityMeasure_expMeasure hr
  let P := iid d (expMeasure r)
  let X := fun n (w : Edge d → ℝ) => cost z n w/(n:ℝ)
  let M := ∫ u : ℝ, u^2 ∂(expMeasure r)
  have hm (n : ℕ) (hn : 0 < n) : Measurable (X n) ∧ (∀ᵐ w ∂P, 0 ≤ X n w) ∧ Integrable (X n) P ∧
      Integrable (fun w => X n w ^ 2) P ∧ (∫ w, X n w^2 ∂P) ≤ M := by
    have hw (e : Edge d) : Measurable (fun w : Edge d → ℝ => w e) ∧ P.map (fun w => w e) = expMeasure r :=
      ⟨measurable_pi_apply _, (measurePreserving_eval_infinitePi _ e).map_eq⟩
    have he : minAverage (fun (e : Edge d) (w : Edge d → ℝ) => w e) n = X n :=
      funext (minAverage_eq z n _)
    rw [← he]; exact exp_average_moments z hr hw hn
  apply le_center_of_small_tail (P:=P) X hx (fun n hn =>
    ⟨(hm n hn).1,(hm n hn).2.1,(hm n hn).2.2.1⟩)
  · refine ⟨1+M,?_⟩
    change ∀ᶠ n in atTop, (∫ w, X n w ∂P) ≤ 1+M
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_,_,hi,hi2,hb⟩ := hm n hn
    have hpt (w) : X n w ≤ 1 + X n w^2 := by nlinarith [sq_nonneg (X n w - 1)]
    have hh := integral_mono hi ((integrable_const 1).add hi2) hpt
    change (∫ w, X n w ∂P) ≤ ∫ w, 1 + X n w^2 ∂P at hh
    rw [integral_add (integrable_const (1:ℝ)) hi2] at hh
    simp at hh; linarith
  · apply hq.congr'
    filter_upwards [eventually_gt_atTop 0] with n (hn : 0 < n)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold q prob
    congr 1
    ext w
    change cost z n w ≤ n*x ↔ cost z n w/(n:ℝ) ≤ x
    rw [div_le_iff₀ hn',mul_comm x]

theorem q_tends_zero_of_exp {d : ℕ} (z : Fin d) (ν : Measure ℝ) {x a B : ℝ}
    (ha : 0 < a) (hq : ∀ᶠ n : ℕ in atTop, q z ν n x ≤ B * exp (-(n:ℝ)*a)) :
    Tendsto (fun n => q z ν n x) atTop (𝓝 0) := by
  have hbase : exp (-a) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-a)).le hbase
  have hlim' := (tendsto_const_nhds (x:=B) (f:=atTop (α:=ℕ))).mul hlim
  apply squeeze_zero' (Eventually.of_forall (fun n => prob_nonneg z ν n _)) hq
  simpa [← Real.exp_nat_mul,neg_mul,mul_neg] using hlim'

end Lower225299
end

section
open Filter Set Real
open scoped Topology
namespace Lower225299

private noncomputable def padded (p : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -log p
  | n+2 => -2*log p-log (q n)

theorem tail_limit {p : ℝ} {q : ℕ → ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hz : q 0 = 1)
    (hq : ∀ n, 0 < q n) (hq1 : ∀ n, q n ≤ 1)
    (step : ∀ n, p*q n ≤ q (n+1)) (glue : ∀ n m, p^2*q n*q m ≤ q (n+m+2)) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun n : ℕ => -log (q n)/(n:ℝ)) atTop (𝓝 L) := by
  let v := padded p q
  have one (m : ℕ) : v (m+3) ≤ v (m+2) + v 1 := by
    have hh := log_le_log (mul_pos hp (hq m)) (step m)
    rw [log_mul hp.ne' (hq m).ne'] at hh
    change -2*log p-log (q (m+1)) ≤ -2*log p-log (q m) + -log p
    linarith
  have both (m n : ℕ) : v ((m+2)+(n+2)) ≤ v (m+2) + v (n+2) := by
    have hh := log_le_log (mul_pos (mul_pos (sq_pos_of_pos hp) (hq m)) (hq n)) (glue m n)
    rw [log_mul (mul_pos (sq_pos_of_pos hp) (hq m)).ne' (hq n).ne',
      log_mul (sq_pos_of_pos hp).ne' (hq m).ne',Real.log_pow] at hh
    rw [show (m+2)+(n+2) = (m+n+2)+2 by omega]
    change -2*log p-log (q (m+n+2)) ≤ (-2*log p-log (q m))+(-2*log p-log (q n))
    push_cast at hh
    linarith
  have hv : Subadditive v := by
    intro m n
    rcases m with _|_|m <;> rcases n with _|_|n
    · simp [v,padded]
    · simp [v,padded]
    · simp [v,padded]
    · simp [v,padded]
    · simp [v,padded,hz]; ring_nf; rfl
    · rw [Nat.add_comm 1,add_comm (v 1)];exact one n
    · simp [v,padded]
    · exact one m
    · exact both m n
  have hnon (n : ℕ) : 0 ≤ v n := by
    rcases n with _|_|n
    · rfl
    · exact neg_nonneg.mpr (log_nonpos hp.le hp1)
    · change 0 ≤ -2*log p-log (q n)
      linarith [log_nonpos hp.le hp1,log_nonpos (hq n).le (hq1 n)]
  have hb : BddBelow (range fun n : ℕ => v n / (n:ℝ)) :=
    ⟨0,fun _ ⟨n,hn⟩ => hn ▸ div_nonneg (hnon n) (by positivity)⟩
  have hlim := hv.tendsto_lim hb
  have hpos : 0 ≤ hv.lim := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall (fun n => div_nonneg (hnon n) (by positivity)))
  refine ⟨hv.lim,hpos,?_⟩
  have shift := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => v n/(n:ℝ)) 2).2 hlim
  have h2 : Tendsto (fun n : ℕ => (2:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => 2*log p/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have th := (shift.mul (tendsto_const_nhds.add h2 : Tendsto (fun n : ℕ => (1:ℝ)+2/(n:ℝ)) atTop _)).add h3
  simp only [add_zero,mul_one] at th
  apply th.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [v,padded,Nat.cast_add,Nat.cast_ofNat]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

end Lower225299
end

section
open Filter Set Real
open scoped Topology
namespace Lower225299

/-- Two blocks of sizes N and floor(γN) yield every real slope, including irrational slopes. -/
theorem convex_of_mixed_cost {A : ℕ → ℝ → ℝ} {L : ℝ → ℝ}
    (conv : ∀ x>0, Tendsto (fun n : ℕ => A n x/(n:ℝ)) atTop (𝓝 (L x)))
    (join : ∀ x y z : ℝ, 0<x → x<y → y<z → ∃ C : ℝ, ∀ n m : ℕ,
      (m:ℝ)*(z-y) ≤ (n:ℝ)*(y-x) → A (n+m+2) y ≤ A n x + A m z + C) :
    ConvexOn ℝ (Ioi 0) L := by
  apply convexOn_iff_slope_mono_adjacent.mpr
  refine ⟨convex_Ioi _,?_⟩
  intro x y z hx hz hxy hyz
  have hx0 : 0<x := hx
  have hy0 := hx0.trans hxy
  have hγ : 0 < (y-x)/(z-y) := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hyz)
  let γ := (y-x)/(z-y)
  let m := fun n : ℕ => ⌊γ*(n:ℝ)⌋₊
  let k := fun n : ℕ => n + m n + 2
  obtain ⟨C,hC⟩ := join x y z hx hxy hyz
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop γ hγ
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ k n by dsimp [k];omega) tendsto_id
  have hγm : Tendsto (fun n : ℕ => (m n:ℝ)/(n:ℝ)) atTop (𝓝 γ) :=
    (tendsto_nat_floor_mul_div_atTop hγ.le).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (2:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hC0 : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => (k n:ℝ)/(n:ℝ)) atTop (𝓝 (1+γ)) := by
    have hh := (tendsto_const_nhds.add hγm : Tendsto (fun n : ℕ => (1:ℝ)+(m n:ℝ)/(n:ℝ)) atTop _).add h2
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [k,add_div,show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  have hleft := ((conv y hy0).comp hk).mul hratio
  have hright := ((conv x hx).add (((conv z hz).comp hm).mul hγm)).add hC0
  rw [add_zero] at hright
  have hfinal : L y*(1+γ) ≤ L x + L z * γ := by
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [eventually_gt_atTop 0,hm.eventually (eventually_gt_atTop 0)] with n hn hmn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hm' : 0 < (m n:ℝ) := by exact_mod_cast hmn
    have hk' : 0 < (k n:ℝ) := by exact_mod_cast (show 0 < k n by dsimp [k];omega)
    have hfloor : (m n:ℝ) ≤ γ*n := Nat.floor_le (mul_nonneg hγ.le hn'.le)
    have hcoef : (m n:ℝ)*(z-y) ≤ (n:ℝ)*(y-x) := by
      calc
        _ ≤ γ*n*(z-y) := mul_le_mul_of_nonneg_right hfloor (sub_pos.mpr hyz).le
        _ = _ := by dsimp [γ]; field_simp
    have h := div_le_div_of_nonneg_right (hC n (m n) hcoef) hn'.le
    change A (k n) y/(k n:ℝ) * ((k n:ℝ)/(n:ℝ)) ≤ A n x/(n:ℝ) + A (m n) z/(m n:ℝ)*((m n:ℝ)/(n:ℝ)) + C/(n:ℝ)
    field_simp [hn'.ne',hm'.ne',hk'.ne'] at h ⊢
    nlinarith
  apply (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mpr
  dsimp [γ] at hfinal
  field_simp [sub_pos.mpr hyz] at hfinal
  linarith

end Lower225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Lower225299
open Branch225299
variable {d : ℕ}

noncomputable def rate (z : Fin d) (r x : ℝ) : ℝ :=
  liminf (fun n : ℕ => -log (q z (expMeasure r) n x)/(n:ℝ)) atTop

theorem q_zero (z : Fin d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    q z ν 0 x = 1 := by
  have hh (w : Edge d → ℝ) : cost z 0 w = 0 := by
    obtain ⟨T,ht,he⟩ := cost_attained z 0 w
    have := Finset.card_eq_zero.mp (mem_candidates.mp ht).1
    simpa [this] using he.symm
  simp [q,prob,hh]

theorem rate_limit (z j k : Fin d) (hjk : j ≠ k) {r x : ℝ} (hr : 0<r) (hx : 0<x) :
    0 ≤ rate z r x ∧ Tendsto (fun n : ℕ => -log (q z (expMeasure r) n x)/(n:ℝ))
      atTop (𝓝 (rate z r x)) := by
  let ν := expMeasure r
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hr
  let p := ν.real (Set.Iic x)
  have hp : 0 < p := root_pos hr hx
  have step (n : ℕ) : p*q z ν n x ≤ q z ν (n+1) x := by
    have h := (amplify z j k hjk ν n ((n:ℝ)*x) x).1
    simpa [q,Nat.cast_succ,add_mul] using h
  have glue (n m : ℕ) : p^2*q z ν n x*q z ν m x ≤ q z ν (n+m+2) x := by
    have h := graft z j k hjk ν n m ((n:ℝ)*x) ((m:ℝ)*x) x
    simpa [q,Nat.cast_add,add_mul] using h
  obtain ⟨L,hpos,hlim⟩ := tail_limit hp (by exact measureReal_le_one) (q_zero z ν x)
    (fun n => positive z n hp) (fun n => prob_le_one z ν n _) step glue
  have he : rate z r x = L := hlim.liminf_eq
  exact he.symm ▸ ⟨hpos,hlim⟩

theorem rate_convex (z j k : Fin d) (hjk : j ≠ k) {r : ℝ} (hr : 0<r) :
    ConvexOn ℝ (Ioi 0) (rate z r) := by
  let ν := expMeasure r
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hr
  apply convex_of_mixed_cost (A:=fun n x => -log (q z ν n x)) (fun x hx => (rate_limit z j k hjk hr hx).2)
  intro x y w hx hxy hyw
  have hy := hx.trans hxy
  have hw := hy.trans hyw
  let p := ν.real (Set.Iic y)
  have hp : 0<p := root_pos hr hy
  refine ⟨-2*log p,fun n m hcoef => ?_⟩
  have hg := graft z j k hjk ν n m ((n:ℝ)*x) ((m:ℝ)*w) y
  have H : p^2*q z ν n x*q z ν m w ≤ q z ν (n+m+2) y := by
    apply hg.trans (prob_mono z ν (n+m+2) _)
    push_cast
    linarith
  have hnx := positive z (ν:=ν) n (root_pos hr hx)
  have hmw := positive z (ν:=ν) m (root_pos hr hw)
  have hh := log_le_log (mul_pos (mul_pos (sq_pos_of_pos hp) hnx) hmw) H
  rw [log_mul (mul_pos (sq_pos_of_pos hp) hnx).ne' hmw.ne',log_mul (sq_pos_of_pos hp).ne' hnx.ne',Real.log_pow] at hh
  push_cast at hh
  linarith
end Lower225299
end

section
open Filter Set Real
open scoped Topology
namespace Lower225299

/-- Two independent branches force a positive rate below any threshold at which the lower
tail stays bounded away from one. -/
theorem amplify_rate {P : ℕ → ℝ → ℝ} {x y u p β L : ℝ} (hx : 0<x) (hxy : x<y)
    (hu : 0<u) (_hp : 0<p) (hγ : 1 < 2*p-p^2*(1-β))
    (hsep : ∀ᶠ n : ℕ in atTop, P n ((n:ℝ)*y) ≤ 1-β)
    (mono : ∀ n, Monotone (P n)) (nn : ∀ n v, 0 ≤ P n v)
    (pos : ∀ n : ℕ, 0 < P n ((n:ℝ)*x))
    (amp : ∀ n v, 2*(p*P n v)-(p*P n v)^2 ≤ P (n+1) (v+u))
    (lim : Tendsto (fun n : ℕ => -log (P n ((n:ℝ)*x))/(n:ℝ)) atTop (𝓝 L)) :
    0 < L := by
  let δ := (y-x)/u
  let γ := 2*p-p^2*(1-β)
  have hδ : 0<δ := div_pos (sub_pos.mpr hxy) hu
  have hγ' : 0<γ := zero_lt_one.trans hγ
  have hlog : 0 < log γ := log_pos hγ
  obtain ⟨N,hN⟩ := eventually_atTop.1 hsep
  have bound (n : ℕ) (hn : N ≤ n) (j : ℕ) (hj : (j:ℝ) ≤ δ*n) :
      γ^j * P n ((n:ℝ)*x) ≤ P (n+j) ((n:ℝ)*x+(j:ℝ)*u) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : (j:ℝ) ≤ δ*n := by push_cast at hj; linarith
      have h := ih hj'
      let v := (n:ℝ)*x+(j:ℝ)*u
      have hth : v ≤ ((n+j:ℕ):ℝ)*y := by
        have hju := mul_le_mul_of_nonneg_right hj' hu.le
        have he : δ*(n:ℝ)*u = (n:ℝ)*(y-x) := by dsimp [δ];field_simp
        rw [he] at hju
        dsimp [v]; push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (hx.trans hxy).le]
      have hq := ((mono _ hth).trans (hN (n+j) (by omega)))
      have hnn := nn (n+j) v
      have hh : γ * P (n+j) v ≤ 2*(p*P (n+j) v)-(p*P (n+j) v)^2 := by
        dsimp [γ]; nlinarith [mul_nonneg (sq_nonneg p) (mul_nonneg hnn (sub_nonneg.mpr hq))]
      have hab := (mul_le_mul_of_nonneg_left h hγ'.le).trans (hh.trans (amp (n+j) v))
      simpa only [pow_succ,Nat.cast_succ,add_mul,mul_add,one_mul,mul_one,v,add_assoc,mul_assoc,mul_left_comm,mul_comm] using hab
  have hratio : Tendsto (fun n : ℕ => (⌊δ*(n:ℝ)⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 δ) :=
    (tendsto_nat_floor_mul_div_atTop hδ.le).comp tendsto_natCast_atTop_atTop
  have hlim := hratio.mul_const (log γ)
  have hle : δ * log γ ≤ L := by
    apply le_of_tendsto_of_tendsto hlim lim
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn0
    let j := ⌊δ*(n:ℝ)⌋₊
    have hj : (j:ℝ) ≤ δ*n := Nat.floor_le (mul_nonneg hδ.le (Nat.cast_nonneg _))
    have hh := bound n hn j hj
    have hth : (n:ℝ)*x+(j:ℝ)*u ≤ ((n+j:ℕ):ℝ)*y := by
      have hju := mul_le_mul_of_nonneg_right hj hu.le
      have he : δ*(n:ℝ)*u = (n:ℝ)*(y-x) := by dsimp [δ];field_simp
      rw [he] at hju;push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (hx.trans hxy).le]
    have hle1 := (hh.trans ((mono _ hth).trans (hN (n+j) (by omega))))
    have hpos := pos n
    have hβ : 0<β := by
      by_contra! hβ
      have h1 : p^2 ≤ p^2*(1-β) := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) hβ]
      nlinarith [sq_nonneg (p-1)]
    have hl := log_nonpos (mul_nonneg (pow_nonneg hγ'.le _) hpos.le) (hle1.trans (by linarith))
    rw [log_mul (pow_pos hγ' _).ne' hpos.ne',Real.log_pow] at hl
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn0
    change (j:ℝ)/(n:ℝ)*log γ ≤ _
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hl]) hn'.le
  exact (mul_pos hδ hlog).trans_le hle

end Lower225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Lower225299
open Branch225299
variable {d : ℕ}

/-- The uniform second-moment bound prevents all the mean from lying on a rare tail. -/
private theorem truncation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hm : Measurable X) (hi : Integrable X μ) (hi2 : Integrable (fun ω ↦ X ω ^ 2) μ)
    {y A : ℝ} (hy : 0 ≤ y) (ha : 0 < A) :
    A*(∫ ω, X ω ∂μ) ≤ A*y + μ.real {ω | y ≤ X ω} * A^2 + ∫ ω, X ω ^ 2 ∂μ := by
  let E := {ω | y ≤ X ω}
  have he : MeasurableSet E := measurableSet_le measurable_const hm
  let f := E.indicator (fun _ : Ω ↦ A^2)
  have hf : Integrable f μ := (integrable_const _).indicator he
  have hpt (ω : Ω) : A*X ω ≤ A*y + f ω + X ω^2 := by
    by_cases h : ω ∈ E
    · simp [f,h]; nlinarith [sq_nonneg (A-X ω),sq_nonneg (X ω),sq_nonneg A,mul_nonneg ha.le hy]
    · have hxy : X ω ≤ y := le_of_lt (lt_of_not_ge h)
      simp [f,h]; nlinarith [mul_le_mul_of_nonneg_left hxy ha.le,sq_nonneg (X ω)]
  have hu := integral_mono (hi.const_mul A) (((integrable_const (A*y)).add hf).add hi2) hpt
  have hh : ∫ ω, f ω ∂μ = μ.real E * A^2 := by simpa [f,smul_eq_mul] using integral_indicator_const (μ:=μ) (A^2) he
  change (∫ ω, A*X ω ∂μ) ≤ ∫ ω, (A*y + f ω) + X ω^2 ∂μ at hu
  have hf' : Integrable (fun ω ↦ A*y + f ω) μ := (integrable_const (A*y)).add hf
  rw [integral_add hf' hi2, integral_add (integrable_const (A*y)) hf,hh,
    integral_const_mul] at hu
  simpa using hu


noncomputable def center (z : Fin d) (r : ℝ) : ℝ :=
  liminf (fun n : ℕ => ∫ w, cost z n w/(n:ℝ) ∂iid d (expMeasure r)) atTop

theorem gap (z : Fin d) {r y : ℝ} (hr : 0<r) (hy : 0<y) (hyc : y < center z r) :
    ∃ β > (0:ℝ), ∀ᶠ n : ℕ in atTop, q z (expMeasure r) n y ≤ 1-β := by
  let P := iid d (expMeasure r)
  let X := fun n (w : Edge d → ℝ) => cost z n w / (n:ℝ)
  let m := fun n : ℕ => ∫ w, X n w ∂P
  let c := center z r
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let M := ∫ x : ℝ, x^2 ∂expMeasure r
  have hmoment (n : ℕ) (hn : 0 < n) : Measurable (X n) ∧ (∀ᵐ w ∂P, 0 ≤ X n w) ∧ Integrable (X n) P ∧
      Integrable (fun w ↦ X n w ^ 2) P ∧ (∫ w, X n w^2 ∂P) ≤ M := by
    have hw (e : Edge d) : Measurable (fun w : Edge d → ℝ ↦ w e) ∧ P.map (fun w ↦ w e) = expMeasure r :=
      ⟨measurable_pi_apply _, (measurePreserving_eval_infinitePi _ e).map_eq⟩
    have he : minAverage (fun (e : Edge d) (w : Edge d → ℝ) ↦ w e) n = X n :=
      funext (minAverage_eq z n _)
    rw [← he]; exact exp_average_moments z hr hw hn
  have low : atTop.IsBoundedUnder (· ≥ ·) m := by
    refine ⟨0, ?_⟩; change ∀ᶠ n in atTop, 0 ≤ m n; filter_upwards [eventually_gt_atTop 0] with n hn using integral_nonneg_of_ae (hmoment n hn).2.1

  obtain ⟨v,hyv,hvc⟩ := exists_between hyc
  obtain ⟨t,hvt,htc⟩ := exists_between hvc
  let e := t-v
  have he : 0<e := sub_pos.mpr hvt
  let A := (|M|+1)/e
  have ha : 0 < A := by dsimp [A];positivity
  have hAe : A*e=|M|+1 := by dsimp [A];field_simp
  have ha2 : 0 < A^2 := sq_pos_of_pos ha
  have hcent : t < liminf m atTop := htc
  refine ⟨1/A^2,div_pos zero_lt_one ha2,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_lt_of_lt_liminf hcent low] with n hn hc
  have hh := truncation (hmoment n hn).1 (hmoment n hn).2.2.1 (hmoment n hn).2.2.2.1 (hy.trans hyv).le ha
  have hm : e ≤ m n - v := by dsimp [e];linarith
  have hmass : 1/A^2 ≤ P.real {w | v ≤ X n w} := by
    apply (div_le_iff₀ ha2).2
    change e ≤ (∫ w, X n w ∂P)-v at hm
    linarith only [mul_le_mul_of_nonneg_left hm ha.le,hAe,hh,(hmoment n hn).2.2.2.2,le_abs_self M]
  have hs : {w | cost z n w ≤ (n:ℝ)*y} ⊆ {w | v ≤ X n w}ᶜ := by
    intro w hw hv
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have hw' : X n w ≤ y := (div_le_iff₀ hn').2 (by simpa [mul_comm] using hw)
    exact (not_le_of_gt hyv) (le_trans hv hw')
  have hq := measureReal_mono (μ:=P) hs
  rw [measureReal_compl (measurableSet_le measurable_const (hmoment n hn).1)] at hq
  rw [show P.real Set.univ = 1 by simp] at hq
  change P.real {w | cost z n w ≤ (n:ℝ)*y} ≤ _
  linarith

theorem root_amplifier {r β : ℝ} (hr : 0<r) (hβ : 0<β) :
    ∃ u>0, 1 < 2*(expMeasure r).real (Set.Iic u) - ((expMeasure r).real (Set.Iic u))^2*(1-β) := by
  let _ := isProbabilityMeasure_expMeasure hr
  have h0 : Tendsto (fun u : ℝ => exp (-(r*u))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  have hp : Tendsto (fun u : ℝ => (expMeasure r).real (Set.Iic u)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds.sub h0 : Tendsto (fun u : ℝ => (1:ℝ)-exp (-(r*u))) atTop _)
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [← cdf_eq_real,cdf_expMeasure_eq hr,if_pos hu.le]
  have ht : Tendsto (fun u : ℝ => 2*(expMeasure r).real (Set.Iic u) - ((expMeasure r).real (Set.Iic u))^2*(1-β)) atTop (𝓝 (2*1 - 1^2*(1-β))) := (hp.const_mul 2).sub ((hp.pow 2).mul_const (1-β))
  have hs : 1 < 2*(1:ℝ) - 1^2*(1-β) := by linarith
  exact ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (Ioi_mem_nhds hs))).exists
end Lower225299
end

section
open Filter Set Real
open scoped Topology
namespace Lower225299

theorem geometry {L : ℝ → ℝ} {c : ℝ} (hc : 0<c)
    (conv : ConvexOn ℝ (Ioi 0) L) (pos : ∀ x∈Ioo 0 c, 0<L x)
    (zero : ∀ x>c, L x=0) (large : ∀ a : ℝ, ∃ x>0, a < L x) :
    StrictAntiOn L (Ioc 0 c) ∧ L c = 0 ∧ ∀ a>0, ∃ x∈Ioo 0 c, L x=a := by
  have hcont : ContinuousOn L (Ioi 0) := conv.continuousOn isOpen_Ioi
  have hat : ContinuousAt L c := hcont.continuousAt (isOpen_Ioi.mem_nhds hc)
  have he : L =ᶠ[𝓝[>] c] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with x hx using zero x hx
  have h0 : L c=0 := tendsto_nhds_unique hat.continuousWithinAt (tendsto_const_nhds.congr' he.symm)
  refine ⟨?_,h0,?_⟩
  · intro x hx y hy hxy
    rcases hy.2.eq_or_lt with he|hlt
    · rw [he,h0];exact pos x ⟨hx.1,hxy.trans_eq he⟩
    · have hyy := pos y ⟨hy.1,hlt⟩
      have hh := conv.strictAntiOn (show c∈Ioi 0 from hc) hlt (h0 ▸ hyy)
      exact hh ⟨hx.1,hxy.le⟩ ⟨hy.1,show y ≤ y from le_rfl⟩ hxy
  · intro a ha
    obtain ⟨t,ht,hta⟩ := large a
    have htc : t<c := by
      by_contra! h
      rcases h.eq_or_lt with he|hlt
      · rw [← he,h0] at hta;linarith
      · rw [zero t hlt] at hta;linarith
    have hb : ContinuousOn L (Icc t c) := hcont.mono (fun x hx => ht.trans_le hx.1)
    obtain ⟨x,hx,hxa⟩ := intermediate_value_Icc' htc.le hb (show a∈Icc (L c) (L t) from ⟨h0 ▸ ha.le,hta.le⟩)
    refine ⟨x,⟨ht.trans_le hx.1,lt_of_le_of_ne hx.2 ?_⟩,hxa⟩
    rintro rfl;rw [h0] at hxa;linarith

theorem bounds_of_limit {q : ℕ → ℝ} {L : ℝ} (hp : ∀ n, 0<q n)
    (lim : Tendsto (fun n : ℕ => -log (q n)/(n:ℝ)) atTop (𝓝 L)) :
    (∀ a<L, ∀ᶠ n : ℕ in atTop, q n ≤ exp (-(n:ℝ)*a)) ∧
    (∀ b>L, ∀ᶠ n : ℕ in atTop, exp (-(n:ℝ)*b) ≤ q n) := by
  constructor
  · intro a ha
    filter_upwards [lim.eventually (Ioi_mem_nhds ha),eventually_gt_atTop 0] with n hn hn0
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn0
    have hh := (lt_div_iff₀ hn').1 hn
    rw [← exp_log (hp n)]
    exact exp_le_exp.mpr (by linarith)
  · intro b hb
    filter_upwards [lim.eventually (Iio_mem_nhds hb),eventually_gt_atTop 0] with n hn hn0
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn0
    have hh := (div_lt_iff₀ hn').1 hn
    rw [← exp_log (hp n)]
    exact exp_le_exp.mpr (by linarith)
end Lower225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Lower225299
open Branch225299
variable {d : ℕ}

private theorem canonical (z j k : Fin d) (hjk : j ≠ k) {r : ℝ} (hr : 0<r) :
    let c := center z r; let L := rate z r; let ν := expMeasure r
    0 < c ∧ StrictAntiOn L (Ioc 0 c) ∧ L c=0 ∧ (∀ a>0, ∃ x∈Ioo 0 c, L x=a) ∧
    ∀ x∈Ioo 0 c, (∀ a<L x, ∀ᶠ n : ℕ in atTop, q z ν n x ≤ exp (-(n:ℝ)*a)) ∧
      (∀ b>L x, ∀ᶠ n : ℕ in atTop, exp (-(n:ℝ)*b) ≤ q z ν n x) := by
  let c := center z r
  let ν := expMeasure r
  let L := rate z r
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hr
  have limits (x : ℝ) (hx : 0<x) := rate_limit z j k hjk hr hx
  have bounds (x : ℝ) (hx : 0<x) :=
    bounds_of_limit (fun n => positive z (ν:=ν) n (root_pos hr hx)) (limits x hx).2
  have large (a : ℝ) : ∃ x>0, a<L x := by
    obtain ⟨x,hx,B,hB,h⟩ := q_small z hr (a+1)
    refine ⟨x,hx,?_⟩
    suffices a+1 ≤ L x by linarith
    have hu : Tendsto (fun n : ℕ => log B/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hh := (tendsto_const_nhds (x:=a+1) (f:=atTop (α:=ℕ))).sub hu
    rw [sub_zero] at hh
    apply le_of_tendsto_of_tendsto hh (limits x hx).2
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := positive z (ν:=ν) n (root_pos hr hx)
    have hlog := log_le_log hp (h n)
    rw [log_mul hB.ne' (exp_pos _).ne',Real.log_exp] at hlog
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hn').2
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith
  have lowercenter (x : ℝ) (hx : 0<x) (hL : 0<L x) : x ≤ c := by
    have ha : 0<L x/2 := by linarith
    have hq := (bounds x hx).1 (L x/2) (by linarith)
    apply iid_le_center z hr hx.le
    apply q_tends_zero_of_exp z ν (B:=1) ha
    simpa using hq
  obtain ⟨x₀,hx₀,hL₀⟩ := large 0
  have hc : 0<c := hx₀.trans_le (lowercenter x₀ hx₀ hL₀)
  have zero (x : ℝ) (hx : c<x) : L x=0 :=
    le_antisymm (le_of_not_gt (fun h => hx.not_ge (lowercenter x (hc.trans hx) h))) (limits x (hc.trans hx)).1
  have positiveRate (x : ℝ) (hx : x∈Ioo 0 c) : 0<L x := by
    obtain ⟨y,hxy,hyc⟩ := exists_between hx.2
    obtain ⟨β,hβ,hs⟩ := gap z hr (hx.1.trans hxy) hyc
    obtain ⟨u,hu,hp⟩ := root_amplifier hr hβ
    exact amplify_rate (P:=prob z ν) hx.1 hxy hu (root_pos hr hu) hp hs
      (prob_mono z ν) (prob_nonneg z ν) (fun n => positive z (ν:=ν) n (root_pos hr hx.1))
      (fun n v => (amplify z j k hjk ν n v u).2) (limits x hx.1).2
  obtain ⟨hanti,hLc,onto⟩ := geometry hc (rate_convex z j k hjk hr) positiveRate zero large
  exact ⟨hc,hanti,hLc,onto,fun x hx => bounds x hx.1⟩
end Lower225299

open Branch225299

theorem OMA.solution : OMA.R_mo_225299_R1.H1 := by
  intro d hd Ω inst μ prob weight hi hw
  let z : Fin d := ⟨0,by omega⟩
  let k : Fin d := ⟨1,by omega⟩
  have hzk : z ≠ k := by intro hh; have := congrArg Fin.val hh; contradiction
  let r := 1/(d:ℝ)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hr : 0 < r := by dsimp [r]; positivity
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let P := iid d (expMeasure r)
  let sample := fun ω e => weight e ω
  have hp : MeasurePreserving sample μ P := weights_preserving hi hw
  let X := fun n (w : Edge d → ℝ) => cost z n w/(n:ℝ)
  have hm (n : ℕ) : Measurable (X n) := (continuous_cost z n).measurable.div_const _
  have he (n : ℕ) (ω : Ω) : minAverage weight n ω = X n (sample ω) := minAverage_eq z n weight ω
  have mean (n : ℕ) : (∫ ω, minAverage weight n ω ∂μ) = ∫ w, X n w ∂P := by
    simp_rw [he]
    rw [← hp.map_eq]; exact (integral_map hp.measurable.aemeasurable (hm n).aestronglyMeasurable).symm
  have tail (x : ℝ) : (fun n : ℕ => μ.real (minAverage weight n ⁻¹' Iic x)) =ᶠ[atTop]
      (fun n => Lower225299.q z (expMeasure r) n x) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have hs : minAverage weight n ⁻¹' Iic x = sample ⁻¹' {w | cost z n w ≤ (n:ℝ)*x} := by
      ext ω
      change minAverage weight n ω ≤ x ↔ _
      rw [he]
      change cost z n (sample ω)/(n:ℝ) ≤ x ↔ _
      rw [div_le_iff₀ hn',mul_comm x]
      rfl
    rw [hs]
    exact hp.measureReal_preimage (measurableSet_le (continuous_cost z n).measurable measurable_const).nullMeasurableSet
  change 0 < liminf (fun n => ∫ ω, minAverage weight n ω ∂μ) atTop ∧ _
  simp_rw [mean]
  obtain ⟨hc,hanti,hzer,onto,tailb⟩ := Lower225299.canonical z z k hzk hr
  refine ⟨hc,Lower225299.rate z r,hanti,hzer,onto,?_⟩
  intro x hx
  obtain ⟨hl,hu⟩ := tailb x hx
  constructor
  · intro a ha
    filter_upwards [tail x,hl a ha] with n he hn using he.le.trans hn
  · intro b hb
    filter_upwards [tail x,hu b hb] with n he hn using hn.trans he.ge
end
