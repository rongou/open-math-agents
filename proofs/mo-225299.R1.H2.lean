import OMAReductions.R_mo_225299_R1

/-!
# Upper-tail deviations for exponential weights on a branching tree

Credit: @Interne52105110.
To increase the minimum cost of an n-edge rooted subtree by at least n*s,
add n*s to every root edge. The d independent exponential densities of rate
1/d give this translation the factor exp(-n*s). A uniform second-moment
bound supplies positive mass near the center.

In the opposite direction, attach two optimal trees to distinct children.
The resulting moment bound, iterated along one branch with a fixed tree size
on the other, controls the normalized log moment-generating function near
zero. Comparing the optimum with each of the d independent branches then
transfers the bound from t/d to every t < 1. Chernoff's inequality gives
the matching exponent.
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

variable {d : ℕ}

theorem dominated_cgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t) (hXY : X ≤ᵐ[μ] Y)
    (hy : Integrable (fun ω => exp (t * Y ω)) μ) : cgf X μ t ≤ cgf Y μ t := by
  exact log_le_log (mgf_pos (dominated_exp_int hX ht hXY hy)) (mgf_mono_of_nonneg hXY ht hy)

theorem compare {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t < r)
    (z : Fin d) (sz : Fin d → ℕ) (S : Finset (Side d)) (m : ℕ) (a : ℝ)
    (hbound : ∀ u, a * cost z m (read u) ≤ ∑ i ∈ S, piece z sz i u) :
    F z (expMeasure r) m (a*t) ≤
      ∑ i ∈ S, Sum.elim (fun _ => log (r/(r-t))) (fun j => F z (expMeasure r) (sz j) t) i := by
  let _ := isProbabilityMeasure_expMeasure hr
  let P := sources d (expMeasure r)
  have hi : iIndepFun (piece z sz) P := terms_independent z sz _
  have hsum : Integrable (fun ω => exp (t * (∑ i ∈ S, piece z sz i) ω)) P := by
    apply exp_sum_int hi (measurable_piece _ _) S
    intro i _
    apply mgf_pos_iff.mp
    cases i with
    | inl j => rw [piece_left_mgf hr ht]; exact div_pos hr (sub_pos.mpr ht)
    | inr j => rw [piece_right_mgf hr]; exact mgf_pos (cost_int hr ht _ _)
  have hrw := mgf_preserving (read_preserving (d := d) (expMeasure r)) (continuous_cost z m).measurable (a*t)
  rw [← pieces_cgf hr ht]
  calc
    _ = cgf (fun u : Source d => a * cost z m (read u)) P t := by
      unfold F cgf
      rw [mgf_const_mul,hrw]
    _ ≤ _ := dominated_cgf (measurable_const.mul ((continuous_cost z m).measurable.comp read_measurable))
      ht0 (Eventually.of_forall (fun u => by simpa [Finset.sum_apply] using hbound u)) hsum

theorem upper_rec (hd : 0 < d) (z : Fin d) (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    F z (expMeasure (1/(d:ℝ))) (n+1) t ≤
      (d:ℝ) * F z (expMeasure (1/(d:ℝ))) n (t/(d:ℝ)) + (d:ℝ) * log ((1-t)⁻¹) := by
  let r : ℝ := 1/(d:ℝ)
  let s : ℝ := t/(d:ℝ)
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : s < r := (div_lt_div_iff_of_pos_right hD).mpr ht1
  let sz := fun _ : Fin d => n
  have hb (u : Source d) :
      (d:ℝ) * cost z (n+1) (read u) ≤ ∑ i : Side d, piece z sz i u := by
    have hh := Finset.sum_le_sum (s := (univ : Finset (Fin d)))
      (fun j _ => cost_le_attach z j n (read u))
    simpa [Fintype.sum_sum_type,Finset.sum_add_distrib,piece,term,sz] using hh
  have hh := compare hr (le_of_lt (by dsimp [s]; positivity : 0<s)) hs z sz univ (n+1) (d:ℝ) hb
  have hs' : (d:ℝ)*s = t := by dsimp [s]; field_simp
  have hr' : r/(r-s) = (1-t)⁻¹ := by dsimp [r,s]; field_simp
  simpa only [hs',Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hr',sz,add_comm] using hh

theorem comb_rec (z j k : Fin d) (hjk : j ≠ k) (νr : ℝ) (hr : 0<νr) (n m : ℕ)
    {t : ℝ} (ht : 0<t) (ht' : t<νr) :
    F z (expMeasure νr) (n+m+2) t ≤ F z (expMeasure νr) n t + F z (expMeasure νr) m t +
      2 * log (νr/(νr-t)) := by
  classical
  let S : Finset (Side d) := {Sum.inl j,Sum.inr j,Sum.inl k,Sum.inr k}
  let sz (i : Fin d) := if i=j then n else m
  have hb (u : Source d) : (1:ℝ) * cost z (n+m+2) (read u) ≤ ∑ i ∈ S, piece z sz i u := by
    simpa [S,piece,term,sz,hjk,Ne.symm hjk,add_assoc] using cost_le_split z hjk n m (read u)
  have hh := compare hr ht.le ht' z sz S (n+m+2) 1 hb
  simpa [S,sz,hjk,Ne.symm hjk,two_mul,add_comm,add_assoc,add_left_comm] using hh

theorem upper_int (hd : 0<d) (z : Fin d) (n : ℕ) {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    Integrable (fun w => exp (t * cost z (n+1) w)) (iid d (expMeasure (1/(d:ℝ)))) := by
  let r : ℝ := 1/(d:ℝ)
  let s : ℝ := t/(d:ℝ)
  let sz := fun _ : Fin d => n
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr : 0<r := by dsimp [r]; positivity
  have hs : s<r := (div_lt_div_iff_of_pos_right hd').mpr ht1
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  let ν := expMeasure r
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hr
  let P := sources d ν
  let Y := ∑ i : Side d, piece z sz i
  have hind : iIndepFun (piece z sz) P := terms_independent z sz _
  have hy : Integrable (fun ω => exp (s * Y ω)) P := by
    refine exp_sum_int hind (measurable_piece _ _) _ ?_
    intro i hi
    apply mgf_pos_iff.mp
    cases i with
    | inl j => rw [piece_left_mgf hr hs]; exact div_pos hr (sub_pos.mpr hs)
    | inr j => rw [piece_right_mgf hr]; exact mgf_pos (cost_int hr hs _ _)
  apply (read_preserving (d := d) ν).integrable_comp
    (((continuous_cost z _).measurable.const_mul t).exp.aestronglyMeasurable) |>.mp
  apply hy.mono_nonneg
    (((((continuous_cost z _).measurable.comp read_measurable).const_mul t).exp).aestronglyMeasurable)
    (Eventually.of_forall (fun _ => (exp_pos _).le))
  apply Eventually.of_forall
  intro u
  change exp (t*cost z (n+1) (read u)) ≤ exp (s * Y u)
  have hh := Finset.sum_le_sum (s := (univ : Finset (Fin d)))
    (fun j _ => cost_le_attach z j n (read u))
  have hb : (d:ℝ)*cost z (n+1) (read u) ≤ Y u := by
    simpa [Y,Fintype.sum_sum_type,Finset.sum_add_distrib,Finset.sum_apply,piece,term,sz] using hh
  have hst : s*(d:ℝ) = t := by dsimp [s]; field_simp
  apply exp_monotone
  calc _ = s*((d:ℝ)*cost z (n+1) (read u)) := by rw [← mul_assoc,hst]
       _ ≤ _ := mul_le_mul_of_nonneg_left hb hs0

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
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace Branch225299

/-- The exponentially weighted translation is the original law restricted to its upper tail. -/
theorem exp_shift_restrict {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ENNReal.ofReal (exp (-r*s)) • (expMeasure r).map (fun x ↦ x+s) =
      (expMeasure r).restrict (Ici s) := by
  have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  let f := fun x : ℝ ↦ exponentialPDF r (x-s)
  have hf : Measurable f := hpdf.comp (measurable_id.sub_const s)
  have hg : Measurable (fun x : ℝ ↦ x+s) := measurable_id.add_const s
  have eqvol : volume.map (fun x : ℝ ↦ x+s) = volume := (measurePreserving_add_right volume s).map_eq
  have hdens : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  have hmap : (expMeasure r).map (fun x ↦ x+s) = volume.withDensity f := by
    ext1 t ht
    rw [Measure.map_apply hg ht,hdens,withDensity_apply _ (hg ht),withDensity_apply _ ht]
    symm
    calc (∫⁻ y in t, f y) = ∫⁻ y in t, f y ∂volume.map (fun x : ℝ ↦ x+s) := by rw [eqvol]
         _ = _ := by rw [setLIntegral_map ht hf hg]; simp [f]
  rw [hmap,← withDensity_smul _ hf,hdens,restrict_withDensity measurableSet_Ici,← withDensity_indicator measurableSet_Ici]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  change (ENNReal.ofReal (exp (-r*s))) * exponentialPDF r (x-s) = (Ici s).indicator (exponentialPDF r) x
  by_cases hx : s ≤ x
  · rw [indicator_of_mem (show x ∈ Ici s from hx), exponentialPDF_of_nonneg (sub_nonneg.2 hx),
      exponentialPDF_of_nonneg (hs.trans hx), ← ENNReal.ofReal_mul (exp_pos _).le]
    congr 1
    rw [mul_left_comm,← exp_add]
    congr 2; ring
  · rw [indicator_of_notMem (show x ∉ Ici s from hx), exponentialPDF_of_neg (sub_neg.2 (lt_of_not_ge hx)),mul_zero]

end Branch225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Branch225299

variable {d : ℕ}

abbrev Fields : Side d → Type
  | .inl _ => ℝ
  | .inr _ => Edge d → ℝ

instance (i : Side d) : MeasurableSpace (Fields i) := by
  cases i <;> dsimp [Fields] <;> infer_instance

abbrev Boxes (d : ℕ) := (i : Side d) → Fields i

noncomputable def fieldLaw (ν : Measure ℝ) : (i : Side d) → Measure (Fields i)
  | .inl _ => ν
  | .inr _ => iid d ν

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Side d) :
    IsProbabilityMeasure (fieldLaw ν i) := by
  cases i with
  | inl j => exact ‹IsProbabilityMeasure ν›
  | inr j => exact inferInstanceAs (IsProbabilityMeasure (iid d ν))

def expandAt : (i : Side d) → Fields i → Domain i → ℝ
  | .inl _, x => fun _ => x
  | .inr _, w => w

def expand (w : Boxes d) : Source d := fun i => expandAt i (w i)

theorem expandAt_mp (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : Side d) :
    MeasurePreserving (expandAt i) (fieldLaw ν i) (Measure.infinitePi (fun _ : Domain i => ν)) := by
  cases i with
  | inl j =>
    let μ := Measure.infinitePi (fun _ : Unit => ν)
    have h := measurePreserving_eval_infinitePi (fun _ : Unit => ν) ()
    refine ⟨measurable_pi_iff.mpr (fun _ => measurable_id),?_⟩
    change ν.map (fun x (_ : Unit) => x) = μ
    rw [← h.map_eq]
    have hm : Measurable ((fun x (_ : Unit) => x) : ℝ → Unit → ℝ) :=
      measurable_pi_iff.mpr (fun _ => measurable_id)
    rw [Measure.map_map hm h.measurable]
    have he : (fun x (_ : Unit) => x) ∘ (Function.eval () : (Unit → ℝ) → ℝ) = id := by
      ext w i; cases i; rfl
    rw [he,Measure.map_id]
  | inr j => exact MeasurePreserving.id _

theorem expand_mp (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (@expand d) (Measure.pi (fieldLaw ν)) (sources d ν) := by
  have hm := fun (i : Side d) => (expandAt_mp ν i).measurable
  refine ⟨measurable_pi_iff.mpr (fun i => (hm i).comp (measurable_pi_apply i)),?_⟩
  let _ (i : Side d) : IsProbabilityMeasure ((fieldLaw ν i).map (expandAt i)) :=
    Measure.isProbabilityMeasure_map (hm i).aemeasurable
  change (Measure.pi (fieldLaw ν)).map (fun w i => expandAt i (w i)) = _
  rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  simp_rw [(expandAt_mp ν _).map_eq]
  exact (Measure.infinitePi_eq_pi _).symm

def slide (u : ℝ) : (i : Side d) → Fields i → Fields i
  | .inl _, x => (x : ℝ)+u
  | .inr _, w => w

def frame (u : ℝ) : (i : Side d) → Set (Fields i)
  | .inl _ => (Set.Ici u : Set ℝ)
  | .inr _ => Set.univ

noncomputable def mult (r u : ℝ) : Side d → ℝ≥0∞ :=
  Sum.elim (fun _ => ENNReal.ofReal (exp (-r*u))) (fun _ => 1)

theorem slides_meas (u : ℝ) (i : Side d) : Measurable (slide u i) := by
  cases i with
  | inl j => exact (measurable_id : Measurable (id : ℝ → ℝ)).add_const u
  | inr j => exact measurable_id

theorem slide_single {r u : ℝ} (hr : 0<r) (hu : 0≤u) (i : Side d) :
    mult r u i • (fieldLaw (expMeasure r) i).map (slide u i) =
      (fieldLaw (expMeasure r) i).restrict (frame u i) := by
  cases i with
  | inl j => exact exp_shift_restrict hr hu
  | inr j =>
    change (1:ℝ≥0∞) • (iid d (expMeasure r)).map id = (iid d (expMeasure r)).restrict univ
    simp

theorem slide_box {r u : ℝ} (hr : 0<r) (hu : 0≤u) :
    (∏ i : Side d, mult r u i) •
      (Measure.pi (@fieldLaw d (expMeasure r))).map (fun (w : Boxes d) i => slide u i (w i)) ≤
      Measure.pi (@fieldLaw d (expMeasure r)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  let q := @fieldLaw d (expMeasure r)
  let _ (i : Side d) : IsProbabilityMeasure ((q i).map (slide u i)) :=
    Measure.isProbabilityMeasure_map (slides_meas u i).aemeasurable
  change _ • (Measure.pi q).map _ ≤ Measure.pi q
  rw [Measure.pi_map_pi (fun i => (slides_meas u i).aemeasurable)]
  trans (Measure.pi q).restrict (Set.univ.pi (frame u))
  · apply le_of_eq
    rw [Measure.restrict_pi_pi]
    symm
    apply Measure.pi_eq
    intro A hA
    rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun m : Measure (Fields i) => m (A i)) (slide_single hr hu i)
  · exact Measure.restrict_le_self

theorem read_slide (u : ℝ) (w : Boxes d) (e : Edge d) :
    read (expand (fun i => slide u i (w i))) e =
      read (expand w) e + if e.val.length = 1 then u else 0 := by
  rcases e with ⟨l,h⟩
  cases l with
  | nil => exact (h rfl).elim
  | cons j l => cases l with
    | nil => rfl
    | cons k l => simp [read,expand,expandAt,slide,index]

theorem cost_slide (z : Fin d) (n : ℕ) (hn : 0<n) (u : ℝ) (hu : 0≤u) (w : Boxes d) :
    cost z n (read (expand w)) + u ≤ cost z n (read (expand (fun i => slide u i (w i)))) := by
  classical
  obtain ⟨T,ht,he⟩ := cost_attained z n (read (expand (fun i => slide u i (w i))))
  obtain ⟨hc,hr⟩ := mem_candidates.mp ht
  obtain ⟨e,heT⟩ := Finset.card_pos.mp (hc ▸ hn)
  have hepos := List.length_pos_iff.mpr e.property
  obtain ⟨a,ha,ha1⟩ := mem_depths hr heT (show 1≤e.val.length by omega) (by decide)
  have hu' : u ≤ ∑ e ∈ T, (if e.val.length = 1 then u else 0) := by
    have hh := Finset.single_le_sum (f := fun e : Edge d => if e.val.length=1 then u else 0)
      (fun e _ => by split_ifs <;> positivity) ha
    simpa [ha1] using hh
  rw [← he]
  simp_rw [read_slide,Finset.sum_add_distrib]
  exact add_le_add (cost_le z ht _) hu'

theorem average_shift (z : Fin d) (hd : 0<d) (n : ℕ) (hn : 0<n) (y s : ℝ) (hs : 0 ≤ s) :
    exp (-(n:ℝ)*s) * (iid d (expMeasure (1/(d:ℝ)))).real {w | y ≤ cost z n w / (n:ℝ)} ≤
      (iid d (expMeasure (1/(d:ℝ)))).real {w | y+s ≤ cost z n w / (n:ℝ)} := by
  let r : ℝ := 1/(d:ℝ)
  let u : ℝ := (n:ℝ)*s
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : 0<r := by dsimp [r]; positivity
  have hu : 0 ≤ u := mul_nonneg hn'.le hs
  let ν := expMeasure r
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hr
  let P := Measure.pi (@fieldLaw d ν)
  let X := fun w : Edge d → ℝ => cost z n w / (n:ℝ)
  let g : Boxes d → Edge d → ℝ := read ∘ expand
  let Z : Boxes d → Boxes d := fun w i => slide u i (w i)
  have hg : MeasurePreserving g P (iid d ν) := (read_preserving ν).comp (expand_mp ν)
  have hz : Measurable Z := measurable_pi_iff.mpr (fun i => (slides_meas u i).comp (measurable_pi_apply i))
  have hX : Measurable X := (continuous_cost z n).measurable.div_const _
  let A (a : ℝ) := {w : Edge d → ℝ | a ≤ X w}
  have hA (a : ℝ) : MeasurableSet (A a) := measurableSet_le measurable_const hX
  have hA' (a : ℝ) : P (g ⁻¹' A a) = iid d ν (A a) := hg.measure_preimage (hA a).nullMeasurableSet
  have hprod : (∏ i : Side d, mult r u i) = ENNReal.ofReal (exp (-(n:ℝ)*s)) := by
    simp only [Fintype.prod_sum_type,mult,Sum.elim_inl,Sum.elim_inr,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,one_pow,mul_one]
    rw [← ENNReal.ofReal_pow (exp_pos _).le,← Real.exp_nat_mul]
    congr 2
    dsimp [r,u]; field_simp
  have hsub : g ⁻¹' A y ⊆ Z ⁻¹' (g ⁻¹' A (y+s)) := by
    intro w hw
    change y ≤ cost z n (read (expand w)) / (n:ℝ) at hw
    change y+s ≤ cost z n (read (expand (Z w))) / (n:ℝ)
    apply (le_div_iff₀ hn').mpr
    have hc := cost_slide z n hn u hu w
    change cost z n (read (expand w)) + (n:ℝ)*s ≤ cost z n (read (expand (Z w))) at hc
    nlinarith [(le_div_iff₀ hn').mp hw]
  have hb := slide_box (d := d) hr hu (g ⁻¹' A (y+s))
  rw [hprod,Measure.smul_apply,smul_eq_mul,Measure.map_apply hz (hg.measurable (hA _))] at hb
  have hh : ENNReal.ofReal (exp (-(n:ℝ)*s)) * iid d ν (A y) ≤ iid d ν (A (y+s)) := by
    rw [← hA',← hA']
    apply le_trans _ hb
    gcongr
  have hh' := ENNReal.toReal_mono (measure_ne_top (iid d ν) _) hh
  change exp (-(n:ℝ)*s) * ((iid d ν) (A y)).toReal ≤ ((iid d ν) (A (y+s))).toReal
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] using hh'

end Branch225299
end

section
namespace MGFRate225299

/-- Promote a logarithmic moment estimate near zero through the subtree recurrence. -/
theorem transfer {L : ℕ → ℝ → ℝ} {d c : ℝ} (hd : 1 < d)
    (step : ∀ t : ℝ, 0 < t → t < 1 → ∃ K : ℝ, ∀ n : ℕ,
      L (n+1) t ≤ d * L n (t/d) + K)
    (nearZero : ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
      ∃ N : ℕ, ∀ n ≥ N, L n s ≤ (n:ℝ) * (s * (c+e)))
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, L n t ≤ (n:ℝ) * (t * (c+e)) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨δ,hδ,small⟩ := nearZero (e/2) (by linarith)
  let B (s : ℝ) : Prop := ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, L n s ≤ (n:ℝ) * (s * (c+e/2)) + K
  have up (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (b : B (s/d)) : B s := by
    obtain ⟨A,N,ha⟩ := b
    obtain ⟨K,hK⟩ := step s hs hs1
    refine ⟨d*A+K-s*(c+e/2), N+1, ?_⟩
    intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hb := mul_le_mul_of_nonneg_left (ha m (by omega)) hd0.le
    apply (hK m).trans
    rw [Nat.cast_succ]
    calc _ ≤ d * ((m:ℝ) * (s/d * (c+e/2)) + A) + K := by linarith
         _ = _ := by field_simp; ring
  have grow (k : ℕ) : ∀ s : ℝ, 0 < s → s < 1 → s / d^k < δ → B s := by
    induction k with
    | zero =>
      intro s hs _ h
      obtain ⟨N,hN⟩ := small s hs (by simpa using h)
      exact ⟨0,N,fun n hn ↦ by simpa using hN n hn⟩
    | succ k ih =>
      intro s hs hs1 h
      apply up s hs hs1
      apply ih (s/d) (div_pos hs hd0) (by apply (div_lt_iff₀ hd0).2; linarith)
      simpa only [div_div,pow_succ,mul_comm d] using h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t/δ) hd
  have hsmall : t/d^k < δ := by
    apply (div_lt_iff₀ (pow_pos hd0 _)).2
    have := (div_lt_iff₀ hδ).1 hk
    linarith only [this, mul_comm (d^k) δ]
  obtain ⟨K,N,hK⟩ := grow k t ht ht1 hsmall
  have hgap : 0 < t*(e/2) := by positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (K/(t*(e/2)))
  refine ⟨max N M, ?_⟩
  intro n hn
  have hnm : (M:ℝ) ≤ n := by exact_mod_cast ((le_max_right N M).trans hn)
  have hbound := (div_lt_iff₀ hgap).1 (hM.trans_le hnm)
  have := hK n ((le_max_left N M).trans hn)
  linarith only [this,hbound]

open Filter Set

theorem transfer_eventually {L : ℕ → ℝ → ℝ} {d c : ℝ} (hd : 1 < d)
    (step : ∀ t ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, ∀ n : ℕ, L (n+1) t ≤ d * L n (t/d) + K)
    (localBound : ∀ b > c, ∃ δ > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) δ,
      ∀ᶠ n : ℕ in atTop, L n s ≤ (n:ℝ)*(s*b))
    {b : ℝ} (hb : c < b) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, L n t ≤ (n:ℝ)*(t*b) := by
  have h := @transfer L d c hd (fun t h₁ h₂ ↦ step t ⟨h₁,h₂⟩)
    (by
      intro e he
      obtain ⟨δ,hδ,hh⟩ := localBound (c+e) (by linarith)
      exact ⟨δ,hδ,fun s hs₁ hs₂ ↦ eventually_atTop.1 (hh s ⟨hs₁,hs₂⟩)⟩)
    t ht.1 ht.2 (b-c) (by linarith)
  simpa only [add_sub_cancel] using eventually_atTop.2 h

end MGFRate225299
end

section
open Filter Set Finset
open scoped Topology
namespace MGFRate225299

private theorem stride {F : ℕ → ℝ} {a b : ℝ} {q : ℕ} (hq : 0 < q) (hab : a < b)
    (step : ∀ n : ℕ, 0 < n → F (n+q) ≤ F n + q*a) :
    ∀ᶠ n : ℕ in atTop, F n ≤ (n:ℝ)*b := by
  let C := ∑ i ∈ range (q+1), |F i - (i:ℝ)*a|
  have all (n : ℕ) : F n ≤ (n:ℝ)*a + C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ q
      · have hb := Finset.single_le_sum (s := range (q+1)) (f := fun i : ℕ ↦ |F i - (i:ℝ)*a|)
            (fun i _ ↦ abs_nonneg _) (show n ∈ range (q+1) by simp; omega)
        dsimp only [C]
        linarith only [hb, le_abs_self (F n - (n:ℝ)*a)]
      · have hq' : q ≤ n := by omega
        have hs := step (n-q) (by omega)
        rw [Nat.sub_add_cancel hq'] at hs
        have hp := ih (n-q) (by omega)
        rw [Nat.cast_sub hq'] at hp
        linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (C / (b-a))
  apply eventually_atTop.2
  refine ⟨N,fun n hn ↦ ?_⟩
  have h := (div_lt_iff₀ (sub_pos.2 hab)).1 (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  linarith only [h,all n]

/-- Bounds for equal-length independent blocks, from the first derivatives at zero. -/
theorem near_zero_of_blocks {F : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {m : ℕ → ℝ} {c d t₀ : ℝ} (ht₀ : 0 < t₀)
    (Fz : ∀ k : ℕ, 0 < k → F k 0 = 0) (hz : h 0 = 0)
    (Fd : ∀ k : ℕ, 0 < k → HasDerivAt (F k) ((k:ℝ)*m k) 0) (hd : HasDerivAt h d 0)
    (blocks : ∀ k : ℕ, 0 < k → ∀ t ∈ Ioo (0:ℝ) t₀, ∀ n : ℕ, 0 < n →
      F (n+k+2) t ≤ F n t + F k t + 2*h t)
    (hm : ∀ a > c, ∃ᶠ k : ℕ in atTop, m k < a) :
    ∀ b > c, ∃ δ > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) δ, ∀ᶠ n : ℕ in atTop, F n t ≤ (n:ℝ)*(t*b) := by
  intro b hb
  let u := (2*c+b)/3
  let a := (c+2*b)/3
  have hu : c < u := by dsimp [u]; linarith
  have hua : u < a := by dsimp [u,a]; linarith
  have hab : a < b := by dsimp [a]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(d-a)/(a-u))
  obtain ⟨k,hk,hkn⟩ := ((hm u hu).and_eventually (eventually_ge_atTop (max 1 N))).exists
  have hkpos : 0 < k := by omega
  have hkn' : (N:ℝ) ≤ k := by exact_mod_cast ((le_max_right 1 N).trans hkn)
  have hgap := (div_lt_iff₀ (sub_pos.2 hua)).1 (hN.trans_le hkn')
  have slopeGap : (k:ℝ)*m k + 2*d < (k+2:ℝ)*a := by
    have := mul_lt_mul_of_pos_left hk (show 0 < (k:ℝ) by exact_mod_cast hkpos)
    linarith only [this,hgap]
  have deriv := (Fd k hkpos).add (hd.const_mul 2)
  have lim : Tendsto (fun t : ℝ ↦ (F k t + 2*h t) / t) (𝓝[>] 0) (𝓝 ((k:ℝ)*m k+2*d)) := by
    simpa [Fz k hkpos,hz,div_eq_inv_mul] using deriv.tendsto_slope_zero_right
  have ev := lim.eventually_lt_const slopeGap
  obtain ⟨δ,hδ,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  refine ⟨min δ t₀,lt_min hδ ht₀,?_⟩
  intro t ht
  have ht0 := ht.1
  have htδ : t < δ := ht.2.trans_le (min_le_left _ _)
  have ht1 : t < t₀ := ht.2.trans_le (min_le_right _ _)
  have hblock := (div_lt_iff₀ ht0).1 (sub (show t ∈ Ioo 0 δ from ⟨ht0,htδ⟩))
  apply stride (q := k+2) (a := t*a) (by omega) (mul_lt_mul_of_pos_left hab ht0)
  intro n hn
  have hr := blocks k hkpos t ⟨ht0,ht1⟩ n hn
  rw [← Nat.add_assoc]
  push_cast
  linarith only [hblock,hr]

end MGFRate225299
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace MGFRate225299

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

/-- A fixed positive probability costs arbitrarily little at exponential scale. -/
private theorem absorb {q b s : ℝ} (hq : 0 < q) (hb : s < b) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n:ℝ)*b) ≤ Real.exp (-(n:ℝ)*s) * q := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((-Real.log q)/(b-s))
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  have h := (div_lt_iff₀ (sub_pos.2 hb)).1 (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  conv_rhs => rw [← Real.exp_log hq, ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

theorem lower_of_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {M c : ℝ}
    (meas : ∀ n : ℕ, 0 < n → Measurable (X n)) (pos : ∀ n : ℕ, 0 < n → ∀ᵐ ω ∂μ, 0 ≤ X n ω)
    (integ : ∀ n : ℕ, 0 < n → Integrable (X n) μ)
    (integ2 : ∀ n : ℕ, 0 < n → Integrable (fun ω ↦ X n ω ^ 2) μ)
    (bound : ∀ n : ℕ, 0 < n → (∫ ω, X n ω ^ 2 ∂μ) ≤ M)
    (center : ∀ a < c, ∀ᶠ n : ℕ in atTop, a ≤ ∫ ω, X n ω ∂μ)
    (shift : ∀ n : ℕ, 0 < n → ∀ y s : ℝ, 0 ≤ s →
      Real.exp (-(n:ℝ)*s) * μ.real {ω | y ≤ X n ω} ≤ μ.real {ω | y+s ≤ X n ω})
    {x b : ℝ} (hx : c < x) (hb : x-c < b) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n:ℝ)*b) ≤ μ.real {ω | x ≤ X n ω} := by
  let e := (b-(x-c))/4
  have he : 0 < e := by dsimp [e]; linarith
  let y := c-2*e
  let s := x-y
  have hs : 0 ≤ s := by dsimp [s,y]; linarith
  have hsb : s < b := by dsimp [s,y,e]; linarith
  have hxy : y+s=x := by dsimp [s]; ring
  suffices mass : ∃ q > (0:ℝ), ∀ᶠ n : ℕ in atTop, q ≤ μ.real {ω | y ≤ X n ω} by
    obtain ⟨q,hq,hE⟩ := mass
    filter_upwards [hE,absorb hq hsb,eventually_gt_atTop 0] with n hn hab hn0
    calc _ ≤ _ := hab
         _ ≤ _ := mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
         _ ≤ _ := by simpa only [hxy] using shift n hn0 y s hs
  by_cases hy : y ≤ 0
  · refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hall : {ω | y ≤ X n ω} =ᵐ[μ] (univ : Set Ω) := by
      filter_upwards [pos n hn] with ω hw
      exact propext (iff_of_true (hy.trans hw) (Set.mem_univ ω))
    simp [measureReal_congr hall]
  · let A := (|M|+1)/e
    have ha : 0 < A := by dsimp [A]; positivity
    have hAe : A*e=|M|+1 := by dsimp [A]; field_simp
    have ha2 : 0 < A^2 := sq_pos_of_pos ha
    refine ⟨1/A^2,div_pos zero_lt_one ha2,?_⟩
    filter_upwards [eventually_gt_atTop 0,center (c-e) (by linarith)] with n hn hc
    have hmean : e ≤ (∫ ω, X n ω ∂μ) - y := by dsimp [y]; linarith
    apply (div_le_iff₀ ha2).2
    have hh := truncation (meas n hn) (integ n hn) (integ2 n hn) (le_of_not_ge hy) ha
    linarith only [mul_le_mul_of_nonneg_left hmean ha.le,hAe,hh,bound n hn,le_abs_self M]

end MGFRate225299
end

section
open OMA.S_mo_225299 Finset
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology
namespace Branch225299

private theorem chernoff_parameter {a x c : ℝ} (hx : c < x) (ha : a < x-c) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ b > c, a ≤ t*(x-b) := by
  obtain ⟨t,ht,ht1⟩ := exists_between (max_lt zero_lt_one ((div_lt_one (sub_pos.2 hx)).2 ha))
  have ht0 : 0 < t := (le_max_left _ _).trans_lt ht
  have hta := (div_lt_iff₀ (sub_pos.2 hx)).1 ((le_max_right _ _).trans_lt ht)
  have ht' : c < x-a/t := by have := (div_lt_iff₀ ht0).2 (show a < (x-c)*t by linarith); linarith
  obtain ⟨b,hb,hb'⟩ := exists_between ht'
  exact ⟨t,⟨ht0,ht1⟩,b,hb,by have := (div_lt_iff₀ ht0).1 (show a/t < x-b by linarith);linarith⟩

private theorem canonical {d : ℕ} (hd : 2 ≤ d) (z : Fin d)
    (shift : ∀ (n : ℕ), 0 < n → ∀ y s : ℝ, 0 ≤ s →
      exp (-(n:ℝ)*s) * (iid d (expMeasure (1/(d:ℝ)))).real {w | y ≤ cost z n w/n} ≤
        (iid d (expMeasure (1/(d:ℝ)))).real {w | y+s ≤ cost z n w/n}) :
    let r := 1/(d:ℝ); let P := iid d (expMeasure r)
    let X := fun n (w : Edge d → ℝ) ↦ cost z n w/(n:ℝ)
    let c := liminf (fun n ↦ ∫ w, X n w ∂P) atTop
    ∀ x > c, (∀ a < x-c, ∀ᶠ n : ℕ in atTop, P.real {w | x ≤ X n w} ≤ exp (-(n:ℝ)*a)) ∧
      (∀ b > x-c, ∀ᶠ n : ℕ in atTop, exp (-(n:ℝ)*b) ≤ P.real {w | x ≤ X n w}) := by
  let r := 1/(d:ℝ); let P := iid d (expMeasure r)
  let X := fun n (w : Edge d → ℝ) ↦ cost z n w / (n:ℝ)
  let m := fun n : ℕ ↦ ∫ w, X n w ∂P
  let c := liminf m atTop
  change ∀ x > c, _
  have hD : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hr : 0 < r := by dsimp [r]; positivity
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
  have high : atTop.IsBoundedUnder (· ≤ ·) m := by
    refine ⟨1+M,?_⟩; change ∀ᶠ n in atTop, m n ≤ 1+M; filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_,_,hi,hi2,hb⟩ := hmoment n hn
    have hpt (w) : X n w ≤ 1 + X n w^2 := by nlinarith [sq_nonneg (X n w - 1)]
    have hh := integral_mono hi ((integrable_const 1).add hi2) hpt
    change (∫ w, X n w ∂P) ≤ 1 + M
    change (∫ w, X n w ∂P) ≤ ∫ w, 1 + X n w^2 ∂P at hh
    rw [integral_add (integrable_const (1:ℝ)) hi2] at hh
    simp at hh; linarith
  let h := fun t : ℝ ↦ log (r/(r-t))
  have dh : HasDerivAt h (1/r) 0 := by
    have hh := (((hasDerivAt_const (0:ℝ) r).div ((hasDerivAt_const (0:ℝ) r).sub (hasDerivAt_id 0))
      (show r - 0 ≠ 0 by simpa using hr.ne')).log (show r/(r-0) ≠ 0 by simp [hr.ne']))
    convert hh using 1 <;> simp [h,hr.ne'] <;> field_simp <;> ring
  have hdF (n : ℕ) (hn : 0<n) : HasDerivAt (F z (expMeasure r) n) ((n:ℝ)*m n) 0 := by
    have hh := deriv_F_zero hr z n
    have he : (n:ℝ)*m n = ∫ w, cost z n w ∂P := by
      dsimp [m,X];rw [integral_div]; field_simp
    rw [he]; exact hh
  let j : Fin d := ⟨0,by omega⟩; let k : Fin d := ⟨1,by omega⟩
  have hjk : j ≠ k := by intro hh; have := congrArg Fin.val hh; contradiction
  have small := MGFRate225299.near_zero_of_blocks (F := F z (expMeasure r)) (h := h) (m:=m) (c:=c)
      hr (fun n _ ↦ by simp [F,cgf]) (by simp [h,hr.ne']) hdF dh
      (fun k' _ t ht n _ ↦ comb_rec z j k hjk r hr n k' ht.1 ht.2)
      (fun a ha ↦ frequently_lt_of_liminf_lt high.isCoboundedUnder_ge ha)
  have big (b : ℝ) (hb : c < b) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :=
    MGFRate225299.transfer_eventually hD (fun t ht ↦ ⟨_,fun n ↦ upper_rec (by omega) z n ht.1 ht.2⟩) small hb ht
  intro x hx
  constructor
  · intro a ha
    obtain ⟨t,ht,b,hb,hpar⟩ := chernoff_parameter hx ha
    filter_upwards [big b hb t ht,eventually_gt_atTop 0] with n hcg hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have htail : {w | x ≤ X n w} = {w | (n:ℝ)*x ≤ cost z n w} := by
      ext w; change x ≤ cost z n w/(n:ℝ) ↔ _; rw [le_div_iff₀ hn']; simp [mul_comm]
    change P.real {w | x ≤ X n w} ≤ _
    rw [htail]
    obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    apply (measure_ge_le_exp_cgf _ ht.1.le (upper_int (by omega) z k' ht.1 ht.2)).trans
    apply exp_le_exp.2
    change -t*((k'.succ:ℝ)*x) + F z (expMeasure r) k'.succ t ≤ -(k'.succ:ℝ)*a
    linarith only [hcg,mul_le_mul_of_nonneg_left hpar hn'.le]
  · intro b hb
    apply MGFRate225299.lower_of_shift (X:=X) (M:=M) (c:=c)
      (fun n hn ↦ (hmoment n hn).1) (fun n hn ↦ (hmoment n hn).2.1) (fun n hn ↦ (hmoment n hn).2.2.1)
      (fun n hn ↦ (hmoment n hn).2.2.2.1) (fun n hn ↦ (hmoment n hn).2.2.2.2)
      (fun a ha ↦ (eventually_lt_of_lt_liminf ha low).mono (fun _ hh ↦ hh.le)) shift hx hb

end Branch225299

open Branch225299

theorem OMA.solution : OMA.R_mo_225299_R1.H2 := by
  intro d hd Ω inst μ prob weight hi hw
  let z : Fin d := ⟨0,by omega⟩
  let r := 1/(d:ℝ)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hr : 0 < r := by dsimp [r]; positivity
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let P := iid d (expMeasure r)
  let sample := fun ω e ↦ weight e ω
  have hp : MeasurePreserving sample μ P := weights_preserving hi hw
  let X := fun n (w : Edge d → ℝ) ↦ cost z n w/(n:ℝ)
  have hm (n : ℕ) : Measurable (X n) := (continuous_cost z n).measurable.div_const _
  have he (n : ℕ) (ω : Ω) : minAverage weight n ω = X n (sample ω) := minAverage_eq z n weight ω
  have mean (n : ℕ) : (∫ ω, minAverage weight n ω ∂μ) = ∫ w, X n w ∂P := by
    simp_rw [he]
    rw [← hp.map_eq]; exact (integral_map hp.measurable.aemeasurable (hm n).aestronglyMeasurable).symm
  have tail (n : ℕ) (x : ℝ) : μ.real (minAverage weight n ⁻¹' Ici x) = P.real {w | x ≤ X n w} := by
    have hs : minAverage weight n ⁻¹' Ici x = sample ⁻¹' {w | x ≤ X n w} := by ext ω; exact iff_of_eq (congrArg (fun y ↦ x ≤ y) (he n ω))
    rw [hs,Measure.real,Measure.real,← hp.map_eq,Measure.map_apply hp.measurable (measurableSet_le measurable_const (hm n))]
  change ∀ x > liminf (fun n ↦ ∫ ω, minAverage weight n ω ∂μ) atTop, _
  simp_rw [mean,tail]
  exact Branch225299.canonical hd z (average_shift z (by omega))
end
