import OMAStatements.S_mo_148627

/-!
# Wasserstein transport to finitely many vertices

Split a coupling into its restrictions above each target atom. Mapping
them to the first coordinate recovers a decomposition of the source into
submeasures of the prescribed masses, and mapping these pieces to the
corresponding vertex graphs recovers the original coupling. Quantizing
the source now sends each plan to a feasible transportation matrix.
Splitting each cell measure in the proportions given by a matrix gives
the converse construction, including rows of zero mass.

The triangle inequality bounds the error in each distance by the mesh
radius. For squared distance the other factor in the difference of
squares is at most twice the diameter. Compactness gives a finite
measurable quantization for every positive mesh radius. The nearest
vertex cost is positive outside the finite vertex set, which has zero
volume in positive dimension. The independent plan gives finiteness.
Dilation pushes normalized volume forward and multiplies the distance
by its scale factor.
-/

noncomputable section
namespace OMA.S_mo_148627

section
open MeasureTheory Set
open scoped ENNReal BigOperators

def marginals {X I : Type*} [MeasurableSpace X] [Fintype I] (μ : Measure X)
    (b : I → ℝ≥0∞) (ν : I → Measure X) : Prop :=
  (∑ i, ν i) = μ ∧ ∀ i, ν i univ = b i

theorem cell_meas {X J : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSingletonClass J]
    {q : X → J} (hq : Measurable q) (j : J) : MeasurableSet (cell q j) := hq (measurableSet_singleton j)

theorem sum_cells {X J : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype J] {q : X → J} (hq : Measurable q) (μ : Measure X) :
    (∑ j, μ.restrict (cell q j)) = μ := by
  classical
  have hdis : Pairwise (fun i j => Disjoint (cell q i) (cell q j)) := by
    intro i j hij
    exact disjoint_left.mpr (fun x hi hj => hij ((show q x=i from hi).symm.trans hj))
  have hcover : (⋃ j, cell q j) = univ := by ext x; simp [cell]
  rw [← Measure.sum_fintype,← Measure.restrict_iUnion hdis (cell_meas hq),hcover,Measure.restrict_univ]

theorem sum_cell_masses {X J : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype J] {q : X → J} (hq : Measurable q) (μ : Measure X) :
    (∑ j, μ (cell q j)) = μ univ := by
  have h := congrArg (fun ν : Measure X => ν univ) (sum_cells hq μ)
  simpa only [Measure.finsetSum_apply,MeasurableSet.univ,Measure.restrict_apply_univ] using h

theorem descend {X J I : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype I] [Fintype J] {q : X → J} (hq : Measurable q) {μ : Measure X}
    {b : I → ℝ≥0∞} {ν : I → Measure X} (hν : marginals μ b ν) :
    matrixFeasible (fun j => μ (cell q j)) b (fun j i => ν i (cell q j)) := by
  constructor
  · intro j
    have h := congrArg (fun η : Measure X => η (cell q j)) hν.1
    simpa only [Measure.finsetSum_apply,cell_meas hq] using h
  · intro i
    exact (sum_cell_masses hq (ν i)).trans (hν.2 i)
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

def liftPlan {X J I : Type*} [MeasurableSpace X] [Fintype J] (q : X → J)
    (μ : Measure X) (M : J → I → ℝ≥0∞) (i : I) : Measure X :=
  ∑ j, (M j i / μ (cell q j)) • μ.restrict (cell q j)

theorem row_entry_le {I J : Type*} [Fintype I] [Fintype J] {a : J → ℝ≥0∞}
    {b : I → ℝ≥0∞} {M : J → I → ℝ≥0∞} (hM : matrixFeasible a b M) (j : J) (i : I) :
    M j i ≤ a j := by
  rw [← hM.1 j]
  exact Finset.single_le_sum (fun k _ => bot_le) (Finset.mem_univ i)

theorem lift_feasible {X J I : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype I] [Fintype J] {q : X → J} (hq : Measurable q) {μ : Measure X} [IsFiniteMeasure μ]
    {b : I → ℝ≥0∞} {M : J → I → ℝ≥0∞} (hM : matrixFeasible (fun j => μ (cell q j)) b M) :
    marginals μ b (liftPlan q μ M) := by
  classical
  constructor
  · unfold liftPlan
    rw [Finset.sum_comm]
    conv_rhs => rw [← sum_cells hq μ]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_smul]
    by_cases hz : μ (cell q j)=0
    · rw [Measure.restrict_eq_zero.mpr hz,smul_zero]
    · simp_rw [div_eq_mul_inv,← Finset.sum_mul,hM.1 j,ENNReal.mul_inv_cancel hz (measure_ne_top _ _),one_smul]
  · intro i
    unfold liftPlan
    rw [Measure.finsetSum_apply,← hM.2 i]
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    apply ENNReal.div_mul_cancel'
    · intro hz
      exact le_zero_iff.mp ((row_entry_le hM j i).trans hz.le)
    · exact fun ht => (measure_ne_top μ _ ht).elim

theorem lift_cell {X J I : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype I] [Fintype J] {q : X → J} (hq : Measurable q) {μ : Measure X} [IsFiniteMeasure μ]
    {b : I → ℝ≥0∞} {M : J → I → ℝ≥0∞} (hM : matrixFeasible (fun j => μ (cell q j)) b M)
    (i : I) (j : J) : liftPlan q μ M i (cell q j) = M j i := by
  classical
  unfold liftPlan
  rw [Measure.finsetSum_apply,Finset.sum_eq_single j]
  · rw [Measure.smul_apply,Measure.restrict_apply (cell_meas hq j),inter_self,smul_eq_mul]
    exact ENNReal.div_mul_cancel' (fun hz => le_zero_iff.mp ((row_entry_le hM j i).trans hz.le))
      (fun ht => (measure_ne_top μ _ ht).elim)
  · intro k _ hn
    have hem : cell q j ∩ cell q k = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hn ((show q x = k from hx.2).symm.trans hx.1)
    simp [Measure.smul_apply,Measure.restrict_apply (cell_meas hq j),hem]
  · simp
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

def planCost {X I : Type*} [MeasurableSpace X] [Fintype I] (c : X → I → ℝ≥0∞)
    (ν : I → Measure X) : ℝ≥0∞ := ∑ i, ∫⁻ x, c x i ∂(ν i)

def transportCost {X I : Type*} [MeasurableSpace X] [Fintype I] (μ : Measure X)
    (b : I → ℝ≥0∞) (c : X → I → ℝ≥0∞) := ⨅ ν : {ν // marginals μ b ν}, planCost c ν.val

theorem cost_grid {X J I : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype I] [Fintype J] {q : X → J} (hq : Measurable q) (ν : I → Measure X) (d : J → I → ℝ≥0∞) :
    planCost (fun x => d (q x)) ν = ∑ i, ∑ j, d j i * ν i (cell q j) := by
  unfold planCost
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∫⁻ x, d (q x) i ∂(∑ j, (ν i).restrict (cell q j)) := by rw [sum_cells hq]
    _ = _ := by
      rw [lintegral_finsetSum_measure]
      apply Finset.sum_congr rfl
      intro j _
      rw [← setLIntegral_const (μ:=ν i) (cell q j) (d j i)]
      exact setLIntegral_congr_fun (cell_meas hq _) (fun x hx => congrArg (fun k => d k i) hx)

theorem grid_exact {X J I : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype I] [Fintype J] {q : X → J} (hq : Measurable q) (μ : Measure X) [IsFiniteMeasure μ]
    (b : I → ℝ≥0∞) (d : J → I → ℝ≥0∞) :
    transportCost μ b (fun x => d (q x)) = finiteCost (fun j => μ (cell q j)) b d := by
  apply le_antisymm
  · apply le_iInf
    intro M
    let ν := liftPlan q μ M.val
    apply le_trans (iInf_le _ (⟨ν,lift_feasible hq M.property⟩ : {ν // marginals μ b ν}))
    change planCost (fun x => d (q x)) ν ≤ _
    rw [cost_grid hq]
    simp only [ν,lift_cell hq M.property,le_refl]
  · apply le_iInf
    intro ν
    rw [cost_grid hq]
    exact iInf_le _ (⟨fun j i => ν.val i (cell q j),descend hq ν.property⟩ :
      {M // matrixFeasible (fun j => μ (cell q j)) b M})

theorem perturb_upper {X I : Type*} [MeasurableSpace X] [Fintype I] (μ : Measure X)
    (b : I → ℝ≥0∞) (c d : X → I → ℝ≥0∞) (δ : ℝ≥0∞)
    (hc : ∀ᵐ x ∂μ, ∀ i, c x i ≤ d x i + δ) :
    transportCost μ b c ≤ transportCost μ b d + δ*μ univ := by
  classical
  unfold transportCost
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro ν
  apply le_trans (iInf_le _ ν)
  let η := ν.val
  have hη := ν.property
  change planCost c η ≤ planCost d η+δ*μ univ
  have hsum : (∑ i, η i univ)= μ univ := by simpa [Measure.finsetSum_apply] using congrArg (fun ρ : Measure X => ρ univ) hη.1
  rw [← hsum,Finset.mul_sum]
  unfold planCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hac : η i ≪ μ := by
    rw [← hη.1]
    apply Measure.absolutelyContinuous_of_le
    exact Finset.single_le_sum (fun k _ => bot_le) (Finset.mem_univ i)
  calc
    _ ≤ ∫⁻ x, d x i+δ ∂(η i) := lintegral_mono_ae (hac.ae_le (hc.mono fun x h => h i))
    _ = _ := by rw [lintegral_add_right _ measurable_const,lintegral_const]
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

theorem cost_modulus {X : Type*} [PseudoMetricSpace X] (x y z : X) {h D : ℝ}
    (hxy : dist x y ≤ h) (hx : dist x z ≤ D) (hy : dist y z ≤ D) {p : ℕ} (hp : p=1 ∨ p=2) :
    |(dist x z)^p - (dist y z)^p| ≤ (if p=1 then h else 2*D*h) := by
  have hd := (abs_dist_sub_le x y z).trans hxy
  rcases hp with rfl|rfl
  · simpa using hd
  · simp only [OfNat.ofNat_ne_one,if_false]
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    rw [mul_comm (dist x z + dist y z)]
    calc
      _ ≤ h*(D+D) := mul_le_mul hd (add_le_add hx hy) (add_nonneg dist_nonneg dist_nonneg) (dist_nonneg.trans hxy)
      _ = _ := by ring

theorem grid_bounds {X I J : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [Fintype I] [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] {q : X → J} (hq : Measurable q)
    (μ : Measure X) [IsProbabilityMeasure μ] (b : I → ℝ≥0∞) (v : I → X) (center : J → X)
    {p : ℕ} (hp : p=1 ∨ p=2) {h D : ℝ} (hh : 0 ≤ h) (hD : 0 ≤ D)
    (near : ∀ᵐ x ∂μ, dist x (center (q x)) ≤ h)
    (bounds : ∀ᵐ x ∂μ, ∀ i, dist x (v i) ≤ D ∧ dist (center (q x)) (v i) ≤ D) :
    let T := transportCost μ b (metricCost v p)
    let G := finiteCost (fun j => μ (cell q j)) b (fun j => metricCost v p (center j))
    let ε := ENNReal.ofReal (if p=1 then h else 2*D*h)
    T ≤ G+ε ∧ G ≤ T+ε := by
  dsimp only
  let d (x : X) := metricCost v p (center (q x))
  let e := if p=1 then h else 2*D*h
  have he : 0 ≤ e := by unfold e; split_ifs <;> positivity
  have H : ∀ᵐ x ∂μ, ∀ i, metricCost v p x i ≤ d x i + ENNReal.ofReal e ∧
      d x i ≤ metricCost v p x i + ENNReal.ofReal e := by
    filter_upwards [near,bounds] with x hxy hb
    intro i
    have hs := abs_le.mp (cost_modulus x (center (q x)) (v i) hxy (hb i).1 (hb i).2 hp)
    unfold d metricCost
    rw [← ENNReal.ofReal_add (pow_nonneg dist_nonneg _) he,← ENNReal.ofReal_add (pow_nonneg dist_nonneg _) he]
    exact ⟨ENNReal.ofReal_le_ofReal (by dsimp [e]; linarith [hs.2]),ENNReal.ofReal_le_ofReal (by dsimp [e]; linarith [hs.1])⟩
  rw [← grid_exact hq]
  constructor
  · simpa only [measure_univ,mul_one] using perturb_upper μ b (metricCost v p) d (ENNReal.ofReal e) (H.mono fun x hx i => (hx i).1)
  · simpa only [measure_univ,mul_one] using perturb_upper μ b d (metricCost v p) (ENNReal.ofReal e) (H.mono fun x hx i => (hx i).2)
end

section
open MeasureTheory Set Metric

theorem finite_mesh {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {h : ℝ} (hh : 0<h) :
    ∃ (n : ℕ) (c : Fin n → X) (q : X → Fin n), Measurable q ∧ ∀ x, dist x (c (q x)) < h := by
  classical
  obtain ⟨t,ht,hcover⟩ := (Metric.totallyBounded_iff.mp (isCompact_univ (X:=X)).totallyBounded) h hh
  letI := ht.fintype
  let n := Fintype.card t
  let c : Fin n → X := fun k => ((Fintype.equivFin t).symm k).val
  let test (x : X) (k : ℕ) : Prop := ∃ hk : k<n, dist x (c ⟨k,hk⟩) < h
  have exists_test (x : X) : ∃ k, test x k := by
    obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    let k := Fintype.equivFin t ⟨y,hy⟩
    exact ⟨k.val,k.isLt,by simpa [c,k] using hm⟩
  have found (x : X) := Nat.find_spec (exists_test x)
  let q (x : X) : Fin n := ⟨Nat.find (exists_test x),(found x).choose⟩
  refine ⟨n,c,q,?_,fun x => (found x).choose_spec⟩
  have hm (k : ℕ) : MeasurableSet {x | test x k} := by
    by_cases hk : k<n
    · change MeasurableSet {x | ∃ hk : k<n, dist x (c ⟨k,hk⟩) < h}
      simpa [hk] using (measurableSet_lt (measurable_id.dist measurable_const) (measurable_const (a:=h)) :
        MeasurableSet {x : X | dist x (c ⟨k,hk⟩) < h})
    · simp [test,hk]
  have hfind := measurable_find exists_test hm
  apply measurable_to_countable'
  intro k
  have heq : q ⁻¹' {k} = (fun x => Nat.find (exists_test x)) ⁻¹' {k.val} := by
    ext x; exact Fin.ext_iff
  rw [heq]
  exact hfind (measurableSet_singleton _)
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

def assemble (v : I → Y) (ν : I → Measure X) : Measure (X × Y) :=
  ∑ i, (ν i).map (fun x => (x,v i))

theorem assemble_marginals {μ : Measure X} {b : I → ℝ≥0∞} (v : I → Y)
    {ν : I → Measure X} (h : marginals μ b ν) :
    (assemble v ν).map Prod.fst = μ ∧ (assemble v ν).map Prod.snd = atomicLaw b v := by
  unfold assemble atomicLaw
  rw [Measure.map_finset_sum' measurable_fst.aemeasurable,Measure.map_finset_sum' measurable_snd.aemeasurable]
  constructor
  · convert h.1 using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_map measurable_fst ((show Measurable (fun x : X => (x,v i)) by fun_prop))]
    exact Measure.map_id
  · apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_map measurable_snd ((show Measurable (fun x : X => (x,v i)) by fun_prop))]
    change (ν i).map (fun _ => v i) = _
    rw [Measure.map_const,h.2]

theorem assemble_cost (v : I → Y) (ν : I → Measure X) {c : X × Y → ℝ≥0∞} (hc : Measurable c) :
    (∫⁻ z, c z ∂(assemble v ν)) = planCost (fun x i => c (x,v i)) ν := by
  unfold assemble planCost
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i _
  exact lintegral_map hc ((show Measurable (fun x : X => (x,v i)) by fun_prop))

variable [MeasurableSingletonClass Y]

def slice (v : I → Y) (i : I) : Set (X × Y) := Prod.snd ⁻¹' {v i}

omit [Fintype I] in
theorem slice_meas (v : I → Y) (i : I) : MeasurableSet (slice (X:=X) v i) :=
  measurable_snd (measurableSet_singleton _)

theorem atomic_singleton (b : I → ℝ≥0∞) {v : I → Y} (hv : Function.Injective v) (i : I) :
    atomicLaw b v {v i} = b i := by
  classical
  unfold atomicLaw
  rw [Measure.finsetSum_apply,Finset.sum_eq_single i]
  · simp [Measure.smul_apply]
  · intro j _ hji
    have hn : v j ≠ v i := fun h => hji (hv h)
    simp [Measure.smul_apply,Set.indicator,hn]
  · simp

theorem split_slices {π : Measure (X × Y)} {b : I → ℝ≥0∞} {v : I → Y} (hv : Function.Injective v)
    (hs : π.map Prod.snd = atomicLaw b v) :
    (∑ i, π.restrict (slice v i)) = π := by
  classical
  have hd : Pairwise (fun i j => Disjoint (slice (X:=X) v i) (slice v j)) := by
    intro i j hij
    exact disjoint_left.mpr (fun z hi hj => hij (hv ((show z.2=v i from hi).symm.trans hj)))
  rw [← Measure.sum_fintype,← Measure.restrict_iUnion hd (slice_meas v)]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have hr : MeasurableSet (range v) := (Set.finite_range v).measurableSet
  have hpre : {x : X × Y | ¬ x ∈ ⋃ i, slice v i} = Prod.snd ⁻¹' (range v)ᶜ := by
    ext x
    simp [slice,Set.mem_range,eq_comm]
  rw [hpre,← Measure.map_apply measurable_snd hr.compl,hs]
  simp [atomicLaw,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply,Set.indicator]

def disassemble (v : I → Y) (π : Measure (X × Y)) (i : I) : Measure X :=
  (π.restrict (slice v i)).map Prod.fst

theorem reassemble {π : Measure (X × Y)} {b : I → ℝ≥0∞} {v : I → Y} (hv : Function.Injective v)
    (hs : π.map Prod.snd = atomicLaw b v) : assemble v (disassemble v π) = π := by
  unfold assemble disassemble
  rw [← split_slices hv hs] at ⊢
  conv_lhs => simp only [split_slices hv hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_map ((show Measurable (fun x : X => (x,v i)) by fun_prop)) measurable_fst]
  refine Eq.trans ?_ (Measure.map_id (μ:=π.restrict (slice v i)))
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (μ:=π) (slice_meas v i)] with z hz
  exact Prod.ext rfl (show z.2=v i from hz).symm

theorem disassemble_marginals {μ : Measure X} {b : I → ℝ≥0∞} {v : I → Y} (hv : Function.Injective v)
    {π : Measure (X × Y)} (hf : π.map Prod.fst = μ) (hs : π.map Prod.snd = atomicLaw b v) :
    marginals μ b (disassemble v π) := by
  constructor
  · unfold disassemble
    rw [← Measure.map_finset_sum' measurable_fst.aemeasurable,split_slices hv hs,hf]
  · intro i
    rw [disassemble,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,slice,← Measure.map_apply measurable_snd (measurableSet_singleton _),
      hs,atomic_singleton b hv]

theorem coupling_eq {μ : Measure X} {b : I → ℝ≥0∞} {v : I → Y} (hv : Function.Injective v)
    {c : X × Y → ℝ≥0∞} (hc : Measurable c) :
    couplingCost μ (atomicLaw b v) c = transportCost μ b (fun x i => c (x,v i)) := by
  unfold couplingCost transportCost
  apply le_antisymm
  · apply le_iInf
    intro ν
    rw [← assemble_cost v ν.val hc]
    exact iInf_le _ (⟨_,assemble_marginals v ν.property⟩ : {π : Measure (X × Y) // π.map Prod.fst = μ ∧ π.map Prod.snd = atomicLaw b v})
  · apply le_iInf
    intro π
    have he := assemble_cost v (disassemble v π.val) hc
    rw [reassemble hv π.property.2] at he
    rw [he]
    exact iInf_le _ (⟨_,disassemble_marginals hv π.property.1 π.property.2⟩ : {ν // marginals μ b ν})
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

theorem sum_equalMass [Nonempty I] : ∑ i : I, equalMass I i = 1 := by
  classical
  simp [equalMass,Finset.sum_const,nsmul_eq_mul,ENNReal.mul_inv_cancel, Fintype.card_ne_zero]

theorem independent_plan (μ : Measure X) [IsProbabilityMeasure μ] (b : I → ℝ≥0∞)
    (hb : ∑ i, b i = 1) : marginals μ b (fun i => b i • μ) := by
  constructor
  · rw [← Finset.sum_smul,hb,one_smul]
  · intro i
    simp [Measure.smul_apply]

theorem bounded_cost (μ : Measure X) [IsProbabilityMeasure μ] {b : I → ℝ≥0∞}
    (hb : ∑ i, b i = 1) (c : X → I → ℝ≥0∞) (D : ℝ≥0∞)
    (hD : ∀ᵐ x ∂μ, ∀ i, c x i ≤ D) : transportCost μ b c ≤ D := by
  let ν (i : I) := b i • μ
  have hm := independent_plan μ b hb
  apply le_trans (iInf_le _ (⟨ν,hm⟩ : {ν // marginals μ b ν}))
  change ∑ i, ∫⁻ x, c x i ∂(ν i) ≤ D
  calc
    _ ≤ ∑ i, ∫⁻ _, D ∂(ν i) := by
      apply Finset.sum_le_sum
      intro i _
      have ha : ν i ≪ μ := Measure.absolutelyContinuous_of_le (le_refl μ) |>.smul_left _
      exact lintegral_mono_ae (ha.ae_le (hD.mono fun x hx => hx i))
    _ = D := by
      have hmass (i : I) : ν i univ = b i := hm.2 i
      simp only [lintegral_const,hmass,← Finset.mul_sum,hb,mul_one]

theorem nearest_lower (μ : Measure X) (b : I → ℝ≥0∞) (c : X → I → ℝ≥0∞) :
    (∫⁻ x, ⨅ i, c x i ∂μ) ≤ transportCost μ b c := by
  apply le_iInf
  intro ν
  conv_lhs => rw [← ν.property.1,lintegral_finsetSum_measure]
  apply Finset.sum_le_sum
  intro i _
  exact lintegral_mono (fun x => iInf_le _ i)

theorem positive_cost [MetricSpace X] [BorelSpace X] [Nonempty I] (μ : Measure X)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (b : I → ℝ≥0∞) (v : I → X) (p : ℕ) :
    0 < transportCost μ b (metricCost v p) := by
  apply lt_of_lt_of_le _ (nearest_lower μ b (metricCost v p))
  let f (x : X) := ⨅ i, metricCost v p x i
  change 0 < ∫⁻ x, f x ∂μ
  have hf : Measurable f := by
    apply Measurable.iInf
    intro i
    dsimp [metricCost]
    fun_prop
  apply (pos_iff_ne_zero).mpr
  intro hz
  have hzero := (lintegral_eq_zero_iff hf).mp hz
  have hout : ∀ᵐ x ∂μ, x ∉ range v := by
    simpa [ae_iff,Set.range] using ((Set.finite_range v).countable.measure_zero μ)
  obtain ⟨x,hx,h0⟩ := (hout.and hzero).exists
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f:=fun i => metricCost v p x i)
  have hne : x ≠ v i := fun h => hx ⟨i,h.symm⟩
  have hpos : 0 < metricCost v p x i := ENNReal.ofReal_pos.mpr (pow_pos (dist_pos.mpr hne) _)
  exact (ne_of_gt hpos) (hi.trans h0)
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Pointwise

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

theorem transport_map_le (μ : Measure X) (b : I → ℝ≥0∞) {e : X → Y} (he : Measurable e)
    (c : Y → I → ℝ≥0∞) (hc : ∀ i, Measurable (fun y => c y i)) :
    transportCost (μ.map e) b c ≤ transportCost μ b (fun x i => c (e x) i) := by
  apply le_iInf
  intro ν
  let η (i : I) := (ν.val i).map e
  have hη : marginals (μ.map e) b η := by
    constructor
    · dsimp [η]
      rw [← Measure.map_finset_sum' he.aemeasurable,ν.property.1]
    · intro i
      simpa [η,Measure.map_apply he] using ν.property.2 i
  apply le_trans (iInf_le _ (⟨η,hη⟩ : {η // marginals (μ.map e) b η}))
  apply le_of_eq
  unfold planCost
  apply Finset.sum_congr rfl
  intro i _
  exact lintegral_map (hc i) he

theorem transport_map_equiv (μ : Measure X) (b : I → ℝ≥0∞) (e : X ≃ᵐ Y)
    (c : Y → I → ℝ≥0∞) (hc : ∀ i, Measurable (fun y => c y i)) :
    transportCost (μ.map e) b c = transportCost μ b (fun x i => c (e x) i) := by
  apply le_antisymm (transport_map_le μ b e.measurable c hc)
  have h := transport_map_le (μ.map e) b e.symm.measurable (fun x i => c (e x) i)
    (fun i => (hc i).comp e.measurable)
  simpa using h

theorem cost_mul (μ : Measure X) (b : I → ℝ≥0∞) (c : X → I → ℝ≥0∞) {k : ℝ≥0∞}
    (hk : k ≠ 0) (ht : k ≠ ∞) :
    transportCost μ b (fun x i => k*c x i) = k*transportCost μ b c := by
  unfold transportCost planCost
  rw [ENNReal.mul_iInf_of_ne hk ht]
  congr 1
  funext ν
  simp only [lintegral_const_mul' k _ ht,Finset.mul_sum]

theorem normalized_prob {m : Measure X} {s : Set X} (h₀ : m s ≠ 0) (ht : m s ≠ ∞) :
    IsProbabilityMeasure (normalizedOn m s) :=
  ⟨by simp [normalizedOn, Measure.smul_apply, ENNReal.inv_mul_cancel h₀ ht]⟩

theorem normalized_image {m : Measure X} {n : Measure Y} (e : X ≃ᵐ Y) {k : ℝ≥0∞}
    (hk : k ≠ 0) (ht : k ≠ ∞) (scale : ∀ s : Set X, n (e '' s) = k * m s) (s : Set X) :
    (normalizedOn m s).map e = normalizedOn n (e '' s) := by
  ext t hmeas
  have him : t ∩ e '' s = e '' ((e ⁻¹' t) ∩ s) := by
    ext y
    constructor
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
    · rintro ⟨x,⟨h₁,h₂⟩,rfl⟩
      exact ⟨h₁,x,h₂,rfl⟩
  rw [Measure.map_apply e.measurable hmeas,normalizedOn,normalizedOn,Measure.smul_apply,
    Measure.smul_apply,Measure.restrict_apply hmeas,Measure.restrict_apply (e.measurable hmeas),him,
    scale,scale]
  simp only [smul_eq_mul]
  simpa only [← ENNReal.div_eq_inv_mul] using (ENNReal.mul_div_mul_left (m (e ⁻¹' t ∩ s)) (m s) hk ht).symm
end

section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Pointwise

variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype I]

theorem wp_atomic (μ : Measure X) (b : I → ℝ≥0∞) {v : I → X} (hv : Function.Injective v) (p : ℕ) :
    wpCost μ (atomicLaw b v) p = transportCost μ b (metricCost v p) := by
  apply coupling_eq hv
  fun_prop

theorem compact_grid {P : Set X} (hP : IsCompact P) (hne : P.Nonempty) (μ : Measure X)
    [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ P) (b : I → ℝ≥0∞) {v : I → X}
    (hv : Function.Injective v) (hin : ∀ i, v i ∈ P) {p : ℕ} (hp : p=1 ∨ p=2) {h : ℝ} (hh : 0<h) :
    ∃ (n : ℕ) (c : Fin n → X) (q : X → Fin n), Measurable q ∧ (∀ j, c j ∈ P) ∧
      (∀ x ∈ P, dist x (c (q x)) < h) ∧
      let T := wpCost μ (atomicLaw b v) p
      let G := finiteCost (fun j => μ (cell q j)) b (fun j => metricCost v p (c j))
      let ε := ENNReal.ofReal (if p=1 then h else 2*diam P*h)
      T ≤ G+ε ∧ G ≤ T+ε := by
  classical
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  obtain ⟨n,c,q,hq,hc⟩ := finite_mesh (X:=P) hh
  obtain ⟨x₀,h₀⟩ := hne
  obtain ⟨q',hq',he⟩ := (MeasurableEmbedding.subtype_coe hP.isClosed.measurableSet).exists_measurable_extend hq
    (fun _ => ⟨q ⟨x₀,h₀⟩⟩)
  have hnear (x : X) (hx : x ∈ P) : dist x (c (q' x)).val < h := by
    have he' : q' x = q ⟨x,hx⟩ := congrFun he ⟨x,hx⟩
    rw [he']
    exact hc ⟨x,hx⟩
  refine ⟨n,fun j => (c j).val,q',hq',fun j => (c j).property,hnear,?_⟩
  dsimp only
  rw [wp_atomic μ b hv p]
  apply grid_bounds hq' μ b v _ hp hh.le diam_nonneg
  · exact hs.mono fun x hx => (hnear x hx).le
  · exact hs.mono fun x hx i => ⟨dist_le_diam_of_mem hP.isBounded hx (hin i),
      dist_le_diam_of_mem hP.isBounded (c (q' x)).property (hin i)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def dilation (t : ℝ) (ht : 0<t) : E ≃ᵐ E :=
  (Homeomorph.smul (Units.mk0 t ht.ne')).toMeasurableEquiv

theorem dilation_apply (t : ℝ) (ht : 0<t) (x : E) : dilation t ht x = t • x := rfl

theorem cost_dilate (μ : Measure E) (b : I → ℝ≥0∞) (v : I → E) (p : ℕ) {t : ℝ} (ht : 0<t) :
    transportCost (μ.map (dilation t ht)) b (metricCost (fun i => t • v i) p) =
      ENNReal.ofReal (t^p) * transportCost μ b (metricCost v p) := by
  rw [transport_map_equiv]
  · have hc (x : E) (i : I) :
        metricCost (fun i => t • v i) p (dilation t ht x) i = ENNReal.ofReal (t^p) * metricCost v p x i := by
      simp [metricCost,dilation_apply,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht,mul_pow,
        ENNReal.ofReal_mul (pow_nonneg ht.le _)]
    simp_rw [hc]
    exact cost_mul μ b _ (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ht _))) ENNReal.ofReal_ne_top
  · intro i
    unfold metricCost
    fun_prop

theorem uniform_dilate [FiniteDimensional ℝ E] (m : Measure E) [m.IsAddHaarMeasure] (P : Set E) {t : ℝ} (ht : 0<t) :
    (normalizedOn m P).map (dilation t ht) = normalizedOn m (t • P) := by
  change (normalizedOn m P).map (dilation t ht) = normalizedOn m (dilation t ht '' P)
  apply normalized_image (dilation t ht) (k:=ENNReal.ofReal (t^Module.finrank ℝ E))
    (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ht _))) ENNReal.ofReal_ne_top
  intro s
  exact Measure.addHaar_smul_of_nonneg m ht.le s

theorem dilation_preserves_vertices {P : Set E} (v : I → E)
    (hvert : range v = extremePoints ℝ P) {t : ℝ} (ht : 0<t) :
    range (fun i => t • v i) = extremePoints ℝ (t • P) := by
  let e := LinearEquiv.smulOfNeZero ℝ E t ht.ne'
  change range (e ∘ v) = extremePoints ℝ (e '' P)
  rw [Set.range_comp,hvert]
  exact image_extremePoints e P
end

section
open Set MeasureTheory
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem swapped_le (μ β : Measure X) (p : ℕ) : wpCost β μ p ≤ wpCost μ β p := by
  let c (z : X × X) := ENNReal.ofReal ((dist z.1 z.2)^p)
  have hc : Measurable c := by dsimp [c]; fun_prop
  unfold wpCost couplingCost
  apply le_iInf
  intro π
  let ρ := π.val.map Prod.swap
  have hρ : ρ.map Prod.fst = β ∧ ρ.map Prod.snd = μ := by
    dsimp [ρ]
    rw [Measure.map_map measurable_fst measurable_swap,Measure.map_map measurable_snd measurable_swap]
    exact ⟨π.property.2,π.property.1⟩
  apply le_trans (iInf_le _ (⟨ρ,hρ⟩ : {η : Measure (X × X) // η.map Prod.fst = β ∧ η.map Prod.snd = μ}))
  change (∫⁻ z, c z ∂(π.val.map Prod.swap)) ≤ ∫⁻ z, c z ∂π.val
  rw [lintegral_map hc measurable_swap]
  exact le_of_eq (lintegral_congr (fun z => by simp only [c,Prod.fst_swap,Prod.snd_swap,dist_comm z.2 z.1]))

theorem wp_symm (μ β : Measure X) (p : ℕ) : wpCost β μ p = wpCost μ β p :=
  le_antisymm (swapped_le μ β p) (swapped_le β μ p)
end

section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Pointwise

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem polyPower_eq (m : Measure E) (P : Set E) {v : I → E} (hv : Function.Injective v) (p : ℕ) :
    polyPower m P v p = transportCost (normalizedOn m P) (equalMass I) (metricCost v p) := by
  unfold polyPower
  rw [wp_symm,wp_atomic _ _ hv]

theorem poly_dilate (m : Measure E) [m.IsAddHaarMeasure] (P : Set E) {v : I → E}
    (hv : Function.Injective v) {p : ℕ} (hp : p ≠ 0) {t : ℝ} (ht : 0<t) :
    polyDistance m (t • P) (fun i => t • v i) p = t * polyDistance m P v p := by
  have hv' : Function.Injective (fun i => t • v i) := (dilation (E:=E) t ht).injective.comp hv
  have hs := cost_dilate (normalizedOn m P) (equalMass I) v p ht
  rw [uniform_dilate m P ht] at hs
  unfold polyDistance
  rw [polyPower_eq m _ hv',polyPower_eq m _ hv,hs,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ht.le _),
    Real.mul_rpow (pow_nonneg ht.le _) ENNReal.toReal_nonneg,Real.pow_rpow_inv_natCast ht.le hp]

theorem full_result (m : Measure E) [m.IsAddHaarMeasure] [Nontrivial E]
    (P : Set E) (v : I → E) (hv : Function.Injective v) (hHull : P = convexHull ℝ (range v))
    (hVerts : range v = extremePoints ℝ P) (hVol : 0 < m P) (p : ℕ) (hp : p=1 ∨ p=2) :
    0 < polyPower m P v p ∧ polyPower m P v p < ∞ ∧
    0 < polyDistance m P v p ∧ (polyDistance m P v p)^p = (polyPower m P v p).toReal ∧
    (∀ h : ℝ, 0<h → ∃ (n : ℕ) (c : Fin n → E) (q : E → Fin n), Measurable q ∧
      (∀ j, c j ∈ P) ∧ (∀ x ∈ P, dist x (c (q x)) < h) ∧
      let T := polyPower m P v p
      let G := finiteCost (fun j => normalizedOn m P (cell q j)) (equalMass I)
        (fun j => metricCost v p (c j))
      let ε := ENNReal.ofReal (if p=1 then h else 2*diam P*h)
      T ≤ G+ε ∧ G ≤ T+ε) ∧
    (∀ t : ℝ, 0<t → Function.Injective (fun i => t • v i) ∧
      t • P = convexHull ℝ (range (fun i => t • v i)) ∧
      range (fun i => t • v i) = extremePoints ℝ (t • P) ∧ 0 < m (t • P) ∧
      polyDistance m (t • P) (fun i => t • v i) p = t * polyDistance m P v p) ∧
    (∀ r : ℝ, 0<r → ∃ t : ℝ, 0<t ∧ polyDistance m (t • P) (fun i => t • v i) p = r) := by
  classical
  have hP : IsCompact P := hHull ▸ (Set.finite_range v).isCompact_convexHull ℝ
  have hin (i : I) : v i ∈ P := hHull ▸ subset_convexHull ℝ _ (mem_range_self i)
  have hn : P.Nonempty := ⟨_,hin (Classical.arbitrary I)⟩
  let μ := normalizedOn m P
  let b := equalMass I
  let : IsProbabilityMeasure μ := normalized_prob hVol.ne' hP.measure_lt_top.ne
  let : NullSingletonClass μ := ⟨fun x => by simp [μ,normalizedOn,Measure.smul_apply]⟩
  have hs : ∀ᵐ x ∂μ, x ∈ P := Measure.ae_smul_measure (ae_restrict_mem hP.isClosed.measurableSet) _
  have hpos : 0 < polyPower m P v p := by
    rw [polyPower_eq m P hv]
    exact positive_cost μ b v p
  have hsup := bounded_cost μ (b:=b) sum_equalMass (metricCost v p) (ENNReal.ofReal (diam P ^ p))
    (hs.mono (fun x hx i => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hP.isBounded hx (hin i)) _)))
  have hfin : polyPower m P v p < ∞ := by
    rw [polyPower_eq m P hv]
    exact lt_of_le_of_lt hsup ENNReal.ofReal_lt_top
  have hp0 : p ≠ 0 := by rcases hp with rfl|rfl <;> decide
  have hW : 0 < polyDistance m P v p := Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne) _
  refine ⟨hpos,hfin,hW,Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hp0,?_,?_,?_⟩
  · intro h hh
    have hc := compact_grid hP hn μ hs b hv hin hp hh
    simpa only [polyPower,wp_symm (normalizedOn m P) (atomicLaw (equalMass I) v) p] using hc
  · intro t ht
    have hr : range (fun i => t • v i) = t • range v := Set.range_comp (fun x : E => t • x) v
    refine ⟨(dilation (E:=E) t ht).injective.comp hv,?_,dilation_preserves_vertices v hVerts ht,?_,poly_dilate m P hv hp0 ht⟩
    · rw [hr,convexHull_smul,← hHull]
    · rw [Measure.addHaar_smul_of_nonneg m ht.le]
      exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ht _))) hVol.ne'
  · intro r hr
    refine ⟨r/polyDistance m P v p,div_pos hr hW,?_⟩
    rw [poly_dilate m P hv hp0 (div_pos hr hW),div_mul_cancel₀ _ hW.ne']
end

section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Pointwise

theorem zero_dimensional {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Subsingleton E] [Fintype I] [Nonempty I]
    (m : Measure E) (P : Set E) {v : I → E} (hv : Function.Injective v)
    (h₀ : m P ≠ 0) (ht : m P ≠ ∞) {p : ℕ} (hp : p ≠ 0) :
    polyPower m P v p = 0 ∧ polyDistance m P v p = 0 := by
  let μ := normalizedOn m P
  let : IsProbabilityMeasure μ := normalized_prob h₀ ht
  have hb := bounded_cost μ (b:=equalMass I) sum_equalMass (metricCost v p) 0
    (Filter.Eventually.of_forall (fun x i => by simp [metricCost,Subsingleton.elim x (v i),zero_pow hp]))
  have h : polyPower m P v p = 0 := le_zero_iff.mp ((polyPower_eq m P hv p).le.trans hb)
  exact ⟨h,by simp [polyDistance,h,Real.zero_rpow, hp]⟩

theorem answer :
    (∀ (d K : ℕ) (_ : 0 < d) (_ : 0 < K)
      (P : Set (EuclideanSpace ℝ (Fin d))) (v : Fin K → EuclideanSpace ℝ (Fin d)),
      Function.Injective v → P = convexHull ℝ (range v) → range v = extremePoints ℝ P →
      0 < volume P → ∀ p : ℕ, (p=1 ∨ p=2) →
    0 < polyPower volume P v p ∧ polyPower volume P v p < ∞ ∧
    0 < polyDistance volume P v p ∧ (polyDistance volume P v p)^p = (polyPower volume P v p).toReal ∧
    (∀ h : ℝ, 0<h → ∃ (n : ℕ) (c : Fin n → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d) → Fin n), Measurable q ∧
      (∀ j, c j ∈ P) ∧ (∀ x ∈ P, dist x (c (q x)) < h) ∧
      let T := polyPower volume P v p
      let G := finiteCost (fun j => normalizedOn volume P (cell q j)) (equalMass (Fin K))
        (fun j => metricCost v p (c j))
      let ε := ENNReal.ofReal (if p=1 then h else 2*diam P*h)
      T ≤ G+ε ∧ G ≤ T+ε) ∧
    (∀ t : ℝ, 0<t → Function.Injective (fun i => t • v i) ∧
      t • P = convexHull ℝ (range (fun i => t • v i)) ∧
      range (fun i => t • v i) = extremePoints ℝ (t • P) ∧ 0 < volume (t • P) ∧
      polyDistance volume (t • P) (fun i => t • v i) p = t * polyDistance volume P v p) ∧
    (∀ r : ℝ, 0<r → ∃ t : ℝ, 0<t ∧ polyDistance volume (t • P) (fun i => t • v i) p = r)) ∧
    (∀ (K : ℕ) (_ : 0 < K) (P : Set (EuclideanSpace ℝ (Fin 0)))
      (v : Fin K → EuclideanSpace ℝ (Fin 0)), Function.Injective v →
      0 < volume P → ∀ p : ℕ, (p=1 ∨ p=2) →
      polyPower volume P v p = 0 ∧ polyDistance volume P v p = 0) := by
  constructor
  · intro d K hd hK P v hv hH hV hvol p hp
    let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    let : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
    exact full_result volume P v hv hH hV hvol p hp
  · intro K hK P v hv hvol p hp
    let : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
    have hcompact : IsCompact P := (Set.toFinite P).isCompact
    exact zero_dimensional volume P hv hvol.ne' hcompact.measure_lt_top.ne (by rcases hp with rfl|rfl <;> decide)
end

end OMA.S_mo_148627

theorem OMA.solution : type_of% @OMA.S_mo_148627.main :=
  OMA.S_mo_148627.answer
