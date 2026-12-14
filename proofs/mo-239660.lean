-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_239660

open Filter FirstOrder MeasureTheory Measure ProbabilityTheory unitInterval
open scoped Topology ENNReal Finset

namespace MO239660Disproof

/-! ### Part 1: The first-order sentence and graph property -/

private def bvar {k : ℕ} (i : Fin k) : Language.graph.Term (Empty ⊕ Fin k) :=
  Language.Term.var (Sum.inr i)

private def adjF {k : ℕ} (i j : Fin k) : Language.graph.BoundedFormula Empty k :=
  Language.adj.boundedFormula₂ (bvar i) (bvar j)

private def neqF {k : ℕ} (i j : Fin k) : Language.graph.BoundedFormula Empty k :=
  ((bvar i).bdEqual (bvar j)).not

private def body4 : Language.graph.BoundedFormula Empty 4 :=
  (neqF 3 0 ⊓ neqF 3 1 ⊓ neqF 3 2).imp
    ((adjF 0 3 ⊓ adjF 1 3) ⊔ (adjF 1 3 ⊓ adjF 2 3) ⊔ (adjF 0 3 ⊓ adjF 2 3)).not

private def phi3 : Language.graph.BoundedFormula Empty 3 :=
  neqF 0 1 ⊓ neqF 1 2 ⊓ neqF 0 2 ⊓ body4.all

private def phi : Language.graph.Sentence :=
  phi3.ex.ex.ex

private def Good {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ w, w ∉ S → ∀ u ∈ S, ∀ v ∈ S, G.Adj w u → G.Adj w v → u = v

private lemma models_phi_iff_raw {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_mo_239660.models phi G ↔
      ∃ x y z : Fin n, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        ∀ w : Fin n, w ≠ x ∧ w ≠ y ∧ w ≠ z →
          ¬ ((G.Adj x w ∧ G.Adj y w) ∨ (G.Adj y w ∧ G.Adj z w) ∨ (G.Adj x w ∧ G.Adj z w)) := by
  have hadj : ∀ a b : Fin n,
      @Language.Structure.RelMap _ _ G.structure 2 Language.adj ![a, b] = G.Adj a b :=
    fun _ _ => rfl
  simp only [OMA.S_mo_239660.models, Language.Sentence.Realize, Language.Formula.Realize,
    phi, phi3, body4, neqF, adjF, bvar, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_inf,
    Language.BoundedFormula.realize_sup, Language.BoundedFormula.realize_imp,
    Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_bdEqual,
    Language.BoundedFormula.realize_rel₂, Language.Term.realize_var, Sum.elim_inr, hadj]
  constructor
  · rintro ⟨x, y, z, ⟨⟨⟨hxy, hyz⟩, hxz⟩, hw⟩⟩
    refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
    · simpa [Fin.snoc] using hxy
    · simpa [Fin.snoc] using hyz
    · simpa [Fin.snoc] using hxz
    · intro w ⟨hwx, hwy, hwz⟩
      have h := hw w
      simp only [Fin.snoc] at h
      tauto
  · rintro ⟨x, y, z, hxy, hyz, hxz, hw⟩
    refine ⟨x, y, z, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · simpa [Fin.snoc] using hxy
    · simpa [Fin.snoc] using hyz
    · simpa [Fin.snoc] using hxz
    · intro w
      have h := hw w
      simp only [Fin.snoc]
      tauto

private lemma models_phi_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_mo_239660.models phi G ↔
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, Good G S := by
  rw [models_phi_iff_raw]
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, hw⟩
    refine ⟨{x, y, z}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyz]
      · simp [hxy, hxz]
    · intro w hwS u hu v hv hwu hwv
      have hwx : w ≠ x := fun h => hwS (by simp [h])
      have hwy : w ≠ y := fun h => hwS (by simp [h])
      have hwz : w ≠ z := fun h => hwS (by simp [h])
      have hno := hw w ⟨hwx, hwy, hwz⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hu' : G.Adj u w := (G.adj_comm w u).mp hwu
      have hv' : G.Adj v w := (G.adj_comm w v).mp hwv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> tauto
  · rintro ⟨S, hS, hGood⟩
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS.2
    refine ⟨x, y, z, hxy, hyz, hxz, ?_⟩
    intro w ⟨hwx, hwy, hwz⟩ hbad
    have hwS : w ∉ ({x, y, z} : Finset (Fin n)) := by simp [hwx, hwy, hwz]
    rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hxy (hGood w hwS x (by simp) y (by simp) ((G.adj_comm x w).mp h1) ((G.adj_comm y w).mp h2))
    · exact hyz (hGood w hwS y (by simp) z (by simp) ((G.adj_comm y w).mp h1) ((G.adj_comm z w).mp h2))
    · exact hxz (hGood w hwS x (by simp) z (by simp) ((G.adj_comm x w).mp h1) ((G.adj_comm z w).mp h2))

/-! ### Part 2: Discrete measurability and Bonferroni inequalities on finite graphs -/

private lemma measurableSet_simpleGraph {n : ℕ} (s : Set (SimpleGraph (Fin n))) :
    MeasurableSet s := by
  have hsing : ∀ G : SimpleGraph (Fin n), MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
    intro G
    have heq : ({G} : Set (SimpleGraph (Fin n))) =
        ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
      ext H
      simp [SimpleGraph.ext_iff, funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
    have hm : Measurable (fun H : SimpleGraph (Fin n) => H.Adj u v) :=
      (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
    exact hm (MeasurableSet.of_discrete (s := {P : Prop | P ↔ G.Adj u v}))
  have hunion : s = ⋃ G ∈ s.toFinite.toFinset, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun G _ => hsing G

private lemma measureReal_eq_sum_singletons {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (hm : ∀ s : Set α, MeasurableSet s)
    (s : Set α) [DecidablePred (· ∈ s)] :
    μ.real s = ∑ x : α, if x ∈ s then μ.real {x} else 0 := by
  have heq : s = ⋃ x ∈ Finset.univ.filter (· ∈ s), ({x} : Set α) := by
    ext x; simp
  conv_lhs => rw [heq]
  rw [measureReal_biUnion_finset]
  · simp [Finset.sum_filter]
  · intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  · intro x _
    exact hm {x}

private lemma union_bound_real {n : ℕ} (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ]
    (T : Finset (Finset (Fin n))) (E : Finset (Fin n) → Set (SimpleGraph (Fin n))) :
    μ.real (⋃ S ∈ T, E S) ≤ ∑ S ∈ T, μ.real (E S) := by
  classical
  have : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [measureReal_eq_sum_singletons μ measurableSet_simpleGraph]
  simp_rw [measureReal_eq_sum_singletons μ measurableSet_simpleGraph (E _)]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun G _ => ?_
  by_cases hG : G ∈ ⋃ S ∈ T, E S
  · rw [if_pos hG]
    simp only [Set.mem_iUnion, exists_prop] at hG
    obtain ⟨S₀, hS₀T, hGS₀⟩ := hG
    calc
      μ.real {G} = if G ∈ E S₀ then μ.real {G} else 0 := (if_pos hGS₀).symm
      _ ≤ ∑ S ∈ T, if G ∈ E S then μ.real {G} else 0 :=
        Finset.single_le_sum (f := fun S => if G ∈ E S then μ.real {G} else 0)
          (fun S _ => by split_ifs <;> positivity) hS₀T
  · rw [if_neg hG]
    exact Finset.sum_nonneg fun S _ => by split_ifs <;> positivity

private lemma bonferroni_real {n : ℕ} (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ]
    (T : Finset (Finset (Fin n))) (E : Finset (Fin n) → Set (SimpleGraph (Fin n))) :
    ∑ S ∈ T, μ.real (E S) -
      (1 / 2 : ℝ) * ∑ S₁ ∈ T, ∑ S₂ ∈ T.erase S₁, μ.real (E S₁ ∩ E S₂) ≤
      μ.real (⋃ S ∈ T, E S) := by
  classical
  have : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite _
  rw [measureReal_eq_sum_singletons μ measurableSet_simpleGraph]
  simp_rw [measureReal_eq_sum_singletons μ measurableSet_simpleGraph (E _),
    measureReal_eq_sum_singletons μ measurableSet_simpleGraph (E _ ∩ E _)]
  have h1 : ∑ S ∈ T, ∑ G : SimpleGraph (Fin n), (if G ∈ E S then μ.real {G} else 0) =
      ∑ G : SimpleGraph (Fin n), (∑ S ∈ T, if G ∈ E S then (1 : ℝ) else 0) * μ.real {G} := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  have h2 : ∑ S₁ ∈ T, ∑ S₂ ∈ T.erase S₁,
        ∑ G : SimpleGraph (Fin n), (if G ∈ E S₁ ∩ E S₂ then μ.real {G} else 0) =
      ∑ G : SimpleGraph (Fin n),
        (∑ S₁ ∈ T, ∑ S₂ ∈ T.erase S₁, if G ∈ E S₁ ∩ E S₂ then (1 : ℝ) else 0) * μ.real {G} := by
    trans ∑ S₁ ∈ T, ∑ G : SimpleGraph (Fin n),
        (∑ S₂ ∈ T.erase S₁, if G ∈ E S₁ ∩ E S₂ then (1 : ℝ) else 0) * μ.real {G}
    · refine Finset.sum_congr rfl fun S₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S₂ _ => by split_ifs <;> ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [Finset.sum_mul]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun G _ => ?_
  have hμG : 0 ≤ μ.real {G} := measureReal_nonneg
  let A := T.filter (fun S => G ∈ E S)
  have hsum1 : (∑ S ∈ T, if G ∈ E S then (1 : ℝ) else 0) = (A.card : ℝ) := by
    simp [A, Finset.sum_boole]
  have hsum2 : (∑ S₁ ∈ T, ∑ S₂ ∈ T.erase S₁, if G ∈ E S₁ ∩ E S₂ then (1 : ℝ) else 0) =
      ((A.card * (A.card - 1) : ℕ) : ℝ) := by
    have hinner : ∀ S₁ ∈ T,
        (∑ S₂ ∈ T.erase S₁, if G ∈ E S₁ ∩ E S₂ then (1 : ℝ) else 0) =
          if S₁ ∈ A then ((A.card - 1 : ℕ) : ℝ) else 0 := by
      intro S₁ hS₁T
      by_cases hG1 : G ∈ E S₁
      · have hS₁A : S₁ ∈ A := Finset.mem_filter.mpr ⟨hS₁T, hG1⟩
        rw [if_pos hS₁A]
        have hf : (T.erase S₁).filter (fun S₂ => G ∈ E S₁ ∩ E S₂) = A.erase S₁ := by
          ext S₂
          simp [A, hG1, and_assoc]
        rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hS₁A]
      · have hS₁A : S₁ ∉ A := fun h => hG1 (Finset.mem_filter.mp h).2
        rw [if_neg hS₁A]
        refine Finset.sum_eq_zero fun S₂ _ => ?_
        rw [if_neg]
        intro h; exact hG1 h.1
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfA : T.filter (· ∈ A) = A := by
      ext S; simp [A]
    rw [hfA, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  have hind : (if G ∈ ⋃ S ∈ T, E S then μ.real {G} else 0) =
      (if A.card = 0 then (0 : ℝ) else 1) * μ.real {G} := by
    by_cases hA : A.card = 0
    · rw [if_pos hA, zero_mul, if_neg]
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro S hST hGS
      have hne : A.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hST, hGS⟩⟩
      exact (Finset.card_ne_zero.mpr hne) hA
    · rw [if_neg hA, one_mul, if_pos]
      obtain ⟨S, hSA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA)
      rw [Finset.mem_filter] at hSA
      exact Set.mem_biUnion hSA.1 hSA.2
  rw [hsum1, hsum2, hind, ← mul_assoc, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ hμG
  cases h : A.card with
  | zero => norm_num
  | succ m =>
    cases m with
    | zero => norm_num
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith

/-! ### Part 3: Product measure projection onto edges between `Sᶜ` and `S` -/

private noncomputable def ber (p : Set.Icc (0 : ℝ) 1) : Measure Bool :=
  (unitInterval.toNNReal p : ℝ≥0∞) • Measure.dirac true +
  (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_ber (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ber p) := by
  constructor
  simp only [ber, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (Set.mem_univ _), mul_one, ← ENNReal.coe_add]
  have h : unitInterval.toNNReal p + unitInterval.toNNReal (unitInterval.symm p) = 1 := by
    ext
    simp
  rw [h, ENNReal.coe_one]

private lemma ber_singleton (p : Set.Icc (0 : ℝ) 1) (b : Bool) :
    ber p {b} = if b then (unitInterval.toNNReal p : ℝ≥0∞) else
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
  cases b <;> simp [ber]

private lemma ber_real_singleton (p : Set.Icc (0 : ℝ) 1) (b : Bool) :
    (ber p).real {b} = if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b <;> simp [Measure.real, ber_singleton, unitInterval.coe_symm_eq]

private noncomputable def proj {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    ↥(Sᶜ) → ↥S → Bool :=
  open Classical in fun w v => decide (G.Adj w.1 v.1)

private lemma map_proj_binomialRandom {n : ℕ} (S : Finset (Fin n)) (p : Set.Icc (0 : ℝ) 1) :
    (SimpleGraph.binomialRandom (Fin n) p).map (proj S) =
      Measure.pi (fun _ : ↥(Sᶜ) => Measure.pi (fun _ : ↥S => ber p)) := by
  classical
  have : IsProbabilityMeasure (ber p) := isProbabilityMeasure_ber p
  have : ∀ _ : ↥S, IsProbabilityMeasure (ber p) := fun _ => isProbabilityMeasure_ber p
  have : ∀ _ : ↥(Sᶜ), IsProbabilityMeasure (Measure.pi (fun _ : ↥S => ber p)) := fun _ =>
    inferInstance
  have hproj_meas : Measurable (proj S) := fun _ _ => measurableSet_simpleGraph _
  apply Measure.ext_of_singleton
  intro g
  rw [Measure.map_apply hproj_meas (MeasurableSet.singleton g)]
  rw [Measure.pi_singleton]
  simp_rw [Measure.pi_singleton]
  rw [SimpleGraph.binomialRandom_eq_map, ProbabilityTheory.setBernoulli_eq_map,
    Measure.map_map SimpleGraph.measurable_fromEdgeSet (by fun_prop)]
  let ν : Sym2 (Fin n) → Measure Prop := fun e =>
    (unitInterval.toNNReal p : ℝ≥0∞) • Measure.dirac (e ∈ Sym2.diagSetᶜ) +
    (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) • Measure.dirac False
  have : ∀ e : Sym2 (Fin n), IsProbabilityMeasure (ν e) := by
    intro e
    constructor
    simp only [ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ← ENNReal.coe_add]
    have h : unitInterval.toNNReal p + unitInterval.toNNReal (unitInterval.symm p) = 1 := by
      ext; simp
    rw [h, ENNReal.coe_one]
  let Φ : (Sym2 (Fin n) → Prop) → SimpleGraph (Fin n) :=
    fun f => SimpleGraph.fromEdgeSet {e | f e}
  have hΦ_meas : Measurable Φ := SimpleGraph.measurable_fromEdgeSet.comp (by fun_prop)
  change (Measure.map Φ (Measure.infinitePi ν)) (proj S ⁻¹' {g}) = _
  rw [Measure.map_apply hΦ_meas (hproj_meas (MeasurableSet.singleton g))]
  let eMap : (↥(Sᶜ) × ↥S) ↪ Sym2 (Fin n) :=
    ⟨fun x => s(x.1.1, x.2.1), by
      rintro ⟨⟨w₁, hw₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨w₂, hw₂⟩, ⟨v₂, hv₂⟩⟩ heq
      simp only [Finset.mem_compl] at hw₁ hw₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (hw₁ hv₂)⟩
  let edgeIdx : Finset (Sym2 (Fin n)) := Finset.univ.map eMap
  let t : Sym2 (Fin n) → Set Prop := fun e =>
    if h : ∃ x : ↥(Sᶜ) × ↥S, eMap x = e then
      {P : Prop | decide P = g h.choose.1 h.choose.2}
    else Set.univ
  have hpre : Φ ⁻¹' (proj S ⁻¹' {g}) = (edgeIdx : Set (Sym2 (Fin n))).pi t := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, edgeIdx,
      Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hfg e ⟨x, hx⟩
      have hex : ∃ y : ↥(Sᶜ) × ↥S, eMap y = e := ⟨x, hx⟩
      simp only [t, dif_pos hex, Set.mem_ofPred_eq]
      have hch : hex.choose = x := eMap.injective (hex.choose_spec.trans hx.symm)
      rw [hch]
      have hne : x.1.1 ≠ x.2.1 := fun heq => (Finset.mem_compl.mp x.1.2) (heq ▸ x.2.2)
      have hval := congrFun (congrFun hfg x.1) x.2
      simp only [proj, Φ, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hval
      rw [← hx]
      change decide (f s(x.1.1, x.2.1)) = g x.1 x.2
      simpa [hne] using hval
    · intro hpi
      funext w v
      have hne : w.1 ≠ v.1 := fun heq => (Finset.mem_compl.mp w.2) (heq ▸ v.2)
      have hmem := hpi (eMap (w, v)) ⟨(w, v), rfl⟩
      have hex : ∃ y : ↥(Sᶜ) × ↥S, eMap y = eMap (w, v) := ⟨(w, v), rfl⟩
      simp only [t, dif_pos hex, Set.mem_ofPred_eq] at hmem
      have hch : hex.choose = (w, v) := eMap.injective hex.choose_spec
      rw [hch] at hmem
      change decide (f s(w.1, v.1)) = g w v at hmem
      simp only [proj, Φ, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      simpa [hne] using hmem
  rw [hpre, Measure.infinitePi_pi ν (fun _ _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_map, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun v _ => ?_
  have hex : ∃ y : ↥(Sᶜ) × ↥S, eMap y = eMap (w, v) := ⟨(w, v), rfl⟩
  have hch : hex.choose = (w, v) := eMap.injective hex.choose_spec
  have hnd : eMap (w, v) ∈ Sym2.diagSetᶜ := by
    change ¬ (s(w.1, v.1) : Sym2 (Fin n)).IsDiag
    rw [Sym2.mk_isDiag_iff]
    exact fun heq => (Finset.mem_compl.mp w.2) (heq ▸ v.2)
  simp only [t, dif_pos hex, hch, ν, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  cases hgb : g w v
  · have hT : (eMap (w, v) ∈ Sym2.diagSetᶜ) ∉ {P : Prop | decide P = false} := by
      simp [hnd]
    have hF : False ∈ {P : Prop | decide P = false} := by simp
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hT,
      Measure.dirac_apply_of_mem hF]
    simp [ber_singleton]
  · have hT : (eMap (w, v) ∈ Sym2.diagSetᶜ) ∈ {P : Prop | decide P = true} := by
      simp [hnd]
    have hF : False ∉ {P : Prop | decide P = true} := by simp
    rw [Measure.dirac_apply_of_mem hT,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hF]
    simp [ber_singleton]

private lemma binomialRandom_forall_outside {n : ℕ} (S : Finset (Fin n)) (p : Set.Icc (0 : ℝ) 1)
    (A : Set (↥S → Bool)) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | ∀ w : ↥(Sᶜ), proj S G w ∈ A} =
      ((Measure.pi (fun _ : ↥S => ber p)).real A) ^ (n - S.card) := by
  have : IsProbabilityMeasure (ber p) := isProbabilityMeasure_ber p
  have : ∀ _ : ↥S, IsProbabilityMeasure (ber p) := fun _ => isProbabilityMeasure_ber p
  have : ∀ _ : ↥(Sᶜ), IsProbabilityMeasure (Measure.pi (fun _ : ↥S => ber p)) := fun _ =>
    inferInstance
  have hproj_meas : Measurable (proj S) := fun _ _ => measurableSet_simpleGraph _
  have hset : {G : SimpleGraph (Fin n) | ∀ w : ↥(Sᶜ), proj S G w ∈ A} =
      proj S ⁻¹' (Set.univ.pi fun _ : ↥(Sᶜ) => A) := by
    ext G; simp
  have hA_meas : MeasurableSet (Set.univ.pi fun _ : ↥(Sᶜ) => A) :=
    MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete
  rw [Measure.real, hset, ← Measure.map_apply hproj_meas hA_meas, map_proj_binomialRandom,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin, ENNReal.toReal_pow]
  rfl

private def weight {α : Type*} [Fintype α] (q : ℝ) (f : α → Bool) : ℝ :=
  ∏ i : α, if f i then q else 1 - q

private lemma pi_ber_real_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (p : Set.Icc (0 : ℝ) 1)
    (A : Set (α → Bool)) [DecidablePred (· ∈ A)] :
    (Measure.pi (fun _ : α => ber p)).real A =
      ∑ f : α → Bool, if f ∈ A then weight (p : ℝ) f else 0 := by
  have : IsProbabilityMeasure (ber p) := isProbabilityMeasure_ber p
  have : ∀ _ : α, IsProbabilityMeasure (ber p) := fun _ => isProbabilityMeasure_ber p
  rw [measureReal_eq_sum_singletons _ (fun _ => MeasurableSet.of_discrete)]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs
  · rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ber_real_singleton p (f i)
  · rfl

/-! ### Part 4: Exact single-vertex probabilities for 3-sets and pairs -/

private def AtMostOneOn {n : ℕ} {S : Finset (Fin n)} (U : Finset (Fin n))
    (f : ↥S → Bool) : Prop :=
  ∀ u : ↥S, u.1 ∈ U → ∀ v : ↥S, v.1 ∈ U → f u = true → f v = true → u = v

private lemma good_iff_forall_proj {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Good G S ↔ ∀ w : ↥(Sᶜ), AtMostOneOn S (proj S G w) := by
  classical
  constructor
  · intro hGood w u _ v _ hu hv
    simp only [proj, decide_eq_true_eq] at hu hv
    exact Subtype.ext (hGood w.1 (Finset.mem_compl.mp w.2) u.1 u.2 v.1 v.2 hu hv)
  · intro h w hw u hu v hv hwu hwv
    have hsub := h ⟨w, Finset.mem_compl.mpr hw⟩ ⟨u, hu⟩ hu ⟨v, hv⟩ hv
      (by simp [proj, hwu]) (by simp [proj, hwv])
    exact congrArg Subtype.val hsub

private lemma good_and_good_imp_forall_proj {n : ℕ} (G : SimpleGraph (Fin n))
    (S₁ S₂ : Finset (Fin n)) (h1 : Good G S₁) (h2 : Good G S₂) :
    ∀ w : ↥((S₁ ∪ S₂)ᶜ),
      AtMostOneOn S₁ (proj (S₁ ∪ S₂) G w) ∧ AtMostOneOn S₂ (proj (S₁ ∪ S₂) G w) := by
  classical
  intro w
  have hw := Finset.mem_compl.mp w.2
  rw [Finset.mem_union, not_or] at hw
  constructor
  · intro u hu v hv hfu hfv
    simp only [proj, decide_eq_true_eq] at hfu hfv
    exact Subtype.ext (h1 w.1 hw.1 u.1 hu v.1 hv hfu hfv)
  · intro u hu v hv hfu hfv
    simp only [proj, decide_eq_true_eq] at hfu hfv
    exact Subtype.ext (h2 w.1 hw.2 u.1 hu v.1 hv hfu hfv)

private lemma prob_single_vertex_3 {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (S : Finset (Fin n)) (hS : S.card = 3) :
    (Measure.pi (fun _ : ↥S => ber p)).real {f | AtMostOneOn S f} =
      1 - 3 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3 := by
  classical
  rw [pi_ber_real_eq_sum]
  obtain ⟨a, b, c, hab, hac, hbc, hSeq⟩ := Finset.card_eq_three.mp hS
  let ha : a ∈ S := hSeq ▸ by simp
  let hb : b ∈ S := hSeq ▸ by simp
  let hc : c ∈ S := hSeq ▸ by simp
  let e : (↥S → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun f => (f ⟨a, ha⟩, f ⟨b, hb⟩, f ⟨c, hc⟩)
      invFun := fun x v => if v.1 = a then x.1 else if v.1 = b then x.2.1 else x.2.2
      left_inv := fun f => by
        funext ⟨v, hv⟩
        have hv' : v = a ∨ v = b ∨ v = c := by simpa [hSeq] using hv
        rcases hv' with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun ⟨x1, x2, x3⟩ => by simp [hab.symm, hac.symm, hbc.symm] }
  let P3 : Bool × Bool × Bool → Prop := fun x =>
    ¬ (x.1 = true ∧ x.2.1 = true) ∧ ¬ (x.2.1 = true ∧ x.2.2 = true) ∧ ¬ (x.1 = true ∧ x.2.2 = true)
  let w1 : Bool → ℝ := fun x => if x then (p : ℝ) else 1 - (p : ℝ)
  have hsum : (∑ f : ↥S → Bool, if f ∈ {f | AtMostOneOn S f} then weight (p : ℝ) f else 0) =
      ∑ x : Bool × Bool × Bool, if P3 x then w1 x.1 * (w1 x.2.1 * w1 x.2.2) else 0 := by
    refine Fintype.sum_equiv e _ _ fun f => ?_
    have hiff : AtMostOneOn S f ↔ P3 (e f) := by
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨h1, h2⟩
          exact hab (congrArg Subtype.val (h ⟨a, ha⟩ ha ⟨b, hb⟩ hb h1 h2))
        · rintro ⟨h1, h2⟩
          exact hbc (congrArg Subtype.val (h ⟨b, hb⟩ hb ⟨c, hc⟩ hc h1 h2))
        · rintro ⟨h1, h2⟩
          exact hac (congrArg Subtype.val (h ⟨a, ha⟩ ha ⟨c, hc⟩ hc h1 h2))
      · rintro ⟨h1, h2, h3⟩ ⟨u, hu⟩ _ ⟨v, hv⟩ _ hfu hfv
        have hu' : u = a ∨ u = b ∨ u = c := by simpa [hSeq] using hu
        have hv' : v = a ∨ v = b ∨ v = c := by simpa [hSeq] using hv
        apply Subtype.ext
        rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> simp_all [e]
    have hw : weight (p : ℝ) f = w1 (e f).1 * (w1 (e f).2.1 * w1 (e f).2.2) := by
      unfold weight
      let fV : Fin 3 → ↥S
        | 0 => ⟨a, ha⟩
        | 1 => ⟨b, hb⟩
        | 2 => ⟨c, hc⟩
      have hfV_inj : Function.Injective fV := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp only [fV, Subtype.mk.injEq] at hij <;>
          first | rfl | exact False.elim (hab hij) | exact False.elim (hab hij.symm)
                | exact False.elim (hac hij) | exact False.elim (hac hij.symm)
                | exact False.elim (hbc hij) | exact False.elim (hbc hij.symm)
      have hfV_surj : Function.Surjective fV := by
        rintro ⟨v, hv⟩
        have hv' : v = a ∨ v = b ∨ v = c := by simpa [hSeq] using hv
        rcases hv' with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      let eV : Fin 3 ≃ ↥S := Equiv.ofBijective fV ⟨hfV_inj, hfV_surj⟩
      rw [← Fintype.prod_equiv eV (fun i => w1 (f (eV i))) (fun v => w1 (f v)) (fun _ => rfl)]
      rw [Fin.prod_univ_three]
      change w1 (f ⟨a, ha⟩) * w1 (f ⟨b, hb⟩) * w1 (f ⟨c, hc⟩) =
        w1 (f ⟨a, ha⟩) * (w1 (f ⟨b, hb⟩) * w1 (f ⟨c, hc⟩))
      ring
    simp only [Set.mem_ofPred_eq, hiff, hw]
  rw [hsum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, P3, w1]
  norm_num
  ring

private lemma prob_good_eq {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (S : Finset (Fin n)) (hS : S.card = 3) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | Good G S} =
      (1 - 3 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3) ^ (n - 3) := by
  have heq : {G : SimpleGraph (Fin n) | Good G S} =
      {G | ∀ w : ↥(Sᶜ), proj S G w ∈ {f | AtMostOneOn S f}} := by
    ext G; exact good_iff_forall_proj G S
  rw [heq, binomialRandom_forall_outside, prob_single_vertex_3 p S hS, hS]

private lemma prob_pair_disjoint_le {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (S₁ S₂ : Finset (Fin n)) (h1 : S₁.card = 3) (h2 : S₂.card = 3)
    (hdisj : Disjoint S₁ S₂) :
    (SimpleGraph.binomialRandom (Fin n) p).real ({G | Good G S₁} ∩ {G | Good G S₂}) ≤
      ((1 - 3 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3) ^ 2) ^ (n - 6) := by
  classical
  have hcard : (S₁ ∪ S₂).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj, h1, h2]
  have hsub : ({G : SimpleGraph (Fin n) | Good G S₁} ∩ {G | Good G S₂}) ⊆
      {G | ∀ w : ↥((S₁ ∪ S₂)ᶜ), proj (S₁ ∪ S₂) G w ∈
        {f | AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f}} := by
    intro G ⟨hG1, hG2⟩
    exact good_and_good_imp_forall_proj G S₁ S₂ hG1 hG2
  refine (measureReal_mono hsub).trans ?_
  rw [binomialRandom_forall_outside, hcard]
  suffices hval : (Measure.pi (fun _ : ↥(S₁ ∪ S₂) => ber p)).real
      {f | AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f} =
      (1 - 3 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3) ^ 2 by
    rw [hval]
  rw [pi_ber_real_eq_sum]
  let eSum : ↥S₁ ⊕ ↥S₂ ≃ ↥(S₁ ∪ S₂) := Equiv.ofBijective
    (Sum.elim (fun u => ⟨u.1, Finset.mem_union_left S₂ u.2⟩)
              (fun v => ⟨v.1, Finset.mem_union_right S₁ v.2⟩))
    ⟨by
      rintro (⟨u, hu⟩ | ⟨u, hu⟩) (⟨v, hv⟩ | ⟨v, hv⟩) heq <;> simp only [Sum.elim_inl, Sum.elim_inr,
        Subtype.mk.injEq] at heq
      · subst heq; rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj hu (heq ▸ hv))
      · exact False.elim (Finset.disjoint_left.mp hdisj hv (heq ▸ hu))
      · subst heq; rfl,
    by
      rintro ⟨x, hx⟩
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact ⟨Sum.inl ⟨x, hx1⟩, rfl⟩
      · exact ⟨Sum.inr ⟨x, hx2⟩, rfl⟩⟩
  let eFun : (↥(S₁ ∪ S₂) → Bool) ≃ (↥S₁ → Bool) × (↥S₂ → Bool) :=
    (Equiv.arrowCongr eSum (Equiv.refl Bool)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hsplit : (∑ f : ↥(S₁ ∪ S₂) → Bool,
        if f ∈ {f | AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f} then weight (p : ℝ) f else 0) =
      (∑ f₁ : ↥S₁ → Bool, if f₁ ∈ {f | AtMostOneOn S₁ f} then weight (p : ℝ) f₁ else 0) *
      (∑ f₂ : ↥S₂ → Bool, if f₂ ∈ {f | AtMostOneOn S₂ f} then weight (p : ℝ) f₂ else 0) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eFun _ _ fun f => ?_
    have hiff : (AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f) ↔
        (AtMostOneOn S₁ (eFun f).1 ∧ AtMostOneOn S₂ (eFun f).2) := by
      constructor
      · rintro ⟨hA1, hA2⟩
        refine ⟨fun u _ v _ hu hv => ?_, fun u _ v _ hu hv => ?_⟩
        · have heq := hA1 ⟨u.1, Finset.mem_union_left S₂ u.2⟩ u.2
            ⟨v.1, Finset.mem_union_left S₂ v.2⟩ v.2 hu hv
          exact Subtype.ext (Subtype.mk.inj heq)
        · have heq := hA2 ⟨u.1, Finset.mem_union_right S₁ u.2⟩ u.2
            ⟨v.1, Finset.mem_union_right S₁ v.2⟩ v.2 hu hv
          exact Subtype.ext (Subtype.mk.inj heq)
      · rintro ⟨hA1, hA2⟩
        refine ⟨fun u hu v hv hfu hfv => ?_, fun u hu v hv hfu hfv => ?_⟩
        · have heq := hA1 ⟨u.1, hu⟩ hu ⟨v.1, hv⟩ hv hfu hfv
          exact Subtype.ext (Subtype.mk.inj heq)
        · have heq := hA2 ⟨u.1, hu⟩ hu ⟨v.1, hv⟩ hv hfu hfv
          exact Subtype.ext (Subtype.mk.inj heq)
    have hw : weight (p : ℝ) f = weight (p : ℝ) (eFun f).1 * weight (p : ℝ) (eFun f).2 := by
      unfold weight
      rw [← Fintype.prod_equiv eSum (fun x => if f (eSum x) then (p : ℝ) else 1 - (p : ℝ))
        (fun v => if f v then (p : ℝ) else 1 - (p : ℝ)) (fun _ => rfl),
        Fintype.prod_sum_type]
      rfl
    simp only [Set.mem_ofPred_eq, hiff, hw]
    by_cases h1f : AtMostOneOn S₁ (eFun f).1 <;> by_cases h2f : AtMostOneOn S₂ (eFun f).2 <;>
      simp [h1f, h2f]
  rw [hsplit, ← pi_ber_real_eq_sum, ← pi_ber_real_eq_sum,
    prob_single_vertex_3 p S₁ h1, prob_single_vertex_3 p S₂ h2]
  ring

private lemma prob_pair_inter1_le {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (S₁ S₂ : Finset (Fin n)) (h1 : S₁.card = 3) (h2 : S₂.card = 3)
    (hinter : (S₁ ∩ S₂).card = 1) :
    (SimpleGraph.binomialRandom (Fin n) p).real ({G | Good G S₁} ∩ {G | Good G S₂}) ≤
      (1 - 6 * (p : ℝ) ^ 2 + 8 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 4) ^ (n - 5) := by
  classical
  have hcard : (S₁ ∪ S₂).card = 5 := by
    have := Finset.card_union_add_card_inter S₁ S₂
    omega
  have hsub : ({G : SimpleGraph (Fin n) | Good G S₁} ∩ {G | Good G S₂}) ⊆
      {G | ∀ w : ↥((S₁ ∪ S₂)ᶜ), proj (S₁ ∪ S₂) G w ∈
        {f | AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f}} := by
    intro G ⟨hG1, hG2⟩
    exact good_and_good_imp_forall_proj G S₁ S₂ hG1 hG2
  refine (measureReal_mono hsub).trans ?_
  rw [binomialRandom_forall_outside, hcard]
  suffices hval : (Measure.pi (fun _ : ↥(S₁ ∪ S₂) => ber p)).real
      {f | AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f} =
      1 - 6 * (p : ℝ) ^ 2 + 8 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 4 by
    rw [hval]
  rw [pi_ber_real_eq_sum]
  obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hinter
  have hsdiff1 : (S₁ \ S₂).card = 2 := by
    have := Finset.card_sdiff_add_card_inter S₁ S₂
    omega
  have hsdiff2 : (S₂ \ S₁).card = 2 := by
    have := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm, h2, hinter] at this; omega
  obtain ⟨a₁, a₂, ha12, haEq⟩ := Finset.card_eq_two.mp hsdiff1
  obtain ⟨b₁, b₂, hb12, hbEq⟩ := Finset.card_eq_two.mp hsdiff2
  have hc1 : c ∈ S₁ := (Finset.mem_inter.mp (hcEq ▸ Finset.mem_singleton_self c)).1
  have hc2 : c ∈ S₂ := (Finset.mem_inter.mp (hcEq ▸ Finset.mem_singleton_self c)).2
  have ha1_mem : a₁ ∈ S₁ \ S₂ := haEq ▸ by simp
  have ha2_mem : a₂ ∈ S₁ \ S₂ := haEq ▸ by simp
  have hb1_mem : b₁ ∈ S₂ \ S₁ := hbEq ▸ by simp
  have hb2_mem : b₂ ∈ S₂ \ S₁ := hbEq ▸ by simp
  have ha1_1 : a₁ ∈ S₁ := (Finset.mem_sdiff.mp ha1_mem).1
  have ha1_n2 : a₁ ∉ S₂ := (Finset.mem_sdiff.mp ha1_mem).2
  have ha2_1 : a₂ ∈ S₁ := (Finset.mem_sdiff.mp ha2_mem).1
  have ha2_n2 : a₂ ∉ S₂ := (Finset.mem_sdiff.mp ha2_mem).2
  have hb1_2 : b₁ ∈ S₂ := (Finset.mem_sdiff.mp hb1_mem).1
  have hb1_n1 : b₁ ∉ S₁ := (Finset.mem_sdiff.mp hb1_mem).2
  have hb2_2 : b₂ ∈ S₂ := (Finset.mem_sdiff.mp hb2_mem).1
  have hb2_n1 : b₂ ∉ S₁ := (Finset.mem_sdiff.mp hb2_mem).2
  have hca1 : c ≠ a₁ := fun h => ha1_n2 (h ▸ hc2)
  have hca2 : c ≠ a₂ := fun h => ha2_n2 (h ▸ hc2)
  have hcb1 : c ≠ b₁ := fun h => hb1_n1 (h ▸ hc1)
  have hcb2 : c ≠ b₂ := fun h => hb2_n1 (h ▸ hc1)
  have ha1b1 : a₁ ≠ b₁ := fun h => hb1_n1 (h ▸ ha1_1)
  have ha1b2 : a₁ ≠ b₂ := fun h => hb2_n1 (h ▸ ha1_1)
  have ha2b1 : a₂ ≠ b₁ := fun h => hb1_n1 (h ▸ ha2_1)
  have ha2b2 : a₂ ≠ b₂ := fun h => hb2_n1 (h ▸ ha2_1)
  have hS1eq : S₁ = {c, a₁, a₂} := by
    rw [← Finset.sdiff_union_inter S₁ S₂, haEq, hcEq]; ext x; simp [or_comm, or_left_comm]
  have hS2eq : S₂ = {c, b₁, b₂} := by
    rw [← Finset.sdiff_union_inter S₂ S₁, Finset.inter_comm, hbEq, hcEq]
    ext x; simp [or_comm, or_left_comm]
  have hUeq : S₁ ∪ S₂ = {c, a₁, a₂, b₁, b₂} := by
    rw [hS1eq, hS2eq]; ext x; simp [or_comm, or_left_comm]
  let vc : ↥(S₁ ∪ S₂) := ⟨c, Finset.mem_union_left _ hc1⟩
  let va1 : ↥(S₁ ∪ S₂) := ⟨a₁, Finset.mem_union_left _ ha1_1⟩
  let va2 : ↥(S₁ ∪ S₂) := ⟨a₂, Finset.mem_union_left _ ha2_1⟩
  let vb1 : ↥(S₁ ∪ S₂) := ⟨b₁, Finset.mem_union_right _ hb1_2⟩
  let vb2 : ↥(S₁ ∪ S₂) := ⟨b₂, Finset.mem_union_right _ hb2_2⟩
  let e : (↥(S₁ ∪ S₂) → Bool) ≃ Bool × (Bool × Bool) × (Bool × Bool) :=
    { toFun := fun f => (f vc, (f va1, f va2), (f vb1, f vb2))
      invFun := fun x v =>
        if v.1 = c then x.1 else if v.1 = a₁ then x.2.1.1 else if v.1 = a₂ then x.2.1.2
        else if v.1 = b₁ then x.2.2.1 else x.2.2.2
      left_inv := fun f => by
        funext ⟨v, hv⟩
        have hv' : v = c ∨ v = a₁ ∨ v = a₂ ∨ v = b₁ ∨ v = b₂ := by simpa [hUeq] using hv
        rcases hv' with rfl | rfl | rfl | rfl | rfl <;>
          simp [vc, va1, va2, vb1, vb2, hca1.symm, hca2.symm, hcb1.symm, hcb2.symm,
            ha12.symm, ha1b1.symm, ha1b2.symm, ha2b1.symm, ha2b2.symm, hb12.symm]
      right_inv := fun ⟨xc, ⟨xa1, xa2⟩, ⟨xb1, xb2⟩⟩ => by
        simp [vc, va1, va2, vb1, vb2, hca1.symm, hca2.symm, hcb1.symm, hcb2.symm,
          ha12.symm, ha1b1.symm, ha1b2.symm, ha2b1.symm, ha2b2.symm, hb12.symm] }
  let P5a : Bool → Bool × Bool → Prop := fun xc xa =>
    (xc = true → xa.1 = false ∧ xa.2 = false) ∧ ¬ (xa.1 = true ∧ xa.2 = true)
  let w1 : Bool → ℝ := fun x => if x then (p : ℝ) else 1 - (p : ℝ)
  have hsum : (∑ f : ↥(S₁ ∪ S₂) → Bool,
        if f ∈ {f | AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f} then weight (p : ℝ) f else 0) =
      ∑ x : Bool × (Bool × Bool) × (Bool × Bool),
        if P5a x.1 x.2.1 ∧ P5a x.1 x.2.2 then
          w1 x.1 * (w1 x.2.1.1 * w1 x.2.1.2) * (w1 x.2.2.1 * w1 x.2.2.2)
        else 0 := by
    refine Fintype.sum_equiv e _ _ fun f => ?_
    have hiff : (AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f) ↔ (P5a (e f).1 (e f).2.1 ∧ P5a (e f).1 (e f).2.2) := by
      constructor
      · rintro ⟨hA1, hA2⟩
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · intro hfc
          constructor
          · by_contra h; simp only [Bool.not_eq_false] at h
            exact hca1 (congrArg Subtype.val (hA1 vc hc1 va1 ha1_1 hfc h))
          · by_contra h; simp only [Bool.not_eq_false] at h
            exact hca2 (congrArg Subtype.val (hA1 vc hc1 va2 ha2_1 hfc h))
        · rintro ⟨h1a, h2a⟩
          exact ha12 (congrArg Subtype.val (hA1 va1 ha1_1 va2 ha2_1 h1a h2a))
        · intro hfc
          constructor
          · by_contra h; simp only [Bool.not_eq_false] at h
            exact hcb1 (congrArg Subtype.val (hA2 vc hc2 vb1 hb1_2 hfc h))
          · by_contra h; simp only [Bool.not_eq_false] at h
            exact hcb2 (congrArg Subtype.val (hA2 vc hc2 vb2 hb2_2 hfc h))
        · rintro ⟨h1b, h2b⟩
          exact hb12 (congrArg Subtype.val (hA2 vb1 hb1_2 vb2 hb2_2 h1b h2b))
      · rintro ⟨⟨ha_c, ha_pair⟩, ⟨hb_c, hb_pair⟩⟩
        simp only [e, Equiv.coe_fn_mk] at ha_c ha_pair hb_c hb_pair
        constructor
        · rintro ⟨u, hu⟩ hu1 ⟨v, hv⟩ hv1 hfu hfv
          have hu' : u = c ∨ u = a₁ ∨ u = a₂ := by simpa [hS1eq] using hu1
          have hv' : v = c ∨ v = a₁ ∨ v = a₂ := by simpa [hS1eq] using hv1
          apply Subtype.ext
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
          · rfl
          · exact Bool.noConfusion (hfv.symm.trans (ha_c hfu).1)
          · exact Bool.noConfusion (hfv.symm.trans (ha_c hfu).2)
          · exact Bool.noConfusion (hfu.symm.trans (ha_c hfv).1)
          · rfl
          · exact False.elim (ha_pair ⟨hfu, hfv⟩)
          · exact Bool.noConfusion (hfu.symm.trans (ha_c hfv).2)
          · exact False.elim (ha_pair ⟨hfv, hfu⟩)
          · rfl
        · rintro ⟨u, hu⟩ hu2 ⟨v, hv⟩ hv2 hfu hfv
          have hu' : u = c ∨ u = b₁ ∨ u = b₂ := by simpa [hS2eq] using hu2
          have hv' : v = c ∨ v = b₁ ∨ v = b₂ := by simpa [hS2eq] using hv2
          apply Subtype.ext
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
          · rfl
          · exact Bool.noConfusion (hfv.symm.trans (hb_c hfu).1)
          · exact Bool.noConfusion (hfv.symm.trans (hb_c hfu).2)
          · exact Bool.noConfusion (hfu.symm.trans (hb_c hfv).1)
          · rfl
          · exact False.elim (hb_pair ⟨hfu, hfv⟩)
          · exact Bool.noConfusion (hfu.symm.trans (hb_c hfv).2)
          · exact False.elim (hb_pair ⟨hfv, hfu⟩)
          · rfl
    have hw : weight (p : ℝ) f =
        w1 (e f).1 * (w1 (e f).2.1.1 * w1 (e f).2.1.2) * (w1 (e f).2.2.1 * w1 (e f).2.2.2) := by
      unfold weight
      let fV : Fin 5 → ↥(S₁ ∪ S₂)
        | 0 => vc
        | 1 => va1
        | 2 => va2
        | 3 => vb1
        | 4 => vb2
      have hfV_inj : Function.Injective fV := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp only [fV, vc, va1, va2, vb1, vb2, Subtype.mk.injEq] at hij <;>
          first | rfl | exact False.elim (hca1 hij) | exact False.elim (hca1 hij.symm)
                | exact False.elim (hca2 hij) | exact False.elim (hca2 hij.symm)
                | exact False.elim (hcb1 hij) | exact False.elim (hcb1 hij.symm)
                | exact False.elim (hcb2 hij) | exact False.elim (hcb2 hij.symm)
                | exact False.elim (ha12 hij) | exact False.elim (ha12 hij.symm)
                | exact False.elim (ha1b1 hij) | exact False.elim (ha1b1 hij.symm)
                | exact False.elim (ha1b2 hij) | exact False.elim (ha1b2 hij.symm)
                | exact False.elim (ha2b1 hij) | exact False.elim (ha2b1 hij.symm)
                | exact False.elim (ha2b2 hij) | exact False.elim (ha2b2 hij.symm)
                | exact False.elim (hb12 hij) | exact False.elim (hb12 hij.symm)
      have hfV_surj : Function.Surjective fV := by
        rintro ⟨v, hv⟩
        have hv' : v = c ∨ v = a₁ ∨ v = a₂ ∨ v = b₁ ∨ v = b₂ := by simpa [hUeq] using hv
        rcases hv' with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      let eV : Fin 5 ≃ ↥(S₁ ∪ S₂) := Equiv.ofBijective fV ⟨hfV_inj, hfV_surj⟩
      rw [← Fintype.prod_equiv eV (fun i => w1 (f (eV i))) (fun v => w1 (f v)) (fun _ => rfl)]
      rw [Fin.prod_univ_five]
      change w1 (f vc) * w1 (f va1) * w1 (f va2) * w1 (f vb1) * w1 (f vb2) =
        w1 (f vc) * (w1 (f va1) * w1 (f va2)) * (w1 (f vb1) * w1 (f vb2))
      ring
    simp only [Set.mem_ofPred_eq, hiff, hw]
  rw [hsum, Fintype.sum_prod_type]
  have hfactor : ∀ xc : Bool,
      (∑ y : (Bool × Bool) × (Bool × Bool),
        if P5a xc y.1 ∧ P5a xc y.2 then
          w1 xc * (w1 y.1.1 * w1 y.1.2) * (w1 y.2.1 * w1 y.2.2) else 0) =
      w1 xc * (∑ xa : Bool × Bool, if P5a xc xa then w1 xa.1 * w1 xa.2 else 0) *
        (∑ xb : Bool × Bool, if P5a xc xb then w1 xb.1 * w1 xb.2 else 0) := by
    intro xc
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1y : P5a xc y.1 <;> by_cases h2y : P5a xc y.2 <;> simp [h1y, h2y]
    ring
  simp_rw [hfactor]
  simp only [Fintype.sum_bool, Fintype.sum_prod_type, P5a, w1]
  norm_num
  ring

private lemma prob_pair_inter2_le {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (S₁ S₂ : Finset (Fin n)) (h1 : S₁.card = 3) (h2 : S₂.card = 3)
    (hinter : (S₁ ∩ S₂).card = 2) :
    (SimpleGraph.binomialRandom (Fin n) p).real ({G | Good G S₁} ∩ {G | Good G S₂}) ≤
      (1 - 5 * (p : ℝ) ^ 2 + 6 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 4) ^ (n - 4) := by
  classical
  have hcard : (S₁ ∪ S₂).card = 4 := by
    have := Finset.card_union_add_card_inter S₁ S₂
    omega
  have hsub : ({G : SimpleGraph (Fin n) | Good G S₁} ∩ {G | Good G S₂}) ⊆
      {G | ∀ w : ↥((S₁ ∪ S₂)ᶜ), proj (S₁ ∪ S₂) G w ∈
        {f | AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f}} := by
    intro G ⟨hG1, hG2⟩
    exact good_and_good_imp_forall_proj G S₁ S₂ hG1 hG2
  refine (measureReal_mono hsub).trans ?_
  rw [binomialRandom_forall_outside, hcard]
  suffices hval : (Measure.pi (fun _ : ↥(S₁ ∪ S₂) => ber p)).real
      {f | AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f} =
      1 - 5 * (p : ℝ) ^ 2 + 6 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 4 by
    rw [hval]
  rw [pi_ber_real_eq_sum]
  obtain ⟨c₁, c₂, hc12, hcEq⟩ := Finset.card_eq_two.mp hinter
  have hsdiff1 : (S₁ \ S₂).card = 1 := by
    have := Finset.card_sdiff_add_card_inter S₁ S₂
    omega
  have hsdiff2 : (S₂ \ S₁).card = 1 := by
    have := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm] at this; omega
  obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hsdiff1
  obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp hsdiff2
  have hc1_mem : c₁ ∈ S₁ ∩ S₂ := hcEq ▸ by simp
  have hc2_mem : c₂ ∈ S₁ ∩ S₂ := hcEq ▸ by simp
  have hc1_1 : c₁ ∈ S₁ := (Finset.mem_inter.mp hc1_mem).1
  have hc1_2 : c₁ ∈ S₂ := (Finset.mem_inter.mp hc1_mem).2
  have hc2_1 : c₂ ∈ S₁ := (Finset.mem_inter.mp hc2_mem).1
  have hc2_2 : c₂ ∈ S₂ := (Finset.mem_inter.mp hc2_mem).2
  have ha_mem : a ∈ S₁ \ S₂ := haEq ▸ Finset.mem_singleton_self a
  have hb_mem : b ∈ S₂ \ S₁ := hbEq ▸ Finset.mem_singleton_self b
  have ha_1 : a ∈ S₁ := (Finset.mem_sdiff.mp ha_mem).1
  have ha_n2 : a ∉ S₂ := (Finset.mem_sdiff.mp ha_mem).2
  have hb_2 : b ∈ S₂ := (Finset.mem_sdiff.mp hb_mem).1
  have hb_n1 : b ∉ S₁ := (Finset.mem_sdiff.mp hb_mem).2
  have hc1a : c₁ ≠ a := fun h => ha_n2 (h ▸ hc1_2)
  have hc2a : c₂ ≠ a := fun h => ha_n2 (h ▸ hc2_2)
  have hc1b : c₁ ≠ b := fun h => hb_n1 (h ▸ hc1_1)
  have hc2b : c₂ ≠ b := fun h => hb_n1 (h ▸ hc2_1)
  have hab : a ≠ b := fun h => hb_n1 (h ▸ ha_1)
  have hS1eq : S₁ = {c₁, c₂, a} := by
    rw [← Finset.sdiff_union_inter S₁ S₂, haEq, hcEq]; ext x; simp [or_comm]
  have hS2eq : S₂ = {c₁, c₂, b} := by
    rw [← Finset.sdiff_union_inter S₂ S₁, Finset.inter_comm, hbEq, hcEq]
    ext x; simp [or_comm]
  have hUeq : S₁ ∪ S₂ = {c₁, c₂, a, b} := by
    rw [hS1eq, hS2eq]; ext x; simp [or_comm]
  let vc1 : ↥(S₁ ∪ S₂) := ⟨c₁, Finset.mem_union_left _ hc1_1⟩
  let vc2 : ↥(S₁ ∪ S₂) := ⟨c₂, Finset.mem_union_left _ hc2_1⟩
  let va : ↥(S₁ ∪ S₂) := ⟨a, Finset.mem_union_left _ ha_1⟩
  let vb : ↥(S₁ ∪ S₂) := ⟨b, Finset.mem_union_right _ hb_2⟩
  let e : (↥(S₁ ∪ S₂) → Bool) ≃ (Bool × Bool) × (Bool × Bool) :=
    { toFun := fun f => ((f vc1, f vc2), (f va, f vb))
      invFun := fun x v =>
        if v.1 = c₁ then x.1.1 else if v.1 = c₂ then x.1.2 else if v.1 = a then x.2.1 else x.2.2
      left_inv := fun f => by
        funext ⟨v, hv⟩
        have hv' : v = c₁ ∨ v = c₂ ∨ v = a ∨ v = b := by simpa [hUeq] using hv
        rcases hv' with rfl | rfl | rfl | rfl <;>
          simp [vc1, vc2, va, vb, hc12.symm, hc1a.symm, hc1b.symm, hc2a.symm, hc2b.symm, hab.symm]
      right_inv := fun ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ => by
        simp [vc1, vc2, va, vb, hc12.symm, hc1a.symm, hc1b.symm, hc2a.symm, hc2b.symm, hab.symm] }
  let P4 : (Bool × Bool) × (Bool × Bool) → Prop := fun x =>
    ¬ (x.1.1 = true ∧ x.1.2 = true) ∧
    (x.1.1 = true → x.2.1 = false ∧ x.2.2 = false) ∧
    (x.1.2 = true → x.2.1 = false ∧ x.2.2 = false)
  let w1 : Bool → ℝ := fun x => if x then (p : ℝ) else 1 - (p : ℝ)
  have hsum : (∑ f : ↥(S₁ ∪ S₂) → Bool,
        if f ∈ {f | AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f} then weight (p : ℝ) f else 0) =
      ∑ x : (Bool × Bool) × (Bool × Bool),
        if P4 x then (w1 x.1.1 * w1 x.1.2) * (w1 x.2.1 * w1 x.2.2) else 0 := by
    refine Fintype.sum_equiv e _ _ fun f => ?_
    have hiff : (AtMostOneOn S₁ f ∧ AtMostOneOn S₂ f) ↔ P4 (e f) := by
      constructor
      · rintro ⟨hA1, hA2⟩
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨h1c, h2c⟩
          exact hc12 (congrArg Subtype.val (hA1 vc1 hc1_1 vc2 hc2_1 h1c h2c))
        · intro h1c
          constructor
          · by_contra h; simp only [Bool.not_eq_false] at h
            exact hc1a (congrArg Subtype.val (hA1 vc1 hc1_1 va ha_1 h1c h))
          · by_contra h; simp only [Bool.not_eq_false] at h
            exact hc1b (congrArg Subtype.val (hA2 vc1 hc1_2 vb hb_2 h1c h))
        · intro h2c
          constructor
          · by_contra h; simp only [Bool.not_eq_false] at h
            exact hc2a (congrArg Subtype.val (hA1 vc2 hc2_1 va ha_1 h2c h))
          · by_contra h; simp only [Bool.not_eq_false] at h
            exact hc2b (congrArg Subtype.val (hA2 vc2 hc2_2 vb hb_2 h2c h))
      · rintro ⟨hc_pair, hc1_imp, hc2_imp⟩
        simp only [e, Equiv.coe_fn_mk] at hc_pair hc1_imp hc2_imp
        constructor
        · rintro ⟨u, hu⟩ hu1 ⟨v, hv⟩ hv1 hfu hfv
          have hu' : u = c₁ ∨ u = c₂ ∨ u = a := by simpa [hS1eq] using hu1
          have hv' : v = c₁ ∨ v = c₂ ∨ v = a := by simpa [hS1eq] using hv1
          apply Subtype.ext
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
          · rfl
          · exact False.elim (hc_pair ⟨hfu, hfv⟩)
          · exact Bool.noConfusion (hfv.symm.trans (hc1_imp hfu).1)
          · exact False.elim (hc_pair ⟨hfv, hfu⟩)
          · rfl
          · exact Bool.noConfusion (hfv.symm.trans (hc2_imp hfu).1)
          · exact Bool.noConfusion (hfu.symm.trans (hc1_imp hfv).1)
          · exact Bool.noConfusion (hfu.symm.trans (hc2_imp hfv).1)
          · rfl
        · rintro ⟨u, hu⟩ hu2 ⟨v, hv⟩ hv2 hfu hfv
          have hu' : u = c₁ ∨ u = c₂ ∨ u = b := by simpa [hS2eq] using hu2
          have hv' : v = c₁ ∨ v = c₂ ∨ v = b := by simpa [hS2eq] using hv2
          apply Subtype.ext
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
          · rfl
          · exact False.elim (hc_pair ⟨hfu, hfv⟩)
          · exact Bool.noConfusion (hfv.symm.trans (hc1_imp hfu).2)
          · exact False.elim (hc_pair ⟨hfv, hfu⟩)
          · rfl
          · exact Bool.noConfusion (hfv.symm.trans (hc2_imp hfu).2)
          · exact Bool.noConfusion (hfu.symm.trans (hc1_imp hfv).2)
          · exact Bool.noConfusion (hfu.symm.trans (hc2_imp hfv).2)
          · rfl
    have hw : weight (p : ℝ) f =
        (w1 (e f).1.1 * w1 (e f).1.2) * (w1 (e f).2.1 * w1 (e f).2.2) := by
      unfold weight
      let fV : Fin 4 → ↥(S₁ ∪ S₂)
        | 0 => vc1
        | 1 => vc2
        | 2 => va
        | 3 => vb
      have hfV_inj : Function.Injective fV := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp only [fV, vc1, vc2, va, vb, Subtype.mk.injEq] at hij <;>
          first | rfl | exact False.elim (hc12 hij) | exact False.elim (hc12 hij.symm)
                | exact False.elim (hc1a hij) | exact False.elim (hc1a hij.symm)
                | exact False.elim (hc1b hij) | exact False.elim (hc1b hij.symm)
                | exact False.elim (hc2a hij) | exact False.elim (hc2a hij.symm)
                | exact False.elim (hc2b hij) | exact False.elim (hc2b hij.symm)
                | exact False.elim (hab hij) | exact False.elim (hab hij.symm)
      have hfV_surj : Function.Surjective fV := by
        rintro ⟨v, hv⟩
        have hv' : v = c₁ ∨ v = c₂ ∨ v = a ∨ v = b := by simpa [hUeq] using hv
        rcases hv' with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      let eV : Fin 4 ≃ ↥(S₁ ∪ S₂) := Equiv.ofBijective fV ⟨hfV_inj, hfV_surj⟩
      rw [← Fintype.prod_equiv eV (fun i => w1 (f (eV i))) (fun v => w1 (f v)) (fun _ => rfl)]
      rw [Fin.prod_univ_four]
      change w1 (f vc1) * w1 (f vc2) * w1 (f va) * w1 (f vb) =
        (w1 (f vc1) * w1 (f vc2)) * (w1 (f va) * w1 (f vb))
      ring
    simp only [Set.mem_ofPred_eq, hiff, hw]
  rw [hsum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, P4, w1]
  norm_num
  ring

/-! ### Part 5: Counting pairs of 3-subsets by intersection size -/

private lemma card_filter_inter_eq_le {n k : ℕ} (S₁ : Finset (Fin n)) (hS₁ : S₁.card = 3) :
    (((Finset.univ : Finset (Fin n)).powersetCard 3).filter
      (fun S₂ => (S₁ ∩ S₂).card = k)).card ≤
      (3).choose k * n.choose (3 - k) := by
  let B := S₁.powersetCard k ×ˢ (Finset.univ : Finset (Fin n)).powersetCard (3 - k)
  have hcardB : B.card = (3).choose k * n.choose (3 - k) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS₁,
      Finset.card_univ, Fintype.card_fin]
  rw [← hcardB]
  refine Finset.card_le_card_of_injOn (fun S₂ => (S₁ ∩ S₂, S₂ \ S₁)) ?_ ?_
  · intro S₂ hS₂
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS₂
    simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_left, hS₂.2⟩, ⟨Finset.subset_univ _, ?_⟩⟩
    have h := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm] at h
    omega
  · intro X _ Y _ hxy
    simp only [Prod.mk.injEq] at hxy
    calc
      X = (X \ S₁) ∪ (X ∩ S₁) := (Finset.sdiff_union_inter X S₁).symm
      _ = (X \ S₁) ∪ (S₁ ∩ X) := by rw [Finset.inter_comm]
      _ = (Y \ S₁) ∪ (S₁ ∩ Y) := by rw [hxy.1, hxy.2]
      _ = (Y \ S₁) ∪ (Y ∩ S₁) := by rw [Finset.inter_comm]
      _ = Y := Finset.sdiff_union_inter Y S₁

private lemma second_moment_upper {n : ℕ} (p : Set.Icc (0 : ℝ) 1) :
    ∑ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
      ∑ S₂ ∈ ((Finset.univ : Finset (Fin n)).powersetCard 3).erase S₁,
        (SimpleGraph.binomialRandom (Fin n) p).real ({G | Good G S₁} ∩ {G | Good G S₂}) ≤
      ((n.choose 3 : ℝ) ^ 2) * ((1 - 3 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3) ^ 2) ^ (n - 6) +
      (3 * n.choose 3 * n.choose 2 : ℝ) *
        (1 - 6 * (p : ℝ) ^ 2 + 8 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 4) ^ (n - 5) +
      (3 * n * n.choose 3 : ℝ) *
        (1 - 5 * (p : ℝ) ^ 2 + 6 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 4) ^ (n - 4) := by
  let T := (Finset.univ : Finset (Fin n)).powersetCard 3
  let q : ℝ := (p : ℝ)
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let f : Finset (Fin n) → Finset (Fin n) → ℝ := fun S₁ S₂ =>
    μ.real ({G | Good G S₁} ∩ {G | Good G S₂})
  let g0 : ℝ := ((1 - 3 * q ^ 2 + 2 * q ^ 3) ^ 2) ^ (n - 6)
  let g1 : ℝ := (1 - 6 * q ^ 2 + 8 * q ^ 3 - 3 * q ^ 4) ^ (n - 5)
  let g2 : ℝ := (1 - 5 * q ^ 2 + 6 * q ^ 3 - 2 * q ^ 4) ^ (n - 4)
  have hS1_bound : ∀ S₁ ∈ T,
      ∑ S₂ ∈ T.erase S₁, f S₁ S₂ ≤
        (n.choose 3 : ℝ) * g0 + (3 * n.choose 2 : ℝ) * g1 + (3 * n : ℝ) * g2 := by
    intro S₁ hS₁
    have hS₁c : S₁.card = 3 := (Finset.mem_powersetCard.mp hS₁).2
    let A0 := T.filter (fun S₂ => (S₁ ∩ S₂).card = 0)
    let A1 := T.filter (fun S₂ => (S₁ ∩ S₂).card = 1)
    let A2 := T.filter (fun S₂ => (S₁ ∩ S₂).card = 2)
    have hsub : T.erase S₁ ⊆ A0 ∪ A1 ∪ A2 := by
      intro S₂ hS₂
      have hne : S₂ ≠ S₁ := Finset.ne_of_mem_erase hS₂
      have hS₂T : S₂ ∈ T := Finset.mem_of_mem_erase hS₂
      have hS₂c : S₂.card = 3 := (Finset.mem_powersetCard.mp hS₂T).2
      have hle : (S₁ ∩ S₂).card ≤ 3 := hS₁c ▸ Finset.card_le_card Finset.inter_subset_left
      have hne3 : (S₁ ∩ S₂).card ≠ 3 := by
        intro h3
        have heq1 : S₁ ∩ S₂ = S₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub12 : S₁ ⊆ S₂ := heq1 ▸ Finset.inter_subset_right
        exact hne (Finset.eq_of_subset_of_card_le hsub12 (by omega)).symm
      have hcases : (S₁ ∩ S₂).card = 0 ∨ (S₁ ∩ S₂).card = 1 ∨ (S₁ ∩ S₂).card = 2 := by omega
      rcases hcases with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS₂T, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS₂T, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS₂T, h⟩)
    have hnonneg : ∀ S₂, 0 ≤ f S₁ S₂ := fun _ => measureReal_nonneg
    have hdisj01 : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro S₂ h0 h1
      simp only [A0, A1, Finset.mem_filter] at h0 h1
      omega
    have hdisj012 : Disjoint (A0 ∪ A1) A2 := by
      rw [Finset.disjoint_left]
      intro S₂ h01 h2
      simp only [Finset.mem_union, A0, A1, A2, Finset.mem_filter] at h01 h2
      omega
    have hsum_split : ∑ S₂ ∈ T.erase S₁, f S₁ S₂ ≤
        (∑ S₂ ∈ A0, f S₁ S₂) + (∑ S₂ ∈ A1, f S₁ S₂) + (∑ S₂ ∈ A2, f S₁ S₂) := by
      calc
        ∑ S₂ ∈ T.erase S₁, f S₁ S₂ ≤ ∑ S₂ ∈ A0 ∪ A1 ∪ A2, f S₁ S₂ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnonneg _
        _ = (∑ S₂ ∈ A0 ∪ A1, f S₁ S₂) + ∑ S₂ ∈ A2, f S₁ S₂ :=
          Finset.sum_union hdisj012
        _ = (∑ S₂ ∈ A0, f S₁ S₂) + (∑ S₂ ∈ A1, f S₁ S₂) + ∑ S₂ ∈ A2, f S₁ S₂ := by
          rw [Finset.sum_union hdisj01]
    have h0 : ∑ S₂ ∈ A0, f S₁ S₂ ≤ (n.choose 3 : ℝ) * g0 := by
      have hpt : ∀ S₂ ∈ A0, f S₁ S₂ ≤ g0 := by
        intro S₂ hS₂
        simp only [A0, Finset.mem_filter] at hS₂
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp hS₂.2)
        exact prob_pair_disjoint_le p S₁ S₂ hS₁c (Finset.mem_powersetCard.mp hS₂.1).2 hdisj
      have hg0 : 0 ≤ g0 := by positivity
      calc
        ∑ S₂ ∈ A0, f S₁ S₂ ≤ ∑ _S₂ ∈ A0, g0 := Finset.sum_le_sum hpt
        _ = (A0.card : ℝ) * g0 := by simp
        _ ≤ ((3).choose 0 * n.choose 3 : ℕ) * g0 := by
          gcongr
          exact_mod_cast card_filter_inter_eq_le (k := 0) S₁ hS₁c
        _ = (n.choose 3 : ℝ) * g0 := by norm_num
    have h1b : ∑ S₂ ∈ A1, f S₁ S₂ ≤ (3 * n.choose 2 : ℝ) * g1 := by
      have hpt : ∀ S₂ ∈ A1, f S₁ S₂ ≤ g1 := by
        intro S₂ hS₂
        simp only [A1, Finset.mem_filter] at hS₂
        exact prob_pair_inter1_le p S₁ S₂ hS₁c (Finset.mem_powersetCard.mp hS₂.1).2 hS₂.2
      have hpoly1 : 0 ≤ 1 - 6 * q ^ 2 + 8 * q ^ 3 - 3 * q ^ 4 := by
        have hp0 : 0 ≤ q := p.2.1
        have hp1 : q ≤ 1 := p.2.2
        have : 1 - 6 * q ^ 2 + 8 * q ^ 3 - 3 * q ^ 4 = (1 - q) ^ 3 * (1 + 3 * q) := by ring
        rw [this]
        nlinarith [pow_nonneg (sub_nonneg.mpr hp1) 3]
      have hg1 : 0 ≤ g1 := pow_nonneg hpoly1 _
      calc
        ∑ S₂ ∈ A1, f S₁ S₂ ≤ ∑ _S₂ ∈ A1, g1 := Finset.sum_le_sum hpt
        _ = (A1.card : ℝ) * g1 := by simp
        _ ≤ ((3).choose 1 * n.choose 2 : ℕ) * g1 := by
          gcongr
          exact_mod_cast card_filter_inter_eq_le (k := 1) S₁ hS₁c
        _ = (3 * n.choose 2 : ℝ) * g1 := by norm_num
    have h2b : ∑ S₂ ∈ A2, f S₁ S₂ ≤ (3 * n : ℝ) * g2 := by
      have hpt : ∀ S₂ ∈ A2, f S₁ S₂ ≤ g2 := by
        intro S₂ hS₂
        simp only [A2, Finset.mem_filter] at hS₂
        exact prob_pair_inter2_le p S₁ S₂ hS₁c (Finset.mem_powersetCard.mp hS₂.1).2 hS₂.2
      have hpoly2 : 0 ≤ 1 - 5 * q ^ 2 + 6 * q ^ 3 - 2 * q ^ 4 := by
        have hp0 : 0 ≤ q := p.2.1
        have hp1 : q ≤ 1 := p.2.2
        have : 1 - 5 * q ^ 2 + 6 * q ^ 3 - 2 * q ^ 4 = (1 - q) ^ 2 * (1 + 2 * q - 2 * q ^ 2) := by
          ring
        rw [this]
        exact mul_nonneg (sq_nonneg _) (by nlinarith)
      have hg2 : 0 ≤ g2 := pow_nonneg hpoly2 _
      calc
        ∑ S₂ ∈ A2, f S₁ S₂ ≤ ∑ _S₂ ∈ A2, g2 := Finset.sum_le_sum hpt
        _ = (A2.card : ℝ) * g2 := by simp
        _ ≤ ((3).choose 2 * n.choose 1 : ℕ) * g2 := by
          gcongr
          exact_mod_cast card_filter_inter_eq_le (k := 2) S₁ hS₁c
        _ = (3 * n : ℝ) * g2 := by simp [Nat.choose_one_right]
    linarith
  have hTcard : T.card = n.choose 3 := by simp [T]
  calc
    ∑ S₁ ∈ T, ∑ S₂ ∈ T.erase S₁, f S₁ S₂
      ≤ ∑ _S₁ ∈ T, ((n.choose 3 : ℝ) * g0 + (3 * n.choose 2 : ℝ) * g1 + (3 * n : ℝ) * g2) :=
        Finset.sum_le_sum hS1_bound
    _ = (n.choose 3 : ℝ) * ((n.choose 3 : ℝ) * g0 + (3 * n.choose 2 : ℝ) * g1 + (3 * n : ℝ) * g2) := by
        rw [Finset.sum_const, hTcard, nsmul_eq_mul]
    _ = ((n.choose 3 : ℝ) ^ 2) * g0 + (3 * n.choose 3 * n.choose 2 : ℝ) * g1 +
          (3 * n * n.choose 3 : ℝ) * g2 := by ring

/-! ### Part 6: Elementary real bounds and asymptotics -/

private noncomputable def pval (n : ℕ) : ℝ :=
  (OMA.S_mo_239660.edgeProbability n : ℝ)

private lemma pval_nonneg (n : ℕ) : 0 ≤ pval n :=
  (OMA.S_mo_239660.edgeProbability n).2.1

private lemma pval_le_one (n : ℕ) : pval n ≤ 1 :=
  (OMA.S_mo_239660.edgeProbability n).2.2

private lemma pval_sq {n : ℕ} (hn : 1 ≤ n) : pval n ^ 2 = Real.log n / n := by
  unfold pval OMA.S_mo_239660.edgeProbability
  dsimp only
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact Real.sq_sqrt (div_nonneg hlog (Nat.cast_nonneg n))

private lemma mul_pval_sq {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * pval n ^ 2 = Real.log n := by
  rw [pval_sq hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_cancel₀ _ hn0

private lemma exp_neg_sub_le_one_sub {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
  have h1 : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
  have h2 : 1 ≤ (1 - x) * (1 + (x + 2 * x ^ 2)) := by nlinarith
  have h3 : 1 ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

private lemma exp_neg_nat_mul_log {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Real.exp (-(m : ℝ) * Real.log n) = ((n : ℝ) ^ m)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn0]

private lemma pow_sub_upper {n a b d : ℕ} (hn : d ≤ n) (hn1 : 1 ≤ n) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 - (a : ℝ) * pval n ^ 2 + (b : ℝ) * pval n ^ 3) :
    y ^ (n - d) ≤
      ((n : ℝ) ^ a)⁻¹ * Real.exp (((a * d : ℕ) : ℝ) * pval n ^ 2 + (b : ℝ) * n * pval n ^ 3) := by
  have hyexp : y ≤ Real.exp (-(a : ℝ) * pval n ^ 2 + (b : ℝ) * pval n ^ 3) :=
    hy1.trans (by linarith [Real.add_one_le_exp (-(a : ℝ) * pval n ^ 2 + (b : ℝ) * pval n ^ 3)])
  have hpow : y ^ (n - d) ≤
      Real.exp (((n - d : ℕ) : ℝ) * (-(a : ℝ) * pval n ^ 2 + (b : ℝ) * pval n ^ 3)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hy0 hyexp (n - d)
  have hexp_le :
      ((n - d : ℕ) : ℝ) * (-(a : ℝ) * pval n ^ 2 + (b : ℝ) * pval n ^ 3) ≤
      -(a : ℝ) * Real.log n + (((a * d : ℕ) : ℝ) * pval n ^ 2 + (b : ℝ) * n * pval n ^ 3) := by
    rw [Nat.cast_sub hn, Nat.cast_mul]
    have hlog := mul_pval_sq hn1
    have hp3 : 0 ≤ (b : ℝ) * (d : ℝ) * pval n ^ 3 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg d)) (pow_nonneg (pval_nonneg n) 3)
    nlinarith
  calc
    y ^ (n - d) ≤ Real.exp (((n - d : ℕ) : ℝ) * (-(a : ℝ) * pval n ^ 2 + (b : ℝ) * pval n ^ 3)) :=
      hpow
    _ ≤ Real.exp (-(a : ℝ) * Real.log n +
          (((a * d : ℕ) : ℝ) * pval n ^ 2 + (b : ℝ) * n * pval n ^ 3)) :=
      Real.exp_le_exp.mpr hexp_le
    _ = ((n : ℝ) ^ a)⁻¹ *
          Real.exp (((a * d : ℕ) : ℝ) * pval n ^ 2 + (b : ℝ) * n * pval n ^ 3) := by
      rw [Real.exp_add, exp_neg_nat_mul_log hn1 a]

private lemma choose_three_eq (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at h
  have hfac : Nat.factorial 3 = 6 := by decide
  rw [hfac] at h
  rw [← h]; ring

private lemma choose_two_eq (n : ℕ) :
    2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at h
  have hfac : Nat.factorial 2 = 2 := by decide
  rw [hfac] at h
  rw [← h]; ring

private lemma choose_three_le_real (n : ℕ) :
    (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
  have hnat : 6 * n.choose 3 ≤ n ^ 3 := by
    rw [choose_three_eq]
    calc
      n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
      _ = n ^ 3 := by ring
  have hreal : (6 : ℝ) * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hnat
  linarith

private lemma choose_pair1_le_real (n : ℕ) :
    (3 * n.choose 3 * n.choose 2 : ℝ) ≤ (n : ℝ) ^ 5 := by
  have h3 : 6 * n.choose 3 ≤ n ^ 3 := by
    rw [choose_three_eq]
    calc
      n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
      _ = n ^ 3 := by ring
  have h2 : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [choose_two_eq]
    calc
      n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := by ring
  have hnat : 3 * n.choose 3 * n.choose 2 ≤ n ^ 5 := by
    have hmul : (6 * n.choose 3) * (2 * n.choose 2) ≤ n ^ 3 * n ^ 2 := Nat.mul_le_mul h3 h2
    have : 3 * n.choose 3 * n.choose 2 ≤ (6 * n.choose 3) * (2 * n.choose 2) := by
      have : (6 * n.choose 3) * (2 * n.choose 2) = 4 * (3 * n.choose 3 * n.choose 2) := by ring
      omega
    exact this.trans (hmul.trans (by rw [← pow_add]))
  exact_mod_cast hnat

private lemma choose_pair2_le_real (n : ℕ) :
    (3 * n * n.choose 3 : ℝ) ≤ (n : ℝ) ^ 4 := by
  have h3 : 6 * n.choose 3 ≤ n ^ 3 := by
    rw [choose_three_eq]
    calc
      n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
      _ = n ^ 3 := by ring
  have hnat : 3 * n * n.choose 3 ≤ n ^ 4 := by
    have : 3 * n * n.choose 3 ≤ n * (6 * n.choose 3) := by
      have : n * (6 * n.choose 3) = 2 * (3 * n * n.choose 3) := by ring
      omega
    exact this.trans ((Nat.mul_le_mul_left n h3).trans (by rw [← pow_succ']))
  exact_mod_cast hnat

private lemma tendsto_pval_sq : Tendsto (fun n : ℕ => pval n ^ 2) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (pval_sq hn).symm

private lemma tendsto_n_mul_pval_cube :
    Tendsto (fun n : ℕ => (n : ℝ) * pval n ^ 3) atTop (𝓝 0) := by
  have hlog3 : Tendsto (fun n : ℕ => Real.log n ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (Real.log n ^ 3 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto).comp hlog3
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnn : 0 ≤ (n : ℝ) * pval n ^ 3 :=
    mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (pval_nonneg n) 3)
  have hsq : ((n : ℝ) * pval n ^ 3) ^ 2 = Real.log n ^ 3 / (n : ℝ) := by
    calc
      ((n : ℝ) * pval n ^ 3) ^ 2 = (n : ℝ) ^ 2 * (pval n ^ 2) ^ 3 := by ring
      _ = (n : ℝ) ^ 2 * (Real.log n / (n : ℝ)) ^ 3 := by rw [pval_sq hn]
      _ = Real.log n ^ 3 / (n : ℝ) := by field_simp [hn0]
  rw [← hsq, Real.sqrt_sq hnn]

private lemma tendsto_n_mul_pval_four :
    Tendsto (fun n : ℕ => (n : ℝ) * pval n ^ 4) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (pval_nonneg n) 4))
    (fun n => ?_) tendsto_n_mul_pval_cube
  have hp0 : 0 ≤ pval n := pval_nonneg n
  have hp1 : pval n ≤ 1 := pval_le_one n
  have hpow : pval n ^ 4 ≤ pval n ^ 3 := by
    calc
      pval n ^ 4 = pval n ^ 3 * pval n := by ring
      _ ≤ pval n ^ 3 * 1 := mul_le_mul_of_nonneg_left hp1 (pow_nonneg hp0 3)
      _ = pval n ^ 3 := mul_one _
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)

private lemma sentenceProbability_upper_eventually :
    ∀ᶠ n in atTop, OMA.S_mo_239660.sentenceProbability phi n ≤ 1 / 2 := by
  let U : ℕ → ℝ := fun n =>
    (1 / 6 : ℝ) * Real.exp (9 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3)
  have hU_tendsto : Tendsto U atTop (𝓝 (1 / 6)) := by
    have hexp : Tendsto (fun n : ℕ => 9 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3) atTop (𝓝 0) := by
      have h1 := tendsto_pval_sq.const_mul 9
      have h2 := tendsto_n_mul_pval_cube.const_mul 2
      simpa [mul_assoc] using h1.add h2
    have hexp_t : Tendsto (fun n : ℕ => Real.exp (9 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp hexp
    simpa [U] using hexp_t.const_mul (1 / 6 : ℝ)
  have hU_lt : ∀ᶠ n in atTop, U n < 1 / 2 :=
    hU_tendsto.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 3, hU_lt] with n hn3 hUlt
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos (by exact_mod_cast (show 0 < n by omega)) 3
  let T := (Finset.univ : Finset (Fin n)).powersetCard 3
  have hset : {G : SimpleGraph (Fin n) | OMA.S_mo_239660.models phi G} =
      ⋃ S ∈ T, {G : SimpleGraph (Fin n) | Good G S} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact models_phi_iff G
  have hsp : OMA.S_mo_239660.sentenceProbability phi n ≤
      (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) := by
    change (SimpleGraph.binomialRandom (Fin n) (OMA.S_mo_239660.edgeProbability n)).real
      {G | OMA.S_mo_239660.models phi G} ≤ _
    rw [hset]
    calc
      (SimpleGraph.binomialRandom (Fin n) (OMA.S_mo_239660.edgeProbability n)).real
          (⋃ S ∈ T, {G | Good G S})
        ≤ ∑ S ∈ T, (SimpleGraph.binomialRandom (Fin n) (OMA.S_mo_239660.edgeProbability n)).real
            {G | Good G S} := union_bound_real _ T _
      _ = ∑ _S ∈ T, (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          exact prob_good_eq _ S (Finset.mem_powersetCard.mp hS).2
      _ = (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp [T]
  have hy0 : 0 ≤ 1 - 3 * pval n ^ 2 + 2 * pval n ^ 3 := by
    have : 1 - 3 * pval n ^ 2 + 2 * pval n ^ 3 = (1 - pval n) ^ 2 * (1 + 2 * pval n) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg _) (by linarith [pval_nonneg n])
  have hpow := pow_sub_upper (n := n) (a := 3) (b := 2) (d := 3) hn3 hn1 hy0 (by norm_num)
  have hleU : (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) ≤ U n := by
    calc
      (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3)
        ≤ ((n : ℝ) ^ 3 / 6) *
            (((n : ℝ) ^ 3)⁻¹ * Real.exp (9 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3)) := by
          refine mul_le_mul (choose_three_le_real n) ?_ (pow_nonneg hy0 _) (by positivity)
          simpa [Nat.cast_ofNat] using hpow
      _ = U n := by
          dsimp only [U]
          have hne : (n : ℝ) ^ 3 ≠ 0 := ne_of_gt hn0
          field_simp [hne]
  linarith

private lemma sentenceProbability_lower_eventually :
    ∀ᶠ n in atTop, (1 / 10 : ℝ) ≤ OMA.S_mo_239660.sentenceProbability phi n := by
  let L1 : ℕ → ℝ := fun n =>
    (1 / 6 : ℝ) * (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * Real.exp (-18 * (n : ℝ) * pval n ^ 4)
  let B0 : ℕ → ℝ := fun n =>
    (1 / 36 : ℝ) * (Real.exp (18 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3)) ^ 2
  let B1 : ℕ → ℝ := fun n =>
    ((n : ℝ))⁻¹ * Real.exp (30 * pval n ^ 2 + 8 * (n : ℝ) * pval n ^ 3)
  let B2 : ℕ → ℝ := fun n =>
    ((n : ℝ))⁻¹ * Real.exp (20 * pval n ^ 2 + 6 * (n : ℝ) * pval n ^ 3)
  let L : ℕ → ℝ := fun n => L1 n - (1 / 2 : ℝ) * (B0 n + B1 n + B2 n)
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hL1 : Tendsto L1 atTop (𝓝 (1 / 6)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa [one_div] using tendsto_const_nhds.sub hinv
    have h2 : Tendsto (fun n : ℕ => 1 - 2 / (n : ℝ)) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul 2
      simpa using tendsto_const_nhds.sub this
    have h3 : Tendsto (fun n : ℕ => Real.exp (-18 * (n : ℝ) * pval n ^ 4)) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ => -18 * (n : ℝ) * pval n ^ 4) atTop (𝓝 0) := by
        simpa [mul_assoc] using tendsto_n_mul_pval_four.const_mul (-18 : ℝ)
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp harg
    simpa [L1] using ((tendsto_const_nhds (x := (1 / 6 : ℝ)).mul h1).mul h2).mul h3
  have hB0 : Tendsto B0 atTop (𝓝 (1 / 36)) := by
    have harg : Tendsto (fun n : ℕ => 18 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3) atTop (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_pval_sq.const_mul 18).add (tendsto_n_mul_pval_cube.const_mul 2)
    have hexp : Tendsto (fun n : ℕ => Real.exp (18 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp harg
    simpa [B0] using ((hexp.pow 2).const_mul (1 / 36 : ℝ))
  have hB1 : Tendsto B1 atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => 30 * pval n ^ 2 + 8 * (n : ℝ) * pval n ^ 3) atTop (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_pval_sq.const_mul 30).add (tendsto_n_mul_pval_cube.const_mul 8)
    have hexp : Tendsto (fun n : ℕ => Real.exp (30 * pval n ^ 2 + 8 * (n : ℝ) * pval n ^ 3))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp harg
    simpa [B1] using hinv.mul hexp
  have hB2 : Tendsto B2 atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => 20 * pval n ^ 2 + 6 * (n : ℝ) * pval n ^ 3) atTop (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_pval_sq.const_mul 20).add (tendsto_n_mul_pval_cube.const_mul 6)
    have hexp : Tendsto (fun n : ℕ => Real.exp (20 * pval n ^ 2 + 6 * (n : ℝ) * pval n ^ 3))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp harg
    simpa [B2] using hinv.mul hexp
  have hL : Tendsto L atTop (𝓝 (11 / 72)) := by
    have h := hL1.sub (((hB0.add hB1).add hB2).const_mul (1 / 2 : ℝ))
    have hval : (1 / 6 : ℝ) - 1 / 2 * (1 / 36 + 0 + 0) = 11 / 72 := by norm_num
    rwa [hval] at h
  have hL_gt : ∀ᶠ n in atTop, (1 / 10 : ℝ) < L n :=
    hL.eventually (Ioi_mem_nhds (by norm_num))
  have hp2_small : ∀ᶠ n in atTop, 3 * pval n ^ 2 ≤ 1 / 2 := by
    have h3 : Tendsto (fun n : ℕ => 3 * pval n ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_pval_sq.const_mul 3
    filter_upwards [h3.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    exact le_of_lt hn
  filter_upwards [eventually_ge_atTop 6, hL_gt, hp2_small] with n hn6 hLgt h3p
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let T := (Finset.univ : Finset (Fin n)).powersetCard 3
  have hset : {G : SimpleGraph (Fin n) | OMA.S_mo_239660.models phi G} =
      ⋃ S ∈ T, {G : SimpleGraph (Fin n) | Good G S} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact models_phi_iff G
  have hbonf :
      (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) -
      (1 / 2 : ℝ) * (
        ((n.choose 3 : ℝ) ^ 2) * ((1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ 2) ^ (n - 6) +
        (3 * n.choose 3 * n.choose 2 : ℝ) *
          (1 - 6 * pval n ^ 2 + 8 * pval n ^ 3 - 3 * pval n ^ 4) ^ (n - 5) +
        (3 * n * n.choose 3 : ℝ) *
          (1 - 5 * pval n ^ 2 + 6 * pval n ^ 3 - 2 * pval n ^ 4) ^ (n - 4)) ≤
      OMA.S_mo_239660.sentenceProbability phi n := by
    change _ ≤ (SimpleGraph.binomialRandom (Fin n) (OMA.S_mo_239660.edgeProbability n)).real
      {G | OMA.S_mo_239660.models phi G}
    rw [hset]
    have hb := bonferroni_real
      (SimpleGraph.binomialRandom (Fin n) (OMA.S_mo_239660.edgeProbability n)) T
      (fun S => {G | Good G S})
    have h1m : ∑ S ∈ T, (SimpleGraph.binomialRandom (Fin n) (OMA.S_mo_239660.edgeProbability n)).real
        {G | Good G S} =
        (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) := by
      calc
        ∑ S ∈ T, (SimpleGraph.binomialRandom (Fin n) (OMA.S_mo_239660.edgeProbability n)).real
            {G | Good G S}
          = ∑ _S ∈ T, (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              exact prob_good_eq _ S (Finset.mem_powersetCard.mp hS).2
        _ = (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]; simp [T]
    have h2m : ∑ S₁ ∈ T, ∑ S₂ ∈ T.erase S₁,
        (SimpleGraph.binomialRandom (Fin n) (OMA.S_mo_239660.edgeProbability n)).real
          ({G | Good G S₁} ∩ {G | Good G S₂}) ≤
        ((n.choose 3 : ℝ) ^ 2) * ((1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ 2) ^ (n - 6) +
        (3 * n.choose 3 * n.choose 2 : ℝ) *
          (1 - 6 * pval n ^ 2 + 8 * pval n ^ 3 - 3 * pval n ^ 4) ^ (n - 5) +
        (3 * n * n.choose 3 : ℝ) *
          (1 - 5 * pval n ^ 2 + 6 * pval n ^ 3 - 2 * pval n ^ 4) ^ (n - 4) :=
      second_moment_upper (n := n) (OMA.S_mo_239660.edgeProbability n)
    linarith
  have hL1_le : L1 n ≤ (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) := by
    have hbase : Real.exp (-(3 * pval n ^ 2 + 2 * (3 * pval n ^ 2) ^ 2)) ≤ 1 - 3 * pval n ^ 2 :=
      exp_neg_sub_le_one_sub h3p
    have hbase2 : 1 - 3 * pval n ^ 2 ≤ 1 - 3 * pval n ^ 2 + 2 * pval n ^ 3 := by
      linarith [pow_nonneg (pval_nonneg n) 3]
    have hle1 : 1 - 3 * pval n ^ 2 ≤ 1 := by linarith [sq_nonneg (pval n)]
    have hnn1 : 0 ≤ 1 - 3 * pval n ^ 2 := by linarith
    have hpow_ge :
        ((n : ℝ) ^ 3)⁻¹ * Real.exp (-18 * (n : ℝ) * pval n ^ 4) ≤
        (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) := by
      have hexp_eq :
          ((n : ℝ) ^ 3)⁻¹ * Real.exp (-18 * (n : ℝ) * pval n ^ 4) =
          (Real.exp (-(3 * pval n ^ 2 + 2 * (3 * pval n ^ 2) ^ 2))) ^ n := by
        rw [← Real.exp_nat_mul, ← exp_neg_nat_mul_log hn1 3, ← Real.exp_add]
        congr 1
        have hlog := mul_pval_sq hn1
        rw [Nat.cast_ofNat, ← hlog]
        ring
      rw [hexp_eq]
      calc
        (Real.exp (-(3 * pval n ^ 2 + 2 * (3 * pval n ^ 2) ^ 2))) ^ n
          ≤ (1 - 3 * pval n ^ 2) ^ n := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase n
        _ ≤ (1 - 3 * pval n ^ 2) ^ (n - 3) := pow_le_pow_of_le_one hnn1 hle1 (Nat.sub_le n 3)
        _ ≤ (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) :=
          pow_le_pow_left₀ hnn1 hbase2 (n - 3)
    have hchoose_eq :
        (n.choose 3 : ℝ) * ((n : ℝ) ^ 3)⁻¹ =
        (1 / 6 : ℝ) * (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) := by
      have hc : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        have hnat := choose_three_eq n
        have hreal : (6 * n.choose 3 : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_sub (by omega : 2 ≤ n)] at hreal
        simpa using hreal
      field_simp [hn_ne]
      linarith
    calc
      L1 n = ((n.choose 3 : ℝ) * ((n : ℝ) ^ 3)⁻¹) * Real.exp (-18 * (n : ℝ) * pval n ^ 4) := by
        dsimp only [L1]; rw [hchoose_eq]
      _ = (n.choose 3 : ℝ) * (((n : ℝ) ^ 3)⁻¹ * Real.exp (-18 * (n : ℝ) * pval n ^ 4)) := by ring
      _ ≤ (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 3) :=
        mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
  have hB0_ge :
      ((n.choose 3 : ℝ) ^ 2) * ((1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ 2) ^ (n - 6) ≤ B0 n := by
    have hy0 : 0 ≤ 1 - 3 * pval n ^ 2 + 2 * pval n ^ 3 := by
      have : 1 - 3 * pval n ^ 2 + 2 * pval n ^ 3 = (1 - pval n) ^ 2 * (1 + 2 * pval n) := by ring
      rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith [pval_nonneg n])
    have hpow := pow_sub_upper (n := n) (a := 3) (b := 2) (d := 6) hn6 hn1 hy0
      (by norm_num)
    have hsingle : (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 6) ≤
        (1 / 6 : ℝ) * Real.exp (18 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3) := by
      calc
        (n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 6)
          ≤ ((n : ℝ) ^ 3 / 6) *
              (((n : ℝ) ^ 3)⁻¹ * Real.exp (18 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3)) := by
            refine mul_le_mul (choose_three_le_real n) ?_ (pow_nonneg hy0 _) (by positivity)
            simpa [Nat.cast_ofNat] using hpow
        _ = (1 / 6 : ℝ) * Real.exp (18 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3) := by
            field_simp [hn_ne]
    have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0 _)) hsingle 2
    have hrew : ((n.choose 3 : ℝ) * (1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ (n - 6)) ^ 2 =
        (n.choose 3 : ℝ) ^ 2 * ((1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ 2) ^ (n - 6) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (n - 6)]
    rw [hrew] at hsq
    calc
      (n.choose 3 : ℝ) ^ 2 * ((1 - 3 * pval n ^ 2 + 2 * pval n ^ 3) ^ 2) ^ (n - 6)
        ≤ ((1 / 6 : ℝ) * Real.exp (18 * pval n ^ 2 + 2 * (n : ℝ) * pval n ^ 3)) ^ 2 := hsq
      _ = B0 n := by dsimp only [B0]; ring
  have hB1_ge :
      (3 * n.choose 3 * n.choose 2 : ℝ) *
        (1 - 6 * pval n ^ 2 + 8 * pval n ^ 3 - 3 * pval n ^ 4) ^ (n - 5) ≤ B1 n := by
    have hy0 : 0 ≤ 1 - 6 * pval n ^ 2 + 8 * pval n ^ 3 - 3 * pval n ^ 4 := by
      have : 1 - 6 * pval n ^ 2 + 8 * pval n ^ 3 - 3 * pval n ^ 4 =
          (1 - pval n) ^ 3 * (1 + 3 * pval n) := by ring
      rw [this]
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (pval_le_one n)) 3)
        (by linarith [pval_nonneg n])
    have hy1 : 1 - 6 * pval n ^ 2 + 8 * pval n ^ 3 - 3 * pval n ^ 4 ≤
        1 - (6 : ℕ) * pval n ^ 2 + (8 : ℕ) * pval n ^ 3 := by
      norm_num
      linarith [pow_nonneg (pval_nonneg n) 4]
    have hpow := pow_sub_upper (n := n) (a := 6) (b := 8) (d := 5) hn5 hn1 hy0 hy1
    calc
      (3 * n.choose 3 * n.choose 2 : ℝ) *
          (1 - 6 * pval n ^ 2 + 8 * pval n ^ 3 - 3 * pval n ^ 4) ^ (n - 5)
        ≤ (n : ℝ) ^ 5 *
            (((n : ℝ) ^ 6)⁻¹ * Real.exp (30 * pval n ^ 2 + 8 * (n : ℝ) * pval n ^ 3)) := by
          refine mul_le_mul (choose_pair1_le_real n) ?_ (pow_nonneg hy0 _) (by positivity)
          simpa [Nat.cast_ofNat] using hpow
      _ = B1 n := by
          dsimp only [B1]
          field_simp [hn_ne]
  have hB2_ge :
      (3 * n * n.choose 3 : ℝ) *
        (1 - 5 * pval n ^ 2 + 6 * pval n ^ 3 - 2 * pval n ^ 4) ^ (n - 4) ≤ B2 n := by
    have hy0 : 0 ≤ 1 - 5 * pval n ^ 2 + 6 * pval n ^ 3 - 2 * pval n ^ 4 := by
      have : 1 - 5 * pval n ^ 2 + 6 * pval n ^ 3 - 2 * pval n ^ 4 =
          (1 - pval n) ^ 2 * (1 + 2 * pval n - 2 * pval n ^ 2) := by ring
      rw [this]
      have hp0 : 0 ≤ pval n := pval_nonneg n
      have hp1 : pval n ≤ 1 := pval_le_one n
      exact mul_nonneg (sq_nonneg _) (by nlinarith)
    have hy1 : 1 - 5 * pval n ^ 2 + 6 * pval n ^ 3 - 2 * pval n ^ 4 ≤
        1 - (5 : ℕ) * pval n ^ 2 + (6 : ℕ) * pval n ^ 3 := by
      norm_num
      linarith [pow_nonneg (pval_nonneg n) 4]
    have hpow := pow_sub_upper (n := n) (a := 5) (b := 6) (d := 4) hn4 hn1 hy0 hy1
    calc
      (3 * n * n.choose 3 : ℝ) *
          (1 - 5 * pval n ^ 2 + 6 * pval n ^ 3 - 2 * pval n ^ 4) ^ (n - 4)
        ≤ (n : ℝ) ^ 4 *
            (((n : ℝ) ^ 5)⁻¹ * Real.exp (20 * pval n ^ 2 + 6 * (n : ℝ) * pval n ^ 3)) := by
          refine mul_le_mul (choose_pair2_le_real n) ?_ (pow_nonneg hy0 _) (by positivity)
          simpa [Nat.cast_ofNat] using hpow
      _ = B2 n := by
          dsimp only [B2]
          field_simp [hn_ne]
  have hL_le : L n ≤ OMA.S_mo_239660.sentenceProbability phi n := by
    dsimp only [L]
    linarith
  linarith

end MO239660Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239660.main) := by
  intro hmain
  rcases hmain MO239660Disproof.phi with h0 | h1
  · have hge : (1 / 10 : ℝ) ≤ 0 :=
      ge_of_tendsto h0 MO239660Disproof.sentenceProbability_lower_eventually
    norm_num at hge
  · have hle : (1 : ℝ) ≤ 1 / 2 :=
      le_of_tendsto h1 MO239660Disproof.sentenceProbability_upper_eventually
    norm_num at hle
