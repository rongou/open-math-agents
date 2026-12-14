import OMAStatements.S_arxiv_2106_08674
namespace OMA.R_arxiv_2106_08674_R1
open OMA.S_arxiv_2106_08674 SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Classical

/-- The lower half of the complete-fibre theorem of Falgas-Ravry and
Pfenninger, specialized to fibre orders 2^n. -/
def H1 : Prop :=
  let line := SimpleGraph.fromRel (fun i j : ℤ => j = i + 1)
  ∀ a : ℝ, a < 4 - 2 * Real.sqrt 3 → ∀ᶠ n : ℕ in atTop,
    a < criticalProbability ((line □ line) □ (⊤ : SimpleGraph (Fin n → Bool)))

/-- A single high-density one-independent percolation bound on the square lattice. -/
def H2 : Prop :=
  let line := SimpleGraph.fromRel (fun i j : ℤ => j = i + 1)
  let L := line □ line
  ∃ q : ℝ, q < 1 ∧ ∀ μ : Measure (Configuration L), IsProbabilityMeasure μ →
    oneIndependent L μ → (∀ e : L.edgeSet, q ≤ (μ {ω | ω e = true}).toReal) →
    ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph L ω).Reachable v w}.Infinite

/-- Finite two-fibre test. On Q_(n+1), one component should cover a strict
majority of both halves with probability tending uniformly to one. -/
def H3 : Prop :=
  ∀ p : ℝ, 4 - 2 * Real.sqrt 3 < p → p < 1 → ∀ q : ℝ, q < 1 →
    ∀ᶠ n : ℕ in atTop,
      let Q := SimpleGraph.fromRel (fun x y : Fin n → Bool => hammingDist x y = 1)
      let D := (⊤ : SimpleGraph Bool) □ Q
      ∀ μ : Measure (Configuration D), IsProbabilityMeasure μ →
        oneIndependent D μ → (∀ e : D.edgeSet, p ≤ (μ {ω | ω e = true}).toReal) →
        q ≤ (μ {ω | ∃ v, ∀ b : Bool, Nat.card (Fin n → Bool) <
          2 * {w | (openGraph D ω).Reachable v (b,w)}.ncard}).toReal

section
variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

theorem prob_map {μ : Measure (Configuration G)} [IsProbabilityMeasure μ]
    {F : Configuration G → Configuration H} (mf : Measurable F) :
    IsProbabilityMeasure (μ.map F) := by
  constructor
  rw [Measure.map_apply mf MeasurableSet.univ,preimage_univ,measure_univ]

/-- Local observables using disjoint vertex supports preserve one-independence. -/
theorem local_map {μ : Measure (Configuration G)} (ind : oneIndependent G μ)
    {I : Type} (j : H.edgeSet → I → G.edgeSet)
    (sep : ∀ a b : H.edgeSet, (∀ w : W, w ∈ (a : Sym2 W) → w ∉ (b : Sym2 W)) →
      ∀ i l : I, ∀ v : V, v ∈ (j a i : Sym2 V) → v ∉ (j b l : Sym2 V))
    (P : (I → Bool) → Bool) (mp : Measurable P) :
    oneIndependent H (μ.map (fun ω a => P (fun i => ω (j a i)))) := by
  let F : Configuration G → Configuration H := fun ω a => P (fun i => ω (j a i))
  have mf : Measurable F := measurable_pi_lambda _ fun a =>
    mp.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (j a i))
  let D := fun A : Set H.edgeSet => {e : G.edgeSet | ∃ a : A, ∃ i, j a.val i = e}
  let R := fun A : Set H.edgeSet => fun (ω : Configuration H) (a : A) => ω a.val
  have mr (A : Set H.edgeSet) : Measurable (R A) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply a.val
  let T := fun A : Set H.edgeSet => fun (z : D A → Bool) (a : A) =>
    P (fun i => z ⟨j a.val i,a,i,rfl⟩)
  have mt (A : Set H.edgeSet) : Measurable (T A) :=
    measurable_pi_lambda _ fun a => mp.comp
      (measurable_pi_lambda _ fun i => measurable_pi_apply (⟨j a.val i,a,i,rfl⟩ : D A))
  intro A B disj
  have h := ind (D A) (D B) (by
    rintro _ ⟨a,i,rfl⟩ _ ⟨b,l,rfl⟩
    exact sep a b (disj a a.property b b.property) i l)
  have hi := h.comp (mt A) (mt B)
  change IndepFun (R A) (R B) (μ.map F)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro C E mc me
  rw [Measure.map_apply mf (((mr A) mc).inter ((mr B) me)),
    Measure.map_apply mf ((mr A) mc),Measure.map_apply mf ((mr B) me)]
  exact hi.measure_inter_preimage_eq_mul C E mc me

theorem restrict_ind {μ : Measure (Configuration G)} (ind : oneIndependent G μ)
    (f : H →g G) (inj : Function.Injective f) :
    oneIndependent H (μ.map (fun ω a => ω (f.mapEdgeSet a))) := by
  apply local_map (I := Unit) ind (fun a _ => f.mapEdgeSet a) _ (fun z => z ()) (measurable_pi_apply ())
  intro a b disj _ _ v h1 h2
  obtain ⟨x,hx,ex⟩ := Sym2.mem_map.mp h1
  obtain ⟨y,hy,ey⟩ := Sym2.mem_map.mp h2
  exact disj x hx ((inj (ex.trans ey.symm)).symm ▸ hy)

theorem coords (f : H →g G) :
    Measurable (fun (ω : Configuration G) (a : H.edgeSet) => ω (f.mapEdgeSet a)) :=
  measurable_pi_lambda _ fun a => measurable_pi_apply (f.mapEdgeSet a)

theorem marginals {μ : Measure (Configuration G)} {p : ℝ}
    (m : ∀ e : G.edgeSet, p ≤ (μ {ω | ω e = true}).toReal) (f : H →g G) :
    ∀ e : H.edgeSet,
      p ≤ ((μ.map (fun ω a => ω (f.mapEdgeSet a))) {ω | ω e = true}).toReal := by
  intro e
  have h : MeasurableSet {ω : Configuration H | ω e = true} :=
    (show Measurable (fun ω : Configuration H => ω e) from measurable_pi_apply e) (measurableSet_singleton true)
  rw [Measure.map_apply (coords f) h]
  exact m _

theorem pullReach (f : H →g G) (ω : Configuration G) {x y : W}
    (h : (openGraph H (fun a => ω (f.mapEdgeSet a))).Reachable x y) :
    (openGraph G ω).Reachable (f x) (f y) := by
  let g : openGraph H (fun a => ω (f.mapEdgeSet a)) →g openGraph G ω :=
    ⟨f,by
      intro i j hij
      obtain ⟨⟨a,ha,eq⟩,_⟩ := (fromEdgeSet_adj _).mp hij
      have z : H.Adj i j := (H.mem_edgeSet).mp (eq ▸ a.property)
      exact (fromEdgeSet_adj _).mpr ⟨⟨f.mapEdgeSet a,ha,congrArg (Sym2.map f) eq⟩,
        (f.map_adj z).ne⟩⟩
  exact h.map g

theorem monotone_host (f : H →g G) (inj : Function.Injective f)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (per : ∀ μ : Measure (Configuration H), IsProbabilityMeasure μ →
      oneIndependent H μ → (∀ e : H.edgeSet, p ≤ (μ {ω | ω e = true}).toReal) →
      ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph H ω).Reachable v w}.Infinite) :
    criticalProbability G ≤ p := by
  apply csInf_le
  · exact ⟨0,fun _ h => h.1.1⟩
  refine ⟨hp,?_⟩
  intro μ hμ ind m
  have hh := per _ (prob_map (μ := μ) (coords f)) (restrict_ind ind f inj) (marginals m f)
  filter_upwards [ae_of_ae_map (coords f).aemeasurable hh] with ω h
  obtain ⟨x,hx⟩ := h
  refine ⟨f x,(hx.image inj.injOn).mono ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact pullReach f ω hy

theorem endpoints (e : H.edgeSet) :
    ∃ a : Bool → W, Function.Injective a ∧
      (∀ w : W, w ∈ (e : Sym2 W) ↔ ∃ b, a b = w) ∧ H.Adj (a false) (a true) := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := H.mem_edgeSet.mp he
    refine ⟨fun b => if b then y else x,?_,?_,h⟩
    · intro i j a
      cases i <;> cases j <;> simp [h.ne,h.ne.symm] at *
    · intro w
      simp [Sym2.mem_iff,eq_comm]

theorem lift_edge (e : H.edgeSet) (K : SimpleGraph U) :
    ∃ f : ((⊤ : SimpleGraph Bool) □ K) →g (H □ K), Function.Injective f ∧
      (∀ z, (f z).1 ∈ (e : Sym2 W)) ∧
      ∀ w ∈ (e : Sym2 W), ∃ b : Bool, ∀ u, f (b,u) = (w,u) := by
  obtain ⟨a,inj,mem,h⟩ := endpoints e
  let f : ((⊤ : SimpleGraph Bool) □ K) →g (H □ K) :=
    ⟨fun z => (a z.1,z.2),by
      rintro ⟨i,u⟩ ⟨j,v⟩ (⟨hij,hu⟩|⟨hu,hij⟩)
      · refine Or.inl ⟨?_,hu⟩
        change H.Adj (a i) (a j)
        have ne : i ≠ j := hij
        cases i <;> cases j <;> first | exact h | exact h.symm | exact (ne rfl).elim
      · exact Or.inr ⟨hu,congrArg a hij⟩⟩
  refine ⟨f,?_,fun z => (mem _).mpr ⟨z.1,rfl⟩,?_⟩
  · intro x y he
    exact Prod.ext (inj (congrArg Prod.fst he)) (congrArg (@Prod.snd W U) he)
  · intro w hw
    obtain ⟨b,rfl⟩ := (mem w).mp hw
    exact ⟨b,fun _ => rfl⟩

theorem majority_lift [Finite U] (A : SimpleGraph W) (B : SimpleGraph (W × U))
    (good : ∀ x y, A.Adj x y → ∃ z,
      Nat.card U < 2 * {u | B.Reachable z (x,u)}.ncard ∧
      Nat.card U < 2 * {u | B.Reachable z (y,u)}.ncard)
    (inf : ∃ v, {w | A.Reachable v w}.Infinite) :
    ∃ z, {w | B.Reachable z w}.Infinite := by
  obtain ⟨v,hv⟩ := inf
  obtain ⟨w,hw,ne⟩ : ∃ w, A.Reachable v w ∧ v ≠ w := by
    by_contra! h
    exact hv ((finite_singleton v).subset (fun x hx => (h x hx).symm))
  obtain ⟨t,ht⟩ := hw.nonempty_neighborSet_left ne
  obtain ⟨z,hz,_⟩ := good v t ht
  let R := fun z : W × U => fun x : W => {u | B.Reachable z (x,u)}
  let P := fun x => Nat.card U < 2 * (R z x).ncard
  have step (x y : W) (h : A.Adj x y) (px : P x) : P y := by
    obtain ⟨z',hx,hy⟩ := good x y h
    have meet : ¬ Disjoint (R z x) (R z' x) := by
      intro dis
      have c := Set.ncard_le_card (R z x ∪ R z' x)
      rw [Set.ncard_union_eq dis] at c
      change Nat.card U < 2 * (R z' x).ncard at hx
      unfold P at px
      omega
    obtain ⟨u,hu,hu'⟩ := Set.not_disjoint_iff.mp meet
    have reach : B.Reachable z z' := Reachable.trans hu (Reachable.symm hu')
    have sub : R z' y ⊆ R z y := fun _ h => reach.trans h
    exact lt_of_lt_of_le hy (Nat.mul_le_mul_left _ (ncard_le_ncard sub))
  have travel (x y) (walk : A.Walk x y) : P x → P y := by
    induction walk with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (step _ _ h hx)
  refine ⟨z,?_⟩
  intro fin
  apply hv
  apply (fin.image Prod.fst).subset
  intro x hx
  have hx' : A.Reachable v x := hx
  have big : P x := hx'.elim (fun walk => travel _ _ walk hz)
  have ex : (R z x).Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    simp [P,he] at big
  obtain ⟨u,hu⟩ := ex
  exact ⟨(x,u),hu,rfl⟩

theorem block_lift [Finite U] (K : SimpleGraph U)
    (F : H.edgeSet → ((⊤ : SimpleGraph Bool) □ K) →g (H □ K))
    (cover : ∀ e : H.edgeSet, ∀ w ∈ (e : Sym2 W), ∃ b : Bool, ∀ u, F e (b,u) = (w,u))
    (ω : Configuration (H □ K)) (η : Configuration H)
    (good : ∀ e : H.edgeSet, η e = true →
      ∃ v, ∀ b : Bool, Nat.card U < 2 *
        {u | (openGraph ((⊤ : SimpleGraph Bool) □ K)
          (fun i => ω ((F e).mapEdgeSet i))).Reachable v (b,u)}.ncard)
    (inf : ∃ x, {y | (openGraph H η).Reachable x y}.Infinite) :
    ∃ x, {y | (openGraph (H □ K) ω).Reachable x y}.Infinite := by
  refine majority_lift (openGraph H η) _ ?_ inf
  intro x y h
  obtain ⟨⟨e,he,eq⟩,_⟩ := (fromEdgeSet_adj _).mp h
  obtain ⟨v,hv⟩ := good e he
  have hmaj (w : W) (hw : w ∈ (e : Sym2 W)) :
      Nat.card U < 2 * {u | (openGraph (H □ K) ω).Reachable (F e v) (w,u)}.ncard := by
    obtain ⟨b,hb⟩ := cover e w hw
    refine lt_of_lt_of_le (hv b) (Nat.mul_le_mul_left _ (ncard_le_ncard ?_))
    intro u hu
    change (openGraph (H □ K) ω).Reachable (F e v) (w,u)
    rw [← hb u]
    exact pullReach (F e) ω hu
  exact ⟨F e v,hmaj x (by rw [eq];simp),hmaj y (by rw [eq];simp)⟩

set_option maxHeartbeats 800000 in
theorem transfer [Finite U] (K : SimpleGraph U) (p q : ℝ)
    (base : ∀ μ : Measure (Configuration H), IsProbabilityMeasure μ →
      oneIndependent H μ → (∀ e : H.edgeSet, q ≤ (μ {ω | ω e = true}).toReal) →
      ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph H ω).Reachable v w}.Infinite)
    (test : let D := (⊤ : SimpleGraph Bool) □ K
            ∀ μ : Measure (Configuration D), IsProbabilityMeasure μ →
              oneIndependent D μ → (∀ e : D.edgeSet, p ≤ (μ {ω | ω e = true}).toReal) →
              q ≤ (μ {ω | ∃ v, ∀ b : Bool, Nat.card U <
                2 * {w | (openGraph D ω).Reachable v (b,w)}.ncard}).toReal) :
    ∀ μ : Measure (Configuration (H □ K)), IsProbabilityMeasure μ →
      oneIndependent (H □ K) μ →
      (∀ e : (H □ K).edgeSet, p ≤ (μ {ω | ω e = true}).toReal) →
      ∀ᵐ ω ∂μ, ∃ v, {w | (openGraph (H □ K) ω).Reachable v w}.Infinite := by
  intro μ inst ind m
  let D := (⊤ : SimpleGraph Bool) □ K
  choose F hinj supp cover using fun e : H.edgeSet => lift_edge e K
  let P := fun η : Configuration D => ∃ v, ∀ b : Bool,
    Nat.card U < 2 * {w | (openGraph D η).Reachable v (b,w)}.ncard
  let mark := fun η => decide (P η)
  have mm : Measurable mark := measurable_of_countable _
  let Y : Configuration (H □ K) → Configuration H :=
    fun ω e => mark (fun i => ω ((F e).mapEdgeSet i))
  have my : Measurable Y := measurable_pi_lambda _ fun e => mm.comp (coords (F e))
  have law : oneIndependent H (μ.map Y) := by
    refine local_map ind (fun e => (F e).mapEdgeSet) ?_ mark mm
    intro a b dis i l z hz hz'
    obtain ⟨x,_,ex⟩ := Sym2.mem_map.mp hz
    obtain ⟨y,_,ey⟩ := Sym2.mem_map.mp hz'
    exact dis z.1 (ex ▸ supp a x) (ey ▸ supp b y)
  have marg (e : H.edgeSet) : q ≤ ((μ.map Y) {η | η e = true}).toReal := by
    have h := test _ (prob_map (μ := μ) (coords (F e)))
      (restrict_ind ind (F e) (hinj e)) (marginals m (F e))
    have me : MeasurableSet {η : Configuration H | η e = true} :=
      (show Measurable (fun η : Configuration H => η e) from measurable_pi_apply e)
        (measurableSet_singleton true)
    have mp : MeasurableSet {η | P η} := Set.Countable.measurableSet (to_countable _)
    change q ≤ ((μ.map (fun ω i => ω ((F e).mapEdgeSet i))) {η | P η}).toReal at h
    rw [Measure.map_apply (coords (F e)) mp] at h
    rw [Measure.map_apply my me]
    simp only [preimage_ofPred_eq,Y,mark,decide_eq_true_eq]
    exact h
  have ae := base _ (prob_map (μ := μ) my) law marg
  filter_upwards [ae_of_ae_map my.aemeasurable ae] with ω h
  exact block_lift K F cover ω (Y ω) (fun _ he => of_decide_eq_true he) h
end

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2106_08674.main := by
  intro lower high finiteTest
  let L := SimpleGraph.fromRel (fun i j : ℤ => j = i + 1)
  let A := L □ L
  let Q := fun n : ℕ => SimpleGraph.fromRel (fun x y : Fin n → Bool => hammingDist x y = 1)
  let c : ℝ := 4 - 2 * Real.sqrt 3
  have hc : 0 < c := by
    have h : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold c
    linarith
  have hc' : c < 1 := by
    have h : (3:ℝ)/2 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    unfold c
    linarith
  obtain ⟨q,hq,base⟩ := high
  have bounds (p : ℝ) (hp : c < p) (hp' : p < 1) :
      ∀ᶠ n : ℕ in atTop,
        criticalProbability (A □ (⊤ : SimpleGraph (Fin n → Bool))) ≤
          criticalProbability (slab n) ∧ criticalProbability (slab n) ≤ p := by
    filter_upwards [finiteTest p hp hp' q hq] with n test
    have prop := transfer (H := A) (Q n) p q base test
    have mem : p ∈ Icc (0:ℝ) 1 := ⟨(hc.trans hp).le,hp'.le⟩
    have inc : slab n ≤ A □ (⊤ : SimpleGraph (Fin n → Bool)) := by
      intro x y h
      change (A □ Q n).Adj x y at h
      rcases h with h|⟨a,b⟩
      · exact Or.inl h
      · exact Or.inr ⟨a.ne,b⟩
    constructor
    · unfold criticalProbability
      apply le_csInf
      · exact ⟨p,mem,prop⟩
      · intro t ht
        exact monotone_host (Hom.ofLE inc) (fun _ _ h => h) ht.1 ht.2
    · exact csInf_le ⟨0,fun _ h => h.1.1⟩ ⟨mem,prop⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨p,hp,hp'⟩ := exists_between hc'
    filter_upwards [lower a ha,bounds p hp hp'] with n lo hi
    exact lo.trans_le hi.1
  · intro b hb
    obtain ⟨p,hp,hp'⟩ := exists_between (lt_min (show c < b from hb) hc')
    filter_upwards [bounds p hp (lt_of_lt_of_le hp' (min_le_right _ _))] with n hi
    exact lt_of_le_of_lt hi.2 (lt_of_lt_of_le hp' (min_le_left _ _))
end OMA.R_arxiv_2106_08674_R1
